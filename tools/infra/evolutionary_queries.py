#!/usr/bin/env python3
"""
Application-side evolutionary queries over commit_decl_edges (7.9M edges).

Pre-loads evo_commits + evo_labels into dicts (13K entries each), then streams
commit_decl_edges from Arango in batches and joins/aggregates in Python.
Avoids the per-edge AQL subquery that times out at 60s.

Semantics:
  - These queries measure *habitat cohabitation* and *commit-level churn
    association*, not proven declaration birth or per-declaration mutation.
  - The checked-in bridge emits resolution=habitat_cohabitation and
    exact_match=false; it does not extract declaration-local mutations.
  - Missing mutation labels are reported as "unclassified", never silently
    replaced with "Feature Introduction".
"""
from __future__ import annotations

import json
import sys
from collections import defaultdict
from typing import Any

from arango import ArangoClient  # type: ignore

DB = ArangoClient(hosts="http://127.0.0.1:8530").db(
    "darwin_commits", username="root", password="alexandria_root"
)


def load_commit_data() -> dict[str, dict[str, Any]]:
    """Key: sha -> {churn, date, subject, files_changed}"""
    data: dict[str, dict[str, Any]] = {}
    q = """FOR c IN evo_commits RETURN {
        sha: c.sha,
        churn: c.diff_stats_status == 'not_collected' OR
            !IS_NUMBER(c.insertions) OR !IS_NUMBER(c.deletions)
            ? null : c.insertions + c.deletions,
        date: c.committed_at, subject: c.subject, files_changed: c.files_changed
    }"""
    for row in DB.aql.execute(q, batch_size=5000):
        data[row["sha"]] = row
    return data


def normalize_label_record(row: dict[str, Any]) -> list[str]:
    """Normalize weak category facets and legacy label records."""
    labels = row.get("labels")
    if isinstance(labels, list):
        categories = [
            item.get("category", item.get("species", "")).strip()
            for item in labels
            if isinstance(item, dict)
            and isinstance(item.get("category", item.get("species")), str)
            and item.get("category", item.get("species", "")).strip()
        ]
    else:
        legacy = row.get("category", row.get("species"))
        categories = [legacy.strip()] if isinstance(legacy, str) and legacy.strip() else []
    unique = list(dict.fromkeys(categories))
    return unique or ["unclassified"]


def load_label_data() -> dict[str, list[str]]:
    """Key: sha -> weak change categories; missing rows become unclassified."""
    data: dict[str, list[str]] = {}
    q = "FOR l IN evo_labels RETURN {sha: l.sha, category: l.category, species: l.species, labels: l.labels}"
    for row in DB.aql.execute(q, batch_size=5000):
        data[row["sha"]] = normalize_label_record(row)
    return data


def is_habitat_cohabitation(edge: dict[str, Any]) -> bool:
    """Select explicitly labeled path-habitat links, not declaration edit edges."""
    resolution = edge.get("resolution", edge.get("matchLevel"))
    if resolution is not None:
        return resolution == "habitat_cohabitation"
    return edge.get("exact_match") is False


def commit_churn_per_changed_file(churn: int | None, files_changed: int | None) -> float | None:
    """Return an observed ratio, or unknown; zero denominators are undefined."""
    if (churn is None or files_changed is None or files_changed <= 0):
        return None
    return round(churn / files_changed, 2)


def stream_edges(subsystem: str | None = None, batch_size: int = 50000):
    """Yield edge docs from commit_decl_edges, optionally filtered by subsystem."""
    if subsystem:
        q = f"FOR e IN commit_decl_edges FILTER e.subsystem == @subsystem RETURN e"
        bind = {"subsystem": subsystem}
    else:
        q = "FOR e IN commit_decl_edges RETURN e"
        bind = {}
    cursor = DB.aql.execute(q, bind_vars=bind, batch_size=batch_size)
    for doc in cursor:
        yield doc


def first_habitat_cohabitation(module_name: str, limit: int = 20) -> None:
    """First observed habitat cohabitation per decl in a module.

    Measures the earliest commit->decl bridge edge (habitat cohabitation),
    not a proven declaration birth event. The checked-in bridge creates only
    habitat_cohabitation edges.
    """
    commit_data = load_commit_data()
    label_data = load_label_data()

    # decl_name -> list of (date, sha, subject, churn, resolution)
    decl_history: dict[str, list[tuple[str, str, str, int, str]]] = (
        defaultdict(list)
    )

    for edge in stream_edges():
        if not is_habitat_cohabitation(edge) or edge.get("moduleName") != module_name:
            continue
        sha = edge["commitHash"]
        cd = commit_data.get(sha)
        if not cd:
            continue
        decl_history[edge["declName"]].append(
            (
                cd["date"],
                sha,
                cd["subject"],
                cd["churn"],
                edge.get("resolution", "habitat_cohabitation"),
            )
        )

    results = []
    for decl_name, history in decl_history.items():
        history.sort(key=lambda x: x[0])
        first_date, first_sha, first_subject, _, resolution = history[0]
        first_labels = ", ".join(label_data.get(first_sha, ["unclassified"]))
        results.append(
            {
                "declaration_name": decl_name,
                "first_seen_date": first_date,
                "first_seen_commit": first_sha,
                "first_seen_subject": first_subject,
                "first_seen_labels": first_labels,
                "first_seen_resolution": resolution,
                "cohabitation_edge_count": len(history),
            }
        )

    results.sort(key=lambda x: x["first_seen_date"])
    print(f"=== First habitat cohabitation in {module_name} ===")
    for r in results[:limit]:
        print(
            f"  {r['declaration_name']}: first seen {r['first_seen_date'][:10]} "
            f"at {r['first_seen_commit']} via {r['first_seen_labels']} "
            f"(resolution={r['first_seen_resolution']}), "
            f"cohabitation_edges={r['cohabitation_edge_count']}"
        )
    print(f"Total: {len(results)}")


def commit_level_churn_association(subsystem: str, limit: int = 20) -> None:
    """Commit-level churn association per decl in a subsystem.

    Measures commit-wide churn divided by files_changed, attributed to every
    decl in the touched module. This is not per-declaration mutation churn;
    multiple decls linked to the same commit via module will receive the same
    peak value. Every declaration linked through the module may inherit the
    same commit-wide value.
    """
    commit_data = load_commit_data()
    label_data = load_label_data()

    # decl_name -> list of events
    # Whole-commit churn, repeated across all declarations in a touched module.
    decl_events: dict[str, list[dict[str, Any]]] = defaultdict(list)

    unknown_ratio_edges = 0
    for edge in stream_edges(subsystem):
        if not is_habitat_cohabitation(edge):
            continue
        sha = edge["commitHash"]
        cd = commit_data.get(sha)
        if not cd:
            continue
        churn = cd["churn"]
        commit_per_file = commit_churn_per_changed_file(churn, cd["files_changed"])
        if commit_per_file is None:
            unknown_ratio_edges += 1
            continue
        decl_events[edge["declName"]].append(
            {
                "sha": sha,
                "date": cd["date"],
                "subject": cd["subject"],
                "churn": churn,
                "commit_churn_per_changed_file": commit_per_file,
                "resolution": edge.get("resolution", "habitat_cohabitation"),
            }
        )

    results = []
    for decl_name, events in decl_events.items():
        peak = max(events, key=lambda e: (e["commit_churn_per_changed_file"], e["churn"]))
        peak_labels = ", ".join(label_data.get(peak["sha"], ["unclassified"]))
        results.append(
            {
                "declaration_name": decl_name,
                "habitat": subsystem,
                "peak_sha": peak["sha"],
                "peak_date": peak["date"],
                "peak_subject": peak["subject"],
                "commit_resolution": peak["resolution"],
                "commit_wide_churn": peak["churn"],
                "commit_churn_per_changed_file": peak["commit_churn_per_changed_file"],
                "change_categories": peak_labels,
                "cohabitation_edge_count": len(events),
            }
        )

    results.sort(
        key=lambda x: (x["commit_churn_per_changed_file"], x["commit_wide_churn"]),
        reverse=True,
    )
    print(f"=== Commit-level churn association in {subsystem} ===")
    print(f"Unknown/undefined churn-ratio associations excluded: {unknown_ratio_edges}")
    for r in results[:limit]:
        print(
            f"  {r['declaration_name']}: associated commit {r['peak_date'][:10]} "
            f"commit-wide churn={r['commit_wide_churn']} "
            f"per_changed_file={r['commit_churn_per_changed_file']} "
            f"labels={r['change_categories']} resolution={r['commit_resolution']} "
            f"cohabitation_edges={r['cohabitation_edge_count']}"
        )
        print(f"    commit: {r['peak_subject'][:80]}")
    print(f"Total: {len(results)}")


def q3_cohabitation_hotspots(limit: int = 20, min_touches: int = 5) -> None:
    """Count habitat-cohabitation edges, not declaration-local edits."""
    commit_data = load_commit_data()
    label_data = load_label_data()

    # decl_key -> {name, kind, habitat, subsystem, touches: [{churn, categories}]}
    decl_touches: dict[str, dict[str, Any]] = defaultdict(
        lambda: {"touches": []}
    )

    for edge in stream_edges():
        if not is_habitat_cohabitation(edge):
            continue
        sha = edge["commitHash"]
        cd = commit_data.get(sha)
        if not cd:
            continue
        churn = cd["churn"]
        categories = label_data.get(sha, ["unclassified"])
        dkey = edge["declKey"]
        if not decl_touches[dkey]["touches"]:
            decl_touches[dkey] = {
                "declaration_name": edge["declName"],
                "kind": edge["declKind"],
                "habitat": edge["moduleName"],
                "subsystem": edge["subsystem"],
                "touches": [],
            }
        decl_touches[dkey]["touches"].append({"churn": churn, "categories": categories})

    results = []
    for dkey, info in decl_touches.items():
        touches = info["touches"]
        touch_count = len(touches)
        if touch_count < min_touches:
            continue

        # Weak change-category breakdown
        category_counts: dict[str, int] = defaultdict(int)
        for t in touches:
            for category in t["categories"]:
                category_counts[category] += 1
        profile = sorted(
            [{"category": category, "count": count}
             for category, count in category_counts.items()],
            key=lambda x: x["count"],
            reverse=True,
        )

        observed_churn = [t["churn"] for t in touches if t["churn"] is not None]
        total_churn = sum(observed_churn) if observed_churn else None
        results.append(
            {
                "declaration_name": info["declaration_name"],
                "kind": info["kind"],
                "habitat": info["habitat"],
                "subsystem": info["subsystem"],
                "cohabitation_edge_count": touch_count,
                "associated_commit_churn_sum": total_churn,
                "unknown_churn_associations": len(touches) - len(observed_churn),
                "profile": profile,
            }
        )

    results.sort(
        key=lambda x: (x["cohabitation_edge_count"],
                       x["associated_commit_churn_sum"] if x["associated_commit_churn_sum"] is not None else -1),
        reverse=True,
    )
    print(
        f"=== Habitat-cohabitation associations (min {min_touches} edges; "
        "not declaration edit counts) ==="
    )
    for r in results[:limit]:
        profile = ", ".join(f"{p['category']}:{p['count']}" for p in r["profile"])
        print(
            f"  {r['declaration_name']} ({r['kind']}) in {r['habitat']}: "
            f"{r['cohabitation_edge_count']} cohabitation edges, "
            f"observed associated commit-wide churn sum={r['associated_commit_churn_sum']} "
            f"unknown_churn_associations={r['unknown_churn_associations']}"
        )
        print(f"    weak change categories: {profile}")
    print(f"Total: {len(results)}")


def main() -> int:
    import argparse

    parser = argparse.ArgumentParser(description="Evolutionary queries over commit_decl_edges")
    parser.add_argument(
        "--first-habitat-cohabitation", "--q1", dest="q1", metavar="MODULE",
        help="First observed module cohabitation, not declaration birth",
    )
    parser.add_argument(
        "--commit-level-churn-association", "--q2", dest="q2", metavar="SUBSYSTEM",
        help="Commit-wide churn associated with a subsystem, not local decl churn",
    )
    parser.add_argument(
        "--cohabitation-hotspots", "--q3", dest="q3", action="store_true",
        help="Rank declaration records by habitat-cohabitation edge counts",
    )
    parser.add_argument("--limit", type=int, default=20)
    args = parser.parse_args()

    if args.q1:
        first_habitat_cohabitation(args.q1, args.limit)
    if args.q2:
        commit_level_churn_association(args.q2, args.limit)
    if args.q3:
        q3_cohabitation_hotspots(args.limit)

    if not any([args.q1, args.q2, args.q3]):
        parser.print_help()
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
