"""Profile one Pantograph training export or preview a single ArangoDB session.

Run as python -m tools.infra.proof_ngram_pantograph --traces triples.json
or use --session ID to explain both plans and read up to 100 unordered rows.
The local file is the unwrapped result array of pantograph_transition_triples.aql.
"""
from __future__ import annotations

import argparse
import json
import math
import re
from collections import Counter, defaultdict
from pathlib import Path
from urllib.request import Request, urlopen

from tools.infra.proof_ngram import canonical, first_word

QUERY = Path(__file__).with_name("aql") / "pantograph_transition_triples.aql"
FINAL_SORT = "        SORT c.sequence, b.sequence, a.sequence"
FOCUS = ("have", "have")


def goal_key(goals: list) -> tuple[str | None, str, bool | None]:
    """Use the first open goal independently of the *next* request's goalId.

    Pantograph's printExprAST emits (:c Name) and ((:c Name) args...).
    Keep an unknown bucket for other forms, quoted names and missing ASTs.
    Reading a nested Eq under a binder, or inferring equality from pp, is unsafe.
    """
    if not isinstance(goals, list) or not goals or not isinstance(goals[0], dict):
        raise ValueError("Expected a nonempty array of pre-state goals")
    target = goals[0].get("target")
    expr = target.get("sexp", target.get("sexp?")) if isinstance(target, dict) else None
    head = None
    if isinstance(expr, str):
        match = (re.fullmatch(r"\(:c ([\w.']+)\)", expr)
                 or re.fullmatch(r"\(\(:c ([\w.']+)\) .+\)", expr, re.DOTALL))
        if match:
            head = match[1]
    bucket = str(len(goals)) if len(goals) < 3 else "3+"
    return head, bucket, None if head is None else head in ("Eq", "Iff")


def entropy(table: dict) -> float | None:
    """Empirical H(next head | key) in bits over distinct transition triples."""
    n = sum(counts.total() for counts in table.values())
    if not n:
        return None
    return math.fsum(freq * math.log2(counts.total() / freq)
                     for counts in table.values() for freq in counts.values()) / n


def profile(rows: list) -> dict:
    """Compare coarse and refined support on exactly the same session paths."""
    if not isinstance(rows, list):
        raise ValueError("Expected a JSON array of triples")
    seen = {}
    fingerprints = set()
    coarse, refined = defaultdict(Counter), defaultdict(Counter)
    known = 0
    for row in rows:
        src, meta = row["input"], row["provenance"]
        env, build = meta["environmentFingerprint"], meta["buildFingerprint"]
        session, edges = meta["sessionId"], meta["edgeKeys"]
        if (not isinstance(edges, list) or len(edges) != 3
                or not all(isinstance(x, str) and x.strip() for x in (session, env, build, *edges))
                or len(set(edges)) != 3):
            raise ValueError("Missing provenance or invalid edge keys")
        fingerprints.add((env, build))
        if len(fingerprints) != 1:
            raise ValueError("Profile one environment/build pair at a time")
        prior, goals = src["history"], src["goalsBefore"]
        if not isinstance(prior, list) or len(prior) != 2:
            raise ValueError("Expected two prior tactic requests")
        history = tuple(map(first_word, prior))
        identity = session, tuple(edges)
        data = tuple(prior), canonical(goals), row["label"]
        if identity in seen:
            if seen[identity] != data:
                raise ValueError("Conflicting copies of one transition triple")
            continue
        seen[identity] = data
        key = goal_key(goals)
        known += key[0] is not None
        action = first_word(row["label"])
        coarse[history][action] += 1
        refined[history, key][action] += 1
    focus = [counts for (history, key), counts in refined.items() if history == FOCUS]
    return {
        "distinct_triples": len(seen),
        "with_constant_head": known,
        "history_entropy_bits": entropy(coarse),
        "history_goal_entropy_bits": entropy(refined),
        "have_have": {
            "triples": sum(counts.total() for counts in focus),
            "with_constant_head": sum(c.total() for (h, k), c in refined.items()
                                      if h == FOCUS and k[0] is not None),
            "support": len(coarse.get(FOCUS, {})),
            "goal_keys": len(focus),
            "max_refined_support": max(map(len, focus), default=0),
        },
    }


def arango_post():
    from tools.infra import arango_env as env
    from tools.infra.arango_raw_infotree_ingest import ArangoTarget, auth_header, db_url

    env.load_repo_arango_env(Path(__file__).resolve().parents[2])
    target = ArangoTarget(env.arango_endpoint(), env.arango_database(),
                          env.arango_username(), env.arango_password())

    def post(path, payload):
        req = Request(db_url(target, path), data=json.dumps(payload).encode(),
                      headers={"Content-Type": "application/json"})
        req.add_unredirected_header("Authorization", auth_header(target.username, target.password))
        with urlopen(req, timeout=12) as response:
            return json.load(response)

    return post


def explain(post, query: dict) -> dict:
    plan = post("/_api/explain", query)["plan"]
    if any(item["type"] != "read" for item in plan["collections"]):
        raise ValueError("Expected a read-only plan")
    nodes = plan["nodes"]
    return {
        "estimated_cost": plan.get("estimatedCost"),
        "full_scans": [n.get("collection") for n in nodes
                       if n["type"] == "EnumerateCollectionNode"],
        "indexes": [{"collection": n.get("collection"), "type": idx.get("type"),
                     "fields": idx.get("fields")} for n in nodes for idx in n.get("indexes", [])],
    }


def preview(post, session: str, allow_full_scan: bool = False) -> dict:
    text = QUERY.read_text(encoding="utf-8")
    if not session.strip() or text.splitlines().count(FINAL_SORT) != 1:
        raise ValueError("Expected a session ID and one final export sort")
    full = {"query": text, "bindVars": {"sessionId": session}}
    # A global sort can materialize every path before LIMIT. Keep the inner
    # three-element sort, which orders the steps inside each training example.
    short = {**full, "query": text.replace(FINAL_SORT, "        LIMIT 100")}
    report = {"export_plan": explain(post, full), "preview_plan": explain(post, short)}
    if report["preview_plan"]["full_scans"] and not allow_full_scan:
        return {**report, "skipped": "Review full scans before using --allow-full-scan"}
    reply = post("/_api/cursor", {
        **short, "batchSize": 100, "cache": False, "memoryLimit": 64 * 1024 * 1024,
        "options": {"maxRuntime": 5},
    })
    rows = reply["result"]
    if reply.get("hasMore") or len(rows) > 100:
        raise ValueError("Expected one bounded batch")
    stats = reply["extra"]["stats"]
    report["stats"] = {k: stats.get(k) for k in (
        "scannedFull", "scannedIndex", "executionTime", "peakMemoryUsage")}
    report["unordered_preview"] = profile(rows)
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--traces", type=Path)
    source.add_argument("--session")
    parser.add_argument("--allow-full-scan", action="store_true",
                        help="Permit the bounded preview after EXPLAIN finds a full scan")
    args = parser.parse_args()
    try:
        if args.traces is not None:
            result = profile(json.loads(args.traces.read_text(encoding="utf-8")))
        else:
            result = preview(arango_post(), args.session, args.allow_full_scan)
    except (OSError, KeyError, TypeError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
