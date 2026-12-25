#!/usr/bin/env python3
"""Export a read-only, provenance-preserving Cytoscape payload from DAG overlays.

This is a visualization projection, not a proof-producing or category-generating
pipeline. It reads one explicit ``run_id`` from existing Arango DAG overlay
collections and keeps compiler dependencies, SCC quotient edges, and heuristic
Louvain membership as distinct edge/node types.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
if __package__ in (None, ""):
    sys.path.insert(0, str(_REPO_ROOT))
    from tools.infra.arango_env import (
        arango_database, arango_endpoint, arango_password, arango_username,
        load_repo_arango_env,
    )
    from tools.infra.arango_raw_infotree_ingest import ArangoTarget, db_url, request_json
else:
    from tools.infra.arango_env import (
        arango_database, arango_endpoint, arango_password, arango_username,
        load_repo_arango_env,
    )
    from tools.infra.arango_raw_infotree_ingest import ArangoTarget, db_url, request_json

PAYLOAD_SCHEMA = "info_geometry.epistemic_mandala_payload.v1"
COLLECTIONS = {
    "components": "arango_dag_components",
    "component_edges": "arango_dag_component_edges",
    "communities": "arango_dag_communities",
    "community_edges": "arango_dag_community_member_edges",
}


def _doc_id(row: dict[str, Any], collection: str) -> str:
    value = row.get("_id")
    if isinstance(value, str) and value:
        return value
    key = row.get("_key")
    if not isinstance(key, str) or not key:
        raise ValueError(f"row in {collection} has neither a usable _id nor _key")
    return f"{collection}/{key}"


def _endpoint_key(value: Any, collection: str) -> str:
    prefix = f"{collection}/"
    if not isinstance(value, str) or not value.startswith(prefix) or not value[len(prefix):]:
        raise ValueError(f"expected endpoint in {collection}, got {value!r}")
    return value


def _check_run_id(rows: list[dict[str, Any]], run_id: str, collection: str) -> None:
    wrong = [row.get("_key", "<no-key>") for row in rows if row.get("run_id") != run_id]
    if wrong:
        raise ValueError(f"{collection} contains rows outside run_id {run_id!r}: {wrong[:3]}")


def build_payload(
    *, database: str, run_id: str,
    components: list[dict[str, Any]],
    component_edges: list[dict[str, Any]],
    communities: list[dict[str, Any]],
    community_edges: list[dict[str, Any]],
) -> dict[str, Any]:
    """Project one validated overlay generation into Cytoscape ``elements``."""
    if not run_id:
        raise ValueError("run_id must be explicit; refusing to mix generations")
    for rows, collection in (
        (components, COLLECTIONS["components"]),
        (component_edges, COLLECTIONS["component_edges"]),
        (communities, COLLECTIONS["communities"]),
        (community_edges, COLLECTIONS["community_edges"]),
    ):
        _check_run_id(rows, run_id, collection)
    if not components:
        raise ValueError(f"no components found for run_id {run_id!r}")

    component_ids = {_doc_id(row, COLLECTIONS["components"]) for row in components}
    community_ids = {_doc_id(row, COLLECTIONS["communities"]) for row in communities}
    if len(component_ids) != len(components) or len(community_ids) != len(communities):
        raise ValueError("duplicate component or community IDs")

    nodes: list[dict[str, Any]] = []
    for row in components:
        node_id = _doc_id(row, COLLECTIONS["components"])
        roles = []
        if row.get("is_dependency_root"):
            roles.append("dependency_root")
        if row.get("is_capstone"):
            roles.append("capstone")
        nodes.append({"data": {
            "id": node_id,
            "label": str(row.get("representative") or row.get("_key") or node_id),
            "kind": "scc_component",
            "run_id": run_id,
            "source_key": row.get("source_key", row.get("_key")),
            "member_count": row.get("member_count"),
            "sample_members": row.get("sample_members") or [],
            "dominant_rep_layer": row.get("dominant_rep_layer"),
            "dominant_rep_depth": row.get("dominant_rep_depth"),
            "topo_rank": row.get("topo_rank"),
            "in_degree": row.get("in_degree"),
            "out_degree": row.get("out_degree"),
            "roles": roles,
            "truth_status": "derived_navigation",
        }})

    for row in communities:
        community_id = _doc_id(row, COLLECTIONS["communities"])
        nodes.append({"data": {
            "id": community_id,
            "label": f"Louvain {row.get('community_index', row.get('_key'))}",
            "kind": "heuristic_community",
            "run_id": run_id,
            "member_count": row.get("member_count"),
            "dominant_layer": row.get("dominant_layer"),
            "truth_status": "heuristic_cluster_not_semantic_class",
        }})

    edges: list[dict[str, Any]] = []
    for row in component_edges:
        source = _endpoint_key(row.get("_from"), COLLECTIONS["components"])
        target = _endpoint_key(row.get("_to"), COLLECTIONS["components"])
        if source not in component_ids or target not in component_ids:
            raise ValueError(f"component edge has an endpoint outside run {run_id!r}")
        edges.append({"data": {
            "id": _doc_id(row, COLLECTIONS["component_edges"]),
            "source": source,
            "target": target,
            "kind": "scc_quotient_dependency",
            "run_id": run_id,
            "multiplicity": row.get("multiplicity"),
            "witness_count": row.get("witness_count"),
            "flow_polarity": row.get("flow_polarity"),
            "truth_status": "derived_navigation",
        }})

    for row in community_edges:
        source = _endpoint_key(row.get("_from"), COLLECTIONS["components"])
        target = _endpoint_key(row.get("_to"), COLLECTIONS["communities"])
        if source not in component_ids or target not in community_ids:
            raise ValueError(f"community membership edge has an endpoint outside run {run_id!r}")
        edges.append({"data": {
            "id": _doc_id(row, COLLECTIONS["community_edges"]),
            "source": source,
            "target": target,
            "kind": "heuristic_membership",
            "run_id": run_id,
            "truth_status": "louvain_membership_not_descent",
        }})

    return {
        "schema": PAYLOAD_SCHEMA,
        "meta": {
            "database": database,
            "run_id": run_id,
            "collections": COLLECTIONS,
            "levels": {
                "1": "SCC quotient components and directed quotient dependency edges",
                "2": "component metadata (representative, layer, degree, rank); not proof equivalence",
                "3": "Louvain communities from this run; labels are heuristic",
                "4": "dependency-root and capstone role highlights, not axioms or foundations",
            },
            "not_included": [
                "historical commit-to-declaration MUTATED_FROM lineage",
                "raw InfoTree syntax or goals",
                "kernel-certified semantic equivalences",
                "generated Lean Category/Functor/Monad declarations",
            ],
            "truth_boundary": (
                "Visualization projection only. Dependency direction, heuristic clustering, "
                "and commit co-change do not establish ancestry, causation, or category laws."
            ),
        },
        "elements": {"nodes": nodes, "edges": edges},
    }


def fetch_collection(target: ArangoTarget, collection: str, run_id: str) -> list[dict[str, Any]]:
    """Fetch one run using read-only AQL; follow cursor batches without writes."""
    response = request_json(
        "POST", db_url(target, "/_api/cursor"),
        username=target.username, password=target.password,
        payload={
            "query": "FOR d IN @@collection FILTER d.run_id == @run_id SORT d._key RETURN d",
            "bindVars": {"@collection": collection, "run_id": run_id},
            "batchSize": 1000,
        },
    )
    if not isinstance(response, dict):
        raise RuntimeError(f"unexpected cursor response for {collection}")
    rows = list(response.get("result", []))
    while response.get("hasMore"):
        cursor_id = response.get("id")
        if not cursor_id:
            raise RuntimeError(f"cursor for {collection} claims hasMore without an id")
        response = request_json(
            "PUT", db_url(target, f"/_api/cursor/{cursor_id}"),
            username=target.username, password=target.password,
        )
        if not isinstance(response, dict):
            raise RuntimeError(f"unexpected cursor batch for {collection}")
        rows.extend(response.get("result", []))
    return rows


def export_run(target: ArangoTarget, run_id: str) -> dict[str, Any]:
    rows = {key: fetch_collection(target, collection, run_id)
            for key, collection in COLLECTIONS.items()}
    return build_payload(
        database=target.database, run_id=run_id,
        components=rows["components"],
        component_edges=rows["component_edges"],
        communities=rows["communities"],
        community_edges=rows["community_edges"],
    )


def main() -> int:
    load_repo_arango_env(_REPO_ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-id", required=True, help="Exact existing arango_dag_algorithms run_id")
    parser.add_argument("--out", type=Path, required=True, help="Output JSON path; no database writes are performed")
    parser.add_argument("--endpoint", default=arango_endpoint())
    parser.add_argument("--database", default=arango_database())
    parser.add_argument("--username", default=arango_username())
    parser.add_argument("--password", default=arango_password())
    args = parser.parse_args()
    target = ArangoTarget(
        endpoint=str(args.endpoint).rstrip("/"), database=str(args.database),
        username=str(args.username), password=str(args.password),
    )
    payload = export_run(target, args.run_id)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Wrote {len(payload['elements']['nodes'])} nodes and "
          f"{len(payload['elements']['edges'])} edges to {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
