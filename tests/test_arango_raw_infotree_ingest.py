import json
from pathlib import Path

import pytest

from tools.infra.arango_raw_infotree_ingest import (
    import_accounting_failures,
    live_count_failures,
    raw_row_edges,
)


def write_jsonl(path: Path, records: list[dict]) -> None:
    path.write_text(
        "".join(json.dumps(record, ensure_ascii=True) + "\n" for record in records),
        encoding="utf-8",
    )


def test_raw_infotree_edges_preserve_projection_descent(tmp_path: Path) -> None:
    write_jsonl(tmp_path / "raw_infotree_roots.jsonl", [{"rootKey": "r0", "file": "A.lean", "module": "A"}])
    write_jsonl(
        tmp_path / "raw_infotree_nodes.jsonl",
        [
            {"rootKey": "r0", "nodeKey": "n0", "kind": "context"},
            {"rootKey": "r0", "nodeKey": "n1", "kind": "tactic", "payloadKey": "p0"},
        ],
    )
    write_jsonl(
        tmp_path / "raw_infotree_edges.jsonl",
        [{"rootKey": "r0", "edgeKey": "e0", "parentKey": "n0", "childKey": "n1", "siblingIndex": 0}],
    )
    write_jsonl(tmp_path / "raw_infotree_contexts.jsonl", [{"contextKey": "c0", "nodeKey": "n0", "contextKind": "commandCtx"}])
    write_jsonl(tmp_path / "raw_infotree_payloads.jsonl", [{"payloadKey": "p0", "nodeKey": "n1", "kind": "tactic"}])
    write_jsonl(tmp_path / "raw_infotree_payload_fields.jsonl", [{"fieldKey": "pf0", "payloadKey": "p0", "nodeKey": "n1", "field": "goalsBefore"}])
    write_jsonl(tmp_path / "raw_infotree_decl_links.jsonl", [{"linkKey": "dl0", "nodeKey": "n1", "declName": "A.foo", "declKey": "d_" + "a" * 40}])
    write_jsonl(tmp_path / "raw_infotree_env_refs.jsonl", [{"envRefKey": "er0", "nodeKey": "n0", "role": "env", "present": True}])
    write_jsonl(tmp_path / "raw_infotree_mctx_refs.jsonl", [{"mctxRefKey": "mr0", "mctxKey": "mc0", "nodeKey": "n1"}])
    write_jsonl(tmp_path / "raw_infotree_mctx_decls.jsonl", [{"declKey": "md0", "mctxKey": "mc0", "nodeKey": "n1", "mvarId": "m.1"}])
    write_jsonl(
        tmp_path / "raw_infotree_lctx_refs.jsonl",
        [
            {"lctxRefKey": "lr0", "nodeKey": "n1", "sourceKind": "mctx_decl", "sourceKey": "md0", "lctxKey": "lc0", "lctxSize": 1},
            {"lctxRefKey": "lr1", "nodeKey": "n1", "sourceKind": "term", "sourceKey": "itlcs_p0_term", "lctxKey": "lc1", "lctxSize": 1},
        ],
    )
    write_jsonl(
        tmp_path / "raw_infotree_lctx_decls.jsonl",
        [
            {"lctxDeclKey": "ld0", "nodeKey": "n1", "sourceKind": "lctx_context", "sourceKey": "lc0", "lctxKey": "lc0", "fvarId": "f.1"},
            {"lctxDeclKey": "ld1", "nodeKey": "n1", "sourceKind": "lctx_context", "sourceKey": "lc1", "lctxKey": "lc1", "fvarId": "f.2"},
        ],
    )
    write_jsonl(
        tmp_path / "raw_infotree_projection_leakage.jsonl",
        [{"rootKey": "r0", "nodeKey": "n1", "field": "term_expr_graph", "reason": "not serialized"}],
    )
    write_jsonl(
        tmp_path / "raw_infotree_fvar_lineage.jsonl",
        [{"rootKey": "r0", "nodeKey": "n1", "lineageKey": "fl0", "fvarId": "f.1", "role": "intro"}],
    )
    write_jsonl(
        tmp_path / "raw_infotree_tactic_arguments.jsonl",
        [{"rootKey": "r0", "nodeKey": "n1", "argumentKey": "ta0", "declName": "A.foo"}],
    )
    write_jsonl(
        tmp_path / "raw_infotree_messages.jsonl",
        [{"rootKey": "r0", "nodeKey": "n1", "messageKey": "msg0", "severity": "warning", "text": "test"}],
    )
    write_jsonl(
        tmp_path / "raw_infotree_goal_states.jsonl",
        [{"rootKey": "r0", "nodeKey": "n1", "stateKey": "gs0", "mvarId": "m.1", "role": "before", "index": 0}],
    )

    edges = raw_row_edges(tmp_path)

    assert edges["raw_infotree_tree_edges"][0]["_from"] == "raw_infotree_nodes/n0"
    assert edges["raw_infotree_tree_edges"][0]["_to"] == "raw_infotree_nodes/n1"
    assert edges["raw_infotree_tree_edges"][0]["siblingIndex"] == 0

    assert edges["raw_infotree_node_context_edges"][0]["_to"] == "raw_infotree_contexts/c0"
    assert edges["raw_infotree_node_payload_edges"][0]["_to"] == "raw_infotree_payloads/p0"
    assert edges["raw_infotree_payload_field_edges"][0]["_from"] == "raw_infotree_payloads/p0"
    # The raw export preserves the declaration key/name observation. It does
    # not bind that key to any compiled declaration-graph generation.
    assert "raw_infotree_decl_dag_edges" not in edges
    assert edges["raw_infotree_node_mctx_ref_edges"][0]["_to"] == "raw_infotree_mctx_refs/mr0"
    assert edges["raw_infotree_mctx_decl_edges"][0]["_from"] == "raw_infotree_mctx_refs/mr0"
    lctx_refs = edges["raw_infotree_source_lctx_ref_edges"]
    assert lctx_refs[0]["_from"] == "raw_infotree_mctx_decls/md0"
    assert lctx_refs[0]["_to"] == "raw_infotree_lctx_refs/lr0"
    assert lctx_refs[1]["_from"] == "raw_infotree_nodes/n1"
    assert lctx_refs[1]["_to"] == "raw_infotree_lctx_refs/lr1"

    lctx_decl_edges = edges["raw_infotree_lctx_ref_decl_edges"]
    assert lctx_decl_edges[0]["_from"] == "raw_infotree_lctx_refs/lr0"
    assert lctx_decl_edges[0]["_to"] == "raw_infotree_lctx_decls/ld0"
    assert lctx_decl_edges[1]["_from"] == "raw_infotree_lctx_refs/lr1"
    assert lctx_decl_edges[1]["_to"] == "raw_infotree_lctx_decls/ld1"

    leakage = edges["raw_infotree_node_leakage_edges"]
    assert len(leakage) == 1
    assert leakage[0]["_from"] == "raw_infotree_nodes/n1"
    assert leakage[0]["_to"].startswith("raw_infotree_projection_leakage/")

    fvar_edges = edges["raw_infotree_node_fvar_edges"]
    assert len(fvar_edges) == 1
    assert fvar_edges[0]["_from"] == "raw_infotree_nodes/n1"
    assert fvar_edges[0]["_to"] == "raw_infotree_fvar_lineage/fl0"

    arg_edges = edges["raw_infotree_node_argument_edges"]
    assert len(arg_edges) == 1
    assert arg_edges[0]["_from"] == "raw_infotree_nodes/n1"
    assert arg_edges[0]["_to"] == "raw_infotree_tactic_arguments/ta0"

    msg_edges = edges["raw_infotree_node_message_edges"]
    assert len(msg_edges) == 1
    assert msg_edges[0]["_from"] == "raw_infotree_nodes/n1"
    assert msg_edges[0]["_to"] == "raw_infotree_messages/msg0"

    goal_edges = edges["raw_infotree_node_goal_edges"]
    assert len(goal_edges) == 1
    assert goal_edges[0]["_from"] == "raw_infotree_nodes/n1"
    assert goal_edges[0]["_to"] == "raw_infotree_goal_states/gs0"


def test_import_accounting_rejects_errors_before_generation_completion() -> None:
    assert import_accounting_failures({
        "nodes": {
            "error": False, "created": 4, "updated": 1, "errors": 0,
            "total": 5,
        },
    }) == []

    failures = import_accounting_failures({
        "nodes": {
            "error": True, "created": 3, "updated": 0, "errors": 1,
            "total": 4,
        },
        "edges": {
            "error": False, "created": 2, "updated": 0, "errors": 0,
            "total": 3,
        },
    })

    assert len(failures) == 2
    assert failures[0].startswith("nodes:")
    assert "submitted=4 accounted=4 errors=1" in failures[0]
    assert "submitted=3 accounted=2 errors=0" in failures[1]


def test_generation_completion_requires_exact_live_collection_counts() -> None:
    expected = {"nodes_g_x": 5, "edges_g_x": 3}
    assert live_count_failures(expected, {"nodes_g_x": 5, "edges_g_x": 3}) == []
    assert live_count_failures(expected, {"nodes_g_x": 5, "edges_g_x": 2}) == [
        "edges_g_x: expected=3 actual=2"
    ]


def test_generation_remap_rejects_unbound_compiled_declaration_target() -> None:
    from tools.infra.arango_raw_infotree_ingest import remap_edge_collections

    edge = {
        "_from": "raw_infotree_decl_links/dl0",
        "_to": "decls/d_" + "a" * 40,
    }
    with pytest.raises(ValueError, match="unexpected InfoTree edge endpoint"):
        remap_edge_collections(edge, {
            "raw_infotree_decl_links": "raw_infotree_decl_links_g_build1",
        })


def test_shared_context_paths_preserve_expanded_membership(tmp_path: Path) -> None:
    from collections import Counter
    from tools.infra.arango_raw_infotree_ingest import (
        SHARED_CONTEXT_SPECS, iter_context_rows, iter_edge_rows,
        iter_shared_context_edges, generation_fingerprint,
    )
    for kind, (ref_field, ref_id, decl_field, decl_id) in SHARED_CONTEXT_SPECS.items():
        refs = [{ref_id: f"r{i}", ref_field: "c", "rootKey": "root"} for i in range(5)]
        refs.append({ref_id: "empty", ref_field: "empty", "rootKey": "root"})
        decls = [{decl_id: f"d{i}", decl_field: "c", "rootKey": "root"} for i in range(4)]
        write_jsonl(tmp_path / f"raw_infotree_{kind}_refs.jsonl", refs)
        write_jsonl(tmp_path / f"raw_infotree_{kind}_decls.jsonl", decls)
        contexts = list(iter_context_rows(tmp_path, kind))
        assert {row['_key'] for row in contexts} == {'c', 'empty'}
        left = list(iter_shared_context_edges(tmp_path, f"raw_infotree_{kind}_ref_context_edges"))
        right = list(iter_shared_context_edges(tmp_path, f"raw_infotree_{kind}_context_decl_edges"))
        reconstructed = Counter((a['_from'], b['_to']) for a in left for b in right if a['_to'] == b['_from'])
        legacy = 'raw_infotree_mctx_decl_edges' if kind == 'mctx' else 'raw_infotree_lctx_ref_decl_edges'
        expanded = list(iter_edge_rows(tmp_path, legacy))
        assert reconstructed == Counter((e['_from'], e['_to']) for e in expanded)
        assert len(left) + len(right) < len(expanded)
    assert generation_fingerprint(tmp_path, 'build') == generation_fingerprint(tmp_path, 'build', 'expanded')
    assert generation_fingerprint(tmp_path, 'build', 'shared') != generation_fingerprint(tmp_path, 'build')


def test_shared_context_rejects_cross_root_identity(tmp_path: Path) -> None:
    import pytest
    from tools.infra.arango_raw_infotree_ingest import iter_context_rows
    write_jsonl(tmp_path / 'raw_infotree_mctx_refs.jsonl', [
        {'mctxRefKey': 'r1', 'mctxKey': 'same', 'rootKey': 'a'},
        {'mctxRefKey': 'r2', 'mctxKey': 'same', 'rootKey': 'b'},
    ])
    with pytest.raises(ValueError, match='different roots'):
        list(iter_context_rows(tmp_path, 'mctx'))
