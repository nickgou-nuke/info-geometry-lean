from __future__ import annotations

import json
from pathlib import Path

from tools.infra.lanes.lane_lean_conductivity import run as run_conductivity
from tools.infra.representation_depth_from_graph import build_report


def write_json(path: Path, payload: dict | list) -> None:
    path.write_text(json.dumps(payload, ensure_ascii=True, sort_keys=True), encoding="utf-8")


def write_jsonl(path: Path, rows: list[dict]) -> None:
    path.write_text("\n".join(json.dumps(row) for row in rows) + "\n", encoding="utf-8")


def read_jsonl(path: Path) -> list[dict]:
    rows: list[dict] = []
    with path.open("r", encoding="utf-8") as handle:
        for raw in handle:
            raw = raw.strip()
            if not raw:
                continue
            rows.append(json.loads(raw))
    return rows


def valid_graph_rows() -> list[dict]:
    nodes = [
        {"name": "Demo.ok", "module": "Demo", "kind": "theorem", "rep_depth_nat": 2},
        {"name": "Demo.lower", "module": "Demo", "kind": "theorem", "rep_depth_nat": 1},
        {"name": "Demo.bad", "module": "Demo", "kind": "theorem", "rep_depth_nat": 2},
        {"name": "Demo.higher", "module": "Demo", "kind": "theorem", "rep_depth_nat": 3},
    ]
    edges = [
        {"src": "Demo.ok", "dst": "Demo.lower", "kind": "uses"},
        {"src": "Demo.bad", "dst": "Demo.higher", "kind": "uses"},
    ]
    return build_report(nodes, edges)["declarations"]


def test_lean_conductivity_reads_representation_depth_report_rows(tmp_path: Path) -> None:
    input_path = tmp_path / "input.json"
    output_path = tmp_path / "out.jsonl"
    write_json(input_path, {
        "schema": "info_geometry.representation_depth_from_graph.v1",
        "count": 4,
        "declarations": valid_graph_rows(),
    })

    summary = run_conductivity(input_path, output_path)
    assert summary == {"records": 4, "passed": 3, "failed": 1}

    rows = read_jsonl(output_path)
    by_decl = {row["decl"]: row for row in rows}
    assert by_decl["Demo.ok"]["lane"] == "bee_lean_conductivity"
    assert by_decl["Demo.ok"]["ok"] is True
    assert by_decl["Demo.ok"]["score"] == {"earned": 1.0, "total": 1.0}
    assert by_decl["Demo.ok"]["authority_level"] == "heuristic"
    assert "no graph recomputation" in by_decl["Demo.ok"]["provenance"]["claim_scope"]
    assert by_decl["Demo.bad"]["ok"] is False


def test_lean_conductivity_reads_jsonl_rows(tmp_path: Path) -> None:
    input_path = tmp_path / "input.jsonl"
    output_path = tmp_path / "out.jsonl"
    write_jsonl(input_path, [next(row for row in valid_graph_rows() if row["name"] == "Demo.ok")])

    summary = run_conductivity(input_path, output_path)
    assert summary["records"] == 1
    assert summary["failed"] == 0
    rows = read_jsonl(output_path)
    assert rows[0]["decl"] == "Demo.ok"
    assert rows[0]["ok"] is True


def test_conductivity_rejects_incomplete_graph_evidence(tmp_path: Path) -> None:
    input_path = tmp_path / "input.jsonl"
    output_path = tmp_path / "out.jsonl"
    write_jsonl(input_path, [{"name": "Demo.incomplete", "depthNat": 0}])

    summary = run_conductivity(input_path, output_path)
    row = read_jsonl(output_path)[0]

    assert summary == {"records": 1, "passed": 0, "failed": 1}
    assert row["ok"] is False
    assert row["authority_level"] == "heuristic"
    assert any(reason.startswith("invalid-graph-report:") for reason in row["reasons"])


def test_conductivity_rejects_inconsistent_transitive_closure(tmp_path: Path) -> None:
    input_path = tmp_path / "input.jsonl"
    output_path = tmp_path / "out.jsonl"
    row = next(row for row in valid_graph_rows() if row["name"] == "Demo.ok")
    row["closureTaggedDepCount"] += 1
    write_jsonl(input_path, [row])

    summary = run_conductivity(input_path, output_path)
    result = read_jsonl(output_path)[0]

    assert summary == {"records": 1, "passed": 0, "failed": 1}
    assert result["ok"] is False
    assert "dependency counts disagree" in result["reasons"][0]
