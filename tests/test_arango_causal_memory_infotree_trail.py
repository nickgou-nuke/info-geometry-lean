from __future__ import annotations

import pytest

from tools.infra.arango_causal_memory import ArangoError, infotree_file_trail


class FakeArango:
    def __init__(self, generation: dict, source_rows: list[dict] | None = None):
        self.generation = generation
        self.source_rows = source_rows or []
        self.calls: list[tuple[str, dict]] = []

    def execute_aql(self, query: str, bind_vars: dict | None = None, **kwargs):
        self.calls.append((query, bind_vars or {}))
        if "raw_infotree_generations" in query:
            return {"result": [self.generation]}
        return {"result": [{"sourceRows": self.source_rows}]}


def valid_generation() -> dict:
    return {
        "_key": "gen1",
        "status": "complete",
        "collections": {
            "raw_infotree_roots": "raw_infotree_roots_g_gen1",
            "raw_infotree_nodes": "raw_infotree_nodes_g_gen1",
        },
        "sourceCoverage": {
            "status": "complete_for_selection",
            "selected_file_count": 1,
        },
        "sourceProvenance": [{
            "sourcePath": "lean/InfoGeometry/OperatorAlgebra/DerivationMatrixGeometry.lean",
            "sourceSha256": "a" * 64,
        }],
        "gitSample": {"commit": "c" * 40, "workingTreeClean": False},
    }


def test_file_trail_uses_one_shared_path_join_for_captured_sources() -> None:
    client = FakeArango(valid_generation(), [{
        "file": "lean/InfoGeometry/OperatorAlgebra/DerivationMatrixGeometry.lean",
        "module": "InfoGeometry.OperatorAlgebra.DerivationMatrixGeometry",
        "rootKey": "root1",
        "nodeCount": 42,
        "pathTrail": [{"commit": "d" * 40}],
        "trailSemantics": "file_path_touched; current nodes inherit this context",
    }])

    result = infotree_file_trail(
        client,
        generation_id="gen1",
        files=["lean/InfoGeometry/OperatorAlgebra/DerivationMatrixGeometry.lean"],
    )

    assert result["generationId"] == "gen1"
    assert result["sampleCommitPresentInFossils"] is True
    assert result["sourceRows"][0]["nodeCount"] == 42
    assert result["missingInfoTreeFiles"] == []
    assert len(client.calls) == 2
    query, bind_vars = client.calls[1]
    assert "INSERT" not in query.upper()
    assert "evo_commit_files" in query
    assert "commit-by-node" not in query
    assert bind_vars["source_hashes"][
        "lean/InfoGeometry/OperatorAlgebra/DerivationMatrixGeometry.lean"
    ] == "a" * 64


def test_file_trail_rejects_partial_or_uncovered_generations() -> None:
    partial = valid_generation()
    partial["sourceCoverage"] = {"status": "partial"}
    with pytest.raises(ArangoError, match="not complete for its selected source files"):
        infotree_file_trail(
            FakeArango(partial), generation_id="gen1",
            files=["lean/InfoGeometry/OperatorAlgebra/DerivationMatrixGeometry.lean"],
        )

    with pytest.raises(ArangoError, match="outside this generation"):
        infotree_file_trail(
            FakeArango(valid_generation()), generation_id="gen1",
            files=["lean/InfoGeometry/OperatorAlgebra/DerivationGaugeTransport.lean"],
        )
