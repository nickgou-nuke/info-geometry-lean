import json
from pathlib import Path
from unittest.mock import patch

import pytest

from tools.infra.darwin_phylogeny_pipeline import run_evolution_analysis


def test_offline_evolution_orchestrator_runs_existing_stages_and_binds_outputs(tmp_path: Path) -> None:
    out = tmp_path / "run"
    dna = tmp_path / "dna.json"
    dna.write_text('{"schema":"repo-dna-snapshots/v1"}\n', encoding="utf-8")
    calls: list[list[str]] = []

    def fake_run(command: list[str]) -> None:
        calls.append(command)
        for flag in ("--out", "--witness-out"):
            if flag in command:
                target = Path(command[command.index(flag) + 1])
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(flag + "\n", encoding="utf-8")

    with patch("tools.infra.darwin_phylogeny_pipeline.run", side_effect=fake_run):
        report = run_evolution_analysis(
            out, "https://example.invalid/repo", "2026-01-01T00:00:00Z",
            "2027-01-01T00:00:00Z", dna,
        )

    assert len(calls) == 4
    assert "phylogeny_export.py" in calls[0][1]
    assert "ancestry_hodge.py" in calls[1][1]
    assert "dna_character_tree.py" in calls[2][1]
    assert "render_explorer.py" in calls[3][1]
    assert "dna-affinity.json" in report["outputs"]
    assert report["outputs"]["repository-phylogeny.html"]
    saved = json.loads((out / "run-manifest.json").read_text(encoding="utf-8"))
    assert saved["status"] == "complete_for_selection"
    assert "learned attention or GPU embeddings" in saved["not_included"]


def test_offline_evolution_orchestrator_never_overwrites_existing_output(tmp_path: Path) -> None:
    out = tmp_path / "run"
    out.mkdir()
    sentinel = out / "sentinel.txt"
    sentinel.write_text("preserve", encoding="utf-8")

    with pytest.raises(FileExistsError):
        run_evolution_analysis(
            out, "https://example.invalid/repo", "2026-01-01T00:00:00Z",
            "2027-01-01T00:00:00Z", None,
        )

    assert sentinel.read_text(encoding="utf-8") == "preserve"
