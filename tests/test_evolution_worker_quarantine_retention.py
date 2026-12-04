from __future__ import annotations

from pathlib import Path

import pytest

from tools.infra import evolution_worker


@pytest.fixture()
def evolved_dir(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    target = tmp_path / "evolved"
    monkeypatch.setattr(evolution_worker, "EVOLVED_SKILL_DIR", target)
    monkeypatch.setattr(evolution_worker, "EVOLVED_HISTORY_LIMIT", 5)
    return target


def test_identical_snapshot_is_not_rewritten(evolved_dir: Path) -> None:
    first = evolution_worker._write_evolved_skill("demo", "same content")
    second = evolution_worker._write_evolved_skill("demo", "same content")

    assert first == second
    assert len(list((evolved_dir / "demo").glob("autoevolved_*.md"))) == 1


def test_changed_snapshot_creates_new_file(evolved_dir: Path) -> None:
    first = evolution_worker._write_evolved_skill("demo", "alpha")
    second = evolution_worker._write_evolved_skill("demo", "beta")

    assert first != second
    assert {first.read_text(), second.read_text()} == {"alpha", "beta"}


def test_history_is_bounded(evolved_dir: Path) -> None:
    for index in range(20):
        evolution_worker._write_evolved_skill("demo", f"content-{index}")

    snapshots = sorted((evolved_dir / "demo").glob("autoevolved_*.md"))
    assert len(snapshots) == evolution_worker.EVOLVED_HISTORY_LIMIT
    retained = {path.read_text() for path in snapshots}
    assert "content-19" in retained
    assert "content-0" not in retained
