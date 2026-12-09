import json
from pathlib import Path

import pytest

from tools.infra.research_target_registry import (
    INTAKE_STATUS,
    import_dataset,
    normalize_entry,
    write_jsonl_new,
)


def test_import_binds_statement_to_dataset_and_source_revision(tmp_path: Path):
    payload = [{
        "theorem": "FormalConjectures.Example.target",
        "module": "FormalConjectures.Example",
        "category": "research open",
        "subjects": ["16", "17"],
        "statement": "∀ n : Nat, n = n",
        "docstring": "An example source statement.",
        "hasSorryFreeProof": False,
        "formalProofs": [],
    }]
    source = tmp_path / "conjectures.json"
    source.write_text(json.dumps(payload), encoding="utf-8")

    [record] = import_dataset(source, source_revision="abc123")

    assert record["intakeStatus"] == INTAKE_STATUS
    assert record["proofStatus"] == "not_assessed"
    assert record["statementAccuracy"] == "not_reviewed"
    assert record["source"]["revision"] == "abc123"
    assert record["source"]["category"] == "research open"
    assert record["source"]["sourceClaims"]["hasSorryFreeProof"] is False
    assert record["content"]["statement"] == "∀ n : Nat, n = n"
    assert record["promotionAllowed"] is False
    assert record["evidenceClass"] == "external_source_metadata_only"


def test_import_rejects_missing_commit_and_malformed_rows(tmp_path: Path):
    source = tmp_path / "conjectures.json"
    source.write_text('{"schemaVersion":2,"problems":[{"theorem":"X.y","module":"X"}]}', encoding="utf-8")
    with pytest.raises(ValueError, match="exact source commit"):
        import_dataset(source, source_revision=" ")
    source.write_text('{"schemaVersion":2,"problems":[{"theorem":"X.y"}]}', encoding="utf-8")
    with pytest.raises(ValueError, match="module"):
        import_dataset(source, source_revision="abc123")


def test_normalized_ids_change_with_revision_and_row(tmp_path: Path):
    entry = {"theorem": "X.y", "module": "X", "statement": "True"}
    first = normalize_entry(entry, source_revision="a", dataset_sha256="0" * 64)
    next_revision = normalize_entry(entry, source_revision="b", dataset_sha256="0" * 64)
    next_text = normalize_entry({**entry, "statement": "False"}, source_revision="a", dataset_sha256="0" * 64)
    assert len({first["intakeId"], next_revision["intakeId"], next_text["intakeId"]}) == 3


def test_jsonl_snapshot_is_create_only(tmp_path: Path):
    path = tmp_path / "snapshot.jsonl"
    write_jsonl_new(path, [{"schema": "example"}])
    assert json.loads(path.read_text(encoding="utf-8")) == {"schema": "example"}
    with pytest.raises(FileExistsError):
        write_jsonl_new(path, [])
