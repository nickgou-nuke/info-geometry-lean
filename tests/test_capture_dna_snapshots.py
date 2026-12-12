import json
from pathlib import Path
import subprocess

from tools.repository_evolution.capture_dna_snapshots import (
    canonical_sha256,
    gitlink_paths,
    indexer_input_fingerprint,
    write_dna_packet,
)
from tools.repository_evolution import phylogeny_export


def test_capture_fingerprint_binds_commit_and_build_contract() -> None:
    base = dict(
        commit="a" * 40,
        tree="b" * 40,
        toolchain="leanprover/lean4:v4.34.1",
        lake_manifest_sha256="c" * 64,
        lakefile_sha256="d" * 64,
        build_target="InfoGeometry.All",
        import_root="InfoGeometry.All",
        namespace="InfoGeometry",
        indexer_sha256="e" * 64,
    )
    fingerprint = indexer_input_fingerprint(**base)
    assert fingerprint != indexer_input_fingerprint(**{**base, "commit": "f" * 40})
    assert fingerprint != indexer_input_fingerprint(**{**base, "build_target": "InfoGeometry"})
    assert canonical_sha256({"a": 1, "b": 2}) == canonical_sha256({"b": 2, "a": 1})


def test_gitlink_inventory_is_visible_to_snapshot_capture(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "--quiet", str(repo)], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.name", "Fixture"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.email", "fixture@example.invalid"], check=True)
    subprocess.run(
        ["git", "-C", str(repo), "update-index", "--add", "--cacheinfo", "160000," + "a" * 40 + ",external/dependency"],
        check=True,
    )
    subprocess.run(["git", "-C", str(repo), "commit", "--quiet", "-m", "gitlink fixture"], check=True)
    commit = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True,
    ).stdout.strip()

    assert gitlink_paths(repo, commit) == ["external/dependency"]


def test_streamed_packet_is_accepted_by_existing_phylogeny_consumer(tmp_path: Path) -> None:
    commit = "a" * 40
    declarations = tmp_path / "decls.jsonl"
    declarations.write_text(json.dumps({
        "name": "Fixture.term",
        "module": "Fixture",
        "typeDigest": {
            "algorithmVersion": "lean-expr-debruijn-v4",
            "digest": "b" * 64,
            "nodeCount": 2,
            "openTerm": False,
        },
    }) + "\n", encoding="utf-8")
    packet_path = tmp_path / "repo-dna-snapshots.json"
    write_dna_packet(packet_path, "https://example.invalid/repo", [{
        "commit": commit,
        "generation": "sha256:" + "c" * 64,
        "provenance": {
            "binding": "source-verified",
            "source_commit": commit,
            "working_tree_clean": True,
            "build_fingerprint": "d" * 64,
            "toolchain": "leanprover/lean4:v4.34.1",
        },
        "decls_path": str(declarations),
    }])
    packet = json.loads(packet_path.read_text(encoding="utf-8"))
    records = {commit: {"sha": commit}}

    loaded = phylogeny_export.load_dna(
        packet_path, "https://example.invalid/repo", records, {commit},
    )

    assert loaded["provenance_validation"] == "manifest-attested only; no Lean compilation"
    assert len(loaded["snapshots"]) == 1
    assert loaded["snapshots"][0]["declarations"][0]["name"] == "Fixture.term"
    assert packet["snapshots"][0]["provenance"]["binding"] == "source-verified"
