from __future__ import annotations

from pathlib import Path

from scripts.lint.required import transitive_import_lint as lint


def test_import_parser_handles_multiple_public_and_commented_imports() -> None:
    source = '''
-- import InfoGeometry.Commented
/- outer comment
   /- import DAG.NestedComment -/
-/
import InfoGeometry.One InfoGeometry.Two -- import InfoGeometry.InlineComment
public meta import all Agent.Three
def text := "import InfoGeometry.StringContents"
def js := "
  import Fake.JavaScript.Module
"
'''
    clean = lint.strip_lean_comments(source)
    imports = [module for line in clean.splitlines() for module in lint.imported_modules(line)]

    assert imports == ["InfoGeometry.One", "InfoGeometry.Two", "Agent.Three"]


def test_transitive_import_lint_walks_all_repo_imports_in_a_cycle(
    tmp_path: Path, monkeypatch, capsys
) -> None:
    monkeypatch.setattr(lint, "ROOT", tmp_path)
    lean_root = tmp_path / "lean"
    (tmp_path / "src").mkdir()
    source = lean_root / "InfoGeometry"
    source.mkdir(parents=True)
    seed = lean_root / "Seed.lean"
    seed.write_text(
        "import InfoGeometry.One InfoGeometry.Two\n"
        "public import Mathlib.ExternalToolchainOnly\n",
        encoding="utf-8",
    )
    (source / "One.lean").write_text("import InfoGeometry.Shared\n", encoding="utf-8")
    (source / "Two.lean").write_text("import InfoGeometry.Shared\n", encoding="utf-8")
    (source / "Shared.lean").write_text("import InfoGeometry.One\n", encoding="utf-8")

    # External namespaces are outside this repo-source closure check.
    monkeypatch.setattr("sys.argv", ["transitive_import_lint.py", "--source-root", "lean", str(seed)])

    assert lint.main() == 0
    assert "4 source modules visited" in capsys.readouterr().out


def test_transitive_import_lint_does_not_resolve_from_other_source_lane(
    tmp_path: Path, monkeypatch, capsys
) -> None:
    monkeypatch.setattr(lint, "ROOT", tmp_path)
    lean_root = tmp_path / "lean"
    src_root = tmp_path / "src"
    owner = lean_root / "InfoGeometry" / "Owner.lean"
    other_lane = src_root / "InfoGeometry" / "OnlyInSrc.lean"
    owner.parent.mkdir(parents=True)
    other_lane.parent.mkdir(parents=True)
    owner.write_text("import InfoGeometry.OnlyInSrc\n", encoding="utf-8")
    other_lane.write_text("def payload := True\n", encoding="utf-8")
    monkeypatch.setattr(
        "sys.argv",
        ["transitive_import_lint.py", "--source-root", "lean", str(owner)],
    )

    assert lint.main() == 1
    assert "unresolved transitive import `InfoGeometry.OnlyInSrc`" in capsys.readouterr().err


def test_transitive_import_lint_rejects_missing_explicit_seed(tmp_path: Path, monkeypatch, capsys) -> None:
    monkeypatch.setattr(lint, "ROOT", tmp_path)
    missing = tmp_path / "lean" / "InfoGeometry" / "Missing.lean"
    monkeypatch.setattr("sys.argv", ["transitive_import_lint.py", str(missing)])

    assert lint.main() == 1
    assert "missing import-lint seed" in capsys.readouterr().err
