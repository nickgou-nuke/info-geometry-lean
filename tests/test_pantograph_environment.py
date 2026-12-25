from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace

from tools.infra.pantograph_environment import build_lean_context_manifest


def test_context_manifest_expands_transitive_olean_imports(tmp_path: Path) -> None:
    root = tmp_path / "repo"
    source = root / "lean" / "Demo" / "Main.lean"
    source.parent.mkdir(parents=True)
    source.write_text("import Demo.Dep\n", encoding="utf-8")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.test\n", encoding="utf-8")
    (root / "lakefile.lean").write_text("package demo\n", encoding="utf-8")
    (root / "lake-manifest.json").write_text('{"packages":[]}\n', encoding="utf-8")

    build_lib = root / ".lake" / "build" / "lib" / "lean" / "Demo"
    toolchain_lib = root / "toolchain" / "lib" / "lean"
    dep = build_lib / "Dep.olean"
    transitive = build_lib / "Transitive.olean"
    target = build_lib / "Main.olean"
    init = toolchain_lib / "Init.olean"
    for path in (dep, transitive, target, init):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(path.name.encode())

    direct_deps = {"Demo.Dep": (transitive,), "Demo.Transitive": (init,), "Init": ()}

    def runner(args, *, cwd, check, capture_output, text, input=None):
        if args == ["lake", "env", "lean", "--deps", str(source)]:
            stdout = f"{dep}\n"
        elif args == ["lake", "env", "lean", "--print-libdir"]:
            stdout = str(toolchain_lib.parent)
        elif args == ["lake", "env", "lean", "--version"]:
            stdout = "Lean test"
        elif args == ["lake", "--version"]:
            stdout = "Lake test"
        elif args == ["lake", "env", "lean", "--deps", "--stdin"]:
            modules = [line.removeprefix("import ").strip() for line in input.splitlines()]
            stdout = "\n".join(str(path) for module in modules for path in direct_deps[module])
        else:
            raise AssertionError(f"unexpected command: {args}")
        return SimpleNamespace(returncode=0, stdout=stdout, stderr="")

    manifest = build_lean_context_manifest(root, source, runner=runner)
    inputs = {item["path"] for item in manifest["sourceLeanOleans"]}
    assert "project:.lake/build/lib/lean/Demo/Dep.olean" in inputs
    assert "project:.lake/build/lib/lean/Demo/Transitive.olean" in inputs
    assert "project:.lake/build/lib/lean/Demo/Main.olean" in inputs
    assert any(item.endswith("Init.olean") for item in inputs)
