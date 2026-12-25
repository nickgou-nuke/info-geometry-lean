"""Tests for serialized Lean compiler and script invocations."""
from __future__ import annotations

import os
import subprocess
import tempfile
from pathlib import Path
from unittest.mock import patch

import pytest

from tools.infra import run_locked_lean


def test_script_mode_places_run_flag_before_source_file():
    assert run_locked_lean.build_lean_command(
        "/opt/lean/bin/lake", Path("lean/DAG/RawInfoTreeExport.lean"),
        ["lean/DAG/Basic.lean", "/tmp/out"], run_script=True,
    ) == [
        "/opt/lean/bin/lake", "env", "lean", "--run",
        "lean/DAG/RawInfoTreeExport.lean", "lean/DAG/Basic.lean", "/tmp/out",
    ]


def test_source_lane_selects_isolated_lake_workspace():
    assert run_locked_lean.build_lean_command(
        "lake", Path("src/InfoGeometry/Epistemology/Owner.lean"), [],
        lakefile="lakefile.src.lean",
    ) == [
        "lake", "--file", "lakefile.src.lean", "env", "lean",
        "src/InfoGeometry/Epistemology/Owner.lean",
    ]


def test_root_lean_path_precedes_dependency_paths_for_local_modules(tmp_path: Path):
    root_lib = str(tmp_path / ".lake" / "build" / "lib" / "lean")
    dependency_lib = str(
        tmp_path / "external_refs" / "homotopy-hypothesis-lean4" / ".lake" / "build" / "lib" / "lean"
    )
    cached = {
        "lean": "/opt/lean/bin/lean",
        "LEAN_PATH": os.pathsep.join([dependency_lib, root_lib]),
        "LD_LIBRARY_PATH": "",
        "PATH": "/usr/bin",
    }
    with patch.object(run_locked_lean, "resolve_cached_lean_env", return_value=cached):
        _, env = run_locked_lean._build_invocation(
            lake="lake",
            root=tmp_path,
            source_path=Path("lean/InfoGeometry.lean"),
            lean_args=[],
            run_script=False,
            lakefile=None,
            use_env_cache=True,
            caller_env=None,
        )

    assert env is not None
    assert env["LEAN_PATH"].split(os.pathsep) == [root_lib, dependency_lib]


def test_timeout_releases_shared_build_lock():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / "Main.lean"
        source.write_text("def main : IO Unit := pure ()\n", encoding="utf-8")
        lock = type("Lock", (), {"release": lambda self: setattr(self, "released", True)})()
        lock.released = False
        with (
            patch.object(run_locked_lean, "_validate_lake_workspace_integrity", return_value=None),
            patch.object(run_locked_lean, "acquire_build_lock", return_value=lock),
            patch.object(run_locked_lean.subprocess, "run",
                         side_effect=subprocess.TimeoutExpired("lake", 1)),
        ):
            with pytest.raises(subprocess.TimeoutExpired):
                run_locked_lean.execute_locked_lean(source, root=root, run_script=True)
        assert lock.released
