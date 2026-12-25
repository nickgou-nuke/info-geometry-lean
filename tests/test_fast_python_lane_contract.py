#!/usr/bin/env python3
"""Contract checks ensuring the fast Python unittest lane never invokes Lean/Lake or build locks."""

from __future__ import annotations

import ast
from contextlib import redirect_stderr
import io
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2] if Path(__file__).resolve().parent.name != "tests" else Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.quality import run_fast_python_tests as fast_lane


FORBIDDEN_IMPORT_FRAGMENTS = (
    "compiler_bridge_client",
    "run_locked_lean",
    "run_locked_lake_build",
    "tools.build_lock",
    "lean_interact_wrapper",
    "torch",
    "scipy",
    "numpy",
    "arango",
    "pytest",
    "requests",
    "httpx",
)

FORBIDDEN_SUBPROCESS_TOKENS = ("lean", "lake")


def _module_to_path(mod_name: str) -> Path:
    return REPO_ROOT / (mod_name.replace(".", "/") + ".py")


def _imported_names(tree: ast.AST) -> list[str]:
    names: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            names.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for alias in node.names:
                names.append(f"{mod}.{alias.name}" if mod else alias.name)
    return names


def _subprocess_string_literals(tree: ast.AST) -> list[str]:
    """Collect literal string arguments passed directly to subprocess.* calls."""
    literals: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if isinstance(node.func.value, ast.Name) and node.func.value.id == "subprocess":
                for arg in node.args:
                    for sub in ast.walk(arg):
                        if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                            literals.append(sub.value)
    return literals


class FastPythonLaneContractTests(unittest.TestCase):
    def test_manifest_nonempty_unique_and_under_budget(self) -> None:
        modules = fast_lane.FAST_UNIT_MODULES
        self.assertGreaterEqual(len(modules), 10)
        self.assertEqual(len(modules), len(set(modules)), "Duplicate modules in FAST_UNIT_MODULES")
        self.assertLessEqual(fast_lane.DEFAULT_MAX_SECONDS, 10.0)

    def test_required_fast_modules_included_and_integration_excluded(self) -> None:
        manifest = set(fast_lane.FAST_UNIT_MODULES)
        for required in (
            "tests.test_egraph_and_gates_adversarial",
            "tests.test_proof_proxy_staged_gate_unittest",
            "tests.test_fast_python_lane_contract",
        ):
            self.assertIn(required, manifest)

        for excluded in (
            "tests.test_compiler_bridge_rpc",
            "tests.test_locked_lake_build",
            "tests.infra.test_env_stability",
            "tests.infra.test_proof_ngram_search",
        ):
            self.assertNotIn(excluded, manifest)
            self.assertIn(excluded, fast_lane.EXCLUDED_INTEGRATION_MODULES)

    def test_manifest_modules_exist_and_have_no_lean_lake_or_lock_usage(self) -> None:
        for mod_name in fast_lane.FAST_UNIT_MODULES:
            path = _module_to_path(mod_name)
            with self.subTest(module=mod_name):
                self.assertTrue(path.is_file(), f"Missing manifest module file: {path}")
                source = path.read_text(encoding="utf-8")
                tree = ast.parse(source, filename=str(path))

                imports = _imported_names(tree)
                self.assertTrue(
                    any(imp == "unittest" or imp.startswith("unittest.") for imp in imports),
                    f"{mod_name} must be unittest-based",
                )
                for imp in imports:
                    for forbidden in FORBIDDEN_IMPORT_FRAGMENTS:
                        self.assertNotIn(
                            forbidden,
                            imp,
                            f"{mod_name} imports forbidden dependency {imp!r}",
                        )

                if mod_name != "tests.test_fast_python_lane_contract":
                    self.assertNotRegex(
                        source,
                        r"/tmp/info-geometry-build\.lock|INFO_GEOMETRY_BUILD_LOCK|acquire_build_lock",
                        f"{mod_name} references build-lock primitives",
                    )

                for lit in _subprocess_string_literals(tree):
                    tokens = re.split(r"[\s/]+", lit.strip())
                    for forbidden_tok in FORBIDDEN_SUBPROCESS_TOKENS:
                        self.assertNotIn(
                            forbidden_tok,
                            tokens,
                            f"{mod_name} passes {forbidden_tok!r} to subprocess",
                        )

    def test_runner_script_never_invokes_lean_lake_or_build_lock(self) -> None:
        runner_path = REPO_ROOT / "scripts/quality/run_fast_python_tests.py"
        source = runner_path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(runner_path))
        imports = _imported_names(tree)
        for imp in imports:
            for forbidden in FORBIDDEN_IMPORT_FRAGMENTS + ("subprocess",):
                self.assertNotIn(forbidden, imp)
        self.assertNotIn("acquire_build_lock", source)

    def test_runner_fails_closed_on_empty_missing_or_invalid_budget(self) -> None:
        with self.assertRaises(ValueError):
            fast_lane.run_fast_suite(["tests.test_canonical_policy_lint"], max_seconds=0.0)
        with redirect_stderr(io.StringIO()):
            self.assertEqual(fast_lane.run_fast_suite([]), 1)
            self.assertEqual(fast_lane.run_fast_suite(["tests.nonexistent_module_xyz"]), 1)


if __name__ == "__main__":
    unittest.main()
