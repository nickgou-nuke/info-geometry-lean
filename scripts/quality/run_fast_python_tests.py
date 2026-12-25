#!/usr/bin/env python3
"""Fast pure-Python unittest lane runner (no Lean, Lake, or build-lock access)."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import sys
import time
import unittest
from typing import Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
SRC_ROOT = REPO_ROOT / "src"
DEFAULT_MAX_SECONDS = 10.0

# Curated deterministic manifest of stdlib-only pure-Python unittest modules.
# Modules invoking Lean/Lake, acquiring /tmp/info-geometry-build.lock, or
# requiring torch/scipy/numpy/arango/pytest are intentionally excluded.
FAST_UNIT_MODULES: tuple[str, ...] = (
    # Gates, linters, schemas, and e-graph contracts
    "tests.test_egraph_and_gates_adversarial",
    "tests.test_ingest_kernel_equivalence_certificates",
    "tests.test_proof_proxy_staged_gate_unittest",
    "tests.test_fast_python_lane_contract",
    "tests.test_axiom_audit_scanner",
    "tests.test_canonical_policy_lint",
    "tests.test_check_vacuity_policy",
    "tests.test_semantic_vacuity_examples",
    "tests.test_statement_fidelity_gate",
    "tests.test_vacuity_planner",
    "tests.test_proof_runtime_trust",
    "tests.test_audit_constructivity",
    "tests.test_reviewed_source_paths",
    "tests.test_reviewed_audit_source",
    "tests.test_operator_geometry_audit_scope",
    "tests.test_ci_bootstrap",
    "tests.test_counterexample_inventory",
    # DAG, ontology, and graph support contracts
    "tests.test_decl_graph_generation",
    "tests.test_decl_graph_receipt_integrity",
    "tests.test_decl_graph_support",
    "tests.test_astaql_sorry_equivalents",
    "tests.test_ontology_bundle",
    "tests.test_ontology_relationship_identity",
    "tests.test_ontology_term_integrity",
    "tests.test_query_unification_path",
    "tests.test_refresh_blueprint_tags",
    "tests.test_repository_dna_character_tree",
    "tests.test_repository_evolution_render",
    "tests.test_representation_depth_export",
    "tests.test_route_certificate",
    # Pure-Python mathematical, wiki, engram, and ngram unit tests
    "tests.test_attention_polytope",
    "tests.test_certified_caratheodory",
    "tests.test_native_matrix_witness",
    "tests.test_opengauss_existential_witness",
    "tests.python.test_wiki_arithmetic_audit",
    "tests.infra.test_engram_css",
    "tests.infra.test_engram_golay",
    "tests.infra.test_engram_pair_walk",
    "tests.infra.test_monitor_evidence",
    "tests.infra.test_proof_ngram",
    "tests.infra.test_proof_ngram_balance",
    "tests.infra.test_proof_ngram_pantograph",
)

EXCLUDED_INTEGRATION_MODULES: frozenset[str] = frozenset(
    {
        "tests.test_compiler_bridge_rpc",
        "tests.test_locked_lake_build",
        "tests.infra.test_env_stability",
        "tests.infra.test_proof_ngram_search",
    }
)


def configure_pythonpath() -> None:
    for entry in (str(SRC_ROOT), str(REPO_ROOT)):
        if entry not in sys.path:
            sys.path.insert(0, entry)
    existing = os.environ.get("PYTHONPATH", "")
    parts = [p for p in existing.split(os.pathsep) if p]
    desired = [str(REPO_ROOT), str(SRC_ROOT)]
    merged = desired + [p for p in parts if p not in desired]
    os.environ["PYTHONPATH"] = os.pathsep.join(merged)


def run_fast_suite(
    modules: Sequence[str] = FAST_UNIT_MODULES,
    *,
    max_seconds: float = DEFAULT_MAX_SECONDS,
    verbosity: int = 1,
    failfast: bool = False,
) -> int:
    if max_seconds <= 0:
        raise ValueError(f"max_seconds must be positive, got {max_seconds}")
    if not modules:
        print("[fast-python-tests] FAIL: module manifest is empty", file=sys.stderr)
        return 1

    configure_pythonpath()
    os.chdir(REPO_ROOT)

    start = time.monotonic()
    loader = unittest.TestLoader()
    combined = unittest.TestSuite()
    import_errors: list[str] = []
    empty_modules: list[str] = []

    for mod_name in modules:
        try:
            sub = loader.loadTestsFromName(mod_name)
        except Exception as exc:
            import_errors.append(f"{mod_name}: {type(exc).__name__}: {exc}")
            continue
        if loader.errors:
            import_errors.extend(loader.errors)
            loader.errors.clear()
        if sub.countTestCases() == 0:
            empty_modules.append(mod_name)
            continue
        combined.addTest(sub)

    if import_errors:
        print("[fast-python-tests] FAIL: module import/load errors:", file=sys.stderr)
        for err in import_errors:
            print(f"  {err}", file=sys.stderr)
        return 1

    if empty_modules:
        print("[fast-python-tests] FAIL: modules yielded 0 tests:", file=sys.stderr)
        for mod_name in empty_modules:
            print(f"  {mod_name}", file=sys.stderr)
        return 1

    if combined.countTestCases() == 0:
        print("[fast-python-tests] FAIL: combined test suite has 0 tests", file=sys.stderr)
        return 1

    runner = unittest.TextTestRunner(verbosity=verbosity, failfast=failfast)
    result = runner.run(combined)
    elapsed = time.monotonic() - start

    if result.testsRun == 0:
        print("[fast-python-tests] FAIL: 0 tests executed", file=sys.stderr)
        return 1
    if not result.wasSuccessful():
        print(
            f"[fast-python-tests] FAIL: testsRun={result.testsRun} "
            f"failures={len(result.failures)} errors={len(result.errors)} "
            f"elapsed={elapsed:.3f}s",
            file=sys.stderr,
        )
        return 1
    if result.skipped:
        print(
            f"[fast-python-tests] FAIL: fast lane forbids skipped tests "
            f"(skipped={len(result.skipped)})",
            file=sys.stderr,
        )
        return 1
    if elapsed > max_seconds:
        print(
            f"[fast-python-tests] FAIL: elapsed {elapsed:.3f}s exceeded "
            f"ceiling {max_seconds:.2f}s",
            file=sys.stderr,
        )
        return 1

    print(
        f"[fast-python-tests] PASS modules={len(modules)} tests={result.testsRun} "
        f"skipped=0 elapsed={elapsed:.3f}s ceiling={max_seconds:.1f}s"
    )
    return 0


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="List manifest modules and exit")
    parser.add_argument(
        "--max-seconds",
        type=float,
        default=DEFAULT_MAX_SECONDS,
        help=f"Wall-clock ceiling in seconds (default: {DEFAULT_MAX_SECONDS})",
    )
    parser.add_argument("-v", "--verbose", action="store_true", help="Verbose unittest output")
    parser.add_argument("-q", "--quiet", action="store_true", help="Minimal unittest output")
    parser.add_argument("--failfast", action="store_true", help="Stop on first failure")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    if args.list:
        for mod_name in FAST_UNIT_MODULES:
            print(mod_name)
        return 0
    verbosity = 2 if args.verbose else 0 if args.quiet else 1
    return run_fast_suite(
        FAST_UNIT_MODULES,
        max_seconds=args.max_seconds,
        verbosity=verbosity,
        failfast=args.failfast,
    )


if __name__ == "__main__":
    raise SystemExit(main())
