#!/usr/bin/env python3
"""Build and audit the native wiki arithmetic bridges without importing GRH.

Uses the existing native package, its unchanged pins, and the repository's
shared build lock. This focused check does not replace the publication gate.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PACKAGE = ROOT / "integrations/grh/native"
AUDIT = ROOT / "tests/WikiArithmeticBridgesAudit.lean"
OWNERS = (
    "InfoGeometry.Arithmetic.RealDoubledReadoutInverse",
    "InfoGeometry.Arithmetic.WeightedMangoldtLogCoordinates",
    "InfoGeometry.OperatorAlgebra.FiniteFrameVolume",
    "InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts",
)
SCOPE = "four native wiki arithmetic bridge owners"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ALLOWED_KINDS = frozenset(
    {"theorem", "definition", "opaque", "inductive", "constructor", "recursor", "quotient"}
)
DECLARATION_RECORD = "wiki_arithmetic_axiom_audit_declaration"
SUMMARY_RECORD = "wiki_arithmetic_axiom_audit_summary"
FAILURE_MARKER = "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE:"

sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "integrations/grh"))
from tools.build_lock import BuildLock, DEFAULT_BUILD_LOCK_PATH  # noqa: E402
from verify_sources import imports, verify  # noqa: E402


def source_scope() -> tuple[dict[str, str], list[str]]:
    """Record actual import closure, independently of namespace labels."""
    paths = {AUDIT, Path(__file__).resolve()}
    for path in paths:
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"Missing or linked audit/checker source: {path}")
    pending = list(OWNERS) + list(imports(AUDIT))
    seen: set[str] = set()
    mathlib: set[str] = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        if module == "Mathlib" or module.startswith("Mathlib."):
            mathlib.add(module)
            continue
        if module.split(".")[0] in {"Lean", "Init", "Std"}:
            continue
        if not module.startswith("InfoGeometry."):
            raise ValueError(f"Unsupported dependency in native owner closure: {module}")
        path = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"Missing or linked owner dependency: {path}")
        paths.add(path)
        pending.extend(imports(path))
    base = verify("native", checkouts=True)
    hashes = dict(base["source_sha256"])
    hashes.update({str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in paths})
    return hashes, sorted(mathlib)


def _string_list(value: object, field: str) -> list[str]:
    if not isinstance(value, list) or any(not isinstance(x, str) or not x for x in value):
        raise ValueError(f"Malformed {field}")
    if len(value) != len(set(value)):
        raise ValueError(f"Duplicate entries in {field}")
    return value


def check_audit(output: str) -> dict:
    """Accept only one complete, final, strictly typed four-owner audit.

    The caller invokes this only after recording a successful fresh Lean exit.
    This function validates the output, not the executable or source snapshot.
    """
    if FAILURE_MARKER in output:
        raise ValueError("Lean emitted an explicit wiki arithmetic audit failure")
    records: list[dict] = []
    for line in output.splitlines():
        stripped = line.strip()
        if not stripped.startswith("{"):
            continue
        try:
            value = json.loads(stripped)
        except json.JSONDecodeError as error:
            raise ValueError("Malformed audit JSON") from error
        if not isinstance(value, dict):
            raise ValueError("An audit record must be an object")
        record_type = value.get("record")
        if not isinstance(record_type, str) or record_type not in {DECLARATION_RECORD, SUMMARY_RECORD}:
            raise ValueError("Unknown audit record")
        records.append(value)
    summaries = [record for record in records if record["record"] == SUMMARY_RECORD]
    if len(summaries) != 1 or not records or records[-1] is not summaries[0]:
        raise ValueError("Expected exactly one final fresh Lean audit summary")
    summary = summaries[0]
    if summary.get("status") != "PASS" or summary.get("scope") != SCOPE:
        raise ValueError("Wrong audit status or environment scope")
    if _string_list(summary.get("modules"), "owner scope") != list(OWNERS):
        raise ValueError("Wrong or reordered audit owner scope")
    if set(_string_list(summary.get("axiom_whitelist"), "axiom whitelist")) != ALLOWED_AXIOMS:
        raise ValueError("Wrong audit axiom whitelist")
    declarations = [record for record in records if record["record"] == DECLARATION_RECORD]
    if (type(summary.get("declarations")) is not int
            or summary["declarations"] != len(declarations)):
        raise ValueError("Audited declaration count mismatch")
    counts = {owner: 0 for owner in OWNERS}
    names: set[str] = set()
    theorems = 0
    for record in declarations:
        name, owner = record.get("name"), record.get("module")
        if not isinstance(name, str) or not name or name in names:
            raise ValueError("Missing, malformed, or duplicate declaration name")
        if not isinstance(owner, str) or owner not in counts:
            raise ValueError(f"Unexpected owner for {name}")
        if record.get("unsafe") is not False or record.get("partial") is not False:
            raise ValueError(f"Unsafe, partial, or incomplete declaration: {name}")
        kind = record.get("kind")
        if not isinstance(kind, str) or kind not in ALLOWED_KINDS:
            raise ValueError(f"Prohibited declaration kind for {name}")
        axioms = _string_list(record.get("axioms"), f"axioms of {name}")
        if not set(axioms) <= ALLOWED_AXIOMS:
            raise ValueError(f"Disallowed axiom dependency: {name}")
        names.add(name)
        counts[owner] += 1
        theorems += kind == "theorem"
    owner_counts = summary.get("owner_counts")
    if (not isinstance(owner_counts, dict) or set(owner_counts) != set(OWNERS)
            or any(type(count) is not int or count <= 0 for count in owner_counts.values())
            or owner_counts != counts or not all(counts.values())):
        raise ValueError("Missing, empty, or inconsistent audited owner counts")
    if (type(summary.get("theorems")) is not int or summary["theorems"] != theorems
            or theorems == 0):
        raise ValueError("Missing or inconsistent theorem count")
    return summary


def _wait_without_terminating(process: subprocess.Popen) -> tuple[int, BaseException | None]:
    """Wait to completion before forwarding an interruption to the lock owner.

    Output is already redirected to a regular file, so the child cannot block
    on an undrained pipe while the parent waits. No kill/terminate is issued.
    Retain the first interruption if another arrives while waiting.
    """
    interruption: BaseException | None = None
    while True:
        try:
            return process.wait(), interruption
        except BaseException as error:
            if interruption is None:
                interruption = error


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Pinned native Lake executable")
    parser.add_argument("--cache", action="store_true", help="Fetch only required pinned Mathlib caches")
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    if os.environ.get("LEAN_PATH") or os.environ.get("LEAN_SRC_PATH"):
        parser.error("Unset LEAN_PATH and LEAN_SRC_PATH; Lake must establish the pinned environment")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.threads)
    evidence = ROOT / "integrations/grh/artifacts/wiki-arithmetic"
    evidence.mkdir(parents=True, exist_ok=True)
    report: dict = {"status": "RUNNING", "owners": list(OWNERS), "commands": []}

    def save() -> None:
        (evidence / "validation.json").write_text(json.dumps(report, indent=2) + "\n")

    def run(arguments: list[str], name: str, lock: BuildLock) -> str:
        command = [args.lake, *arguments]
        print("[wiki-arithmetic] " + " ".join(command), flush=True)
        log = evidence / (name + ".log")
        with log.open("w", encoding="utf-8") as stream:
            process = subprocess.Popen(command, cwd=PACKAGE, env=env, stdout=stream,
                                       stderr=subprocess.STDOUT, pass_fds=(lock.fileno(),),
                                       start_new_session=True)
            code, interruption = _wait_without_terminating(process)
        command_record = {"command": command, "exit_code": code}
        if interruption is not None:
            command_record["interrupted"] = True
        report["commands"].append(command_record)
        save()
        if interruption is not None:
            raise interruption
        output = log.read_text(encoding="utf-8")
        print(output[-12000:], flush=True)
        if code:
            raise ValueError(f"{name} failed with exit {code}; see {log}")
        return output

    try:
        print(f"Waiting for shared build lock: {DEFAULT_BUILD_LOCK_PATH}", flush=True)
        with BuildLock(DEFAULT_BUILD_LOCK_PATH, f"wiki-arithmetic:{os.getpid()}", block=True) as lock:
            # A queued or interrupted waiter must not overwrite another run's evidence.
            report["started_utc"] = datetime.now(timezone.utc).isoformat()
            save()
            try:
                before, roots = source_scope()
                report["source_sha256"] = before
                version = run(["env", "lean", "--version"], "version", lock)
                if re.search(r"\bversion 4\.34\.1(?:,|\s|\))", version) is None:
                    raise ValueError("The executable is not the pinned Lean 4.34.1")
                if args.cache:
                    run(["exe", "cache", "get", *roots], "cache", lock)
                run(["--rehash", "build", *OWNERS], "build", lock)
                output = run(["env", "lean", "--tstack=400000", "-DmaxHeartbeats=4000000",
                              "../../../tests/WikiArithmeticBridgesAudit.lean"], "axioms", lock)
                report["audit"] = check_audit(output)
                after, _ = source_scope()
                report["source_sha256_after"] = after
                if before != after:
                    raise ValueError("Source/configuration changed during validation")
                report["status"] = "PASS"
                report["finished_utc"] = datetime.now(timezone.utc).isoformat()
                save()
            except BaseException as error:
                # The child has been waited out before reaching here. Record
                # failure before releasing the lock or admitting another run.
                report.update(status="FAIL", reason=f"{type(error).__name__}: {error}",
                              finished_utc=datetime.now(timezone.utc).isoformat())
                if isinstance(error, KeyboardInterrupt):
                    report["interrupted"] = True
                save()
                raise
        print("Native wiki arithmetic owner build and fresh axiom audit passed.")
        return 0
    except KeyboardInterrupt:
        print("Validation interrupted; any active child was allowed to finish.", file=sys.stderr)
        return 130
    except (OSError, ValueError, KeyError) as error:
        print(str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
