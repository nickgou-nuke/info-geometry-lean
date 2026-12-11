"""Synthetic parser/process regressions, not evidence of Lean proof validation.

These tests never start a compiler or acquire a build lock. Run separately
after the active repository validation command has finished.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.quality import verify_wiki_arithmetic_bridges as audit  # noqa: E402


def evidence() -> list[dict]:
    declarations = [
        {"record": audit.DECLARATION_RECORD, "name": f"{owner}.example_{i}",
         "module": owner, "kind": "theorem", "unsafe": False, "partial": False,
         "axioms": ["propext", "Classical.choice", "Quot.sound"]}
        for i, owner in enumerate(audit.OWNERS)
    ]
    return declarations + [
        {"record": audit.SUMMARY_RECORD, "status": "PASS", "scope": audit.SCOPE,
         "modules": list(audit.OWNERS), "declarations": len(declarations),
         "theorems": len(declarations), "owner_counts": {owner: 1 for owner in audit.OWNERS},
         "axiom_whitelist": ["propext", "Classical.choice", "Quot.sound"]}
    ]


def render(records: list[dict]) -> str:
    return "\n".join(json.dumps(record) for record in records) + "\n"


class AuditParserTests(unittest.TestCase):
    def rejects(self, records: list[dict]) -> None:
        with self.assertRaises(ValueError):
            audit.check_audit(render(records))

    def test_complete_scope_is_accepted(self) -> None:
        records = evidence()
        self.assertEqual(audit.check_audit(render(records)), records[-1])

    def test_private_generated_names_and_whitespace(self) -> None:
        records = evidence()
        records[0]["name"] = "_private.NativeOwner.0.internal_match_1"
        text = "Lean warning: unrelated diagnostic\n" + "\n".join(
            "  " + json.dumps(record) + "  " for record in records)
        self.assertEqual(audit.check_audit(text)["declarations"], len(audit.OWNERS))

    def test_missing_duplicate_or_nonfinal_summary(self) -> None:
        records = evidence()
        for bad in (records[:-1], records + [records[-1]],
                    [records[-1], *records[:-1]]):
            with self.subTest(bad=bad):
                self.rejects(bad)

    def test_unknown_or_malformed_record_is_not_ignored(self) -> None:
        records = evidence()
        for unknown in ("unknown", None, []):
            with self.subTest(unknown=unknown):
                self.rejects([{"record": unknown}, *records])
                self.rejects(records + [{"record": unknown}])

    def test_explicit_failure_or_malformed_json(self) -> None:
        text = render(evidence())
        for suffix in (audit.FAILURE_MARKER + " rejected", "{bad json"):
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                audit.check_audit(text + suffix)

    def test_wrong_status_or_scope(self) -> None:
        for field, value in (("status", "FAIL"), ("scope", "integration"), ("scope", None)):
            with self.subTest(field=field, value=value):
                records = evidence()
                records[-1][field] = value
                self.rejects(records)

    def test_owner_scope_must_be_exact_and_unique(self) -> None:
        for owners in (list(audit.OWNERS[:-1]), list(reversed(audit.OWNERS)),
                       [*audit.OWNERS, audit.OWNERS[0]], "not a list"):
            with self.subTest(owners=owners):
                records = evidence()
                records[-1]["modules"] = owners
                self.rejects(records)

    def test_names_must_be_nonempty_strings_and_unique(self) -> None:
        for name in (None, "", 17, {}, evidence()[1]["name"]):
            with self.subTest(name=name):
                records = evidence()
                records[0]["name"] = name
                self.rejects(records)

    def test_unknown_or_malformed_declaration_owner(self) -> None:
        for owner in ("InfoGeometry.Unexpected", None, []):
            with self.subTest(owner=owner):
                records = evidence()
                records[0]["module"] = owner
                self.rejects(records)

    def test_rejects_axioms_unsafe_partial_and_unknown_kinds(self) -> None:
        for field, value in (("kind", "axiom"), ("kind", "unchecked"),
                             ("kind", None), ("unsafe", True), ("partial", True),
                             ("unsafe", 0), ("partial", None)):
            with self.subTest(field=field, value=value):
                records = evidence()
                records[0][field] = value
                self.rejects(records)

    def test_disallowed_or_malformed_axiom_lists(self) -> None:
        for axioms in (["sorryAx"], ["Custom.assumption"], ["Lean.ofReduceBool"],
                       ["propext", "propext"], "propext", [None], None):
            with self.subTest(axioms=axioms):
                records = evidence()
                records[0]["axioms"] = axioms
                self.rejects(records)

    def test_allowlist_is_exact_and_unique(self) -> None:
        for allowed in (["propext"], ["propext", "Classical.choice", "Quot.sound", "sorryAx"],
                        ["propext", "Classical.choice", "Quot.sound", "propext"], None):
            with self.subTest(allowed=allowed):
                records = evidence()
                records[-1]["axiom_whitelist"] = allowed
                self.rejects(records)

    def test_summary_integer_counts_are_strict(self) -> None:
        for field in ("declarations", "theorems"):
            for value in (True, 4.0, "4", -1, 0):
                with self.subTest(field=field, value=value):
                    records = evidence()
                    records[-1][field] = value
                    self.rejects(records)

    def test_owner_counts_are_strict_and_complete(self) -> None:
        for value in (True, 1.0, "1", 0, 2):
            with self.subTest(value=value):
                records = evidence()
                records[-1]["owner_counts"][audit.OWNERS[0]] = value
                self.rejects(records)
        records = evidence()
        del records[-1]["owner_counts"][audit.OWNERS[0]]
        self.rejects(records)

    def test_empty_owner_or_no_theorem_is_rejected(self) -> None:
        records = evidence()[1:]
        records[-1]["declarations"] -= 1
        records[-1]["theorems"] -= 1
        records[-1]["owner_counts"][audit.OWNERS[0]] = 0
        self.rejects(records)
        records = evidence()
        for record in records[:-1]:
            record["kind"] = "definition"
        records[-1]["theorems"] = 0
        self.rejects(records)

    def test_missing_required_fields(self) -> None:
        for field in ("name", "module", "kind", "unsafe", "partial", "axioms"):
            with self.subTest(field=field):
                records = evidence()
                del records[0][field]
                self.rejects(records)


class WaitWithoutTerminationTests(unittest.TestCase):
    class Process:
        def __init__(self, outcomes: list):
            self.outcomes = list(outcomes)
            self.wait_calls = 0

        def wait(self) -> int:
            self.wait_calls += 1
            result = self.outcomes.pop(0)
            if isinstance(result, BaseException):
                raise result
            return result

        def kill(self) -> None:
            raise AssertionError("Child must not be killed")

        def terminate(self) -> None:
            raise AssertionError("Child must not be terminated")

    def test_normal_completion(self) -> None:
        process = self.Process([0])
        self.assertEqual(audit._wait_without_terminating(process), (0, None))
        self.assertEqual(process.wait_calls, 1)

    def test_interruption_waits_for_child_completion(self) -> None:
        interruption = KeyboardInterrupt()
        process = self.Process([interruption, 0])
        code, error = audit._wait_without_terminating(process)
        self.assertEqual(code, 0)
        self.assertIs(error, interruption)
        self.assertEqual(process.wait_calls, 2)

    def test_repeated_interruptions_preserve_first_and_wait(self) -> None:
        interruption = KeyboardInterrupt()
        process = self.Process([interruption, KeyboardInterrupt(), 2])
        code, error = audit._wait_without_terminating(process)
        self.assertEqual(code, 2)
        self.assertIs(error, interruption)
        self.assertEqual(process.wait_calls, 3)

    def test_other_parent_exception_does_not_kill_child(self) -> None:
        interruption = RuntimeError("parent interruption")
        process = self.Process([interruption, 0])
        code, error = audit._wait_without_terminating(process)
        self.assertEqual(code, 0)
        self.assertIs(error, interruption)


if __name__ == "__main__":
    unittest.main()
