#!/usr/bin/env python3
"""Pure-Python unittest suite for tools/quality/proof_proxy_staged_gate.py."""

from __future__ import annotations

from contextlib import redirect_stderr
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.quality import proof_proxy_staged_gate as gate


EXPECTED_HEADER = (
    "/-\n"
    "Copyright (c) 2026 InfoGeometry Authors. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: InfoGeometry Engine Contributors\n"
    "-/\n"
)


class ProofProxyStagedGateUnitTests(unittest.TestCase):
    def _init_repo(self) -> Path:
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        root = Path(td.name)
        self._git(root, "init", "-q")
        self._git(root, "config", "user.email", "gate-unittest@example.invalid")
        self._git(root, "config", "user.name", "Gate Unittest")
        (root / "seed.txt").write_text("seed\n", encoding="utf-8")
        self._git(root, "add", "seed.txt")
        self._git(root, "commit", "-qm", "seed")
        return root

    @staticmethod
    def _git(cwd: Path, *args: str, env: dict[str, str] | None = None) -> str:
        res = subprocess.run(
            ["git", *args],
            cwd=cwd,
            env=env,
            check=True,
            capture_output=True,
            text=True,
        )
        return res.stdout

    def _run_main_in(self, repo: Path, argv: list[str] | None = None) -> tuple[int, str]:
        orig_cwd = Path.cwd()
        err_buf = io.StringIO()
        os.chdir(repo)
        try:
            with redirect_stderr(err_buf):
                rc = gate.main(argv)
        finally:
            os.chdir(orig_cwd)
        return rc, err_buf.getvalue()

    def test_copyright_header_contract(self) -> None:
        self.assertEqual(gate.REQUIRED_LEAN_COPYRIGHT_HEADER, EXPECTED_HEADER)
        self.assertEqual(
            gate.check_text("Owner.lean", EXPECTED_HEADER + "theorem ok : True := trivial\n"),
            [],
        )
        missing = gate.check_text("Owner.lean", "-- missing header\ntheorem ok : True := trivial\n")
        self.assertEqual(len(missing), 1)
        self.assertIn("missing or malformed required InfoGeometry copyright and license header", missing[0])

        wrong_license = gate.check_text(
            "Owner.lean",
            EXPECTED_HEADER.replace("Apache 2.0", "MIT") + "theorem ok : True := trivial\n",
        )
        self.assertEqual(len(wrong_license), 1)
        self.assertIn("missing or malformed required InfoGeometry copyright and license header", wrong_license[0])

    def test_active_index_cache_lifecycle(self) -> None:
        repo = self._init_repo()
        cache = gate.ActiveIndexCache(repo)
        self.assertTrue(cache.still_current())

        index_path = repo / self._git(repo, "rev-parse", "--git-path", "index").strip()
        st = index_path.stat()
        os.utime(index_path, ns=(st.st_atime_ns, st.st_mtime_ns + 1_000_000))
        self.assertTrue(cache.still_current())

        (repo / "seed.txt").write_text("mutated\n", encoding="utf-8")
        self._git(repo, "add", "seed.txt")
        self.assertFalse(cache.still_current())

        with patch.dict(os.environ, {"GIT_INDEX_FILE": str(repo / "no-such-index")}):
            bad_cache = gate.ActiveIndexCache(repo)
            self.assertFalse(bad_cache.still_current())

    def test_imported_source_consistency_and_materialization(self) -> None:
        repo = self._init_repo()
        imported = repo / "lean" / "Fixture" / "Imported.lean"
        imported.parent.mkdir(parents=True)
        indexed_text = "theorem imported_owner : True := trivial\n"
        imported.write_text(indexed_text, encoding="utf-8")
        self._git(repo, "add", "lean/Fixture/Imported.lean")
        self._git(repo, "commit", "-qm", "add imported")

        owner_src = "import Fixture.Imported\ntheorem local_owner : True := trivial\n"
        cache = gate.ActiveIndexCache(repo)
        self.assertEqual(gate.imported_source_index_mismatches(owner_src, repo, cache), [])

        snap = repo / "snapshot"
        self.assertEqual(gate.materialize_indexed_imports(owner_src, repo, snap, cache), [])
        self.assertEqual((snap / "lean" / "Fixture" / "Imported.lean").read_text(encoding="utf-8"), indexed_text)

        imported.write_text("axiom unstaged_edit : True\n", encoding="utf-8")
        mismatches = gate.imported_source_index_mismatches(owner_src, repo)
        self.assertTrue(any("lean/Fixture/Imported.lean" in m for m in mismatches))

        imported.unlink()
        missing_mismatches = gate.imported_source_index_mismatches(owner_src, repo)
        self.assertTrue(any("missing from worktree" in m for m in missing_mismatches))

    def test_git_commit_only_index_and_symlink_import_rejected(self) -> None:
        repo = self._init_repo()
        imported = repo / "lean" / "Fixture" / "Imported.lean"
        imported.parent.mkdir(parents=True)
        imported.write_text("theorem imported_owner : True := trivial\n", encoding="utf-8")
        self._git(repo, "add", "lean/Fixture/Imported.lean")
        self._git(repo, "commit", "-qm", "add imported")

        imported.write_text("theorem imported_owner : True := by exact True.intro\n", encoding="utf-8")
        self._git(repo, "add", "lean/Fixture/Imported.lean")
        owner_src = EXPECTED_HEADER + "import Fixture.Imported\ntheorem local_owner : True := trivial\n"
        (repo / "Owner.lean").write_text(owner_src, encoding="utf-8")

        only_index = repo / "only.index"
        env = dict(os.environ)
        env["GIT_INDEX_FILE"] = str(only_index)
        self._git(repo, "read-tree", "HEAD", env=env)
        self._git(repo, "add", "Owner.lean", env=env)
        with patch.dict(os.environ, {"GIT_INDEX_FILE": str(only_index)}):
            mismatches = gate.imported_source_index_mismatches(owner_src, repo)
        self.assertTrue(any("worktree differs from active index" in m for m in mismatches))

        outside = repo / "outside.lean"
        outside.write_text("theorem outside : True := trivial\n", encoding="utf-8")
        imported.unlink()
        imported.symlink_to(outside)
        self._git(repo, "add", "lean/Fixture/Imported.lean")
        self._git(repo, "commit", "-qm", "symlink imported")
        sym_mismatches = gate.imported_source_index_mismatches("import Fixture.Imported\n", repo)
        self.assertTrue(any("may not be symlinks" in m for m in sym_mismatches))

    def test_staged_gate_blocks_vacuous_prop_scalar_surrogate_and_debt_burial(self) -> None:
        repo = self._init_repo()
        owner = repo / "Owner.lean"

        owner.write_text(EXPECTED_HEADER + "def UnrelatedInvariant : Prop := True\n", encoding="utf-8")
        self._git(repo, "add", "Owner.lean")
        rc, err = self._run_main_in(repo)
        self.assertEqual(rc, 1)
        self.assertIn("OpenGauss T4", err)

        owner.write_text(
            EXPECTED_HEADER + "structure CarrierData where\n  tr_left : Float\n  detRight : Float\n",
            encoding="utf-8",
        )
        self._git(repo, "add", "Owner.lean")
        rc, err = self._run_main_in(repo)
        self.assertEqual(rc, 1)
        self.assertIn("OpenGauss T16", err)

        owner.write_text(
            EXPECTED_HEADER + "theorem old_owner : True := trivial\ntheorem kept : True := trivial\n",
            encoding="utf-8",
        )
        self._git(repo, "add", "Owner.lean")
        self._git(repo, "commit", "-qm", "clean owner")

        owner.write_text(
            EXPECTED_HEADER
            + "/-!\n"
            + "The previous contradictory rank-five pairing interface is not needed here.\n"
            + "-/\n"
            + "theorem kept : True := by\n"
            + '  sorry -- "quoted comment cannot bypass sorry scan"\n',
            encoding="utf-8",
        )
        self._git(repo, "add", "Owner.lean")
        rc, err = self._run_main_in(repo, ["Owner.lean"])
        self.assertEqual(rc, 1)
        self.assertIn("staged deletion of Lean declarations with natural-language debt comments", err)
        self.assertIn("staged forbidden placeholder", err)

    def test_aggregate_prop_constructors_distinguishes_bundle_from_predicate(self) -> None:
        bundle_src = (
            "structure Output : Prop where\n"
            "  first_claim : FirstClaim\n"
            "  second_claim : SecondClaim\n\n"
            "theorem assemble_output : Output where\n"
            "  first_claim := first_claim_proved\n"
            "  second_claim := second_claim_proved\n"
        )
        self.assertEqual(
            gate.aggregate_prop_constructors(bundle_src),
            [("Output", "theorem assemble_output : Output where")],
        )

        predicate_src = (
            "structure IsDrazinOperator (A D : R) (k : Nat) : Prop where\n"
            "  drazin_one : D * A * D = D\n"
            "  comm : A * D = D * A\n"
            "  index_law : A ^ (k + 1) * D = A ^ k\n"
        )
        self.assertEqual(gate.aggregate_prop_constructors(predicate_src), [])

    def test_exponential_tactics_hunk_checks(self) -> None:
        hits = gate.check_exponential_tactics_hunk(
            "lean/Bad.lean",
            [(1, "  fin_cases i <;>"), (2, "    decide")],
        )
        self.assertTrue(hits)
        self.assertEqual(
            gate.check_exponential_tactics_hunk(
                "lean/Clean.lean",
                [(1, "/- simp_all\n"), (2, "   decide -/"), (3, 'def s := "native_decide"')],
            ),
            [],
        )


if __name__ == "__main__":
    unittest.main()
