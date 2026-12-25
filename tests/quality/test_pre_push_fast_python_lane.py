from __future__ import annotations

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

try:
    import yaml  # type: ignore[import-untyped]
except ImportError:  # pragma: no cover
    yaml = None


REPO_ROOT = Path(__file__).resolve().parents[2]
HOOK_SOURCE = REPO_ROOT / ".githooks" / "pre-push"
WORKFLOW_SOURCE = REPO_ROOT / ".github" / "workflows" / "python-fast-tests.yml"
FAST_RUNNER = REPO_ROOT / "scripts" / "quality" / "run_fast_python_tests.py"


class PrePushFastPythonLaneTests(unittest.TestCase):
    def test_pre_push_hook_exists_is_executable_and_passes_bash_syntax(self) -> None:
        self.assertTrue(HOOK_SOURCE.is_file(), f"Missing {HOOK_SOURCE}")
        mode = HOOK_SOURCE.stat().st_mode
        self.assertTrue(
            bool(mode & stat.S_IXUSR),
            ".githooks/pre-push must be executable by owner",
        )
        syntax = subprocess.run(
            ["bash", "-n", str(HOOK_SOURCE)],
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(syntax.returncode, 0, syntax.stderr)

    def test_pre_push_hook_wires_fast_lane_and_preserves_fail_closed_guards(self) -> None:
        text = HOOK_SOURCE.read_text(encoding="utf-8")
        self.assertIn("scripts/quality/run_fast_python_tests.py", text)
        self.assertIn("python3 scripts/quality/run_fast_python_tests.py", text)
        self.assertIn("scripts/quality/post_build_gate.sh --incremental", text)
        self.assertIn('git diff --quiet "$local_commit"', text)
        self.assertIn("upstream/main", text)
        self.assertIn("origin/main", text)
        self.assertTrue(FAST_RUNNER.is_file(), f"Missing {FAST_RUNNER}")

    def _init_hook_fixture_repo(
        self,
        root: Path,
        *,
        install_fast_runner: bool = True,
        fast_runner_exit: int = 0,
        create_tests_dir: bool = False,
    ) -> tuple[str, str, Path]:
        subprocess.run(["git", "init", "-q", "-b", "main", str(root)], check=True)
        subprocess.run(["git", "config", "user.name", "Hook Test"], cwd=root, check=True)
        subprocess.run(
            ["git", "config", "user.email", "hook-test@example.invalid"],
            cwd=root,
            check=True,
        )

        hook = root / ".githooks" / "pre-push"
        gate = root / "scripts" / "quality" / "post_build_gate.sh"
        owner = root / "lean" / "Owner.lean"
        grh = root / "integrations" / "grh" / "verify_sources.py"
        hook.parent.mkdir(parents=True, exist_ok=True)
        gate.parent.mkdir(parents=True, exist_ok=True)
        owner.parent.mkdir(parents=True, exist_ok=True)
        grh.parent.mkdir(parents=True, exist_ok=True)

        hook.write_text(HOOK_SOURCE.read_text(encoding="utf-8"), encoding="utf-8")
        hook.chmod(0o755)
        gate.write_text(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "printf 'gate:%s\\n' \"$*\" >> \"$EVENT_LOG\"\n",
            encoding="utf-8",
        )
        gate.chmod(0o755)
        grh.write_text("import sys\nsys.stdin.read()\n", encoding="utf-8")

        if install_fast_runner:
            runner = root / "scripts" / "quality" / "run_fast_python_tests.py"
            runner.write_text(
                "import os, sys\n"
                "from pathlib import Path\n"
                "Path(os.environ['EVENT_LOG']).open('a', encoding='utf-8').write('fast_python\\n')\n"
                f"raise SystemExit({fast_runner_exit})\n",
                encoding="utf-8",
            )
        if create_tests_dir:
            (root / "tests").mkdir(parents=True, exist_ok=True)
            (root / "tests" / ".keep").write_text("", encoding="utf-8")

        (root / "lakefile.lean").write_text("-- fixture\n", encoding="utf-8")
        (root / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
        owner.write_text("-- fixture\n", encoding="utf-8")
        (root / "payload.txt").write_text("v0\n", encoding="utf-8")
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        subprocess.run(["git", "commit", "-qm", "v0"], cwd=root, check=True)
        base = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=root,
            check=True,
            text=True,
            capture_output=True,
        ).stdout.strip()

        (root / "payload.txt").write_text("v1\n", encoding="utf-8")
        subprocess.run(["git", "commit", "-qam", "v1"], cwd=root, check=True)
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=root,
            check=True,
            text=True,
            capture_output=True,
        ).stdout.strip()
        event_log = root / "events.log"
        return base, head, event_log

    def _run_hook(self, root: Path, event_log: Path, updates: str) -> subprocess.CompletedProcess[str]:
        env = os.environ.copy()
        env["EVENT_LOG"] = str(event_log)
        return subprocess.run(
            [str(root / ".githooks" / "pre-push")],
            cwd=root,
            env=env,
            input=updates,
            text=True,
            capture_output=True,
            check=False,
        )

    def test_pre_push_runs_fast_python_tests_once_before_post_build_gate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, event_log = self._init_hook_fixture_repo(root)
            subprocess.run(
                ["git", "update-ref", "refs/remotes/origin/main", base],
                cwd=root,
                check=True,
            )
            zero = "0" * len(head)
            updates = (
                f"refs/heads/main {head} refs/heads/main {base}\n"
                f"refs/heads/topic {head} refs/heads/topic {zero}\n"
            )
            res = self._run_hook(root, event_log, updates)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            events = event_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(events[0], "fast_python")
            self.assertEqual(events.count("fast_python"), 1)
            self.assertEqual(
                events[1:],
                [f"gate:--incremental --base={base} --head={head}"],
            )

    def test_pre_push_blocks_push_and_skips_post_build_gate_on_fast_test_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, event_log = self._init_hook_fixture_repo(root, fast_runner_exit=1)
            res = self._run_hook(
                root,
                event_log,
                f"refs/heads/main {head} refs/heads/main {base}\n",
            )
            self.assertNotEqual(res.returncode, 0)
            events = event_log.read_text(encoding="utf-8").splitlines()
            self.assertEqual(events, ["fast_python"])

    def test_pre_push_fails_closed_if_tests_dir_present_without_fast_runner(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, event_log = self._init_hook_fixture_repo(
                root,
                install_fast_runner=False,
                create_tests_dir=True,
            )
            res = self._run_hook(
                root,
                event_log,
                f"refs/heads/main {head} refs/heads/main {base}\n",
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("missing scripts/quality/run_fast_python_tests.py", res.stderr)
            self.assertFalse(event_log.exists())

    def test_pre_push_skips_fast_lane_for_noop_and_deletion_pushes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, event_log = self._init_hook_fixture_repo(root)
            zero = "0" * len(head)

            noop = self._run_hook(root, event_log, "")
            self.assertEqual(noop.returncode, 0, noop.stderr)
            self.assertFalse(event_log.exists())

            deletion = self._run_hook(root, event_log, f"(delete) {zero} refs/heads/old {base}\n")
            self.assertEqual(deletion.returncode, 0, deletion.stderr)
            self.assertFalse(event_log.exists())

    def test_ci_workflow_valid_yaml_triggers_and_fast_python_command(self) -> None:
        self.assertTrue(WORKFLOW_SOURCE.is_file(), f"Missing {WORKFLOW_SOURCE}")
        raw = WORKFLOW_SOURCE.read_text(encoding="utf-8")

        self.assertIn("python3 scripts/quality/run_fast_python_tests.py", raw)
        for forbidden in ("elan", "lean-toolchain", "run_locked_lake_build", "run_locked_lean", "lake "):
            self.assertNotIn(
                forbidden,
                raw,
                f"Fast Python CI workflow must not invoke {forbidden!r}",
            )

        self.assertIsNotNone(yaml, "PyYAML is required to validate workflow YAML")
        data = yaml.safe_load(raw)
        self.assertIsInstance(data, dict)

        triggers = data.get("on") if "on" in data else data.get(True)
        self.assertIsInstance(triggers, dict, "Workflow must define 'on' triggers")
        for event in ("push", "pull_request"):
            self.assertIn(event, triggers, f"Missing {event} trigger")
            branches = triggers[event].get("branches", [])
            self.assertIsInstance(branches, list)
            covers_all = "**" in branches or "*" in branches
            self.assertTrue(
                "main" in branches or covers_all,
                f"{event} trigger must cover main: {branches}",
            )
            self.assertTrue(
                "mathlib-v4.36.0" in branches or covers_all,
                f"{event} trigger must cover mathlib-v4.36.0: {branches}",
            )
            self.assertIn("main", branches)
            self.assertIn("mathlib-v4.36.0", branches)

        jobs = data.get("jobs", {})
        self.assertIsInstance(jobs, dict)
        self.assertGreaterEqual(len(jobs), 1)

        found_python_311_plus = False
        found_fast_runner_step = False
        for job in jobs.values():
            steps = job.get("steps", [])
            for step in steps:
                if not isinstance(step, dict):
                    continue
                uses = str(step.get("uses", ""))
                if uses.startswith("actions/setup-python@"):
                    py_ver = str(step.get("with", {}).get("python-version", ""))
                    major_minor = tuple(int(p) for p in py_ver.split(".")[:2])
                    if major_minor >= (3, 11):
                        found_python_311_plus = True
                run_cmd = str(step.get("run", ""))
                if "python3 scripts/quality/run_fast_python_tests.py" in run_cmd:
                    found_fast_runner_step = True

        self.assertTrue(found_python_311_plus, "Workflow must set up Python 3.11+")
        self.assertTrue(
            found_fast_runner_step,
            "Workflow must invoke python3 scripts/quality/run_fast_python_tests.py",
        )


if __name__ == "__main__":
    unittest.main()
