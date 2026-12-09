"""Operational regressions: version collisions, dirty state, bounded reads, MCP."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.infra import lean_federation as federation
from tools.infra.lean_federation_mcp import Server, TOOLS


class FederationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = federation.load_catalog()
        cls.rows = {r["id"]: r for r in cls.catalog["repositories"]}

    def test_stable_cohort_is_only_candidate(self):
        result = federation.profile_report(self.catalog, "stable-4.36")
        self.assertEqual(result["status"], "candidate")
        self.assertFalse(result["build_verified"])
        self.assertTrue(all(not r["conflicts"] for r in result["comparisons"]))

    def test_source_migration_is_not_already_compatible(self):
        result = federation.compare(self.rows["infogeometry"], self.rows["paperlib"])
        self.assertEqual(result["status"], "conflict")
        self.assertEqual(result["conflicts"][0]["kind"], "toolchain")
        self.assertIn("InfoGeometryCore", result["unresolved_packages"])

    def test_root_versus_transitive_pin_collision(self):
        result = federation.compare(self.rows["cslib-current"], self.rows["frontier-current"])
        self.assertEqual(result["status"], "conflict")
        self.assertIn("cslib", [r.get("package") for r in result["conflicts"]])

    def test_url_or_subdirectory_change_is_not_same_package(self):
        altered = copy.deepcopy(self.rows["physlib"])
        altered["dependencies"][0]["subDir"] = "different-package"
        self.assertEqual(federation.compare(self.rows["paperlib"], altered)["status"], "conflict")

    def test_dirty_source_is_unresolved(self):
        altered = dict(self.rows["physlib"], dirty_source_count=1)
        self.assertEqual(federation.compare(self.rows["paperlib"], altered)["status"], "unresolved")

    def test_catalog_rejects_mutable_git_ref(self):
        bad = copy.deepcopy(self.catalog)
        bad["repositories"][0]["commit"] = "main"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "catalog.json"
            path.write_text(json.dumps(bad))
            with self.assertRaises(ValueError):
                federation.load_catalog(path)

    def test_plan_is_read_only_and_bootstrap_refuses_existing(self):
        with tempfile.TemporaryDirectory() as tmp:
            workspace = Path(tmp) / "future"
            plan = federation.plan(self.catalog, "stable-4.36", workspace)
            self.assertFalse(workspace.exists())
            self.assertTrue(all(federation.SHA.fullmatch(r["commit"]) for r in plan["checkouts"]))
            existing = Path(plan["checkouts"][0]["path"])
            existing.mkdir(parents=True)
            marker = existing / "keep.txt"
            marker.write_text("user content")
            with patch.object(federation.subprocess, "run") as runner:
                with self.assertRaises(ValueError):
                    federation.bootstrap(plan)
                runner.assert_not_called()
            self.assertEqual(marker.read_text(), "user content")


class CheckoutTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Path(self.temp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Federation fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("remote", "add", "origin", "https://github.com/example/fixture")
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        (self.repo / "lakefile.toml").write_text('name = "Fixture"\n')
        (self.repo / "lake-manifest.json").write_text(json.dumps({"name": "Fixture", "packages": []}))
        src = self.repo / "lean/Fixture"
        src.mkdir(parents=True)
        (src / "Child.lean").write_text("module\n/- import Fake.Block /- nested -/ -/\n")
        (src / "Parent.lean").write_text(
            'module\n/- import Fake.Block -/\npublic import Fixture.Child Mathlib.Data.Nat.Basic\n'
            '-- import Fake.Line\ndef quoted := "import Fake.String"\n')
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.repo), *args], check=True,
                              capture_output=True, text=True).stdout

    def tearDown(self):
        self.temp.cleanup()

    def test_working_config_and_staged_source_drift(self):
        before = federation.snapshot(self.repo)
        (self.repo / "lean/Fixture/Child.lean").write_text("module\n-- changed\n")
        self.git("add", "lean/Fixture/Child.lean")
        after = federation.snapshot(self.repo)
        self.assertNotEqual(before["inventory_fingerprint"], after["inventory_fingerprint"])
        self.assertEqual(after["dirty_source_count"], 1)
        self.assertFalse(after["lean_executed"])
        (self.repo / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage Fixture\n")
        self.assertEqual(federation.snapshot(self.repo)["active_lakefile"], "lakefile.lean")

    def test_lexical_dependency_order_comments_and_bound(self):
        report = federation.module_report(self.repo, "Fixture.Parent")
        self.assertEqual(report["dependency_first"], ["Fixture.Child", "Fixture.Parent"])
        self.assertEqual(report["external_imports"], ["Mathlib.Data.Nat.Basic"])
        self.assertFalse(report["build_verified"])
        bounded = federation.module_report(self.repo, "Fixture.Parent", limit=1)
        self.assertFalse(bounded["recognized_lexical_closure_complete"])
        self.assertIn("quoted module identifiers", bounded["parser_exclusions"])

    def test_linked_or_symlinked_build_roots_flagged(self):
        (self.repo / ".lake").symlink_to(self.repo / "unavailable")
        findings = federation.snapshot(self.repo)["build_policy_findings"]
        self.assertIn("symlinked_.lake_rejected_by_repository_build_policy", findings)


class MCPTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.server = Server(ROOT, index_dir=self.root, trace_root=self.root / "captures")

    def tearDown(self):
        self.temp.cleanup()

    def request(self, method, params=None, request_id=1):
        return self.server.handle({"jsonrpc": "2.0", "id": request_id,
                                   "method": method, "params": params or {}})

    def initialize(self):
        self.request("initialize", {"protocolVersion": "2025-11-25"})
        self.server.handle({"jsonrpc": "2.0", "method": "notifications/initialized"})

    def test_negotiation_and_tool_arguments(self):
        self.assertEqual(self.request("tools/list")["error"]["code"], -32002)
        self.initialize()
        result = self.request("tools/list")["result"]["tools"]
        self.assertEqual(len(result), 6)
        self.assertTrue(all(t["annotations"]["readOnlyHint"] for t in result))
        invalid = self.request("tools/call", {"name": "search_declarations", "arguments": {"query": "x", "limit": True}})
        self.assertEqual(invalid["error"]["code"], -32602)
        unknown = self.request("tools/call", {"name": "bootstrap", "arguments": {}})
        self.assertEqual(unknown["error"]["code"], -32602)

    def test_capture_path_escape_rejected(self):
        self.initialize()
        result = self.request("tools/call", {"name": "audit_trace", "arguments": {"capture": "../../outside"}})
        self.assertTrue(result["result"]["isError"])

    def test_bad_request_id_is_not_echoed(self):
        response = self.request("tools/list", request_id=[1, 2])
        self.assertIsNone(response["id"])
        self.assertEqual(response["error"]["code"], -32600)

    def test_malformed_dag_returns_tool_error_and_server_survives(self):
        (self.root / "decls.jsonl").write_text(json.dumps({"name": "Fixture.identity"}) + "\n")
        (self.root / "edges.jsonl").write_text("[]\n")
        self.initialize()
        result = self.request("tools/call", {"name": "query_declaration_graph", "arguments": {"name": "Fixture.identity"}})
        self.assertTrue(result["result"]["isError"])
        self.assertEqual(self.request("ping")["result"], {})

    def test_local_dag_owner_is_used_without_promoting_authority(self):
        (self.root / "decls.jsonl").write_text(json.dumps({"name": "Fixture.identity", "kind": "theorem"}) + "\n")
        (self.root / "edges.jsonl").write_text(json.dumps({"src": "Fixture.identity", "dst": "Eq.refl", "kind": "value"}) + "\n")
        self.initialize()
        result = self.request("tools/call", {"name": "query_declaration_graph", "arguments": {"name": "Fixture.identity"}})
        self.assertFalse(result["result"]["isError"], result)
        value = result["result"]["structuredContent"]
        self.assertEqual(value["proof_authority"], "none")
        self.assertEqual(value["result"]["edges"][0]["dst"], "Eq.refl")

    def test_stdio_is_only_json_rpc_and_recovers_invalid_json(self):
        messages = ['invalid json', '[' * 2000 + ']' * 2000,
                    json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize",
                                               "params": {"protocolVersion": "2025-11-25"}}),
                    json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}),
                    json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})]
        result = subprocess.run([sys.executable, str(ROOT / "tools/infra/lean_federation_mcp.py")],
                                input="\n".join(messages) + "\n", text=True, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(rows), 4)
        self.assertEqual(rows[0]["error"]["code"], -32700)
        # Depending on Python's recursion limit, the nested non-request value
        # is rejected by either the JSON decoder or the JSON-RPC envelope check.
        self.assertIn(rows[1]["error"]["code"], (-32700, -32600))
        self.assertEqual(len(rows[3]["result"]["tools"]), len(TOOLS))


if __name__ == "__main__":
    unittest.main()
