import unittest

from tools.infra import proof_ngram_pantograph as ng


def triple(key, head, label):
    return {
        "input": {"history": ["have a", "have b"], "goalsBefore": [
            {"target": {"sexp": f"((:c {head}) (:fv a) (:fv b))"}}]},
        "label": label,
        "provenance": {"sessionId": "s", "environmentFingerprint": "env",
                       "buildFingerprint": "build", "edgeKeys": ["a", "b", key]},
    }


class TestPantographProfile(unittest.TestCase):
    def test_goal_key_does_not_search_the_target_for_nested_equality(self):
        self.assertEqual(ng.goal_key([{"target": {"pp": "x = y"}}]), (None, "1", None))
        forall = {"target": {"sexp": "(:forall n (:c Nat) ((:c Eq) (:c Nat) 0 0))"}}
        self.assertEqual(ng.goal_key([forall]), (None, "1", None))
        iff = {"target": {"sexp?": "((:c Iff) (:c True) (:c False))"}}
        self.assertEqual(ng.goal_key([iff, forall]), ("Iff", "2", True))
        truth = {"target": {"sexp": "(:c True)"}}
        self.assertEqual(ng.goal_key([truth, iff, iff]), ("True", "3+", False))

    def test_same_rows_for_both_keys(self):
        a, b = triple("c", "Eq", "rfl"), triple("d", "And", "constructor")
        result = ng.profile([a, a, b])
        self.assertEqual(result["distinct_triples"], 2)
        self.assertEqual(result["history_entropy_bits"], 1)
        self.assertEqual(result["history_goal_entropy_bits"], 0)
        self.assertEqual(result["have_have"]["with_constant_head"], 2)
        self.assertEqual(result["have_have"]["support"], 2)
        self.assertEqual(result["have_have"]["max_refined_support"], 1)
        self.assertIsNone(ng.profile([])["history_entropy_bits"])
        with self.assertRaisesRegex(ValueError, "Conflicting"):
            ng.profile([a, {**a, "label": "simp"}])
        b["provenance"]["buildFingerprint"] = "other"
        with self.assertRaisesRegex(ValueError, "environment/build"):
            ng.profile([a, b])

    def test_live_path_uses_bound_session_and_only_executes_a_bounded_query(self):
        calls = []
        nodes = [{"type": "IndexNode", "collection": "pantograph_state_transitions",
                  "indexes": [{"type": "edge", "fields": ["_from"]}]}]

        def post(path, payload):
            calls.append((path, payload))
            if path == "/_api/explain":
                return {"plan": {"nodes": nodes, "collections": [{"type": "read"}]}}
            return {"result": [], "hasMore": False, "extra": {"stats": {"scannedFull": 0}}}

        result = ng.preview(post, "session-42")
        self.assertEqual([p for p, _ in calls], ["/_api/explain"] * 2 + ["/_api/cursor"])
        self.assertEqual(result["preview_plan"]["indexes"][0]["fields"], ["_from"])
        self.assertIn(ng.FINAL_SORT, calls[0][1]["query"])
        request = calls[-1][1]
        self.assertEqual(request["query"], calls[1][1]["query"])
        self.assertNotIn(ng.FINAL_SORT, request["query"])
        self.assertIn("SORT e.sequence", request["query"])
        self.assertIn("LIMIT 100", request["query"])
        self.assertNotIn("session-42", request["query"])
        self.assertEqual(request["bindVars"], {"sessionId": "session-42"})
        self.assertEqual(request["batchSize"], 100)
        self.assertGreater(request["memoryLimit"], 0)
        self.assertGreater(request["options"]["maxRuntime"], 0)
        nodes.append({"type": "EnumerateCollectionNode", "collection": "pantograph_sessions"})
        calls.clear()
        self.assertIn("skipped", ng.preview(post, "session-42"))
        self.assertEqual(len(calls), 2)
