"""Protocol and scoring tests that do not need a Pantograph installation."""
import unittest

from tools.infra import proof_ngram_search as search


def goal(name, target):
    return {"name": name, "target": {"pp": target, "sexp": "(:c True)"}, "vars": []}


def reply(state, goals):
    return {"goals": goals, "nextStateId": state, "hasSorry": False, "hasUnsafe": False}


class SearchTests(unittest.TestCase):
    def test_success_requires_explicit_clean_flags_and_goals(self):
        good = reply(2, [])
        self.assertTrue(search.success(good))
        for bad in ({"hasSorry": True}, {"hasUnsafe": True}, {"goals": None},
                    {"messages": [{"severity": "error"}]}, {"nextStateId": None},
                    {"parseError": "bad"}, {"error": "command"}):
            self.assertFalse(search.success({**good, **bad}))
        self.assertFalse(search.success({"goals": [], "nextStateId": 2}))

    def test_templates_use_only_safe_local_names(self):
        g = goal("a", "True")
        g["vars"] = [{"userName": "ha", "type": {"sexp": "((:c Eq) x y)"}},
                     {"userName": "hb"}, {"userName": "h; done"},
                     {"userName": "hc", "isInaccessible": True}]
        actions = search.templates([g])
        self.assertEqual(actions["exact"], "exact hb")
        self.assertEqual(actions["rw"], "rw [ha]")
        self.assertNotIn("have", actions)

    def test_all_orders_share_one_state_and_followups_never_count_as_closing(self):
        class Model:
            empirical = {("have", "have"): []}

            def rank(self, history, policy):
                heads = ["unknown", "simp", "rfl", "omega", "ring", "tauto"]
                return heads if policy == "empirical" else heads[::-1]

        calls = []

        def request(cmd, **args):
            if cmd == "goal.start":
                return {"stateId": 0}
            t, i = args["tactic"], args["stateId"]
            calls.append((i, t))
            if i < 2:
                return reply(i+1, [goal("m", "True")])
            if t == "simp":
                return reply(3, [goal("x", "Changed")])
            if t == search.FINISH:
                self.assertEqual(i, 3)
                return reply(4, [])
            self.assertEqual(i, 2)
            if t == "rfl":
                return reply(5, [])
            return reply(6, [goal("fresh", "True")])

        proofs, runs, stats = search.replay(
            request, Model(), [("True", ("have a", "have b"), "trivial")])
        self.assertEqual(calls.count((2, "simp")), 1)
        self.assertNotIn((2, "unknown"), calls)
        self.assertEqual(len(proofs), 2)
        self.assertEqual(stats["have_have"]["support"], 1)
        result = search.metrics(runs)["empirical"]
        self.assertEqual(result[1], {"attempts": 1, "progress": 1, "verified": 1,
                                     "closed": 0, "states_closed": 0})
        self.assertEqual(result[5]["progress"], 2)
        self.assertEqual(result[5]["states_closed"], 1)

    def test_kernel_audit_requires_every_certificate_and_rejects_extra_axioms(self):
        output = ("'ngramReplay0' does not depend on any axioms\n"
                  "'ngramReplay1' depends on axioms: [propext,\n Classical.choice, Quot.sound]")
        search.check_audit(output, 2)
        with self.assertRaises(ValueError):
            search.check_audit(output, 3)
        with self.assertRaises(ValueError):
            search.check_audit(output.replace("propext", "Unexpected"), 2)
