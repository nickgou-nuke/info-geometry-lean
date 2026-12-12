"""Consumer-side regressions for compiler declaration trust evidence."""

import unittest

from tools.frontier.proof_runtime import (
    summarize_bridge_response,
    validate_decl_trust,
)


def valid_response():
    return {
        "ok": True,
        "method": "IG.Compiler.validateDecl",
        "result": {
            "declFound": True,
            "hasSorry": False,
            "axiomDependencies": ["propext", "Classical.choice", "Quot.sound"],
            "hasUnapprovedAxioms": False,
            "isUnsafe": False,
            "isPartial": False,
        },
    }


class CompilerTrustVerdictTests(unittest.TestCase):
    def test_foundation_only_dependency_footprint_is_accepted(self):
        self.assertEqual(validate_decl_trust(valid_response()), {
            "status": "accepted",
            "reasons": [],
        })

    def test_unapproved_transitive_axiom_is_rejected_even_if_flag_disagrees(self):
        response = valid_response()
        response["result"]["axiomDependencies"].append("Project.customAxiom")
        self.assertEqual(validate_decl_trust(response), {
            "status": "rejected",
            "reasons": ["unapprovedAxiomDependencies"],
        })

    def test_missing_trust_fields_are_incomplete_not_accepted(self):
        response = valid_response()
        del response["result"]["axiomDependencies"]
        self.assertEqual(validate_decl_trust(response), {
            "status": "incomplete",
            "reasons": ["missingValidationEvidence"],
        })

    def test_unsafe_partial_or_hole_evidence_is_rejected(self):
        response = valid_response()
        response["result"].update(hasSorry=True, isUnsafe=True, isPartial=True)
        verdict = validate_decl_trust(response)
        self.assertIsNotNone(verdict)
        self.assertEqual(verdict["status"], "rejected")
        self.assertEqual(
            verdict["reasons"],
            [
                "proofHolePresentOrUnknown",
                "unsafeDeclarationOrUnknown",
                "partialDeclarationOrUnknown",
            ],
        )

    def test_summary_exposes_verdict_and_non_validation_calls_have_none(self):
        self.assertEqual(summarize_bridge_response(valid_response())["trustVerdict"]["status"], "accepted")
        self.assertIsNone(validate_decl_trust({"method": "IG.Compiler.getProofState"}))


if __name__ == "__main__":
    unittest.main()
