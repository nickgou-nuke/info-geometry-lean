"""Offline contract checks for generation-scoped fingerprint candidate AQL."""

import unittest

from tools.infra.query_astaql_sorry_equivalents import build_sorry_equivalents_query


class SorryEquivalentQueryTests(unittest.TestCase):
    def test_uses_selected_declaration_collection_and_both_algorithm_versions(self):
        query = build_sorry_equivalents_query()
        self.assertIn("FOR d IN @@decls", query)
        self.assertIn("FOR peer IN @@decls", query)
        self.assertIn("@termAlg", query)
        self.assertIn("@structuralAlg", query)

    def test_modern_digest_candidates_require_both_closed_terms(self):
        query = build_sorry_equivalents_query()
        self.assertIn("d.typeDigest.openTerm == false", query)
        self.assertIn("d.valueDigest.openTerm == false", query)
        self.assertIn("peer.typeDigest.openTerm == false", query)
        self.assertIn("peer.valueDigest.openTerm == false", query)

    def test_legacy_candidates_use_actual_hash_fields(self):
        query = build_sorry_equivalents_query()
        self.assertIn("d.canonicalTypeHash", query)
        self.assertIn("d.canonicalValueHash", query)
        self.assertIn("peer.canonicalTypeHash", query)
        self.assertIn("peer.canonicalValueHash", query)

    def test_grouping_and_peer_match_include_version_type_and_value(self):
        query = build_sorry_equivalents_query()
        self.assertIn(
            "COLLECT algorithmVersion = alg, typeFingerprint = typeFp,\n"
            "              valueFingerprint = valueFp INTO targets",
            query,
        )
        self.assertIn("FILTER peerAlg == algorithmVersion", query)
        self.assertIn("FILTER peerTypeFp == typeFingerprint", query)
        self.assertIn("FILTER peerValueFp == valueFingerprint", query)

    def test_duplicate_candidate_query_does_not_emit_singletons(self):
        self.assertIn("FILTER LENGTH(targets) > 1", build_sorry_equivalents_query())


if __name__ == "__main__":
    unittest.main()
