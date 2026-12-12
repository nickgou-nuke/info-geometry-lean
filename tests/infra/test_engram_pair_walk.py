"""Exact regression checks for the 12-slot pairing example."""

from itertools import combinations
import unittest

from tools.infra import engram_pair_walk as walk
from tools.infra import engram_systematic as code


class PairWalkTests(unittest.TestCase):
    def test_odd_sign_and_pair_transfer(self):
        self.assertEqual(walk.ladder(1, 1, True), (3, -1))
        self.assertEqual(walk.ladder(2, 0, True), (3, 1))
        self.assertIsNone(walk.ladder(1, 0, True))
        self.assertIsNone(walk.ladder(1, 1, False))
        self.assertEqual(walk.pair_term(15, 2, 0), (60, 1))
        self.assertIsNone(walk.pair_term(15, 1, 0))
        self.assertIsNone(walk.pair_term(15, 1, 2))

    def test_johnson_graph_and_transport(self):
        h = walk.hamiltonian()
        addr = {u: code.encode(u) for u in walk.BASIS}
        encoded = walk.transported(h, addr)
        self.assertEqual(len(h), 66)
        for u in walk.BASIS:
            self.assertEqual(h[u][u], -2)
            self.assertEqual(len(h[u]), 21)
            self.assertEqual(sum(h[u].values()), -22)
            for v in walk.BASIS:
                target = {0: -2, 2: -1, 4: 0}[(u ^ v).bit_count()]
                self.assertEqual(h[u].get(v, 0), target)
                self.assertEqual(encoded[addr[u]].get(addr[v], 0), target)

    def test_geometry_and_noise(self):
        data = walk.report()
        self.assertEqual(data["spectrum"], [
            {"energy_over_G": -22, "multiplicity": 1},
            {"energy_over_G": -10, "multiplicity": 11},
            {"energy_over_G": 0, "multiplicity": 54},
        ])
        self.assertEqual(data["decoded_label_error_combinations_through_weight_3"], 66 * 2325)
        self.assertEqual(data["example"]["decoded"], 3)
        self.assertEqual(data["single_bit_hops_inside_sector"], 0)
        self.assertEqual(data["phase_example"]["mean_energy_over_G_before_Z0"], -3)
        self.assertEqual(data["phase_example"]["mean_energy_over_G_after_Z0"], -1)
        hops = data["undirected_pair_hops_by_address_distance"]
        self.assertEqual(sum(hops.values()), 660)
        self.assertEqual(hops, {8: 600, 12: 60})
        # Check lattice edges directly in the integer coordinate convention.
        points = {u: tuple(2 * ((code.encode(u) >> i) & 1) for i in range(24))
                  for u in walk.BASIS}
        shortest = {(u, v) for u, v in combinations(walk.BASIS, 2)
                    if sum((x - y)**2 for x, y in zip(points[u], points[v])) == 32}
        edges = {(u, v) for u, v in combinations(walk.BASIS, 2) if u & v}
        self.assertEqual(len(shortest - edges), 765)
        self.assertEqual(len(edges - shortest), 60)
        self.assertEqual(len(shortest - edges), data["minimal_Leech_edges_without_pair_hop"])
        self.assertEqual(len(edges - shortest), data["pair_hops_missing_from_minimal_Leech_edges"])


    def test_two_species_rank_and_spectrum(self):
        from tools.infra import engram_ge64 as ge

        result = ge.report()
        self.assertEqual(result["paired_basis_count"], 3025)
        self.assertEqual(result["one_G24_frame_unused_payloads"], 1071)
        self.assertEqual(result["physical_edges"], 54450)
        self.assertEqual(result["directed_including_diagonal"], 111925)
        self.assertEqual(result["spectrum_E_over_G_multiplicities"],
                         {-40: 1, -29: 20, -20: 88, -18: 100, -9: 880, 0: 1936})


if __name__ == "__main__":
    unittest.main()
