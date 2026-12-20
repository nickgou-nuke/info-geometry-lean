"""Independent exhaustive checks of the combinatorics and 70-digit objective tests."""
import unittest
from decimal import Decimal as D, localcontext
from itertools import permutations
from fractions import Fraction
from alignment_masks import mask_report, disjoint_optimum
from balanced_attention_examples import margins, energy, log_plan, kl, max_error, table


def permutations_of(n):
    return tuple(permutations(range(n)))


def languages(n):
    """All distinct languages accepted by binary masks, via independent bit sets."""
    candidates = permutations_of(n)
    encodings = [sum(1 << (i*n + j) for i,j in enumerate(p)) for p in candidates]
    return {frozenset(p for p, e in zip(candidates, encodings) if mask & e == e)
            for mask in range(1 << (n*n))}


class AlignmentChecks(unittest.TestCase):
    def test_all_small_languages(self):
        for n in range(4):
            perms, possible = permutations_of(n), languages(n)
            for bits in range(1 << len(perms)):
                a = frozenset(p for i, p in enumerate(perms) if bits & (1 << i))
                result = mask_report(n, a)
                self.assertEqual(result.exact, a in possible)
                if not result.exact:
                    self.assertNotIn(result.extra, a)
                    self.assertEqual(sorted(result.extra), list(range(n)))
                    self.assertTrue(all(any(p[i] == j for p in a)
                                        for i, j in enumerate(result.extra)))
            print(f"n={n}, {len(possible)} mask-expressible families out of {1 << len(perms)}")

    def test_every_four_by_four_mask(self):
        possible = languages(4)
        for a in possible:
            self.assertTrue(mask_report(4, a).exact)
        print(f"n=4, 65536 masks, {len(possible)} distinct accepted families")

    def test_witness_and_optimizers(self):
        with localcontext() as context:
            context.prec = 70
            shifts = tuple(tuple((i+k)%3 for i in range(3)) for k in range(3))
            report = mask_report(3, shifts)
            self.assertFalse(report.exact)
            self.assertEqual(sum(map(len,report.edges)),9)
            self.assertNotIn(report.extra, shifts)
            u = table(3,3,lambda i,j: D(1)/3)
            t = table(3,3,lambda i,j: D(10 if (1,0,2)[i] == j else 1)/12)
            a = (D(1),)*3
            for eps in (D('.01'), D(1), D(7)):
                c = table(3,3,lambda i,j: -eps*t[i][j].ln())
                q = disjoint_optimum(c,eps,shifts).plan
                full = log_plan(c,eps,a,a,1)
                self.assertLess(max_error(q,u),D('1e-65'))
                self.assertLess(max_error(full,t),D('1e-65'))
                self.assertLess(abs(energy(c,q,eps)-energy(c,t,eps)-eps*kl(q,t)),D('1e-65'))
                self.assertGreater(energy(c,q,eps),energy(c,t,eps))
                # A boundary point of the cyclic hull, with vanishing shift weight.
                p = table(3,3,lambda i,j: (D('.75'),D(0),D('.25'))[(j-i)%3])
                self.assertLess(abs(energy(c,p,eps)-energy(c,q,eps)-eps*kl(p,q)),D('1e-65'))
            print("Extra matching", report.extra, "unrestricted-to-restricted KL gap at epsilon=1",kl(u,t))

    def test_nonuniform_factor_of_n_and_duplicate_derivations(self):
        with localcontext() as context:
            context.prec = 70
            p,q = (0,1),(1,0)
            out = disjoint_optimum([[0,1],[1,0]],1,[p,p,q])
            self.assertEqual(out,disjoint_optimum([[0,1],[1,0]],1,[p,q]))
            self.assertLess(abs(out.plan[0][0] - 1/(1+D(-1).exp())), D('1e-65'))
            self.assertLess(abs(sum(out.plan[0])-1),D('1e-65'))
            self.assertEqual(margins(out.plan)[0],margins(out.plan)[1])

    def test_shared_derivation_posterior(self):
        # ((a b) c) forces 0->0. (a (b c)) uses the shift 0->1.
        candidates = [({(0, 2), (0, 3)}, (0, 1, 2)), ({(1, 3), (0, 3)}, (1, 2, 0))]
        for k in range(11):
            w = [Fraction(k, 10), Fraction(10-k, 10)]
            span = sum(v for v, (t, _) in zip(w, candidates) if (0, 2) in t)
            edge = sum(v for v, (_, p) in zip(w, candidates) if p[0] == 0)
            self.assertEqual(span, edge)
            self.assertFalse(span == 1 and edge == 0)
        # Individually possible from different choices of the posterior.
        self.assertIn((0, 2), candidates[0][0])
        self.assertNotEqual(candidates[1][1][0], 0)

    def test_boundaries(self):
        self.assertFalse(mask_report(0,[]).exact)
        self.assertTrue(mask_report(0,[()]).exact)
        self.assertTrue(mask_report(3,[]).exact)
        with self.assertRaises(ValueError):
            mask_report(2,[(1,1)])
        with self.assertRaises(ValueError):
            disjoint_optimum([[0]*3]*3,1,[(0,1,2),(0,2,1)])
        for eps in (0, -1, 'Infinity'):
            with self.assertRaises(ValueError):
                disjoint_optimum([[0]],eps,[(0,)])
        with self.assertRaises(ValueError):
            disjoint_optimum([[0]],1,[])


if __name__ == "__main__":
    unittest.main()
