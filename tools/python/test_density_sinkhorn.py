"""Independent CPU checks for the density transport and log-domain solver."""

import unittest

import torch

from tools.python.density_sinkhorn import DensitySinkhorn, log_sinkhorn


F64 = torch.float64
C128 = torch.complex128


def _balance_dense(kernel, a, b):
    """Ordinary multiplicative IPFP on a small positive matrix in double precision."""
    p = kernel.clone()
    for _ in range(2_000):
        p = p * (a / p.sum(dim=1))[:, None]
        p = p * (b / p.sum(dim=0))[None, :]
        error = torch.maximum((p.sum(dim=1) - a).abs().max(), (p.sum(dim=0) - b).abs().max())
        if error.item() < 2e-14:
            return p
    raise AssertionError('The independent positive-kernel reference did not converge')


def _densities(factors):
    matrices = factors @ factors.mH
    traces = matrices.diagonal(dim1=-2, dim2=-1).sum(dim=-1).real
    return matrices / traces[..., None, None], traces / traces.sum(dim=-1, keepdim=True)


def _example():
    # Different ranks, unequal traces and complex off-diagonals expose lost conjugation.
    q = torch.tensor([[[1.4 + 0.2j], [0.4 - 0.7j]],
                      [[0.25 - 0.3j], [1.1 + 0.2j]]], dtype=C128)
    k = torch.tensor([[[0.5 + 0.2j, 0.3], [0.4, 1.1 - 0.2j]],
                      [[1.2, -0.4j], [0.3 + 0.7j, 0.9]],
                      [[0.7, 0.4 + 0.1j], [-0.5j, 1.2]]], dtype=C128)
    return q, k


class LogSinkhornTests(unittest.TestCase):
    def test_ties_preserve_nonunit_mass(self):
        a = torch.tensor([0.5, 1.5], dtype=F64)
        b = torch.tensor([0.4, 0.6, 1.0], dtype=F64)
        scores = torch.full((2, 3), 17.0, dtype=F64)
        result = log_sinkhorn(scores, a, b, epsilon=0.4, max_iter=100, tol=1e-12)
        torch.testing.assert_close(result.plan, torch.outer(a, b) / a.sum(), atol=1e-11, rtol=1e-11)
        torch.testing.assert_close(result.plan.sum(), a.sum())
        self.assertLessEqual(float(result.residual), 1e-12)

    def test_extreme_row_and_column_offsets_preserve_solution(self):
        scores = torch.tensor([[0.3, -0.7, 0.4], [-0.2, 0.1, 0.8]], dtype=F64)
        a = torch.tensor([0.35, 0.65], dtype=F64)
        b = torch.tensor([0.2, 0.3, 0.5], dtype=F64)
        ref = _balance_dense((scores / 0.45).exp(), a, b)
        offsets = torch.tensor([500.0, -500.0], dtype=F64)[:, None]
        offsets = offsets + torch.tensor([-400.0, 10.0, 400.0], dtype=F64)[None, :]
        result = log_sinkhorn(scores + offsets, a, b, epsilon=0.45, max_iter=400, tol=1e-10)
        self.assertTrue(torch.isfinite(result.plan).all())
        torch.testing.assert_close(result.plan, ref, atol=3e-10, rtol=3e-10)

    def test_invalid_marginals_scores_and_options(self):
        scores = torch.zeros((2, 3), dtype=F64)
        a = torch.tensor([0.35, 0.65], dtype=F64)
        b = torch.tensor([0.2, 0.3, 0.5], dtype=F64)
        for label, x, left, right in [
            ('unbalanced', scores, a, b * 2),
            ('negative', scores, a.new_tensor([-0.2, 1.2]), b),
            ('zero mass', scores, a.new_tensor([0.0, 1.0]), b),
            ('wrong length', scores, a, b[:2]),
            ('nonfinite score', scores + float('nan'), a, b),
            ('mixed precision', scores, a.float(), b),
            ('half precision', scores.half(), a.half(), b.half()),
        ]:
            with self.subTest(label=label), self.assertRaises(ValueError):
                log_sinkhorn(x, left, right, epsilon=0.5, max_iter=100, tol=1e-9)
        for opts in ({'epsilon': 0.0}, {'max_iter': 0}, {'tol': -1.0}):
            with self.subTest(opts=opts), self.assertRaises(ValueError):
                log_sinkhorn(scores, a, b, **opts)

    def test_unconverged_solution_is_not_returned(self):
        scores = torch.tensor([[2.0, -1.0, -0.5], [-1.0, 0.3, 1.5]], dtype=F64)
        a = scores.new_tensor([0.85, 0.15])
        b = scores.new_tensor([0.1, 0.2, 0.7])
        with self.assertRaises(RuntimeError):
            log_sinkhorn(scores, a, b, epsilon=0.3, max_iter=1, tol=1e-13)


class DensitySinkhornTests(unittest.TestCase):
    def setUp(self):
        self.layer = DensitySinkhorn(epsilon=0.7, max_iter=400, tol=1e-11)

    def test_dense_reference_for_unequal_ranks_and_traces(self):
        q, k = _example()
        # Materialize unnormalized density matrices and compute each trace directly.
        # This route does not use the low-rank Gram shortcut or a log-domain solver.
        Q = q @ q.mH
        K = k @ k.mH
        overlaps = torch.stack([torch.stack([torch.trace(x @ y).real for y in K]) for x in Q])
        self.assertTrue((overlaps > 0).all())
        _, a = _densities(q)
        sigma, b = _densities(k)
        plan = _balance_dense(overlaps.pow(1 / 0.7), a, b)
        mass_states = torch.stack([sum(p * state for p, state in zip(row, sigma)) for row in plan])
        states = mass_states / a[:, None, None]
        result = self.layer(q, k)
        self.assertEqual(result.plan.shape, (2, 3))
        self.assertEqual(result.plan.dtype, F64)
        self.assertEqual(result.states.dtype, C128)
        for actual, expected in ((result.a, a), (result.b, b), (result.plan, plan),
                                 (result.weights, plan / a[:, None]), (result.states, states),
                                 (result.mass_states, mass_states)):
            torch.testing.assert_close(actual, expected, atol=1e-10, rtol=1e-10)
        torch.testing.assert_close(result.states, result.states.mH, atol=1e-12, rtol=1e-12)
        self.assertGreaterEqual(torch.linalg.eigvalsh(result.states).min().item(), -1e-12)
        self.assertLessEqual(float(result.residual), 1e-11)
        self.assertTrue(1 <= result.iterations <= 400)

    def test_conditioning_uses_achieved_row_mass(self):
        # Stop after a deliberately loose first update to distinguish achieved
        # row mass from the target marginal in the conditional states.
        q = torch.eye(2, dtype=F64).unsqueeze(-1)
        k = q.new_tensor([[1.0, 0.0], [0.6, 0.8], [0.0, 1.0]]).unsqueeze(-1)
        result = DensitySinkhorn(epsilon=1.0, max_iter=1, tol=0.3)(q, k)
        rows = result.plan.sum(-1)
        self.assertGreater((rows - result.a).abs().max().item(), 1e-3)
        torch.testing.assert_close(result.weights, result.plan / rows[:, None])
        torch.testing.assert_close(result.weights.sum(-1), torch.ones_like(rows))
        torch.testing.assert_close(result.states.diagonal(dim1=-2, dim2=-1).sum(-1), torch.ones_like(rows))
        torch.testing.assert_close(result.mass_states.diagonal(dim1=-2, dim2=-1).sum(-1), rows)
        torch.testing.assert_close(result.mass_states, rows[:, None, None] * result.states)

    def test_batched_single_precision_and_orthogonal_zeros(self):
        for dtype in (torch.float32, torch.complex64):
            with self.subTest(dtype=dtype):
                identity = torch.eye(2, dtype=dtype).unsqueeze(-1)
                q = torch.stack((identity, identity))
                k = torch.stack((identity, identity.flip(0)))
                result = DensitySinkhorn(epsilon=0.7, max_iter=80, tol=1e-5)(q, k)
                expected = torch.stack((torch.eye(2), torch.eye(2).flip(0))).to(torch.float32)
                torch.testing.assert_close(result.plan, expected / 2)
                torch.testing.assert_close(result.weights, expected)
                self.assertEqual(result.states.dtype, dtype)
                self.assertEqual(result.residual.shape, (2,))
                self.assertEqual(torch.count_nonzero(result.plan[expected == 0]).item(), 0)
                torch.testing.assert_close(result.states, q @ q.mH)

    def test_scale_invariance_without_squaring_extreme_factors(self):
        q, k = _example()
        baseline = self.layer(q, k)
        scaled = self.layer(q * 1e180, k * 1e-180)
        for actual, expected in ((scaled.a, baseline.a), (scaled.b, baseline.b),
                                 (scaled.plan, baseline.plan), (scaled.states, baseline.states)):
            self.assertTrue(torch.isfinite(actual).all())
            torch.testing.assert_close(actual, expected, atol=1e-10, rtol=1e-10)

    def test_subnormal_mass_does_not_erase_conditional_state(self):
        q = torch.tensor([[[3.8e-23], [0.0]], [[1.0], [0.0]]], dtype=torch.float32)
        k = torch.eye(2, dtype=torch.float32).unsqueeze(0)
        result = DensitySinkhorn()(q, k)
        self.assertGreater(result.a[0].item(), 0.0)
        self.assertLess(result.a[0].item(), torch.finfo(torch.float32).tiny)
        torch.testing.assert_close(result.states[0], torch.eye(2) / 2)

    def test_mask_blocks_otherwise_positive_entries(self):
        q = torch.ones((2, 2, 1), dtype=F64)
        k = torch.tensor([[1.0, 0.0], [0.0, 1.0], [0.6, 0.8]], dtype=F64).unsqueeze(-1)
        mask = torch.tensor([[True, True, False], [False, True, True]])
        result = self.layer(q, k, mask=mask)
        expected = q.new_tensor([[1 / 3, 1 / 6, 0], [0, 1 / 6, 1 / 3]])
        torch.testing.assert_close(result.plan, expected, atol=3e-10, rtol=3e-10)
        self.assertEqual(torch.count_nonzero(result.plan[~mask]).item(), 0)
        self.assertEqual(torch.count_nonzero(result.weights[~mask]).item(), 0)

    def test_complex_rectangular_isometries_act_on_values(self):
        q, k = _example()
        maps = torch.tensor([[[1, 0], [0, 1j], [0, 0]],
                             [[0, -1], [1, 0], [0, 0]],
                             [[0, 0], [1, 0], [0, 1]]], dtype=C128)
        plain = self.layer(q, k)
        result = self.layer(q, k, isometries=maps)
        sigma, _ = _densities(k)
        values = maps @ sigma @ maps.mH
        expected = torch.stack([sum(w * value for w, value in zip(row, values))
                                for row in plain.weights])
        self.assertEqual(result.states.shape, (2, 3, 3))
        torch.testing.assert_close(result.plan, plain.plan)
        torch.testing.assert_close(result.states, expected, atol=1e-10, rtol=1e-10)
        torch.testing.assert_close(result.mass_states.sum(0),
                                   (plain.b[:, None, None] * values).sum(0), atol=1e-10, rtol=1e-10)

    def test_bad_inputs_are_rejected(self):
        q, k = _example()
        zero = q.clone()
        zero[0].zero_()
        no_row = torch.tensor([[False, False, False], [True, True, True]])
        no_col = torch.tensor([[True, False, True], [True, False, True]])
        for label, left, right, kwargs in [
            ('zero trace query', zero, k, {}),
            ('zero trace key', q, torch.zeros_like(k), {}),
            ('nonfinite factor', q * float('nan'), k, {}),
            ('mixed dtypes', q, k.to(torch.complex64), {}),
            ('unequal ambient dimensions', q, k[:, :1], {}),
            ('orthogonal empty row', torch.eye(2, dtype=F64).unsqueeze(-1),
             torch.tensor([[[1.0], [0.0]]], dtype=F64), {}),
            ('integer factors', q.real.long(), k.real.long(), {}),
            ('float16 factors', q.real.half(), k.real.half(), {}),
            ('empty row', q, k, {'mask': no_row}),
            ('empty column', q, k, {'mask': no_col}),
            ('nonboolean mask', q, k, {'mask': torch.ones((2, 3), dtype=F64)}),
            ('nonisometric values', q, k, {'isometries': torch.ones((3, 3, 2), dtype=C128)}),
            ('wrong map dimension', q, k, {'isometries': torch.ones((3, 3, 1), dtype=C128)}),
        ]:
            with self.subTest(label=label), self.assertRaises(ValueError):
                self.layer(left, right, **kwargs)

    def test_nonempty_but_infeasible_support(self):
        # Diagonal support cannot send 90% of the mass to a 50% column.
        q = torch.diag(torch.tensor([3.0, 1.0], dtype=F64)).unsqueeze(-1)
        k = torch.eye(2, dtype=F64).unsqueeze(-1)
        with self.assertRaises(RuntimeError):
            DensitySinkhorn(max_iter=20, tol=1e-9)(q, k)

    def test_gradcheck_factor_to_plan_and_states(self):
        q = torch.tensor([[1.3, 0.2], [0.4, 0.9]], dtype=F64).unsqueeze(-1).requires_grad_()
        k = torch.tensor([[0.7, 0.5], [0.3, 1.1], [1.2, 0.4]], dtype=F64).unsqueeze(-1).requires_grad_()

        def outputs(left, right):
            result = self.layer(left, right)
            return result.plan, result.states, result.mass_states

        self.assertTrue(torch.autograd.gradcheck(outputs, (q, k), eps=1e-6, atol=3e-5, rtol=3e-4))
        plan, states, mass_states = outputs(q, k)
        loss = plan[0, 0] + states[1, 0, 1] + mass_states[0, 1, 1]
        for grad in torch.autograd.grad(loss, (q, k)):
            self.assertTrue(torch.isfinite(grad).all())
            self.assertGreater(grad.norm().item(), 0.0)


if __name__ == '__main__':
    unittest.main()
