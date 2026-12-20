"""CPU checks. Run python -m unittest discover -s python -p test_quantum_transport.py."""

import unittest
import torch
from quantum_transport import TraceSinkhornAttention, log_sinkhorn, scale_kraus

D = torch.float64
C = torch.complex128


class TransportTest(unittest.TestCase):
    def setUp(self):
        torch.manual_seed(731048)
        torch.set_num_threads(1)

    def test_complex_rectangular(self):
        q = torch.randn(2, 3, 4, 2, dtype=C, requires_grad=True)
        k = torch.randn(2, 5, 4, 3, dtype=C, requires_grad=True)
        v = torch.randn(2, 5, 6, 2, dtype=C, requires_grad=True)
        result = TraceSinkhornAttention(0.63, 80)(q, k, v)
        rho, tau = q @ q.mH, k @ k.mH
        scores = torch.einsum("bikl,bjlk->bij", rho, tau).real.log()
        a, b = (x.abs().square().sum((-2, -1)) for x in (q, k))
        a, b = a / a.sum(-1, keepdim=True), b / b.sum(-1, keepdim=True)
        self.assertLess(result.residual.max().item(), 1e-12)
        torch.testing.assert_close(result.plan.sum(-1), a)
        torch.testing.assert_close(result.plan.sum(-2), b)
        torch.testing.assert_close(result.plan, log_sinkhorn(scores, a, b, .63, 80)[0])
        torch.testing.assert_close(result.conditional * a[..., None], result.plan)
        states = result.states
        torch.testing.assert_close(states, states.mH)
        torch.testing.assert_close(states.diagonal(dim1=-2, dim2=-1).sum(-1),
                                   torch.ones(2, 3, dtype=C))
        self.assertGreaterEqual(torch.linalg.eigvalsh(states).amin().item(), -1e-12)
        (states.abs().square().sum() + result.plan.square().sum()).backward()
        for x in (q, k, v):
            self.assertTrue(torch.isfinite(x.grad).all() and x.grad.abs().max() > 0)

    def test_gradcheck(self):
        q = torch.rand(2, 2, 1, dtype=D, requires_grad=True)
        k = torch.rand(3, 2, 1, dtype=D, requires_grad=True)
        layer = TraceSinkhornAttention(.8, 6)
        self.assertTrue(torch.autograd.gradcheck(lambda x, y: layer(x, y).states, (q, k)))

    def test_ties_and_unequal_mass(self):
        a = torch.tensor([.4, 1.6], dtype=D)
        b = torch.tensor([1., .75, .25], dtype=D)
        s = torch.zeros(2, 3, dtype=D)
        for epsilon in (1., 1e-6):
            p, w, e = log_sinkhorn(s, a, b, epsilon, 2)
            torch.testing.assert_close(p, a[:, None] * b / 2)
            torch.testing.assert_close(w.sum(-1), torch.ones_like(a))
            self.assertLess(e, 1e-14)
        with self.assertRaises(ValueError):
            log_sinkhorn(s, a, 2 * b, 1, 10)
        with self.assertRaises(ValueError):
            log_sinkhorn(s, a, b, 0, 10)

    def test_support_and_scale(self):
        x = torch.eye(2, dtype=D).unsqueeze(-1)
        with self.assertRaises(ValueError):
            TraceSinkhornAttention()(x, x)
        with self.assertRaises(ValueError):
            TraceSinkhornAttention()(x * 0, x)
        p = TraceSinkhornAttention(smoothing=.1)(x * 1e180, x * 1e-180)
        self.assertTrue(torch.isfinite(p.states).all())
        self.assertLess(p.residual, 1e-12)

    def test_finite_step(self):
        s = torch.tensor([[8., 1., 2.], [1., 2., 4.]], dtype=D)
        a = torch.tensor([.3, .7], dtype=D)
        b = torch.tensor([.5, .3, .2], dtype=D)
        p, w, e = log_sinkhorn(s, a, b, .5, 1)
        self.assertGreater(e, .05)
        torch.testing.assert_close(p.sum(0), b)
        torch.testing.assert_close(w, p / p.sum(1, keepdim=True))

    def test_operator_reduction(self):
        kernel = torch.tensor([[4., 2., 3.], [1., 2., 5.]], dtype=D)
        ops = (torch.eye(6, dtype=D) * kernel.sqrt().reshape(-1)).view(6, 2, 3)
        a, b = torch.full((2,), 1.5, dtype=D), torch.ones(3, dtype=D)
        for n in (1, 2, 40):
            scaled, err = scale_kraus(ops, n)
            plan, _, expected = log_sinkhorn(kernel.log(), a, b, 1., n)
            torch.testing.assert_close(scaled.square().sum(0), plan)
            torch.testing.assert_close(err, expected)
        self.assertLess(err, 1e-12)
        with self.assertRaises(torch.linalg.LinAlgError):
            scale_kraus(torch.zeros_like(ops))

    def test_gauge_and_tied_face(self):
        # Identity and the first-two-token swap tie. Their half-mixture
        # maximizes entropy on the optimal segment.
        s = torch.tensor([[1., 1., 0.], [1., 1., 0.], [0., 0., 1.]], dtype=D)
        a = torch.ones(3, dtype=D)
        delta = torch.tensor([.1, .2, -.2], dtype=D)
        p, _, err = log_sinkhorn(s, a, a, 0.4, 200)
        shifted, _, _ = log_sinkhorn(s + delta[:, None] + 2 * delta, a, a, .4, 200)
        torch.testing.assert_close(shifted, p)
        self.assertLess(err.item(), 1e-12)
        cold, _, _ = log_sinkhorn(s, a, a, .01, 100)
        torch.testing.assert_close(cold, torch.tensor(
            [[.5, .5, 0.], [.5, .5, 0.], [0., 0., 1.]], dtype=D))

    def test_qutrit_all_matrix_units(self):
        units = torch.eye(9, dtype=C).reshape(9, 3, 3)
        skew = units[[1, 2, 5]] - units[[3, 6, 7]]
        kraus = skew / (2 ** .5)
        actual = (kraus @ units[:, None] @ kraus.mH).sum(1)
        eye = torch.eye(3, dtype=C)
        expected = (units.diagonal(dim1=-2, dim2=-1).sum(-1)[:, None, None] * eye
                    - units.mT) / 2
        torch.testing.assert_close(actual, expected)
        torch.testing.assert_close((kraus @ kraus.mH).sum(0), eye)
        torch.testing.assert_close((kraus.mH @ kraus).sum(0), eye)
        torch.testing.assert_close(kraus.abs().square().sum(0), (1 - eye.real) / 2)

    def test_noncommuting_kraus(self):
        a = torch.randn(2, 8, 3, 4, dtype=C, requires_grad=True)
        scaled, err = scale_kraus(a, 40)
        self.assertLess(err.max(), 1e-11)
        scaled[..., 0, 1].abs().square().sum().backward()
        self.assertTrue(torch.isfinite(a.grad).all())


if __name__ == "__main__":
    unittest.main()
