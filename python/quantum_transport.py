"""Finite, differentiable quantum transport. Requires only PyTorch.

All factors have shape (..., tokens, state_dim, rank). The token counts
and ranks of queries and keys may differ. Inputs are real or complex.
The returned plan carries unit *total* mass. Its row conditionals mix
unit-trace values. No diagonal perturbation is inserted automatically.
"""

from typing import NamedTuple
import math

import torch
from torch import Tensor, nn


class AttentionResult(NamedTuple):
    states: Tensor
    plan: Tensor
    conditional: Tensor
    a: Tensor
    b: Tensor
    residual: Tensor


def _positive(value: Tensor, name: str) -> None:
    if not bool((torch.isfinite(value) & (value > 0)).all()):
        raise ValueError(f"{name} must be finite and strictly positive")


def _iterations(count: int) -> None:
    if not isinstance(count, int) or isinstance(count, bool) or count < 1:
        raise ValueError("iterations must be a positive integer")


def _normalize(factor: Tensor) -> tuple[Tensor, Tensor]:
    if (factor.ndim < 3 or min(factor.shape[-3:]) < 1 or
            factor.dtype not in (torch.float32, torch.float64, torch.complex64, torch.complex128)):
        raise ValueError("expected nonempty (..., tokens, d, rank) float or complex factors")
    # Compute log(trace(L L*)) without squaring the original dynamic range.
    scale = factor.abs().amax(dim=(-2, -1))
    _positive(scale, "factor scale")
    scaled = factor / scale[..., None, None]
    norm2 = scaled.abs().square().sum(dim=(-2, -1))
    return scaled / norm2.sqrt()[..., None, None], 2 * scale.log() + norm2.log()


def log_sinkhorn(scores: Tensor, a: Tensor, b: Tensor, epsilon: float,
                 iterations: int) -> tuple[Tensor, Tensor, Tensor]:
    """Return joint plan, row conditionals and max absolute marginal error.

    A full sweep finishes with a column update. The conditional uses the
    actual log-row normalizer, including at finite iteration counts.
    """
    _iterations(iterations)
    if not math.isfinite(epsilon) or epsilon <= 0:
        raise ValueError("epsilon must be finite and positive")
    if (scores.ndim < 2 or min(scores.shape[-2:]) < 1 or a.ndim < 1 or b.ndim < 1
            or scores.shape[-2:] != (a.shape[-1], b.shape[-1])):
        raise ValueError("scores and marginals have incompatible dimensions")
    if any(t.dtype not in (torch.float32, torch.float64) for t in (scores, a, b)):
        raise ValueError("real float32 or float64 inputs required")
    _positive(a, "a")
    _positive(b, "b")
    ma, mb = a.sum(-1), b.sum(-1)
    _positive(ma, "total mass")
    _positive(mb, "total mass")
    tolerance = 16 * max(torch.finfo(a.dtype).eps, torch.finfo(b.dtype).eps)
    if not torch.allclose(ma, mb.to(ma.dtype), rtol=tolerance, atol=0):
        raise ValueError("the two target masses must agree")
    # Removing row constants changes neither the coupling nor its conditionals.
    kernel = (scores - scores.amax(-1, keepdim=True)) / epsilon
    if not bool(torch.isfinite(kernel).all()):
        raise ValueError("nonfinite score or temperature outside floating point range")
    log_a, log_b = a.log(), b.log()
    v = torch.zeros_like(log_b)
    for _ in range(iterations):
        u = log_a - torch.logsumexp(kernel + v.unsqueeze(-2), dim=-1)
        v = log_b - torch.logsumexp(kernel + u.unsqueeze(-1), dim=-2)
    logits = kernel + v.unsqueeze(-2)
    plan = (logits + u.unsqueeze(-1)).exp()
    err = torch.maximum((plan.sum(-1) - a).abs().amax(-1),
                        (plan.sum(-2) - b).abs().amax(-1))
    if not bool(torch.isfinite(err).all()):
        raise FloatingPointError("nonfinite Sinkhorn iterate")
    return plan, torch.softmax(logits, dim=-1), err


class TraceSinkhornAttention(nn.Module):
    """Trace-weighted attention with low-rank Gram factors.

    Scores use log Tr(Q_i K_j) up to row and column constants. Adding
    log traces recovers the unnormalized formula. Setting smoothing > 0
    adds that amount to each *normalized* overlap, changing the model.
    With smoothing=0 orthogonal states require an explicit support policy.
    Values default to normalized keys. To use a value transformation pass
    V @ keys as values, which are normalized independently per token.
    """

    def __init__(self, epsilon: float = 1.0, iterations: int = 64, smoothing: float = 0.0):
        super().__init__()
        _iterations(iterations)
        if not math.isfinite(epsilon) or epsilon <= 0:
            raise ValueError("epsilon must be finite and positive")
        if not math.isfinite(smoothing) or smoothing < 0:
            raise ValueError("smoothing must be nonnegative and finite")
        self.epsilon, self.iterations, self.smoothing = epsilon, iterations, smoothing

    def forward(self, queries: Tensor, keys: Tensor, values: Tensor | None = None) -> AttentionResult:
        q, lq = _normalize(queries)
        k, lk = _normalize(keys)
        if q.shape[-2] != k.shape[-2] or q.dtype != k.dtype or q.device != k.device:
            raise ValueError("query and key state dimensions, dtype and device must agree")
        v = k if values is None else _normalize(values)[0]
        if v.shape[-3] != k.shape[-3] or v.device != k.device:
            raise ValueError("one value per key on the key device is required")
        a, b = lq.softmax(-1), lk.softmax(-1)
        inner = q.unsqueeze(-3).mH @ k.unsqueeze(-4)
        overlap = inner.abs().square().sum((-2, -1)) + self.smoothing
        _positive(overlap, "overlap (use explicit smoothing for orthogonal states)")
        scores = overlap.log() + lq.unsqueeze(-1) + lk.unsqueeze(-2)
        p, w, err = log_sinkhorn(scores, a, b, self.epsilon, self.iterations)
        states = torch.einsum("...ij,...jkl->...ikl", w.to(v.dtype), v @ v.mH)
        return AttentionResult(states, p, w, a, b, err)


def scale_kraus(operators: Tensor, iterations: int = 32) -> tuple[Tensor, Tensor]:
    """Alternate invertible Cholesky congruences, with no regularization.

    A has shape (..., number_of_operators, m, n). Targets are n/m times
    the output identity and the input identity. Each sweep ends with the
    trace-preserving step. Singular Gram matrices raise a linalg error.
    A finite run gives a residual, never a general feasibility guarantee.
    """
    _iterations(iterations)
    if operators.ndim < 3 or min(operators.shape[-3:]) < 1:
        raise ValueError("expected nonempty (..., r, m, n) operators")
    m, n = operators.shape[-2:]
    a = operators
    for _ in range(iterations):
        left = torch.linalg.cholesky((a @ a.mH).sum(-3))
        a = math.sqrt(n / m) * torch.linalg.solve_triangular(left.unsqueeze(-3), a, upper=False)
        right = torch.linalg.cholesky((a.mH @ a).sum(-3))
        a = torch.linalg.solve_triangular(right.unsqueeze(-3), a.mH, upper=False).mH
    im = torch.eye(m, dtype=a.dtype, device=a.device)
    inn = torch.eye(n, dtype=a.dtype, device=a.device)
    out_err = ((a @ a.mH).sum(-3) - (n / m) * im).abs().amax((-2, -1))
    in_err = ((a.mH @ a).sum(-3) - inn).abs().amax((-2, -1))
    return a, torch.maximum(out_err, in_err)
