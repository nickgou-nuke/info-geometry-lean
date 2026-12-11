"""Trace-weighted rectangular transport for real or complex low-rank factors.

A query or key is a nonzero matrix L with unnormalized state L @ L.mH.
The last three dimensions index tokens, the common space, and factor rank.
The solver is differentiable through the executed iterations on fixed support.
It uses explicit failure for an unmet tolerance. No mass or overlap is floored.
"""

import math
from typing import NamedTuple

import torch
from torch import Tensor, nn


class Coupling(NamedTuple):
    plan: Tensor
    log_plan: Tensor
    residual: Tensor
    iterations: int


class Attention(NamedTuple):
    plan: Tensor
    weights: Tensor
    states: Tensor
    mass_states: Tensor
    a: Tensor
    b: Tensor
    residual: Tensor
    iterations: int


def _settings(epsilon: float, max_iter: int, tol: float) -> None:
    if not math.isfinite(epsilon) or epsilon <= 0:
        raise ValueError("epsilon must be finite and strictly positive")
    if not isinstance(max_iter, int) or max_iter < 1:
        raise ValueError("max_iter must be a positive integer")
    if not math.isfinite(tol) or not 0 < tol < 1:
        raise ValueError("tol must be strictly between zero and one")


def log_sinkhorn(scores: Tensor, a: Tensor, b: Tensor, *,
                 epsilon: float = 1.0, max_iter: int = 300,
                 tol: float = 1e-5) -> Coupling:
    """Solve for the Gibbs kernel exp(scores/epsilon) on the allowed edges.

    Shapes are (..., m, n), (..., m), (..., n). Negative infinity forbids an
    edge. The residual is the maximum relative marginal error per batch item.
    Total masses may be nonunit. They must agree within floating point error.
    """
    _settings(epsilon, max_iter, tol)
    if scores.ndim < 2 or scores.numel() == 0:
        raise ValueError("scores must have two nonempty trailing dimensions")
    if a.shape != scores.shape[:-1] or b.shape != scores.shape[:-2] + scores.shape[-1:]:
        raise ValueError("expected matching batch, row and column dimensions")
    if scores.dtype not in (torch.float32, torch.float64) or any(
        x.device != scores.device or x.dtype != scores.dtype for x in (a, b)
    ):
        raise ValueError("use one device and one real float32 or float64 dtype")
    if any(not torch.isfinite(x).all() or not (x > 0).all() for x in (a, b)):
        raise ValueError("marginals must be finite and strictly positive")
    amass, bmass = a.sum(-1), b.sum(-1)
    if not torch.isfinite(amass).all() or not torch.isfinite(bmass).all():
        raise ValueError("marginal totals must be finite")
    if not torch.allclose(amass, bmass, rtol=16 * torch.finfo(a.dtype).eps, atol=0):
        raise ValueError("row and column marginal masses disagree")
    support = scores.isfinite()
    if not (support | scores.isneginf()).all():
        raise ValueError("scores must be finite or negative infinity")
    if not support.any(-1).all() or not support.any(-2).all():
        raise ValueError("every positive marginal needs at least one allowed edge")

    # Row and column constants only shift the corresponding dual potentials.
    kernel = scores - scores.amax(-1, keepdim=True)
    kernel = (kernel - kernel.amax(-2, keepdim=True)) / epsilon
    if not (kernel.isfinite() == support).all():
        raise ValueError("score range overflows this dtype at the supplied epsilon")
    la, lb = a.log(), b.log()
    v = torch.zeros_like(b)
    for step in range(1, max_iter + 1):
        u = la - torch.logsumexp(kernel + v.unsqueeze(-2), dim=-1)
        v = lb - torch.logsumexp(kernel + u.unsqueeze(-1), dim=-2)
        # Fix the additive gauge without changing any entry of log P.
        shift = v.mean(-1, keepdim=True)
        u, v = u + shift, v - shift
        if step == 1 or step % 5 == 0 or step == max_iter:
            log_plan = kernel + u.unsqueeze(-1) + v.unsqueeze(-2)
            plan = log_plan.exp()
            with torch.no_grad():
                row = ((plan.sum(-1) - a) / a).abs().amax(-1)
                col = ((plan.sum(-2) - b) / b).abs().amax(-1)
                residual = torch.maximum(row, col)
                if not residual.isfinite().all():
                    raise RuntimeError("nonfinite transport residual, use float64 or larger epsilon")
                if (residual <= tol).all():
                    return Coupling(plan, log_plan, residual, step)
    raise RuntimeError(
        f"Sinkhorn residual {residual.max().item():.4g} after {max_iter} iterations. "
        "Check support feasibility, precision, epsilon and iteration budget."
    )


def _unit_factors(factors: Tensor) -> tuple[Tensor, Tensor]:
    """Compute L / ‖L‖_F and log Tr(LL†) without squaring large factors."""
    scale = factors.abs().amax((-2, -1))
    if not scale.isfinite().all() or not (scale > 0).all():
        raise ValueError("all factors must be finite with strictly positive trace")
    scaled = factors / scale[..., None, None]
    mass = scaled.abs().square().sum((-2, -1))
    unit = scaled / mass.sqrt()[..., None, None]
    return unit, 2 * scale.log() + mass.log()


class DensitySinkhorn(nn.Module):
    """Balanced attention using squared Frobenius overlaps and trace marginals.

    The key matrices define both keys and values. Optional per-key isometries
    move values into a common output space. States are conditional mixtures of
    trace one. Mass states retain the actual row mass of the computed plan.
    """

    def __init__(self, epsilon: float = 1.0, max_iter: int = 300, tol: float = 1e-5):
        super().__init__()
        _settings(epsilon, max_iter, tol)
        self.epsilon, self.max_iter, self.tol = epsilon, max_iter, tol

    def forward(self, q: Tensor, k: Tensor, *, isometries: Tensor | None = None,
                mask: Tensor | None = None) -> Attention:
        """Use (..., m, d, rq) queries and (..., n, d, rk) keys."""
        if q.ndim < 3 or k.ndim < 3 or not q.numel() or not k.numel():
            raise ValueError("each input needs nonempty token, space and rank axes")
        if q.shape[:-3] != k.shape[:-3] or q.shape[-2] != k.shape[-2]:
            raise ValueError("batch and state dimensions must agree")
        if q.dtype not in (torch.float32, torch.float64, torch.complex64, torch.complex128):
            raise ValueError("expected float32, float64, complex64 or complex128")
        if q.dtype != k.dtype or q.device != k.device:
            raise ValueError("query and key devices and dtypes must agree")
        qhat, lq = _unit_factors(q)
        khat, lk = _unit_factors(k)
        a, b = lq.softmax(-1), lk.softmax(-1)
        # Tr(Q_i K_j) = ‖L_qi† L_kj‖_F². The two removed log masses are
        # additive row/column terms and cancel for fixed marginals.
        gram = qhat.mH.unsqueeze(-3) @ khat.unsqueeze(-4)
        magnitude = gram.abs()
        scale = magnitude.amax((-2, -1))
        allowed = scale > 0
        if mask is not None:
            if mask.dtype != torch.bool or mask.device != q.device or mask.shape != scale.shape:
                raise ValueError("mask must be boolean with the full plan shape on the input device")
            allowed = allowed & mask
        # Avoid log(0) and its undefined backward even on masked-out entries.
        safe_scale = torch.where(allowed, scale, 1.0)
        square = (magnitude / safe_scale[..., None, None]).square().sum((-2, -1))
        scores = 2 * safe_scale.log() + torch.where(allowed, square, 1.0).log()
        scores = scores.masked_fill(~allowed, -torch.inf)
        result = log_sinkhorn(scores, a, b, epsilon=self.epsilon,
                              max_iter=self.max_iter, tol=self.tol)
        values = khat
        if isometries is not None:
            if (isometries.shape[:-2] != k.shape[:-2] or isometries.shape[-1] != k.shape[-2]
                    or isometries.device != k.device or isometries.dtype != k.dtype):
                raise ValueError("expected per-key maps of shape (..., n, d_out, d)")
            identity = torch.eye(k.shape[-2], device=k.device, dtype=k.dtype)
            err = 64 * torch.finfo(k.real.dtype).eps
            if not torch.allclose(isometries.mH @ isometries, identity, rtol=err, atol=err):
                raise ValueError("value maps must be isometries")
            values = isometries @ values
        density = values @ values.mH
        rows = result.plan.sum(-1, keepdim=True)
        weights = result.plan / rows
        # Conditioning before mixing keeps trace one even for subnormal row masses.
        states = torch.einsum("...ij,...jkl->...ikl", weights.to(k.dtype), density)
        mass_states = states * rows.unsqueeze(-1)
        return Attention(result.plan, weights, states, mass_states, a, b,
                         result.residual, result.iterations)
