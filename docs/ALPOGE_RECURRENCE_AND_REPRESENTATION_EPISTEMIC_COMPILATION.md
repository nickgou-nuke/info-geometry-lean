# ALPOGE recurrence and representation connections: epistemic compilation

## Status and scope

This document converts the supplied cross-repository assessment into source-backed
Lean targets for the current checkout. It is not evidence that the external
statements-only collection has been formalized here, and it does not promote any
of its headline conjectures. The archive's exact file contents and the stated
`sorry` status have not been independently audited in this task. The repository
search below is bounded to `lean/InfoGeometry` and `lean/Omega`.

## Claim ledger

| Claim | Current owner evidence | Classification |
|---|---|---|
| A finite-dimensional complex matrix has a scalar trace-power recurrence. | `Omega/Zeta/SyntaxTraceLinearRecurrence.lean`, theorem `Omega.Zeta.paper_zeta_syntax_trace_linear_recurrence`, derives coefficients from `Matrix.charpoly` and Cayley–Hamilton. | Proved in the current owner, with its stated `d > 0` and complex-matrix hypotheses. |
| The trace recurrence is exposed through Mathlib's native `LinearRecurrence.IsSolution`. | `Omega/Zeta/SyntaxTraceLinearRecurrence.lean` now contains `paper_zeta_syntax_trace_isLinearRecurrence`, constructed from the existing trace identity with negated coefficients. | Source-level proof added; Lean validation is queued and not yet established. |
| A general linear observation of powers satisfies a recurrence from a monic annihilating polynomial. | The matrix trace owner is a concrete complex-matrix instance; no arbitrary-module theorem is yet in the owner. | Open generalization over a commutative coefficient ring and module. Mathlib's `LinearRecurrence` is over a commutative semiring; the polynomial and operator evaluation proof still needs Lean validation. |
| Drazin decomposition kills the complementary part after its index. | `InfoGeometry/Canonical/DrazinCoreFlow.lean`, `IsDrazinInverse.pow_mul_complementaryProjection_eq_zero_of_le`: `k ≤ m → a^m * complementaryProjection a b = 0`. | Proved with the theorem's Drazin-inverse hypotheses. |
| A Drazin core with a certified period has eventually periodic powers. | `DrazinCoreFlow.lean` now states `pow_add_eq_pow_of_projection_period`, using the actual complementary-tail theorem and explicit core-period certificate. | Source proof added; queued owner check has not yet returned. The period is additional data, not a consequence of Drazin existence. |
| `masterP25 T = 0` implies `T^(n+24) = T^n` for `n ≥ 1`. | `CyclotomicOperatorSpine.lean` now contains `masterP25_pow_add_24_eq_pow` and linear-observation finite-prefix results. | Source proof added; queued owner check has not yet returned. This must not be conflated with a spectral-root condition, which alone need not remove Jordan growth. |
| A normalizer transports the fixed submodule `V^I` into itself. | For `g ∈ N_G(I)`, `v ∈ V^I`, and `h ∈ I`, the action law rewrites `h • (g • v)` as `g • ((g⁻¹hg) • v)`, and `g⁻¹hg ∈ I`. | Open bridge target; this restriction statement needs no division by `|I|`. |
| The fixed-space dimension defect is nonnegative. | No owner was identified in the bounded search. For finite-dimensional `V`, the intended proof is `V^H ∩ V^K = V^{⟨H,K⟩}`, `V^H + V^K ≤ V^{H∩K}`, followed by the subspace dimension formula. | Open algebraic target; requires finite-dimensional representation and subgroup action hypotheses. |
| The external Skolem, Artin/Dedekind, and Zilber–Pink headline claims follow from these bridges. | No matching owner names were found in `lean/InfoGeometry` or `lean/Omega`. | Not established; retain as external/open claims. |

## Exact recurrence contract

## Additional scope boundaries

The normalizer action on `V^I` is characteristic-free: if `g` normalizes `I`, the representation law and `g⁻¹hg ∈ I` prove that `g` maps fixed vectors to fixed vectors. Invertibility of `|I|` belongs only to averaging-projector constructions and complementary splitting.

State the fixed-space defect initially as the additive inequality
`finrank(V^H) + finrank(V^K) ≤ finrank(V^(H ∩ K)) + finrank(V^(H ⊔ K))`.
This avoids truncated natural subtraction. Effectiveness of the associated virtual character is a later conditional result requiring Frobenius reciprocity and the inequality for every irreducible representation; entire continuation additionally requires Artin holomorphy.

The proposed cubic Cartan-involution argument uses an actual derivation `A = ad(J)` and `A^3 = -A`. The `[p,p]` bracket calculation requires cancellation of `3`, available over characteristic zero (or with an explicit torsion-free/invertibility hypothesis). The Killing-form symmetry and positivity claims remain separate obligations.

The ERH-to-repository-contract bridge must establish a nonzero continuation, compare zero orders away from `s = 1`, and invoke meromorphic uniqueness for arbitrary continuations. These are not consequences of the Euler product alone.

For `A : Matrix (Fin d) (Fin d) ℂ` with `0 < d`, the existing owner proves

```lean
∃ c : Fin d → ℂ, ∀ n,
  Matrix.trace (A ^ (n + d)) +
    ∑ i : Fin d, c i * Matrix.trace (A ^ (n + i.val)) = 0
```

The proposed Mathlib bridge should instantiate `LinearRecurrence ℂ` with order
`d` and coefficients `-c`. Its proof obligation is the precise conversion of
the displayed equation to `IsSolution`; a follow-on finite-initial-state result
may use `LinearRecurrence.eq_iff_eqOn_range_order`. This bridge is useful only
if consumers can use the native recurrence API; do not add a duplicate sequence
or an unused wrapper.

The cyclotomic owner now contains `recurrenceOfPoly` and
`isSolution_of_aeval_monic_eq_zero`: for a monic annihilating polynomial over
`[CommRing R]`, an arbitrary module observation `ℓ ((A ^ n) v)` is stated as a
Mathlib `LinearRecurrence.IsSolution`. The theorem has been added but its queued
Lean check has not yet returned.

## Exact Drazin-periodicity contract

Let `h : IsDrazinInverse a b k`, `k ≤ m`, and let `P` and `Q` be the owner's
`projection a b` and `complementaryProjection a b`. The intended theorem is
conditional on an explicit positive period `r` satisfying `a^r * P = P` and
should conclude `a^(m+r) = a^m`. Its proof must cite the owner's actual
projection decomposition and complementary-tail theorem, then establish the
period identity on `P`; no general Drazin theorem supplies a periodic core.

Predicate-independent eventual-periodicity reductions and `masterP25`
observation corollaries have been added to the cyclotomic owner. Zero existence
and a universal predicate reduce to the prefix `n < 25`; the corresponding Lean
check is queued, not yet validated. No Skolem decision procedure follows merely
from this finite reduction when coefficients are arbitrary reals.

## Exact subgroup-defect contract

For a finite-dimensional representation `V` of a group `G` and subgroups `H,K`,
define

```text
δ(H,K) = finrank(V^(H ∩ K)) + finrank(V^⟨H,K⟩)
          - finrank(V^H) - finrank(V^K).
```

The intended proof identifies `V^H ⊓ V^K` with `V^⟨H,K⟩`, proves
`V^H ⊔ V^K ≤ V^(H ⊓ K)`, and applies the finite-dimensional submodule
dimension identity. Keep this invariant distinct from a commutator or
noncommuting-projector defect: one does not imply the other. The averaging
projector presentation additionally requires that the subgroup order be a
unit in the coefficient ring.

## Promotion and implementation order

1. Prove the native `LinearRecurrence` bridge in the existing trace-recurrence
   owner and build that owner.
2. Prove the polynomial identity `masterP25 T = 0 → T^25 = T` and the resulting
   period-24 law in the existing cyclotomic owner; build that owner.
3. Prove the conditional Drazin-core periodicity theorem in
   `DrazinCoreFlow.lean`; build that owner.
4. Separately prove the subgroup fixed-space defect in an existing
   representation owner only after confirming its precise API and consumers.

Each item is an independent proof task and must be validated before the next
is described as proved. The supplied ALPOGE headline claims, arithmetic
continuation, zero-location, and global finiteness statements remain outside
this scope.

## Validation record

This is a source-contract document. No new Lean theorem is claimed here. The
source review inspected the four owners and Mathlib recurrence API named above;
no fresh Lean build of these owners has been run as part of this document.
