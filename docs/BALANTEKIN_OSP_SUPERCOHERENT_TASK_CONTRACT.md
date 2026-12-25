# Balantekin–Schmitt–Barrett OSp coherent-state formalization contract

**Status:** `[bucket_3_open_debt]`. No OSp supercoherent-state overlap theorem is
claimed by this checkout change.

## Requested claim

Formalize the coherent-state inner product for the harmonic-oscillator
representation of `OSp(1|2N, ℝ)`, in particular the proposed expression
`Ber(I - W♯ W)⁻¹`.

## Source boundary

The bibliographic record and abstract for A. B. Balantekin, H. A. Schmitt, and
B. R. Barrett, “Coherent states for the harmonic oscillator representations of
the orthosymplectic supergroup Osp(1/2N, ℝ),” *J. Math. Phys.* 29 (1988),
1634–1639, DOI [10.1063/1.528189](https://doi.org/10.1063/1.528189), support that
the paper constructs coherent states, discusses an invariant measure obtained
from a supercoset transformation, treats a generalized Bogoliubov
transformation mixing bosons and fermions, and gives a simple oscillator
example. The full text and the particular overlap formula above were not
verified in this task. Treat that formula as a proposed target, not as a
statement attributed to the paper.

## Existing Lean owner and mismatch

`InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian` defines
`OSpMat n b ℝ` as an ordinary finite real matrix on
`((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b))`. Its `berezinianRatio` is the classical
determinant ratio

```text
det(M₁₁ - M₁₂ Dinv M₂₁) / det(M₂₂)
```

using a Schur complement. The owner proves finite block-matrix identities; it
does not define a supercommutative coefficient algebra, a unitary
`OSp(1|2N, ℝ)` representation, a coherent-state vector map, or a Hilbert/super
inner product. Consequently, renaming the inverse of `berezinianRatio` as a
coherent-state overlap would not formalize the requested physics.

## Closure requirements

Before promoting a Lean theorem for the requested overlap:

1. Inspect the full paper and record the exact coherent-state parametrization,
   inner product, normalization, and coefficient conventions. Verify whether
   the proposed `Ber(I - W♯ W)⁻¹` formula is actually stated or derived there.
2. Define the relevant supernumber or supermodule carrier and the
   representation/coherent-vector map. State the admissible domain and
   invertibility hypotheses for every Berezinian or inverse used.
3. Prove that the representation inner product agrees with the source's
   Berezinian expression, then compile the focused owner and audit its axiom
   dependencies.

Until these inputs exist, the finite real block-Berezinian results remain
available as algebraic infrastructure, but the supercoherent inner-product
claim remains open.
