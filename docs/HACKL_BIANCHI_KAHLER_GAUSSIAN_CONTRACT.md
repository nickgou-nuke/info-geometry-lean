# Hackl–Bianchi Kähler Gaussian Extension Contract

## Provenance and owner

This extension is motivated by Hackl and Bianchi, “Bosonic and fermionic Gaussian
states from Kähler structures,” arXiv:2010.15518. The owner is
`InfoGeometry.Analysis.HacklBianchiKahlerGaussian` in
`lean/InfoGeometry/Analysis/HacklBianchiKahlerGaussian.lean`.
The repository's pinned toolchain and Mathlib manifest, rather than the paper's
publication date or a proposed Lean version, determine the compiler environment.

The owner works with finite square matrices indexed by `Fin n`. Its `KahlerTriple`
assumes mutually inverse matrices `G, g` and `Ω, ω`, transpose symmetry/skew
symmetry, the two formulas for `J`, and `J * J = -1`. Results using these fields
are conditional on the structure fields; they do not construct an analytic
Gaussian state or an infinite-dimensional phase space.

`InfoGeometry.All` also imports a parallel `QuantumGeometry` bridge under a
different namespace. This extension adds declarations only to the Analysis
owner; it does not claim that the parallel bridge exposes these declarations.

## Theorem contracts

1. **Relative complex structures.** In an arbitrary ring, with `J² = -1`,
   `T * T_inv = 1`, and `T * J * T = J`, `relativeJ (T * J * T_inv) J = T * T`.
   The separate anticommuting theorem assumes `T * J + J * T = 0` and proves
   `T * J * T_inv = -J` and relative structure `-1`. These conditions are
   distinct. The inverse supplied is a right inverse; no two-sided inverse is
   inferred in these ring-generic results.

2. **Matrix group and Lie-algebra facts.** The orthogonal and symplectic inverse
   formulas are for finite square real matrices and use the triple's inverse
   forms. The `sp`/`so` form criteria reuse `K.IsSp` and `K.IsSo`; aliases do
   not introduce new predicates. `J_in_groups_and_algebras` states the exact
   matrix predicates. Conjugation transport assumes both inverse equations
   `M_inv * M = 1` and `M * M_inv = 1`; the stabilizer conclusions additionally
   require the stated orthogonal, symplectic, or commuting hypothesis.

3. **Complex projectors and two-point matrix.** `toComplex` is entrywise
   `Complex.ofReal`. For real `J` with `J² = -1`, the defined matrices
   `projPlus` and `projMinus` are idempotent, mutually annihilating, sum to the
   identity, and have the stated `±i` eigenvalue equations. `C2` is defined as
   `(G + i Ω)/2`; the two projection identities are finite matrix identities
   under `KahlerTriple`'s fields. The general compatibility equivalence is for
   arbitrary real matrices `G, Ω, J`. It concludes
   `(1 + J * J) * G = 0`; that statement alone does not cancel `G`.

4. **Number pairing and Hilbert–Schmidt identities.** The number pairing is a
   trace of finite complex matrices. The bosonic and fermionic relative-trace
   formulas each assume the corresponding preserved form (`Ω` or `G`). The
   Hilbert–Schmidt trace identities assume a two-sided inverse for `M` and
   orthogonal or symplectic preservation. They are trace equalities; no
   positivity or norm interpretation beyond the stated formula is proved.

5. **Quadratic generators and ground-state algebra.** The bosonic generator
   uses the symmetric part of an arbitrary real matrix `h`; the fermionic
   generator uses its skew part. Their conclusions are membership in the
   existing finite-matrix `IsSp`/`IsSo` predicates. `groundStateJ_properties`
   assumes a two-sided inverse for `K_abs`, commutation of `K_ham` with
   `K_abs`, and `K_abs² = -K_ham²`; it does not construct an operator absolute
   value or establish spectral positivity. The stationary shift identity is
   conditional on `h * h_inv = 1`.

6. **Mixed one-mode bounds and entropy.** The mixed boson and fermion bounds
   concern scalar multiples of the standard `2 × 2` matrix `stdΩ2`. The boson
   statement assumes `sinh β ≠ 0`; the fermion denominator is nonzero by the
   real hyperbolic-function facts. `bosonEntanglement` is the scalar expression
   in its definition, and its theorem proves nonnegativity for real `r`. These
   do not establish bounds or entropy formulas for arbitrary multimode mixed
   Gaussian states.

## Reused source and open scope

The owner already contains `relativeJ_cartan_eq_sq`,
`relativeJ_anticomm_eq_neg_one`, `isSp_iff_symm_h`, and
`isSo_iff_skew_h`; the extension reuses them instead of duplicating their
proofs. The aliases `IsSpAlg` and `IsSoAlg` are definitionally the existing
predicates.

The file proves finite-dimensional algebraic consequences only. It does not
construct the Gaussian Hilbert spaces, prove the full statements for arbitrary
mixed Gaussian covariance operators, or establish the infinite-dimensional
unitary-group claims. Compilation, axiom-dependency output, and semantic review
must each be reported at their own scope.
