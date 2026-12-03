# Kummitus: source reduction and regular residue transport

## Frozen intake and provenance

The intake is Carlo Marzo, *Kummitus: a light-weight toolbox for counting DOF in
perturbative QFT*, arXiv:2603.22451v1 (23 March 2026), supplied as a 12-page PDF.
Its SHA-256 is
`e5fe7cb490bc08fa9deac08646b0839dfa3a7831f35a517e65856f3f67f16184`.
The repository base is `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The unchanged toolchain is Lean 4.34.1 with Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The accompanying implementation was inspected statically at
[CarloO3/Kummitus, commit 24ff4e5](https://github.com/CarloO3/Kummitus/tree/24ff4e5cd3bf84d8a27207f084274cb62fb326b0),
including `Kummitus.wl` and `SystemSolver.wl`. This is the October 2026 V2 code,
not an asserted byte-for-byte implementation of the March paper. No Wolfram
execution or certification of that program is claimed.

## Atomic claims and their status

| Source | Mathematical obligation | Formal target or boundary |
| --- | --- | --- |
| Eqs. (4), (6), (7) | All admissible sources satisfy the gauge constraint, and the constraint captures the entire admissible subspace. | Native closed-range self-adjoint operator and a complete generator whose range equals the kinetic kernel. |
| Eq. (8) | Saturation removes the choice of a valid generalized inverse. | Prove equality of native bilinear forms on the operator range from `AGA = A`; instantiate the existing constructed Moore–Penrose inverse. |
| Section VII, pp. 4–5 | A source parametrization is sound, complete, and nonredundant. | Construct a native linear equivalence with the constraint kernel from an invertible pivot block. |
| Eqs. (11), (12) and Section VII | Regular changes of source coordinates preserve the leading coefficient and its invariants. | Prove an actual punctured matrix limit and invertible congruence preservation of nonvanishing, rank, and native quadratic signature. |
| Eq. (10), Fig. 1 | At nonzero null momentum, the four-dimensional Lorentz source constraint has two transverse directions after quotienting its radical. | Reuse the repository's `eta4`; construct the Ward source space, its radical, and an equivalence of its quotient with `Fin 2 → ℝ`. |
| Ghost/particle/DOF interpretation | Identify analytic pole data with physical states, unitarity, or causality. | Open physical debt. The finite real quotient dimension is not by itself a quantum theorem. |

## Existing owners and native carriers

Repository searches covered both `lean` and `src`, followed by the definitions
and proofs in the relevant owners. The bounded owner review is recorded here;
it is not a claim that every repository declaration was semantically audited.

* `Singular.MoorePenrose` constructs `moorePenroseInverse` for closed-range
  continuous linear maps between complete inner product spaces. The new
  saturation results use that operator and its proved first Penrose equation.
  They do not introduce an inverse-existence record.
* `Physics.SolderingSpinConnectionBogoliubov.eta4` is the existing real
  four-dimensional metric with signature `(+---)`. Its native `Matrix.toBilin'`
  is the Maxwell form; no second metric is defined.
* Mathlib `LinearMap.coprod`, `LinearMap.ker`, `LinearEquiv`, native bilinear
  restriction, `LinearMap.quotKerEquivRange`, and submodule quotients provide the
  source and quotient carriers.
* Mathlib matrix topology supplies actual `Tendsto` statements. Matrix rank
  and `QuadraticMap.IsometryEquiv` with native `sigPos`/`sigNeg` provide the
  congruence invariants.
* Existing Drazin, Schur, Peirce, graph-chart, and scalar-residue owners were
  inspected. An arbitrary Drazin inverse need not satisfy `AGA = A`; the new
  theorem therefore uses precisely the required inner-inverse equation.
  Scalar partial-fraction identities do not establish the moving matrix limit.

## Ground-truth contracts

### Complete source parametrization

Let `D`, `F`, and `W` be modules over a ring, `d : D ≃ₗ[R] W`, and
`f : F →ₗ[R] W`. The constraint is the actual linear map
`d.toLinearMap.coprod f : D × F →ₗ[R] W`. The free parameter `y` maps to
`(-d.symm (f y), y)`. The target is a constructed linear equivalence from `F`
to the kernel, with inverse the second projection. The pivot equivalence is
an explicit hypothesis; the theorem does not prove that a symbolic solver
finds such a pivot, or that a parameter-dependent pivot stays invertible.
The finrank corollary preserves native `Module.finrank` without asserting
finiteness; for finite-dimensional free blocks it is the ordinary dimension
equality. Native finrank is zero for infinite-dimensional spaces.

### Canonical saturation

In an arbitrary star ring, retain the exact order of products. For `A* = A`
and `AGA = A`, prove `(Ax)* G (Ay) = x* A y`, hence independence of `G`.
Transport an inner inverse under `A ↦ U* A U` by
`G ↦ U⁻¹ G (U*)⁻¹`, and sources by `j ↦ U* j`.

On a complete real Hilbert space, assume `A.adjoint = A` and closed range.
For `N : F →L[ℝ] E` with `N.range = A.ker`, derive
`N.adjoint j = 0 ↔ j ∈ A.range`. Restrict the native bilinear form
`(j,k) ↦ inner ℝ j (G k)` to that range, and prove equality with the form
obtained from the already constructed Moore–Penrose inverse.

These are fixed-parameter statements. At a pole the kinetic kernel may enlarge
beyond the persistent gauge range. No theorem promotes the enlarged on-shell
kernel to a gauge kernel or substitutes the pointwise Moore–Penrose inverse
for the limit of an off-shell propagator. Arbitrary congruence preserves the
inner-inverse equation; covariance of the fixed-metric Moore–Penrose choice
is not asserted.

### Regular matrix leading coefficients

For real finite full matrices, use the punctured filter `𝓝[≠] (0 : ℝ)`.
From `t^r • S(t) → R` and `U(t) → U₀`, derive
`t^r • (U(t)ᵀ * S(t) * U(t)) → U₀ᵀ * R * U₀`.
If `U₀` is a unit, prove preservation of nonzero coefficient and rank, and
construct the quadratic isometry using the actual matrix action.

At `r = 1`, this is the simple-pole coefficient criterion. It does not assert
a Laurent expansion exists. For higher `r`, this describes the leading
coefficient at that scale; the coefficient of degree `-1` can also depend
on derivatives of `U`. Signature statements concern the native real
quadratic form; interpreting signature as matrix eigenvalue signs additionally
requires symmetry. No commuting-factor or scalar replacement is made.

### Maxwell null-momentum quotient

The carrier is `Fin 4 → ℝ`. For nonzero `ω`, take momentum
`(ω,0,0,ω)`. The existing Lorentz form makes this momentum nonzero and null.
Its Ward equation is exactly `J 0 = J 3`. The native source space has an
explicit three-parameter linear equivalence. Its restricted bilinear form is
`-J 1 * K 1 - J 2 * K 2`; its radical is precisely
`t ↦ (t,0,0,t)`. Construct the quotient equivalence to `Fin 2 → ℝ` and
prove dimensions `3`, `1`, and `2`, with pairing compatibility.

The theorem is real finite linear algebra at a specified nonzero null
momentum. Deriving Maxwell's kinetic operator, its analytic propagator, its
residue normalization, and the physical interpretation remains separate.

## Source audit: conditions that cannot be silently promoted

* The paper's off-diagonal `Pᵢⱼ` in Eq. (5) are matrix units, not individually
  Hermitian idempotents. No theorem assumes that prose shortcut.
* Nonsingularity of an arbitrarily selected submatrix alone does not prove
  `AGA = A`. A complete complement or the inner-inverse equation must be
  established.
* Back-substitution establishes soundness, not completeness. The inspected
  solver also clears denominators and parameter-only factors; valid use
  requires the corresponding nonvanishing assumptions or parameter strata.
* The inspected `SolveSystemFull` defaults `"SingularityCheck"` to `None`,
  and the massless call supplies no override. Regularity at a pole is therefore
  an explicit mathematical obligation, not an assumed property of that call.
* The inspected high-pole checks examine coefficients `-2` and `-3`. They do
  not certify that every Laurent coefficient below degree `-1` vanishes. Determinant
  zeros alone also do not determine the saturated pole order or residue rank.
* Positive trace alone does not imply a positive semidefinite residue.
  No new trace-as-positivity criterion is introduced.

## Dependency order and verification

The proved chains are: pivot equivalence → complete source parametrization;
first Penrose equation → saturation independence → canonical restricted form;
self-adjoint closed range + complete generator → admissible-source
characterization; actual scaled limits → congruent coefficient → invariant
rank/signature; actual Ward equation → restricted form → radical → transverse
quotient. Connections between these chains require their stated hypotheses;
conceptual similarity is not a formal dependency.

Generation candidates, independent semantic audits, and acceptance reviews
are separate. The exact seven-module source closure passed the maintained
checker on 3 December 2026. All four new owners compiled with zero warnings.
They contain 44 explicit theorems and 11 definitions. The native owner-based
audit checked 106 declarations, including generated declarations, and reported
only `propext`, `Classical.choice`, and `Quot.sound`.

The machine-readable [kernel report](KUMMITUS_KERNEL_REPORT.json) records the
source SHA-256 values, dependency fingerprints, helper hashes, compilation
results, and declaration counts. The [native axiom output](KUMMITUS_AXIOMS.txt)
records the owner audit. The report's local revision is the base checkout;
its source hashes identify the exact additions checked before committing.
Unmodified imported owners produced 14 warnings in `Singular.MoorePenrose`
and two in `Physics.SolderingSpinConnectionBogoliubov`; these are recorded
separately from the zero warnings in the new owners.

The successful scoped command was:

```bash
python3 tools/quality/check_clifford_dirac.py \
  --mathlib-root /workspace/scratch/882633407e39/runtime-support-20261203/mathlib \
  --lean /workspace/scratch/882633407e39/runtime-support-20261203/lean-4.34.1-linux/bin/lean \
  --output /workspace/scratch/fa19fe8e26e8/kummitus-verification --incremental \
  --target InfoGeometry.Singular.GaugeSaturatedPropagator \
  --target InfoGeometry.Analysis.RegularResidueCongruence \
  --target InfoGeometry.Physics.MaxwellSourceReduction \
  --target InfoGeometry.LinearAlgebra.CompleteSourceParametrization
```

The incremental run reused only unchanged dependencies whose fingerprints and
artifact hashes matched the earlier run; it recompiled all four changed
owners and ran the native axiom audit. No audit-skip option was used.
`.github/workflows/kummitus-source-reduction.yml` reproduces this source-closure
check from the repository's exact dependency pin, rejects warnings in the
four owners, and retains the native evidence as a workflow artifact.

The maintained root Lake attempt is separate:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Analysis.RegularResidueCongruence \
  InfoGeometry.LinearAlgebra.CompleteSourceParametrization \
  InfoGeometry.Physics.MaxwellSourceReduction \
  InfoGeometry.Singular.GaugeSaturatedPropagator
```

It exited 1 while loading the baseline configuration because the recorded
Stacks path lacked its `lakefile.toml`. The path preflight also identified
uninitialized HomotopyHypothesis/GIFT gitlinks and an absent Atlas path with
no tracked source or gitlink. Restoring exact recorded gitlinks does not
provide the missing Atlas provenance. No full root/umbrella acceptance or
publication-gate pass is claimed by the scoped kernel report.

The lexical vacuity scanner flags short definitional readouts
(`sourceMap_apply`, `sourceEquiv_symm_apply`, `saturatedBilinForm_apply`,
`mem_sourceSpace`, `quotientEquivTransverse_mk`) and the quotient-pairing
compatibility lemma as `trivial_surface`. These expose the operations of
the new native constructions or evaluate their proved compatibility; none
assumes a target conclusion or introduces an empty carrier. Independent
semantic review accepts these readouts. Proofs are kept short rather than
artificially expanded to evade the scanner. The CI scanner fails on errors,
and reports these warnings for review. The placeholder scanner's five soft
automation-only findings in the Maxwell owner are similarly reviewed against
the actual kernel, quotient equivalence, and matrix evaluation; there are no
hard placeholder findings.
