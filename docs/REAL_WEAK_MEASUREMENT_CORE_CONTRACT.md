# Finite real weak-measurement core: theorem contract

## Provenance and scope

This contract records a bounded formalization of the supplied
weak-measurement claims in four opt-in Lean owners under
`lean/InfoGeometry/Quantum/`. The source artifact for the interview and the
downloadable Lean packages mentioned in the conversation were not present in
the checkout, so this is not a source-level reproduction of those packages or
an audit of the full transcript.

The owner uses native finite real matrices `Matrix ι ι ℝ`, with `[Fintype ι]`
and `[DecidableEq ι]`. Matrix multiplication remains ordered and no
commutativity assumption on the matrices is made. The scalar coupling is real.

## Exact formalized claims

For `A : Matrix ι ι ℝ` and `t : ℝ`, the source defines

\[
K_\pm(t)=\frac{1\pm tA}{\sqrt{2(1+t^2)}}.
\]

It proves the scalar normalization and positivity, and, under
`A.IsSymm` and `A * A = 1`, proves

\[
K_+^\mathsf{T}K_+ + K_-^\mathsf{T}K_-=I.
\]

For arbitrary real matrices `A` and `ρ`, it proves the exact nonselective
channel identity

\[
\Phi_t(\rho)=K_+\rho K_+^\mathsf{T}+K_-\rho K_-^\mathsf{T}
=\frac{\rho+t^2A\rho A^\mathsf{T}}{1+t^2}.
\]

For symmetric involutive `A`, define

\[
\rho_{\rm even}=\tfrac12(\rho+A\rho A),\qquad
\rho_{\rm odd}=\tfrac12(\rho-A\rho A).
\]

The owner proves reconstruction, the conjugation eigen-identities, and

\[
\Phi_t(\rho)=\rho_{\rm even}
+\frac{1-t^2}{1+t^2}\rho_{\rm odd}.
\]

The eigen-identities require `A * A = 1`. The channel decomposition theorem
currently states symmetry of `A`; this is sufficient for the displayed
algebraic decomposition after substituting the channel formula. Calling the
coefficient an attenuation factor with nonnegative sign requires an additional
restriction `|t| ≤ 1`; for all real `t` its absolute value is at most one, but
it can be negative.

## Relation to existing owners

The following are source-inspected interfaces and current dependencies of the
three original owners (with a fourth real-to-complex bridge added below):

| Existing owner | Actual interface | Current bridge status |
|---|---|---|
| `Quantum/RealWeakMeasurementCore.lean` | Finite real square matrices; explicit matrix `krausPlus`/`krausMinus`, completeness for symmetric involutions, nonselective channel identity, and even/odd conjugation split. | `RealWeakPostselection.lean` proves its generic real-star branch operators equal those matrix branches definitionally. The generic positive-functional response is therefore based on the same branch formula. |
| `Quantum/RealWeakMeasurementPeirceBridge.lean` | Defines `P=(1+A)/2`; proves symmetry, idempotence for `A²=1`, identifies `PeirceSpine.evenGrade P`/`oddGrade P` with the core's `evenPart A`/`oddPart A`, and rewrites the channel as an exact grade-formula identity. | This closes the finite real matrix parity-to-Peirce bridge. Grade identities hold algebraically for any `A`; the channel formula assumes `A.IsSymm`. Idempotence uses `A²=1`; the projection/complete-instrument interpretation uses both hypotheses. |
| `Quantum/BoundaryInstrument.lean` | Complex matrices; `outcomeWeight` uses `Choi.krausMap`, and `normalizer` sums weights for the intervening instrument. It proves nonnegativity under positive boundaries and records `normalizer_sub_overlap`. | `RealWeakMeasurementComplexBridge.lean` embeds each real branch as one Kraus operator under `Bool × Unit`, proves exact outcome-weight, normalizer, and probability transport, proves the family completeness equation in the owner’s product-indexed shape, and transfers `[0,1]` and sum-to-one probability laws under PSD density, symmetric idempotent postselection, and positive overlap. |
| `Quantum/MixedBoundaryReadout.lean` | Complex ordered readout `trace (E * A * ρ) / trace (E * ρ)`. | The bridge proves the punctured calibrated limit equals this readout for entrywise complexifications of real symmetric `ρ`, `P`, and `D`, with positive overlap. General complex Hermitian data and potentially nonzero imaginary weak values are not covered. |
| `OperatorAlgebra/KadisonSchwarzAndQuantumCramerRao.lean` | Real star-algebra positive functionals and Cauchy–Schwarz/Kraus consequences. | Imported by `Quantum/RealWeakPostselection.lean`; its positive-functional predicate supplies the positivity and star-symmetry used for actual branch weights. |
| `OperatorAlgebra/PeirceSpine/Basic.lean` | For an idempotent `P`, defines `invS P`, `evenGrade P`, and `oddGrade P`. | Imported by the Peirce bridge; the new parity components are identified exactly for `P=(1+A)/2`. |

`Quantum/All.lean` imports `RealWeakMeasurementComplexBridge`, which brings
the real-star response owner into the curated quantum import surface.

`Quantum/RealWeakPostselection.lean` now adds the response layer in an
associative real star algebra. For a positive real linear functional `ω`, a
self-adjoint projection `P`, and a self-adjoint observable `D`, it constructs
the same normalized branch expressions and defines each selected branch weight
as `ω (star K * P * K)`. It proves branch-weight nonnegativity, the exact
sum/difference formulas, strict positivity of the actual success denominator
from `ω(P)>0`, and conditional probabilities in `[0,1]` summing to one. It
also proves that dividing the conditional signed mean by `2t` gives
`ω(D*P)/(ω(P)+t²ω(D*P*D))` for nonzero `t`, with punctured limit
`ω(D*P)/ω(P)`. It separately defines exact-gain calibration by
`2t/(1+t²)`, proves its finite response
`(1+t²)ω(D*P)/(ω(P)+t²ω(D*P*D))`, gives its exact bias, and proves the same
punctured limit. Thus both finite-coupling estimators in the reports are now
formalized, with distinct definitions. Kraus completeness is separately
proved under `D* = D` and `D*D=1`; the response and conditional-probability
proofs do not need that involution hypothesis because they normalize by the
actual branch-weight sum. Under `ω(1)=1` and `D*D=1`, a further theorem proves
that exact-gain calibration with no postselection (`P=1`) recovers `ω(D)` at
each nonzero coupling. This supplies the calibration interpretation of the
defined gain under the required hypotheses. The owner also proves the
operator-level identity
`K₊* X K₊ - K₋* X K₋ = detectorGain(t) • ((D*X + X*D)/2)` for every `X`;
this keeps the noncommutative order explicit and requires no commutation of
`D` with `X`.

`Quantum/RealWeakMeasurementPeirceBridge.lean` identifies the parity
decomposition with the repository's existing Peirce grades. For
`P=(1+A)/2`, it proves
`evenGrade P ρ = evenPart A ρ` and
`oddGrade P ρ = oddPart A ρ` as algebraic identities for arbitrary `A`; when
`A²=1`, it also proves `P²=P`, and when `A.IsSymm`, it proves `P.IsSymm`. For
`A.IsSymm`, it rewrites the channel as
`evenGrade P ρ + ((1-t²)/(1+t²)) • oddGrade P ρ`. Thus for a symmetric
involution, `P` is a symmetric idempotent and the complete instrument
attenuates the native Peirce odd grade. The channel grade-formula theorem uses
only symmetry because the identity also holds for non-idempotent `P` formed
from an arbitrary symmetric `A`; the separate idempotence theorem supplies
the additional projection hypothesis.

This general star-algebra layer does not define positive semidefinite matrix
branch states, does not impose `ω(1)=1`, and does not prove a Frobenius or
operator-norm disturbance estimate. Those remain properties of the finite
matrix owner or require a further state/norm interface. The Peirce
grade identification is now proved. The complex boundary-owner bridge is
described below. The causal-fermion-to-measurement map remains open.

## Reconciling the supplied weak-measurement reports

The pasted reports describe related but non-identical layers:

1. The finite real matrix reports construct the same symmetric binary Kraus
   family and derive exact channel/statistics formulas.
2. The general real `StarRing` layer is now formalized in
   `Quantum/RealWeakPostselection.lean`, using the checkout's existing
   `IsPositiveStarFunctional` interface and actual Kraus branch expressions.
3. The examples with limiting readouts `2`, `3`, and `100` use different
   states, effects, and positive functionals. Those values do not conflict;
   they are instance-dependent quotients. The finite binary mean remains in
   `[-1,1]`, while calibrated meter readings can be anomalous.
4. The reports use two distinct finite-coupling calibrations for the same
   raw contrast
   \(\mu_t=2tc/(p+t^2q)\). Dividing by the exact linear detector gain
   \(2t/(1+t^2)\) gives
   \((1+t^2)c/(p+t^2q)\); assigning meter values \(\pm1/(2t)\) gives
   \(c/(p+t^2q)\). These estimators agree in the punctured weak limit \(c/p\)
   but differ at finite strength. The normalization choice must remain an
   explicit part of any reconciled theorem statement.
5. The causal-fermion development in the current checkout is a separate
   operator lane. `CausalFermion/FiniteOperatorKernel.lean` gives a real
   rectangular factorization model and padded characteristic-polynomial
   identity; that owner explicitly labels its arbitrary-`η` object as an
   algebraic analogue. The complex owners `FiniteSpinSpace.lean`,
   `FiniteSpinSpectrumBridge.lean`, `FiniteAlgebraicSpectrum.lean`, and
   `FiniteKappaActionBridge.lean` go further: under their stated finite
   hypotheses they construct a padded algebraic root-modulus list and identify
   the κ-corrected action with its pairwise-square functional. This removes the
   earlier report's “supplied list only” boundary for that finite complex
   lane. It still supplies no map from a closed chain to a measurement state,
   effect, or positive functional, so no theorem currently connects the CFS
   action to the weak instrument. Those CFS owners were already present in the
   broadly dirty checkout and were read-only source-inspected here; their
   current local edits were not rebuilt as part of this task.

## Real-to-complex boundary-instrument bridge

`Quantum/RealWeakMeasurementComplexBridge.lean` reuses the repository's
entrywise `Complex.ofReal` map from
`OperatorAlgebra.PeirceSpine.TwoSheetBKMReal`; it introduces no competing
complexification convention. It proves that generic finite real matrix
positive-semidefiniteness transfers to the complex matrix via the split of a
complex vector into real and imaginary parts. For a PSD real density `ρ`, the
functional `X ↦ trace (ρ * X)` satisfies the existing
`IsPositiveStarFunctional` predicate.

The actual complex `BoundaryInstrument` family has one Kraus operator per
Boolean outcome and a singleton unresolved Kraus index. The module proves its
completeness in the product-indexed shape expected by the existing owner and
identifies each complex outcome weight, the normalizer, and each totalized
conditional quotient with the real branch expression. Separate theorems
establish nonnegativity, the upper bound by one, and sum-to-one only under PSD
density, symmetric idempotent postselection, symmetric observable, and
strictly positive bare overlap. Quotient equality alone is not claimed to
prove probability properties.

The punctured limit theorem assumes the symmetric-involution hypotheses that
make the instrument complete and identifies the limit with the existing
complex `MixedBoundaryReadout.readout` for real-entry symmetric `ρ`, `P`, and
`D`. It does not cover arbitrary complex Hermitian boundary data or weak
readouts with a nonzero imaginary part. This algebraic bridge also does not
construct a causal-fermion state, effect, or positive functional from a closed
chain. The mismatch is substantive: `CausalFermion/FiniteOperatorKernel.lean`
allows arbitrary real `η` and explicitly describes that construction as an
algebraic analogue, while `CausalFermion/FiniteSpinSpace.lean` defines the
induced pairing `-⟪u, A v⟫` on the actual range of a self-adjoint operator and
proves it Hermitian and nondegenerate without asserting positivity. The weak
instrument requires a PSD density and a positive star functional. No theorem
currently constructs those positive inputs, a postselection effect, or a
calibrated observable from a CFS closed chain. Any such bridge must construct
positive data and prove compatibility; it cannot identify the generally
indefinite spin pairing directly with a density.

## Validation record

Environment pins are the repository's existing Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The finite-matrix core passed its focused warnings-as-errors build:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail \
  InfoGeometry.Quantum.RealWeakMeasurementCore
```

The response and Peirce bridge owners passed direct source checking and
focused Lake target builds. The builds reported that the `LeanArchitect`
dependency has local changes; replay also emitted an unrelated deprecated
import warning from `QuantumGeometry.NoncommutativeSLDFisherMetric`. Neither
new owner emitted Lean warnings. Warnings-as-errors success is claimed only
for the core owner, not for targets whose replayed dependencies carry that
warning.

The finite-matrix core's eight, the response module's 24, and the Peirce
bridge's six theorem declarations were checked with `#print axioms`; each
depends only on `propext`, `Classical.choice`, and `Quot.sound`. The native axiom
checker passed the response and Peirce bridge modules. Audit fixtures are task
scratch, not maintained modules.
Strict OpenGauss screening reported zero traps for the response owner, and a
current strict screening pass over all four weak-measurement owners also
reported zero traps. The source-debt and prohibited-token scans were clear
for the response owner. These checks cover only these owners and their
selected import closures; they are not a full repository build.

Independent A-A and QA-A reviewed the response theorem chain, including the
exact-gain calibration and its unpostselected specialization, and separately
reviewed the Peirce grade-formula owner at the recorded source hash. The Peirce
grade identification was also checked by direct Lean and native axiom audit.
The complex bridge was reviewed independently for its real-to-complex
transport and order conventions. Its direct source check passed. The focused
Lake target completed, but the warnings-as-errors build exited nonzero while
replaying pre-existing imported owners with warnings (including
`ChoiCompletePositivity` and `PositiveBoundaryConditioning`); the new bridge
itself emitted no warning. The follow-up normal Lake target remained queued
behind an unrelated repository-wide build and was stopped before it ran. The
strict OpenGauss screener reported zero traps, and two independent reviewers
found no semantic issue in the complex bridge at its recorded source hash.
The status above records an earlier source snapshot. It was superseded by the
current integrated verification below; the source hashes for that verification
are listed separately.

## Current integrated verification

The current weak-measurement owners passed direct Lean checking. The selected
Lake targets `InfoGeometry.CausalFermion` and
`InfoGeometry.Quantum.RealWeakMeasurementComplexBridge` both built with exit
code zero. The bridge target also built its core, postselection, and Peirce
dependencies. Replayed imports emitted pre-existing warnings, so no
warnings-as-errors success is claimed for the weak bridge build. The changed
owners themselves emitted no warnings in direct source checks.

Generated native `#print axioms` certification passed for all declarations in
the four weak owners: 14 declarations in the core, 38 in postselection, 7 in
the Peirce bridge, and 21 in the complex bridge. Their transitive axiom
footprint was only `propext`, `Classical.choice`, and `Quot.sound`. The CFS
native audit covered 112 declarations, including the finite admissible action
bridge. The scoped strict staged proof gate and strict OpenGauss screening
passed for the seven Lean owners; screening also passed for both controlled
contracts. Independent QA-A returned `ACCEPTED_WITH_LIMITED_SCOPE` for the
finite theorem surface and these checks. A repository-wide diff gate was
attempted but could not certify the entire dirty index, which includes
extensive unrelated staged changes. No full-repository build was run.

The CFS-to-weak-instrument map remains open. These checks accept only the
formalized finite algebra, response, Peirce, and stated real-to-complex
transport identities, not trajectory or broader physical claims in the
supplied reports. Full-subtype CFS measures, continuum CFS action, and physical
flow/trajectory constructions remain open.

Current reviewed source hashes:

```text
FiniteAdmissibleAction.lean  d2cf6f34c8669769c7533ef319cd8fe77a72f445ee15212f6f34ad92a7f7162e
RealWeakMeasurementCore.lean  d8b02bf81255ca4d01d646d1e2667703416938e57834d359cf66ebac78ba2e0a
RealWeakPostselection.lean  bf0047de42280b2ef1c2b53171c788db5092c6333aca06fa94c0cd8428355ab0
RealWeakMeasurementPeirceBridge.lean  c3d6d799353754623d9c7e5387833fa63e4a9d0e5064d218529ea1d3774e2036
RealWeakMeasurementComplexBridge.lean  483dc26197326387b2d531e644177dc7ea12b8d2d7b93df88bd2878557526875
```
