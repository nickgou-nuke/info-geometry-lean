# Negative Clifford phase, compact closure, and metriplectic maps

## Verification status

The implementation is a review candidate pending the complete kernel and
declaration-axiom checks. Text scans and the staged proof gate alone do not
certify the theorems below. The scoped workflow
records compilation and transitive axiom evidence for the exact submitted
source revision. A successful scoped check is not a whole-repository build.

## Theorem contract

This work follows the request to formalize the relation between the internal
imaginary unit, the split `(5,5)` metric, the five-grade closure, para geometry,
and metriplectic geometry. The research context is Mastoridis and Kalogirou,
*Algebraic decomposition and topological fibrations of the U(4) → SU(2)
quotient space*, Annals of Physics 494 (2026), 170680. The formal statements
below concern the repository's existing finite Clifford and matrix carriers.

The implementation starts from main
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, with Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Neither pin is changed.

The native carrier is
`V55 = (Fin 5 → ℝ) × (Fin 5 → ℝ)` with the existing `Q55`, its native
`CliffordAlgebra`, and the ordinary commutator `X * Y - Y * X`. The polar
bilinear form is twice the diagonal signature form. The matrix carrier is
the existing real `MatStage 5`, with 32 rows and columns.

| Owner | Constructed statement |
| --- | --- |
| `Clifford/NegativeCliffordForm` | Extracts the existing negative coordinate form and generators while preserving their namespace, statements, and proofs. |
| `Clifford/Cl55NegativeFiveEmbedding` | Constructs the isometry `v ↦ (0,v)`, its injective native Clifford algebra map, and an algebra equivalence with its actual image. The ordered five-volume maps to the existing `R_T`. |
| `Clifford/Cl55GlobalSheetParaMetricBridge` | Proves `R_T² = -1`, negative-generator commutation, positive-generator anticommutation, and noncentrality in full `Cl55`. Its existing Pin lift acts as the sheet involution `S`. Proves `H(u,v) = B(u,Sv)`, `(SK)² = -1`, and `ω(u,SKv) = H(u,v)`. |
| `Clifford/Cl55NegativeFiveCentralPhase` | Uses native Clifford induction to prove centrality throughout the embedded negative algebra, bundles the phase in that image, and reflects centrality to the source by injectivity. |
| `Canonical/Cl55CompactNegativeLieSector` | Constructs the span of five `creation - annihilation` matrices and ten ordered bivectors. Proves all bracket formulas, closure, equality with their native Lie span, linear independence, dimension 15, and inclusion in both the existing five-grade closure and real skew matrices. |
| `Canonical/Cl55CompactOrthogonalEquiv` | Constructs explicit forward and inverse coordinates for the definite six-by-six skew matrices, and proves bracket preservation on the actual basis. The target is Mathlib's native `so (Fin 6) ℝ`. |
| `Clifford/Cl55NegativeFiveWittBridge` | Restricts the existing calibrated Clifford equivalence to a genuine Lie equivalence between the native negative-vector Lie span and the concrete compact matrix sector. Proves native dimension 15 and both containment results. |
| `Clifford/Cl55PinMetriplecticFactorization` | Proves native polar nondegeneracy and the actual linear-map identities `H♯ = S ∘ B♯`, `ω♯ = K ∘ B♯`. Factors the existing reductions as `M = C S B♯ C*` and `L = P K B♯ P*`. |
| `Clifford/Cl55NegativeVolumeGradeReversal` | Constructs ordinary conjugation by the existing `R_T` unit, proves centered-number reversal, exact image equality of native weight `k` and weight `-k` submodules, and restriction to the generated 55-dimensional Lie carrier. The calibrated action there is negative transpose; the embedded negative algebra and compact sector are fixed pointwise. |

Here `B = Q55.polarBilin`, `H = positiveMetric`, `ω = diagonalOmega`,
`K = paraKahlerK`, and `S = pinTwistedAction globalSheetPin`. The existing
corrected real split-Pin carrier has the same sheet-action metric readback.

## Sign and carrier boundaries

The existing calibrated representation sends a native negative vector to
`annihilation i - creation i`, the negative of the compact matrix convention.
Consequently bivectors agree without a sign change, while the ordered
five-volume changes sign. The implementation proves these readbacks.

`R_T` is central in the negative Clifford image and is noncentral in full
`Cl55`. Its square-minus-one identity is an associative-algebra statement.
The separate vector-space complex endomorphism is `S ∘ K`. Their carriers
are explicitly distinguished.

The reduced-system theorems retain the original hypotheses
`P.dualMap dS = 0` and `C.dualMap dH = 0`. They do not impose positivity on
the neutral polar, remove the Casimir kernels, or replace the existing system.

The compact-sector dimension follows from coefficient extraction and parity
separation. It is not an assumed structure field or a classification from
matching dimensions. Ordinary Lie closure is distinct from a superbracket.

Five existing prerequisites replace their broad `Mathlib` import with focused
imports: `OperatorErlangenFixedPoints`, `Cl55WittPinAlgebraLemmas`,
`FiveGradedInformationLedger`, `GradeActionInterface`, and
`GenericMetriplecticFlow`. Their declarations and proof bodies are unchanged.
These prerequisites are included in the fifteen-owner declaration audit.
The scoped workflow discovers dependency cache roots from the actual selected
source closure, including the audit imports, before obtaining pinned artifacts.

The explicit orthogonal map sends each negative vector to `2 J(0,i+1)` and
each ordered negative bivector to `-2 J(i+1,j+1)`. A proved coordinate inverse
establishes bijectivity. The native Clifford compact span is composed with
this equivalence. The negative-transpose action is restricted to the generated
Lie carrier and is not asserted on every element of the associative algebra.

## Scope still requiring separate constructions

The source does not identify the negative Clifford algebra with `Matrix (Fin 4)
(Fin 4) ℂ`, construct a special-unitary group, or assert a global Pin subgroup
with Lie algebra `su(4)`. It does not derive the paper's homogeneous-space,
fibration, Hopf-invariant, or vacuum-stability assertions from these finite
algebraic statements. The existing `Cl(4,4)` / `Cl(1,1)` graded tensor bridge
is a separate established owner; no ungraded tensor product is substituted.

## Reproducible verification

From an independent checkout, with an existing Mathlib checkout at the exact
repository pin:

```bash
python3 tools/quality/check_cl55_negative_phase.py \
  --mathlib /absolute/path/to/pinned-mathlib \
  --lean /absolute/path/to/lean \
  --work-dir /absolute/path/to/verification-output \
  --base-ref e2aa23c786c63c8992e8936346ed5f7782e4e164
```

The checker uses the repository's shared build lock, snapshots and hashes the
complete selected source closure, checks all unchanged prerequisites against
the base revision, and records the exact compiler and package revisions.
The declaration audit enumerates all declarations owned by the mathematical
files, including generated declarations, and collects their transitive
axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.

The existing source checker required a two-line repair: complete an unfinished
`subprocess.check_output` call and respect the explicitly selected owner list
when enforcing unchanged prerequisites. A changed-prerequisite negative
control confirms rejection before the compiler or build lock is entered.

Text scans, semantic review, kernel elaboration, and a root Lake build have
different coverage. Verification results must report each command's actual
outcome; no selected-owner check is a whole-repository build.
