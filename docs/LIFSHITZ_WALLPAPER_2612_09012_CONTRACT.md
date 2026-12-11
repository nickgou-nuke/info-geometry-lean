# Local Lifshitz dispersion: source and theorem contract

## Provenance

- Intake: arXiv:2612.09012v1, Gonzalo Moyano Revello and Guillermo R. Zemba,
  *Fermi-sea topology changes and Lifshitz transitions at high-symmetry points
  and lines in two dimensions: a case-by-case study of five wallpaper groups*.
- Source: <https://arxiv.org/html/2612.09012v1>, §§II–VI; TeX source retrieved
  from <https://arxiv.org/src/2612.09012v1> on 2026-12-08.
- Retrieved TeX SHA-256:
  `28fa1755f6cdb42e58f8298449e4075832f4c1460ca233521b905edccdd00632`.
- Repository base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Pinned environment: Lean `v4.34.1`, mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Owner search and actual carriers

The source search covered the checked-out `lean/` tree, filenames and contents,
then the definitions, hypotheses and consumers of the following owners:

| Owner | Reused content |
|---|---|
| `Routing/PlanarRotation.lean` | Real two-dimensional rotation matrix, multiplication and orthogonality |
| `Algebra/FiniteSpinAlgebra.lean` | Native real finite matrix/vector carriers |
| `Topology/BrillouinKleinWallpaperCommonLatticeBridge.lean` | Inspected actual `realD4Action`; the square specialization uses `PlanarRotation.rotation` directly |
| `Canonical/D6ReciprocalLatticeBrillouinZone.lean` | Actual `realAxialRotate` on two real axial coordinates |
| `Arithmetic/PrimeHexagonalGeometry.lean` | `triangularNormSq` and its rotation invariance |

The table checks in `WallpaperRepresentations.lean` are not a constructed
geometric stabilizer theorem. The finite carrier in `D6KleinBrillouinBands.lean`
is not a continuum Fermi sea. Neither supplies the paper's orbifold claims.

`InfoGeometry.All` imports `LifshitzReciprocalSymmetry`, which transitively
provides all five new owners through the maintained public import surface.
The focused validation target is that new umbrella, not the whole `All` build.

## Accepted theorem scope

1. A fixed real vector of a nonidentity planar rotation vanishes. A symmetric
   real 2-by-2 matrix commuting with a rotation with nonzero sine is scalar.
   A half-turn is deliberately excluded from the latter hypothesis.
2. Explicit real polynomial dispersions, their ordinary partial derivatives,
   and their Hessian determinants. No complex scalar is needed.
3. Central inversion excludes the two real cubic harmonic coefficients.
   This is a local statement at an inversion-fixed momentum, not at a valley
   exchanged with another valley by time reversal.
4. Exact cubic and mirror critical-point equations, nonzero cubic critical
   radius and energy, and negative Hessian determinants at the corresponding
   off-center/off-mirror points, with all nonzero hypotheses stated.
   A complete injective `Fin 4` parametrization gives cardinality four for the
   cubic locus defined by vanishing native partial derivatives when both its
   detuning and cubic coefficient are nonzero.
5. The square quartic coefficient normalization, with a nonzero denominator;
   the axis/diagonal condition for nonzero anisotropy.
6. Exact derivative of the sextic radial branch and the exact residual left
   by substituting the leading-order ring radius.
7. Square-action invariance and an explicit axial-to-Cartesian map linking
   the existing hexagonal action and norm to the polynomial dispersions.

The actual proof graph branches: existing symmetry actions and explicit
coordinate maps prove polynomial invariance; the polynomial definitions also
give derivative formulas and algebraic critical equations independently.
The derivative-zero equivalences join those latter two branches, while the
critical equations give determinant and energy identities. The coordinate
bridge uses explicit equalities, not a vocabulary match.

## Declaration map

All scalar coefficients and coordinates are real. Polynomial owners use native
Mathlib `HasDerivAt`, `deriv`, finite matrices, and ordinary real arithmetic.

| Module | Representative declarations |
|---|---|
| `Physics.LifshitzDispersion` | `cubicHessian_eq_iterated_deriv`, `cubic_jet_inversion_even_iff`, `quartic_normalization`, `sextic_leading_radius_residual`, `mirrorHessianDet_eq_iterated_deriv` |
| `Physics.LifshitzCriticalPoints` | `cubic_critical_iff`, `cubic_noncentral_energy`, `cubic_noncentral_hessianDet_neg`, `mirror_derivatives_zero_iff` |
| `Physics.LifshitzCubicCriticalLocus` | `cubicCriticalPoint_injective`, `cubic_critical_iff_exists_index`, `cubic_critical_locus_card` |
| `Routing.PlanarRotationInvariants` | `fixed_vector_eq_zero`, `symmetric_rotation_invariant_eq_scalar`, `det_eq_zero_iff_eq_zero_of_rotation` |
| `Physics.LifshitzReciprocalSymmetry` | `axialCartesian_rotate`, `cubicDispersion_axial_rotate_twice`, `quarticDispersion_quarter_turn`, `sexticDispersion_axial_rotate` |

The physics declarations live in `InfoGeometry.Physics.Lifshitz`; the rotation
lemmas extend the existing `InfoGeometry.Routing.PlanarRotation` namespace.

## Boundaries

- The dispersions are exact finite polynomial functions. Transferring a
  conclusion to a smooth dispersion with a Taylor remainder is a separate task.
- The displayed dispersions are aligned subfamilies. The general existence of
  a phase-aligning coordinate rotation and a complete invariant-jet
  classification are not proved here.
- Fixed-vector and invariant-matrix results require their stated transformation
  laws. Deriving these laws for a general invariant smooth function is separate.
- Hessian determinant signs are proved; a Morse-lemma/orbifold theorem is not
  inferred from them.
- No Milnor-number, analytic-germ classification, Euler-characteristic,
  critical-filling, or global Fermi-sea topology theorem is claimed.
- In the sixfold sextic branch, the stationary equation is
  `α + 2*A*s + 3*(B ± C)*s² = 0`. The radius `s = -α/(2*A)` is generally
  only leading order. A global thirteen-point claim would be overstrong.
- The paper's detailed quartic `X₉` calculation belongs to the fourfold
  analysis in §IV, despite the abstract's reference to its modulus in p6.
- The paper begins with a lattice and momentum space; this integration does
  not derive a manifold from operators.

## Validation scope and environment

The root Lake configuration fails before elaboration because its configured
`external_refs/Stacks` package is absent in this fresh checkout. No toolchain,
manifest, or dependency declaration was changed to conceal that failure.
Focused validation uses an independent package with the exact pinned Lean and
Mathlib above, byte-identical copies of the five new modules, and byte-identical
copies of their eight existing repository dependencies:

- `Algebra/FiniteSpinAlgebra.lean`
- `Routing/PlanarRotation.lean`
- `Arithmetic/PrimeHexagonalGeometry.lean`
- `Canonical/D6ReciprocalLatticeBrillouinZone.lean`
- `Canonical/D6SixModeAction.lean`
- `OperatorAlgebra/FiniteMatrixNoncommutativeWitness.lean`
- `OperatorAlgebra/PeirceSpine/Basic.lean`
- `OperatorAlgebra/PeirceSpine/Tetraktys.lean`

The shared-lock wrappers serialize all compiler commands. The source index,
working tree, and isolated compilation inputs must agree for acceptance.
`InfoGeometry.All` is checked for its new import edge and staged-source
integrity; a full `InfoGeometry.All` or repository build is not claimed.

## Validation record

Status on 2026-12-08: **ACCEPTED_WITH_LIMITED_SCOPE**. The five new Lean modules
are `[kernel_verified]` for the statements above; the broader paper remains
subject to the boundaries already listed. Independent source auditor
`owner_audit` accepted the theorem meanings and hypotheses, and the separate
`validation_setup` QA context accepted the native and static evidence.

The focused validation package used Lean `4.34.1`, compiler commit
`5045d0056413266e57c625dcd7c365b10e377c52`, Lake `5.0.0-src+5045d00`, and the
pinned Mathlib revision in the provenance section. The five owner files, their
eight existing repository dependencies, the staged index, and the isolated
compilation inputs were checked for exact byte/hash consistency before and
after QA. The `All` import and staged documentation were checked separately.

The independent native commands were executed from that focused package:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Physics.LifshitzDispersion \
  InfoGeometry.Physics.LifshitzCriticalPoints \
  InfoGeometry.Physics.LifshitzCubicCriticalLocus \
  InfoGeometry.Routing.PlanarRotationInvariants \
  InfoGeometry.Physics.LifshitzReciprocalSymmetry
python3 tools/infra/run_locked_lean.py --exclusive-lock \
  lean/LifshitzAxiomAudit.lean
```

The audit harness imported the five modules and ran `#check` and `#print axioms`
for every public declaration: **79 theorems and 20 definitions, 99 total**.
All 99 were observed, with no missing or unexpected declarations. Their axiom
union was exactly `{propext, Classical.choice, Quot.sound}`. No disallowed
axiom or admitted proof appeared in those dependencies.

| Check | Result and scope |
|---|---|
| Locked Lake build | Exit 0; all five targets and their dependency closure accepted, 8,936 Lake jobs |
| Combined native declaration/axiom audit | Exit 0; all 99 public declarations, permitted foundations only |
| Strict OpenGauss screening and refute | Exit 0; all five owners plus `All`, zero trap findings |
| Gate 4 static review | Exit 0 on retry; all six Lean paths report `STATIC_REVIEW_PASSED_KERNEL_UNVERIFIED`, kept distinct from the separate native evidence |
| Semantic-vacuity gate, `--fail-on error` | Exit 0; the two reviewed warnings below remain visible |
| Semantic-vacuity gate, `--fail-on warning` | Exit 1; exactly those two warnings, not reported as a warning-free pass |
| Older per-file vacuity linter | Exit 0 for each owner; lexical advisories below were reviewed |
| Strict staged proof gate | Exit 0; five new owners and the `All` integration |
| Staged diff and source consistency | Exit 0; exact final source/index/isolated bytes and baseline hashes agree |

The first Gate 4 attempt failed because the sparse checkout omitted existing
tracked files under `proofs/` imported by `All`. Materializing the tracked
`proofs/` directory resolved that source-consistency failure; the gate was then
rerun successfully. Neither the gate nor the public import was bypassed.

### Warning disposition

- The new owners produced no Lean warnings in the final build. Two existing
  `unnecessarySimpa` warnings in `PrimeHexagonalGeometry` were replayed unchanged.
- The semantic scanner flags `cubic_origin_critical` and
  `mirror_origin_derivatives` as `trivial_surface`. Both independent reviewers
  accepted them after checking their actual types and proofs: the first is an
  origin witness used in the complete four-point construction; the second
  computes tangential derivative `t` and normal derivative zero, exposing the
  extra condition needed for criticality.
- The older lexical linter flags `nlinarith` in `LifshitzDispersion` and
  `PlanarRotationInvariants` as `auto_prover`, and bare `by simp` in
  `LifshitzCubicCriticalLocus` as `simp_vacuous`. These are tactic-level
  advisories. Their statements and premises were reviewed, and Lean accepted
  their proof terms. The advisories are retained with that disposition.

### Accepted owner SHA-256 values

| Owner | SHA-256 |
|---|---|
| `Physics/LifshitzDispersion.lean` | `32c65cdd704af97a4887ca40077058aaee30f4a4e2438d500248f5e3cfcc246c` |
| `Physics/LifshitzCriticalPoints.lean` | `a1e4651798e05d118e2bdb3dece027b8f7ab634d63e75b0879fc53fd657a4401` |
| `Physics/LifshitzCubicCriticalLocus.lean` | `ff3f1d4dc416bdbfc8f14ff0423f99fc4ce2a3d14acceda8534ea23bdbd44973` |
| `Routing/PlanarRotationInvariants.lean` | `e571673f8bff0c61fc74d60f1a308de5067eece6a0f44e42689e6ab0184b7048` |
| `Physics/LifshitzReciprocalSymmetry.lean` | `3825829e73d5fdc962848ab67c94ea24ff85dae51adac8b8b879b172ca9cbb66` |
