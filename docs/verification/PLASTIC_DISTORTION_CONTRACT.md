# Plastic distortion: theorem contract

Base: `e2aa23c786c63c8992e8936346ed5f7782e4e164` of
`nickgou-nuke/info-geometry-lean/main`.
Toolchain: Lean 4.34.1; Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` (unchanged).

## Intake and provenance

Fernández and Rodrigues Jr., *Gravitation as a Plastic Distortion of the
Lorentz Vacuum*, arXiv:0909.4472v4, 2 November 2009, plus the user's attached
notes dated 2026-12-01. The attachments remain the intake record.

- Paper SHA-256: `cc48f98fbdb716ef066d19fad18f7def696ed16675f23a22cc0559d2dc7727ee`.
- Notes SHA-256: `836ae570d5776a340aacabc015d314ff37aac20fb82d0aba2dd765ac61c4cf02`.

## Owner search and exact intended claims

| Owner | Carrier and intended statement | Source |
|---|---|---|
| `OperatorAlgebra.RealMetricTransport` | Full finite real matrices; direct congruence, exact relative-isometry characterization of equal metric fibers, unique relative gauge, bilinear pullback, determinant factor and orthogonal determinant alternatives | Eqs. (97)-(103), pp. 31-33 |
| `Clifford.MetricCongruence` | Native quadratic forms and Clifford algebras; construct the isometry and algebra equivalence from an actual invertible matrix frame (Clifford-product Golden Rule) | Eq. (103), p. 33 |
| `Geometry.ConnectionConjugation` | Native endomorphisms on arbitrary modules, linear equivalences, and algebraic duals; dual conjugation, metricity-defect congruence, function-valued pairing Leibniz-defect transport for two independent operators with an explicit value operator, vanishing equivalences, bracket-corrected curvature conjugation and flatness equivalence | Eqs. (279)-(283), (286), pp. 68-70 |
| `Geometry.DistortionCounterexamples` | Existing real 4×4 Lorentz reflection of determinant -1; existing real 1+1 Rindler coframe with nonzero exterior derivative, zero coordinate curvature and zero computed torsion | Counterexamples to overstrong claims in the notes |
| `Geometry.CoframeBoundaryPolarization` | Native exterior algebra of the dual module; explicit coframe/momentum boundary expressions and their contraction difference, including finite sums over coframe indices | Eqs. (443), (444), (450), pp. 97-98 |

Reused owners include `RealMetricAdjoint`, `WeightedAdjointCompatibility`,
`CliffordWeyl.DiracMetricCovariance`, and Mathlib's native
`Matrix.toBilin'_comp`, `QuadraticMap.IsometryEquiv`,
`CliffordAlgebra.equivOfIsometry`, `Module.Dual`, and `contractLeft_ι_mul`.
Existing `Geometry.AssociativeGaugeConnection`,
`OperatorAlgebra.DerivationGeometryTransport`, and `MaurerCartanTower` own
actual derivation-backed gauge/curvature laws and are not replaced by a
second connection structure. Existing `Clifford.GradedGraceContraction`
provides general Clifford map/reversion/contraction naturality.

No theorem assumes its intended conclusion in a structure field. The metric
fiber statements allow degenerate reference forms; the determinant ±1
conclusion explicitly requires nondegeneracy. All matrix products retain
noncommutative order. The connection theorems use operators on modules, not
pointwise matrices purporting to include differentiation.

## Corrections and boundaries

- Eq. (109), p. 34 includes `sgn(det h)` in Hodge transport; the sign-free
  formula needs orientation preservation. This work does not construct Hodge stars.
- Metric preservation gives an orthogonal group. Special orthogonality and
  time orientation require extra hypotheses.
- Conjugation preserves flatness. A distorted frame alone cannot produce
  nonzero curvature by conjugating a flat connection.
- Coframe anholonomy is not equivalent to nonzero Levi-Civita curvature.
  The correct frame bracket includes the frame coefficients multiplying derivatives.
- Parallelizability is not equivalent to being diffeomorphic to R^4.
- The notes' asserted Palatini failure and second-jet dependence of the
  Levi-Civita connection are not established by Appendix C and are not promoted.
- Algebraic duals are not identified here with bundles of local covector fields.
  Actual section operators, metric connections, torsion, global integrability,
  Einstein/teleparallel equivalence, Stokes integrals, ADM limits and positivity
  require additional constructions and hypotheses.
- The supplied 12-node dependency graph is an organizational model. Its
  finite-order invariants do not establish any gravitational field equation.

These are algebraic theorem targets with explicit hypotheses, not a
formalization of the entire 137-page paper or a physical ontology.

## Acceptance

Required: independent source/semantic review; serialized Lean 4.34.1 file
and module checks; source scan for prohibited proof shortcuts; declaration
axiom inspection restricted to propext, Classical.choice and Quot.sound;
staged proof gate and the repository publication gate. Results and any
repository baseline failures are recorded below after execution.

## Independent source review before compilation

- Metric congruence/fiber extension: PASS by the connection author acting as
  independent reviewer; no circular assumptions or duplicate subgroup carrier.
- Dual connection and boundary identity: PASS by the metric author acting as
  independent reviewer. Equation references narrowed to the actual identities.
- Matrix-to-Clifford construction: PASS by the connection author acting as
  independent reviewer; corrected the direction of `Matrix.mulVec_mulVec`
  in the inverse-generator proof before compilation.
- Function-valued pairing and both counterexamples: PASS by the metric author
  acting as independent reviewer. The pairing statement was subsequently
  generalized to two independent operators, with a second review by the
  connection author; equal operators recover the metric-style specialization.

These are source reviews, not compiler certificates.

## Focused continuous verification

`.github/workflows/plastic-distortion.yml` checks the five theorem owners and
their full repository import closure on an isolated runner. It verifies the
exact PR head, retains the pinned Lean and Mathlib versions, restores dependency
artifacts only, and compiles repository sources into fresh outputs through
`tools/quality/check_clifford_dirac.py`. The native declaration audit is mandatory;
all five selected owners must have zero compiler warnings. Reports, source
snapshots, source hashes and axiom-audit logs are retained as workflow artifacts.

This focused job does not certify `InfoGeometry.All` or the whole root package.
The draft publication starts independent verification while the local compiler
waits for the repository-wide build lock. Kernel and publication-gate results
remain pending until their actual executions complete.
