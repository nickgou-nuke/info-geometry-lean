# Barbaresco 2025 mathematical archetypes

Source: F. Barbaresco, “Jean-Marie Souriau’s Symplectic Foliation Model of Sadi
Carnot’s Thermodynamics,” *Entropy* 27 (2025), 509, DOI
[10.3390/e27050509](https://doi.org/10.3390/e27050509).  The source inspected for
this note is the supplied local v2 PDF.  This note records Lean owner statements
and finite algebraic checks; it does not certify every analytic assertion in the
paper.

## Owner map

| Archetype | Native Lean owner and proved content |
|---|---|
| Affine Lie bracket and Casimir differential condition | `Canonical/BarbarescoTINNDiscreteGENERICFoliation.lean`: `affineLiePoisson_casimir_iff_defect_eq_zero` identifies vanishing against every direction with vanishing of the associated dual functional. `Canonical/SouriauTINNNeebGibbsBridge.lean` further proves `affineLiePoisson_casimir_iff_affineCoadjointFixedPoint` and transports the cyclic identity under the explicit 2-cocycle condition. The convention is explicitly `ad*_β μ(Y) = -μ ⁅β,Y⁆`. |
| Skew/symmetric two-bracket evolution | Existing `generic_continuous_first_law`, `generic_continuous_second_law`, `tinn_discrete_first_law`, `tinn_discrete_second_law_eq`, and `tinn_discrete_second_law_nonneg` in the same owner prove matrix-vector rate identities under explicit skewness, symmetry, degeneracy, positive-semidefinite, and discrete-gradient hypotheses. |
| Action–angle block form | `Geometry/GuilleminActionAngleMetric.lean`: `actionAngleForm_posDef` proves positive definiteness of the finite coordinate form with blocks `G` and `G⁻¹`, assuming `G.PosDef`. `polynomialHessianEntry_symmetric` and `polynomialHessianEntry_closed` prove the mixed-partial identities for Hessians of arbitrary multivariate polynomials. |
| Two-by-two quadratic family and cone geometry | `Canonical/SU11MetriplecticCoadjointOrbit.lean`: `su11Generator_sq` and `su11Generator_sq_eq_zero_iff` identify square-zero exactly with the quadratic null locus; `su11Generator_nilpotency_order_two_of_null` adds the necessary nonzero-parameter condition for exact order two. `su11SpacelikeRegion_not_convex` and `su11EllipticRegion_convex` prove the algebraic cone facts. `momentMap_matrix_formula` proves the dual-basis expansion in Equation (88), and `casimir_hyperboloid_identity` proves the complex-coordinate quadratic identity away from its denominator boundary. The new `realMomentCoordinate_positive_sheet` states the corresponding real-coordinate upper-sheet result for positive scale and disk points. |
| Disk-orbit coordinate convention across owners | `Canonical/SouriauNeebWeinsteinFoliationBridge.lean`: `su11DiskOrbitCoordinates_eq_dualBasisComponents` proves that its Lorentz ordering is `(x,y,t)=(-J₃,J₂,J₁)` relative to the dual-basis components in `SU11MetriplecticCoadjointOrbit.lean`. The prior names incorrectly suggested the paper's `(J₁,J₂,J₃)` ordering; the theorem now makes the permutation explicit. |

The Julia realizations are `tools/infra/julia_contracts/AffineLiePoisson.jl`,
`tools/infra/julia_contracts/ActionAngleHessianMetric.jl`, and
`tools/infra/julia_contracts/SU11CoadjointOrbit.jl`. The first uses the same
structure-constant and coadjoint sign conventions as the Lean bridge; the
second evaluates the block form by Cholesky solves; the third evaluates the
quadratic matrix family and moment-map Casimir with explicit domain checks.
Each has a finite numerical regression script. These runs check sampled
floating-point instances and are not proofs of the corresponding identities.
Existing Julia code in `ge64-model` and the workbench has broader finite
dimensional dynamics implementations; this set remains a focused realization
of the cited algebraic contracts.

## Formula audit

1. The source's reversible skew form cannot supply a nonnegative production
   rate when the distinguished gradient lies in its kernel: its pairing with
   that gradient is exactly zero. Nonnegative production belongs to the
   symmetric positive-semidefinite bracket. The Lean owners prove the
   conditional algebraic laws; no theorem here interprets a skew form as a
   positive metric.
2. The source writes the convergence domain using both the inequality
   `|η|² - r² > 0` and finiteness of the disk integral. The inequality-defined
   set itself is not convex: `(0,1)` and `(0,-1)` lie in it while their
   midpoint does not. The positive component `‖η‖ < r` is convex. These Lean
   results establish only this algebraic convexity distinction; they do not
   prove which parameters make the disk integral finite.
3. The label in Figure 17 differs from the surrounding bracket equations; the
   existing Lean matrix-vector rate law uses the second distinguished gradient
   in the dissipative term, consistent with equations 72–76.
4. The repository's previous finite-coordinate matrix assignment for the
   disk moment map used its real basis components directly as matrix entries.
   `momentMap_matrix_formula` now defines the matrix as the dual-basis
   expansion and proves Equation (88)'s entries with the corresponding signs.

## Exact remaining analytic targets

The following are not consequences of the finite algebraic theorems above:

* a convergence theorem identifying the exact parameter set for the improper
  integral over the disk, including boundary behavior. Convexity of the
  positive quadratic component and positivity of the moment-map time coordinate
  do not alone establish integrability against the paper's measure;
* an integrability-to-potential theorem for the coordinate tensor condition,
  with an explicit domain, differentiability assumptions, and global or local
  exactness hypotheses;
* differential-form proofs that the resulting tensor defines the claimed
  integrable structure and metric on a manifold.

No blanket “paper formalized” claim follows from the checked declarations.
