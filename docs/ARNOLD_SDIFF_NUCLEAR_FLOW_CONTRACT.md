# Arnold `SDiff`, Mermin–Ho Helicity, and Nuclear Chirality Contract

Status: task contract and scope record
Source: user-provided narrative and Lean candidates in this checkout
External literature and experimental values: not independently checked here

## Intent envelope

The formal target is the exact algebraic and pointwise content that can be
stated on the carriers already present in the repository. This contract does
not identify every fluid integral with a nuclear observable. Such an
identification needs a map between the field configurations and a theorem
showing that the map preserves the relevant integral.

| ID | Candidate claim | Carrier / assumptions | Status and owner |
|---|---|---|---|
| V1 | `R · (jₚ × jₙ)` is the determinant of the three row vectors; cyclic permutations preserve it, transposing two arguments changes its sign, and a dependent triad has value zero. | Three vectors in `Fin 3 → ℝ`. | Owner-backed by `chiralVolume_eq_det3`, `chiralVolume_cyclic`, `chiralVolume_swap_antisymm`, and `chiralVolume_zero_of_coplanar` in `InfoGeometry.Analysis.ChiralVolumeHopfHelicity`. A related determinant owner is `InfoGeometry.Nuclear.Pr134ChiralTriadMajoranaBridge.chiralDet3`. |
| V2 | The Mermin–Ho area density on a local spin sphere equals a coordinate cross-product expression; the Hopf map pulls its connection curvature back to this density on tangent vectors to the unit `S³`. | Explicit polynomial maps and local first-derivative data on `Fin 4 → ℝ` and `Fin 3 → ℝ`; unit and tangent hypotheses for the sphere statement. | Owner-backed at the pointwise coordinate level by `hopfMap_unit`, `hopf_mermin_ho_pullback_poly`, `hopf_mermin_ho_pullback_tangent`, `merminHoTwoTensor3_skew`, and `merminHoVorticity3`; the spherical-coordinate formula also appears in `InfoGeometry.Analysis.ArnoldSDiffDifferentialGeometry.mermin_ho_identity`. The pullback polynomial is a pointwise identity, not an integrated Hopf invariant. |
| V3 | The coefficient of `u♭ ∧ du♭` equals `u · curl(u)` in the oriented `Fin 3` frame. | A local first-derivative jet `D i j = ∂ᵢuⱼ` and the coordinate orientation fixed in the definitions. | Owner-backed by `wedgeOneTwoCoefficient3_eq_dot_hodgeDual` and `helicityCoefficient_eq_velocity_dot_curl` in `InfoGeometry.Analysis.ChiralVolumeHopfHelicity`. This is a coordinate identity, not a construction of a smooth manifold. |
| V4 | Integrated fluid helicity equals the integrated nuclear triad volume. | A measure, integrability of the helicity density, and a pointwise identification `ω = jₚ × jₙ`. | Conditional owner theorem `fluidHelicityIntegral_eq_nuclearChiralVolumeIntegral`. It transports integrability and the Bochner integral across the stated pointwise identification. Deriving that identification from a nuclear spinor or current model remains open. |
| V5 | A signed Majorana-star triple sum changes sign under spatial parity and vanishes when all stars lie in one plane. | A finite indexed family of vectors with a fixed index ordering. | Owner-backed by `majoranaChiralSum_parity_odd` and `majoranaChiralSum_zero_of_planar`. The sum uses `i < j < k` and is unnormalized; it is not permutation-invariant. The separate `majoranaAplanarity` in the nuclear owner is nonnegative and permutation-invariant, but is a squared invariant, not this signed sum. |
| V6 | Two handed states form a parity-related two-level tunneling model with splitting controlled by its off-diagonal parameter. | An explicit `2 × 2` real matrix model. | Model theorem in `chiralDoublet_spectrum_and_tunneling`. It does not derive the model or its parameters from an `SDiff` orbit or nuclear Hamiltonian. |
| V7 | Fluid helicity is a Hopf invariant / integer and a Casimir of the full `SDiff` coadjoint action. | A closed oriented 3-manifold (or suitable compactification), a globally defined connection, normalization, integration, regularity, and the actual group action. | Open. `hopf_chern_simons_3form_eq_two_det4` is a pointwise polynomial identity; it does not integrate the 3-form or prove integer quantization. `SDiffCoadjointHelicityCasimir` proves invariance under a local orthogonal frame map, not a constructed infinite-dimensional coadjoint action. |
| V8 | Pairing universally quenches vorticity and forces an irrotational coadjoint orbit. | A pairing model and a map from paired states to the spin/current fields. | Open. `cooper_pair_mermin_ho_cancels` proves cancellation for the explicit opposite-texture inputs `(s, dsx, dsy)` and `(-s, -dsx, -dsy)` only. |
| V9 | The quoted `¹³⁴Pr` chiral-volume range and doublet splittings follow from the formal geometry. | Experimental dataset, model, parameter map, and numerical computation. | Open and externally unverified. No numeric claim is made by the Lean identities above. |

## Dependency order

```text
Fin-3 dot/cross algebra
  └─> scalar triple product and determinant identities (V1)
  └─> signed finite Majorana sum (V5, with an explicit ordering)

Hopf map on ℝ⁴ + unit/tangent hypotheses
  └─> pointwise pullback curvature identity (V2)

Abstract d / wedge / Stokes fields
  └─> conditional helicity-density and gauge identities (V3)

V1 + a separately proved field relation + measure/integrability
  └─> conditional integrated comparison (V4; the field relation remains open)
```

The conditional integral theorem V4 depends on the explicit pointwise field
identification stated in its signature. No theorem derives that identification
from V1, V2, V3, a spinor field, or a nuclear model. No edge from V1, V2, or V3
to V7, V8, or V9 is currently proved.

## Audit notes for the supplied droplet draft

- In the current checkout, `Analysis/ArnoldSDiffNuclearDroplet.lean` opens and
  closes `InfoGeometry.Analysis.ArnoldSDiffNuclearDroplet`; the alleged
  namespace mismatch is not present there. The imported owner
  `Algebra/ArnoldSDiffNuclearDropletBridge.lean` likewise has matching namespace
  boundaries.
- The pointwise Hopf pullback polynomial in the Analysis owner is written with
  the homogeneous degree-four expression. Adding another outer factor of
  `dot4 q q` would change the degree and is not the coordinate identity.
- The zero-inertia equivalence is an algebraic fact about the displayed
  two-axis formula, not a proof of a measured nuclear moment of inertia.
- The `Sp(6)` statements prove identities for explicit finite matrices. They
  do not prove that this finite subalgebra is a truncation of the full
  infinite-dimensional `SDiff` group.
- The Dedekind and scissors statements are identities for the definitions and
  assumptions in their signatures. Physical interpretation requires an
  independently justified kinematic model.
- The viscous-energy theorem assumes the chain rule, advective orthogonality,
  and integration-by-parts identity through its hypotheses. It proves a
  conditional non-increase (`≤ 0`), not strict decrease in every case.
- A finite incompressibility modulus does not by itself imply exact
  divergence-free flow. The continuity argument requires the stationary and
  uniform-density/product-term hypotheses stated in its owner.

## Verification record

This contract records source review only. A theorem is promoted to
`[kernel_verified]` only after the relevant locked Lean command, placeholder
scan, axiom audit, and semantic review are recorded against the exact source
revision. A narrow module check does not establish repository-wide coverage.
