# Epistemic Compilation Ledger & Causal Poset: Arnold `Diff`/`SDiff`, Beltrami Flows, Log-Jacobian Dilaton Factorization, Souriau Coadjoint Bridge, and Klein's Erlangen Program & Footnote 8

Follows [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md), [`docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`](EPISTEMIC_COMPILER_FIELD_PROTOCOL.md), and [`docs/ALCHEMICAL_QMS_SOP.md`](ALCHEMICAL_QMS_SOP.md) (`QMS-SOP-ALC-001` v4.1, Risk Class `R4`).

---

## 0. Frozen Intake, Constructive Directive, & QMS Formal Intent Envelope

### 0.1 Frozen Verbatim Intake (`ORIGINAL_REQUEST.md`)
> **Initial Request — 2026-11-28T07:11:08Z**
> Epistemic compile the proposed unification of Arnold's `Diff`/`SDiff` and Beltrami flows, log-Jacobian dilaton factorization, symmetry closure for abstract vector fields and flows, and Felix Klein's 1893 Erlangen Program and Footnote 8 against the repository's actual Lean 4 owners (including `lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean`), following `skills/epistemic-compilation/SKILL.md` and `docs/ALCHEMICAL_QMS_SOP.md`. Produce the ground-truth claim ledger and causal dependency poset for the full proposal, formalize the missing provable Lean 4 additions, and classify any unbacked infinite-dimensional PDE or Lie-groupoid claims as explicit open debt.
>
> **Follow-up — 2026-11-28T07:12:03Z**
> "PROCEED IMPLEMENT IN FULL WITH GENUINE LEMMAS AND THEOREMS WITH CONSTRUCTIVE PROOFS ONLY"
>
> Specifically:
> - Implement all provable Lean 4 additions in full with genuine, non-vacuous lemmas and theorems and constructive proofs (avoid unnecessary `Classical.choice` wherever constructive proofs work directly; keep all axioms strictly within `propext`, `Quot.sound`, and only `Classical.choice` where Mathlib's underlying API genuinely requires it, with zero `sorry`, `admit`, `native_decide`, or custom axioms).
> - Produce the full epistemic compilation claim ledger and causal dependency poset as well, verified via `tools/infra/run_locked_lean.py`, `tools/infra/run_locked_lake_build.py`, and `#print axioms`.

### 0.2 QMS Formal Intent Envelope (`QMS-SOP-ALC-001 §3.6`) & Toolchain Fingerprint (`§11.0`)

```json
{
  "concept_id": "arnold-sdiff-flow-erlangen-closure",
  "intake_classification": "theorem-bearing",
  "classification": "smooth-diffeomorphism / Beltrami-flow / Erlangen-Galois / Klein-Footnote-8 bridge",
  "mathematical_domain": [
    "smooth diffeomorphism measure action",
    "Beltrami shear flow and contact volume",
    "Erlangen Galois connection and ray normalizers",
    "Klein 1893 Footnote 8 semigroup countermodel",
    "finite-matrix log-Jacobian dilaton factorization"
  ],
  "target_status": "theorem-backed",
  "risk_level": "R4",
  "git_head": "e2aa23c786c63c8992e8936346ed5f7782e4e164",
  "lean_toolchain": "leanprover/lean4:v4.34.1",
  "lean_version": "Lean (version 4.34.1, aarch64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)",
  "lake_version": "Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)",
  "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "primary_lean_owner": "lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean",
  "primary_lean_sha256": "de2ff845aeee71ba582fcc4b9b5732e54b3cfffdd4b3bfe5e0efceda5c883ae2",
  "allowed_imports": [
    "InfoGeometry.Canonical.SmoothDiffeomorphismDensityOrbit",
    "InfoGeometry.Canonical.ArnoldInformationGeometry",
    "InfoGeometry.Canonical.LieFlowLogJacobianBridge",
    "InfoGeometry.Canonical.LieFlowDilatonSymFactorization",
    "InfoGeometry.Canonical.OperatorErlangenGaloisConnection",
    "InfoGeometry.Erlangen.InvariantGeometry",
    "InfoGeometry.Projective.KleinErlangenProgramGroupsAndProjectiveTransfer",
    "Mathlib.Analysis.Calculus.FDeriv.Symmetric",
    "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "Mathlib.MeasureTheory.Measure.Haar.NormedSpace"
  ],
  "non_theorem_claims": [
    "infinite-dimensional Fréchet/ILH/Banach Lie-group or Lie-groupoid manifold on Diff(M)/SDiff(M)",
    "Moser transitivity onto all smooth positive densities",
    "Chow-Rashevskii sub-Riemannian controllability / bracket-generating theorem",
    "global 3D Euler/Navier-Stokes PDE existence, uniqueness, or Euler-Arnold geodesic completeness",
    "smooth infinite-dimensional coadjoint orbit manifold on SDiff(M)*",
    "global Hodge/L^2 spectral curl decomposition on Space = Fin 3 -> ℝ"
  ],
  "formal_objects": [
    "smoothDiffeomorphismSubgroup", "sdiffSubgroup", "diffScaleSubgroup", "chiDil", "chiDilVolume",
    "dilationDiffeo", "pushforwardVectorField", "conjFlow", "erlangenStabilizer", "erlangenClosure",
    "genericRayNormalizer", "rayNormalizer", "rayScaleHom", "rescaleFlow", "flowRayNormalizer", "flipXYDiffeo",
    "genericForwardFlowSubmonoid", "genericStrictForwardFlowSet", "genericFlowRangeSet",
    "forwardFlowSubmonoid", "strictForwardFlowSet", "smoothFlowHom", "contactVolume"
  ],
  "acceptance_theorems": [
    "chiDil_ker_eq_sdiffSubgroup",
    "diffScaleSubgroup_eq_sdiff_of_isFiniteMeasure",
    "sdiffSubgroup_lt_diffScaleSubgroup_volume",
    "generic_stabilizer_le_rayNormalizer",
    "generic_stabilizer_normal_in_rayNormalizer",
    "rayScaleHom_ker_eq_stabilizer",
    "vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer",
    "flowSymmetrySubgroup_lt_flowRayNormalizer",
    "generic_strictForwardSet_fn8_countermodel",
    "generic_forwardSubmonoid_not_group",
    "generic_flow_range_set_has_one_and_inv",
    "arnold_fn8_forward_flow_countermodel",
    "generic_flow_range_set_le_symmetry",
    "flow_range_le_symmetrySubgroup",
    "smoothFlowHom_range_le_vectorFieldSymmetrySubgroup",
    "contactVolume_flow_pullback",
    "smoothFlowHom_self_stabilizing_volume_and_helicity"
  ]
}
```

---

## 1. Ground-Truth Audit of All 13 Referenced Owners (14 Lean Files)

All 13 owner names in `ORIGINAL_REQUEST.md` resolve to 14 concrete Lean 4 files (`LieFlowLogJacobianBridge` exists in both `Analysis/` and `Canonical/`). Every file was read directly from the current checkout and checked for carrier, operations, hypotheses, imports, and axiom footprint.

| # | Module & File Path | Carrier / Operations | Key Declarations (Lines) | Hypotheses & Scope Caveats | Axiom Footprint |
|---|---|---|---|---|---|
| 1 | `InfoGeometry.Canonical` ([`SmoothDiffeomorphismDensityOrbit.lean`](../lean/InfoGeometry/Canonical/SmoothDiffeomorphismDensityOrbit.lean), 127 lines) | `smoothDiffeomorphismSubgroup E : Subgroup (E ≃ₜ E)` acting by `μ.map (g.val : E → E)` on `Measure E` | `smoothDiffeomorphismSubgroup` (35), `smoothDiffeomorphismMeasureAction` (48), `smoothVolumePreserving_le_smooth` (61), `measure_stabilizer_eq_comap` (67), `measureOrbitEquivQuotient` (82), `measureOrbit_totalMass` (91), `smoothDiffeomorphism_smul_measure_scale` (101), `scale_eq_one_of_mem_measureOrbit` (107), `scale_mem_measureOrbit_iff` (118) | Explicit disclaimer (lines 16–17, 80–81): no Moser transitivity, no Fréchet manifold, no Lie groupoid. `scale_eq_one_of_mem_measureOrbit` requires `[IsFiniteMeasure μ]` and `μ ≠ 0`. | `[propext, Classical.choice, Quot.sound]` (`Measure.map`, `MulAction.orbitEquivQuotientStabilizer`) |
| 2 | `InfoGeometry.Canonical.ArnoldInformationGeometry` ([`ArnoldInformationGeometry.lean`](../lean/InfoGeometry/Canonical/ArnoldInformationGeometry.lean), 58 lines) | `smoothFlowHom s : Multiplicative ℝ →* smoothDiffeomorphismSubgroup Space` (`Space = Fin 3 → ℝ`) | `smoothFlowHom` (35), `smoothFlowHom_fixes_volume` (40), `smoothFlowHom_mem_stabilizer` (47), `smoothFlowHom_fixes_scaled_volume` (54) | Concrete Beltrami flow only; explicit disclaimer (lines 20–21): no equivalence of unrelated entropy or Casimir foliations. | `[propext, Classical.choice, Quot.sound]` |
| 3 | `InfoGeometry.Canonical.ArnoldBeltramiFlow` ([`ArnoldBeltramiFlow.lean`](../lean/InfoGeometry/Canonical/ArnoldBeltramiFlow.lean), 238 lines) | `Space = Fin 3 → ℝ`; `velocity s x = ![cos(x 2), -s sin(x 2), 0]`; `flow s t x` | `velocity` (34), `flow` (38), `contDiff_velocity` (45), `contDiff_flow` (50), `divergence_velocity` (68), `curl_velocity` (78: `s^2 = 1`), `helicity_density_velocity` (91: `= s`), `stationary_euler` (109), `flow_add` (120), `hasDerivAt_flow` (153), `hasFDerivAt_flow` (187), `flowJacobian_det` (234: `= 1`) | Concrete smooth shear on `Fin 3 → ℝ`; `curl_velocity` requires `s^2 = 1`. Disclaims finite whole-space energy and general curl spectral decomposition (lines 21–22). | `[propext, Classical.choice, Quot.sound]` |
| 4 | `InfoGeometry.Canonical.ArnoldBeltramiVolume` ([`ArnoldBeltramiVolume.lean`](../lean/InfoGeometry/Canonical/ArnoldBeltramiVolume.lean), 121 lines) | `flowHomeomorph s t`, `flowHom s : Multiplicative ℝ →* smoothVolumePreservingSubgroup volume`, `periodicCell` | `flowHomeomorph` (34), `measurePreserving_flow` (46), `flowHom` (80), `flowHom_injective` (96), `periodicCell` (104), `volume_periodicCell` (106), `helicity_integral_periodicCell` (114: `= (2π)^3 * s`) | `periodicCell` is `[0, 2π]^3 ⊆ Space` (no torus quotient or finite whole-space energy, lines 21–23). | `[propext, Classical.choice, Quot.sound]` |
| 5 | `InfoGeometry.Canonical.ArnoldBeltramiContact` ([`ArnoldBeltramiContact.lean`](../lean/InfoGeometry/Canonical/ArnoldBeltramiContact.lean), 298 lines) | `momentumCLM s x`, `momentumForm s : Space → Space [⋀^Fin 1]→L[ℝ] ℝ`, `contactVolume s x` | `momentumCLM` (42), `momentumForm` (67), `extDeriv_momentumForm_apply` (126), `oneWedgeTwo` (137), `contactVolume_apply` (166: `= s * det v`), `contactVolume_eq_physicalNeutralPair` (197), `velocity_reeb_equations` (222: `s^2 = 1`), `momentumForm_flow_pullback` (244: `s^2 = 1`), `scaledContactVolume_eq` (270: `c^2 • contactVolume`) | `velocity_reeb_equations` and `momentumForm_flow_pullback` require `s^2 = 1`; `contactVolume_apply` holds for all `s`. Disclaims general contact-manifold theory, full `SDiff` Lie group, or global Euler geodesics (lines 24–26). | `[propext, Classical.choice, Quot.sound]` |
| 6 | `InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport` ([`ArnoldBeltramiCotangentTransport.lean`](../lean/InfoGeometry/Canonical/ArnoldBeltramiCotangentTransport.lean), 195 lines) | `coordinateEuclidean : Space ≃ₗ[ℝ] Vector 3`, `tangentEquiv s t x`, `momentum s x`, `physicalState s x` | `coordinateEuclidean` (34), `coordinateTangent` (44), `tangentEquiv` (63), `momentum` (98), `momentum_inverse_tangent` (114: `s^2 = 1`), `physicalState` (127), `cotangentLift_physicalState` (137: `s^2 = 1`), `neutralPair_physicalState` (164: `= s`), `tangentEquiv_nonorthogonal` (186) | `cotangentLift_physicalState` requires `s^2 = 1`. Explicit spatial-flow example; disclaims full `SDiff` Lie group / regular dual (lines 18–19). | `[propext, Classical.choice, Quot.sound]` |
| 7 | `InfoGeometry.Canonical.ArnoldBeltramiVolumeCharacters` ([`ArnoldBeltramiVolumeCharacters.lean`](../lean/InfoGeometry/Canonical/ArnoldBeltramiVolumeCharacters.lean), 68 lines) | `LinearEquiv.det`, `LogAbsVolume`, `relativeBlockCharacter` on `tangentEquiv s t x` | `coordinateTangent_toLinearMap` (30), `coordinateTangent_det` (38: `= 1`), `tangentEquiv_det` (47: `= 1`), `tangentEquiv_logAbsVolume` (55: `= 0`), `tangentEquiv_relativeBlockCharacter` (62: `= 1`) | Finite 3×3 tangent linear maps only. | `[propext, Classical.choice, Quot.sound]` |
| 8a | `InfoGeometry.Analysis.LieFlowLogJacobianBridge` ([`Analysis/LieFlowLogJacobianBridge.lean`](../lean/InfoGeometry/Analysis/LieFlowLogJacobianBridge.lean), 301 lines) | `Matrix (Fin n) (Fin n) ℝ` exponential flow `lieExponentialPath A t` | `lieFlowLogJacobian` (34), `lieFlowLogJacobian_eq_trace` (41: `= t * trace A`), `symPart` (123), `antisymPart` (127), `lieFlowLogJacobian_antisymPart_eq_zero` (158), `lieFlowLogJacobian_eq_symPart` (164), `dilatonPart` (176), `tracelessPart` (180), `lieFlowLogJacobian_tracelessPart_eq_zero` (197: `n ≠ 0`), `lieFlowLogJacobian_eq_dilatonPart` (203: `n ≠ 0`), `lieFlowLogJacobian_commutator_eq_zero` (209), `lieFlowLogJacobian_neg_gram_nonpos` (222: `0 ≤ t`), `lieFlowLogJacobian_finiteSymmetrizedDilation` (249) | Strictly finite `Matrix (Fin n) (Fin n) ℝ` exponential paths; explicit disclaimer (lines 17–19): no nonlinear flow, change-of-variables, divergence field, or continuum measure. | `[propext, Classical.choice, Quot.sound]` |
| 8b | `InfoGeometry.Canonical.LieFlowLogJacobian` ([`Canonical/LieFlowLogJacobianBridge.lean`](../lean/InfoGeometry/Canonical/LieFlowLogJacobianBridge.lean), 105 lines) | Scalar `logJacobianCocycle J = -Real.log J` and `Matrix (Fin n) (Fin n) ℝ` skew traces | `logJacobianCocycle` (27), `logJacobianCocycle_mul` (32: `0 < J1, J2`), `linear_lie_flow_log_det` (40), `mobius_hyperbolic_flow_log_jacobian` (49), `mobius_elliptic_flow_log_jacobian_zero` (65), `unimodular_log_jacobian_zero` (81), `skewMatrix_trace_zero` (87), `skewMatrix_logJacobianCocycle_zero` (98) | Pure scalar log / finite-matrix trace identity. | `[propext, Classical.choice, Quot.sound]` |
| 9 | `InfoGeometry.Canonical.LieFlowDilatonSymFactorization` ([`LieFlowDilatonSymFactorization.lean`](../lean/InfoGeometry/Canonical/LieFlowDilatonSymFactorization.lean), 42 lines) | Factors `lieFlowLogJacobian A t` through `dilatonPart (symPart A)` | `lieFlowLogJacobian_eq_dilatonPart_symPart` (27: `n ≠ 0`), `lieFlowLogJacobian_eq_zero_of_skew` (36: `Aᵀ = -A`) | Finite `Matrix (Fin n) (Fin n) ℝ` exponential flow only; `n ≠ 0` required for `dilatonPart`. | `[propext, Classical.choice, Quot.sound]` |
| 10 | `InfoGeometry.Projective.KleinErlangenProgramGroupsAndProjectiveTransfer` ([`KleinErlangenProgramGroupsAndProjectiveTransfer.lean`](../lean/InfoGeometry/Projective/KleinErlangenProgramGroupsAndProjectiveTransfer.lean), 1237 lines) | `Equiv.Perm α`, `[Group G] [Finite G]`, `Equiv.Perm ℤ`, `MulAction G X`, projective `ℙ K V` | `klein_fn8_finite_mul_closed_has_one_and_inv` (111), `finiteMulClosedSubgroup` (132), `klein_fn8_finite_perm_closed_is_subgroup` (141), `posShiftSet` (147), `klein_fn8_infinite_perm_countermodel` (153), `klein_sec2_stabilizer_adjoining_equiv` (830), `klein_sec4_abbildung_perm_transfer` (889), `klein_sec5_fn23_body_kernel_eq_normalCore` (910) | **Constructivity note:** `dualityParityHom` (257–267) uses `classical` and `klein_sec2_stabilizer_adjoining_equiv` (844–884) uses `Classical.choose`. Fn. 8 proofs (111–180) use zero `classical`/`Classical.choose`. | `[propext, Classical.choice, Quot.sound]` |
| 11 | `InfoGeometry.Erlangen.InvariantGeometry` ([`InvariantGeometry.lean`](../lean/InfoGeometry/Erlangen/InvariantGeometry.lean), 202 lines) | `[MulAction G M]`, `[LieRingModule L M]`, `[Ring B]` | `invariantGeometry_exists_noncomm_pair` (26), `IsRingCasimir` (38), `IsFixedPoint` (63), `IsGeometricInvariant` (67), `IsInvariantReadout` (71), `IsEquivariantMap` (75), `IsLieInvariant` (148), `IsCasimir` (155), `IsCasimirForAction` (188) | Predicate vocabulary over Mathlib actions; no `classical`. | `[propext, Classical.choice, Quot.sound]` (`invariantGeometry_exists_noncomm_pair` uses `Mat2C`) |
| 12 | `InfoGeometry.Canonical.OperatorErlangenFixedPoints` ([`OperatorErlangenGaloisConnection.lean`](../lean/InfoGeometry/Canonical/OperatorErlangenGaloisConnection.lean), 52 lines) | `[Group G] [Semiring A] [MulSemiringAction G A]` | `fixingSubgroup` (17), `mem_fixingSubgroup_iff` (32), `subgroup_le_fixingSubgroup_iff` (37), `fixingSubgroup_antitone` (46) | Galois connection only; explicitly NOT an anti-equivalence (lines 8–9). | `[propext, Quot.sound]` (**zero `Classical.choice`** on `subgroup_le_fixingSubgroup_iff`) |
| 13 | `InfoGeometry.Canonical.SouriauCoadjointOrbitBridge` ([`SouriauCoadjointOrbitBridge.lean`](../lean/InfoGeometry/Canonical/SouriauCoadjointOrbitBridge.lean), 188 lines) | `[CommRing R] [LieRing L] [LieAlgebra R L]`, `Module.Dual R L`, `OnsagerCasimirSystem L` | `coadjointAction` (45), `kksForm_eq_neg_coadjointAction` (64), `kks_coadjoint_jacobi_closure` (74), `souriauQGT` (88), `souriauQGT_re_im` (96), `souriauQGT_normSq` (108), `souriauKKSBilinForm` (119), `souriauOnsagerSystem` (130), `souriauOnsagerSystem_entropy_production` (147), `souriauOnsagerSystem_reciprocity` (161) | **Disconnected from `Diff`/`SDiff`:** algebraic Lie algebra `L` over `R`/`ℝ` only; no smooth coadjoint manifold on `SDiff(M)*`, no map from `smoothDiffeomorphismSubgroup` to `L`. | `kks_coadjoint_jacobi_closure`: `[propext]` (**zero `Classical.choice`**); `souriauOnsagerSystem_reciprocity`: `[propext, Classical.choice, Quot.sound]` |
| 14 | `InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure` ([`ArnoldSDiffFlowErlangenClosure.lean`](../lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean), 2538 lines) | Synthesizes `#1`, `#2`, `#8b`, `#9`, `#10`, `#11`, `#12` + R2 Sections 7–13 | Sections 1–13 (128+ declarations; see §2 & §5 below) | Zero `classical`, zero `Classical.choose`, zero `sorry`/`admit`/custom axioms/`native_decide`/`unsafe`/`partial`/`structure : Prop` wrappers. Disclaims infinite-dim Lie groupoid and PDE global existence (lines 54–55). | `[]` (`genericFlowRangeSet`); `[propext]` (`genericRayNormalizer`, `generic_stabilizer_normal_in_rayNormalizer`, `generic_flow_range_set_has_one_and_inv`, `generic_flow_range_set_le_symmetry`); `[propext, Quot.sound]` (`erlangenClosure_idem`, `generic_stabilizer_le_rayNormalizer`, `generic_strictForwardSet_fn8_countermodel`, `generic_forwardSubmonoid_not_group`); `[propext, Classical.choice, Quot.sound]` via Mathlib `ℝ`/`Measure`/`fderiv`/`QuotientGroup` elsewhere |

---

## 2. Stage 1 (`SOLVE`) — Atomic Claim Ledger

Classification uses the exact 5-label taxonomy (`[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_2_conditional]`, `[bucket_3_open_debt]`, `[countermodel_found]`).

### 2.1 Group A — Existing-Owner Summary (`E1`–`E14`)

| ID | Candidate Statement | Label | Bucket | Lean Owner & Declaration(s) | Explicit Scope / Debt Boundary |
|---|---|---|---|---|---|
| `E1` | `smoothDiffeomorphismSubgroup E` acts on `Measure E` by pushforward with stabilizer `SDiff(E, μ)` and coset orbit `𝒪_{Diff}(μ) ≃ Diff(E) ⧸ SDiff(E, μ)`. | `[kernel_verified]` | `BUCKET 1` | `SmoothDiffeomorphismDensityOrbit`: `smoothDiffeomorphismMeasureAction` (48), `measure_stabilizer_eq_comap` (67), `measureOrbitEquivQuotient` (82) | Orbit is `MulAction.orbit` only; does **not** identify `𝒪_{Diff}(μ)` with all smooth positive densities (`D2`). |
| `E2` | Finite nonzero measures cannot change scale within their diffeomorphism orbit (`c • μ ∈ 𝒪_{Diff}(μ) ↔ c = 1`). | `[accepted_limited_scope]` | `BUCKET 2` | `SmoothDiffeomorphismDensityOrbit`: `scale_eq_one_of_mem_measureOrbit` (107), `scale_mem_measureOrbit_iff` (118) | Conditional on `[IsFiniteMeasure μ]` and `μ ≠ 0`; fails for infinite Lebesgue `volume` on `Space` (see `A1.7`). |
| `E3` | Explicit Beltrami velocity `velocity s` and flow `flow s t` on `Space = Fin 3 → ℝ` are `C^∞`, divergence-free, satisfy `stationary_euler`, `flowJacobian_det = 1`, and have helicity density `s` and periodic-cell helicity `(2π)^3 * s`. | `[accepted_limited_scope]` | `BUCKET 1` | `ArnoldBeltramiFlow` (34–236), `ArnoldBeltramiVolume`: `measurePreserving_flow` (46), `flowHom` (80), `helicity_integral_periodicCell` (114) | Explicit shear family on `Fin 3 → ℝ` and rectangular `[0, 2π]^3` cell; not general 3D Euler existence (`D4`) or Hodge spectral decomposition (`D6`). |
| `E4` | For `s^2 = 1`, `velocity s` satisfies the Reeb equations for `momentumForm s`, `flow s t` preserves `momentumForm s` by derivative pullback, and `cotangentLift_physicalState` transports `physicalState s`. | `[bucket_2_conditional]` | `BUCKET 2` | `ArnoldBeltramiContact`: `velocity_reeb_equations` (222), `momentumForm_flow_pullback` (244); `ArnoldBeltramiCotangentTransport`: `cotangentLift_physicalState` (137) | Requires `s^2 = 1`; `contactVolume_apply` (`= s * det v`) and `scaledContactVolume_eq` (`= c^2 • contactVolume`) hold unconditionally. |
| `E5` | Flow derivative `tangentEquiv s t x` has `det = 1`, `LogAbsVolume = 0`, `relativeBlockCharacter = 1`, and is non-orthogonal (`tangentEquiv_nonorthogonal`). | `[kernel_verified]` | `BUCKET 1` | `ArnoldBeltramiVolumeCharacters`: `tangentEquiv_det` (47), `tangentEquiv_logAbsVolume` (55), `tangentEquiv_relativeBlockCharacter` (62); `ArnoldBeltramiCotangentTransport`: `tangentEquiv_nonorthogonal` (186) | Pointwise finite 3×3 spatial derivative only. |
| `E6` | `smoothFlowHom s : Multiplicative ℝ →* smoothDiffeomorphismSubgroup Space` preserves `volume` and `c • volume`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldInformationGeometry`: `smoothFlowHom` (35), `smoothFlowHom_fixes_volume` (40), `smoothFlowHom_fixes_scaled_volume` (54) | Concrete `Space` Beltrami flow embedding. |
| `E7` | Finite-matrix exponential flow log-Jacobian `lieFlowLogJacobian A t = t * trace A` factors exclusively through `dilatonPart (symPart A)` (`n ≠ 0`) and vanishes for antisymmetric, traceless, commutator, or skew generators. | `[accepted_limited_scope]` | `BUCKET 1` | `Analysis.LieFlowLogJacobianBridge`: `lieFlowLogJacobian_eq_trace` (41), `lieFlowLogJacobian_antisymPart_eq_zero` (158), `lieFlowLogJacobian_tracelessPart_eq_zero` (197); `Canonical.LieFlowDilatonSymFactorization`: `lieFlowLogJacobian_eq_dilatonPart_symPart` (27), `lieFlowLogJacobian_eq_zero_of_skew` (36) | Strictly finite `Matrix (Fin n) (Fin n) ℝ` exponential flows (`Analysis/LieFlowLogJacobianBridge.lean:17-19`); does **not** prove general nonlinear diffeomorphism flow log-Jacobian decomposition. |
| `E8` | Abstract operator Erlangen correspondence `subgroup_le_fixingSubgroup_iff` is a Galois connection on `[Group G] [Semiring A] [MulSemiringAction G A]`. | `[accepted_limited_scope]` | `BUCKET 1` | `OperatorErlangenGaloisConnection`: `fixingSubgroup` (17), `subgroup_le_fixingSubgroup_iff` (37) | Explicitly NOT a Galois anti-equivalence (`OperatorErlangenGaloisConnection.lean:8-9`). |
| `E9` | Erlangen fixed-point, geometric-invariant, invariant-readout, equivariant-map, and Lie-Casimir predicates wrap Mathlib `MulAction` and `LieRingModule`. | `[kernel_verified]` | `BUCKET 1` | `InvariantGeometry`: `IsFixedPoint` (63), `IsGeometricInvariant` (67), `IsInvariantReadout` (71), `IsEquivariantMap` (75), `IsLieInvariant` (148), `IsCasimir` (155) | Predicate vocabulary only. |
| `E10` | Algebraic coadjoint action `ad*_X μ(Y) = -μ[X, Y]` yields closed KKS 2-form (`kks_coadjoint_jacobi_closure`), complex Souriau QGT decomposition, and Onsager–Casimir reciprocity. | `[accepted_limited_scope]` | `BUCKET 1` | `SouriauCoadjointOrbitBridge`: `coadjointAction` (45), `kks_coadjoint_jacobi_closure` (74), `souriauQGT_normSq` (108), `souriauOnsagerSystem_reciprocity` (161) | Abstract Lie algebra `L` and algebraic dual `Module.Dual R L`; **disconnected** from `Diff(Space)`/`SDiff(Space, volume)` (`D5`). |
| `E11` | `smoothDiffeomorphismSubgroup Space` and `Matrix (Fin 3) (Fin 3) ℝ` are noncommutative (`shearXYDiffeo * shearYXDiffeo ≠ ...`, `matrix3R_not_commute`). | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `smoothDiffeomorphismSubgroup_space_noncomm` (138), `matrix3R_not_commute` (153) | Ground non-commutativity witnesses (T16). |
| `E12` | Smooth vector-field commutator `vectorFieldBracket` satisfies naturality `φ • [X, Y] = [φ • X, φ • Y]` via `ContDiffAt.isSymmSndFDerivAt`, and exhibits `sl₂(ℝ)` and 3-step nested brackets on `Space`. | `[accepted_limited_scope]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `pushforward_vectorFieldBracket` (1646), `shear_sl2_lie_bracket_closure` (1710), `nested_bracket_emergence_step3` (1767) | Local algebraic/differential bracket examples on `E` / `Space`; does **not** prove Chow–Rashevskii controllability (`D3`). |
| `E13` | `vectorFieldFamilySymmetry {constE0} < distributionNormalizer {constE0}` is strictly separated by spatial scaling `scaleDiffeo 2`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `vectorFieldFamilySymmetry_le_distributionNormalizer` (846), `vectorFieldFamilySymmetry_lt_distributionNormalizer_constE0` (918) | Witnessed on `constE0` inside `Submodule ℝ (Space → Space)`. |
| `E14` | Native alternating `k`-form pushforward `MulAction` yields 4-step subordination `range(Φₛ) ≤ Sym_{SDiff}(Φₛ) ∩ Cont(αₛ) ≤ SDiff ∩ Cont(αₛ) ≤ SDiff ≤ Diff`, strictly outside `euclideanIsometrySubgroup`. | `[bucket_2_conditional]` | `BUCKET 2` | `ArnoldSDiffFlowErlangenClosure`: `smoothDiffeomorphismFormAction` (973), `arnold_four_step_subordination_chain` (1083: `s^2 = 1`), `not_sdiffContactSubgroup_le_euclideanIsometry` (1151) | Contact chain requires `s^2 = 1`. |

### 2.2 Group B — The Five Structural Maps (`M1`–`M5`)

| ID | Structural Map | Label | Bucket | Lean Owner & Declaration(s) | Explicit Scope / Debt Boundary |
|---|---|---|---|---|---|
| `M1` | **Map 1 (Measure Action & Orbit Quotient)**: `Diff(E) × Measure E → Measure E` (`φ • μ = μ.map φ`), stabilizer `SDiff(E, μ)`, orbit bijection `𝒪_{Diff}(μ) ≃ Diff(E) ⧸ SDiff(E, μ)`. | `[kernel_verified]` | `BUCKET 1` | `SmoothDiffeomorphismDensityOrbit` (48, 67, 82); `ArnoldSDiffFlowErlangenClosure`: `sdiffSubgroup` (539), `arnoldMeasureOrbitEquivQuotient` (676) | Native `MeasureTheory.Measure` pushforward; does not establish infinite-dim smooth density manifold (`D1`, `D2`). |
| `M2` | **Map 2 (Fréchet Pushforward on Vector Fields & Distributions)**: `(φ • X)(y) = Dφ_{φ⁻¹ y}(X(φ⁻¹ y))` as `DistribMulAction` and `ℝ`-linear equivalence `pushforwardVectorFieldLinearEquiv`, inducing action on `Submodule ℝ (E → E)`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `pushforwardVectorField` (170), `smoothDiffeomorphismVectorFieldAction` (180), `pushforwardVectorFieldLinearEquiv` (772), `smoothDiffeomorphismSubmoduleAction` (795) | Pointwise Fréchet action on `E → E` without Fréchet-manifold topology on `Vect(E)`. |
| `M3` | **Map 3 (Flow Conjugation & `t = 0` Infinitesimal Equivariance)**: `(φ • Φ)(t) = φ Φ(t) φ⁻¹` differentiates at `t = 0` to `φ • X`, specializing to `smoothFlowHom s` and `velocity s`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `flowConjugationAction` (222), `hasDerivAt_conjFlow_zero` (247), `hasDerivAt_smoothFlowHom_zero` (282), `hasDerivAt_conj_smoothFlowHom_zero` (290) | Derivative equivariance at `t = 0`; does NOT integrate arbitrary `X : E → E` into flows (`D4`). |
| `M4` | **Map 4 (Erlangen Galois Closure & Klein §2/§4/§5 Transfers)**: `erlangen_galoisConnection` (`H ≤ Stab(S) ↔ S ⊆ Inv(H)`), closure `erlangenClosure`, `Abbildung` conjugation `erlangen_abbildung_stabilizer_conjugation`, Klein §2 adjoining (`klein_sec2_sdiff_flow_adjoining_equiv`), §4 permutation transfer, §5 normal-core kernel (`klein_sec5_measure_orbit_kernel_eq_normalCore`). | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: lines 308–529 (building on `OperatorErlangenGaloisConnection` and `KleinErlangenProgramGroupsAndProjectiveTransfer`) | Abstract Galois closure only (not anti-equivalence); `klein_sec2_sdiff_flow_adjoining_equiv` wraps `klein_sec2_stabilizer_adjoining_equiv` which uses `Classical.choose` (`C1`). |
| `M5` | **Map 5 (Subordination Chain, Coset Projections, & Dilaton Exact Sequence)**: `Sym_{SDiff}(Φₛ) ≤ SDiff ≤ Diff` with equivariant surjective `arnoldSubordinationQuotientMap`, plus `SDiff ⊴ Diff_{scale} ↠ ℝ≥0ˣ` (`chiDil`) and `logJacobianCocycle` bridge. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `sdiffFlowSymmetry_subordination_chain_diffeo` (643), `arnold_subordination_chain_homeomorph` (659), `arnoldSubordinationQuotientMap` (730), `chiDil` (1243), `measureScale_quotient_sdiff_equiv` (1495), `scaleDiffeo_logJacobian_eq` (1507) | `LieFlowDilatonSymFactorization` links only via `scaleDiffeo_logJacobian_eq` on uniform scaling `a^3`, not general nonlinear diffeomorphisms (`E7`). |

### 2.3 Group C — Klein 1893 Footnote 8 Separation (`F1`–`F3`)

| ID | Candidate Statement | Label | Bucket | Lean Owner & Declaration(s) | Explicit Scope / Debt Boundary |
|---|---|---|---|---|---|
| `F1` | In any finite group `[Group G] [Finite G]`, every nonempty multiplication-closed subset `S` contains `1` and all inverses (hence forms a `Subgroup G`). | `[kernel_verified]` | `BUCKET 1` | `KleinErlangenProgramGroupsAndProjectiveTransfer`: `klein_fn8_finite_mul_closed_has_one_and_inv` (111), `finiteMulClosedSubgroup` (132), `klein_fn8_finite_perm_closed_is_subgroup` (141) | Constructive w.r.t. `classical`/`Classical.choose`; requires `[Finite G]`. |
| `F2` | On infinite `ℤ`, `posShiftSet ⊆ Equiv.Perm ℤ` is nonempty and composition-closed, yet lacks `1` and inverses. | `[countermodel_found]` | `BUCKET 1` | `KleinErlangenProgramGroupsAndProjectiveTransfer`: `posShiftSet` (147), `klein_fn8_infinite_perm_countermodel` (153) | Refutes dropping `[Finite G]` in `F1`. |
| `F3` | On `smoothDiffeomorphismSubgroup Space` (via `smoothFlowHom s`), forward-time submonoid `forwardFlowSubmonoid` / `beltramiForwardSubmonoid` and `strictForwardFlowSet` are closed under `*` inside `SDiff(Space, volume)` yet fail to contain inverses (and `1` for strict forward time), whereas `(smoothFlowHom s).range` is a full subgroup. | `[countermodel_found]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `beltramiForwardSubmonoid` (1810), `klein_fn8_beltrami_forward_submonoid_not_group` (1844), `strictForwardFlowSet_fn8_countermodel` (2360), `forwardFlowSubmonoid_not_group` (2372), `arnold_fn8_forward_flow_countermodel` (2396) | Proved constructively for ANY injective `Φ : Multiplicative ℝ →* G` and instantiated for all `s : ℝ` on `smoothFlowHom s`. |

### 2.4 Group D — Proposed R2 Constructive Additions (`A1`–`A4`)

| ID | R2 Addition & Atomic Claim | Label | Bucket | Lean Owner & Declaration(s) | Constructivity & Scope Boundary |
|---|---|---|---|---|---|
| `A1.1` | `diffScaleSubgroup μ` (`{φ | ∃ c : ℝ≥0ˣ, φ • μ = c • μ}`) is a `Subgroup (smoothDiffeomorphismSubgroup E)` containing `sdiffSubgroup μ`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `diffScaleSubgroup` (1181), `sdiffSubgroup_le_diffScaleSubgroup` (1205) | 100% constructive `Subgroup` structure (no `Classical.choose`). |
| `A1.2` | Given positive finite-measure witness `A : Set E` (`μ A ≠ 0`, `μ A ≠ ⊤`), `chiDil μ A hA0 hAtop : diffScaleSubgroup μ →* ℝ≥0ˣ` is a well-defined homomorphism equal to `c` whenever `φ • μ = c • μ`, with `chiDil.ker = (sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ)`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `chiDil` (1243), `chiDil_apply_eq_scale` (1275), `chiDil_eq_iff` (1290), `chiDil_ker_eq_sdiffSubgroup` (1300) | Defined via `((φ.1 • μ) A / μ A).toNNReal` and `Units.mk0` — **zero `Classical.choose`**. |
| `A1.3` | `SDiff(E, μ) ⊴ Diff_{scale}(E, μ)` unconditionally, and `Diff_{scale}(E, μ) ⧸ SDiff(E, μ) ≃* (chiDil μ A hA0 hAtop).range`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `sdiff_normal_in_diffScaleSubgroup` (1309), `diffScale_quotient_sdiff_equiv_range` (1333) | Normality proved directly by conjugation without requiring `A` or `Classical.choose`. |
| `A1.4` | Finite-measure collapse: if `[IsFiniteMeasure μ]` and `μ ≠ 0`, then `diffScaleSubgroup μ = sdiffSubgroup μ`. | `[accepted_limited_scope]` | `BUCKET 2` | `ArnoldSDiffFlowErlangenClosure`: `diffScaleSubgroup_eq_sdiff_of_isFiniteMeasure` (1342) | Conditional on `[IsFiniteMeasure μ]` and `μ ≠ 0`. |
| `A1.5` | Spatial homothety `dilationDiffeo r hr` (`r > 0`, `x ↦ r • x`) has Jacobian determinant `r^3`, scales Lebesgue `volume` by `r⁻¹ ^ 3`, makes `chiDilVolume` surjective onto `ℝ≥0ˣ`, induces `Diff_{scale}(Space, volume) ⧸ SDiff(Space, volume) ≃* ℝ≥0ˣ`, and proves strict inclusion `SDiff(Space, volume) < Diff_{scale}(Space, volume)`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `dilationDiffeo` (1379), `dilationDiffeo_jacobian_det` (1394), `dilationDiffeo_smul_volume` (1411), `chiDilVolume` (1434), `chiDilVolume_surjective` (1453), `sdiffSubgroup_lt_diffScaleSubgroup_volume` (1474), `measureScale_quotient_sdiff_equiv` (1495) | Bridges to `logJacobianCocycle` (`-3 log a`) in `scaleDiffeo_logJacobian_eq` (1507). |
| `A2.1` | Fréchet pushforward on `E → E` satisfies `DistribMulAction` and `SMulCommClass` with `ℝ` constructively. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `smoothDiffeomorphismVectorFieldDistribMulAction` (1877), `smoothDiffeomorphismVectorFieldSMulCommClass` (1883) | Directly wraps `pushforwardVectorField_zero/add/smul_real`. |
| `A2.2` | Generic choice-free `genericRayNormalizer K G X` over `[CommRing K]` (`generic_stabilizer_le_rayNormalizer`, `generic_stabilizer_normal_in_rayNormalizer`) specialized to `rayNormalizer G X` (`{g | ∃ c : ℝˣ, g • X = c • X}`), with constructive `rayScaleHom` via any linear functional `ℓ : V →ₗ[ℝ] ℝ` (`ℓ X ≠ 0`) having kernel `Stab_G(X)`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `genericRayNormalizer` (1896), `generic_stabilizer_le_rayNormalizer` (1916), `generic_stabilizer_normal_in_rayNormalizer` (1924), `rayNormalizer` (1947), `stabilizer_le_rayNormalizer` (1954), `stabilizer_normal_in_rayNormalizer` (1959), `rayScaleHom` (1972), `rayScaleHom_apply_eq_scale` (1995), `rayScaleHom_ker_eq_stabilizer` (2003), `rayNormalizer_quotient_stabilizer_equiv_range` (2017) | Generic `[CommRing K]` core uses zero `Classical.choice` (`[propext]` / `[propext, Quot.sound]`); **zero `Classical.choose`** in `rayScaleHom`, specialized to `vectorFieldRayNormalizer` (2030). |
| `A2.3` | Conformal time-reparametrization `rescaleFlow c Φ` induces `flowRayNormalizer Φ`, containing `flowSymmetrySubgroup Φ` and mapped into `vectorFieldRayNormalizer X` when `Φ` has `HasDerivAt` generator `X` at `0`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `rescaleFlow` (2038), `flowRayNormalizer` (2076), `flowSymmetrySubgroup_le_flowRayNormalizer` (2093), `flowRayNormalizer_le_vectorFieldRayNormalizer` (2103) | Uses `HasDerivAt.scomp` chain rule at `t = 0`. |
| `A2.4` | Explicit reflection `flipXYDiffeo` (`(x₀,x₁,x₂) ↦ (-x₀,-x₁,x₂)`) lies in `flowRayNormalizer (smoothFlowHom s)` and `vectorFieldRayNormalizer (velocity s)` with scale `-1`, establishing strict inclusions `Sym(velocity s) < Norm^{ray}(velocity s)` and `Sym(smoothFlowHom s) < Norm^{ray}(smoothFlowHom s)` for all `s : ℝ`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `flipXYDiffeo` (2151), `flipXYDiffeo_pushforward_velocity` (2181), `flipXYDiffeo_conj_smoothFlowHom` (2190), `vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer` (2236), `flowSymmetrySubgroup_lt_flowRayNormalizer` (2246) | Concrete nontrivial Beltrami ray symmetry for every `s : ℝ`. |
| `A3` | General Klein Fn. 8 continuous flow separation: choice-free ordered-group core (`genericForwardFlowSubmonoid`, `genericStrictForwardFlowSet`, `genericFlowRangeSet`, `generic_strictForwardSet_fn8_countermodel`, `generic_forwardSubmonoid_not_group`, `generic_flow_range_set_has_one_and_inv`) specialized to `smoothFlowHom_injective s`, `forwardFlowSubmonoid Φ`, `strictForwardFlowSet Φ`, and `arnold_fn8_forward_flow_countermodel s`. | `[countermodel_found]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `smoothFlowHom_injective` (2262), `genericForwardFlowSubmonoid` (2272), `genericStrictForwardFlowSet` (2282), `genericFlowRangeSet` (2287), `generic_strictForwardSet_fn8_countermodel` (2292), `generic_forwardSubmonoid_not_group` (2321), `generic_flow_range_set_has_one_and_inv` (2343), `forwardFlowSubmonoid` (2350), `strictForwardFlowSet` (2354), `strictForwardFlowSet_fn8_countermodel` (2360), `forwardFlowSubmonoid_not_group` (2372), `flow_range_has_one_and_inv` (2381), `arnold_fn8_forward_flow_countermodel` (2396) | Generic `[AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]` / `[Group T]` core uses zero `Classical.choice` (`[]` / `[propext]` / `[propext, Quot.sound]`); unifies finite, `Equiv.Perm ℤ`, and `smoothFlowHom s` cases. |
| `A4.1` | Choice-free `generic_flow_range_set_le_symmetry` over `[CommGroup T] [Group G]`, `Φ.range ≤ flowSymmetrySubgroup Φ`, `Φ.range ≤ vectorFieldSymmetrySubgroup X` (under `HasDerivAt` at `0`), and specialization `smoothFlowHom_range_le_vectorFieldSymmetrySubgroup s`. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `generic_flow_range_set_le_symmetry` (2441), `flow_range_le_symmetrySubgroup` (2450), `flow_range_le_vectorFieldSymmetrySubgroup` (2458), `smoothFlowHom_range_le_vectorFieldSymmetrySubgroup` (2468) | Generic `[CommGroup T]` theorem uses `[propext]` only; `Multiplicative ℝ` specialization inherits `Classical.choice` from `ℝ` and `MonoidHom.range`. |
| `A4.2` | `contactVolume_flow_pullback s t x` and `smoothFlowHom_self_stabilizing_volume_and_helicity s` bundle volume, scaled-volume, velocity, helicity density, contact-volume pullback, neutral-pair helicity, periodic-cell helicity, and (for `s^2 = 1`) contact-1-form & cotangent-lift invariance. | `[kernel_verified]` | `BUCKET 1` | `ArnoldSDiffFlowErlangenClosure`: `contactVolume_flow_pullback` (2475), `smoothFlowHom_mem_contactVolumeStabilizer` (2490), `smoothFlowHom_self_stabilizing_volume_and_helicity` (2500) | Pure conjunctive theorem (zero `structure : Prop` wrappers); contact 1-form & cotangent clause guarded by `s^2 = 1`. |

### 2.5 Group E — Constructivity & Axiom-Origin Audit (`C1`–`C3`)

| ID | Audit Item | Label | Bucket | Evidence | Note |
|---|---|---|---|---|---|
| `C1` | Upstream `KleinErlangenProgramGroupsAndProjectiveTransfer.klein_sec2_stabilizer_adjoining_equiv` (lines 844–884) and `dualityParityHom` (257–267) use `Classical.choose` / `classical`, inherited by `klein_sec2_sdiff_flow_adjoining_equiv` (line 504). | `[accepted_limited_scope]` | `BUCKET 1` | `KleinErlangenProgramGroupsAndProjectiveTransfer.lean:257-267, 844-884` | Note sibling `InfoGeometry.Erlangen.ErlangenProgramGroupHierarchyAndPrincipal.klein_adjoining_equiv` (lines 169–234) is choice-free; `ArnoldSDiffFlowErlangenClosure` itself contains **zero** `classical` or `Classical.choose`. |
| `C2` | All R2 additions (`diffScaleSubgroup`, `chiDil`, `genericRayNormalizer`, `rayNormalizer`, `rayScaleHom`, `flowRayNormalizer`, `genericForwardFlowSubmonoid`, `genericStrictForwardFlowSet`, `genericFlowRangeSet`, `forwardFlowSubmonoid`, `strictForwardFlowSet`, `generic_flow_range_set_le_symmetry`, `flow_range_le_symmetrySubgroup`, `contactVolume_flow_pullback`, `smoothFlowHom_self_stabilizing_volume_and_helicity`) contain zero `classical` tactics and zero `Classical.choose`. | `[kernel_verified]` | `BUCKET 1` | `rg -n "classical\|Classical\."` on `ArnoldSDiffFlowErlangenClosure.lean` = `0` code hits; generic algebraic layer (§§11–13) uses zero `Classical.choice`, while `ℝ`/`MonoidHom.range` specializations inherit `Classical.choice` solely from Mathlib `ℝ`/`MonoidHom.range`/`Measure`/`fderiv`/`QuotientGroup` | Satisfies the user's constructive follow-up directive at both the abstract algebraic and concrete analytic layers. |
| `C3` | Choice-free core inventory: `genericFlowRangeSet` (`[]`), `genericRayNormalizer` / `generic_stabilizer_normal_in_rayNormalizer` / `generic_flow_range_set_has_one_and_inv` / `generic_flow_range_set_le_symmetry` / `SouriauCoadjointOrbitBridge.kks_coadjoint_jacobi_closure` (`[propext]`), and `generic_stabilizer_le_rayNormalizer` / `genericForwardFlowSubmonoid` / `genericStrictForwardFlowSet` / `generic_strictForwardSet_fn8_countermodel` / `generic_forwardSubmonoid_not_group` / `OperatorErlangenFixedPoints.subgroup_le_fixingSubgroup_iff` / `erlangenClosure_idem` (`[propext, Quot.sound]`). | `[kernel_verified]` | `BUCKET 1` | Direct `#print axioms` probe via `lake env lean` | Zero `Classical.choice` in the generic algebraic cores of §§11–13, abstract Galois closure, and Jacobi closure. |

### 2.6 Group F — Unbacked Claims Downgraded to `[bucket_3_open_debt]` (`D1`–`D6`)

Per `QMS-SOP-ALC-001 §3.5` and `skills/epistemic-compilation/SKILL.md`, all claims exceeding current repository owners are explicitly downgraded:

| ID | Overclaimed / Unbacked Proposal Element | Label | Bucket | Missing Owner / Obstruction |
|---|---|---|---|---|
| `D1` | Infinite-dimensional tame Fréchet / ILH / Banach Lie-group or Lie-groupoid manifold structure on `Diff(E)` or `SDiff(E, μ)` (including exponential map, Lie algebra `Vect(E)` bracket-to-group integration, or smooth groupoid quotient topology). | `[bucket_3_open_debt]` | `BUCKET 3` | Explicitly disclaimed in `SmoothDiffeomorphismDensityOrbit.lean:16-17`, `SmoothVolumePreservingGroup.lean:19`, `ArnoldSDiffFlowErlangenClosure.lean:54-55`. Current `smoothDiffeomorphismSubgroup E` is a subgroup of `E ≃ₜ E` (homeomorphisms smooth in both directions), not a smooth Fréchet manifold. |
| `D2` | Moser's theorem / global transitivity of `Diff(M)` on all smooth positive normalized densities (`𝒪_{Diff}(μ) ≃ Dens_+(M)`). | `[bucket_3_open_debt]` | `BUCKET 3` | Explicitly disclaimed in `SmoothDiffeomorphismDensityOrbit.lean:16, 80-81`. `measureOrbitEquivQuotient` identifies only `MulAction.orbit (smoothDiffeomorphismSubgroup E) μ` with `Diff(E) ⧸ SDiff(E, μ)`. |
| `D3` | General Chow–Rashevskii theorem / sub-Riemannian bracket-generating reachability on manifolds. | `[bucket_3_open_debt]` | `BUCKET 3` | `nested_bracket_emergence_step3` (line 1767) verifies only an explicit 3-field bracket algebra on `Space = Fin 3 → ℝ` spanning `∂₀, ∂₁, ∂₂`; no Carnot–Carathéodory control connectivity or ODE reachability is formalized. |
| `D4` | Global 3D incompressible Euler / Navier–Stokes PDE existence, uniqueness, ODE integration of arbitrary `C^∞` vector fields to flows, or Arnold's Euler–Arnold geodesic completeness on `SDiff(M)`. | `[bucket_3_open_debt]` | `BUCKET 3` | Explicitly disclaimed in `ArnoldBeltramiContact.lean:24-26` and `ArnoldSDiffFlowErlangenClosure.lean:54-55`. `ArnoldBeltramiFlow` proves only the explicit trigonometric Beltrami family `velocity s` / `flow s t`. |
| `D5` | Smooth infinite-dimensional coadjoint orbit symplectic manifold for `SDiff(M)^*` unifying Arnold hydrodynamics with `SouriauCoadjointOrbitBridge`. | `[bucket_3_open_debt]` | `BUCKET 3` | `SouriauCoadjointOrbitBridge` is pure abstract `[LieAlgebra R L]` / `Module.Dual R L` (`§1 #13`), with **zero Lean import or morphism** to `smoothDiffeomorphismSubgroup` or `ArnoldBeltramiFlow`. |
| `D6` | Global Hodge/Beltrami spectral decomposition of arbitrary curl fields or finite whole-space `L^2` kinetic energy / helicity on `ℝ³`. | `[bucket_3_open_debt]` | `BUCKET 3` | Explicitly disclaimed in `ArnoldBeltramiFlow.lean:21-22` and `ArnoldBeltramiVolume.lean:21-23`. `helicity_integral_periodicCell` integrates only over the finite box `[0, 2π]^3`. |

---

## 3. Stage 2 (`CONIUNCTIO`) — Ground-Truth Theorem Contracts (R2.1–R2.4)

1. **Contract R2.1 (`diffScaleSubgroup` & `chiDil`)**:
   - *Carrier*: `smoothDiffeomorphismSubgroup E` acting on `Measure E` (`[NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]`), witness `(A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)`.
   - *Exact propositions*: `chiDil_apply_eq_scale`, `chiDil_ker_eq_sdiffSubgroup`, `sdiff_normal_in_diffScaleSubgroup`, `diffScale_quotient_sdiff_equiv_range`, `diffScaleSubgroup_eq_sdiff_of_isFiniteMeasure`, `sdiffSubgroup_lt_diffScaleSubgroup_volume`, `measureScale_quotient_sdiff_equiv`.
   - *Excluded*: non-constant conformal density Jacobians (`Jac(φ) = f(x)`); `chiDil` covers constant-scale `c : ℝ≥0ˣ` only.
2. **Contract R2.2 (`genericRayNormalizer`, `rayNormalizer`, `rayScaleHom`, `flowRayNormalizer`)**:
   - *Carrier*: Choice-free generic layer over `[CommRing K] [Group G] [AddCommGroup V] [Module K V] [DistribMulAction G V] [SMulCommClass G K V]` (`genericRayNormalizer`), specialized at `K = ℝ`, `G = smoothDiffeomorphismSubgroup E`, `V = (E → E)`, and `Multiplicative ℝ →* G`.
   - *Exact propositions*: `generic_stabilizer_le_rayNormalizer`, `generic_stabilizer_normal_in_rayNormalizer`, `stabilizer_le_rayNormalizer`, `stabilizer_normal_in_rayNormalizer`, `rayScaleHom_ker_eq_stabilizer`, `flowRayNormalizer_le_vectorFieldRayNormalizer`, `vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer`, `flowSymmetrySubgroup_lt_flowRayNormalizer`.
   - *Excluded*: non-constant time reparametrizations `τ(t, x)` (only constant `c : ℝˣ` conformal rescaling `rescaleFlow c Φ`).
3. **Contract R2.3 (Klein 1893 Fn. 8 Continuous Flow Separation)**:
   - *Carrier*: Choice-free generic layer over `[AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] [Group G]` (`genericForwardFlowSubmonoid`, `genericStrictForwardFlowSet`, `genericFlowRangeSet`) for injective `Φ : Multiplicative A →* G`, instantiated at `A = ℝ` and `smoothFlowHom s : Multiplicative ℝ →* smoothDiffeomorphismSubgroup Space`.
   - *Exact propositions*: `generic_strictForwardSet_fn8_countermodel`, `generic_forwardSubmonoid_not_group`, `generic_flow_range_set_has_one_and_inv`, `smoothFlowHom_injective`, `strictForwardFlowSet_fn8_countermodel`, `forwardFlowSubmonoid_not_group`, `arnold_fn8_forward_flow_countermodel`.
   - *Excluded*: nonlinear non-autonomous semigroups or PDE semiflows without global backward extension.
4. **Contract R2.4 (`smoothFlowHom s` Instantiations & Self-Stabilizing Symmetry)**:
   - *Carrier*: Choice-free generic `[CommGroup T] [Group G]` layer (`generic_flow_range_set_le_symmetry`), plus `ArnoldInformationGeometry.smoothFlowHom s`, `ArnoldBeltramiFlow.velocity s`, `ArnoldBeltramiContact.contactVolume s` / `momentumForm s`, `ArnoldBeltramiCotangentTransport.physicalState s`.
   - *Exact propositions*: `generic_flow_range_set_le_symmetry`, `flow_range_le_symmetrySubgroup`, `flow_range_le_vectorFieldSymmetrySubgroup`, `smoothFlowHom_range_le_vectorFieldSymmetrySubgroup`, `contactVolume_flow_pullback`, `smoothFlowHom_self_stabilizing_volume_and_helicity`.
   - *Excluded*: general Navier–Stokes viscous dissipation or arbitrary Beltrami eigenmodes outside `velocity s`.

---

## 4. Stage 3 (`CAUSAL POSET`) — Proved-Only Causal Dependency Poset

Every solid edge `Ni --> Nj` below corresponds **strictly to a direct Lean declaration/theorem dependency** verified in the current checkout (module-only `import` re-exports—specifically `ArnoldInformationGeometry`'s unused imports of `ArnoldBeltramiContact` (`N5`) and `ArnoldBeltramiVolumeCharacters` (`N6`)—are intentionally omitted as edges and noted separately). Parallel disconnected owners and `[bucket_3_open_debt]` / narrative claims are explicitly placed **outside** the proved DAG.

```mermaid
flowchart TD
  %% Base Hydrodynamic & Geometric Owners
  N1["N1: NavierStokesShearReconstruction\n(Space, coordDeriv, divergence, curl, SatisfiesAt)"]
  N2["N2: SmoothVolumePreservingGroup\n(smoothVolumePreservingSubgroup)"]
  N3["N3: ArnoldBeltramiFlow\n(velocity, flow, stationary_euler, hasDerivAt_flow, flowJacobian_det)"]
  N4["N4: ArnoldBeltramiCotangentTransport\n(tangentEquiv, momentum, physicalState, cotangentLift_physicalState)"]
  N5["N5: ArnoldBeltramiContact\n(momentumForm, contactVolume, velocity_reeb_equations, momentumForm_flow_pullback)"]
  N6["N6: ArnoldBeltramiVolumeCharacters\n(tangentEquiv_det, tangentEquiv_logAbsVolume)"]
  N7["N7: ArnoldBeltramiVolume\n(measurePreserving_flow, flowHom, flowHom_injective, helicity_integral_periodicCell)"]
  N8["N8: SmoothDiffeomorphismDensityOrbit\n(smoothDiffeomorphismSubgroup, smoothDiffeomorphismMeasureAction, measure_stabilizer_eq_comap, scale_eq_one_of_mem_measureOrbit)"]
  N9["N9: ArnoldInformationGeometry\n(smoothFlowHom, smoothFlowHom_fixes_volume, smoothFlowHom_fixes_scaled_volume)"]

  %% Erlangen / Klein / Operator Owners
  N10["N10: InvariantGeometry\n(IsFixedPoint, IsGeometricInvariant, IsInvariantReadout)"]
  N11["N11: OperatorErlangenGaloisConnection\n(fixingSubgroup, subgroup_le_fixingSubgroup_iff)"]
  N12["N12: KleinErlangenProgramGroupsAndProjectiveTransfer\n(klein_fn8_*, klein_sec2_stabilizer_adjoining_equiv, klein_sec4_abbildung_perm_transfer, klein_sec5_fn23_body_kernel_eq_normalCore)"]

  %% Finite Matrix Dilaton Branch
  N13["N13: Analysis & Canonical LieFlowLogJacobianBridge\n(logJacobianCocycle, lieFlowLogJacobian, symPart, dilatonPart)"]
  N14["N14: LieFlowDilatonSymFactorization\n(lieFlowLogJacobian_eq_dilatonPart_symPart, lieFlowLogJacobian_eq_zero_of_skew)"]

  %% Closure Synthesis & R2 Additions in ArnoldSDiffFlowErlangenClosure
  N15["N15: Sections 1-6 (Core Closure)\npushforwardVectorField, hasDerivAt_conjFlow_zero, erlangenClosure,\nsdiff_erlangen_closure_of_volume_invariant_flows, arnoldSubordinationQuotientMap"]
  N16["N16: Sections 7-8 & 10 (Distributions, k-Forms, Lie Bracket)\ndistributionNormalizer, pushforwardForm, arnold_four_step_subordination_chain,\npushforward_vectorFieldBracket, beltramiForwardSubmonoid"]
  N17["N17: Section 9 / R2.1 (Dilaton Exact Sequence)\ndiffScaleSubgroup, chiDil, chiDil_ker_eq_sdiffSubgroup,\nsdiffSubgroup_lt_diffScaleSubgroup_volume, scaleDiffeo_logJacobian_eq"]
  N18["N18: Section 11 / R2.2 (Ray & Flow Normalizers)\ngenericRayNormalizer, rayNormalizer, rayScaleHom, flowRayNormalizer,\nflipXYDiffeo, vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer"]
  N19["N19: Section 12 / R2.3 (Fn. 8 Flow Separation)\nsmoothFlowHom_injective, genericForwardFlowSubmonoid, forwardFlowSubmonoid,\ngeneric_strictForwardSet_fn8_countermodel, arnold_fn8_forward_flow_countermodel"]
  N20["N20: Section 13 / R2.4 (smoothFlowHom Instantiations)\ngeneric_flow_range_set_le_symmetry, flow_range_le_symmetrySubgroup,\nsmoothFlowHom_range_le_vectorFieldSymmetrySubgroup, contactVolume_flow_pullback,\nsmoothFlowHom_self_stabilizing_volume_and_helicity"]

  %% Direct Proved Lean Declaration Dependencies Only
  N1 --> N3
  N3 --> N4
  N4 --> N5
  N4 --> N6
  N2 --> N7
  N3 --> N7
  N2 --> N8
  N7 --> N9
  N8 --> N9
  N10 --> N12
  N13 --> N14

  N3 --> N15
  N7 --> N15
  N8 --> N15
  N9 --> N15
  N10 --> N15
  N11 --> N15
  N12 --> N15

  N4 --> N16
  N5 --> N16
  N6 --> N16
  N15 --> N16

  N4 --> N17
  N6 --> N17
  N13 --> N17
  N14 --> N17
  N15 --> N17
  N16 --> N17

  N15 --> N18
  N16 --> N18

  N12 --> N19
  N15 --> N19

  N4 --> N20
  N5 --> N20
  N15 --> N20
  N16 --> N20

  %% Disconnected Branch & Outside-DAG Open Debt
  subgraph Disconnected_Proved_Branch ["Disconnected Proved Branch (No Lean Morphism to Diff/SDiff)"]
    S1["S1: SouriauCoadjointOrbitBridge\n(coadjointAction, kks_coadjoint_jacobi_closure, souriauQGT, souriauOnsagerSystem_reciprocity)"]
  end

  subgraph Outside_Proved_DAG ["Outside Proved DAG — Open Closure Debt [bucket_3_open_debt]"]
    OD1["D1: Infinite-dim Fréchet/ILH Lie groupoid on Diff/SDiff"]
    OD2["D2: Moser global density transitivity"]
    OD3["D3: Chow-Rashevskii controllability"]
    OD4["D4: Global 3D Euler/NS PDE & Euler-Arnold geodesics"]
    OD5["D5: Smooth coadjoint orbit manifold on SDiff(M)*"]
    OD6["D6: Global Hodge/L^2 spectral curl decomposition"]
  end
```

---

## 5. Stage 4 (`COAGULA`) — QMS Disposition & Verification Ledger

### 5.1 Verification Command Summary

| Check | Command | Exit Status | Observed Outcome |
|---|---|---|---|
| Narrow strict Lean elaboration | `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings (`2538` lines, `de2ff845...`). |
| Locked Lake module build | `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure` | `0` | `Build completed successfully (8992 jobs).` (Note: `--wfail` fails only on pre-existing deprecation/unused-simp warnings in untouched upstream owners such as `MobiusRealCotangentLift`, `Volume.Base`, `Stratum.Gauge`; `ArnoldSDiffFlowErlangenClosure` itself builds with zero warnings.) |
| OpenGauss trap screener | `python3 tools/infra/opengauss_screener.py --strict lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` | `All screened files passed cleanly (0 traps detected).` |
| Placeholder audit | `python3 tools/quality/placeholder_audit.py --strict lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` | `Modules with findings: 0`, `Total findings: 0 (hard=0, soft=0, advisory=0)`. |
| Semantic vacuity gate | `python3 tools/quality/semantic_vacuity_gate.py --fail-on error lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` | `0` errors (`9` `[warning/trivial_surface]` hints on `@[simp]`/`_apply` `rfl` lemmas only). |
| Hollow theorem detector | `python3 tools/quality/detect_hollow_theorems.py --strict lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` | Clean pass. |
| Constructivity & hole text scan | `rg -n "classical\|Classical\.\|sorry\|admit\|native_decide\|unsafe \|axiom \|partial \|structure .* : Prop" lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` matches in code | Zero code occurrences (7 docstring mentions of `Classical.choice` / `admits`). |
| Header compliance check | `head -n 5 lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` | `0` | Exact 5-line byte-zero InfoGeometry Apache-2.0 copyright header preserved. |
| Missing QA tool disposition | `ls -la tools/quality/axiom_check.py` | `tool_missing` (exit `2`) | `tools/quality/axiom_check.py` does not exist in checkout; substituted by `tools/infra/axiom_index.py --json` and direct `#print axioms` via `lake env lean` (note `tools/infra/axiom_check.py` also exists). |
| Compiled `.olean` axiom index | `python3 tools/infra/axiom_index.py --json InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure` | `0` | `362` declarations scanned (`0✗ 0p 0u`, `"Nonstandard axiom users: 0"`, `"suspicious": {}`, `"axiomless": ["InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure"]`; `propext`: `358`, `Quot.sound`: `332`, `Classical.choice`: `315`). |
| Native `#print axioms` probe | `lake env lean <tmp>/AxiomProbe.lean` (42 declarations across generic choice-free §§11–13 cores & R2.1–R2.4 specializations, plus upstream owners; temp dir deleted afterward) | `0` | Generic algebraic cores use zero `Classical.choice` (`[]`, `[propext]`, `[propext, Quot.sound]`); `ℝ`/`Measure`/`fderiv`/`QuotientGroup` specializations use strictly `{propext, Classical.choice, Quot.sound}`; zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool`. |

### 5.2 Selected `#print axioms` Audit Outcomes

| Declaration | Owner | Axioms Observed (`#print axioms`) | Classification |
|---|---|---|---|
| `genericFlowRangeSet` | `ArnoldSDiffFlowErlangenClosure` (§12 generic) | `[]` (`does not depend on any axioms`) | Purely constructive; zero axioms |
| `genericRayNormalizer`, `mem_genericRayNormalizer_iff`, `generic_stabilizer_normal_in_rayNormalizer`, `generic_flow_range_set_has_one_and_inv`, `generic_flow_range_set_le_symmetry` | `ArnoldSDiffFlowErlangenClosure` (§§11–13 generic) | `[propext]` | Choice-free generic algebraic core; zero `Classical.choice` |
| `generic_stabilizer_le_rayNormalizer`, `genericForwardFlowSubmonoid`, `genericStrictForwardFlowSet`, `generic_strictForwardSet_fn8_countermodel`, `generic_forwardSubmonoid_not_group` | `ArnoldSDiffFlowErlangenClosure` (§§11–12 generic) | `[propext, Quot.sound]` | Choice-free generic algebraic core; zero `Classical.choice` |
| `kks_coadjoint_jacobi_closure` | `SouriauCoadjointOrbitBridge` | `[propext]` | Pure propositional extensionality; zero `Classical.choice` |
| `subgroup_le_fixingSubgroup_iff` | `OperatorErlangenGaloisConnection` | `[propext, Quot.sound]` | Zero `Classical.choice` |
| `erlangenClosure_idem` | `ArnoldSDiffFlowErlangenClosure` | `[propext, Quot.sound]` | Zero `Classical.choice` |
| `diffScaleSubgroup`, `chiDil`, `chiDil_ker_eq_sdiffSubgroup`, `sdiff_normal_in_diffScaleSubgroup`, `diffScale_quotient_sdiff_equiv_range`, `diffScaleSubgroup_eq_sdiff_of_isFiniteMeasure`, `dilationDiffeo_jacobian_det`, `chiDilVolume_surjective`, `sdiffSubgroup_lt_diffScaleSubgroup_volume`, `scaleDiffeo_logJacobian_eq` | `ArnoldSDiffFlowErlangenClosure` (§9 / R2.1) | `[propext, Classical.choice, Quot.sound]` | Zero local `classical`/`Classical.choose`; `Classical.choice` inherited solely from Mathlib `Measure`/`ℝ`/`QuotientGroup` |
| `rayNormalizer`, `stabilizer_le_rayNormalizer`, `stabilizer_normal_in_rayNormalizer`, `rayScaleHom`, `rayScaleHom_ker_eq_stabilizer`, `flowRayNormalizer`, `flowRayNormalizer_le_vectorFieldRayNormalizer`, `flipXYDiffeo_pushforward_velocity`, `flipXYDiffeo_conj_smoothFlowHom`, `vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer`, `flowSymmetrySubgroup_lt_flowRayNormalizer` | `ArnoldSDiffFlowErlangenClosure` (§11 / R2.2) | `[propext, Classical.choice, Quot.sound]` | Zero local `classical`/`Classical.choose`; `Classical.choice` inherited solely from Mathlib `ℝ`/`fderiv`/`Homeomorph` |
| `smoothFlowHom_injective`, `forwardFlowSubmonoid`, `strictForwardFlowSet`, `strictForwardFlowSet_fn8_countermodel`, `forwardFlowSubmonoid_not_group`, `flow_range_has_one_and_inv`, `arnold_fn8_forward_flow_countermodel` | `ArnoldSDiffFlowErlangenClosure` (§12 / R2.3) | `[propext, Classical.choice, Quot.sound]` | Zero local `classical`/`Classical.choose`; `Classical.choice` inherited solely from Mathlib `ℝ`/`MonoidHom.range`/`MeasurePreserving`/`Real.cos` |
| `flow_range_le_symmetrySubgroup`, `flow_range_le_vectorFieldSymmetrySubgroup`, `smoothFlowHom_range_le_vectorFieldSymmetrySubgroup`, `contactVolume_flow_pullback`, `smoothFlowHom_mem_contactVolumeStabilizer`, `smoothFlowHom_self_stabilizing_volume_and_helicity` | `ArnoldSDiffFlowErlangenClosure` (§13 / R2.4) | `[propext, Classical.choice, Quot.sound]` | Zero local `classical`/`Classical.choose`; `Classical.choice` inherited solely from Mathlib `ℝ`/`MonoidHom.range`/`Measure`/`fderiv`/`Integral` |

### 5.3 QMS Release Disposition (`QMS-SOP-ALC-001 §12`)
- **Lean Artifact (`lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean`)**: `[kernel_verified]` / `[verified_logos]` in the stated `Space = Fin 3 → ℝ` / `smoothDiffeomorphismSubgroup E` / `Multiplicative ℝ →* G` scope (note: file remains untracked pending parent/user commit; `lean/InfoGeometry/All.lean` was deliberately left untouched per exclusive-ownership scope).
- **Epistemic Compilation Artifact (`docs/ARNOLD_SDIFF_FLOW_ERLANGEN_EPISTEMIC_COMPILATION.md`)**: `[qms_document_accepted]` — all `BUCKET 1` / `BUCKET 2` claims traced to verified Lean declarations, all `D1`–`D6` overclaims isolated as `[bucket_3_open_debt]` outside the proved DAG, and all `F2`–`F3` countermodels recorded as `[countermodel_found]`.

---

## 6. Source-grounded integration addendum — Grothendieck, Gromov, GRR, and observable pullback

This addendum records the current checkout review performed on 2026-11-28. It does not promote
the earlier command table above to a fresh build certificate for the current worktree.

### 6.1 Existing owners and their exact boundaries

| Lane | Executable owner and mathematical content | Boundary / current status |
|---|---|---|
| Operator Erlangen system | `OperatorAlgebra/ErlangenJaynesGromov.lean`: `OperatorErlangenSystem R A S` is a monoid action by `R`-algebra endomorphisms. State pullback is already defined dually. | It requires a covariant action on observables; diffeomorphism pullback must therefore use the inverse map. |
| Arnold / Klein / Souriau | `Canonical/ArnoldSDiffFlowErlangenClosure.lean`: smooth diffeomorphism group, `sdiffSubgroup`, Beltrami flow, forward-time submonoid and Klein Footnote 8 separation. `Canonical/ArnoldSDiffSouriauCoadjointAndSpectralBridge.lean`: existing `GL(3,ℝ)`, `SL(3,ℝ) → SDiff`, Lie-algebra, coadjoint, and KKS constructions. | These are the concrete geometric and group-action ingredients. The newly added observable-system specializations are source edits awaiting the shared locked Lean/Lake checks; do not call them kernel-verified until those checks finish. |
| Two-sheet Weyl/GW calibration | `Canonical/WeylGaugeGWProjectiveScaleCalibration.lean`: `WeylGWTwoSheetCalibration` carries positive plus/minus finite partitions and explicit hypotheses identifying each sheet volume scale with its partition. It proves the ratio and logarithmic average identities from those hypotheses. | This is a conditional calibration theorem. It does not construct real GW invariants, localization, a GW virtual class, or an identity between operator determinants and GW partitions without the stated fields. |
| Quantum GW | `QuantumGeometry/GromovWittenGrothendieck.lean` contains a finite model `QH2 q` and proves associativity and commutativity of its defined product. | This is a two-coordinate algebraic quantum-cohomology model; it is not the real relative/equivariant GW theory in the cited volume. |
| Projective incidence | `Geometry/LegendreDuality.lean`: `projectiveIncidenceDefect` is the negative projective pairing, proved equal to `fenchelGap`; its zero criterion is incidence, and its chain/holonomy laws have their explicit contact and orthogonality hypotheses. | The carrier is a normed vector space with continuous linear dual data. No map from this defect to the repository Grothendieck completion, a projective-module K₀, GRR, or a GW invariant was found in the bounded owner/import/consumer search. |
| Grothendieck completion | `Algebra/GrothendieckRing.lean`: completion of a commutative semiring by a quotient of pairs, with a ring structure and induced map. `Canonical/PeirceProjectorGrothendieckClass.lean` maps ring elements/idempotent values into that completion and proves additive projector decompositions. | This implementation is not, by itself, the Grothendieck group of finitely generated projective modules. The `k0Class` label in its owner does not construct the standard algebraic K₀ universal object. |
| GRR | `GRR/Theorem.lean` provides a proof of `closedImmersionFormula_core` from the zero-section formula and the closed-immersion reduction, then obtains the closed immersion formula and `grothendieck_riemann_roch`; `GRR/Final.lean` contains the reduction theorem used by that proof. | Source inspection shows the closed-immersion formula is supplied to the GRR reduction constructively. Fresh locked Lake verification was attempted, but the shared build lock remained held by an external build process; compilation of `GRR.Theorem` is therefore not certified in this addendum. |
| Literature retrieval | Alexandria retrieval returned the listed `book6.pdf` universal-group construction, `lecture8.pdf` Grothendieck ring of varieties, `6105.pdf` GRR/Mumford-form discussion, and `978-3-98547-562-9-volume-4.pdf` real/relative GW discussion. | PDF retrieval is external-reference evidence only. The Grothendieck group of an abelian semigroup, K₀ of projective modules, K₀ of varieties, and coherent-sheaf K′₀ in GRR are distinct constructions until explicit maps and compatibility theorems connect them. |

### 6.2 Typed causal poset (solid edges are source dependencies; dashed edge is the pending Lean addition)

```mermaid
flowchart TD
  AD["smooth diffeomorphism group"] --> SD["volume stabilizer SDiff"]
  AD --> FL["Beltrami flow and forward-flow monoid"]
  EG["OperatorErlangenSystem"] --> OA["observable algebra Space → ℝ"]
  AD -. "inverse pullback; pending kernel check" .-> EG
  SL["SL(3,ℝ)"] -->|"existing hom"| SD
  SL -. "restriction of inverse pullback; pending check" .-> EG
  ARN["Arnold SDiff / Souriau integration owner"] --> AD
  ARN --> SO["Souriau coadjoint / KKS owner"]
  WG["two-sheet Weyl/GW calibration hypotheses"] --> CAL["partition ratio and log identities"]
  GW["finite QH₂ model"] --> WDVV["associativity theorem"]
  LI["Legendre projective incidence defect"] --> FG["Fenchel gap identity / incidence zero criterion"]
  GC["semiring Grothendieck completion"] --> PC["Peirce projector additive class law"]
  CI["closed immersion formula core"] --> GRR["GRR for projective morphisms"]
```

There are intentionally **no edges** between `LI`, `GC`, `CI`, `WG`, and `GW` in this graph:
the source search found no Lean maps or compatibility theorems establishing such edges. Likewise,
the listed Alexandria papers motivate candidate formalizations but do not create repository proof
dependencies.

### 6.3 Precise closure target for the requested bridge

The in-progress Lean addition uses Mathlib's `AlgEquiv.piCongrLeft'` to define inverse pullback on
the pointwise algebra `Space → ℝ`, then restricts the existing diffeomorphism representation to
`SDiff(Space, volume)`, the existing `SL(3,ℝ)` homomorphism, and the existing forward-flow
submonoid. Its key law is

```text
pullback (g * h) f = pullback g (pullback h f),
```

because `(g * h)⁻¹ = h⁻¹ * g⁻¹`. The construction introduces no new flow or geometric action. It
still needs locked elaboration/build and axiom review before promotion. Connecting this action to
Souriau states, Klein invariants, Gromov coarse-graining, or the two-sheet calibration requires
additional owner-level equivariance maps; those are not inferred merely from sharing the same
group or vocabulary. This particular observable algebra is pointwise commutative; it is a classical
function-algebra realization and does not instantiate the action on a noncommutative operator
algebra.

### 6.4 Validation limitation and workspace safety

The targeted GRR build was invoked through `tools/infra/run_locked_lake_build.py`. The wrapper
reported the shared lock metadata for PID `274222` (`GRR.Final`), while that PID was not visible in
the current process namespace. No lock, Lake cache, pin, or unrelated dirty file was modified to
force a build. The task-owned Lean additions and this documentation addendum remain uncommitted
until locked validation, diff review, and the requested integration decision are complete.

---

## 7. Unified Verification & Target Integration Ledger (`ArnoldSDiff` S14–S17, `NoncommutativeOperatorBridge`, Target 1 Wiring, and Target 2 `GRR` Audit)

Added after completing locked kernel verification on `2026-11-28` (`git HEAD e2aa23c786c63c8992e8936346ed5f7782e4e164`, Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`). All metrics, theorem counts, `#print axioms` footprints, and build outcomes below were directly observed after the final edits.

### 7.1 Completed Owner & Bridge Modules

| Module / Artifact | Line Count & SHA-256 | Role & Newly Verified Claims | Epistemic Tag |
|---|---|---|---|
| [`ArnoldSDiffFlowErlangenClosure.lean`](../lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean) (Sections 1–17 + `ObservablePullbackErlangen`) | `3549` lines (`e51f661f4d4515d7be96df4a31ebbbe83db96184ed7d019d89a5abb63a802bee`) | Connects `S1: SouriauCoadjointOrbitBridge` directly into the proved DAG via Sections 14–17: `vectorFieldBracket_jacobi`, `LieRing`/`LieAlgebra ℝ` on `smoothVectorFieldSubmodule`, `pushforwardSmoothLieEquiv`, `infinitesimalSymmetryLieSubalgebra`, `sdiffLieSubalgebra`, `killingLieSubalgebra_lt_sdiffLieSubalgebra`, `hasDerivAt_smoothFlowHom_pushforward_zero`, `beltramiPointDual_eq_momentumForm`, `sdiff_kksForm_eq_neg_coadjointAction`, `sdiff_kks_coadjoint_jacobi_closure`, `sdiff_kksForm_beltrami_nontrivial` (`= -1`), `sdiff_souriauQGT_normSq`, `sdiff_souriauOnsagerSystem_reciprocity`, `sdiff_coadjoint_vanish_of_mem_infinitesimalSymmetry`; plus `ObservablePullbackErlangen` (`smoothDiffeomorphismObservableErlangenSystem`, `sdiffObservableErlangenSystem`, `forwardFlowObservableErlangenSystem`, `sdiffObservableErlangenSystem_integrable_iff`, `sdiffObservableErlangenSystem_integral_eq`). | `provedTheorem` (`BUCKET 1`; finite-dim/explicit Beltrami scope) |
| [`NoncommutativeOperatorErlangenGrothendieckBridge.lean`](../lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenGrothendieckBridge.lean) | `769` lines (`b1e8d05e4491ba41ed1b3728c2be6682420418a70fc80c3b476812cb9994576b`) | Standalone constructive bridge (`zero sorry`, `zero noncomputable`): §1 `ErlangenGalois` (`fixingSubgroup`, `fixedPointSet`, `erlangenClosure_idem`, `klein_abbildung_fixingSubgroup_conj`), §2 `KoopmanGromov` (`koopmanPullback`, `koopmanHom`, `gromovCoarseGrainHom`, `gromovCoarseGrain_intertwines_koopman`), §3 `NoncommutativeOperators` (`NoncommDerivation R A` with two-sided Leibniz law and constructive `LieRing`/`LieAlgebra R`, `innerDeriv_bracket`, `operatorialKillingLieSubalgebra`, `stateCentralizer`, `gnsBilinear`, `innerDeriv_mem_killing_of_mem_stateCentralizer`, `stateMetricAutomorphismSubgroup`, `aut_erlangen_closure_of_killing_flows`), §4 `GrothendieckCompletionAndFibration` (`GrothendieckGroup`, `lift`, `lift_unique`, `NonnegAddSubmonoid`, `grothendieckCompletionNonnegEquiv`, `kerFibrationFiberEquiv`, `kerFibrationTransport`, `scaledStateAutomorphismSubgroup`, `scaledStateChar`), §5 `KreinWeylInvolution` (`evenSubalgebra`, `oddSubmodule`, `odd_mul_odd_mem_even`, `even_mul_odd_mem_odd`, `odd_functional_two_mul_eq_zero_on_even`, `odd_functional_eq_zero_on_even`). | `constructiveTheorem` (`52/56` exported declarations use zero `Classical.choice`; only `4` total `Classical.choice` hits in `239` module decls) |
| [`NoncommutativeOperatorErlangenWiring.lean`](../lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWiring.lean) | `501` lines (`8c6c096cd4cccf25325459ea97c60e2ebe1ea3035d7952f1b19c3214c0be3560`) | Target 1 wiring linking `NoncommutativeOperatorBridge` to `ErlangenJaynesGromov`, `ArnoldSDiffFlowErlangenClosure`, `WeylGaugeOperatorLift`, and `WeylGaugeGWProjectiveScaleCalibration`: `koopmanOperatorErlangenSystem`, `gromovCoarseGrainEquivariantAlgHom`, `sl3PointAction` / `sl3KoopmanErlangenSystem`, `sdiffSubgroup_eq_noncommFixingSubgroup`, `erlangenClosure_sdiffSubgroup_via_bridge`, constructive `grothendieckCompletion_nonnegReal_equiv_flowRange` (via explicit `beltramiFlowTimeReadout`, avoiding `Classical.choose` / `Equiv.ofInjective`), `beltramiForward_grothendieckEquiv`, `sdiff_equiv_chiDilVolume_fiber`, `liftedSheetAutDetChar`, `liftedSheetAut_fiberEquiv`, `weylGWTwoSheetCalibration_ker_eq_one`, `flipXYObservableInvolution`, `kreinSheetInvolution`, `liftedOperator_mem_evenSubalgebra_krein`, `krein_odd_functional_eq_zero_on_liftedOperator`. | `provedTheorem` (`BUCKET 1` / conditional on `WeylGWTwoSheetCalibration` fields where used) |

> **Sibling-module isolation note:** Untouched sibling file [`ArnoldSDiffSouriauCoadjointAndSpectralBridge.lean`](../lean/InfoGeometry/Canonical/ArnoldSDiffSouriauCoadjointAndSpectralBridge.lean) currently fails Lake compilation at sibling line `950` (`MonoidHom.trans` instead of `MonoidHom.comp`). `NoncommutativeOperatorErlangenWiring.lean` therefore instantiates `sl3PointAction` / `sl3KoopmanErlangenSystem` directly without importing that broken sibling file.

### 7.2 Constructivity Audit of `NoncommutativeOperatorBridge` (`56` Exported Declarations)

Direct `#print axioms` verification (`lake env lean --stdin`) and `python3 tools/infra/axiom_index.py --json InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge` (`239` total kernel declarations, `0` nonstandard axioms) establish:

- **Zero `Classical.choice` (`[propext]` or `[propext, Quot.sound]`) on `52 / 56` exported declarations**, including:
  - `[propext]` (`11`): `fixingSubgroup`, `fixedPointSet`, `mem_fixingSubgroup`, `mem_fixedPointSet`, `erlangenClosure`, `grothendieckSetoid`, `GrothendieckGroup`, `GrothendieckGroup.mk`, `NonnegAddSubmonoid`, `kerFibrationFiberEquiv`, `kerFibrationTransport`.
  - `[propext, Quot.sound]` (`41`): `subgroup_le_fixingSubgroup_iff`, `le_erlangenClosure`, `erlangenClosure_mono`, `erlangenClosure_idem`, `klein_abbildung_fixingSubgroup_conj`, `koopmanPullback`, `koopmanHom`, `gromovCoarseGrainHom`, `gromovCoarseGrain_intertwines_koopman`, all `NoncommDerivation.*` operations & Jacobi/inner-derivation identities (`map_add`, `map_sub`, `map_zero`, `map_neg`, `map_smul`, `leibniz`, `map_one`, `bracket_apply`, `innerDeriv`, `innerDeriv_apply`, `innerDeriv_bracket`), `IsOperatorialKillingField`, `operatorialKillingLieSubalgebra`, `stateCentralizer`, `gnsBilinear`, `innerDeriv_mem_killing_of_mem_stateCentralizer`, `autStateAction`, `autMetricAction`, `stateMetricAutomorphismSubgroup`, `GrothendieckGroup.of`, `GrothendieckGroup.lift`, `GrothendieckGroup.lift_of`, `GrothendieckGroup.lift_unique`, `grothendieckCompletionNonnegEquiv`, `scaledStateAutomorphismSubgroup`, `scaledStateChar`, `evenSubalgebra`, `oddSubmodule`, `odd_mul_odd_mem_even`, `even_mul_odd_mem_odd`, `odd_functional_two_mul_eq_zero_on_even`, `odd_functional_eq_zero_on_even`.
- **Remaining `4` declarations using Mathlib `[propext, Classical.choice, Quot.sound]`**: `erlangenGaloisConnection` (Mathlib `GaloisConnection` / `OrderDual`), `erlangenClosure_generated_flows_le` and `aut_erlangen_closure_of_killing_flows` (`Subgroup.closure_le` on indexed `⋃`), and `lieSpan_le_operatorialKilling` (`LieSubalgebra.lieSpan_le`).

### 7.3 Target 2 (`GRR.Final` / `GRR.Theorem` & `ClosedImmersionFormula`) Live Build & Structural Audit

- **Live Locked Lake Verification:** `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock GRR.Final GRR.Theorem` **exited `1`** with `759` error lines strictly inside external `external_refs/Stacks` (`StacksCore` / `StacksFrontier`) dependencies (e.g., `PresheafOfModules.monoidalCategory` unknown constant in `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforwardModules/HasSheafComposeForget.lean:148`, `StacksFrontier/RingTheory/TensorProduct/IsBaseChangeSpan.lean:26`, `StacksCore/RingTheory/FiniteStability.lean:91`). This matches [`lean/GRR/README.md`](../lean/GRR/README.md): the `012108f61` Stacks pin targets `4.34.0-rc2` and has Mathlib API mismatches against our fixed `v4.34.1` pin.
- **Frontier Boundary & Tag:**
  - `lean/GRR/*.lean` (`24` files) has `0` `sorry`/`admit`/`axiom` declarations in source text (`GRR.Theorem` supplies `GRR.closedImmersionFormula`, `GRR.grothendieck_riemann_roch`, and `GRR.hirzebruch_riemann_roch` constructively from `GRR.closedImmersionFormula_core`, `GRR.zeroSection_formula`, `GRR.ClosedImmersionReduce`, `GRR.DeformationGeom`, `GRR.Koszul`, and `GRR.Final`'s unconditional `ℙⁿ` theorems `riemannRochFor_projectiveSpaceOver` / `hirzebruch_riemann_roch_projectiveSpace`).
  - However, because `GRR.Final` and `GRR.Theorem` fail to compile under pinned `v4.34.1` in `StacksCore`/`StacksFrontier`, scheme-level `GRR.Final`, `GRR.Theorem`, and `GRR.ClosedImmersionFormula` remain tagged **`conditionalFrontier`** (uncompiled external `StacksFrontier` dependency debt).
  - By contrast, the **Stacks-free formal/algebraic GRR core** (`GRR.ToddSeries`, `GRR.GradedExp`, `GRR.GradedHom`) and [`ConstructiveGRRClosedImmersionBridge.lean`](../lean/InfoGeometry/Canonical/ConstructiveGRRClosedImmersionBridge.lean) have compiled `.olean`s on disk.

### 7.4 Updated Proved Causal DAG (Post-Verification)

```mermaid
flowchart TD
  %% Newly Verified Sections 14-17 & Souriau Bridge Integration
  S1["S1: SouriauCoadjointOrbitBridge\n(coadjointAction, kksForm, souriauQGT, souriauOnsagerSystem)"]
  N21["N21: ArnoldSDiffFlowErlangenClosure §§14-17\n(sdiffLieSubalgebra, killingLieSubalgebra, beltramiPointDual,\nsdiff_kks_coadjoint_jacobi_closure, ObservablePullbackErlangen)"]
  N22["N22: NoncommutativeOperatorBridge\n(ErlangenGalois, KoopmanGromov, NoncommDerivation,\nstateCentralizer, GrothendieckGroup, krein-odd cancellation)"]
  EJG["ErlangenJaynesGromov\n(OperatorErlangenSystem, EquivariantAlgHom)"]
  WG["WeylGaugeOperatorLift & WeylGaugeGWProjectiveScaleCalibration\n(LiftedSheetAut, determinantCharacter, WeylGWTwoSheetCalibration)"]
  WIR["N23: NoncommutativeOperatorErlangenWiring\n(koopmanOperatorErlangenSystem, beltramiForward_grothendieckEquiv,\nsdiff_equiv_chiDilVolume_fiber, weylGWTwoSheetCalibration_ker_eq_one,\nkrein_odd_functional_eq_zero_on_liftedOperator)"]

  S1 --> N21
  N21 --> WIR
  N22 --> WIR
  EJG --> WIR
  WG --> WIR

  subgraph Algebraic_GRR_Built ["Built Algebraic GRR Core (Stacks-free)"]
    GRR_ALG["GRR.ToddSeries / GradedExp / GradedHom\n+ ConstructiveGRRClosedImmersionBridge"]
  end

  subgraph Conditional_Frontier ["conditionalFrontier — External Stacks v4.34.0-rc2 vs v4.34.1 Mismatch"]
    GRR_FULL["GRR.Final / GRR.Theorem / GRR.ClosedImmersionFormula\n(source-present; blocked in StacksCore/StacksFrontier build)"]
  end

  GRR_ALG --> GRR_FULL
```

### 7.5 Unified Post-Edit Verification Table

| Target / Check | Exact Command | Exit Status | Observed Outcome |
|---|---|---|---|
| Bridge strict Lean | `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenGrothendieckBridge.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings (`769` lines). |
| Closure (§§1–17) strict Lean | `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings (`3549` lines). |
| Wiring strict Lean | `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWiring.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings (`501` lines). |
| Locked Lake build (Bridge + Closure + Wiring) | `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge InfoGeometry.Canonical.NoncommutativeOperatorErlangenWiring` (plus earlier `ArnoldSDiffFlowErlangenClosure`) | `0` | `Build completed successfully` (all `.olean` artifacts written). |
| OpenGauss strict trap screener | `python3 tools/infra/opengauss_screener.py --strict ...` (all 3 Lean files) | `0` | `0 traps detected` across all 3 files. |
| Placeholder & hollow-theorem audits | `python3 tools/quality/placeholder_audit.py --strict` + `detect_hollow_theorems.py --strict` | `0` on Bridge & Wiring (`0` hard findings on Closure) | Bridge & Wiring: `0` findings total (`hard=0, soft=0, advisory=0`); Closure: `0` hard findings, `0` hollow theorems (`2` soft `@[simp]`/`_apply` `rfl` notes in sibling tail). |
| Axiom index (`NoncommutativeOperatorBridge` + `Wiring` + `Closure`) | `python3 tools/infra/axiom_index.py --json ...` | `0` | Bridge: `239` decls (`0✗ 0p 0u`, `4` `Classical.choice` hits); Wiring: `80` decls (`0✗ 0p 0u`); Closure: `499` decls (`0✗ 0p 0u`); `0` nonstandard axiom users across all `818` declarations. |
| Target 2 GRR scheme build | `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock GRR.Final GRR.Theorem` | `1` | Fails inside external `StacksCore`/`StacksFrontier` prerequisites (`759` error lines from `4.34.0-rc2` vs `v4.34.1` Mathlib API drift). |
