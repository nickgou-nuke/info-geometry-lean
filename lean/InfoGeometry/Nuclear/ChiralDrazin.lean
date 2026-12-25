/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EmergentCollectiveGeometry

/-!
# Chiral Drazin Splitting for Tilted-Axis Cranked Systems

Formalizes the zero-`sorry` Drazin separation between the invertible elliptic
active core (hosting the chiral doublet gap) and the index-2 nilpotent radical
(hosting the 3-axis rotational Thouless–Valatin inertia tensor):
1. `core_range_op_m_injective`: pure algebraic proof that `opM` is injective on
   `range coreProj` for every `DrazinRadicalData` (no unproved Langer assumption).
2. `ChiralCrankedSystem` & `chiral_inertia_resolution`: separates core
   injectivity, index-2 radical nilpotency (`N_rad² = 0`), vanishing self-inertia
   on the three Goldstone kernel vectors `qX, qY, qZ`, and exact inertia readout
   on the three conjugate Jordan vectors `pX, pY, pZ`.
3. `ellipticCoreDrazin2`: explicit `2 × 2` elliptic core block `[[0, Δ], [-Δ, 0]]`
   (`Δ ≠ 0`) with `coreProj = I` and `radNilp = 0`.
4. `chiralSystemUnit`: constructive 6D inhabitant over `ℚ` (three decoupled
   index-2 rotational Jordan blocks with inverse inertias `1, 2, 3`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.ChiralDrazin

open InfoGeometry.Nuclear.EmergentCollectiveGeometry
open scoped Matrix

/-! ## 1. Pure Algebraic Core Injectivity -/

/-- On the range of the Drazin core projector `P_core`, the response operator `opM`
is strictly injective (`opM v = 0 → v = 0`). -/
theorem core_range_op_m_injective {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (D : DrazinRadicalData R V) (v : V)
    (hv : v ∈ LinearMap.range D.coreProj) (hne : v ≠ 0) :
    D.opM v ≠ 0 := by
  rcases hv with ⟨u, rfl⟩
  intro hzero
  apply hne
  have hidem : D.coreProj (D.coreProj u) = D.coreProj u :=
    congrFun (congrArg DFunLike.coe D.core_proj_idem) u
  have hcomm : D.opM (D.opMD (D.coreProj u)) = D.opMD (D.opM (D.coreProj u)) :=
    congrFun (congrArg DFunLike.coe D.hComm) (D.coreProj u)
  calc D.coreProj u
      = D.coreProj (D.coreProj u) := hidem.symm
    _ = D.opM (D.opMD (D.coreProj u)) := rfl
    _ = D.opMD (D.opM (D.coreProj u)) := hcomm
    _ = D.opMD 0 := by rw [hzero]
    _ = 0 := map_zero D.opMD

/-! ## 2. Chiral Tilted-Axis Cranked System & Inertia Resolution -/

/-- Tilted-axis cranked linear response system with three rotational Goldstone
zero modes `(qX, qY, qZ)` and their conjugate momentum partners `(pX, pY, pZ)`. -/
structure ChiralCrankedSystem (R V : Type*) [Field R] [AddCommGroup V] [Module R V] where
  opMTac : V →ₗ[R] V
  drazin : DrazinRadicalData R V
  hM : drazin.opM = opMTac
  qX : V
  qY : V
  qZ : V
  hqX : opMTac qX = 0
  hqY : opMTac qY = 0
  hqZ : opMTac qZ = 0
  pX : V
  pY : V
  pZ : V
  invIX : R
  invIY : R
  invIZ : R
  hpX : opMTac pX = invIX • qX
  hpY : opMTac pY = invIY • qY
  hpZ : opMTac pZ = invIZ • qZ

/-- Master chiral Drazin splitting theorem:
1. `opMTac` is injective on the active core `range P_core`,
2. the radical nilpotent `N_rad` is strictly index-2 (`N_rad² = 0`),
3. each conjugate Jordan vector `pᵢ` isolates its exact inertia `invIᵢ * ω(qᵢ, pᵢ)`,
4. each rotational Goldstone vector `qᵢ ∈ ker opMTac` has zero self-inertia. -/
theorem chiral_inertia_resolution {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (CS : ChiralCrankedSystem R V) (ω : LinearMap.BilinForm R V) :
    (∀ v ∈ LinearMap.range CS.drazin.coreProj, v ≠ 0 → CS.opMTac v ≠ 0) ∧
      (CS.drazin.radNilp.comp CS.drazin.radNilp = 0) ∧
      (inertiaBilinForm CS.drazin ω CS.pX CS.pX = CS.invIX * ω CS.qX CS.pX ∧
        inertiaBilinForm CS.drazin ω CS.pY CS.pY = CS.invIY * ω CS.qY CS.pY ∧
        inertiaBilinForm CS.drazin ω CS.pZ CS.pZ = CS.invIZ * ω CS.qZ CS.pZ) ∧
      (inertiaBilinForm CS.drazin ω CS.qX CS.qX = 0 ∧
        inertiaBilinForm CS.drazin ω CS.qY CS.qY = 0 ∧
        inertiaBilinForm CS.drazin ω CS.qZ CS.qZ = 0) := by
  have hqX' : CS.drazin.opM CS.qX = 0 := by rw [CS.hM]; exact CS.hqX
  have hqY' : CS.drazin.opM CS.qY = 0 := by rw [CS.hM]; exact CS.hqY
  have hqZ' : CS.drazin.opM CS.qZ = 0 := by rw [CS.hM]; exact CS.hqZ
  have hpX' : CS.drazin.opM CS.pX = CS.invIX • CS.qX := by rw [CS.hM]; exact CS.hpX
  have hpY' : CS.drazin.opM CS.pY = CS.invIY • CS.qY := by rw [CS.hM]; exact CS.hpY
  have hpZ' : CS.drazin.opM CS.pZ = CS.invIZ • CS.qZ := by rw [CS.hM]; exact CS.hpZ
  have hread : ∀ (q p : V) (invI : R),
      CS.drazin.opM q = 0 → CS.drazin.opM p = invI • q →
      inertiaBilinForm CS.drazin ω p p = invI * ω q p := by
    intro q p invI hq hp
    have hp2 : CS.drazin.opM (CS.drazin.opM p) = 0 := by
      rw [hp, map_smul, hq, smul_zero]
    simp [inertiaBilinForm, LinearMap.BilinForm.compLeft_apply,
      CS.drazin.rad_nilp_apply_of_sq_ker p hp2, hp]
  refine ⟨?_, CS.drazin.rad_nilp_sq_zero, ?_, ?_⟩
  · intro v hv hne
    rw [← CS.hM]
    exact core_range_op_m_injective CS.drazin v hv hne
  · exact ⟨hread CS.qX CS.pX CS.invIX hqX' hpX',
      hread CS.qY CS.pY CS.invIY hqY' hpY',
      hread CS.qZ CS.pZ CS.invIZ hqZ' hpZ'⟩
  · exact ⟨goldstone_kernel_has_zero_inertia CS.drazin ω CS.qX CS.qX hqX',
      goldstone_kernel_has_zero_inertia CS.drazin ω CS.qY CS.qY hqY',
      goldstone_kernel_has_zero_inertia CS.drazin ω CS.qZ CS.qZ hqZ'⟩

/-! ## 3. Elliptic Core Block & Constructive 6D Chiral Witness -/

/-- Elliptic `2 × 2` core matrix `[[0, Δ], [-Δ, 0]]` representing a nonzero chiral gap `Δ`. -/
def ellipticCoreMat2 (Δ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, Δ; -Δ, 0]

/-- Explicit inverse `[[0, -Δ⁻¹], [Δ⁻¹, 0]]` of `ellipticCoreMat2 Δ` when `Δ ≠ 0`. -/
def ellipticCoreInvMat2 (Δ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, -Δ⁻¹; Δ⁻¹, 0]

/-- Drazin data for an invertible elliptic core block: `coreProj = I`, `radNilp = 0`. -/
def ellipticCoreDrazin2 (Δ : ℚ) (hΔ : Δ ≠ 0) : DrazinRadicalData ℚ (Fin 2 → ℚ) where
  opM := Matrix.mulVecLin (ellipticCoreMat2 Δ)
  opMD := Matrix.mulVecLin (ellipticCoreInvMat2 Δ)
  hComm := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [ellipticCoreMat2, ellipticCoreInvMat2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hΔ]
  hRefl := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [ellipticCoreMat2, ellipticCoreInvMat2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hΔ] <;>
      field_simp [hΔ]
  hNilp := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [ellipticCoreMat2, ellipticCoreInvMat2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hΔ] <;>
      field_simp [hΔ] <;>
      simp

/-- On an invertible elliptic core block (`Δ ≠ 0`), `coreProj = id` and `radNilp = 0`. -/
theorem elliptic_core_full_rank (Δ : ℚ) (hΔ : Δ ≠ 0) :
    (ellipticCoreDrazin2 Δ hΔ).coreProj = LinearMap.id ∧
      (ellipticCoreDrazin2 Δ hΔ).radNilp = 0 := by
  have hcore : (ellipticCoreDrazin2 Δ hΔ).coreProj = LinearMap.id := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [DrazinRadicalData.coreProj, ellipticCoreDrazin2, ellipticCoreMat2,
        ellipticCoreInvMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hΔ]
  refine ⟨hcore, ?_⟩
  simp [DrazinRadicalData.radNilp, DrazinRadicalData.radProj, hcore]

/-- Decoupled `6 × 6` rational 3-axis rotational Jordan matrix with inverse inertias `1, 2, 3`. -/
def chiralRotMat6 : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j =>
    match i, j with
    | 0, 1 => 1
    | 2, 3 => 2
    | 4, 5 => 3
    | _, _ => 0

/-- Constructive 6D `DrazinRadicalData` for `chiralRotMat6`. -/
def chiralRotDrazin6 : DrazinRadicalData ℚ (Fin 6 → ℚ) where
  opM := Matrix.mulVecLin chiralRotMat6
  opMD := 0
  hComm := by simp
  hRefl := by simp
  hNilp := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Constructive inhabitant of `ChiralCrankedSystem ℚ (Fin 6 → ℚ)` with three
independent rotational Jordan pairs `(e₀, e₁), (e₂, e₃), (e₄, e₅)`. -/
def chiralSystemUnit : ChiralCrankedSystem ℚ (Fin 6 → ℚ) where
  opMTac := Matrix.mulVecLin chiralRotMat6
  drazin := chiralRotDrazin6
  hM := rfl
  qX := Pi.single 0 1
  qY := Pi.single 2 1
  qZ := Pi.single 4 1
  hqX := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  hqY := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  hqZ := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  pX := Pi.single 1 1
  pY := Pi.single 3 1
  pZ := Pi.single 5 1
  invIX := 1
  invIY := 2
  invIZ := 3
  hpX := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  hpY := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  hpZ := by ext i; fin_cases i <;> simp [chiralRotMat6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Elementary `6 × 6` raising matrix `E₀₁` over `ℚ`. -/
def mat6QE01 : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Elementary `6 × 6` lowering matrix `E₁₀` over `ℚ`. -/
def mat6QE10 : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Explicit `6 × 6` rational non-commutativity witness: `E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`. -/
theorem mat6q_e01_e10_noncomm : mat6QE01 * mat6QE10 ≠ mat6QE10 * mat6QE01 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [mat6QE01, mat6QE10, Matrix.mul_apply] at h00

end InfoGeometry.Nuclear.ChiralDrazin
