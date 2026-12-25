/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge

/-!
# Emergent Collective Geometry for the Nuclear `G/H` Homogeneous Space

Repaired, zero-`sorry` formalization of the Drazin-radical inertia readout and
Poincaré Casimir lift:
1. `DrazinRadicalData`: index-2 Drazin data (`opM`, `opMD`) with derived
   idempotent core projector `coreProj`, radical projector `radProj`, and
   square-zero radical nilpotent `radNilp = opM ∘ radProj`.
2. **Goldstone vs. conjugate Jordan vector isolation**:
   - A Goldstone vector `q ∈ ker(opM)` satisfies `radNilp q = 0`, so its
     self-inertia vanishes (`goldstone_kernel_has_zero_inertia`).
   - A conjugate momentum vector `p ∈ ker(opM²)` with `opM p = invI • q`
     satisfies `radNilp p = invI • q`, yielding nonzero Thouless–Valatin
     inertia `invI * ω(q, p)` (`goldstone_conjugate_inertia_isolation`).
3. Explicit `2 × 2` rational Jordan witness and T16 non-commutativity witness.
4. `poincareCasimir` grounded directly in Pauli soldering and the `p23 = 1`
   Plücker–Klein quadric chart (`TwistorPluckerSolderingChartBridge`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.EmergentCollectiveGeometry

open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open scoped Matrix

/-! ## 1. Index-2 Drazin Radical Data -/

/-- Index-2 Drazin radical data for a linear response operator `opM` on `V`. -/
structure DrazinRadicalData (R V : Type*) [Field R] [AddCommGroup V] [Module R V] where
  opM : V →ₗ[R] V
  opMD : V →ₗ[R] V
  hComm : opM.comp opMD = opMD.comp opM
  hRefl : opMD.comp (opM.comp opMD) = opMD
  hNilp : (opM.comp opM).comp (LinearMap.id - opM.comp opMD) = 0

namespace DrazinRadicalData

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- Idempotent active-core projector `P_core = M ∘ M_D`. -/
def coreProj (D : DrazinRadicalData R V) : V →ₗ[R] V :=
  D.opM.comp D.opMD

/-- Complementary radical projector `Q_rad = I - P_core`. -/
def radProj (D : DrazinRadicalData R V) : V →ₗ[R] V :=
  LinearMap.id - D.coreProj

/-- Nilpotent radical operator `N_rad = M ∘ Q_rad`. -/
def radNilp (D : DrazinRadicalData R V) : V →ₗ[R] V :=
  D.opM.comp D.radProj

/-- The core projector is idempotent: `P_core² = P_core`. -/
theorem core_proj_idem (D : DrazinRadicalData R V) :
    D.coreProj.comp D.coreProj = D.coreProj := by
  dsimp [coreProj]
  rw [LinearMap.comp_assoc, D.hRefl]

/-- The radical nilpotent operator is square-zero: `N_rad² = 0`. -/
theorem rad_nilp_sq_zero (D : DrazinRadicalData R V) :
    D.radNilp.comp D.radNilp = 0 := by
  have hcomm_rad : D.radProj.comp D.opM = D.opM.comp D.radProj := by
    ext v
    have hc : D.opM (D.opMD v) = D.opMD (D.opM v) :=
      congrFun (congrArg DFunLike.coe D.hComm) v
    have hcm : D.opM (D.opMD (D.opM v)) = D.opMD (D.opM (D.opM v)) :=
      congrFun (congrArg DFunLike.coe D.hComm) (D.opM v)
    simp [radProj, coreProj, LinearMap.comp_apply, map_sub, hc, hcm]
  calc D.radNilp.comp D.radNilp
      = (D.opM.comp (D.radProj.comp D.opM)).comp D.radProj := by
          dsimp [radNilp]; simp only [LinearMap.comp_assoc]
    _ = ((D.opM.comp D.opM).comp D.radProj).comp D.radProj := by
          rw [hcomm_rad]; simp only [LinearMap.comp_assoc]
    _ = 0 := by
          have hn : (D.opM.comp D.opM).comp D.radProj = 0 := D.hNilp
          rw [hn, LinearMap.zero_comp]

/-- Any Goldstone vector `q ∈ ker(M)` lies in the kernel of `N_rad`. -/
theorem rad_nilp_apply_of_ker (D : DrazinRadicalData R V) (q : V) (hq : D.opM q = 0) :
    D.radNilp q = 0 := by
  have hcq : D.coreProj q = 0 := by
    have hc : D.opM (D.opMD q) = D.opMD (D.opM q) :=
      congrFun (congrArg DFunLike.coe D.hComm) q
    rw [coreProj, LinearMap.comp_apply, hc, hq, map_zero]
  simp [radNilp, radProj, LinearMap.comp_apply, hcq, hq]

/-- Any vector `p ∈ ker(M²)` has zero core projection: `P_core p = 0`. -/
theorem core_proj_apply_of_sq_ker (D : DrazinRadicalData R V) (p : V)
    (hp : D.opM (D.opM p) = 0) :
    D.coreProj p = 0 := by
  have hidem : D.coreProj (D.coreProj p) = D.coreProj p :=
    congrFun (congrArg DFunLike.coe D.core_proj_idem) p
  have h1 : D.opM (D.opMD (D.opM p)) = D.opMD (D.opM (D.opM p)) :=
    congrFun (congrArg DFunLike.coe D.hComm) (D.opM p)
  have h2 : D.opM (D.opMD p) = D.opMD (D.opM p) :=
    congrFun (congrArg DFunLike.coe D.hComm) p
  have h3 : D.opM (D.opMD (D.opMD (D.opM p))) = D.opMD (D.opM (D.opMD (D.opM p))) :=
    congrFun (congrArg DFunLike.coe D.hComm) (D.opMD (D.opM p))
  calc D.coreProj p
      = D.coreProj (D.coreProj p) := hidem.symm
    _ = D.opM (D.opMD (D.opM (D.opMD p))) := rfl
    _ = D.opM (D.opMD (D.opMD (D.opM p))) := by rw [h2]
    _ = D.opMD (D.opM (D.opMD (D.opM p))) := h3
    _ = D.opMD (D.opMD (D.opM (D.opM p))) := by rw [h1]
    _ = 0 := by rw [hp, map_zero, map_zero]

/-- On any Jordan vector `p ∈ ker(M²)`, `N_rad p = M p`. -/
theorem rad_nilp_apply_of_sq_ker (D : DrazinRadicalData R V) (p : V)
    (hp : D.opM (D.opM p) = 0) :
    D.radNilp p = D.opM p := by
  simp [radNilp, radProj, LinearMap.comp_apply, D.core_proj_apply_of_sq_ker p hp]

end DrazinRadicalData

/-! ## 2. Inertia Bilinear Form & Repaired Goldstone Isolation -/

/-- Thouless–Valatin inertia bilinear form `(u, v) ↦ ω(N_rad u, v)`. -/
def inertiaBilinForm {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (D : DrazinRadicalData R V) (ω : LinearMap.BilinForm R V) : LinearMap.BilinForm R V :=
  ω.compLeft D.radNilp

/-- Unified emergent collective metric combining static stiffness and dynamic inertia. -/
structure EmergentCollectiveMetric (R G V : Type*) [Field R] [LieRing G] [LieAlgebra R G]
    [AddCommGroup V] [Module R V] where
  soldering : V →ₗ[R] G
  symplecticForm : LinearMap.BilinForm R V
  drazin : DrazinRadicalData R V
  stiffnessMetric : V → LinearMap.BilinForm R V

/-- Total metric at basepoint `x`: `G_coll(x) = stiffness(x) + ω(N_rad ·, ·)`. -/
def EmergentCollectiveMetric.totalMetric {R G V : Type*} [Field R]
    [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    (ECM : EmergentCollectiveMetric R G V) (x : V) : LinearMap.BilinForm R V :=
  ECM.stiffnessMetric x + inertiaBilinForm ECM.drazin ECM.symplecticForm

/-- A true Goldstone zero mode `q ∈ ker(M)` gives zero inertia pairing. -/
theorem goldstone_kernel_has_zero_inertia {R V : Type*} [Field R]
    [AddCommGroup V] [Module R V]
    (D : DrazinRadicalData R V) (ω : LinearMap.BilinForm R V) (q v : V)
    (hq : D.opM q = 0) :
    inertiaBilinForm D ω q v = 0 := by
  simp [inertiaBilinForm, LinearMap.BilinForm.compLeft_apply,
    D.rad_nilp_apply_of_ker q hq]

/-- Repaired Goldstone inertia isolation: on the conjugate Jordan vector `p` with
`M p = invI • q` (`q ∈ ker M`), where the stiffness metric vanishes, the total metric
isolates the exact inertia readout `invI * ω(q, p)`. -/
theorem goldstone_conjugate_inertia_isolation {R G V : Type*} [Field R]
    [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    (ECM : EmergentCollectiveMetric R G V) (x q p : V) (invI : R)
    (hq : ECM.drazin.opM q = 0)
    (hp : ECM.drazin.opM p = invI • q)
    (hflat : ECM.stiffnessMetric x p p = 0) :
    ECM.totalMetric x p p = invI * ECM.symplecticForm q p := by
  have hp2 : ECM.drazin.opM (ECM.drazin.opM p) = 0 := by
    rw [hp, map_smul, hq, smul_zero]
  simp [EmergentCollectiveMetric.totalMetric, inertiaBilinForm,
    LinearMap.BilinForm.compLeft_apply, hflat,
    ECM.drazin.rad_nilp_apply_of_sq_ker p hp2, hp]

/-- Unit-normalized canonical pairing (`ω(q, p) = 1`) yields `G_coll(x)(p, p) = invI`. -/
theorem goldstone_conjugate_inertia_unit_pairing {R G V : Type*} [Field R]
    [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    (ECM : EmergentCollectiveMetric R G V) (x q p : V) (invI : R)
    (hq : ECM.drazin.opM q = 0)
    (hp : ECM.drazin.opM p = invI • q)
    (hflat : ECM.stiffnessMetric x p p = 0)
    (hunit : ECM.symplecticForm q p = 1) :
    ECM.totalMetric x p p = invI := by
  rw [goldstone_conjugate_inertia_isolation ECM x q p invI hq hp hflat, hunit, mul_one]

/-! ## 3. Concrete `2 × 2` Jordan Witness & Non-Commutativity Witness -/

/-- Index-2 Jordan block `[[0, invI], [0, 0]]` over `ℚ`. -/
def jordanMat2 (invI : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, invI; 0, 0]

/-- Index-2 Drazin data on `ℚ²` for the purely nilpotent Jordan block `jordanMat2 invI`. -/
def jordanDrazin2 (invI : ℚ) : DrazinRadicalData ℚ (Fin 2 → ℚ) where
  opM := Matrix.mulVecLin (jordanMat2 invI)
  opMD := 0
  hComm := by simp
  hRefl := by simp
  hNilp := by
    apply LinearMap.ext
    intro v
    ext i
    fin_cases i <;>
      simp [jordanMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Standard symplectic form `ω(u, v) = u₀ v₁ - u₁ v₀` on `ℚ²`. -/
def sympForm2 : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun u v => u 0 * v 1 - u 1 * v 0)
    (fun u₁ u₂ v => by
      simp only [Pi.add_apply, add_mul, sub_eq_add_neg, neg_add]
      abel)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, sub_eq_add_neg, mul_add, mul_neg])
    (fun u v₁ v₂ => by
      simp only [Pi.add_apply, mul_add, sub_eq_add_neg, neg_add]
      abel)
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, mul_add, mul_neg, mul_left_comm])

private local instance mat2QLieRing : LieRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  LieRing.ofAssociativeRing

/-- Constructive inhabitant of `EmergentCollectiveMetric` on the `2 × 2` Jordan block. -/
def jordanMetric2 (invI : ℚ) :
    EmergentCollectiveMetric ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) where
  soldering :=
    { toFun := fun v => !![v 0, v 1; 0, 0]
      map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c v => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  symplecticForm := sympForm2
  drazin := jordanDrazin2 invI
  stiffnessMetric := fun _ => 0

/-- Unit constructive inhabitant of `DrazinRadicalData` over `ℚ²`. -/
def jordanDrazin2Unit : DrazinRadicalData ℚ (Fin 2 → ℚ) :=
  jordanDrazin2 1

/-- Unit constructive inhabitant of `EmergentCollectiveMetric` over `ℚ²`. -/
def jordanMetric2Unit :
    EmergentCollectiveMetric ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) :=
  jordanMetric2 1

/-- On the concrete Jordan block over `ℚ`, the conjugate vector `p = ![0, 1]` reads out
exact inertia `invI`, while the Goldstone kernel vector `q = ![1, 0]` reads out `0`. -/
theorem jordan2_conjugate_inertia_exact (invI : ℚ) :
    inertiaBilinForm (jordanDrazin2 invI) sympForm2 ![0, 1] ![0, 1] = invI ∧
      inertiaBilinForm (jordanDrazin2 invI) sympForm2 ![1, 0] ![1, 0] = 0 := by
  constructor <;>
    simp [inertiaBilinForm, LinearMap.BilinForm.compLeft_apply, DrazinRadicalData.radNilp,
      DrazinRadicalData.radProj, DrazinRadicalData.coreProj, jordanDrazin2, jordanMat2,
      sympForm2]

/-- Elementary raising matrix `E₀₁` in `Mat₂(ℚ)`. -/
def mat2QE01 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- Elementary lowering matrix `E₁₀` in `Mat₂(ℚ)`. -/
def mat2QE10 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- Explicit `2 × 2` rational non-commutativity witness: `E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`. -/
theorem mat2q_e01_e10_noncomm : mat2QE01 * mat2QE10 ≠ mat2QE10 * mat2QE01 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [mat2QE01, mat2QE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ## 4. Covariant Poincaré Casimir Readout -/

/-- Covariant Poincaré Casimir `P² = det(σ^μ P_μ)` evaluated via Pauli soldering. -/
def poincareCasimir {V : Type*} (momentumReadout : V → ℂ × ℂ × ℂ × ℂ) (v : V) : ℂ :=
  (InfoGeometry.Quantum.PauliSoldering.solder (momentumReadout v)).det

/-- `poincareCasimir` agrees identically with the `(1, 3)` Minkowski squared norm. -/
theorem poincare_casimir_eq_minkowski_sq {V : Type*}
    (momentumReadout : V → ℂ × ℂ × ℂ × ℂ) (v : V) :
    poincareCasimir momentumReadout v = minkowskiSq4 (momentumReadout v) := by
  rw [poincareCasimir]
  rcases momentumReadout v with ⟨p0, p1, p2, p3⟩
  rw [InfoGeometry.Quantum.PauliSoldering.casimir_as_determinant]
  rfl

/-- `poincareCasimir` equals the `p01` coordinate of the `p23 = 1` Plücker–Klein chart. -/
theorem poincare_casimir_eq_klein_p01 {V : Type*}
    (momentumReadout : V → ℂ × ℂ × ℂ × ℂ) (v : V) :
    poincareCasimir momentumReadout v =
      (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder (momentumReadout v))).p01 := by
  rw [poincareCasimir, InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker_p01]

end InfoGeometry.Nuclear.EmergentCollectiveGeometry
