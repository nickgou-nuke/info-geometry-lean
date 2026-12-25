/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
import InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
import InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution
import InfoGeometry.Nuclear.EmergentCollectiveGeometry
import InfoGeometry.Nuclear.ChiralDrazin
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

/-!
# Mostafazadeh–Krein Bridge on the Langer–Drazin Core

Unifies the real matrix algebra (`MostafazadehBogoliubovCoreMetric`), complex
Langer–Krein definitizable theory (`LangerDefinitizableKreinBridge`), coupled
Newton–Schulz core whitening (`CoupledCoreWhiteningAndSpinorEvolution`),
index-2 Drazin collective geometry (`EmergentCollectiveGeometry`, `ChiralDrazin`),
and radical symplectic pairing (`GradedKillingRadicalPairing`).

Key results:
1. `MostafazadehCoreDrazinBridge`: complex `M = η * (Rᴴ * R)` with index-2
   Drazin core projector `P_core = M * M_D`, complementary radical projector
   `Q_rad = 1 - P_core`, radical nilpotent `N_rad = M * Q_rad` (`N_rad² = 0`),
   coupled Newton–Schulz whitening invariance/decoupling on `P_core`,
   Nevanlinna involution `C = M_core * B_D_sqrt` (`C² = P_core`, `C * Q_rad = 0`,
   `Q_rad * C = 0`), positive core metric `η_+ = η * C = H_core * B_D_sqrt = Tᴴ * H_core * T`
   (`η_+ᴴ = η_+`, `η_+ * Q_rad = 0`, `Q_radᴴ * η_+ = 0`, `η_+ * M_core = M_coreᴴ * η_+`),
   strict positivity on `im P_core`, and exact Hilbert-space similarity `W * M_core * W_D`.
2. `radical_souriau_decoupling`: lifts `M` and `M_D` to `DrazinRadicalData ℂ (Fin n → ℂ)`
   and bridges `ChiralDrazin.core_range_op_m_injective`,
   `langer_goldstone_jordan_is_krein_null`, `langer_index_le_two_of_psd`,
   and `symplectic_radical_conjugate_pairing`, strictly decoupled from `η_+` and `C`.
3. `mostafazadeh_core_witness_4x4`: concrete `4 × 4` witness with `[η, H] ≠ 0`,
   oblique `P_core` (`P_coreᴴ ≠ P_core`), `Q_rad ≠ 0`, `N_rad ≠ 0`, `N_rad² = 0`,
   and bare-`H_core` failure (`M_core² ≠ P_core`, `H_core` non-invertible), plus
   Trap T16 non-commutativity witnesses and `#print axioms` checks.
-/

namespace InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge

open scoped Matrix
open InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
open InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
open InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution
open InfoGeometry.Nuclear.EmergentCollectiveGeometry
open InfoGeometry.Nuclear.ChiralDrazin
open InfoGeometry.PureMath.GradedKillingRadicalPairing

/-! ### 1. Trap T16 Non-Commutativity Witnesses -/

/-- Explicit `4 × 4` complex non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem mat4_complex_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Explicit `4 × 4` rational non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℚ`. -/
def mat4QE01 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def mat4QE10 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem mat4_rat_noncomm : mat4QE01 * mat4QE10 ≠ mat4QE10 * mat4QE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) h
  simp [mat4QE01, mat4QE10, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Re-exported real non-commutativity witness from `MostafazadehBogoliubovCoreMetric`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨superQ1Mat, superQ2Mat, mat4_real_noncomm⟩

/-! ### 2. Unified Mostafazadeh–Krein–Langer–Drazin Core Bridge -/

/-- Unified bridge tying a Krein-self-adjoint QRPA operator `M = η * (Rᴴ * R)` to
its index-2 Drazin core/radical decomposition, coupled Newton–Schulz inverse square root,
Nevanlinna involution `C`, positive core metric `η_+`, and Hilbert-space similarity `W`. -/
structure MostafazadehCoreDrazinBridge (n : ℕ) where
  η : Matrix (Fin n) (Fin n) ℂ
  R : Matrix (Fin n) (Fin n) ℂ
  M_D : Matrix (Fin n) (Fin n) ℂ
  B_D_sqrt : Matrix (Fin n) (Fin n) ℂ
  T : Matrix (Fin n) (Fin n) ℂ
  W : Matrix (Fin n) (Fin n) ℂ
  W_D : Matrix (Fin n) (Fin n) ℂ
  hη_herm : ηᴴ = η
  hη_sq : η * η = 1
  hM_comm : (η * (Rᴴ * R)) * M_D = M_D * (η * (Rᴴ * R))
  hM_refl : M_D * (η * (Rᴴ * R)) * M_D = M_D
  hM_nilp : ((η * (Rᴴ * R)) * (η * (Rᴴ * R))) * (1 - (η * (Rᴴ * R)) * M_D) = 0
  hηPc : η * ((η * (Rᴴ * R)) * M_D) = ((η * (Rᴴ * R)) * M_D)ᴴ * η
  hT2 : T * T = B_D_sqrt
  hS2 : B_D_sqrt * B_D_sqrt = M_D * M_D
  hTPc : T * ((η * (Rᴴ * R)) * M_D) = T
  hPcT : ((η * (Rᴴ * R)) * M_D) * T = T
  hTM : T * (((η * (Rᴴ * R)) * M_D) * (η * (Rᴴ * R))) =
    (((η * (Rᴴ * R)) * M_D) * (η * (Rᴴ * R))) * T
  hηT : η * T = Tᴴ * η
  hW_eta : η * ((((η * (Rᴴ * R)) * M_D) * (η * (Rᴴ * R))) * B_D_sqrt) = Wᴴ * W
  hW_gen : W * W_D * W = W
  hWWd_herm : (W * W_D)ᴴ = W * W_D
  hM_WdW : (((η * (Rᴴ * R)) * M_D) * (η * (Rᴴ * R))) * (W_D * W) =
    (((η * (Rᴴ * R)) * M_D) * (η * (Rᴴ * R)))

namespace MostafazadehCoreDrazinBridge

variable {n : ℕ} (B : MostafazadehCoreDrazinBridge n)

def matH : Matrix (Fin n) (Fin n) ℂ := B.Rᴴ * B.R

def matM : Matrix (Fin n) (Fin n) ℂ := B.η * B.matH

def pCore : Matrix (Fin n) (Fin n) ℂ := B.matM * B.M_D

def qRad : Matrix (Fin n) (Fin n) ℂ := 1 - B.pCore

def mCore : Matrix (Fin n) (Fin n) ℂ := B.pCore * B.matM

def nRad : Matrix (Fin n) (Fin n) ℂ := B.matM * B.qRad

def bCore : Matrix (Fin n) (Fin n) ℂ := B.mCore * B.mCore

def bD : Matrix (Fin n) (Fin n) ℂ := B.M_D * B.M_D

def hCore : Matrix (Fin n) (Fin n) ℂ := B.η * B.mCore

def opC : Matrix (Fin n) (Fin n) ℂ := B.mCore * B.B_D_sqrt

def etaPlus : Matrix (Fin n) (Fin n) ℂ := B.η * B.opC

private lemma p_core_mul_t : B.pCore * B.T = B.T := B.hPcT
private lemma t_mul_p_core : B.T * B.pCore = B.T := B.hTPc
private lemma t_mul_m_core : B.T * B.mCore = B.mCore * B.T := B.hTM
private lemma eta_mul_op_c : B.η * (B.mCore * B.B_D_sqrt) = B.Wᴴ * B.W := B.hW_eta
private lemma m_core_mul_wd_w : B.mCore * (B.W_D * B.W) = B.mCore := B.hM_WdW

/-- Lift `B` to `EmergentCollectiveGeometry.DrazinRadicalData ℂ (Fin n → ℂ)`. -/
def toDrazinRadicalData : DrazinRadicalData ℂ (Fin n → ℂ) where
  opM := Matrix.mulVecLin B.matM
  opMD := Matrix.mulVecLin B.M_D
  hComm := LinearMap.ext fun v => by
    change B.matM *ᵥ (B.M_D *ᵥ v) = B.M_D *ᵥ (B.matM *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hc : B.matM * B.M_D = B.M_D * B.matM := B.hM_comm
    rw [hc]
  hRefl := LinearMap.ext fun v => by
    change B.M_D *ᵥ (B.matM *ᵥ (B.M_D *ᵥ v)) = B.M_D *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hr : B.M_D * B.matM * B.M_D = B.M_D := B.hM_refl
    rw [hr]
  hNilp := LinearMap.ext fun v => by
    change B.matM *ᵥ (B.matM *ᵥ (v - B.matM *ᵥ (B.M_D *ᵥ v))) = 0
    have hsub : v - B.matM *ᵥ (B.M_D *ᵥ v) = (1 - B.matM * B.M_D) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [hsub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hnil : (B.matM * B.matM) * (1 - B.matM * B.M_D) = 0 := B.hM_nilp
    rw [hnil, Matrix.zero_mulVec]

lemma p_core_idem : B.pCore * B.pCore = B.pCore := by
  dsimp [pCore, matM, matH]
  calc ((B.η * (B.Rᴴ * B.R)) * B.M_D) * ((B.η * (B.Rᴴ * B.R)) * B.M_D)
      = (B.η * (B.Rᴴ * B.R)) * (B.M_D * (B.η * (B.Rᴴ * B.R)) * B.M_D) := by noncomm_ring
    _ = (B.η * (B.Rᴴ * B.R)) * B.M_D := by rw [B.hM_refl]

lemma m_comm_p_core : B.matM * B.pCore = B.pCore * B.matM := by
  dsimp [pCore, matM, matH]
  calc (B.η * (B.Rᴴ * B.R)) * ((B.η * (B.Rᴴ * B.R)) * B.M_D)
      = (B.η * (B.Rᴴ * B.R)) * (B.M_D * (B.η * (B.Rᴴ * B.R))) := by rw [B.hM_comm]
    _ = ((B.η * (B.Rᴴ * B.R)) * B.M_D) * (B.η * (B.Rᴴ * B.R)) := by noncomm_ring

lemma m_core_mul_m_d : B.mCore * B.M_D = B.pCore := by
  dsimp [mCore, pCore, matM, matH]
  calc ((B.η * (B.Rᴴ * B.R)) * B.M_D) * (B.η * (B.Rᴴ * B.R)) * B.M_D
      = (B.η * (B.Rᴴ * B.R)) * (B.M_D * (B.η * (B.Rᴴ * B.R)) * B.M_D) := by noncomm_ring
    _ = (B.η * (B.Rᴴ * B.R)) * B.M_D := by rw [B.hM_refl]

lemma m_core_mul_p_core : B.mCore * B.pCore = B.mCore := by
  dsimp [mCore]
  calc (B.pCore * B.matM) * B.pCore = B.pCore * (B.matM * B.pCore) := by noncomm_ring
    _ = B.pCore * (B.pCore * B.matM) := by rw [B.m_comm_p_core]
    _ = (B.pCore * B.pCore) * B.matM := by noncomm_ring
    _ = B.pCore * B.matM := by rw [B.p_core_idem]

lemma b_core_mul_b_d : B.bCore * B.bD = B.pCore := by
  dsimp [bCore, bD]
  calc (B.mCore * B.mCore) * (B.M_D * B.M_D)
      = B.mCore * (B.mCore * B.M_D) * B.M_D := by noncomm_ring
    _ = B.mCore * B.pCore * B.M_D := by rw [B.m_core_mul_m_d]
    _ = B.mCore * B.M_D := by rw [B.m_core_mul_p_core]
    _ = B.pCore := B.m_core_mul_m_d

lemma n_rad_sq_zero : B.nRad * B.nRad = 0 := by
  dsimp [nRad, qRad, pCore, matM, matH]
  have hcomm_rad : (1 - B.η * (B.Rᴴ * B.R) * B.M_D) * (B.η * (B.Rᴴ * B.R)) =
      (B.η * (B.Rᴴ * B.R)) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D) := by
    calc (1 - B.η * (B.Rᴴ * B.R) * B.M_D) * (B.η * (B.Rᴴ * B.R))
        = (B.η * (B.Rᴴ * B.R)) - (B.η * (B.Rᴴ * B.R)) * (B.M_D * (B.η * (B.Rᴴ * B.R))) := by
            noncomm_ring
      _ = (B.η * (B.Rᴴ * B.R)) - (B.η * (B.Rᴴ * B.R)) * ((B.η * (B.Rᴴ * B.R)) * B.M_D) := by
            rw [← B.hM_comm]
      _ = (B.η * (B.Rᴴ * B.R)) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D) := by noncomm_ring
  calc (B.η * (B.Rᴴ * B.R) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D)) *
        (B.η * (B.Rᴴ * B.R) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D))
      = (B.η * (B.Rᴴ * B.R)) * ((1 - B.η * (B.Rᴴ * B.R) * B.M_D) * (B.η * (B.Rᴴ * B.R))) *
          (1 - B.η * (B.Rᴴ * B.R) * B.M_D) := by noncomm_ring
    _ = (B.η * (B.Rᴴ * B.R)) * ((B.η * (B.Rᴴ * B.R)) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D)) *
          (1 - B.η * (B.Rᴴ * B.R) * B.M_D) := by rw [hcomm_rad]
    _ = ((B.η * (B.Rᴴ * B.R)) * (B.η * (B.Rᴴ * B.R)) * (1 - B.η * (B.Rᴴ * B.R) * B.M_D)) *
          (1 - B.η * (B.Rᴴ * B.R) * B.M_D) := by noncomm_ring
    _ = 0 := by rw [B.hM_nilp, Matrix.zero_mul]

lemma h_core_eq_sandwich :
    B.hCore = B.pCoreᴴ * B.matH * B.pCore ∧
    B.hCore = B.pCoreᴴ * B.matH ∧
    B.hCore = B.matH * B.pCore ∧
    B.hCoreᴴ = B.hCore := by
  have h1 : B.hCore = B.pCoreᴴ * B.matH := by
    dsimp [hCore, mCore, pCore, matM, matH]
    calc B.η * (B.η * (B.Rᴴ * B.R) * B.M_D * (B.η * (B.Rᴴ * B.R)))
        = (B.η * (B.η * (B.Rᴴ * B.R) * B.M_D)) * (B.η * (B.Rᴴ * B.R)) := by noncomm_ring
      _ = (B.η * (B.Rᴴ * B.R) * B.M_D)ᴴ * B.η * (B.η * (B.Rᴴ * B.R)) := by rw [B.hηPc]
      _ = (B.η * (B.Rᴴ * B.R) * B.M_D)ᴴ * (B.η * B.η) * (B.Rᴴ * B.R) := by noncomm_ring
      _ = (B.η * (B.Rᴴ * B.R) * B.M_D)ᴴ * (B.Rᴴ * B.R) := by rw [B.hη_sq, Matrix.mul_one]
  have h2 : B.hCore = B.matH * B.pCore := by
    dsimp [hCore, mCore]
    calc B.η * (B.pCore * B.matM) = B.η * (B.matM * B.pCore) := by rw [B.m_comm_p_core]
      _ = (B.η * B.η) * B.matH * B.pCore := by dsimp [matM]; noncomm_ring
      _ = B.matH * B.pCore := by rw [B.hη_sq, Matrix.one_mul]
  have h3 : B.hCore = B.pCoreᴴ * B.matH * B.pCore := by
    calc B.hCore = B.hCore * B.pCore := by rw [h2, Matrix.mul_assoc, B.p_core_idem]
      _ = B.pCoreᴴ * B.matH * B.pCore := by rw [h1]
  have hH_herm : B.matHᴴ = B.matH := by
    dsimp [matH]; simp
  have h4 : B.hCoreᴴ = B.hCore := by
    calc B.hCoreᴴ = (B.matH * B.pCore)ᴴ := by rw [h2]
      _ = B.pCoreᴴ * B.matHᴴ := Matrix.conjTranspose_mul _ _
      _ = B.pCoreᴴ * B.matH := by rw [hH_herm]
      _ = B.hCore := h1.symm
  exact ⟨h3, h1, h2, h4⟩

/-- Coupled Newton–Schulz whitening sequence initialized at `(bCore, B_D_sqrt)`
remains strictly inside `P_core * M_n(ℂ) * P_core`, annihilates `Q_rad`,
and satisfies exact cubic error contraction on `im P_core`. -/
theorem coupled_whiten_core_and_kernel_decoupling (m : ℕ) :
    let s := whitenSeq B.pCore B.bCore B.B_D_sqrt m
    B.pCore * s.Y = s.Y ∧ s.Y * B.pCore = s.Y ∧
    B.pCore * s.Z = s.Z ∧ s.Z * B.pCore = s.Z ∧
    s.Y * B.qRad = 0 ∧ B.qRad * s.Y = 0 ∧
    s.Z * B.qRad = 0 ∧ B.qRad * s.Z = 0 ∧
    B.pCore - whitenStepZ B.pCore s.Y s.Z * whitenStepY B.pCore s.Y s.Z =
      (1 / 4 : ℝ) • ((B.pCore - s.Z * s.Y) ^ 2 * ((3 : ℝ) • B.pCore + (B.pCore - s.Z * s.Y))) := by
  have hPb : B.pCore * B.bCore = B.bCore := by
    dsimp [bCore, mCore]
    calc B.pCore * (B.pCore * B.matM * (B.pCore * B.matM))
        = (B.pCore * B.pCore) * B.matM * (B.pCore * B.matM) := by noncomm_ring
      _ = B.pCore * B.matM * (B.pCore * B.matM) := by rw [B.p_core_idem]
  have hbP : B.bCore * B.pCore = B.bCore := by
    dsimp [bCore]
    rw [Matrix.mul_assoc, B.m_core_mul_p_core]
  have hPS : B.pCore * B.B_D_sqrt = B.B_D_sqrt := by
    calc B.pCore * B.B_D_sqrt = B.pCore * (B.T * B.T) := by rw [B.hT2]
      _ = (B.pCore * B.T) * B.T := (Matrix.mul_assoc _ _ _).symm
      _ = B.T * B.T := by rw [B.p_core_mul_t]
      _ = B.B_D_sqrt := B.hT2
  have hSP : B.B_D_sqrt * B.pCore = B.B_D_sqrt := by
    calc B.B_D_sqrt * B.pCore = (B.T * B.T) * B.pCore := by rw [B.hT2]
      _ = B.T * (B.T * B.pCore) := Matrix.mul_assoc _ _ _
      _ = B.T * B.T := by rw [B.t_mul_p_core]
      _ = B.B_D_sqrt := B.hT2
  have hinv := coupledWhiten_core_invariant B.pCore B.bCore B.B_D_sqrt
    B.p_core_idem hPb hbP hPS hSP m
  have hann := coupledWhiten_annihilates_kernel B.pCore B.bCore B.B_D_sqrt
    B.p_core_idem hPb hbP hPS hSP m
  have hcub := coupledWhiten_cubic_error B.pCore (whitenSeq B.pCore B.bCore B.B_D_sqrt m).Y
    (whitenSeq B.pCore B.bCore B.B_D_sqrt m).Z B.p_core_idem hinv.2.1 hinv.2.2.1
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
    hann.1, hann.2.1, hann.2.2.1, hann.2.2.2, hcub⟩

/-- Master complex Mostafazadeh–Krein core involution, metric decoupling,
and pseudo-Hermiticity on `im P_core` (without assuming `B_D_sqrtᴴ = B_D_sqrt`). -/
theorem mostafazadeh_core_c_involution_and_decoupling :
    B.opC * B.opC = B.pCore ∧
    B.opC * B.qRad = 0 ∧
    B.qRad * B.opC = 0 ∧
    B.etaPlus = B.hCore * B.B_D_sqrt ∧
    B.etaPlus = B.η * B.opC ∧
    B.etaPlus = B.Tᴴ * B.hCore * B.T ∧
    B.etaPlusᴴ = B.etaPlus ∧
    B.etaPlus * B.qRad = 0 ∧
    B.qRadᴴ * B.etaPlus = 0 ∧
    B.etaPlus * B.mCore = B.mCoreᴴ * B.etaPlus := by
  have hSMc : B.B_D_sqrt * B.mCore = B.mCore * B.B_D_sqrt := by
    calc B.B_D_sqrt * B.mCore = (B.T * B.T) * B.mCore := by rw [B.hT2]
      _ = B.T * (B.T * B.mCore) := Matrix.mul_assoc _ _ _
      _ = B.T * (B.mCore * B.T) := by rw [B.t_mul_m_core]
      _ = (B.T * B.mCore) * B.T := (Matrix.mul_assoc _ _ _).symm
      _ = (B.mCore * B.T) * B.T := by rw [B.t_mul_m_core]
      _ = B.mCore * (B.T * B.T) := Matrix.mul_assoc _ _ _
      _ = B.mCore * B.B_D_sqrt := by rw [B.hT2]
  have hSPc : B.B_D_sqrt * B.pCore = B.B_D_sqrt := by
    calc B.B_D_sqrt * B.pCore = (B.T * B.T) * B.pCore := by rw [B.hT2]
      _ = B.T * (B.T * B.pCore) := Matrix.mul_assoc _ _ _
      _ = B.T * B.T := by rw [B.t_mul_p_core]
      _ = B.B_D_sqrt := B.hT2
  have hC2 : B.opC * B.opC = B.pCore := by
    refine mostafazadeh_C_involution B.pCore B.mCore B.B_D_sqrt hSMc.symm ?_
    calc B.mCore * B.mCore * (B.B_D_sqrt * B.B_D_sqrt)
        = B.bCore * B.bD := by rw [B.hS2]; rfl
      _ = B.pCore := B.b_core_mul_b_d
  have hCQ : B.opC * B.qRad = 0 := by
    dsimp [opC, qRad]
    calc (B.mCore * B.B_D_sqrt) * (1 - B.pCore)
        = B.mCore * (B.B_D_sqrt - B.B_D_sqrt * B.pCore) := by noncomm_ring
      _ = B.mCore * (B.B_D_sqrt - B.B_D_sqrt) := by rw [hSPc]
      _ = 0 := by simp
  have hQC : B.qRad * B.opC = 0 := by
    dsimp [opC, qRad, mCore]
    calc (1 - B.pCore) * (B.pCore * B.matM * B.B_D_sqrt)
        = (B.pCore - B.pCore * B.pCore) * B.matM * B.B_D_sqrt := by noncomm_ring
      _ = (B.pCore - B.pCore) * B.matM * B.B_D_sqrt := by rw [B.p_core_idem]
      _ = 0 := by simp
  have heta_HS : B.etaPlus = B.hCore * B.B_D_sqrt := by
    dsimp [etaPlus, opC, hCore]
    noncomm_ring
  have heta_THT : B.etaPlus = B.Tᴴ * B.hCore * B.T := by
    rw [heta_HS]
    calc B.hCore * B.B_D_sqrt = B.hCore * (B.T * B.T) := by rw [B.hT2]
      _ = (B.η * B.mCore) * B.T * B.T := by dsimp [hCore]; noncomm_ring
      _ = B.η * (B.mCore * B.T) * B.T := by noncomm_ring
      _ = B.η * (B.T * B.mCore) * B.T := by rw [← B.t_mul_m_core]
      _ = (B.η * B.T) * B.mCore * B.T := by noncomm_ring
      _ = (B.Tᴴ * B.η) * B.mCore * B.T := by rw [B.hηT]
      _ = B.Tᴴ * B.hCore * B.T := by dsimp [hCore]; noncomm_ring
  have hH_herm := B.h_core_eq_sandwich.2.2.2
  have heta_herm : B.etaPlusᴴ = B.etaPlus := by
    rw [heta_THT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH_herm]
    noncomm_ring
  have heta_Q : B.etaPlus * B.qRad = 0 := by
    dsimp [etaPlus]
    rw [Matrix.mul_assoc, hCQ, Matrix.mul_zero]
  have hQh_eta : B.qRadᴴ * B.etaPlus = 0 := by
    calc B.qRadᴴ * B.etaPlus
        = B.qRadᴴ * B.etaPlusᴴ := by rw [heta_herm]
      _ = (B.etaPlus * B.qRad)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [heta_Q]
      _ = 0 := Matrix.conjTranspose_zero
  have hMc_adj : B.mCoreᴴ = B.hCore * B.η := by
    have hηMc : B.η * B.hCore = B.mCore := by
      dsimp [hCore]
      calc B.η * (B.η * B.mCore) = (B.η * B.η) * B.mCore := by noncomm_ring
        _ = 1 * B.mCore := by rw [B.hη_sq]
        _ = B.mCore := Matrix.one_mul _
    calc B.mCoreᴴ = (B.η * B.hCore)ᴴ := by rw [hηMc]
      _ = B.hCoreᴴ * B.ηᴴ := Matrix.conjTranspose_mul _ _
      _ = B.hCore * B.η := by rw [hH_herm, B.hη_herm]
  have heta_inter : B.etaPlus * B.mCore = B.mCoreᴴ * B.etaPlus := by
    rw [heta_HS, hMc_adj]
    calc (B.hCore * B.B_D_sqrt) * B.mCore = B.hCore * (B.B_D_sqrt * B.mCore) := by noncomm_ring
      _ = B.hCore * (B.mCore * B.B_D_sqrt) := by rw [hSMc]
      _ = B.hCore * ((B.η * B.η) * (B.mCore * B.B_D_sqrt)) := by rw [B.hη_sq, Matrix.one_mul]
      _ = (B.hCore * B.η) * (B.η * (B.mCore * B.B_D_sqrt)) := by noncomm_ring
      _ = (B.hCore * B.η) * B.etaPlus := rfl
      _ = (B.hCore * B.η) * (B.hCore * B.B_D_sqrt) := by rw [heta_HS]
  exact ⟨hC2, hCQ, hQC, heta_HS, rfl, heta_THT, heta_herm, heta_Q, hQh_eta, heta_inter⟩

/-- Exact Hilbert-space similarity `W * M_core * W_D` is Hermitian and preserves
the core action on `W *ᵥ v`. -/
theorem mostafazadeh_hilbert_similarity :
    (B.W * B.mCore * B.W_D)ᴴ = B.W * B.mCore * B.W_D ∧
    (∀ v : Fin n → ℂ, (B.W * B.mCore * B.W_D) *ᵥ (B.W *ᵥ v) = B.W *ᵥ (B.mCore *ᵥ v)) := by
  have hdec := B.mostafazadeh_core_c_involution_and_decoupling
  have heta_herm := hdec.2.2.2.2.2.2.1
  have heta_inter := hdec.2.2.2.2.2.2.2.2.2
  have hWh_WWd : B.Wᴴ * (B.W * B.W_D) = B.Wᴴ := by
    have htr := congrArg Matrix.conjTranspose B.hW_gen
    rw [Matrix.conjTranspose_mul, B.hWWd_herm] at htr
    exact htr
  have heta_Wd : B.etaPlus * B.W_D = B.Wᴴ := by
    dsimp [etaPlus, opC]
    rw [B.eta_mul_op_c, Matrix.mul_assoc, hWh_WWd]
  have hWdh_eta : B.W_Dᴴ * B.etaPlus = B.W := by
    calc B.W_Dᴴ * B.etaPlus
        = B.W_Dᴴ * B.etaPlusᴴ := by rw [heta_herm]
      _ = (B.etaPlus * B.W_D)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = B.Wᴴᴴ := by rw [heta_Wd]
      _ = B.W := Matrix.conjTranspose_conjTranspose B.W
  have hsim_herm : (B.W * B.mCore * B.W_D)ᴴ = B.W * B.mCore * B.W_D := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
    calc B.W_Dᴴ * B.mCoreᴴ * B.Wᴴ
        = B.W_Dᴴ * B.mCoreᴴ * (B.etaPlus * B.W_D) := by rw [← heta_Wd]
      _ = B.W_Dᴴ * (B.mCoreᴴ * B.etaPlus) * B.W_D := by noncomm_ring
      _ = B.W_Dᴴ * (B.etaPlus * B.mCore) * B.W_D := by rw [← heta_inter]
      _ = (B.W_Dᴴ * B.etaPlus) * B.mCore * B.W_D := by noncomm_ring
      _ = B.W * B.mCore * B.W_D := by rw [hWdh_eta]
  have hsim_act : ∀ v : Fin n → ℂ,
      (B.W * B.mCore * B.W_D) *ᵥ (B.W *ᵥ v) = B.W *ᵥ (B.mCore *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : (B.W * B.mCore * B.W_D) * B.W = B.W * B.mCore := by
      calc (B.W * B.mCore * B.W_D) * B.W
          = B.W * (B.mCore * (B.W_D * B.W)) := by noncomm_ring
        _ = B.W * B.mCore := by rw [B.m_core_mul_wd_w]
    rw [hmat]
  exact ⟨hsim_herm, hsim_act⟩

private lemma complex_norm_sq_re_nonneg {m : ℕ} (v : Fin m → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  unfold dotProduct
  change 0 ≤ (Complex.reAddGroupHom (∑ i : Fin m, star (v i) * v i))
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (star (v i) * v i).re
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

private lemma complex_norm_sq_re_eq_zero_iff {m : ℕ} (v : Fin m → ℂ) :
    (star v ⬝ᵥ v).re = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold dotProduct at h
    change (Complex.reAddGroupHom (∑ i : Fin m, star (v i) * v i)) = 0 at h
    rw [map_sum] at h
    have hnonneg : ∀ i ∈ Finset.univ,
        0 ≤ (Complex.reAddGroupHom (star (v i) * v i)) := by
      intro i _
      change 0 ≤ (star (v i) * v i).re
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h
    ext i
    have hi := h i (Finset.mem_univ i)
    change (star (v i) * v i).re = 0 at hi
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hi
    have hre : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hre him
  · intro h
    subst h
    simp

private lemma semigroup_comm_pow4 {R : Type*} [Semigroup R] (b t : R) (h : t * b = b * t) :
    b * ((t * t) * (t * t)) = ((t * t * t) * b) * t := by
  calc b * ((t * t) * (t * t))
      = (((b * t) * t) * t) * t := by simp only [mul_assoc]
    _ = (((t * b) * t) * t) * t := by rw [← h]
    _ = ((t * (b * t)) * t) * t := by simp only [mul_assoc]
    _ = ((t * (t * b)) * t) * t := by rw [← h]
    _ = (((t * t) * (b * t))) * t := by simp only [mul_assoc]
    _ = (((t * t) * (t * b))) * t := by rw [← h]
    _ = ((t * t * t) * b) * t := by simp only [mul_assoc]

/-- Strict positive-definiteness of `η_+` on `im P_core`. -/
theorem eta_plus_core_strict_pos :
    ∀ v : Fin n → ℂ, B.pCore *ᵥ v = v → v ≠ 0 →
      0 < (star v ⬝ᵥ (B.etaPlus *ᵥ v)).re := by
  intro v hv_core hv_ne
  let u : Fin n → ℂ := B.T *ᵥ v
  have hPu : B.pCore *ᵥ u = u := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, B.p_core_mul_t]
  have heta_THT := B.mostafazadeh_core_c_involution_and_decoupling.2.2.2.2.2.1
  have hH_PcH := B.h_core_eq_sandwich.2.1
  have hquad : star v ⬝ᵥ (B.etaPlus *ᵥ v) = star (B.R *ᵥ u) ⬝ᵥ (B.R *ᵥ u) := by
    rw [heta_THT]
    calc star v ⬝ᵥ ((B.Tᴴ * B.hCore * B.T) *ᵥ v)
        = star v ⬝ᵥ (B.Tᴴ *ᵥ (B.hCore *ᵥ (B.T *ᵥ v))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (star v ᵥ* B.Tᴴ) ⬝ᵥ (B.hCore *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ (B.hCore *ᵥ u) := by
            rw [← Matrix.star_mulVec]
      _ = star u ⬝ᵥ ((B.pCoreᴴ * B.matH) *ᵥ u) := by rw [hH_PcH]
      _ = (star u ᵥ* B.pCoreᴴ) ⬝ᵥ (B.matH *ᵥ u) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ ((B.Rᴴ * B.R) *ᵥ u) := by
            rw [← Matrix.star_mulVec, hPu]; rfl
      _ = (star u ᵥ* B.Rᴴ) ⬝ᵥ (B.R *ᵥ u) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = star (B.R *ᵥ u) ⬝ᵥ (B.R *ᵥ u) := by
            rw [← Matrix.star_mulVec]
  rw [hquad]
  have hnonneg : 0 ≤ (star (B.R *ᵥ u) ⬝ᵥ (B.R *ᵥ u)).re := complex_norm_sq_re_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hRu0 : B.R *ᵥ u = 0 := (complex_norm_sq_re_eq_zero_iff _).mp hzero.symm
  have hMc_u : B.mCore *ᵥ u = 0 := by
    dsimp [mCore, matM, matH]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hRu0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hBc_u : B.bCore *ᵥ u = 0 := by
    dsimp [bCore]
    rw [← Matrix.mulVec_mulVec, hMc_u, Matrix.mulVec_zero]
  have hTB : B.T * B.bCore = B.bCore * B.T := by
    dsimp [bCore]
    calc B.T * (B.mCore * B.mCore) = (B.T * B.mCore) * B.mCore := (Matrix.mul_assoc _ _ _).symm
      _ = (B.mCore * B.T) * B.mCore := by rw [B.t_mul_m_core]
      _ = B.mCore * (B.T * B.mCore) := Matrix.mul_assoc _ _ _
      _ = B.mCore * (B.mCore * B.T) := by rw [B.t_mul_m_core]
      _ = (B.mCore * B.mCore) * B.T := (Matrix.mul_assoc _ _ _).symm
  have hv0 : v = 0 := by
    calc v = B.pCore *ᵥ v := hv_core.symm
      _ = (B.bCore * B.bD) *ᵥ v := by rw [B.b_core_mul_b_d]
      _ = (B.bCore * (B.B_D_sqrt * B.B_D_sqrt)) *ᵥ v := by dsimp [bD]; rw [← B.hS2]
      _ = (B.bCore * ((B.T * B.T) * (B.T * B.T))) *ᵥ v := by rw [B.hT2]
      _ = (((B.T * B.T * B.T) * B.bCore) * B.T) *ᵥ v := by
            rw [semigroup_comm_pow4 B.bCore B.T hTB]
      _ = (B.T * B.T * B.T) *ᵥ (B.bCore *ᵥ u) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (B.T * B.T * B.T) *ᵥ 0 := by rw [hBc_u]
      _ = 0 := Matrix.mulVec_zero _
  exact hv_ne hv0

/-- Unified core-injectivity, Langer index-2 bound, Krein-null Goldstone Jordan
isolation, and `Q_rad` Souriau symplectic conjugate pairing strictly decoupled
from `η_+` and `C`. -/
theorem radical_souriau_decoupling
    (ω : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ)
    (ival : ℝ) (hival : ival ≠ 0)
    (q p : Fin n → ℂ)
    (hq : B.matM *ᵥ q = 0)
    (hp : B.matM *ᵥ p = (ival⁻¹ : ℝ) • q)
    (hω : ω q p = 1) :
    let D := B.toDrazinRadicalData
    let N_real : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := D.radNilp.restrictScalars ℝ
    (∀ v ∈ LinearMap.range D.coreProj, v ≠ 0 → D.opM v ≠ 0) ∧
    B.matM *ᵥ (B.matM *ᵥ p) = 0 ∧
    kreinInner B.η q q = 0 ∧
    (∀ v : Fin n → ℂ, B.pCore *ᵥ v = v → B.nRad *ᵥ v = 0) ∧
    N_real (ival • p) = q ∧
    N_real (N_real p) = 0 ∧
    N_real (N_real (ival • p)) = 0 ∧
    ω (N_real p) p = ival⁻¹ ∧
    ω (N_real (ival • p)) (ival • p) = ival ∧
    ω (N_real p) p * ω (N_real (ival • p)) (ival • p) = 1 ∧
    B.etaPlus *ᵥ q = 0 ∧
    B.etaPlus *ᵥ (B.nRad *ᵥ p) = 0 ∧
    B.opC *ᵥ (B.nRad *ᵥ p) = 0 := by
  intro D N_real
  have hM_sa : kreinAdjoint B.η B.matM = B.matM :=
    kreinSelfAdjoint_of_eta_mul_hermitian B.η B.matH B.hη_herm B.hη_sq (by dsimp [matH]; simp)
  have hp_smul_c : B.matM *ᵥ p = ((ival⁻¹ : ℝ) : ℂ) • q := by
    rw [hp]
    ext i
    simp [Complex.real_smul]
  have hM_p_c : B.matM *ᵥ ((ival : ℂ) • p) = q := by
    rw [Matrix.mulVec_smul, hp_smul_c, smul_smul, Complex.ofReal_inv]
    have hne : (ival : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hival
    rw [mul_inv_cancel₀ hne, one_smul]
  have hq_null : kreinInner B.η q q = 0 :=
    langer_goldstone_jordan_is_krein_null B.η B.matM B.hη_sq hM_sa q ((ival : ℂ) • p) hq hM_p_c
  have hp2 : D.opM (D.opM p) = 0 := by
    change B.matM *ᵥ (B.matM *ᵥ p) = 0
    rw [hp_smul_c, Matrix.mulVec_smul, hq, smul_zero]
  have hNq : N_real q = 0 := by
    dsimp [N_real]
    exact D.rad_nilp_apply_of_ker q hq
  have hNp : N_real p = ival⁻¹ • q := by
    dsimp [N_real]
    rw [D.rad_nilp_apply_of_sq_ker p hp2]
    exact hp
  have hN2 : ∀ v : Fin n → ℂ, N_real (N_real v) = 0 := by
    intro v
    dsimp [N_real]
    change (D.radNilp.comp D.radNilp) v = 0
    rw [D.rad_nilp_sq_zero, LinearMap.zero_apply]
  have hsouriau := symplectic_radical_conjugate_pairing ω N_real hN2 ival hival q p hNq hNp hω
  have hcore_nrad : ∀ v : Fin n → ℂ, B.pCore *ᵥ v = v → B.nRad *ᵥ v = 0 := by
    intro v hv
    dsimp [nRad, qRad]
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self, Matrix.mulVec_zero]
  have hq_core : B.pCore *ᵥ q = 0 := by
    have hq2 : D.opM (D.opM q) = 0 := by
      change B.matM *ᵥ (B.matM *ᵥ q) = 0
      rw [hq, Matrix.mulVec_zero]
    have hc := D.core_proj_apply_of_sq_ker q hq2
    simpa [D, toDrazinRadicalData, DrazinRadicalData.coreProj, pCore, Matrix.mulVec_mulVec] using hc
  have hq_rad : B.qRad *ᵥ q = q := by
    dsimp [qRad]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hq_core, sub_zero]
  have heta_q : B.etaPlus *ᵥ q = 0 := by
    rw [← hq_rad, Matrix.mulVec_mulVec,
      B.mostafazadeh_core_c_involution_and_decoupling.2.2.2.2.2.2.2.1, Matrix.zero_mulVec]
  have hnrad_p : B.nRad *ᵥ p = (ival⁻¹ : ℝ) • q := by
    have : B.nRad *ᵥ p = D.radNilp p := by
      dsimp [D, toDrazinRadicalData, DrazinRadicalData.radNilp, DrazinRadicalData.radProj,
        DrazinRadicalData.coreProj, nRad, qRad, pCore]
      rw [← Matrix.mulVec_mulVec]
      change B.matM *ᵥ ((1 - B.matM * B.M_D) *ᵥ p) =
        B.matM *ᵥ (p - B.matM *ᵥ (B.M_D *ᵥ p))
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [this, D.rad_nilp_apply_of_sq_ker p hp2]
    exact hp
  have hsmul_q : (ival⁻¹ : ℝ) • q = ((ival⁻¹ : ℝ) : ℂ) • q := by
    ext i; simp [Complex.real_smul]
  have heta_nrad_p : B.etaPlus *ᵥ (B.nRad *ᵥ p) = 0 := by
    rw [hnrad_p, hsmul_q, Matrix.mulVec_smul, heta_q, smul_zero]
  have hC_q : B.opC *ᵥ q = 0 := by
    rw [← hq_rad, Matrix.mulVec_mulVec,
      B.mostafazadeh_core_c_involution_and_decoupling.2.1, Matrix.zero_mulVec]
  have hC_nrad_p : B.opC *ᵥ (B.nRad *ᵥ p) = 0 := by
    rw [hnrad_p, hsmul_q, Matrix.mulVec_smul, hC_q, smul_zero]
  have hp3 : (B.η * (B.Rᴴ * B.R)) *ᵥ ((B.η * (B.Rᴴ * B.R)) *ᵥ ((B.η * (B.Rᴴ * B.R)) *ᵥ p)) = 0 := by
    change B.matM *ᵥ (B.matM *ᵥ (B.matM *ᵥ p)) = 0
    rw [hp_smul_c, Matrix.mulVec_smul, hq, smul_zero, Matrix.mulVec_zero]
  have hlanger_p : B.matM *ᵥ (B.matM *ᵥ p) = 0 :=
    langer_index_le_two_of_psd B.η B.R B.hη_herm B.hη_sq p hp3
  refine ⟨core_range_op_m_injective D, hlanger_p, hq_null, hcore_nrad,
    hsouriau.1, hsouriau.2.1, hsouriau.2.2.1, hsouriau.2.2.2.1,
    hsouriau.2.2.2.2.1, hsouriau.2.2.2.2.2, heta_q, heta_nrad_p, hC_nrad_p⟩

end MostafazadehCoreDrazinBridge

/-! ### 3. Concrete 4 × 4 Oblique-Core & Index-2 Goldstone Witness -/

def witnessEta4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

def witnessR4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![5 / 2, 0, 0, 3 / 2;
     0, 2, 0, 0;
     3 / 4, 0, 1, 5 / 4;
     0, 0, 0, 0]

def witnessMD4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 64, 0, 0, 15 / 64;
     0, -1 / 4, 0, 0;
     0, 0, 0, 0;
     -15 / 64, 0, 0, -9 / 64]

def witnessPCore4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 16, 0, 0, 15 / 16;
     0, 1, 0, 0;
     0, 0, 0, 0;
     -15 / 16, 0, 0, -9 / 16]

def witnessBDSqrt4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 64, 0, 0, 15 / 64;
     0, 1 / 4, 0, 0;
     0, 0, 0, 0;
     -15 / 64, 0, 0, -9 / 64]

def witnessT4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 32, 0, 0, 15 / 32;
     0, 1 / 2, 0, 0;
     0, 0, 0, 0;
     -15 / 32, 0, 0, -9 / 32]

def witnessW4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![5 / 4, 0, 0, 3 / 4;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def witnessWD4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![10 / 17, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     6 / 17, 0, 0, 0]

private def witnessH4Lit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![109 / 16, 0, 3 / 4, 75 / 16;
     0, 4, 0, 0;
     3 / 4, 0, 1, 5 / 4;
     75 / 16, 0, 5 / 4, 61 / 16]

private def witnessM4Lit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![109 / 16, 0, 3 / 4, 75 / 16;
     0, -4, 0, 0;
     3 / 4, 0, 1, 5 / 4;
     -75 / 16, 0, -5 / 4, -61 / 16]

private def witnessMCore4Lit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 4, 0, 0, 15 / 4;
     0, -4, 0, 0;
     0, 0, 0, 0;
     -15 / 4, 0, 0, -9 / 4]

private def witnessHCore4Lit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 4, 0, 0, 15 / 4;
     0, 4, 0, 0;
     0, 0, 0, 0;
     15 / 4, 0, 0, 9 / 4]

private def witnessEtaPlus4Lit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![25 / 16, 0, 0, 15 / 16;
     0, 1, 0, 0;
     0, 0, 0, 0;
     15 / 16, 0, 0, 9 / 16]

private def qMat4 (A : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℂ :=
  A.map (Rat.castHom ℂ)

private lemma qMat4_mul (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    qMat4 A * qMat4 B = qMat4 (A * B) := by
  dsimp [qMat4]
  exact (Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℂ)).symm

private lemma qMat4_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℚ) :
    (qMat4 A)ᴴ = qMat4 Aᵀ := by
  ext i j
  simp [qMat4, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private def witnessW4Q : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  if i = 0 ∧ j = 0 then 5 / 4
  else if i = 0 ∧ j = 3 then 3 / 4
  else if i = 1 ∧ j = 1 then 1
  else 0

private def witnessWD4Q : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  if i = 0 ∧ j = 0 then 10 / 17
  else if i = 1 ∧ j = 1 then 1
  else if i = 3 ∧ j = 0 then 6 / 17
  else 0

private def witnessMCore4Q : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  if i = 0 ∧ j = 0 then 25 / 4
  else if i = 0 ∧ j = 3 then 15 / 4
  else if i = 1 ∧ j = 1 then -4
  else if i = 3 ∧ j = 0 then -15 / 4
  else if i = 3 ∧ j = 3 then -9 / 4
  else 0

private def witnessDiag11Q : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  if i = 0 ∧ j = 0 then 1
  else if i = 1 ∧ j = 1 then 1
  else 0

private def witnessWdWQ : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  if i = 0 ∧ j = 0 then 25 / 34
  else if i = 0 ∧ j = 3 then 15 / 34
  else if i = 1 ∧ j = 1 then 1
  else if i = 3 ∧ j = 0 then 15 / 34
  else if i = 3 ∧ j = 3 then 9 / 34
  else 0

private lemma witness_w4_eq_q : witnessW4 = qMat4 witnessW4Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessW4, witnessW4Q, qMat4]

private lemma witness_wd4_eq_q : witnessWD4 = qMat4 witnessWD4Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessWD4, witnessWD4Q, qMat4]

private lemma witness_mcore4_eq_q : witnessMCore4Lit = qMat4 witnessMCore4Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMCore4Lit, witnessMCore4Q, qMat4]

private lemma witness_wwd_q : witnessW4Q * witnessWD4Q = witnessDiag11Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessW4Q, witnessWD4Q, witnessDiag11Q, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

private lemma witness_w_gen_q : witnessW4Q * witnessWD4Q * witnessW4Q = witnessW4Q := by
  rw [witness_wwd_q]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessDiag11Q, witnessW4Q, Matrix.mul_apply]

private lemma witness_wwd_herm_q : (witnessW4Q * witnessWD4Q)ᵀ = witnessW4Q * witnessWD4Q := by
  rw [witness_wwd_q]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessDiag11Q, Matrix.transpose_apply]

private lemma witness_wdw_q : witnessWD4Q * witnessW4Q = witnessWdWQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessWD4Q, witnessW4Q, witnessWdWQ, Matrix.mul_apply] <;>
    norm_num

private lemma witness_m_wdw_q : witnessMCore4Q * (witnessWD4Q * witnessW4Q) = witnessMCore4Q := by
  rw [witness_wdw_q]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessMCore4Q, witnessWdWQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

private lemma witness_h4_eq : witnessR4ᴴ * witnessR4 = witnessH4Lit := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessR4, witnessH4Lit, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, map_div₀, map_ofNat] <;> norm_num

private lemma witness_m4_eq : witnessEta4 * (witnessR4ᴴ * witnessR4) = witnessM4Lit := by
  rw [witness_h4_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessEta4, witnessH4Lit, witnessM4Lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witness_p_core4_eq :
    (witnessEta4 * (witnessR4ᴴ * witnessR4)) * witnessMD4 = witnessPCore4 := by
  rw [witness_m4_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessM4Lit, witnessMD4, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witness_m_core4_eq :
    ((witnessEta4 * (witnessR4ᴴ * witnessR4)) * witnessMD4) *
      (witnessEta4 * (witnessR4ᴴ * witnessR4)) = witnessMCore4Lit := by
  rw [witness_p_core4_eq, witness_m4_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessPCore4, witnessM4Lit, witnessMCore4Lit, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

/-- Constructive `4 × 4` inhabitant of `MostafazadehCoreDrazinBridge` with `[η, H] ≠ 0`,
oblique `P_core`, `Q_rad ≠ 0`, `N_rad ≠ 0`, `N_rad² = 0`. -/
def witnessBridge4 : MostafazadehCoreDrazinBridge 4 where
  η := witnessEta4
  R := witnessR4
  M_D := witnessMD4
  B_D_sqrt := witnessBDSqrt4
  T := witnessT4
  W := witnessW4
  W_D := witnessWD4
  hη_herm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEta4, Matrix.conjTranspose_apply]
  hη_sq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEta4, Matrix.mul_apply, Fin.sum_univ_four]
  hM_comm := by
    rw [witness_m4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessM4Lit, witnessMD4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hM_refl := by
    rw [witness_m4_eq]
    have h1 : witnessMD4 * witnessM4Lit = witnessPCore4 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessMD4, witnessM4Lit, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPCore4, witnessMD4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hM_nilp := by
    rw [witness_m4_eq]
    have hPc : witnessM4Lit * witnessMD4 = witnessPCore4 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessM4Lit, witnessMD4, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
    have hM2 : witnessM4Lit * witnessM4Lit = (16 : ℂ) • witnessPCore4 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessM4Lit, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    rw [hPc, hM2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hηPc := by
    rw [witness_p_core4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEta4, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.conjTranspose_apply, map_div₀, map_neg, map_ofNat] <;> norm_num
  hT2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessT4, witnessBDSqrt4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hS2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessBDSqrt4, witnessMD4, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  hTPc := by
    rw [witness_p_core4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessT4, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hPcT := by
    rw [witness_p_core4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPCore4, witnessT4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hTM := by
    rw [witness_m_core4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessT4, witnessMCore4Lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  hηT := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessEta4, witnessT4, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.conjTranspose_apply, map_div₀, map_neg, map_ofNat] <;> norm_num
  hW_eta := by
    rw [witness_m_core4_eq]
    have hMcS : witnessMCore4Lit * witnessBDSqrt4 =
        !![25 / 16, 0, 0, 15 / 16; 0, -1, 0, 0; 0, 0, 0, 0; -15 / 16, 0, 0, -9 / 16] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessMCore4Lit, witnessBDSqrt4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    rw [hMcS]
    have hL : witnessEta4 *
        (!![25 / 16, 0, 0, 15 / 16; 0, -1, 0, 0; 0, 0, 0, 0; -15 / 16, 0, 0, -9 / 16] :
          Matrix (Fin 4) (Fin 4) ℂ) = witnessEtaPlus4Lit := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessEta4, witnessEtaPlus4Lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hR : witnessW4ᴴ * witnessW4 = witnessEtaPlus4Lit := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessW4, witnessEtaPlus4Lit, Matrix.mul_apply, Fin.sum_univ_four,
          Matrix.conjTranspose_apply, map_div₀, map_ofNat] <;> norm_num
    rw [hL, hR]
  hW_gen := by
    rw [witness_w4_eq_q, witness_wd4_eq_q, qMat4_mul, qMat4_mul, witness_w_gen_q]
  hWWd_herm := by
    rw [witness_w4_eq_q, witness_wd4_eq_q, qMat4_mul, qMat4_conjTranspose, witness_wwd_herm_q]
  hM_WdW := by
    rw [witness_m_core4_eq, witness_mcore4_eq_q, witness_wd4_eq_q, witness_w4_eq_q,
      qMat4_mul, qMat4_mul, witness_m_wdw_q]

/-- Concrete `4 × 4` witness demonstrating `[η, H] ≠ 0`, oblique `P_core`,
`Q_rad ≠ 0`, `N_rad ≠ 0`, `N_rad² = 0`, `C² = P_core ≠ 1`, `η_+ * Q_rad = 0`,
and failure of bare `H_core` (`M_core² ≠ P_core`, `H_core` non-invertible). -/
theorem mostafazadeh_core_witness_4x4 :
    let B := witnessBridge4
    B.η * B.matH ≠ B.matH * B.η ∧
    B.pCoreᴴ ≠ B.pCore ∧
    B.qRad ≠ 0 ∧
    B.nRad ≠ 0 ∧
    B.nRad * B.nRad = 0 ∧
    B.opC * B.opC = B.pCore ∧
    B.pCore ≠ 1 ∧
    B.etaPlus * B.qRad = 0 ∧
    B.qRadᴴ * B.etaPlus = 0 ∧
    B.mCore * B.mCore ≠ B.pCore ∧
    ¬ ∃ H_inv : Matrix (Fin 4) (Fin 4) ℂ, H_inv * B.hCore = 1 := by
  intro B
  have hdec := B.mostafazadeh_core_c_involution_and_decoupling
  have hPc : B.pCore = witnessPCore4 := witness_p_core4_eq
  have hMc : B.mCore = witnessMCore4Lit := witness_m_core4_eq
  have hH : B.matH = witnessH4Lit := witness_h4_eq
  have hM : B.matM = witnessM4Lit := witness_m4_eq
  have hHc : B.hCore = witnessHCore4Lit := by
    dsimp [MostafazadehCoreDrazinBridge.hCore]
    rw [hMc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, witnessBridge4, witnessEta4, witnessMCore4Lit, witnessHCore4Lit,
        Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, B.n_rad_sq_zero, hdec.1, ?_, hdec.2.2.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro h
    have h03 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 3) h
    rw [hH] at h03
    simp [B, witnessBridge4, witnessEta4, witnessH4Lit, Matrix.mul_apply, Fin.sum_univ_four] at h03
    norm_num at h03
  · rw [hPc]
    intro h
    have h03 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 3) h
    simp [witnessPCore4, Matrix.conjTranspose_apply] at h03
    norm_num at h03
  · dsimp [MostafazadehCoreDrazinBridge.qRad]
    rw [hPc]
    intro h
    have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) h
    simp [witnessPCore4] at h22
  · dsimp [MostafazadehCoreDrazinBridge.nRad, MostafazadehCoreDrazinBridge.qRad]
    rw [hM, hPc]
    intro h
    have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) h
    simp [witnessM4Lit, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] at h22
  · rw [hPc]
    intro h
    have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) h
    simp [witnessPCore4] at h22
  · rw [hMc, hPc]
    intro h
    have h11 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 1 1) h
    simp [witnessMCore4Lit, witnessPCore4, Matrix.mul_apply, Fin.sum_univ_four] at h11
    norm_num at h11
  · rw [hHc]
    rintro ⟨H_inv, hinv⟩
    have hvec : witnessHCore4Lit *ᵥ (![0, 0, 1, 0] : Fin 4 → ℂ) = 0 := by
      ext i; fin_cases i <;>
        simp [witnessHCore4Lit, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h1vec : (![0, 0, 1, 0] : Fin 4 → ℂ) = 0 := by
      calc (![0, 0, 1, 0] : Fin 4 → ℂ)
          = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ![0, 0, 1, 0] := (Matrix.one_mulVec _).symm
        _ = (H_inv * witnessHCore4Lit) *ᵥ ![0, 0, 1, 0] := by rw [hinv]
        _ = H_inv *ᵥ (witnessHCore4Lit *ᵥ ![0, 0, 1, 0]) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = H_inv *ᵥ 0 := by rw [hvec]
        _ = 0 := Matrix.mulVec_zero _
    have h2 := congrFun h1vec 2
    norm_num at h2

section AxiomChecks

#print axioms mat4_complex_noncomm
#print axioms mat4_rat_noncomm
#print axioms mat4_real_noncomm_witness
#print axioms MostafazadehCoreDrazinBridge.p_core_idem
#print axioms MostafazadehCoreDrazinBridge.m_comm_p_core
#print axioms MostafazadehCoreDrazinBridge.b_core_mul_b_d
#print axioms MostafazadehCoreDrazinBridge.n_rad_sq_zero
#print axioms MostafazadehCoreDrazinBridge.h_core_eq_sandwich
#print axioms MostafazadehCoreDrazinBridge.coupled_whiten_core_and_kernel_decoupling
#print axioms MostafazadehCoreDrazinBridge.mostafazadeh_core_c_involution_and_decoupling
#print axioms MostafazadehCoreDrazinBridge.mostafazadeh_hilbert_similarity
#print axioms MostafazadehCoreDrazinBridge.eta_plus_core_strict_pos
#print axioms MostafazadehCoreDrazinBridge.radical_souriau_decoupling
#print axioms mostafazadeh_core_witness_4x4
#print axioms InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric.core_rad_decoupling_and_positivity
#print axioms InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric.bare_h_core_fails_involution_and_metric

end AxiomChecks

end InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge
