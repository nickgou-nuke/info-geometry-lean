/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Singular.MoorePenrose
import InfoGeometry.PureMath.OzakiNarainLeechCRT
import InfoGeometry.PureMath.OzakiIIModularGEMM
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import InfoGeometry.PureMath.SeparableTwoBodyPQGPositivity

/-!
# Multi-Mode Index-2 Drazin Deflation, Schur-Complement Equivalence, and CRT Descent
Pure-math formalization of complementary projector pairs (`qRad = id - pCore`), 2/3-fold tensor
and Kronecker deflation, an index-2 symplectic Drazin witness vs Moore-Penrose projection,
Schur-complement block equivalence via `det_fromBlocks₂₂`, and Ozaki-II CRT `ZMod` descent.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.MultiModeDrazinSchurCRT

open scoped BigOperators Kronecker Matrix TensorProduct
open Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.PureMath.OzakiNarainLeechCRT
open InfoGeometry.PureMath.OzakiIIModularGEMM
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

section ComplementaryProjectors

/-- Complementary projector pair `(pCore, qRad)` with `pCore + qRad = id` and `pCore² = pCore`. -/
structure ComplementaryProjectorPair (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] where
  pCore : Module.End 𝕜 V
  qRad : Module.End 𝕜 V
  sum_eq_id : pCore + qRad = LinearMap.id
  p_core_idem : pCore.comp pCore = pCore

/-- Constructive coordinate-axis projector pair on `Fin 2 → ℝ`. -/
def canonicalComplementaryProjectorPair : ComplementaryProjectorPair ℝ (Fin 2 → ℝ) where
  pCore := Matrix.mulVecLin !![1, 0; 0, 0]
  qRad := Matrix.mulVecLin !![0, 0; 0, 1]
  sum_eq_id := by
    rw [← Matrix.mulVecLin_add, ← Matrix.mulVecLin_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  p_core_idem := by
    change (Matrix.mulVecLin !![(1 : ℝ), 0; 0, 0]).comp
        (Matrix.mulVecLin !![(1 : ℝ), 0; 0, 0]) =
      Matrix.mulVecLin !![(1 : ℝ), 0; 0, 0]
    rw [← Matrix.mulVecLin_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

instance : Inhabited (ComplementaryProjectorPair ℝ (Fin 2 → ℝ)) :=
  ⟨canonicalComplementaryProjectorPair⟩

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Algebraic identity `qRad = id - pCore` via `eq_sub_of_add_eq'`. -/
theorem q_rad_eq_id_sub_p_core (C : ComplementaryProjectorPair 𝕜 V) :
    C.qRad = LinearMap.id - C.pCore :=
  eq_sub_of_add_eq' C.sum_eq_id

/-- Annihilation `qRad ∘ pCore = 0` derived via `q_rad_eq_id_sub_p_core` and idempotence. -/
theorem q_rad_comp_p_core (C : ComplementaryProjectorPair 𝕜 V) :
    C.qRad.comp C.pCore = 0 := by
  rw [q_rad_eq_id_sub_p_core C, LinearMap.sub_comp, LinearMap.id_comp, C.p_core_idem, sub_self]

/-- Annihilation `pCore ∘ qRad = 0` derived via `q_rad_eq_id_sub_p_core` and idempotence. -/
theorem p_core_comp_q_rad (C : ComplementaryProjectorPair 𝕜 V) :
    C.pCore.comp C.qRad = 0 := by
  rw [q_rad_eq_id_sub_p_core C, LinearMap.comp_sub, LinearMap.comp_id, C.p_core_idem, sub_self]

/-- Idempotence of the complementary radical projector `qRad ∘ qRad = qRad`. -/
theorem q_rad_idem (C : ComplementaryProjectorPair 𝕜 V) :
    C.qRad.comp C.qRad = C.qRad := by
  rw [q_rad_eq_id_sub_p_core C, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub,
    LinearMap.comp_id, C.p_core_idem, sub_self, sub_zero]

/-- Ring-level algebraic complement `q = 1 - p` from `p + q = 1`. -/
theorem ring_q_rad_eq_one_sub_p_core {R : Type*} [Ring R] {p q : R} (hsum : p + q = 1) :
    q = 1 - p :=
  eq_sub_of_add_eq' hsum

/-- Ring-level orthogonality `q * p = 0` from `p + q = 1` and `p * p = p`. -/
theorem ring_q_rad_mul_p_core {R : Type*} [Ring R] {p q : R}
    (hsum : p + q = 1) (hidem : p * p = p) :
    q * p = 0 := by
  rw [ring_q_rad_eq_one_sub_p_core hsum, sub_mul, one_mul, hidem, sub_self]

/-- Ring-level orthogonality `p * q = 0` from `p + q = 1` and `p * p = p`. -/
theorem ring_p_core_mul_q_rad {R : Type*} [Ring R] {p q : R}
    (hsum : p + q = 1) (hidem : p * p = p) :
    p * q = 0 := by
  rw [ring_q_rad_eq_one_sub_p_core hsum, mul_sub, mul_one, hidem, sub_self]

end ComplementaryProjectors

section MultiModeTensorDeflation

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Two-fold tensor-product core projector `pCore ⊗ pCore` on `V ⊗[𝕜] V`. -/
def twoFoldCoreProjector (C : ComplementaryProjectorPair 𝕜 V) :
    Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map C.pCore C.pCore

/-- Three-fold right-associated tensor-product core projector `pCore ⊗ (pCore ⊗ pCore)`. -/
def threeFoldCoreProjector (C : ComplementaryProjectorPair 𝕜 V) :
    Module.End 𝕜 (V ⊗[𝕜] (V ⊗[𝕜] V)) :=
  TensorProduct.map C.pCore (TensorProduct.map C.pCore C.pCore)

/-- Idempotence of `twoFoldCoreProjector`. -/
theorem two_fold_core_idem (C : ComplementaryProjectorPair 𝕜 V) :
    (twoFoldCoreProjector C).comp (twoFoldCoreProjector C) = twoFoldCoreProjector C := by
  unfold twoFoldCoreProjector
  rw [← TensorProduct.map_comp, C.p_core_idem]

/-- Idempotence of `threeFoldCoreProjector`. -/
theorem three_fold_core_idem (C : ComplementaryProjectorPair 𝕜 V) :
    (threeFoldCoreProjector C).comp (threeFoldCoreProjector C) = threeFoldCoreProjector C := by
  unfold threeFoldCoreProjector
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, C.p_core_idem]

/-- Two-fold core projector annihilates a pure tensor with a left radical component. -/
theorem two_fold_annihilates_left_rad (C : ComplementaryProjectorPair 𝕜 V) (v₁ v₂ : V) :
    twoFoldCoreProjector C (C.qRad v₁ ⊗ₜ[𝕜] v₂) = 0 := by
  unfold twoFoldCoreProjector
  rw [TensorProduct.map_tmul]
  have hpq : C.pCore (C.qRad v₁) = 0 := by
    change (C.pCore.comp C.qRad) v₁ = 0
    rw [p_core_comp_q_rad C, LinearMap.zero_apply]
  rw [hpq, TensorProduct.zero_tmul]

/-- Two-fold core projector annihilates a pure tensor with a right radical component. -/
theorem two_fold_annihilates_right_rad (C : ComplementaryProjectorPair 𝕜 V) (v₁ v₂ : V) :
    twoFoldCoreProjector C (v₁ ⊗ₜ[𝕜] C.qRad v₂) = 0 := by
  unfold twoFoldCoreProjector
  rw [TensorProduct.map_tmul]
  have hpq : C.pCore (C.qRad v₂) = 0 := by
    change (C.pCore.comp C.qRad) v₂ = 0
    rw [p_core_comp_q_rad C, LinearMap.zero_apply]
  rw [hpq, TensorProduct.tmul_zero]

/-- Operator-level two-fold annihilation of left radical insertion `qRad ⊗ id`. -/
theorem two_fold_comp_rad_left (C : ComplementaryProjectorPair 𝕜 V) :
    (twoFoldCoreProjector C).comp (TensorProduct.map C.qRad LinearMap.id) = 0 := by
  unfold twoFoldCoreProjector
  rw [← TensorProduct.map_comp, p_core_comp_q_rad C, TensorProduct.map_zero_left]

/-- Operator-level two-fold annihilation of right radical insertion `id ⊗ qRad`. -/
theorem two_fold_comp_rad_right (C : ComplementaryProjectorPair 𝕜 V) :
    (twoFoldCoreProjector C).comp (TensorProduct.map LinearMap.id C.qRad) = 0 := by
  unfold twoFoldCoreProjector
  rw [← TensorProduct.map_comp, p_core_comp_q_rad C, TensorProduct.map_zero_right]

/-- Three-fold core projector annihilates pure tensors with a first-slot radical component. -/
theorem three_fold_annihilates_first_rad (C : ComplementaryProjectorPair 𝕜 V)
    (v₁ v₂ v₃ : V) :
    threeFoldCoreProjector C (C.qRad v₁ ⊗ₜ[𝕜] (v₂ ⊗ₜ[𝕜] v₃)) = 0 := by
  unfold threeFoldCoreProjector
  rw [TensorProduct.map_tmul]
  have hpq : C.pCore (C.qRad v₁) = 0 := by
    change (C.pCore.comp C.qRad) v₁ = 0
    rw [p_core_comp_q_rad C, LinearMap.zero_apply]
  rw [hpq, TensorProduct.zero_tmul]

/-- Three-fold core projector annihilates pure tensors with a second-slot radical component. -/
theorem three_fold_annihilates_second_rad (C : ComplementaryProjectorPair 𝕜 V)
    (v₁ v₂ v₃ : V) :
    threeFoldCoreProjector C (v₁ ⊗ₜ[𝕜] (C.qRad v₂ ⊗ₜ[𝕜] v₃)) = 0 := by
  unfold threeFoldCoreProjector
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  have hpq : C.pCore (C.qRad v₂) = 0 := by
    change (C.pCore.comp C.qRad) v₂ = 0
    rw [p_core_comp_q_rad C, LinearMap.zero_apply]
  rw [hpq, TensorProduct.zero_tmul, TensorProduct.tmul_zero]

/-- Three-fold core projector annihilates pure tensors with a third-slot radical component. -/
theorem three_fold_annihilates_third_rad (C : ComplementaryProjectorPair 𝕜 V)
    (v₁ v₂ v₃ : V) :
    threeFoldCoreProjector C (v₁ ⊗ₜ[𝕜] (v₂ ⊗ₜ[𝕜] C.qRad v₃)) = 0 := by
  unfold threeFoldCoreProjector
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  have hpq : C.pCore (C.qRad v₃) = 0 := by
    change (C.pCore.comp C.qRad) v₃ = 0
    rw [p_core_comp_q_rad C, LinearMap.zero_apply]
  rw [hpq, TensorProduct.tmul_zero, TensorProduct.tmul_zero]

/-- Operator-level three-fold annihilation when any tensor factor equals `C.qRad`
(covering all 7 mixed combinations). -/
theorem three_fold_annihilates_any_rad_factor (C : ComplementaryProjectorPair 𝕜 V)
    (f₁ f₂ f₃ : Module.End 𝕜 V)
    (h : f₁ = C.qRad ∨ f₂ = C.qRad ∨ f₃ = C.qRad) :
    (threeFoldCoreProjector C).comp (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)) = 0 := by
  unfold threeFoldCoreProjector
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  rcases h with rfl | rfl | rfl
  · rw [p_core_comp_q_rad C, TensorProduct.map_zero_left]
  · rw [p_core_comp_q_rad C, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
  · rw [p_core_comp_q_rad C, TensorProduct.map_zero_right, TensorProduct.map_zero_right]

section KroneckerMatrices

variable {n : Type*} [Fintype n]

/-- Two-fold Kronecker idempotence `(P ⊗ₖ P) * (P ⊗ₖ P) = P ⊗ₖ P`. -/
theorem kronecker_two_fold_idem {R : Type*} [CommRing R] (P : Matrix n n R)
    (hP : P * P = P) :
    (P ⊗ₖ P) * (P ⊗ₖ P) = P ⊗ₖ P := by
  rw [← Matrix.mul_kronecker_mul, hP]

/-- Two-fold Kronecker annihilation of `(Q ⊗ₖ 1)` when `P + Q = 1` and `P * P = P`. -/
theorem kronecker_two_fold_comp_rad_left [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) (hsum : P + Q = 1) (hP : P * P = P) :
    (P ⊗ₖ P) * (Q ⊗ₖ (1 : Matrix n n R)) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ring_p_core_mul_q_rad hsum hP, Matrix.zero_kronecker]

/-- Two-fold Kronecker annihilation of `(1 ⊗ₖ Q)` when `P + Q = 1` and `P * P = P`. -/
theorem kronecker_two_fold_comp_rad_right [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) (hsum : P + Q = 1) (hP : P * P = P) :
    (P ⊗ₖ P) * ((1 : Matrix n n R) ⊗ₖ Q) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ring_p_core_mul_q_rad hsum hP, Matrix.kronecker_zero]

/-- Three-fold right-associated Kronecker idempotence. -/
theorem kronecker_three_fold_idem {R : Type*} [CommRing R] (P : Matrix n n R)
    (hP : P * P = P) :
    (P ⊗ₖ (P ⊗ₖ P)) * (P ⊗ₖ (P ⊗ₖ P)) = P ⊗ₖ (P ⊗ₖ P) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP]

/-- Three-fold Kronecker annihilation of `Q ⊗ₖ (1 ⊗ₖ 1)`. -/
theorem kronecker_three_fold_comp_rad_first [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) (hsum : P + Q = 1) (hP : P * P = P) :
    (P ⊗ₖ (P ⊗ₖ P)) * (Q ⊗ₖ ((1 : Matrix n n R) ⊗ₖ (1 : Matrix n n R))) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ring_p_core_mul_q_rad hsum hP, Matrix.zero_kronecker]

/-- Three-fold Kronecker annihilation of `1 ⊗ₖ (Q ⊗ₖ 1)`. -/
theorem kronecker_three_fold_comp_rad_second [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) (hsum : P + Q = 1) (hP : P * P = P) :
    (P ⊗ₖ (P ⊗ₖ P)) * ((1 : Matrix n n R) ⊗ₖ (Q ⊗ₖ (1 : Matrix n n R))) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ring_p_core_mul_q_rad hsum hP, Matrix.zero_kronecker, Matrix.kronecker_zero]

/-- Three-fold Kronecker annihilation of `1 ⊗ₖ (1 ⊗ₖ Q)`. -/
theorem kronecker_three_fold_comp_rad_third [DecidableEq n] {R : Type*} [CommRing R]
    (P Q : Matrix n n R) (hsum : P + Q = 1) (hP : P * P = P) :
    (P ⊗ₖ (P ⊗ₖ P)) * ((1 : Matrix n n R) ⊗ₖ ((1 : Matrix n n R) ⊗ₖ Q)) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ring_p_core_mul_q_rad hsum hP, Matrix.kronecker_zero, Matrix.kronecker_zero]

end KroneckerMatrices

end MultiModeTensorDeflation

section IndexTwoDrazinAndSymplecticWitness

/-- Canonical `4 × 4` symplectic form `J₄ = diag(J₂, J₂)`. -/
def witnessSympJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
    -1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

/-- Non-diagonal infinitesimally symplectic `4 × 4` index-2 Jordan matrix. -/
def witnessSympM4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1,  2, 0, 1;
     -1, -1, 0, -1;
      1,  1, 0, 2;
      0,  0, 0, 0]

/-- Exact index-2 Drazin inverse of `witnessSympM4`. -/
def witnessSympMD4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -2, 0, -1;
      1,  1, 0,  1;
     -1, -1, 0, -1;
      0,  0, 0,  0]

/-- Exact Moore–Penrose inverse of `witnessSympM4`. -/
def witnessSympMMP4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -3, -1, 0;
      1,  1,  0, 0;
      0,  0,  0, 0;
      0,  1,  1, 0]

/-- `witnessSympMD4` is a canonical index-2 Drazin inverse of `witnessSympM4`. -/
theorem symplectic_witness_is_drazin_two :
    IsDrazinInverse witnessSympM4 witnessSympMD4 2 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMD4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMD4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp only [pow_succ, pow_zero, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMD4, Matrix.mul_apply, Fin.sum_univ_four]

/-- `witnessSympMD4` is strictly not an index-1 Drazin inverse of `witnessSympM4`. -/
theorem symplectic_witness_not_drazin_one :
    ¬ IsDrazinInverse witnessSympM4 witnessSympMD4 1 := by
  intro h
  have hpow := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h.power
  simp only [pow_succ, pow_zero, Matrix.one_mul] at hpow
  norm_num [witnessSympM4, witnessSympMD4, Matrix.mul_apply, Fin.sum_univ_four] at hpow

/-- Infinitesimal symplecticity `J₄ M + Mᵀ J₄ = 0` of `witnessSympM4`. -/
theorem symplectic_witness_skew_symplectic :
    witnessSympJ4 * witnessSympM4 + witnessSympM4ᵀ * witnessSympJ4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessSympJ4, witnessSympM4, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Drazin spectral projector `M * M^D` of `witnessSympM4` is strictly oblique. -/
theorem symplectic_witness_drazin_proj_oblique :
    (witnessSympM4 * witnessSympMD4)ᵀ ≠ witnessSympM4 * witnessSympMD4 := by
  intro h
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h
  norm_num [witnessSympM4, witnessSympMD4, Matrix.mul_apply, Fin.sum_univ_four] at h03

/-- Strict separation of oblique Drazin projector `M * M^D` from orthogonal `M * M^+`. -/
theorem symplectic_witness_drazin_ne_mp :
    IsMoorePenroseInverse witnessSympM4 witnessSympMMP4 ∧
      witnessSympM4 * witnessSympMD4 ≠ witnessSympM4 * witnessSympMMP4 ∧
      witnessSympM4 * (witnessSympM4 * witnessSympMMP4) ≠
        (witnessSympM4 * witnessSympMMP4) * witnessSympM4 := by
  refine ⟨IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.star_apply, star_trivial]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.star_apply, star_trivial]
  · intro h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h
    norm_num [witnessSympM4, witnessSympMD4, witnessSympMMP4,
      Matrix.mul_apply, Fin.sum_univ_four] at h03
  · intro h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h
    norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four] at h03

/-- Endomorphism system equipped with an index-2 Drazin inverse `mD` of `mOp`. -/
structure IndexTwoDrazinSystem (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] where
  mOp : Module.End 𝕜 V
  mD : Module.End 𝕜 V
  drazin : IsDrazinInverse mOp mD 2

/-- Constructive `Fin 4 → ℝ` inhabitant built from the non-diagonal symplectic witness. -/
def canonicalIndexTwoDrazinSystem : IndexTwoDrazinSystem ℝ (Fin 4 → ℝ) where
  mOp := Matrix.toLinAlgEquiv' witnessSympM4
  mD := Matrix.toLinAlgEquiv' witnessSympMD4
  drazin := IsDrazinInverse.map_ringEquiv
    (Matrix.toLinAlgEquiv' (n := Fin 4) (R := ℝ)).toRingEquiv
    symplectic_witness_is_drazin_two

instance : Inhabited (IndexTwoDrazinSystem ℝ (Fin 4 → ℝ)) :=
  ⟨canonicalIndexTwoDrazinSystem⟩

namespace IndexTwoDrazinSystem

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Canonical complementary projector pair induced by `pCore = mOp ∘ mD` and `qRad = id - pCore`. -/
def toComplementaryProjectorPair (S : IndexTwoDrazinSystem 𝕜 V) :
    ComplementaryProjectorPair 𝕜 V where
  pCore := S.mOp.comp S.mD
  qRad := LinearMap.id - S.mOp.comp S.mD
  sum_eq_id := add_sub_cancel _ _
  p_core_idem := by
    change IsDrazinInverse.projection S.mOp S.mD * IsDrazinInverse.projection S.mOp S.mD =
      IsDrazinInverse.projection S.mOp S.mD
    exact IsDrazinInverse.projection_is_idempotent S.drazin

/-- Index-2 radical nilpotency: `mOp² ∘ qRad = 0`. -/
theorem index_two_radical_sq_comp (S : IndexTwoDrazinSystem 𝕜 V) :
    (S.mOp.comp S.mOp).comp S.toComplementaryProjectorPair.qRad = 0 := by
  have hpow : (S.mOp ^ 2) * IsDrazinInverse.complementaryProjection S.mOp S.mD = 0 :=
    IsDrazinInverse.power_mul_complementaryProjection_eq_zero S.drazin
  change (S.mOp ^ 2) * IsDrazinInverse.complementaryProjection S.mOp S.mD = 0
  exact hpow

/-- Commutation of the Drazin core projector `mOp ∘ mD` with `mOp`. -/
theorem p_core_comm_m_op (S : IndexTwoDrazinSystem 𝕜 V) :
    S.toComplementaryProjectorPair.pCore.comp S.mOp =
      S.mOp.comp S.toComplementaryProjectorPair.pCore := by
  change IsDrazinInverse.projection S.mOp S.mD * S.mOp =
    S.mOp * IsDrazinInverse.projection S.mOp S.mD
  exact IsDrazinInverse.projection_comm_self S.drazin

/-- Two-fold idempotence of the Drazin projector `M * M^D`. -/
theorem index_two_two_fold_core_idem (S : IndexTwoDrazinSystem 𝕜 V) :
    (twoFoldCoreProjector S.toComplementaryProjectorPair).comp
        (twoFoldCoreProjector S.toComplementaryProjectorPair) =
      twoFoldCoreProjector S.toComplementaryProjectorPair :=
  two_fold_core_idem S.toComplementaryProjectorPair

/-- Three-fold idempotence of the Drazin projector `M * M^D`. -/
theorem index_two_three_fold_core_idem (S : IndexTwoDrazinSystem 𝕜 V) :
    (threeFoldCoreProjector S.toComplementaryProjectorPair).comp
        (threeFoldCoreProjector S.toComplementaryProjectorPair) =
      threeFoldCoreProjector S.toComplementaryProjectorPair :=
  three_fold_core_idem S.toComplementaryProjectorPair

/-- Two-fold Drazin projector annihilates left radical modes. -/
theorem index_two_two_fold_annihilates_left_rad (S : IndexTwoDrazinSystem 𝕜 V)
    (v₁ v₂ : V) :
    twoFoldCoreProjector S.toComplementaryProjectorPair
        (S.toComplementaryProjectorPair.qRad v₁ ⊗ₜ[𝕜] v₂) = 0 :=
  two_fold_annihilates_left_rad S.toComplementaryProjectorPair v₁ v₂

/-- Two-fold Drazin projector annihilates right radical modes. -/
theorem index_two_two_fold_annihilates_right_rad (S : IndexTwoDrazinSystem 𝕜 V)
    (v₁ v₂ : V) :
    twoFoldCoreProjector S.toComplementaryProjectorPair
        (v₁ ⊗ₜ[𝕜] S.toComplementaryProjectorPair.qRad v₂) = 0 :=
  two_fold_annihilates_right_rad S.toComplementaryProjectorPair v₁ v₂

/-- Three-fold Drazin projector annihilates any tensor operator with a radical factor. -/
theorem index_two_three_fold_annihilates_any_rad (S : IndexTwoDrazinSystem 𝕜 V)
    (f₁ f₂ f₃ : Module.End 𝕜 V)
    (h : f₁ = S.toComplementaryProjectorPair.qRad ∨
      f₂ = S.toComplementaryProjectorPair.qRad ∨
      f₃ = S.toComplementaryProjectorPair.qRad) :
    (threeFoldCoreProjector S.toComplementaryProjectorPair).comp
        (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)) = 0 :=
  three_fold_annihilates_any_rad_factor S.toComplementaryProjectorPair f₁ f₂ f₃ h

end IndexTwoDrazinSystem

end IndexTwoDrazinAndSymplecticWitness

section BlockSchurEquivalence

/-- Block matrix data `[aBlk, wBlk; wBlkᵀ, dBlk]` over `𝕜`. -/
structure BlockSchurData (𝕜 : Type*) (m n : Type*) where
  aBlk : Matrix m m 𝕜
  wBlk : Matrix m n 𝕜
  dBlk : Matrix n n 𝕜

/-- Constructive `1 × 1` block witness over `ℝ`. -/
def canonicalBlockSchurData : BlockSchurData ℝ (Fin 1) (Fin 1) where
  aBlk := !![1]
  wBlk := !![1]
  dBlk := !![2]

instance : Inhabited (BlockSchurData ℝ (Fin 1) (Fin 1)) :=
  ⟨canonicalBlockSchurData⟩

/-- Coupled block matrix `fromBlocks B.aBlk B.wBlk B.wBlkᵀ B.dBlk`. -/
def blockCoupledMatrix {𝕜 m n : Type*} (B : BlockSchurData 𝕜 m n) :
    Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  Matrix.fromBlocks B.aBlk B.wBlk B.wBlkᵀ B.dBlk

/-- Shifted block matrix `blockCoupledMatrix B - η • 1`. -/
def blockShiftedMatrix {𝕜 m n : Type*} [CommRing 𝕜] [DecidableEq m] [DecidableEq n]
    (B : BlockSchurData 𝕜 m n) (η : 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  Matrix.fromBlocks (B.aBlk - η • (1 : Matrix m m 𝕜)) B.wBlk B.wBlkᵀ
    (B.dBlk - η • (1 : Matrix n n 𝕜))

/-- Schur-complement operator `(B.aBlk - η • 1) - B.wBlk * (B.dBlk - η • 1)⁻¹ * B.wBlkᵀ`. -/
def schurComplementOp {𝕜 m n : Type*} [Field 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : BlockSchurData 𝕜 m n) (η : 𝕜) : Matrix m m 𝕜 :=
  (B.aBlk - η • (1 : Matrix m m 𝕜)) - B.wBlk * (B.dBlk - η • (1 : Matrix n n 𝕜))⁻¹ * B.wBlkᵀ

section SchurTheorems

variable {𝕜 m n : Type*} [Field 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Determinant factorization of the shifted block matrix around an invertible `D - η • 1`
corner via `Matrix.det_fromBlocks₂₂`. -/
theorem block_shifted_det_eq_mul_schur (B : BlockSchurData 𝕜 m n) (η : 𝕜)
    (hDet : Matrix.det (B.dBlk - η • (1 : Matrix n n 𝕜)) ≠ 0) :
    Matrix.det (blockShiftedMatrix B η) =
      Matrix.det (B.dBlk - η • (1 : Matrix n n 𝕜)) * Matrix.det (schurComplementOp B η) := by
  have hunit : IsUnit (B.dBlk - η • (1 : Matrix n n 𝕜)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
  let _ : Invertible (B.dBlk - η • (1 : Matrix n n 𝕜)) := hunit.invertible
  unfold blockShiftedMatrix schurComplementOp
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- Determinant vanishing equivalence between the pole-free block characteristic matrix
and the Schur-complement operator whenever `det (dBlk - η • 1) ≠ 0`. -/
theorem block_char_det_zero_iff_schur_det_zero (B : BlockSchurData 𝕜 m n) (η : 𝕜)
    (hDet : Matrix.det (B.dBlk - η • (1 : Matrix n n 𝕜)) ≠ 0) :
    Matrix.det (blockShiftedMatrix B η) = 0 ↔ Matrix.det (schurComplementOp B η) = 0 := by
  rw [block_shifted_det_eq_mul_schur B η hDet, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hDet, fun h => Or.inr h⟩

/-- Uniqueness of the eliminated second-sector vector `y` in any null vector `Sum.elim x y`
of `blockShiftedMatrix B η`. -/
theorem block_eigen_elimination_unique (B : BlockSchurData 𝕜 m n) (η : 𝕜)
    (hDet : Matrix.det (B.dBlk - η • (1 : Matrix n n 𝕜)) ≠ 0)
    (x : m → 𝕜) (y : n → 𝕜)
    (hvec : blockShiftedMatrix B η *ᵥ Sum.elim x y = 0) :
    y = -((B.dBlk - η • (1 : Matrix n n 𝕜))⁻¹ *ᵥ (B.wBlkᵀ *ᵥ x)) ∧
      schurComplementOp B η *ᵥ x = 0 := by
  let Dη := B.dBlk - η • (1 : Matrix n n 𝕜)
  have hunit : IsUnit Dη := (Matrix.isUnit_iff_isUnit_det Dη).mpr (isUnit_iff_ne_zero.mpr hDet)
  have hmul : Matrix.fromBlocks (B.aBlk - η • (1 : Matrix m m 𝕜)) B.wBlk B.wBlkᵀ Dη *ᵥ
      Sum.elim x y = 0 := hvec
  rw [Matrix.fromBlocks_mulVec] at hmul
  have htop : (B.aBlk - η • (1 : Matrix m m 𝕜)) *ᵥ x + B.wBlk *ᵥ y = 0 :=
    congrArg (fun f : m ⊕ n → 𝕜 => f ∘ Sum.inl) hmul
  have hbot : B.wBlkᵀ *ᵥ x + Dη *ᵥ y = 0 :=
    congrArg (fun f : m ⊕ n → 𝕜 => f ∘ Sum.inr) hmul
  have hDy : Dη *ᵥ y = -(B.wBlkᵀ *ᵥ x) := eq_neg_of_add_eq_zero_right hbot
  have hy : y = -(Dη⁻¹ *ᵥ (B.wBlkᵀ *ᵥ x)) := by
    calc
      y = 1 *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (Dη⁻¹ * Dη) *ᵥ y := by rw [Matrix.nonsing_inv_mul Dη (isUnit_iff_ne_zero.mpr hDet)]
      _ = Dη⁻¹ *ᵥ (Dη *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = Dη⁻¹ *ᵥ (-(B.wBlkᵀ *ᵥ x)) := by rw [hDy]
      _ = -(Dη⁻¹ *ᵥ (B.wBlkᵀ *ᵥ x)) := Matrix.mulVec_neg _ _
  refine ⟨hy, ?_⟩
  unfold schurComplementOp
  rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hy, Matrix.mulVec_neg] at htop
  simpa [Dη, sub_eq_add_neg] using htop

/-- Exact eigenvector equivalence between the pole-free block system and the Schur-complement
system whenever `det (dBlk - η • 1) ≠ 0`. -/
theorem block_eigen_iff_schur_eigen (B : BlockSchurData 𝕜 m n) (η : 𝕜)
    (hDet : Matrix.det (B.dBlk - η • (1 : Matrix n n 𝕜)) ≠ 0) (x : m → 𝕜) :
    (∃ y : n → 𝕜, blockShiftedMatrix B η *ᵥ Sum.elim x y = 0) ↔
      schurComplementOp B η *ᵥ x = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact (block_eigen_elimination_unique B η hDet x y hy).2
  · intro hx
    let Dη := B.dBlk - η • (1 : Matrix n n 𝕜)
    let y : n → 𝕜 := -(Dη⁻¹ *ᵥ (B.wBlkᵀ *ᵥ x))
    refine ⟨y, ?_⟩
    unfold blockShiftedMatrix
    rw [Matrix.fromBlocks_mulVec]
    have htop : (B.aBlk - η • (1 : Matrix m m 𝕜)) *ᵥ x + B.wBlk *ᵥ y = 0 := by
      unfold schurComplementOp at hx
      rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at hx
      simpa [y, Dη, Matrix.mulVec_neg, sub_eq_add_neg] using hx
    have hbot : B.wBlkᵀ *ᵥ x + Dη *ᵥ y = 0 := by
      have hDD : Dη * Dη⁻¹ = 1 := Matrix.mul_nonsing_inv Dη (isUnit_iff_ne_zero.mpr hDet)
      dsimp only [y]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec, add_neg_cancel]
    ext i
    cases i with
    | inl a => exact congrFun htop a
    | inr b => exact congrFun hbot b

end SchurTheorems

end BlockSchurEquivalence

section OzakiIICRTAndDivisibilityTower

/-- Exact Ozaki-II CRT reconstruction for integer-scaled matrix products `A' * B'` under
pairwise coprime moduli `m : Fin s → ℕ` and symmetric bound `-(M : ℤ) ≤ 2 * (A' * B') i j < M`. -/
theorem crt_scaled_coupling_exact
    {p q r s : ℕ}
    (m : Fin s → ℕ)
    (hpos : ∀ i : Fin s, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A' : Matrix (Fin p) (Fin q) ℤ) (B' : Matrix (Fin q) (Fin r) ℤ)
    (A_res : Fin s → Matrix (Fin p) (Fin q) ℤ)
    (B_res : Fin s → Matrix (Fin q) (Fin r) ℤ)
    (C_res : Fin s → Matrix (Fin p) (Fin r) ℤ)
    (M_cof y_inv : Fin s → ℤ)
    (hA : ∀ t i k, A_res t i k ≡ A' i k [ZMOD (m t : ℤ)])
    (hB : ∀ t k j, B_res t k j ≡ B' k j [ZMOD (m t : ℤ)])
    (hC : ∀ t i j, C_res t i j ≡ (A_res t * B_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (i : Fin p) (j : Fin r)
    (hbound : -((∏ u : Fin s, m u : ℕ) : ℤ) ≤ 2 * (A' * B') i j ∧
      2 * (A' * B') i j < ((∏ u : Fin s, m u : ℕ) : ℤ)) :
    smod (∑ u : Fin s, C_res u i j * (M_cof u * y_inv u)) (∏ u : Fin s, m u) =
      (A' * B') i j := by
  let M : ℕ := ∏ u : Fin s, m u
  have hM : 0 < M := Finset.prod_pos fun u _ => hpos u
  have h_all : ∀ t : Fin s,
      ((∑ u : Fin s, C_res u i j * (M_cof u * y_inv u) : ℤ) : ZMod (m t)) =
        (((A' * B') i j : ℤ) : ZMod (m t)) := by
    intro t
    have hmod_t := crt_matrix_entry_mod_eq A' B' A_res B_res C_res m M_cof y_inv
      hA hB hC hinv hdvd t i j
    exact (ZMod.intCast_eq_intCast_iff _ _ (m t)).mpr hmod_t
  have h_prod_zmod :
      ((∑ u : Fin s, C_res u i j * (M_cof u * y_inv u) : ℤ) : ZMod M) =
        (((A' * B') i j : ℤ) : ZMod M) :=
    crt_fin_prod_unique m (fun a b hab => hcop hab) _ _ h_all
  have h_prod_mod :
      (∑ u : Fin s, C_res u i j * (M_cof u * y_inv u)) ≡ (A' * B') i j [ZMOD (M : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ M).mp h_prod_zmod
  exact smod_eq_of_mod_eq hM h_prod_mod hbound.1 hbound.2

/-- Global uniqueness of bounded integer block matrices agreeing across `s` pairwise-coprime
residue channels, together with equality of their canonical real embeddings. -/
theorem crt_coupling_matrix_unique
    {n s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i : Fin s, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℤ)
    (hbound1 : ∀ r c, 2 * |W₁ r c| < ∏ i : Fin s, (m i : ℤ))
    (hbound2 : ∀ r c, 2 * |W₂ r c| < ∏ i : Fin s, (m i : ℤ))
    (hcong : ∀ i : Fin s,
      W₁.map (Int.castRingHom (ZMod (m i))) = W₂.map (Int.castRingHom (ZMod (m i)))) :
    W₁ = W₂ ∧ W₁.map (Int.castRingHom ℝ) = W₂.map (Int.castRingHom ℝ) := by
  have heq : W₁ = W₂ := crt_int_matrix_unique m hpos hcop W₁ W₂ hbound1 hbound2 hcong
  refine ⟨heq, congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.castRingHom ℝ)) heq⟩

/-- Integral idempotents and complementary projector pairs descend faithfully to `ZMod m`. -/
theorem projector_idempotent_descends_to_zmod {n : ℕ} (m : ℕ)
    (P Q : Matrix (Fin n) (Fin n) ℤ)
    (hsum : P + Q = 1) (hP : P * P = P) :
    let φ := Int.castRingHom (ZMod m)
    P.map φ * P.map φ = P.map φ ∧
      Q.map φ * P.map φ = 0 ∧
      P.map φ * Q.map φ = 0 := by
  intro φ
  have hP_zmod : P.map φ * P.map φ = P.map φ := by
    rw [← Matrix.map_mul, hP]
  have hsum_zmod : P.map φ + Q.map φ = 1 := by
    rw [← Matrix.map_add _ (map_add φ), hsum]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact ⟨hP_zmod, ring_q_rad_mul_p_core hsum_zmod hP_zmod,
    ring_p_core_mul_q_rad hsum_zmod hP_zmod⟩

/-- Compatibility of `ZMod` residue projectors along divisibility `k ∣ m` and connection to
`proj_split_orthogonal_zmod_comp` (`ProfiniteDyadicNarainCantorBridge`). -/
theorem zmod_projector_divisibility_compat {d n k m l : ℕ}
    (hkm : k ∣ m) (hml : m ∣ l)
    (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : P * P = P)
    (g : SplitOrthogonalZMod d l) :
    let ψ := ZMod.castHom hkm (ZMod k)
    (P.map (Int.castRingHom (ZMod m))).map ψ = P.map (Int.castRingHom (ZMod k)) ∧
      ((P.map (Int.castRingHom (ZMod m))).map ψ) *
          ((P.map (Int.castRingHom (ZMod m))).map ψ) =
        (P.map (Int.castRingHom (ZMod m))).map ψ ∧
      projSplitOrthogonalZMod hkm (projSplitOrthogonalZMod hml g) =
        projSplitOrthogonalZMod (dvd_trans hkm hml) g := by
  intro ψ
  have hcompat : (P.map (Int.castRingHom (ZMod m))).map ψ =
      P.map (Int.castRingHom (ZMod k)) := by
    ext i j
    change ψ ((P i j : ℤ) : ZMod m) = ((P i j : ℤ) : ZMod k)
    exact map_intCast ψ _
  refine ⟨hcompat, ?_, proj_split_orthogonal_zmod_comp hkm hml g⟩
  rw [hcompat, ← Matrix.map_mul, hP]

/-- Bridge from `IsotropicInvolutionR d` to `ComplementaryProjectorPair ℝ (Fin (d * 2) → ℝ)`. -/
def isotropicInvolutionProjectorPair {d : ℕ} (K : IsotropicInvolutionR d) :
    ComplementaryProjectorPair ℝ (Fin (d * 2) → ℝ) where
  pCore := Matrix.mulVecLin (projPlus K)
  qRad := Matrix.mulVecLin (projMinus K)
  sum_eq_id := by
    rw [← Matrix.mulVecLin_add, proj_plus_add_minus K, Matrix.mulVecLin_one]
  p_core_idem := by
    change (Matrix.mulVecLin (projPlus K)).comp (Matrix.mulVecLin (projPlus K)) =
      Matrix.mulVecLin (projPlus K)
    rw [← Matrix.mulVecLin_mul, proj_plus_idemp K]

/-- Two-fold and three-fold deflation of any `IsotropicInvolutionR d` projector pair. -/
theorem isotropic_involution_multi_mode_deflation {d : ℕ} (K : IsotropicInvolutionR d) :
    let C := isotropicInvolutionProjectorPair K
    C.qRad.comp C.pCore = 0 ∧
      (twoFoldCoreProjector C).comp (twoFoldCoreProjector C) = twoFoldCoreProjector C ∧
      (threeFoldCoreProjector C).comp (threeFoldCoreProjector C) = threeFoldCoreProjector C :=
  ⟨q_rad_comp_p_core _, two_fold_core_idem _, three_fold_core_idem _⟩

end OzakiIICRTAndDivisibilityTower

section NoncommutativityWitnesses

/-- Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨witnessSympM4, witnessSympMMP4, ?_⟩
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 2) h
  norm_num [witnessSympM4, witnessSympMMP4, Matrix.mul_apply, Fin.sum_univ_four] at h22

/-- Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

#print axioms q_rad_eq_id_sub_p_core
#print axioms q_rad_comp_p_core
#print axioms p_core_comp_q_rad
#print axioms q_rad_idem
#print axioms ring_q_rad_eq_one_sub_p_core
#print axioms ring_q_rad_mul_p_core
#print axioms ring_p_core_mul_q_rad
#print axioms two_fold_core_idem
#print axioms three_fold_core_idem
#print axioms two_fold_annihilates_left_rad
#print axioms two_fold_annihilates_right_rad
#print axioms two_fold_comp_rad_left
#print axioms two_fold_comp_rad_right
#print axioms three_fold_annihilates_first_rad
#print axioms three_fold_annihilates_second_rad
#print axioms three_fold_annihilates_third_rad
#print axioms three_fold_annihilates_any_rad_factor
#print axioms kronecker_two_fold_idem
#print axioms kronecker_two_fold_comp_rad_left
#print axioms kronecker_two_fold_comp_rad_right
#print axioms kronecker_three_fold_idem
#print axioms kronecker_three_fold_comp_rad_first
#print axioms kronecker_three_fold_comp_rad_second
#print axioms kronecker_three_fold_comp_rad_third
#print axioms symplectic_witness_is_drazin_two
#print axioms symplectic_witness_not_drazin_one
#print axioms symplectic_witness_skew_symplectic
#print axioms symplectic_witness_drazin_proj_oblique
#print axioms symplectic_witness_drazin_ne_mp
#print axioms IndexTwoDrazinSystem.index_two_radical_sq_comp
#print axioms IndexTwoDrazinSystem.p_core_comm_m_op
#print axioms IndexTwoDrazinSystem.index_two_two_fold_core_idem
#print axioms IndexTwoDrazinSystem.index_two_three_fold_core_idem
#print axioms IndexTwoDrazinSystem.index_two_two_fold_annihilates_left_rad
#print axioms IndexTwoDrazinSystem.index_two_two_fold_annihilates_right_rad
#print axioms IndexTwoDrazinSystem.index_two_three_fold_annihilates_any_rad
#print axioms block_shifted_det_eq_mul_schur
#print axioms block_char_det_zero_iff_schur_det_zero
#print axioms block_eigen_elimination_unique
#print axioms block_eigen_iff_schur_eigen
#print axioms crt_scaled_coupling_exact
#print axioms crt_coupling_matrix_unique
#print axioms projector_idempotent_descends_to_zmod
#print axioms zmod_projector_divisibility_compat
#print axioms isotropic_involution_multi_mode_deflation
#print axioms mat2_real_noncomm_witness
#print axioms mat4_real_noncomm_witness
#print axioms mat2_int_noncomm_witness

end InfoGeometry.PureMath.MultiModeDrazinSchurCRT

end noncomputable section
