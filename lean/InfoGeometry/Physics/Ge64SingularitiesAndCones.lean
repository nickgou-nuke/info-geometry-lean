/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace Ge64SingularitiesAndCones

open Matrix
open scoped ComplexOrder

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

private theorem isUnit_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro u v huv
    have hsub : M *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.toLin'_apply] using huv)
    exact sub_eq_zero.mp (h (u - v) hsub)
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let Minv : Matrix (Fin n) (Fin n) ℂ := fun i j => (e.symm (Pi.single j 1)) i
  have hMinv_mulVec : ∀ w : Fin n → ℂ, Minv *ᵥ w = e.symm w := by
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have he : e.symm w = ∑ j : Fin n, w j • e.symm (Pi.single j (1 : ℂ)) := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
    ext i
    rw [he]
    simp only [Matrix.mulVec, dotProduct, Minv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 : M * Minv = 1 := by
    ext i j
    have hcol : (M * Minv) *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hMinv_mulVec]
      exact e.apply_symm_apply (Pi.single j (1 : ℂ))
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi
  have h2 : Minv * M = 1 := by
    ext i j
    have hcol : (Minv * M) *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hMinv_mulVec]
      exact e.symm_apply_apply (Pi.single j (1 : ℂ))
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi
  exact ⟨⟨M, Minv, h1, h2⟩, rfl⟩

section DrazinCoreAndJordanCrossing

structure IsDrazinInverse {n : Type*} [Fintype n] [DecidableEq n]
    (M D : Matrix n n ℂ) (k : ℕ) : Prop where
  comm : M * D = D * M
  outer : D * M * D = D
  core_abs : M ^ (k + 1) * D = M ^ k

private theorem drazin_pow_absorb {n : Type*} [Fintype n] [DecidableEq n]
    {M D : Matrix n n ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) (r : ℕ) :
    M ^ (k + r + 1) * D = M ^ (k + r) := by
  induction r with
  | zero => simpa using hD.core_abs
  | succ r ih =>
      calc M ^ (k + (r + 1) + 1) * D
          = M * (M ^ (k + r + 1) * D) := by
              rw [show k + (r + 1) + 1 = 1 + (k + r + 1) by omega,
                pow_add M 1 (k + r + 1), pow_one, Matrix.mul_assoc]
        _ = M * M ^ (k + r) := by rw [ih]
        _ = M ^ (k + (r + 1)) := by
              rw [show k + (r + 1) = 1 + (k + r) by omega,
                pow_add M 1 (k + r), pow_one]

private theorem drazin_outer_pow {n : Type*} [Fintype n] [DecidableEq n]
    {M D : Matrix n n ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) : ∀ j : ℕ, D ^ (j + 1) * M ^ j = D := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      calc D ^ (j + 1 + 1) * M ^ (j + 1)
          = (D ^ (j + 1) * D) * (M * M ^ j) := by
              rw [pow_succ D (j + 1), pow_succ' M j]
        _ = D ^ j * (D * (D * M)) * M ^ j := by
              rw [pow_succ D j]; simp only [Matrix.mul_assoc]
        _ = D ^ j * (D * (M * D)) * M ^ j := by rw [hD.comm]
        _ = D ^ j * ((D * M * D) * M ^ j) := by simp only [Matrix.mul_assoc]
        _ = D ^ (j + 1) * M ^ j := by
              rw [hD.outer, pow_succ D j, Matrix.mul_assoc]
        _ = D := ih

theorem isDrazinInverse_unique {n : Type*} [Fintype n] [DecidableEq n]
    {M D₁ D₂ : Matrix n n ℂ} {k₁ k₂ : ℕ}
    (h₁ : IsDrazinInverse M D₁ k₁) (h₂ : IsDrazinInverse M D₂ k₂) : D₁ = D₂ := by
  let m : ℕ := max k₁ k₂
  have hm₁ : M ^ (m + 1) * D₁ = M ^ m := by
    have hk : k₁ + (m - k₁) = m := Nat.add_sub_cancel' (le_max_left k₁ k₂)
    simpa [hk] using drazin_pow_absorb h₁ (m - k₁)
  have hm₂ : M ^ (m + 1) * D₂ = M ^ m := by
    have hk : k₂ + (m - k₂) = m := Nat.add_sub_cancel' (le_max_right k₁ k₂)
    simpa [hk] using drazin_pow_absorb h₂ (m - k₂)
  have hcomm₁ : Commute M D₁ := h₁.comm
  have hcomm₂ : Commute M D₂ := h₂.comm
  have hD₁M : D₁ = M ^ m * D₁ ^ (m + 1) := by
    have hc := (hcomm₁.pow_left m).pow_right (m + 1)
    rw [hc.eq]
    exact (drazin_outer_pow h₁ m).symm
  have h₁₂ : D₁ = D₂ * M * D₁ := by
    calc D₁ = M ^ m * D₁ ^ (m + 1) := hD₁M
      _ = (M ^ (m + 1) * D₂) * D₁ ^ (m + 1) := by rw [hm₂]
      _ = (D₂ * M ^ (m + 1)) * D₁ ^ (m + 1) := by rw [(hcomm₂.pow_left (m + 1)).eq]
      _ = D₂ * (M * (M ^ m * D₁ ^ (m + 1))) := by
            rw [pow_succ']; simp only [Matrix.mul_assoc]
      _ = D₂ * M * D₁ := by rw [← hD₁M, ← Matrix.mul_assoc]
  have h₂₁ : D₂ = D₂ * M * D₁ := by
    calc D₂ = D₂ ^ (m + 1) * M ^ m := (drazin_outer_pow h₂ m).symm
      _ = D₂ ^ (m + 1) * (M ^ (m + 1) * D₁) := by rw [hm₁]
      _ = ((D₂ ^ (m + 1) * M ^ m) * M) * D₁ := by
            rw [pow_succ M m]; simp only [Matrix.mul_assoc]
      _ = D₂ * M * D₁ := by rw [drazin_outer_pow h₂ m]
  exact h₁₂.trans h₂₁.symm

theorem isDrazinInverse_of_nilpotent {n : ℕ} {N : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hN : N ^ k = 0) : IsDrazinInverse N 0 k where
  comm := by simp
  outer := by simp
  core_abs := by simp [hN]

theorem isDrazinInverse_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    IsDrazinInverse A A⁻¹ 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  exact
    { comm := hAAinv.trans hAinvA.symm
      outer := by rw [hAinvA, Matrix.one_mul]
      core_abs := by simpa using hAAinv }

theorem isDrazinInverse_coreNilpotent_block {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnit A)
    {N : Matrix (Fin p) (Fin p) ℂ} {k : ℕ} (hN : N ^ k = 0) :
    IsDrazinInverse (Matrix.fromBlocks A 0 0 N) (Matrix.fromBlocks A⁻¹ 0 0 0) k := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hpow : ∀ r : ℕ, (Matrix.fromBlocks A 0 0 N) ^ r = Matrix.fromBlocks (A ^ r) 0 0 (N ^ r) := by
    intro r
    induction r with
    | zero => simp [Matrix.fromBlocks_one]
    | succ r ih =>
        rw [pow_succ, ih, Matrix.fromBlocks_multiply]
        simp [pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hAAinv, hAinvA]
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hAinvA]
  · rw [hpow (k + 1), hpow k, Matrix.fromBlocks_multiply]
    simp [pow_succ, Matrix.mul_assoc, hAAinv, hN]

def drazinCoreProj {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * D

def drazinRadical {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * (1 - drazinCoreProj M D)

theorem drazinCoreProj_idempotent {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) :
    drazinCoreProj M D * drazinCoreProj M D = drazinCoreProj M D := by
  unfold drazinCoreProj
  calc (M * D) * (M * D) = M * (D * M * D) := by simp only [Matrix.mul_assoc]
    _ = M * D := by rw [hD.outer]

theorem drazinCoreProj_comm_M {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) :
    Commute M (drazinCoreProj M D) := by
  unfold Commute SemiconjBy drazinCoreProj
  calc M * (M * D) = M * (D * M) := by rw [hD.comm]
    _ = (M * D) * M := (Matrix.mul_assoc _ _ _).symm

section DrazinExpSection

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem drazinCoreProj_comm_exp {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) (t : ℂ) :
    Commute (NormedSpace.exp (t • M)) (drazinCoreProj M D) :=
  ((drazinCoreProj_comm_M hD).smul_left t).exp_left

end DrazinExpSection

theorem drazinCore_radical_split {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) :
    M = M * drazinCoreProj M D + drazinRadical M D := by
  unfold drazinRadical
  rw [Matrix.mul_sub, Matrix.mul_one]
  abel

theorem drazinCore_radical_ortho {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) :
    drazinCoreProj M D * drazinRadical M D = 0 ∧
      drazinRadical M D * drazinCoreProj M D = 0 := by
  have hP := drazinCoreProj_idempotent hD
  have hcomm := (drazinCoreProj_comm_M hD).eq
  constructor
  · unfold drazinRadical
    calc drazinCoreProj M D * (M * (1 - drazinCoreProj M D))
        = (drazinCoreProj M D * M) * (1 - drazinCoreProj M D) := (Matrix.mul_assoc _ _ _).symm
      _ = (M * drazinCoreProj M D) * (1 - drazinCoreProj M D) := by rw [← hcomm]
      _ = M * (drazinCoreProj M D - drazinCoreProj M D * drazinCoreProj M D) := by
            rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hP, sub_self, Matrix.mul_zero]
  · unfold drazinRadical
    calc (M * (1 - drazinCoreProj M D)) * drazinCoreProj M D
        = M * (drazinCoreProj M D - drazinCoreProj M D * drazinCoreProj M D) := by
            rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [hP, sub_self, Matrix.mul_zero]

theorem drazinRadical_nilpotent {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hk : 0 < k) (hD : IsDrazinInverse M D k) :
    (drazinRadical M D) ^ k = 0 := by
  have hP := drazinCoreProj_idempotent hD
  have hpow : ∀ r : ℕ, 0 < r →
      (drazinRadical M D) ^ r = M ^ r * (1 - drazinCoreProj M D) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
        cases r with
        | zero => simp [drazinRadical]
        | succ r =>
            have ih' := ih (Nat.succ_pos r)
            rw [pow_succ, ih']
            have hcomm1 : Commute M (1 - drazinCoreProj M D) :=
              (Commute.one_right M).sub_right (drazinCoreProj_comm_M hD)
            have hidem : (1 - drazinCoreProj M D) * (1 - drazinCoreProj M D) =
                1 - drazinCoreProj M D := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
              abel
            calc M ^ (r + 1) * (1 - drazinCoreProj M D) * (M * (1 - drazinCoreProj M D))
                = M ^ (r + 1) * ((1 - drazinCoreProj M D) * M) * (1 - drazinCoreProj M D) := by
                    simp only [Matrix.mul_assoc]
              _ = M ^ (r + 1) * (M * (1 - drazinCoreProj M D)) * (1 - drazinCoreProj M D) := by
                    rw [hcomm1.eq]
              _ = (M ^ (r + 1) * M) * ((1 - drazinCoreProj M D) * (1 - drazinCoreProj M D)) := by
                    simp only [Matrix.mul_assoc]
              _ = M ^ (r + 2) * (1 - drazinCoreProj M D) := by
                    rw [hidem, ← pow_succ]
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k =>
      rw [hpow (k + 1) (Nat.succ_pos k), Matrix.mul_sub, Matrix.mul_one]
      unfold drazinCoreProj
      rw [← Matrix.mul_assoc, ← pow_succ, hD.core_abs, sub_self]

def drazinSchurComplement {m p : ℕ} (D₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin p) ℂ) (C : Matrix (Fin p) (Fin m) ℂ)
    (D : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  D - C * D₀ * B

theorem drazinSchur_invertible_block_factorization {m p : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnit A₀)
    (B : Matrix (Fin m) (Fin p) ℂ) (C : Matrix (Fin p) (Fin m) ℂ)
    (D : Matrix (Fin p) (Fin p) ℂ) :
    Matrix.fromBlocks A₀ B C D =
      Matrix.fromBlocks 1 0 (C * A₀⁻¹) 1 *
        Matrix.fromBlocks A₀ 0 0 (drazinSchurComplement A₀⁻¹ B C D) *
        Matrix.fromBlocks 1 (A₀⁻¹ * B) 0 1 := by
  have hdet : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA
  have hAAinv : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ hdet
  have hAinvA : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul A₀ hdet
  have hB : A₀ * A₀⁻¹ * B = B := by rw [hAAinv, Matrix.one_mul]
  have hB' : A₀ * (A₀⁻¹ * B) = B := by rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have hC : C * A₀⁻¹ * A₀ = C := by rw [Matrix.mul_assoc, hAinvA, Matrix.mul_one]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, hB'.symm, hC.symm, ?_⟩
  unfold drazinSchurComplement
  calc D = C * A₀⁻¹ * B + (D - C * A₀⁻¹ * B) := by abel
    _ = C * A₀⁻¹ * (A₀ * A₀⁻¹ * B) + (D - C * A₀⁻¹ * B) := by rw [hB]
    _ = (C * A₀⁻¹ * A₀) * (A₀⁻¹ * B) + (D - C * A₀⁻¹ * B) := by
          simp only [Matrix.mul_assoc]

def newtonSchulzStep {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X * ((2 : ℂ) • 1 - A * X)

def newtonSchulzIter {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => X₀
  | m + 1 => newtonSchulzStep A (newtonSchulzIter A X₀ m)

theorem newtonSchulz_quadratic_residual {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) :
    1 - A * newtonSchulzStep A X = (1 - A * X) ^ 2 := by
  unfold newtonSchulzStep
  have h1 : 1 - A * (X * ((2 : ℂ) • 1 - A * X)) =
      1 - (2 : ℂ) • (A * X) + (A * X) * (A * X) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h2 : (1 - A * X) ^ 2 = 1 - (2 : ℂ) • (A * X) + (A * X) * (A * X) := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, two_smul]
    abel
  rw [h1, h2]

theorem newtonSchulzIter_residual {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    1 - A * newtonSchulzIter A X₀ m = (1 - A * X₀) ^ (2 ^ m) := by
  induction m with
  | zero => simp [newtonSchulzIter]
  | succ m ih =>
      rw [newtonSchulzIter, newtonSchulz_quadratic_residual, ih, ← pow_mul,
        ← pow_succ]

def drazinNewtonSchulzStep {n : ℕ} (P M X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  X * ((2 : ℂ) • P - M * X)

def drazinNewtonSchulzIter {n : ℕ} (P M X₀ : Matrix (Fin n) (Fin n) ℂ) :
    ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => X₀
  | m + 1 => drazinNewtonSchulzStep P M (drazinNewtonSchulzIter P M X₀ m)

theorem drazinNewtonSchulz_invariants {n : ℕ}
    {P M X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hP2 : P * P = P) (hPM : P * M = M) (hMP : M * P = M)
    (hPX₀ : P * X₀ = X₀) (hX₀P : X₀ * P = X₀) (hMX₀ : M * X₀ = X₀ * M) (m : ℕ) :
    let X := drazinNewtonSchulzIter P M X₀ m
    P * X = X ∧ X * P = X ∧ M * X = X * M ∧ P - M * X = (P - M * X₀) ^ (2 ^ m) := by
  induction m with
  | zero =>
      simp [drazinNewtonSchulzIter, hPX₀, hX₀P, hMX₀]
  | succ m ih =>
      rcases ih with ⟨hPX, hXP, hMX, hres⟩
      change P * drazinNewtonSchulzStep P M (drazinNewtonSchulzIter P M X₀ m) = _ ∧ _
      set X := drazinNewtonSchulzIter P M X₀ m
      have hPX_step : P * drazinNewtonSchulzStep P M X = drazinNewtonSchulzStep P M X := by
        unfold drazinNewtonSchulzStep
        rw [← Matrix.mul_assoc, hPX]
      have hXP_step : drazinNewtonSchulzStep P M X * P = drazinNewtonSchulzStep P M X := by
        unfold drazinNewtonSchulzStep
        rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, hP2, Matrix.mul_assoc, hXP]
      have hMX_step : M * drazinNewtonSchulzStep P M X = drazinNewtonSchulzStep P M X * M := by
        unfold drazinNewtonSchulzStep
        calc M * (X * ((2 : ℂ) • P - M * X))
            = (X * M) * ((2 : ℂ) • P - M * X) := by rw [← Matrix.mul_assoc, hMX]
          _ = X * ((2 : ℂ) • (M * P) - M * (M * X)) := by
                rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul]
          _ = X * ((2 : ℂ) • (P * M) - (M * X) * M) := by
                rw [hMP, hPM]
                have hMMX : M * (M * X) = (M * X) * M := by
                  nth_rw 1 [hMX]
                  rw [← Matrix.mul_assoc]
                rw [hMMX]
          _ = X * (((2 : ℂ) • P - M * X) * M) := by
                rw [Matrix.sub_mul, Matrix.smul_mul]
          _ = (X * ((2 : ℂ) • P - M * X)) * M := by rw [Matrix.mul_assoc]
      have hres_step : P - M * drazinNewtonSchulzStep P M X = (P - M * X) ^ 2 := by
        unfold drazinNewtonSchulzStep
        have hstep : M * (X * ((2 : ℂ) • P - M * X)) =
            (2 : ℂ) • (M * X) - (M * X) * (M * X) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
            hXP, ← Matrix.mul_assoc M X (M * X), ← Matrix.mul_assoc (M * X) M X]
        have hsq : (P - M * X) ^ 2 = P - (2 : ℂ) • (M * X) + (M * X) * (M * X) := by
          rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2,
            Matrix.mul_assoc M X P, hXP, ← Matrix.mul_assoc P M X, hPM, two_smul]
          abel
        rw [hstep, hsq]
        abel
      refine ⟨hPX_step, hXP_step, hMX_step, ?_⟩
      dsimp only [drazinNewtonSchulzIter]
      rw [hres_step, hres, ← pow_mul, ← pow_succ]

def jordan2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

def jordan2MP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

theorem jordan2_index2 :
    jordan2 ≠ 0 ∧ jordan2 * jordan2 = 0 ∧
      jordan2 *ᵥ ![1, 0] = 0 ∧ jordan2 *ᵥ ![0, 1] = ![1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [jordan2] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem jordan2_drazin_zero : IsDrazinInverse jordan2 0 2 :=
  isDrazinInverse_of_nilpotent (by rw [sq]; exact jordan2_index2.2.1)

theorem jordan2_moorePenrose_axioms :
    jordan2 * jordan2MP * jordan2 = jordan2 ∧
      jordan2MP * jordan2 * jordan2MP = jordan2MP ∧
      (jordan2 * jordan2MP)ᴴ = jordan2 * jordan2MP ∧
      (jordan2MP * jordan2)ᴴ = jordan2MP * jordan2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [jordan2, jordan2MP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem jordan2_moorePenrose_noncomm :
    jordan2 * (jordan2 * jordan2MP) ≠ (jordan2 * jordan2MP) * jordan2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h01

section JordanExpSection

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem jordan2_exp_exact (t : ℂ) :
    NormedSpace.exp (t • jordan2) = 1 + t • jordan2 := by
  have hexp : NormedSpace.exp (t • jordan2) =
      ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • (t • jordan2) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) (t • jordan2)
  have hsq : (t • jordan2) ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, jordan2_index2.2.1, smul_zero, smul_zero]
  have hzero : ∀ n : ℕ, n ∉ Finset.range 2 →
      ((Nat.factorial n : ℂ)⁻¹) • (t • jordan2) ^ n = 0 := by
    intro n hn
    have hge : 2 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    have hpow : (t • jordan2) ^ n = 0 := by
      rw [← Nat.add_sub_cancel' hge, pow_add, hsq, Matrix.zero_mul]
    rw [hpow, smul_zero]
  rw [hexp, tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem jordan2_exp_moorePenrose_noncomm {t : ℂ} (ht : t ≠ 0) :
    NormedSpace.exp (t • jordan2) * (jordan2 * jordan2MP) ≠
      (jordan2 * jordan2MP) * NormedSpace.exp (t • jordan2) := by
  rw [jordan2_exp_exact t]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ht h01.symm

end JordanExpSection

end DrazinCoreAndJordanCrossing

section PauliHorizonAndDikinBarrier

def kleinQuadric (p01 p02 p03 p12 p13 p23 : ℝ) : ℝ :=
  p01 * p23 - p02 * p13 + p03 * p12

theorem bruhatInfinityLightcone_singular_locus (p01 p02 p03 p12 p13 : ℝ) :
    kleinQuadric p01 p02 p03 p12 p13 0 = p03 * p12 - p02 * p13 ∧
      ((0 : ℝ) = 0 ∧ p01 = p01 →
        (p12 = 0 ∧ -p13 = 0 ∧ p03 = 0 ∧ -p02 = 0 ↔
          p02 = 0 ∧ p03 = 0 ∧ p12 = 0 ∧ p13 = 0)) := by
  refine ⟨by unfold kleinQuadric; ring, fun _ => ?_⟩
  constructor
  · rintro ⟨h12, h13, h03, h02⟩
    exact ⟨by linarith, h03, h12, by linarith⟩
  · rintro ⟨h02, h03, h12, h13⟩
    exact ⟨h12, by linarith, h03, by linarith⟩

def pauliHerm (r0 r1 r2 r3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r0 + r3 : ℂ), (r1 - Complex.I * r2); (r1 + Complex.I * r2), (r0 - r3 : ℂ)]

theorem pauliHerm_isHermitian (r0 r1 r2 r3 : ℝ) :
    (pauliHerm r0 r1 r2 r3).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliHerm, Matrix.conjTranspose_apply, ← sub_eq_add_neg]

def minkNorm (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

def minkInner (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

theorem pauliHerm_det (r0 r1 r2 r3 : ℝ) :
    (pauliHerm r0 r1 r2 r3).det = ((r0 ^ 2 - r1 ^ 2 - r2 ^ 2 - r3 ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [pauliHerm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  push_cast
  calc ((r0 : ℂ) + r3) * (r0 - r3) - (r1 - Complex.I * r2) * (r1 + Complex.I * r2)
      = (r0 ^ 2 - r3 ^ 2 - r1 ^ 2) + (Complex.I ^ 2) * r2 ^ 2 := by ring
    _ = r0 ^ 2 - r1 ^ 2 - r2 ^ 2 - r3 ^ 2 := by rw [Complex.I_sq]; ring

theorem one_sub_pauliHerm_det (r0 r1 r2 r3 : ℝ) :
    (1 - pauliHerm r0 r1 r2 r3).det =
      (((1 - r0) ^ 2 - r1 ^ 2 - r2 ^ 2 - r3 ^ 2 : ℝ) : ℂ) := by
  have hmat : 1 - pauliHerm r0 r1 r2 r3 = pauliHerm (1 - r0) (-r1) (-r2) (-r3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliHerm] <;> ring
  rw [hmat, pauliHerm_det]
  congr 1
  ring

theorem pauliHorizon_crossing_celestialSphere (r0 r1 r2 r3 : ℝ) :
    ((pauliHerm r0 r1 r2 r3).det = 0 ∧ (1 - pauliHerm r0 r1 r2 r3).det = 0) ↔
      (2 * r0 - 1 = 0 ∧ 4 * r1 ^ 2 + 4 * r2 ^ 2 + 4 * r3 ^ 2 - 1 = 0) := by
  rw [pauliHerm_det, one_sub_pauliHerm_det, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    have hr0 : 2 * r0 - 1 = 0 := by linarith
    have hr : r0 = 1 / 2 := by linarith
    rw [hr] at h0
    exact ⟨hr0, by linarith⟩
  · rintro ⟨hr0, hsph⟩
    have hr : r0 = 1 / 2 := by linarith
    rw [hr]
    constructor <;> linarith

theorem celestialSphere_is_pureProjector (r0 r1 r2 r3 : ℝ)
    (hdet0 : (pauliHerm r0 r1 r2 r3).det = 0)
    (hdet1 : (1 - pauliHerm r0 r1 r2 r3).det = 0) :
    pauliHerm r0 r1 r2 r3 * pauliHerm r0 r1 r2 r3 = pauliHerm r0 r1 r2 r3 := by
  obtain ⟨hr0, hsph⟩ := (pauliHorizon_crossing_celestialSphere r0 r1 r2 r3).mp ⟨hdet0, hdet1⟩
  have hr : r0 = 1 / 2 := by linarith
  have hnorm : r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 1 / 4 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliHerm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hr] <;> push_cast
  · calc ((1 / 2 : ℂ) + r3) * ((1 / 2 : ℂ) + r3) +
          (r1 - Complex.I * r2) * (r1 + Complex.I * r2)
        = (1 / 4 : ℂ) + r3 + (r1 ^ 2 + r3 ^ 2 - (Complex.I ^ 2) * r2 ^ 2) := by ring
      _ = (1 / 4 : ℂ) + r3 + ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
      _ = (1 / 2 : ℂ) + r3 := by rw [hnorm]; push_cast; ring
  · ring
  · ring
  · calc (r1 + Complex.I * r2) * (r1 - Complex.I * r2) +
          ((1 / 2 : ℂ) - r3) * ((1 / 2 : ℂ) - r3)
        = (1 / 4 : ℂ) - r3 + (r1 ^ 2 + r3 ^ 2 - (Complex.I ^ 2) * r2 ^ 2) := by ring
      _ = (1 / 4 : ℂ) - r3 + ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
      _ = (1 / 2 : ℂ) - r3 := by rw [hnorm]; push_cast; ring

def splitDoubledQuadric (x y : Fin 4 → ℝ) : ℝ :=
  minkNorm x - minkNorm y

theorem splitDoubledQuadric_real_slice (x : Fin 4 → ℝ) :
    splitDoubledQuadric x 0 = minkNorm x := by
  simp [splitDoubledQuadric, minkNorm]

theorem splitDoubledQuadric_diagonal_sheets (x : Fin 4 → ℝ) :
    splitDoubledQuadric x x = 0 ∧ splitDoubledQuadric x (-x) = 0 := by
  unfold splitDoubledQuadric minkNorm
  simp only [Pi.neg_apply]
  constructor <;> ring

theorem complexifiedDoubledNull_real_crossing (x y : Fin 4 → ℝ) :
    let X := pauliHerm (x 0) (x 1) (x 2) (x 3)
    let Y := pauliHerm (y 0) (y 1) (y 2) (y 3)
    (X + Complex.I • Y).det =
      ((minkNorm x - minkNorm y : ℝ) : ℂ) + Complex.I * ((2 * minkInner x y : ℝ) : ℂ) ∧
      (y = 0 → ((X + Complex.I • Y).det = 0 ↔ minkNorm x = 0)) := by
  intro X Y
  have hdet : (X + Complex.I • Y).det =
      ((minkNorm x - minkNorm y : ℝ) : ℂ) + Complex.I * ((2 * minkInner x y : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp [X, Y, pauliHerm, minkNorm, minkInner]
    ring_nf
    simp [Complex.I_sq]
    ring
  refine ⟨hdet, fun hy => ?_⟩
  subst hy
  rw [hdet]
  have hm0 : minkNorm 0 = 0 := by simp [minkNorm]
  have hi0 : minkInner x 0 = 0 := by simp [minkInner]
  rw [hm0, hi0, sub_zero, mul_zero, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.ofReal_eq_zero]

def pauliBarrierScalar (x : ℝ) : ℝ :=
  -Real.log x - Real.log (1 - x)

theorem pauliBarrierScalar_order1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt pauliBarrierScalar (-x⁻¹ + (1 - x)⁻¹) x := by
  have h1 : HasDerivAt (fun y => -Real.log y) (-x⁻¹) x :=
    (Real.hasDerivAt_log hx0.ne').neg
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => -Real.log (1 - y)) (-((1 - x)⁻¹ * (-1))) x :=
    ((Real.hasDerivAt_log (sub_pos.mpr hx1).ne').comp x hsub).neg
  have hsum : HasDerivAt (fun y => -Real.log y + -Real.log (1 - y))
      (-x⁻¹ + -((1 - x)⁻¹ * (-1))) x := h1.add h2
  have hfn : pauliBarrierScalar = fun y => -Real.log y + -Real.log (1 - y) := by
    funext y; unfold pauliBarrierScalar; ring
  rw [hfn]
  exact hsum.congr_deriv (by ring)

theorem pauliBarrierScalar_order2 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => -y⁻¹ + (1 - y)⁻¹) (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx0.ne').neg
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-((1 - x) ^ 2)⁻¹ * (-1)) x :=
    (hasDerivAt_inv (sub_pos.mpr hx1).ne').comp x hsub
  exact (h1.add h2).congr_deriv (by
    field_simp [hx0.ne', (sub_pos.mpr hx1).ne'])

theorem pauliBarrierScalar_order3 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => y⁻¹ ^ 2 + (1 - y)⁻¹ ^ 2)
      (-2 * x⁻¹ ^ 3 + 2 * (1 - x)⁻¹ ^ 3) x := by
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have h1 : HasDerivAt (fun y : ℝ => y⁻¹ ^ 2) (-2 * x⁻¹ ^ 3) x :=
    ((hasDerivAt_inv hx0.ne').pow 2).congr_deriv (by
      norm_num; field_simp [hx0.ne'])
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => (1 - y)⁻¹ ^ 2) (2 * (1 - x)⁻¹ ^ 3) x :=
    ((hsub.inv hne).pow 2).congr_deriv (by
      norm_num; field_simp [hne])
  exact h1.add h2

theorem pauliBarrierScalar_tendsto_zero :
    Filter.Tendsto pauliBarrierScalar (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun x : ℝ => -Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Filter.Tendsto (fun x : ℝ => -Real.log (1 - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => 1 - x) (nhds (0 : ℝ)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub Filter.tendsto_id
    have hlog : Filter.Tendsto (fun x : ℝ => -Real.log (1 - x)) (nhds (0 : ℝ))
        (nhds (-Real.log 1)) := by
      have h0 : Filter.Tendsto (fun x : ℝ => 1 - x) (nhds (0 : ℝ)) (nhds 1) := by
        simpa using hsub
      exact ((Real.continuousAt_log (by norm_num)).tendsto.comp h0).neg
    have hlog' : Filter.Tendsto (fun x : ℝ => -Real.log (1 - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Real.log_one] using hlog.mono_left nhdsWithin_le_nhds
    exact hlog'
  have hfn : pauliBarrierScalar = fun x => -Real.log x + -Real.log (1 - x) := by
    funext x; unfold pauliBarrierScalar; ring
  rw [hfn]
  exact h1.atTop_add h2

theorem pauliBarrierScalar_tendsto_one :
    Filter.Tendsto pauliBarrierScalar (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun x : ℝ => 1 - x)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Filter.Tendsto (fun x : ℝ => 1 - x) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
        tendsto_const_nhds.sub Filter.tendsto_id
      simpa using ht.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => Set.mem_Ioi.mpr (sub_pos.mpr hx)
  have h2 : Filter.Tendsto (fun x : ℝ => -Real.log (1 - x))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hsub
  have h1 : Filter.Tendsto (fun x : ℝ => -Real.log x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ => -Real.log x) (nhds (1 : ℝ))
        (nhds (-Real.log 1)) :=
      (Real.continuousAt_log (by norm_num)).tendsto.neg
    simpa [Real.log_one] using hlog.mono_left nhdsWithin_le_nhds
  have hfn : pauliBarrierScalar = fun x => -Real.log x + -Real.log (1 - x) := by
    funext x; unfold pauliBarrierScalar; ring
  rw [hfn]
  exact h1.add_atTop h2

private theorem lagrange_cauchy_schwarz {n : ℕ} (u w : Fin n → ℂ) :
    Complex.normSq (∑ i : Fin n, star (u i) * w i) ≤
      (∑ i : Fin n, Complex.normSq (u i)) * (∑ i : Fin n, Complex.normSq (w i)) := by
  have hdiff : ((∑ i : Fin n, Complex.normSq (u i)) * (∑ j : Fin n, Complex.normSq (w j)) -
      Complex.normSq (∑ i : Fin n, star (u i) * w i) : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (u i * w j - u j * w i) := by
    have hC : (((∑ i : Fin n, Complex.normSq (u i)) * (∑ j : Fin n, Complex.normSq (w j)) -
        Complex.normSq (∑ i : Fin n, star (u i) * w i) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          Complex.normSq (u i * w j - u j * w i) : ℝ) : ℂ) := by
      have hns : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * star z := fun z => by
        rw [RCLike.star_def, Complex.mul_conj]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, hns]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul, star_star]
      rw [Finset.sum_mul]
      have hst : ∀ a b : ℂ, star (a * b) = star a * star b := fun a b => by
        rw [star_mul, mul_comm]
      have hstar_sum : star (∑ j : Fin n, star (u j) * w j) =
          ∑ j : Fin n, u j * star (w j) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hst, star_star]
      simp_rw [hstar_sum]
      simp only [Finset.mul_sum, star_sub, hst, ← Finset.mul_sum]
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
            (u i * w j - u j * w i) * (star (u i) * star (w j) - star (u j) * star (w i))) =
          (∑ i : Fin n, ∑ j : Fin n, (u i * star (u i)) * (w j * star (w j))) +
            (∑ i : Fin n, ∑ j : Fin n, (u j * star (u j)) * (w i * star (w i))) -
            (∑ i : Fin n, ∑ j : Fin n, (star (u i) * w i) * (u j * star (w j))) -
            (∑ i : Fin n, ∑ j : Fin n, (star (u j) * w j) * (u i * star (w i))) := by
        have hterm : ∀ i j : Fin n,
            (u i * w j - u j * w i) * (star (u i) * star (w j) - star (u j) * star (w i)) =
            u i * star (u i) * (w j * star (w j)) + u j * star (u j) * (w i * star (w i)) -
              star (u i) * w i * (u j * star (w j)) -
              star (u j) * w j * (u i * star (w i)) := by
          intro i j; ring
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hswap]
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, u j * star (u j) * (w i * star (w i))) =
          ∑ i : Fin n, ∑ j : Fin n, u i * star (u i) * (w j * star (w j)) :=
        Finset.sum_comm
      have hs2 : (∑ i : Fin n, ∑ j : Fin n, star (u j) * w j * (u i * star (w i))) =
          ∑ i : Fin n, ∑ j : Fin n, star (u i) * w i * (u j * star (w j)) := by
        rw [Finset.sum_comm]
      rw [hs1, hs2]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      have h2sum : ∑ x : Fin n, star (u x) * w x * star (∑ y : Fin n, star (u y) * w y) =
          ∑ x : Fin n, ∑ y : Fin n, star (u x) * w x * u y * star (w y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hs : star (∑ y : Fin n, star (u y) * w y) = ∑ y : Fin n, u y * star (w y) := by
          simp only [RCLike.star_def, map_sum, map_mul, Complex.conj_conj, mul_comm]
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      push_cast
      ring
    exact Complex.ofReal_injective hC
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      Complex.normSq (u i * w j - u j * w i) :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  linarith

def InPauliInterior {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  R.PosDef ∧ (1 - R).PosDef

def pauliHessianMetric {n : ℕ} (R V W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (R⁻¹ * V * R⁻¹ * W + (1 - R)⁻¹ * V * (1 - R)⁻¹ * W).trace.re

def pauliBarrierThirdDeriv {n : ℕ} (R V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (-2 : ℝ) * (R⁻¹ * V * R⁻¹ * V * R⁻¹ * V).trace.re +
    (2 : ℝ) * ((1 - R)⁻¹ * V * (1 - R)⁻¹ * V * (1 - R)⁻¹ * V).trace.re

private theorem posDef_exists_hermitian_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    ∃ S Sinv : Matrix (Fin n) (Fin n) ℂ,
      S.IsHermitian ∧ Sinv.IsHermitian ∧ S * S = A ∧ Sinv * S = 1 ∧ S * Sinv = 1 ∧
        A⁻¹ = Sinv * Sinv := by
  have hAh : A.IsHermitian := hA.1
  let U : Matrix (Fin n) (Fin n) ℂ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let d : Fin n → ℝ := hAh.eigenvalues
  have hd : ∀ i : Fin n, 0 < d i := hA.eigenvalues_pos
  have hU1 : Uᴴ * U = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2)
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    have hs := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, d, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  let Dsqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))
  let DsqrtInv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ))
  let S : Matrix (Fin n) (Fin n) ℂ := U * Dsqrt * Uᴴ
  let Sinv : Matrix (Fin n) (Fin n) ℂ := U * DsqrtInv * Uᴴ
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dsqrt, Matrix.conjTranspose_apply]
    · simp [Dsqrt, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hDsqrtInv_herm : DsqrtInvᴴ = DsqrtInv := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [DsqrtInv, Matrix.conjTranspose_apply]
    · simp [DsqrtInv, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S
    dsimp [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDsqrt_herm, Matrix.mul_assoc]
  have hSinv_herm : Sinv.IsHermitian := by
    change Sinvᴴ = Sinv
    dsimp [Sinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDsqrtInv_herm, Matrix.mul_assoc]
  have hSS : S * S = A := by
    have hDD : Dsqrt * Dsqrt = Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
    calc S * S = U * (Dsqrt * (Uᴴ * U) * Dsqrt) * Uᴴ := by
          dsimp [S]; simp only [Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᴴ := by rw [hU1, Matrix.mul_one]
      _ = A := by rw [hDD, ← hspec]
  have hSinvS : Sinv * S = 1 := by
    have hDD : DsqrtInv * Dsqrt = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      have hpos : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one]
    calc Sinv * S = U * (DsqrtInv * (Uᴴ * U) * Dsqrt) * Uᴴ := by
          dsimp [Sinv, S]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hU1, Matrix.mul_one, hDD]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  have hSSinv : S * Sinv = 1 := mul_eq_one_comm.mp hSinvS
  have hAinv : A⁻¹ = Sinv * Sinv := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (Sinv * Sinv) = (S * S) * (Sinv * Sinv) := by rw [hSS]
      _ = S * (S * Sinv) * Sinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, Matrix.mul_one, hSSinv]
  exact ⟨S, Sinv, hS_herm, hSinv_herm, hSS, hSinvS, hSSinv, hAinv⟩

private theorem hermitian_frobenius_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    (M * M).trace.re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := by
  have hMM : M * M = Mᴴ * M := by rw [hM.eq]
  rw [hMM]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private theorem hermitian_quad_le_frobenius {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (u : Fin n → ℂ) :
    |(star u ⬝ᵥ (M *ᵥ u)).re| ≤
      (∑ i : Fin n, Complex.normSq (u i)) * Real.sqrt ((M * M).trace.re) := by
  have hre : (star u ⬝ᵥ (M *ᵥ u)).re ^ 2 ≤ Complex.normSq (star u ⬝ᵥ (M *ᵥ u)) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (star u ⬝ᵥ (M *ᵥ u)).im]
  have hcs1 : Complex.normSq (star u ⬝ᵥ (M *ᵥ u)) ≤
      (∑ i : Fin n, Complex.normSq (u i)) * (∑ i : Fin n, Complex.normSq ((M *ᵥ u) i)) := by
    simpa [dotProduct] using lagrange_cauchy_schwarz u (M *ᵥ u)
  have hcs2 : (∑ i : Fin n, Complex.normSq ((M *ᵥ u) i)) ≤
      (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j)) *
        (∑ j : Fin n, Complex.normSq (u j)) := by
    have hrow : ∀ i : Fin n,
        Complex.normSq ((M *ᵥ u) i) ≤
          (∑ j : Fin n, Complex.normSq (M i j)) * (∑ j : Fin n, Complex.normSq (u j)) := by
      intro i
      have hconj : ∀ j : Fin n, Complex.normSq (star (M i j)) = Complex.normSq (M i j) := by
        intro j; simp [Complex.normSq_conj]
      have hsum : (M *ᵥ u) i = ∑ j : Fin n, star (star (M i j)) * u j := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      calc Complex.normSq (∑ j : Fin n, star (star (M i j)) * u j)
          ≤ (∑ j : Fin n, Complex.normSq (star (M i j))) *
              (∑ j : Fin n, Complex.normSq (u j)) :=
            lagrange_cauchy_schwarz (fun j => star (M i j)) u
        _ = (∑ j : Fin n, Complex.normSq (M i j)) *
              (∑ j : Fin n, Complex.normSq (u j)) := by
            simp_rw [hconj]
    calc (∑ i : Fin n, Complex.normSq ((M *ᵥ u) i))
        ≤ ∑ i : Fin n, (∑ j : Fin n, Complex.normSq (M i j)) *
            (∑ j : Fin n, Complex.normSq (u j)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j)) *
            (∑ j : Fin n, Complex.normSq (u j)) := by
          rw [← Finset.sum_mul]
  rw [← hermitian_frobenius_trace hM] at hcs2
  have hu : 0 ≤ ∑ i : Fin n, Complex.normSq (u i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have htr : 0 ≤ (M * M).trace.re := by
    rw [hermitian_frobenius_trace hM]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hsq : (star u ⬝ᵥ (M *ᵥ u)).re ^ 2 ≤
      ((∑ i : Fin n, Complex.normSq (u i)) * Real.sqrt ((M * M).trace.re)) ^ 2 := by
    calc (star u ⬝ᵥ (M *ᵥ u)).re ^ 2
        ≤ Complex.normSq (star u ⬝ᵥ (M *ᵥ u)) := hre
      _ ≤ (∑ i : Fin n, Complex.normSq (u i)) * (∑ i : Fin n, Complex.normSq ((M *ᵥ u) i)) :=
            hcs1
      _ ≤ (∑ i : Fin n, Complex.normSq (u i)) *
            ((M * M).trace.re * (∑ j : Fin n, Complex.normSq (u j))) :=
            mul_le_mul_of_nonneg_left hcs2 hu
      _ = ((∑ i : Fin n, Complex.normSq (u i)) * Real.sqrt ((M * M).trace.re)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt htr]
            ring
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hu (Real.sqrt_nonneg _))] at hrt

private theorem trace_conj_sq_eq {n : ℕ} (Sinv V : Matrix (Fin n) (Fin n) ℂ) :
    ((Sinv * Sinv) * V * (Sinv * Sinv) * V).trace =
      ((Sinv * V * Sinv) * (Sinv * V * Sinv)).trace := by
  have h1 : (Sinv * Sinv) * V * (Sinv * Sinv) * V = Sinv * (Sinv * V * Sinv * Sinv * V) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Sinv * V * Sinv * Sinv * V) * Sinv = (Sinv * V * Sinv) * (Sinv * V * Sinv) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

private theorem trace_conj_cube_eq {n : ℕ} (Sinv V : Matrix (Fin n) (Fin n) ℂ) :
    ((Sinv * Sinv) * V * (Sinv * Sinv) * V * (Sinv * Sinv) * V).trace =
      ((Sinv * V * Sinv) * (Sinv * V * Sinv) * (Sinv * V * Sinv)).trace := by
  have h1 : (Sinv * Sinv) * V * (Sinv * Sinv) * V * (Sinv * Sinv) * V =
      Sinv * (Sinv * V * Sinv * Sinv * V * Sinv * Sinv * V) := by
    simp only [Matrix.mul_assoc]
  have h2 : (Sinv * V * Sinv * Sinv * V * Sinv * Sinv * V) * Sinv =
      (Sinv * V * Sinv) * (Sinv * V * Sinv) * (Sinv * V * Sinv) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

private theorem posDef_inv_quad_trace_nonneg {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hV : V.IsHermitian) :
    0 ≤ (A⁻¹ * V * A⁻¹ * V).trace.re ∧
      (0 < (A⁻¹ * V * A⁻¹ * V).trace.re ↔ V ≠ 0) := by
  obtain ⟨S, Sinv, hS, hSinv, hSS, hSinvS, hSSinv, hAinv⟩ := posDef_exists_hermitian_sqrt hA
  let M : Matrix (Fin n) (Fin n) ℂ := Sinv * V * Sinv
  have hM : M.IsHermitian := by
    change Mᴴ = M
    dsimp [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSinv.eq, hV.eq, Matrix.mul_assoc]
  have htr_c : (A⁻¹ * V * A⁻¹ * V).trace = (M * M).trace := by
    rw [hAinv]
    exact trace_conj_sq_eq Sinv V
  have htr_eq : (A⁻¹ * V * A⁻¹ * V).trace.re = (M * M).trace.re := by rw [htr_c]
  rw [htr_eq, hermitian_frobenius_trace hM]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _, ?_⟩
  constructor
  · intro hpos hV0
    dsimp [M] at hpos
    rw [hV0] at hpos
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Complex.normSq_zero,
      Finset.sum_const_zero, lt_self_iff_false] at hpos
  · intro hVne
    have hMne : M ≠ 0 := by
      intro hM0
      apply hVne
      calc V = 1 * V * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (S * Sinv) * V * (Sinv * S) := by rw [hSSinv, hSinvS]
        _ = S * M * S := by dsimp [M]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
    have hex : ∃ i j : Fin n, M i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hMne (Matrix.ext h)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hterm : 0 < Complex.normSq (M i₀ j₀) := Complex.normSq_pos.mpr hij₀
    have hrow : Complex.normSq (M i₀ j₀) ≤ ∑ j : Fin n, Complex.normSq (M i₀ j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (M i₀ j)) (Finset.mem_univ j₀)
    have htot : (∑ j : Fin n, Complex.normSq (M i₀ j)) ≤
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (M i j))
        (Finset.mem_univ i₀)
    linarith

private theorem trace_conj_diag_pow_aux {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ) (hU1 : Uᴴ * U = 1) :
    let M := U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ
    (M * M).trace.re = ∑ i : Fin n, lam i ^ 2 ∧
      (M * M * M).trace.re = ∑ i : Fin n, lam i ^ 3 := by
  intro M
  let D := Matrix.diagonal (fun i => (lam i : ℂ))
  let D2 := Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ))
  let D3 := Matrix.diagonal (fun i => ((lam i ^ 3 : ℝ) : ℂ))
  have hM_def : M = U * D * Uᴴ := rfl
  have hMM : M * M = U * D2 * Uᴴ := by
    calc M * M = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hM_def]
      _ = U * (D * (Uᴴ * U) * D) * Uᴴ := by
            rw [← Matrix.mul_assoc (U * D * Uᴴ) (U * D) Uᴴ,
              Matrix.mul_assoc (U * D) Uᴴ (U * D),
              Matrix.mul_assoc U D (Uᴴ * (U * D)),
              ← Matrix.mul_assoc Uᴴ U D,
              ← Matrix.mul_assoc D (Uᴴ * U) D]
      _ = U * D2 * Uᴴ := by
            rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have hdiag2 : Matrix.diagonal (fun i => (lam i : ℂ) * (lam i : ℂ)) = D2 := by
              congr 1; ext i; rw [← Complex.ofReal_mul, ← sq]
            rw [hdiag2]
  have hMMM : M * M * M = U * D3 * Uᴴ := by
    calc M * M * M = (U * D2 * Uᴴ) * (U * D * Uᴴ) := by rw [hMM, hM_def]
      _ = U * (D2 * (Uᴴ * U) * D) * Uᴴ := by
            rw [← Matrix.mul_assoc (U * D2 * Uᴴ) (U * D) Uᴴ,
              Matrix.mul_assoc (U * D2) Uᴴ (U * D),
              Matrix.mul_assoc U D2 (Uᴴ * (U * D)),
              ← Matrix.mul_assoc Uᴴ U D,
              ← Matrix.mul_assoc D2 (Uᴴ * U) D]
      _ = U * D3 * Uᴴ := by
            rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have hdiag3 : Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ) * (lam i : ℂ)) = D3 := by
              congr 1; ext i; push_cast; ring
            rw [hdiag3]
  constructor
  · have htrC : (M * M).trace = D2.trace := by
      rw [hMM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [htrC]
    simp [D2, Matrix.trace, Matrix.diag, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  · have htrC : (M * M * M).trace = D3.trace := by
      rw [hMMM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [htrC]
    simp [D3, Matrix.trace, Matrix.diag, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem posDef_inv_cube_selfConcordant {n : ℕ} {A V : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hV : V.IsHermitian) :
    |(A⁻¹ * V * A⁻¹ * V * A⁻¹ * V).trace.re| ≤
      ((A⁻¹ * V * A⁻¹ * V).trace.re) ^ (3 / 2 : ℝ) := by
  obtain ⟨S, Sinv, hS, hSinv, hSS, hSinvS, hSSinv, hAinv⟩ := posDef_exists_hermitian_sqrt hA
  let M : Matrix (Fin n) (Fin n) ℂ := Sinv * V * Sinv
  have hM : M.IsHermitian := by
    change Mᴴ = M
    dsimp [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSinv.eq, hV.eq, Matrix.mul_assoc]
  have htr2 : (A⁻¹ * V * A⁻¹ * V).trace.re = (M * M).trace.re := by
    rw [hAinv, trace_conj_sq_eq Sinv V]
  have htr3 : (A⁻¹ * V * A⁻¹ * V * A⁻¹ * V).trace.re = (M * M * M).trace.re := by
    rw [hAinv, trace_conj_cube_eq Sinv V]
  let U := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam := hM.eigenvalues
  have hU1 : Uᴴ * U = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2)
  have hspecM : M = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hpair := trace_conj_diag_pow_aux U lam hU1
  have hM2 : (M * M).trace.re = ∑ i : Fin n, lam i ^ 2 := by
    rw [hspecM]; exact hpair.1
  have hM3 : (M * M * M).trace.re = ∑ i : Fin n, lam i ^ 3 := by
    rw [hspecM]; exact hpair.2
  let S2 : ℝ := ∑ i : Fin n, lam i ^ 2
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hterm : ∀ i : Fin n, |lam i ^ 3| ≤ Real.sqrt S2 * lam i ^ 2 := by
    intro i
    have hle : lam i ^ 2 ≤ S2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (lam j)) (Finset.mem_univ i)
    have habs : |lam i| ≤ Real.sqrt S2 := by
      rw [← Real.sqrt_sq_eq_abs (lam i)]
      exact Real.sqrt_le_sqrt hle
    have h3 : |lam i ^ 3| = |lam i| * lam i ^ 2 := by
      rw [pow_succ', abs_mul, abs_sq]
    rw [h3]
    exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
  have hsum : |∑ i : Fin n, lam i ^ 3| ≤ Real.sqrt S2 * S2 := by
    calc |∑ i : Fin n, lam i ^ 3|
        ≤ ∑ i : Fin n, |lam i ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, Real.sqrt S2 * lam i ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = Real.sqrt S2 * S2 := by rw [← Finset.mul_sum]
  have hrpow : Real.sqrt S2 * S2 = S2 ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hS2 (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [htr3, htr2, hM3, hM2]
  exact hsum.trans_eq hrpow

theorem pauliHessianMetric_nonneg {n : ℕ} {R V : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hV : V.IsHermitian) :
    0 ≤ pauliHessianMetric R V V := by
  unfold pauliHessianMetric
  rw [Matrix.trace_add, Complex.add_re]
  exact add_nonneg (posDef_inv_quad_trace_nonneg hR.1 hV).1
    (posDef_inv_quad_trace_nonneg hR.2 hV).1

theorem pauliHessianMetric_pos {n : ℕ} {R V : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hV : V.IsHermitian) (hVne : V ≠ 0) :
    0 < pauliHessianMetric R V V := by
  unfold pauliHessianMetric
  rw [Matrix.trace_add, Complex.add_re]
  have h1 := (posDef_inv_quad_trace_nonneg hR.1 hV).2.mpr hVne
  have h2 := (posDef_inv_quad_trace_nonneg hR.2 hV).1
  exact add_pos_of_pos_of_nonneg h1 h2

theorem pauliBarrier_nesterov_selfConcordant {n : ℕ} {R V : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hV : V.IsHermitian) :
    |pauliBarrierThirdDeriv R V| ≤ 2 * (pauliHessianMetric R V V) ^ (3 / 2 : ℝ) := by
  let a : ℝ := (R⁻¹ * V * R⁻¹ * V).trace.re
  let b : ℝ := ((1 - R)⁻¹ * V * (1 - R)⁻¹ * V).trace.re
  have ha : 0 ≤ a := (posDef_inv_quad_trace_nonneg hR.1 hV).1
  have hb : 0 ≤ b := (posDef_inv_quad_trace_nonneg hR.2 hV).1
  have h1 := posDef_inv_cube_selfConcordant hR.1 hV
  have h2 := posDef_inv_cube_selfConcordant hR.2 hV
  have hsuper : a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) ≤ (a + b) ^ (3 / 2 : ℝ) := by
    have har : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hbr : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hb (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have habr : (a + b) ^ (3 / 2 : ℝ) = (a + b) * Real.sqrt (a + b) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' (add_nonneg ha hb) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [har, hbr, habr]
    have hamgm : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
      have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
      have h1' : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
      have h2' : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
      nlinarith
    have hsq : (a * Real.sqrt a + b * Real.sqrt b) ^ 2 ≤ ((a + b) * Real.sqrt (a + b)) ^ 2 := by
      calc (a * Real.sqrt a + b * Real.sqrt b) ^ 2
          = a ^ 2 * (Real.sqrt a) ^ 2 + b ^ 2 * (Real.sqrt b) ^ 2 +
              a * b * (2 * Real.sqrt a * Real.sqrt b) := by ring
        _ = a ^ 3 + b ^ 3 + a * b * (2 * Real.sqrt a * Real.sqrt b) := by
              rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
        _ ≤ a ^ 3 + b ^ 3 + a * b * (a + b) := by
              gcongr
        _ ≤ (a + b) ^ 3 := by
              have hnon : 0 ≤ 2 * a * b * (a + b) := by positivity
              linarith
        _ = ((a + b) * Real.sqrt (a + b)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb)]; ring
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
  have htri : |pauliBarrierThirdDeriv R V| ≤ 2 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
    unfold pauliBarrierThirdDeriv
    have hlin := abs_add_le
      ((-2 : ℝ) * (R⁻¹ * V * R⁻¹ * V * R⁻¹ * V).trace.re)
      ((2 : ℝ) * ((1 - R)⁻¹ * V * (1 - R)⁻¹ * V * (1 - R)⁻¹ * V).trace.re)
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, show |(2 : ℝ)| = 2 by norm_num] at hlin
    have hbound : 2 * |(R⁻¹ * V * R⁻¹ * V * R⁻¹ * V).trace.re| +
        2 * |((1 - R)⁻¹ * V * (1 - R)⁻¹ * V * (1 - R)⁻¹ * V).trace.re| ≤
        2 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
      linarith [h1, h2]
    exact hlin.trans hbound
  have hhess : pauliHessianMetric R V V = a + b := by
    unfold pauliHessianMetric a b
    rw [Matrix.trace_add, Complex.add_re]
  rw [hhess]
  exact htri.trans (mul_le_mul_of_nonneg_left hsuper (by norm_num))

def dampedDikinStep {n : ℕ} (R Δ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R + ((1 + Real.sqrt (pauliHessianMetric R Δ Δ))⁻¹ : ℂ) • Δ

set_option maxHeartbeats 400000 in
private theorem posDef_add_dikin_shift {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hD : D.IsHermitian) {g : ℝ}
    (hg_ge : (A⁻¹ * D * A⁻¹ * D).trace.re ≤ g) :
    (A + ((1 + Real.sqrt g)⁻¹ : ℂ) • D).PosDef := by
  let α : ℝ := (1 + Real.sqrt g)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg g))
  have hα_lt : α * Real.sqrt g < 1 := by
    dsimp [α]
    have hden : 0 < 1 + Real.sqrt g := by linarith [Real.sqrt_nonneg g]
    rw [inv_mul_lt_iff₀ hden]
    linarith
  obtain ⟨S, Sinv, hS, hSinv, hSS, hSinvS, hSSinv, hAinv⟩ := posDef_exists_hermitian_sqrt hA
  let M : Matrix (Fin n) (Fin n) ℂ := Sinv * D * Sinv
  have hM : M.IsHermitian := by
    change Mᴴ = M
    dsimp [M]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSinv.eq, hD.eq, Matrix.mul_assoc]
  have hM_tr : (M * M).trace.re = (A⁻¹ * D * A⁻¹ * D).trace.re := by
    rw [hAinv, (trace_conj_sq_eq Sinv D).symm]
  have hHerm : (A + (α : ℂ) • D).IsHermitian := by
    change (A + (α : ℂ) • D)ᴴ = A + (α : ℂ) • D
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA.1.eq, hD.eq]
  have hcast : ((α : ℝ) : ℂ) = (1 + (Real.sqrt g : ℂ))⁻¹ := by
    dsimp [α]; push_cast; rfl
  rw [← hcast]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro v hv
  let u : Fin n → ℂ := S *ᵥ v
  have hu : u ≠ 0 := by
    intro hu0
    apply hv
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (Sinv * S) *ᵥ v := by rw [hSinvS]
      _ = Sinv *ᵥ u := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hu0, Matrix.mulVec_zero]
  have hcongr : star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v) =
      star u ⬝ᵥ ((1 + (α : ℂ) • M) *ᵥ u) := by
    have hmat : S * (1 + (α : ℂ) • M) * S = A + (α : ℂ) • D := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hSS, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 1
      congr 1
      dsimp [M]
      calc S * (Sinv * D * Sinv) * S = (S * Sinv) * D * (Sinv * S) := by
            simp only [Matrix.mul_assoc]
        _ = D := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    rw [← hmat]
    dsimp [u]
    rw [Matrix.star_mulVec, hS.eq,
      ← Matrix.mulVec_mulVec v _ S,
      ← Matrix.mulVec_mulVec (S *ᵥ v) S _,
      Matrix.dotProduct_mulVec]
  have hu_norm : 0 < ∑ i : Fin n, Complex.normSq (u i) := by
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm : 0 < Complex.normSq (u i₀) := Complex.normSq_pos.mpr hi₀
    have hle : Complex.normSq (u i₀) ≤ ∑ i : Fin n, Complex.normSq (u i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hM_bound : |(star u ⬝ᵥ (M *ᵥ u)).re| ≤
      (∑ i : Fin n, Complex.normSq (u i)) * Real.sqrt g := by
    have h1 := hermitian_quad_le_frobenius hM u
    have h2 : Real.sqrt ((M * M).trace.re) ≤ Real.sqrt g :=
      Real.sqrt_le_sqrt (hM_tr.le.trans hg_ge)
    exact h1.trans (mul_le_mul_of_nonneg_left h2
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _))
  have hre_pos : 0 < (star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v)).re := by
    rw [hcongr, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    have hdot_u : (star u ⬝ᵥ u).re = ∑ i : Fin n, Complex.normSq (u i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hlin : -((∑ i : Fin n, Complex.normSq (u i)) * Real.sqrt g) ≤
        (star u ⬝ᵥ (M *ᵥ u)).re := (abs_le.mp hM_bound).1
    have hmul : -(α * Real.sqrt g * (∑ i : Fin n, Complex.normSq (u i))) ≤
        α * (star u ⬝ᵥ (M *ᵥ u)).re := by
      have := mul_le_mul_of_nonneg_left hlin hα_pos.le
      linarith
    have hgap : 0 < (1 - α * Real.sqrt g) * (∑ i : Fin n, Complex.normSq (u i)) :=
      mul_pos (sub_pos.mpr hα_lt) hu_norm
    rw [hdot_u]
    linarith
  have him_zero : (star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v)).im = 0 := by
    have hconj : star (star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v)) =
        star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v) := by
      calc star (star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v))
          = star ((A + (α : ℂ) • D) *ᵥ v) ⬝ᵥ v := by
              simp [dotProduct, mul_comm]
        _ = (star v ᵥ* (A + (α : ℂ) • D)ᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v) := by rw [hHerm.eq, Matrix.dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj)
  have hreal_eq : star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v) =
      ((star v ⬝ᵥ ((A + (α : ℂ) • D) *ᵥ v)).re : ℂ) :=
    Complex.ext rfl him_zero
  rw [hreal_eq]
  exact Complex.zero_lt_real.mpr hre_pos

theorem dampedDikinStep_mem_pauliInterior {n : ℕ} {R Δ : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hΔ : Δ.IsHermitian) :
    InPauliInterior (dampedDikinStep R Δ) := by
  let g : ℝ := pauliHessianMetric R Δ Δ
  have hg0 : 0 ≤ g := pauliHessianMetric_nonneg hR hΔ
  have hle1 : (R⁻¹ * Δ * R⁻¹ * Δ).trace.re ≤ g := by
    have h2 := (posDef_inv_quad_trace_nonneg hR.2 hΔ).1
    have hsum : g = (R⁻¹ * Δ * R⁻¹ * Δ).trace.re +
        ((1 - R)⁻¹ * Δ * (1 - R)⁻¹ * Δ).trace.re := by
      unfold g pauliHessianMetric
      rw [Matrix.trace_add, Complex.add_re]
    linarith
  have hle2 : ((1 - R)⁻¹ * (-Δ) * (1 - R)⁻¹ * (-Δ)).trace.re ≤ g := by
    have hneg : (1 - R)⁻¹ * (-Δ) * (1 - R)⁻¹ * (-Δ) =
        (1 - R)⁻¹ * Δ * (1 - R)⁻¹ * Δ := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    have h1 := (posDef_inv_quad_trace_nonneg hR.1 hΔ).1
    have hsum : g = (R⁻¹ * Δ * R⁻¹ * Δ).trace.re +
        ((1 - R)⁻¹ * Δ * (1 - R)⁻¹ * Δ).trace.re := by
      unfold g pauliHessianMetric
      rw [Matrix.trace_add, Complex.add_re]
    rw [hneg]
    linarith
  have hnegΔ : (-Δ).IsHermitian := by
    change (-Δ)ᴴ = -Δ
    rw [Matrix.conjTranspose_neg, hΔ.eq]
  refine ⟨posDef_add_dikin_shift hR.1 hΔ hle1, ?_⟩
  have hsub : 1 - dampedDikinStep R Δ =
      (1 - R) + ((1 + Real.sqrt g)⁻¹ : ℂ) • (-Δ) := by
    unfold dampedDikinStep
    rw [smul_neg]
    abel
  rw [hsub]
  exact posDef_add_dikin_shift hR.2 hnegΔ hle2

private def posDefRpowMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun i => (((d i) ^ t : ℝ) : ℂ)) * Uᴴ

def posDefRpow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  posDefRpowMatrix (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) hA.1.eigenvalues t

set_option maxHeartbeats 400000 in
private theorem diagConj_posDef_aux {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hU2 : U * Uᴴ = 1) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).PosDef := by
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hHerm : (U * D * Uᴴ).IsHermitian := by
    change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm, Matrix.mul_assoc]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro v hv
  let w : Fin n → ℂ := Uᴴ *ᵥ v
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (U * Uᴴ) *ᵥ v := by rw [hU2]
      _ = U *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hdot : star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v) =
      ((∑ i : Fin n, d i * Complex.normSq (w i) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hstar : star v ᵥ* U = star w := by
      dsimp [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hstar]
    simp only [D, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, RCLike.star_def, mul_comm ((starRingEnd ℂ) (w i)) (w i),
      Complex.mul_conj, Complex.ofReal_mul]
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < d i₀ * Complex.normSq (w i₀) :=
    mul_pos (hd i₀) (Complex.normSq_pos.mpr hi₀)
  have hle : d i₀ * Complex.normSq (w i₀) ≤
      ∑ i : Fin n, d i * Complex.normSq (w i) :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hd i).le (Complex.normSq_nonneg _))
      (Finset.mem_univ i₀)
  rw [hdot]
  exact Complex.zero_lt_real.mpr (lt_of_lt_of_le hterm hle)

set_option maxHeartbeats 400000 in
private theorem conj_posDef_of_herm_posDef {n : ℕ}
    (M Y : Matrix (Fin n) (Fin n) ℂ) (hM : M.PosDef) (hY : Y.PosDef) :
    (M * Y * M).PosDef := by
  have hHerm : (M * Y * M).IsHermitian := by
    change (M * Y * M)ᴴ = M * Y * M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.1.eq, hY.1.eq, Matrix.mul_assoc]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro v hv
  have hw : M *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    calc v = (M⁻¹ * M) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos := hY.dotProduct_mulVec_pos hw
  have heq : star v ⬝ᵥ ((M * Y * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (Y *ᵥ (M *ᵥ v)) := by
    calc star v ⬝ᵥ ((M * Y * M) *ᵥ v)
        = star v ⬝ᵥ (M *ᵥ (Y *ᵥ (M *ᵥ v))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (star v ᵥ* M) ⬝ᵥ (Y *ᵥ (M *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ (Y *ᵥ (M *ᵥ v)) := by rw [hM.1.eq]
      _ = star (M *ᵥ v) ⬝ᵥ (Y *ᵥ (M *ᵥ v)) := by rw [Matrix.star_mulVec]
  rw [heq]
  exact hpos

private theorem posDefRpowMatrix_posDef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (t : ℝ) (hd : ∀ i, 0 < d i) (hU2 : U * Uᴴ = 1) :
    (posDefRpowMatrix U d t).PosDef := by
  unfold posDefRpowMatrix
  exact diagConj_posDef_aux U (fun i => d i ^ t)
    (fun i => Real.rpow_pos_of_pos (hd i) t) hU2

private theorem posDefRpow_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (t : ℝ) :
    (posDefRpow A hA t).PosDef := by
  unfold posDefRpow
  exact posDefRpowMatrix_posDef
    (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    hA.1.eigenvalues
    t
    hA.eigenvalues_pos
    (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2)

private theorem posDefRpow_zero_aux {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (hU2 : U * Uᴴ = 1) :
    posDefRpowMatrix U d 0 = 1 := by
  unfold posDefRpowMatrix
  simp only [Real.rpow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact hU2

theorem posDefRpow_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    posDefRpow A hA 0 = 1 := by
  unfold posDefRpow
  have hU2 : (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
  generalize (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hU2 ⊢
  generalize hA.1.eigenvalues = d
  exact posDefRpow_zero_aux U d hU2

private theorem posDefRpowMatrix_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) :
    posDefRpowMatrix U d 1 = U * Matrix.diagonal (RCLike.ofReal ∘ d) * star U := by
  unfold posDefRpowMatrix
  have hd : Matrix.diagonal (fun i : Fin n => (((d i) ^ (1 : ℝ) : ℝ) : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ d) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.rpow_one]
    · simp [hij]
  rw [hd]
  rfl

private theorem posDefRpow_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    posDefRpow A hA 1 = A := by
  unfold posDefRpow
  rw [posDefRpowMatrix_one]
  exact hA.1.spectral_theorem.symm

def erlangenGeodesic {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let Xhalf := posDefRpow X hX (1 / 2 : ℝ)
  let Xneghalf := posDefRpow X hX (-(1 / 2 : ℝ))
  let hMid : (Xneghalf * Y * Xneghalf).PosDef :=
    conj_posDef_of_herm_posDef Xneghalf Y (posDefRpow_posDef X hX _) hY
  Xhalf * posDefRpow (Xneghalf * Y * Xneghalf) hMid t * Xhalf

private theorem posDefRpow_add_aux {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hU1 : Uᴴ * U = 1) (s t : ℝ) :
    posDefRpowMatrix U d s * posDefRpowMatrix U d t = posDefRpowMatrix U d (s + t) := by
  unfold posDefRpowMatrix
  calc (U * Matrix.diagonal (fun i => (((d i) ^ s : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (((d i) ^ t : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (((d i) ^ s : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (((d i) ^ t : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (((d i) ^ (s + t) : ℝ) : ℂ)) * Uᴴ := by
          have hdiag : (fun i : Fin n => (((d i) ^ s : ℝ) : ℂ) * (((d i) ^ t : ℝ) : ℂ)) =
              fun i => (((d i) ^ (s + t) : ℝ) : ℂ) := by
            ext i
            rw [← Complex.ofReal_mul, Real.rpow_add (hd i)]
          rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hdiag]

private theorem posDefRpow_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (s t : ℝ) :
    posDefRpow A hA s * posDefRpow A hA t = posDefRpow A hA (s + t) := by
  unfold posDefRpow
  have hU1 : (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2)
  have hd : ∀ i : Fin n, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  generalize (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hU1 ⊢
  generalize hA.1.eigenvalues = d at hd ⊢
  exact posDefRpow_add_aux U d hd hU1 s t

theorem erlangenGeodesic_posDef {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) :
    (erlangenGeodesic X Y hX hY t).PosDef :=
  conj_posDef_of_herm_posDef _ _ (posDefRpow_posDef X hX _) (posDefRpow_posDef _ _ t)

theorem erlangenGeodesic_endpoints {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.PosDef) (hY : Y.PosDef) :
    erlangenGeodesic X Y hX hY 0 = X ∧ erlangenGeodesic X Y hX hY 1 = Y := by
  have hhalf_sq : posDefRpow X hX (1 / 2 : ℝ) * posDefRpow X hX (1 / 2 : ℝ) = X := by
    rw [posDefRpow_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDefRpow_one]
  have hcancel1 : posDefRpow X hX (1 / 2 : ℝ) * posDefRpow X hX (-(1 / 2 : ℝ)) = 1 := by
    rw [posDefRpow_add, add_neg_cancel, posDefRpow_zero]
  have hcancel2 : posDefRpow X hX (-(1 / 2 : ℝ)) * posDefRpow X hX (1 / 2 : ℝ) = 1 := by
    rw [posDefRpow_add, neg_add_cancel, posDefRpow_zero]
  constructor
  · dsimp only [erlangenGeodesic]
    rw [posDefRpow_zero, Matrix.mul_one, hhalf_sq]
  · dsimp only [erlangenGeodesic]
    rw [posDefRpow_one]
    calc posDefRpow X hX (1 / 2 : ℝ) *
          (posDefRpow X hX (-(1 / 2 : ℝ)) * Y * posDefRpow X hX (-(1 / 2 : ℝ))) *
          posDefRpow X hX (1 / 2 : ℝ)
        = (posDefRpow X hX (1 / 2 : ℝ) * posDefRpow X hX (-(1 / 2 : ℝ))) * Y *
            (posDefRpow X hX (-(1 / 2 : ℝ)) * posDefRpow X hX (1 / 2 : ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = Y := by rw [hcancel1, hcancel2, Matrix.one_mul, Matrix.mul_one]

end PauliHorizonAndDikinBarrier

section BKMSusceptibilityAndRadicalBarrier

def bkmLyapunov {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A⁻¹ * X + X * A⁻¹

private def bkmMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (dΘ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U * (Matrix.of fun i j => (Uᴴ * dΘ * U) i j / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ)) * Uᴴ

def bkmSusceptibility {n : ℕ} (A dΘ : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    Matrix (Fin n) (Fin n) ℂ :=
  bkmMatrix (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) hA.1.eigenvalues dΘ

private theorem bkmLyapunov_solves_aux {n : ℕ}
    (A dΘ U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    bkmLyapunov A (bkmMatrix U d dΘ) = dΘ := by
  have hAinv : A⁻¹ = U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    let D := Matrix.diagonal (fun i => (d i : ℂ))
    let Dinv := Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))
    calc A * (U * Dinv * Uᴴ)
        = (U * D * Uᴴ) * (U * Dinv * Uᴴ) := by rw [hspec]
      _ = U * (D * (Uᴴ * U) * Dinv) * Uᴴ := by
            rw [← Matrix.mul_assoc (U * D * Uᴴ) (U * Dinv) Uᴴ,
              Matrix.mul_assoc (U * D) Uᴴ (U * Dinv),
              Matrix.mul_assoc U D (Uᴴ * (U * Dinv)),
              ← Matrix.mul_assoc Uᴴ U Dinv,
              ← Matrix.mul_assoc D (Uᴴ * U) Dinv]
      _ = U * 1 * Uᴴ := by
            rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 2; congr 1; ext i
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd i).ne',
              Complex.ofReal_one]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  let dΘtilde := Uᴴ * dΘ * U
  let Xtilde : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => dΘtilde i j / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ)
  have hXtilde : Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Xtilde +
      Xtilde * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) = dΘtilde := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Xtilde, Matrix.of_apply]
    have hdenR : 0 < (d i)⁻¹ + (d j)⁻¹ := add_pos (inv_pos.mpr (hd i)) (inv_pos.mpr (hd j))
    have hdenC : (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdenR.ne'
    calc ((d i)⁻¹ : ℂ) * (dΘtilde i j / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ)) +
          (dΘtilde i j / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ)) * ((d j)⁻¹ : ℂ)
        = dΘtilde i j * (((d i)⁻¹ : ℂ) + ((d j)⁻¹ : ℂ)) / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ) := by
            ring
      _ = dΘtilde i j * (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ) / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ) := by
            push_cast; rfl
      _ = dΘtilde i j := mul_div_cancel_right₀ _ hdenC
  unfold bkmLyapunov bkmMatrix
  change A⁻¹ * (U * Xtilde * Uᴴ) + (U * Xtilde * Uᴴ) * A⁻¹ = dΘ
  rw [hAinv]
  calc (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ) * (U * Xtilde * Uᴴ) +
        (U * Xtilde * Uᴴ) * (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * (Uᴴ * U) * Xtilde +
          Xtilde * (Uᴴ * U) * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Uᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = U * dΘtilde * Uᴴ := by rw [hU1, Matrix.mul_one, Matrix.mul_one, hXtilde]
    _ = (U * Uᴴ) * dΘ * (U * Uᴴ) := by dsimp [dΘtilde]; simp only [Matrix.mul_assoc]
    _ = dΘ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]

theorem bkmLyapunov_solves {n : ℕ} (A dΘ : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    bkmLyapunov A (bkmSusceptibility A dΘ hA) = dΘ := by
  have hspec : A = (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) *
      (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hs := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  exact bkmLyapunov_solves_aux A dΘ
    (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    hA.1.eigenvalues
    hA.eigenvalues_pos
    (mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2))
    (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2)
    hspec

theorem bkmLyapunov_injective {n : ℕ} {A X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (heq : bkmLyapunov A X₁ = bkmLyapunov A X₂) : X₁ = X₂ := by
  let U := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let d := hA.1.eigenvalues
  have hd : ∀ i, 0 < d i := hA.eigenvalues_pos
  have hU1 : Uᴴ * U = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2)
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    have hs := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, d, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hAinv : A⁻¹ = U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    let D := Matrix.diagonal (fun i => (d i : ℂ))
    let Dinv := Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))
    calc A * (U * Dinv * Uᴴ)
        = (U * D * Uᴴ) * (U * Dinv * Uᴴ) := by rw [hspec]
      _ = U * (D * (Uᴴ * U) * Dinv) * Uᴴ := by
            rw [← Matrix.mul_assoc (U * D * Uᴴ) (U * Dinv) Uᴴ,
              Matrix.mul_assoc (U * D) Uᴴ (U * Dinv),
              Matrix.mul_assoc U D (Uᴴ * (U * Dinv)),
              ← Matrix.mul_assoc Uᴴ U Dinv,
              ← Matrix.mul_assoc D (Uᴴ * U) Dinv]
      _ = U * 1 * Uᴴ := by
            rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 2; congr 1; ext i
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd i).ne',
              Complex.ofReal_one]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  let Y : Matrix (Fin n) (Fin n) ℂ := Uᴴ * (X₁ - X₂) * U
  have hLY : bkmLyapunov A (X₁ - X₂) = 0 := by
    unfold bkmLyapunov at heq ⊢
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have : A⁻¹ * X₁ + X₁ * A⁻¹ - (A⁻¹ * X₂ + X₂ * A⁻¹) = 0 := sub_eq_zero.mpr heq
    rw [← this]; abel
  have hY0 : Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Y +
      Y * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) = 0 := by
    have hconj : Uᴴ * bkmLyapunov A (X₁ - X₂) * U = 0 := by rw [hLY, Matrix.mul_zero, Matrix.zero_mul]
    unfold bkmLyapunov at hconj
    rw [hAinv] at hconj
    calc Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Y +
          Y * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))
        = (Uᴴ * U) * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * (Uᴴ * (X₁ - X₂) * U) +
            (Uᴴ * (X₁ - X₂) * U) * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * (Uᴴ * U) := by
            dsimp [Y]; rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * ((U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ) * (X₁ - X₂) +
            (X₁ - X₂) * (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ)) * U := by
            rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := hconj
  have hYzero : Y = 0 := by
    ext i j
    have hij := congrFun (congrFun hY0 i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
    have hfac : (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ) * Y i j = 0 := by
      push_cast; linear_combination hij
    have hdenR : 0 < (d i)⁻¹ + (d j)⁻¹ := add_pos (inv_pos.mpr (hd i)) (inv_pos.mpr (hd j))
    exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr hdenR.ne')
  have hdiff : X₁ - X₂ = 0 := by
    calc X₁ - X₂ = (U * Uᴴ) * (X₁ - X₂) * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * Y * Uᴴ := by dsimp [Y]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hYzero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hdiff

private theorem bkmSusceptibility_bilinear_pos_aux {n : ℕ}
    (dΘ U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (hdΘ : dΘ.IsHermitian) (hd : ∀ i, 0 < d i) (hU2 : U * Uᴴ = 1) :
    0 ≤ (dΘ * bkmMatrix U d dΘ).trace.re ∧
      (0 < (dΘ * bkmMatrix U d dΘ).trace.re ↔ dΘ ≠ 0) := by
  let dΘtilde := Uᴴ * dΘ * U
  have hdΘ_herm : dΘtildeᴴ = dΘtilde := by
    dsimp [dΘtilde]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdΘ.eq, Matrix.mul_assoc]
  let Xtilde : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => dΘtilde i j / (((d i)⁻¹ + (d j)⁻¹ : ℝ) : ℂ)
  have htr : (dΘ * bkmMatrix U d dΘ).trace.re =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (dΘtilde i j) / ((d i)⁻¹ + (d j)⁻¹) := by
    have htrC : (dΘ * bkmMatrix U d dΘ).trace = (dΘtilde * Xtilde).trace := by
      unfold bkmMatrix
      calc (dΘ * (U * Xtilde * Uᴴ)).trace
          = ((dΘ * U * Xtilde) * Uᴴ).trace := by
              rw [← Matrix.mul_assoc dΘ (U * Xtilde) Uᴴ, ← Matrix.mul_assoc dΘ U Xtilde]
        _ = (Uᴴ * (dΘ * U * Xtilde)).trace := Matrix.trace_mul_comm _ _
        _ = (dΘtilde * Xtilde).trace := by
              dsimp [dΘtilde]
              rw [← Matrix.mul_assoc Uᴴ (dΘ * U) Xtilde, ← Matrix.mul_assoc Uᴴ dΘ U]
    rw [htrC]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Xtilde, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : dΘtilde j i = star (dΘtilde i j) := by
      have h := congrFun (congrFun hdΘ_herm j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, mul_div_assoc', RCLike.star_def, Complex.mul_conj]
    have hcomm : (d j)⁻¹ + (d i)⁻¹ = (d i)⁻¹ + (d j)⁻¹ := add_comm _ _
    rw [hcomm, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [htr]
  have hpos_den : ∀ i j : Fin n, 0 < (d i)⁻¹ + (d j)⁻¹ :=
    fun i j => add_pos (inv_pos.mpr (hd i)) (inv_pos.mpr (hd j))
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (Complex.normSq_nonneg _) (hpos_den i j).le, ?_⟩
  constructor
  · intro hpos hd0
    subst hd0
    simp [dΘtilde] at hpos
  · intro hdne
    have htilde_ne : dΘtilde ≠ 0 := by
      intro h0
      apply hdne
      calc dΘ = (U * Uᴴ) * dΘ * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * dΘtilde * Uᴴ := by dsimp [dΘtilde]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hex : ∃ i j : Fin n, dΘtilde i j ≠ 0 := by
      by_contra h
      push Not at h
      exact htilde_ne (Matrix.ext h)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hterm : 0 < Complex.normSq (dΘtilde i₀ j₀) / ((d i₀)⁻¹ + (d j₀)⁻¹) :=
      div_pos (Complex.normSq_pos.mpr hij₀) (hpos_den i₀ j₀)
    have hrow : Complex.normSq (dΘtilde i₀ j₀) / ((d i₀)⁻¹ + (d j₀)⁻¹) ≤
        ∑ j : Fin n, Complex.normSq (dΘtilde i₀ j) / ((d i₀)⁻¹ + (d j)⁻¹) :=
      Finset.single_le_sum (fun j _ => div_nonneg (Complex.normSq_nonneg _) (hpos_den i₀ j).le)
        (Finset.mem_univ j₀)
    have htot : (∑ j : Fin n, Complex.normSq (dΘtilde i₀ j) / ((d i₀)⁻¹ + (d j)⁻¹)) ≤
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (dΘtilde i j) / ((d i)⁻¹ + (d j)⁻¹) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (Complex.normSq_nonneg _) (hpos_den i j).le) (Finset.mem_univ i₀)
    linarith

set_option maxHeartbeats 400000 in
theorem bkmSusceptibility_bilinear_pos {n : ℕ} (A dΘ : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosDef) (hdΘ : dΘ.IsHermitian) :
    0 ≤ (dΘ * bkmSusceptibility A dΘ hA).trace.re ∧
      (0 < (dΘ * bkmSusceptibility A dΘ hA).trace.re ↔ dΘ ≠ 0) := by
  unfold bkmSusceptibility
  exact bkmSusceptibility_bilinear_pos_aux dΘ
    (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    hA.1.eigenvalues
    hdΘ
    hA.eigenvalues_pos
    (Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2)

def bkmScalarSusceptibility (x : ℝ) : ℝ :=
  x / 2

theorem bkm_eigenmode_primal_dual_duality {x : ℝ} (hx : x ≠ 0) :
    (2 * x⁻¹) * bkmScalarSusceptibility x = 1 := by
  unfold bkmScalarSusceptibility
  calc (2 * x⁻¹) * (x / 2) = (x⁻¹ * x) * (2 / 2) := by ring
    _ = 1 * 1 := by rw [inv_mul_cancel₀ hx, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    _ = 1 := mul_one 1

theorem bkmScalarSusceptibility_tendsto_zero :
    Filter.Tendsto bkmScalarSusceptibility (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Continuous bkmScalarSusceptibility := continuous_id.div_const 2
  have h0 : bkmScalarSusceptibility 0 = 0 := by unfold bkmScalarSusceptibility; norm_num
  have ht := (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [h0] at ht

def radicalBarrier (κ P Y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * P ^ 2 + κ / Y ^ 2

theorem radicalBarrier_pos {κ : ℝ} (hκ : 0 < κ) (P : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    0 < radicalBarrier κ P Y := by
  unfold radicalBarrier
  have h1 : 0 ≤ (1 / 2 : ℝ) * P ^ 2 := by positivity
  have h2 : 0 < κ / Y ^ 2 := div_pos hκ (sq_pos_of_ne_zero hY)
  linarith

theorem radicalBarrier_tendsto_zero {κ : ℝ} (hκ : 0 < κ) (P : ℝ) :
    Filter.Tendsto (fun Y => radicalBarrier κ P Y)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsq : Filter.Tendsto (fun Y : ℝ => Y ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Filter.Tendsto (fun Y : ℝ => Y ^ 2) (nhds (0 : ℝ)) (nhds (0 ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun Y hY => sq_pos_of_pos (Set.mem_Ioi.mp hY)
  have hinv : Filter.Tendsto (fun Y : ℝ => κ / Y ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.const_mul_atTop hκ (tendsto_inv_nhdsGT_zero.comp hsq)
  simpa [radicalBarrier] using tendsto_const_nhds.add_atTop hinv

end BKMSusceptibilityAndRadicalBarrier

section PureStateMetriplecticObstructionAndCayleyOrbit

def morrisonMetric {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R * (1 - R) * X + X * R * (1 - R)

theorem morrisonMetric_pure_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : R * R = R)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    morrisonMetric R X = 0 := by
  have hnil : R * (1 - R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hR, sub_self]
  unfold morrisonMetric
  rw [hnil, Matrix.zero_mul, Matrix.mul_assoc, hnil, Matrix.mul_zero, add_zero]

theorem commuting_double_commutator_zero {n : ℕ} {R G : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : R * G = G * R) :
    R * (R * G - G * R) - (R * G - G * R) * R = 0 := by
  rw [hcomm, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_self]

private theorem morrisonMetric_mixed_pos_aux {n : ℕ}
    (U R X : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℝ)
    (hR2 : (1 - R).PosDef) (hX : X.IsHermitian)
    (hr_pos : ∀ i, 0 < r i) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hspecR : R = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) :
    0 ≤ (X * morrisonMetric R X).trace.re ∧
      (0 < (X * morrisonMetric R X).trace.re ↔ X ≠ 0) := by
  have hr_lt : ∀ i, r i < 1 := by
    intro i
    let e : Fin n → ℂ := U *ᵥ (fun j => if j = i then 1 else 0)
    have he : e ≠ 0 := by
      intro he0
      have h0 : (fun j : Fin n => if j = i then (1 : ℂ) else 0) = 0 := by
        calc (fun j : Fin n => if j = i then (1 : ℂ) else 0)
            = (Uᴴ * U) *ᵥ (fun j => if j = i then 1 else 0) := by
                rw [hU1, Matrix.one_mulVec]
          _ = Uᴴ *ᵥ e := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [he0, Matrix.mulVec_zero]
      have h0i := congrFun h0 i
      simp at h0i
    have h1R := hR2.dotProduct_mulVec_pos he
    have hval : star e ⬝ᵥ ((1 - R) *ᵥ e) = ((1 - r i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have he1 : star e ⬝ᵥ e = 1 := by
        let e0 : Fin n → ℂ := fun j => if j = i then 1 else 0
        have he_def : e = U *ᵥ e0 := rfl
        rw [he_def, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star e0) Uᴴ (U *ᵥ e0),
          Matrix.mulVec_mulVec e0 Uᴴ U, hU1, Matrix.one_mulVec]
        simp [e0, dotProduct]
      have heR : star e ⬝ᵥ (R *ᵥ e) = (r i : ℂ) := by
        let e0 : Fin n → ℂ := fun j => if j = i then 1 else 0
        have he_def : e = U *ᵥ e0 := rfl
        rw [he_def, hspecR, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star e0) Uᴴ]
        have hmul_eq : Uᴴ *ᵥ ((U * Matrix.diagonal (fun j => (r j : ℂ)) * Uᴴ) *ᵥ (U *ᵥ e0)) =
            Matrix.diagonal (fun j => (r j : ℂ)) *ᵥ e0 := by
          rw [← Matrix.mulVec_mulVec (U *ᵥ e0) (U * Matrix.diagonal (fun j => (r j : ℂ))) Uᴴ,
            Matrix.mulVec_mulVec e0 Uᴴ U, hU1, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec e0 U (Matrix.diagonal (fun j => (r j : ℂ))),
            Matrix.mulVec_mulVec (Matrix.diagonal (fun j => (r j : ℂ)) *ᵥ e0) Uᴴ U,
            hU1, Matrix.one_mulVec]
        rw [hmul_eq]
        simp [e0, dotProduct, Matrix.mulVec_diagonal]
      rw [he1, heR, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hval, Complex.zero_lt_real] at h1R
    linarith
  let w : Fin n → ℝ := fun i => r i * (1 - r i)
  have hw_pos : ∀ i, 0 < w i := fun i => mul_pos (hr_pos i) (sub_pos.mpr (hr_lt i))
  have hR1R : R * (1 - R) = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ := by
    rw [hspecR, Matrix.mul_sub, Matrix.mul_one]
    have hRR : (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      calc (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (r i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              have hdiag : Matrix.diagonal (fun i => (r i : ℂ) * (r i : ℂ)) =
                  Matrix.diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) := by
                congr 1; ext i; push_cast; ring
              rw [hdiag]
    rw [hRR, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [w, Complex.ofReal_mul, Complex.ofReal_sub, sq, mul_sub]
    · simp [hij]
  let Xtilde : Matrix (Fin n) (Fin n) ℂ := Uᴴ * X * U
  have hXtilde_herm : Xtildeᴴ = Xtilde := by
    dsimp [Xtilde]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]
  have htr : (X * morrisonMetric R X).trace.re =
      ∑ i : Fin n, ∑ j : Fin n, (w i + w j) * Complex.normSq (Xtilde i j) := by
    have hXM : (X * morrisonMetric R X).trace =
        (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtilde) +
          Xtilde * Matrix.diagonal (fun i => (w i : ℂ)) * Xtilde).trace := by
      unfold morrisonMetric
      rw [Matrix.mul_assoc X R (1 - R), hR1R, Matrix.mul_add]
      have h1 : (X * (U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ * X)).trace =
          (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtilde)).trace := by
        let D := Matrix.diagonal (fun i => (w i : ℂ))
        calc (X * (U * D * Uᴴ * X)).trace
            = ((X * U) * (D * (Uᴴ * X))).trace := by
                rw [Matrix.mul_assoc (U * D) Uᴴ X, Matrix.mul_assoc U D (Uᴴ * X),
                  ← Matrix.mul_assoc X U (D * (Uᴴ * X))]
          _ = ((D * (Uᴴ * X)) * (X * U)).trace := Matrix.trace_mul_comm _ _
          _ = (D * (Xtilde * Xtilde)).trace := by
                congr 1
                calc D * (Uᴴ * X) * (X * U)
                    = D * ((Uᴴ * X) * (1 * (X * U))) := by rw [Matrix.one_mul, Matrix.mul_assoc]
                  _ = D * ((Uᴴ * X) * ((U * Uᴴ) * (X * U))) := by rw [hU2]
                  _ = D * ((Uᴴ * X * U) * (Uᴴ * X * U)) := by
                        rw [Matrix.mul_assoc U Uᴴ (X * U), ← Matrix.mul_assoc (Uᴴ * X) U (Uᴴ * (X * U)),
                          ← Matrix.mul_assoc Uᴴ X U]
      have h2 : (X * (X * (U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ))).trace =
          (Xtilde * Matrix.diagonal (fun i => (w i : ℂ)) * Xtilde).trace := by
        let D := Matrix.diagonal (fun i => (w i : ℂ))
        calc (X * (X * (U * D * Uᴴ))).trace
            = ((X * (X * (U * D))) * Uᴴ).trace := by
                rw [← Matrix.mul_assoc X (U * D) Uᴴ, ← Matrix.mul_assoc X (X * (U * D)) Uᴴ]
          _ = (Uᴴ * (X * (X * (U * D)))).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * (X * X) * U) * D).trace := by
                congr 1
                rw [← Matrix.mul_assoc X X (U * D), ← Matrix.mul_assoc (X * X) U D,
                  ← Matrix.mul_assoc Uᴴ (X * X * U) D, ← Matrix.mul_assoc Uᴴ (X * X) U]
          _ = ((Xtilde * Xtilde) * D).trace := by
                have hXX : Uᴴ * (X * X) * U = Xtilde * Xtilde := by
                  calc Uᴴ * (X * X) * U
                      = Uᴴ * (X * (1 * X)) * U := by rw [Matrix.one_mul]
                    _ = Uᴴ * (X * ((U * Uᴴ) * X)) * U := by rw [hU2]
                    _ = (Uᴴ * X * U) * (Uᴴ * X * U) := by
                          rw [Matrix.mul_assoc U Uᴴ X,
                            ← Matrix.mul_assoc X U (Uᴴ * X),
                            ← Matrix.mul_assoc Uᴴ (X * U) (Uᴴ * X),
                            ← Matrix.mul_assoc Uᴴ X U,
                            Matrix.mul_assoc (Uᴴ * X * U) (Uᴴ * X) U]
                rw [hXX]
          _ = ((Xtilde * D) * Xtilde).trace := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm Xtilde, Matrix.mul_assoc]
      rw [Matrix.trace_add, h1, h2, ← Matrix.trace_add]
    rw [hXM]
    have hdiag : (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtilde)).trace =
        (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtildeᴴ * Xtilde)).trace := by
      rw [hXtilde_herm]
    have hdiag2 : (Xtilde * Matrix.diagonal (fun i => (w i : ℂ)) * Xtilde).trace =
        (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtildeᴴ)).trace := by
      rw [hXtilde_herm, Matrix.mul_assoc Xtilde, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [Matrix.trace_add, hdiag, hdiag2, Complex.add_re]
    have hs1 : (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtildeᴴ * Xtilde)).trace.re =
        ∑ i : Fin n, ∑ j : Fin n, w j * Complex.normSq (Xtilde i j) := by
      have hdiag_entry : ∀ i : Fin n,
          (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtildeᴴ * Xtilde)) i i =
            (w i : ℂ) * ∑ j : Fin n, star (Xtilde j i) * Xtilde j i := by
        intro i
        rw [Matrix.diagonal_mul, Matrix.mul_apply]
        simp [Matrix.conjTranspose_apply]
      simp only [Matrix.trace, Matrix.diag, hdiag_entry, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (star (Xtilde j i)) (Xtilde j i), Complex.star_def, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp [w]; ring
    have hs2 : (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtildeᴴ)).trace.re =
        ∑ i : Fin n, ∑ j : Fin n, w i * Complex.normSq (Xtilde i j) := by
      have hdiag_entry : ∀ i : Fin n,
          (Matrix.diagonal (fun i => (w i : ℂ)) * (Xtilde * Xtildeᴴ)) i i =
            (w i : ℂ) * ∑ j : Fin n, Xtilde i j * star (Xtilde i j) := by
        intro i
        rw [Matrix.diagonal_mul, Matrix.mul_apply]
        simp [Matrix.conjTranspose_apply]
      simp only [Matrix.trace, Matrix.diag, hdiag_entry, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [htr]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_pos (hw_pos i) (hw_pos j)).le (Complex.normSq_nonneg _), ?_⟩
  constructor
  · intro hpos hX0
    subst hX0
    simp [Xtilde] at hpos
  · intro hXne
    have hXtne : Xtilde ≠ 0 := by
      intro h0
      apply hXne
      calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * Xtilde * Uᴴ := by dsimp [Xtilde]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hex : ∃ i j : Fin n, Xtilde i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hXtne (Matrix.ext h)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hterm : 0 < (w i₀ + w j₀) * Complex.normSq (Xtilde i₀ j₀) :=
      mul_pos (add_pos (hw_pos i₀) (hw_pos j₀)) (Complex.normSq_pos.mpr hij₀)
    have hrow : (w i₀ + w j₀) * Complex.normSq (Xtilde i₀ j₀) ≤
        ∑ j : Fin n, (w i₀ + w j) * Complex.normSq (Xtilde i₀ j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (add_pos (hw_pos i₀) (hw_pos j)).le
        (Complex.normSq_nonneg (Xtilde i₀ j))) (Finset.mem_univ j₀)
    have htot : (∑ j : Fin n, (w i₀ + w j) * Complex.normSq (Xtilde i₀ j)) ≤
        ∑ i : Fin n, ∑ j : Fin n, (w i + w j) * Complex.normSq (Xtilde i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (add_pos (hw_pos i) (hw_pos j)).le (Complex.normSq_nonneg (Xtilde i j)))
        (Finset.mem_univ i₀)
    linarith

theorem morrisonMetric_mixed_pos {n : ℕ} {R X : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hX : X.IsHermitian) :
    0 ≤ (X * morrisonMetric R X).trace.re ∧
      (0 < (X * morrisonMetric R X).trace.re ↔ X ≠ 0) := by
  let U := (hR.1.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let r := hR.1.1.eigenvalues
  have hr_pos : ∀ i, 0 < r i := hR.1.eigenvalues_pos
  have hU1 : Uᴴ * U = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp hR.1.1.eigenvectorUnitary.2)
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hR.1.1.eigenvectorUnitary.2
  have hspecR : R = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := by
    have hs := hR.1.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, r, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  exact morrisonMetric_mixed_pos_aux U R X r hR.2 hX hr_pos hU1 hU2 hspecR

def projPerp {n : ℕ} (H Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Y - (((Y * H).trace.re / (H * H).trace.re : ℝ) : ℂ) • H

theorem projPerp_isHermitian {n : ℕ} {H Y : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hY : Y.IsHermitian) :
    (projPerp H Y).IsHermitian := by
  change (projPerp H Y)ᴴ = projPerp H Y
  unfold projPerp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, hY.eq, hH.eq]

theorem projPerp_energy_conserving {n : ℕ} {H Y : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hHne : H ≠ 0) :
    ((projPerp H Y) * H).trace.re = 0 := by
  have hHH : 0 < (H * H).trace.re := by
    rw [hermitian_frobenius_trace hH]
    have hex : ∃ i j : Fin n, H i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hHne (Matrix.ext h)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hterm : 0 < Complex.normSq (H i₀ j₀) := Complex.normSq_pos.mpr hij₀
    have hrow : Complex.normSq (H i₀ j₀) ≤ ∑ j : Fin n, Complex.normSq (H i₀ j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
    have htot : (∑ j : Fin n, Complex.normSq (H i₀ j)) ≤
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (H i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
  unfold projPerp
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, div_mul_cancel₀ _ hHH.ne', sub_self]

theorem projPerp_symmetric {n : ℕ} {H A B : Matrix (Fin n) (Fin n) ℂ} :
    (projPerp H A * B).trace.re = (A * projPerp H B).trace.re := by
  unfold projPerp
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Complex.sub_re, Complex.sub_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Matrix.trace_mul_comm H B]
  ring

theorem projPerp_idempotent {n : ℕ} {H Y : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hHne : H ≠ 0) :
    projPerp H (projPerp H Y) = projPerp H Y := by
  have hz : (projPerp H Y * H).trace.re = 0 := projPerp_energy_conserving hH hHne
  change projPerp H Y - ((((projPerp H Y * H).trace.re / (H * H).trace.re : ℝ) : ℂ)) • H =
    projPerp H Y
  rw [hz, zero_div, Complex.ofReal_zero, zero_smul, sub_zero]

theorem mixed_projected_ascent_energy_and_entropy {n : ℕ}
    {R H gradS : Matrix (Fin n) (Fin n) ℂ}
    (hR : InPauliInterior R) (hH : H.IsHermitian) (hHne : H ≠ 0)
    (hS : gradS.IsHermitian) {dt γ : ℝ} (hdt : 0 < dt) (hγ : 0 < γ) :
    let δR := (dt * γ : ℂ) • projPerp H (morrisonMetric R (projPerp H gradS))
    (δR * H).trace.re = 0 ∧
      (δR * gradS).trace.re =
        dt * γ * ((projPerp H gradS) * morrisonMetric R (projPerp H gradS)).trace.re ∧
      0 ≤ (δR * gradS).trace.re := by
  intro δR
  have hSperp : (projPerp H gradS).IsHermitian := projPerp_isHermitian hH hS
  refine ⟨?_, ?_, ?_⟩
  · dsimp [δR]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, projPerp_energy_conserving hH hHne, mul_zero]
  · dsimp [δR]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, projPerp_symmetric,
      Matrix.trace_mul_comm (morrisonMetric R (projPerp H gradS))]
  · dsimp [δR]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, projPerp_symmetric,
      Matrix.trace_mul_comm (morrisonMetric R (projPerp H gradS))]
    exact mul_nonneg (mul_pos hdt hγ).le (morrisonMetric_mixed_pos hR hSperp).1

def kreinAdj {n : ℕ} (K A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  K * Aᴴ * K

theorem kreinAdj_involutive_exact {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ}
    (hKh : Kᴴ = K) (hK2 : K * K = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (kreinAdj K A) = A := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKh]
  rw [← Matrix.mul_assoc K K (A * K), hK2, Matrix.one_mul, Matrix.mul_assoc, hK2,
    Matrix.mul_one]

theorem kreinAdj_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK2 : K * K = 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (A * B) = kreinAdj K B * kreinAdj K A := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_mul]
  calc K * (Bᴴ * Aᴴ) * K = (K * Bᴴ) * (1 * (Aᴴ * K)) := by
          rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = (K * Bᴴ) * ((K * K) * (Aᴴ * K)) := by rw [hK2]
    _ = (K * Bᴴ * K) * (K * Aᴴ * K) := by
          rw [Matrix.mul_assoc K K (Aᴴ * K), ← Matrix.mul_assoc (K * Bᴴ) K (K * (Aᴴ * K)),
            ← Matrix.mul_assoc K Aᴴ K]

theorem kreinAdj_add {n : ℕ} (K A B : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (A + B) = kreinAdj K A + kreinAdj K B := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

theorem kreinAdj_smul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (c • A) = star c • kreinAdj K A := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem kreinAdj_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK2 : K * K = 1) :
    kreinAdj K 1 = 1 := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_one, Matrix.mul_one, hK2]

def seaSafeRotor {n : ℕ} (K R δ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let Ωrot := R * δ - δ * R
  (1 / 2 : ℂ) • (Ωrot + K * Ωrot * K)

theorem seaSafeRotor_comm_K {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK2 : K * K = 1)
    (R δ : Matrix (Fin n) (Fin n) ℂ) :
    K * seaSafeRotor K R δ = seaSafeRotor K R δ * K := by
  unfold seaSafeRotor
  set Ωrot := R * δ - δ * R
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  calc K * Ωrot + K * (K * Ωrot * K)
      = K * Ωrot + (K * K) * Ωrot * K := by simp only [Matrix.mul_assoc]
    _ = K * Ωrot + Ωrot * K := by rw [hK2, Matrix.one_mul]
    _ = Ωrot * K + K * Ωrot * 1 := by rw [Matrix.mul_one, add_comm]
    _ = Ωrot * K + K * Ωrot * (K * K) := by rw [hK2]
    _ = Ωrot * K + (K * Ωrot * K) * K := by simp only [Matrix.mul_assoc]

theorem seaSafeRotor_kreinAntiHermitian {n : ℕ} {K R δ : Matrix (Fin n) (Fin n) ℂ}
    (hKh : Kᴴ = K) (hK2 : K * K = 1) (hR : kreinAdj K R = R) (hδ : kreinAdj K δ = δ) :
    kreinAdj K (seaSafeRotor K R δ) = -seaSafeRotor K R δ := by
  have hΩ : kreinAdj K (R * δ - δ * R) = -(R * δ - δ * R) := by
    rw [sub_eq_add_neg, kreinAdj_add, kreinAdj_mul hK2,
      show kreinAdj K (-(δ * R)) = -kreinAdj K (δ * R) by
        simpa using kreinAdj_smul K (-1) (δ * R),
      kreinAdj_mul hK2, hR, hδ]
    abel
  have hKΩK : kreinAdj K (K * (R * δ - δ * R) * K) = K * (-(R * δ - δ * R)) * K := by
    have hKadj : kreinAdj K K = K := by
      unfold kreinAdj
      rw [hKh, hK2, Matrix.one_mul]
    rw [kreinAdj_mul hK2, kreinAdj_mul hK2, hKadj, hΩ, Matrix.mul_assoc]
  unfold seaSafeRotor
  rw [kreinAdj_smul, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num, kreinAdj_add, hΩ, hKΩK,
    Matrix.mul_neg, Matrix.neg_mul, ← smul_neg]
  congr 1
  abel

def frobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j)

def frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

theorem frobNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem frobNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

theorem frobNormSq_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ∑ i : Fin n, Complex.normSq ((M *ᵥ v) i) ≤
      frobNormSq M * ∑ j : Fin n, Complex.normSq (v j) := by
  have hrow : ∀ i : Fin n,
      Complex.normSq ((M *ᵥ v) i) ≤
        (∑ j : Fin n, Complex.normSq (M i j)) * (∑ j : Fin n, Complex.normSq (v j)) := by
    intro i
    have hconj : ∀ j : Fin n, Complex.normSq (star (M i j)) = Complex.normSq (M i j) := by
      intro j; simp [Complex.normSq_conj]
    have hsum : (M *ᵥ v) i = ∑ j : Fin n, star (star (M i j)) * v j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    calc Complex.normSq (∑ j : Fin n, star (star (M i j)) * v j)
        ≤ (∑ j : Fin n, Complex.normSq (star (M i j))) *
            (∑ j : Fin n, Complex.normSq (v j)) :=
          lagrange_cauchy_schwarz (fun j => star (M i j)) v
      _ = (∑ j : Fin n, Complex.normSq (M i j)) *
            (∑ j : Fin n, Complex.normSq (v j)) := by
          simp_rw [hconj]
  calc (∑ i : Fin n, Complex.normSq ((M *ᵥ v) i))
      ≤ ∑ i : Fin n, (∑ j : Fin n, Complex.normSq (M i j)) *
          (∑ j : Fin n, Complex.normSq (v j)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = frobNormSq M * (∑ j : Fin n, Complex.normSq (v j)) := by
        unfold frobNormSq
        rw [← Finset.sum_mul]

theorem frobNormSq_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    frobNormSq (c • M) = Complex.normSq c * frobNormSq M := by
  unfold frobNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]

theorem one_add_isUnit_of_frobNorm_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : frobNorm A < 1) : IsUnit (1 + A) := by
  apply isUnit_of_mulVec_eq_zero
  intro v hv
  have hAv : A *ᵥ v = -v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    exact eq_neg_of_add_eq_zero_right hv
  let nv : ℝ := ∑ i : Fin n, Complex.normSq (v i)
  have hnv_nonneg : 0 ≤ nv := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hnv_eq : ∑ i : Fin n, Complex.normSq ((A *ᵥ v) i) = nv := by
    rw [hAv]
    simp [nv, Complex.normSq_neg]
  have hbound : nv ≤ frobNormSq A * nv := by
    nth_rw 1 [← hnv_eq]
    exact frobNormSq_mulVec_le A v
  have hlt1 : frobNormSq A < 1 := by
    have hsq := Real.sq_sqrt (frobNormSq_nonneg A)
    have h1 : (frobNorm A) ^ 2 < 1 := by
      have hn : 0 ≤ frobNorm A := frobNorm_nonneg A
      nlinarith [hA, hn]
    unfold frobNorm at h1
    rwa [hsq] at h1
  have hnv0 : nv = 0 := by
    by_contra hne
    have hpos : 0 < nv := lt_of_le_of_ne hnv_nonneg (Ne.symm hne)
    have hstrict : frobNormSq A * nv < 1 * nv := mul_lt_mul_of_pos_right hlt1 hpos
    linarith
  ext i
  have hi : Complex.normSq (v i) ≤ nv :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  have h0 : Complex.normSq (v i) = 0 := le_antisymm (hnv0 ▸ hi) (Complex.normSq_nonneg (v i))
  exact Complex.normSq_eq_zero.mp h0

theorem skewHermitian_one_add_isUnit {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℂ}
    (hΩ : Ωᴴ = -Ω) (τ : ℝ) : IsUnit (1 + (τ : ℂ) • Ω) := by
  apply isUnit_of_mulVec_eq_zero
  intro v hv
  have hdot : star v ⬝ᵥ ((1 + (τ : ℂ) • Ω) *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  have him : star (star v ⬝ᵥ (Ω *ᵥ v)) = -(star v ⬝ᵥ (Ω *ᵥ v)) := by
    calc star (star v ⬝ᵥ (Ω *ᵥ v))
        = star (Ω *ᵥ v) ⬝ᵥ v := by
            rw [dotProduct, dotProduct, star_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul', Pi.star_apply, star_star]
            simp only [Pi.star_apply, mul_comm]
      _ = (star v ᵥ* Ωᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Ωᴴ *ᵥ v) := (Matrix.dotProduct_mulVec (star v) Ωᴴ v).symm
      _ = -(star v ⬝ᵥ (Ω *ᵥ v)) := by rw [hΩ, Matrix.neg_mulVec, dotProduct_neg]
  have hreΩ : (star v ⬝ᵥ (Ω *ᵥ v)).re = 0 := by
    have h := congrArg Complex.re him
    simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have hre : (star v ⬝ᵥ ((1 + (τ : ℂ) • Ω) *ᵥ v)).re =
      ∑ i : Fin n, Complex.normSq (v i) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hreΩ, mul_zero,
      add_zero]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hzero : ∑ i : Fin n, Complex.normSq (v i) = 0 := by
    rw [← hre, hdot, Complex.zero_re]
  ext i
  have hi : Complex.normSq (v i) ≤ ∑ j : Fin n, Complex.normSq (v j) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  have h0 : Complex.normSq (v i) = 0 := le_antisymm (hzero ▸ hi) (Complex.normSq_nonneg (v i))
  exact Complex.normSq_eq_zero.mp h0

def generatorDampingScale (τ₀ normΩ : ℝ) : ℝ :=
  τ₀ / (1 + normΩ)

theorem generatorDampingScale_bounds {τ₀ normΩ : ℝ} (hτ : 0 < τ₀) (hΩ : 0 ≤ normΩ) :
    0 < generatorDampingScale τ₀ normΩ ∧ generatorDampingScale τ₀ normΩ ≤ τ₀ := by
  unfold generatorDampingScale
  have hden : 1 ≤ 1 + normΩ := by linarith [hΩ]
  exact ⟨div_pos hτ (by linarith [hΩ]), div_le_self hτ.le hden⟩

theorem damped_krein_one_add_isUnit {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ)
    {τ₀ : ℝ} (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1) :
    let τ := generatorDampingScale τ₀ (frobNorm Ω)
    IsUnit (1 + (τ : ℂ) • Ω) := by
  intro τ
  apply one_add_isUnit_of_frobNorm_lt_one
  have hτ_pos : 0 < τ := (generatorDampingScale_bounds hτ0 (frobNorm_nonneg Ω)).1
  have hprod : τ * frobNorm Ω < 1 := by
    dsimp [τ, generatorDampingScale]
    have hden : 0 < 1 + frobNorm Ω := by linarith [frobNorm_nonneg Ω]
    have hlt : frobNorm Ω < 1 + frobNorm Ω := by linarith
    have h1 : τ₀ * frobNorm Ω < 1 * (1 + frobNorm Ω) := by
      have hm1 : τ₀ * frobNorm Ω ≤ 1 * frobNorm Ω :=
        mul_le_mul_of_nonneg_right hτ1.le (frobNorm_nonneg Ω)
      linarith
    calc τ₀ / (1 + frobNorm Ω) * frobNorm Ω
        = (τ₀ * frobNorm Ω) / (1 + frobNorm Ω) := by ring
      _ < (1 * (1 + frobNorm Ω)) / (1 + frobNorm Ω) := div_lt_div_of_pos_right h1 hden
      _ = 1 := by rw [one_mul, div_self hden.ne']
  have hsq : frobNormSq ((τ : ℂ) • Ω) = (τ * frobNorm Ω) ^ 2 := by
    rw [frobNormSq_smul, Complex.normSq_ofReal, mul_pow, ← sq,
      show frobNorm Ω ^ 2 = frobNormSq Ω from Real.sq_sqrt (frobNormSq_nonneg Ω)]
  unfold frobNorm
  rw [hsq, Real.sqrt_sq (mul_nonneg hτ_pos.le (frobNorm_nonneg Ω))]
  exact hprod

def cayleyTransform {n : ℕ} (τ : ℝ) (Ω : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 - (τ : ℂ) • Ω) * (1 + (τ : ℂ) • Ω)⁻¹

theorem cayleyTransform_krein_unitary {n : ℕ} {K Ω : Matrix (Fin n) (Fin n) ℂ}
    (hK2 : K * K = 1) (hΩ : kreinAdj K Ω = -Ω) (τ : ℝ)
    (hunit : IsUnit (1 + (τ : ℂ) • Ω)) :
    let C := cayleyTransform τ Ω
    C * kreinAdj K C = 1 ∧ kreinAdj K C * C = 1 := by
  intro C
  let A : Matrix (Fin n) (Fin n) ℂ := 1 + (τ : ℂ) • Ω
  let B : Matrix (Fin n) (Fin n) ℂ := 1 - (τ : ℂ) • Ω
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * B = B * A := by
    change (1 + (τ : ℂ) • Ω) * (1 - (τ : ℂ) • Ω) =
      (1 - (τ : ℂ) • Ω) * (1 + (τ : ℂ) • Ω)
    set T := (τ : ℂ) • Ω
    have h1 : (1 + T) * (1 - T) = 1 - T * T := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    have h2 : (1 - T) * (1 + T) = 1 - T * T := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    rw [h1, h2]
  have hC_comm : B * A⁻¹ = A⁻¹ * B := by
    calc B * A⁻¹ = A⁻¹ * (A * B) * A⁻¹ := by
          rw [← Matrix.mul_assoc, hAinvA, Matrix.one_mul]
      _ = A⁻¹ * (B * A) * A⁻¹ := by rw [hAB]
      _ = A⁻¹ * B * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * B := by rw [hAAinv, Matrix.mul_one]
  have hAdjA : kreinAdj K A = B := by
    change kreinAdj K (1 + (τ : ℂ) • Ω) = 1 - (τ : ℂ) • Ω
    rw [kreinAdj_add, kreinAdj_one hK2, kreinAdj_smul, RCLike.star_def, Complex.conj_ofReal, hΩ,
      smul_neg, ← sub_eq_add_neg]
  have hAdjB : kreinAdj K B = A := by
    change kreinAdj K (1 - (τ : ℂ) • Ω) = 1 + (τ : ℂ) • Ω
    rw [sub_eq_add_neg, kreinAdj_add, kreinAdj_one hK2,
      show kreinAdj K (-((τ : ℂ) • Ω)) = -kreinAdj K ((τ : ℂ) • Ω) by
        simpa using kreinAdj_smul K (-1) ((τ : ℂ) • Ω),
      kreinAdj_smul, RCLike.star_def, Complex.conj_ofReal, hΩ, smul_neg, neg_neg]
  have hBAdj : B * kreinAdj K A⁻¹ = 1 := by
    calc B * kreinAdj K A⁻¹ = kreinAdj K A * kreinAdj K A⁻¹ := by rw [hAdjA]
      _ = kreinAdj K (A⁻¹ * A) := (kreinAdj_mul hK2 A⁻¹ A).symm
      _ = kreinAdj K 1 := by rw [hAinvA]
      _ = 1 := kreinAdj_one hK2
  have hAdjBinv : kreinAdj K A⁻¹ * B = 1 := by
    calc kreinAdj K A⁻¹ * B = kreinAdj K A⁻¹ * kreinAdj K A := by rw [hAdjA]
      _ = kreinAdj K (A * A⁻¹) := (kreinAdj_mul hK2 A A⁻¹).symm
      _ = kreinAdj K 1 := by rw [hAAinv]
      _ = 1 := kreinAdj_one hK2
  have hC_def : C = B * A⁻¹ := rfl
  constructor
  · calc C * kreinAdj K C
        = (A⁻¹ * B) * kreinAdj K (B * A⁻¹) := by rw [hC_def, hC_comm]
      _ = (A⁻¹ * B) * (kreinAdj K A⁻¹ * kreinAdj K B) := by rw [kreinAdj_mul hK2]
      _ = A⁻¹ * (B * kreinAdj K A⁻¹) * A := by rw [hAdjB]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * 1 * A := by rw [hBAdj]
      _ = 1 := by rw [Matrix.mul_one, hAinvA]
  · calc kreinAdj K C * C
        = kreinAdj K (A⁻¹ * B) * (B * A⁻¹) := by rw [hC_def, hC_comm]
      _ = (kreinAdj K B * kreinAdj K A⁻¹) * (B * A⁻¹) := by rw [kreinAdj_mul hK2]
      _ = A * (kreinAdj K A⁻¹ * B) * A⁻¹ := by rw [hAdjB]; simp only [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [hAdjBinv]
      _ = 1 := by rw [Matrix.mul_one, hAAinv]

theorem cayleyStep_preserves_projector {n : ℕ} {K Ω R : Matrix (Fin n) (Fin n) ℂ}
    (hK2 : K * K = 1) (hΩ : kreinAdj K Ω = -Ω) (τ : ℝ)
    (hunit : IsUnit (1 + (τ : ℂ) • Ω)) (hR : R * R = R) :
    let C := cayleyTransform τ Ω
    let Rnext := C * R * kreinAdj K C
    Rnext * Rnext = Rnext := by
  intro C Rnext
  have hC := (cayleyTransform_krein_unitary hK2 hΩ τ hunit).2
  calc Rnext * Rnext
      = C * R * (kreinAdj K C * C) * R * kreinAdj K C := by
          dsimp [Rnext]; simp only [Matrix.mul_assoc]
    _ = C * (R * R) * kreinAdj K C := by
          rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Rnext := by rw [hR]

theorem cayleyStep_preserves_kreinSelfAdj {n : ℕ} {K Ω R : Matrix (Fin n) (Fin n) ℂ}
    (hKh : Kᴴ = K) (hK2 : K * K = 1) (hR : kreinAdj K R = R) (τ : ℝ) :
    let C := cayleyTransform τ Ω
    let Rnext := C * R * kreinAdj K C
    kreinAdj K Rnext = Rnext := by
  intro C Rnext
  dsimp [Rnext]
  rw [kreinAdj_mul hK2, kreinAdj_mul hK2, kreinAdj_involutive_exact hKh hK2, hR,
    Matrix.mul_assoc]

theorem cayleyStep_damped_krein_preserves_all {n : ℕ} {K R δ : Matrix (Fin n) (Fin n) ℂ}
    (hKh : Kᴴ = K) (hK2 : K * K = 1)
    (hRproj : R * R = R) (hRk : kreinAdj K R = R) (hδk : kreinAdj K δ = δ)
    {τ₀ : ℝ} (hτ0 : 0 < τ₀) (hτ1 : τ₀ < 1) :
    let Ω := seaSafeRotor K R δ
    let τ := generatorDampingScale τ₀ (frobNorm Ω)
    let C := cayleyTransform τ Ω
    let Rnext := C * R * kreinAdj K C
    K * Ω = Ω * K ∧
      kreinAdj K Ω = -Ω ∧
      IsUnit (1 + (τ : ℂ) • Ω) ∧
      C * kreinAdj K C = 1 ∧
      kreinAdj K C * C = 1 ∧
      Rnext * Rnext = Rnext ∧
      kreinAdj K Rnext = Rnext := by
  intro Ω τ C Rnext
  have hKcomm : K * Ω = Ω * K := seaSafeRotor_comm_K hK2 R δ
  have hΩanti : kreinAdj K Ω = -Ω := seaSafeRotor_kreinAntiHermitian hKh hK2 hRk hδk
  have hunit : IsUnit (1 + (τ : ℂ) • Ω) := damped_krein_one_add_isUnit Ω hτ0 hτ1
  have hC := cayleyTransform_krein_unitary hK2 hΩanti τ hunit
  have hproj := cayleyStep_preserves_projector hK2 hΩanti τ hunit hRproj
  have hself := cayleyStep_preserves_kreinSelfAdj hKh hK2 hRk τ (Ω := Ω)
  exact ⟨hKcomm, hΩanti, hunit, hC.1, hC.2, hproj, hself⟩

end PureStateMetriplecticObstructionAndCayleyOrbit

/-- Closed T16 non-commutativity witness for `Matrix (Fin n) (Fin n) ℂ` (`n = 2`). -/
theorem ge64_mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨jordan2, jordan2MP, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Ge64SingularitiesAndCones
