/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace GeodesicSingularitiesResolution

open Matrix
open scoped ComplexOrder

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

private theorem trace_conjTranspose_self_ne_zero_iff {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) :
    ((Hᴴ * H).trace).re ≠ 0 ↔ H ≠ 0 := by
  have htr : ((Hᴴ * H).trace).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (H j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm ((starRingEnd ℂ) (H j i)) (H j i), Complex.mul_conj,
      Complex.ofReal_re]
  rw [htr]
  constructor
  · intro hne hH
    apply hne
    subst hH
    simp
  · intro hne h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _)] at h0
    apply hne
    ext j i
    have hi := h0 i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at hi
    exact Complex.normSq_eq_zero.mp (hi j (Finset.mem_univ j))

section DrazinSchurAndIndex2Crossing

def IsDrazinInverse {A : Type*} [Monoid A] (M D : A) (k : ℕ) : Prop :=
  M * D = D * M ∧ D * M * D = D ∧ M ^ (k + 1) * D = M ^ k

theorem IsDrazinInverse.comm_pow {A : Type*} [Monoid A] {M D : A} {k : ℕ}
    (h : IsDrazinInverse M D k) (n : ℕ) : Commute (M ^ n) D :=
  Commute.pow_left h.1 n

theorem IsDrazinInverse.pow_mul_eq {A : Type*} [Monoid A] {M D : A} {k : ℕ}
    (h : IsDrazinInverse M D k) {m : ℕ} (hm : k ≤ m) : M ^ (m + 1) * D = M ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_right_comm, pow_add, mul_assoc, (h.comm_pow r).eq, ← mul_assoc, h.2.2, ← pow_add]

theorem IsDrazinInverse.pow_mul_self_eq {A : Type*} [Monoid A] {M D : A} {k : ℕ}
    (h : IsDrazinInverse M D k) (m : ℕ) : D ^ (m + 1) * M ^ m = D := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hcomm : Commute M D := h.1
      have hstep : D ^ (m + 2) * M ^ (m + 1) = D ^ (m + 1) * M ^ m := by
        calc D ^ (m + 2) * M ^ (m + 1)
            = D ^ m * D * (D * M) * M ^ m := by
                rw [pow_succ D (m + 1), pow_succ D m, pow_succ' M m]
                simp only [mul_assoc]
          _ = D ^ m * D * (M * D) * M ^ m := by rw [hcomm.eq]
          _ = D ^ m * (D * M * D) * M ^ m := by
                simp only [mul_assoc]
          _ = D ^ m * D * M ^ m := by rw [h.2.1]
          _ = D ^ (m + 1) * M ^ m := by rw [← pow_succ D m]
      exact hstep.trans ih

theorem IsDrazinInverse.unique {A : Type*} [Monoid A] {M D₁ D₂ : A} {k₁ k₂ : ℕ}
    (h₁ : IsDrazinInverse M D₁ k₁) (h₂ : IsDrazinInverse M D₂ k₂) : D₁ = D₂ := by
  let m : ℕ := max k₁ k₂
  have hm₁ : k₁ ≤ m := le_max_left k₁ k₂
  have hm₂ : k₂ ≤ m := le_max_right k₁ k₂
  have hL : D₁ = D₁ * M * D₂ := by
    calc D₁ = D₁ ^ (m + 1) * M ^ m := (h₁.pow_mul_self_eq m).symm
      _ = D₁ ^ (m + 1) * (M ^ (m + 1) * D₂) := by rw [h₂.pow_mul_eq hm₂]
      _ = D₁ ^ (m + 1) * M ^ (m + 1) * D₂ := by rw [mul_assoc]
      _ = (D₁ ^ (m + 1) * M ^ m) * M * D₂ := by rw [pow_succ M m]; simp only [mul_assoc]
      _ = D₁ * M * D₂ := by rw [h₁.pow_mul_self_eq m]
  have hR : D₂ = D₁ * M * D₂ := by
    have hcomm₂ : Commute (M ^ m) (D₂ ^ (m + 1)) := Commute.pow_pow h₂.1 m (m + 1)
    have hcomm₁ : Commute (M ^ (m + 1)) D₁ := h₁.comm_pow (m + 1)
    calc D₂ = D₂ ^ (m + 1) * M ^ m := (h₂.pow_mul_self_eq m).symm
      _ = M ^ m * D₂ ^ (m + 1) := hcomm₂.eq.symm
      _ = (M ^ (m + 1) * D₁) * D₂ ^ (m + 1) := by rw [h₁.pow_mul_eq hm₁]
      _ = (D₁ * M ^ (m + 1)) * D₂ ^ (m + 1) := by rw [hcomm₁.eq]
      _ = D₁ * (M * M ^ m) * D₂ ^ (m + 1) := by rw [pow_succ']
      _ = D₁ * M * (M ^ m * D₂ ^ (m + 1)) := by simp only [mul_assoc]
      _ = D₁ * M * (D₂ ^ (m + 1) * M ^ m) := by rw [hcomm₂.eq]
      _ = D₁ * M * D₂ := by rw [h₂.pow_mul_self_eq m]
  exact hL.trans hR.symm

theorem index2_drazinInverse {A : Type*} [Ring A] {M : A} (hM2 : M ^ 2 = 0) :
    IsDrazinInverse M 0 2 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [pow_succ, hM2, zero_mul, zero_mul]

theorem nonsingular_drazinInverse {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0) :
    IsDrazinInverse M M⁻¹ 0 := by
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  refine ⟨hR.trans hL.symm, ?_, ?_⟩
  · rw [hL, Matrix.one_mul]
  · simpa using hR

def IsMoorePenrose {n : Type*} [Fintype n] [DecidableEq n]
    (M P : Matrix n n ℂ) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧ (M * P)ᴴ = M * P ∧ (P * M)ᴴ = P * M

theorem moorePenrose_leftProj_never_commutes {A : Type*} [Ring A]
    {M P : A} (hM2 : M ^ 2 = 0) (hMPM : M * P * M = M) (hcomm : M * (M * P) = (M * P) * M) :
    M = 0 := by
  calc M = (M * P) * M := hMPM.symm
    _ = M * (M * P) := hcomm.symm
    _ = M ^ 2 * P := by rw [sq, mul_assoc]
    _ = 0 := by rw [hM2, zero_mul]

def jordanIndex2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

def jordanIndex2MP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

theorem jordanIndex2_sq_zero : jordanIndex2 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanIndex2, Matrix.mul_apply, Fin.sum_univ_two]

theorem jordanIndex2_drazin_zero : IsDrazinInverse jordanIndex2 0 2 :=
  index2_drazinInverse jordanIndex2_sq_zero

theorem jordanIndex2_ker_inter_im_nontrivial :
    let v : Fin 2 → ℂ := ![0, 1]
    jordanIndex2 *ᵥ v ≠ 0 ∧ jordanIndex2 *ᵥ (jordanIndex2 *ᵥ v) = 0 := by
  intro v
  have h1 : jordanIndex2 *ᵥ v = ![1, 0] := by
    ext i; fin_cases i <;> simp [jordanIndex2, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : jordanIndex2 *ᵥ (jordanIndex2 *ᵥ v) = 0 := by
    rw [h1]
    ext i; fin_cases i <;> simp [jordanIndex2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, h2⟩
  rw [h1]
  intro h0
  have := congrFun h0 0
  simp at this

theorem jordanIndex2_isMoorePenrose : IsMoorePenrose jordanIndex2 jordanIndex2MP := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordanIndex2, jordanIndex2MP, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two])

theorem jordanIndex2_mp_noncommute (t : ℂ) :
    let Pmp := jordanIndex2 * jordanIndex2MP
    jordanIndex2 * Pmp - Pmp * jordanIndex2 = -jordanIndex2 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + t • jordanIndex2) * Pmp -
        Pmp * ((1 : Matrix (Fin 2) (Fin 2) ℂ) + t • jordanIndex2) = -(t • jordanIndex2) := by
  intro Pmp
  have h1 : jordanIndex2 * Pmp - Pmp * jordanIndex2 = -jordanIndex2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmp, jordanIndex2, jordanIndex2MP]
  refine ⟨h1, ?_⟩
  calc (1 + t • jordanIndex2) * Pmp - Pmp * (1 + t • jordanIndex2)
      = t • (jordanIndex2 * Pmp - Pmp * jordanIndex2) := by
          rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
          abel
    _ = -(t • jordanIndex2) := by rw [h1, smul_neg]

theorem drazin_coreProj_commutes {A : Type*} [Ring A] {M D : A} {k : ℕ}
    (h : IsDrazinInverse M D k) :
    let Pcore := M * D
    M * Pcore = Pcore * M ∧ IsIdempotentElem Pcore := by
  intro Pcore
  refine ⟨?_, ?_⟩
  · dsimp [Pcore]
    calc M * (M * D) = M * (D * M) := by rw [h.1]
      _ = (M * D) * M := (mul_assoc _ _ _).symm
  · change (M * D) * (M * D) = M * D
    calc (M * D) * (M * D) = M * (D * M * D) := by simp only [mul_assoc]
      _ = M * D := by rw [h.2.1]

theorem drazin_exp_commutes_coreProj {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) (t : ℝ) :
    let Pcore := M * D
    NormedSpace.exp (t • M) * Pcore = Pcore * NormedSpace.exp (t • M) := by
  intro Pcore
  have hcomm : Commute M Pcore := (drazin_coreProj_commutes h).1
  have hcomm_t : Commute (t • M) Pcore := hcomm.smul_left t
  exact hcomm_t.exp_left.eq

def drazinSchurComplement {m n : Type*} [Fintype m] [DecidableEq m]
    (A₀D : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    Matrix n n ℂ :=
  D - C * A₀D * B

theorem drazin_schur_core_split {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₀ A₀D : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    {k : ℕ} (hD : IsDrazinInverse A₀ A₀D k)
    (hB : (1 - A₀ * A₀D) * B = 0) (hC : C * (1 - A₀ * A₀D) = 0) :
    let P := A₀ * A₀D
    let Acore := A₀ * P
    let Arad := A₀ * (1 - P)
    let S := drazinSchurComplement A₀D B C D
    let L := Matrix.fromBlocks (1 : Matrix m m ℂ) 0 (C * A₀D) (1 : Matrix n n ℂ)
    let K := Matrix.fromBlocks Acore 0 0 S
    let U := Matrix.fromBlocks (1 : Matrix m m ℂ) (A₀D * B) 0 (1 : Matrix n n ℂ)
    Matrix.fromBlocks A₀ B C D = L * K * U + Matrix.fromBlocks Arad 0 0 0 := by
  intro P Acore Arad S L K U
  have hPB : P * B = B := by
    have h : B - P * B = 0 := by simpa [P, Matrix.sub_mul, Matrix.one_mul] using hB
    exact (sub_eq_zero.mp h).symm
  have hCP : C * P = C := by
    have h : C - C * P = 0 := by simpa [P, Matrix.mul_sub, Matrix.mul_one] using hC
    exact (sub_eq_zero.mp h).symm
  have hAcore_A₀D : Acore * A₀D = P := by
    dsimp [Acore, P]
    calc A₀ * (A₀ * A₀D) * A₀D
        = A₀ * (A₀ * (A₀D * A₀D)) := by simp only [Matrix.mul_assoc]
      _ = A₀ * (A₀D * A₀ * A₀D) := by rw [← Matrix.mul_assoc A₀ A₀D A₀D, hD.1]
      _ = A₀ * A₀D := by rw [hD.2.1]
  have hA₀D_Acore : A₀D * Acore = P := by
    dsimp [Acore, P]
    calc A₀D * (A₀ * (A₀ * A₀D))
        = (A₀D * A₀ * A₀) * A₀D := by simp only [Matrix.mul_assoc]
      _ = (A₀D * A₀ * A₀D) * A₀ := by
            rw [Matrix.mul_assoc (A₀D * A₀) A₀ A₀D, hD.1, ← Matrix.mul_assoc]
      _ = A₀D * A₀ := by rw [hD.2.1]
      _ = A₀ * A₀D := hD.1.symm
  have hLK : L * K = Matrix.fromBlocks Acore 0 (C * P) S := by
    dsimp [L, K]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul,
      Matrix.mul_assoc, hA₀D_Acore]
  have hLKU : L * K * U = Matrix.fromBlocks Acore (Acore * (A₀D * B)) (C * P)
      (C * (P * (A₀D * B)) + S) := by
    rw [hLK]
    dsimp [U]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  rw [hLKU, Matrix.fromBlocks_add]
  have hA_sum : Acore + Arad = A₀ := by
    dsimp [Acore, Arad]
    rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hS_eq' : C * P * (A₀D * B) + S = D := by
    rw [hCP]; dsimp [S, drazinSchurComplement]; rw [← Matrix.mul_assoc, add_sub_cancel]
  simp only [add_zero]
  rw [hA_sum, show Acore * (A₀D * B) = B by rw [← Matrix.mul_assoc, hAcore_A₀D, hPB],
    hCP, ← Matrix.mul_assoc C P (A₀D * B), hS_eq']

def newtonSchulzStep {n : Type*} [Fintype n] [DecidableEq n]
    (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * (2 • (1 : Matrix n n ℂ) - A * X)

theorem newtonSchulz_residual_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A X : Matrix n n ℂ) :
    (1 - A * newtonSchulzStep A X) = (1 - A * X) ^ 2 := by
  unfold newtonSchulzStep
  rw [sq]
  simp only [two_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

def newtonSchulzIter {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => X₀
  | m + 1 => newtonSchulzStep A (newtonSchulzIter A X₀ m)

theorem newtonSchulzIter_residual {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    1 - A * newtonSchulzIter A X₀ m = (1 - A * X₀) ^ (2 ^ m) := by
  induction m with
  | zero => simp [newtonSchulzIter]
  | succ m ih =>
      rw [newtonSchulzIter, newtonSchulz_residual_sq, ih, ← pow_mul, pow_succ]

section FrobeniusNormConvergence

open scoped Matrix.Norms.Frobenius

private theorem norm_pow_le_succ {E : Type*} [NormedRing E] (a : E) (k : ℕ) :
    ‖a ^ (k + 1)‖ ≤ ‖a‖ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ a (k + 1), pow_succ ‖a‖ (k + 1)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg a))

theorem newtonSchulzIter_converges {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℂ)
    (h0 : ‖1 - A * X₀‖ < 1) :
    (∀ m : ℕ, ‖1 - A * newtonSchulzIter A X₀ m‖ ≤ ‖1 - A * X₀‖ ^ (2 ^ m)) ∧
      Filter.Tendsto (fun m : ℕ => ‖1 - A * newtonSchulzIter A X₀ m‖) Filter.atTop (nhds 0) := by
  have hle : ∀ m : ℕ, ‖1 - A * newtonSchulzIter A X₀ m‖ ≤ ‖1 - A * X₀‖ ^ (2 ^ m) := by
    intro m
    rw [newtonSchulzIter_residual]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [← Nat.sub_add_cancel hpow]
    exact norm_pow_le_succ (1 - A * X₀) (2 ^ m - 1)
  refine ⟨hle, ?_⟩
  have hbound : Filter.Tendsto (fun m : ℕ => ‖1 - A * X₀‖ ^ (2 ^ m)) Filter.atTop (nhds 0) := by
    have hpow_lim : Filter.Tendsto (fun k : ℕ => ‖1 - A * X₀‖ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h0
    have h2m : Filter.Tendsto (fun m : ℕ => 2 ^ m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun m hm => le_trans hm (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
    exact hpow_lim.comp h2m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun m => norm_nonneg _) hle

end FrobeniusNormConvergence

end DrazinSchurAndIndex2Crossing

section PauliBarrierNesterovDikinAndErlangen

def pauliScalar0 (r : ℝ) : ℝ :=
  -Real.log r - Real.log (1 - r)

def pauliScalar1 (r : ℝ) : ℝ :=
  -r⁻¹ + (1 - r)⁻¹

def pauliScalar2 (r : ℝ) : ℝ :=
  r⁻¹ ^ 2 + (1 - r)⁻¹ ^ 2

def pauliScalar3 (r : ℝ) : ℝ :=
  -2 * r⁻¹ ^ 3 + 2 * (1 - r)⁻¹ ^ 3

theorem pauliScalar0_hasDerivAt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt pauliScalar0 (pauliScalar1 r) r := by
  have h1 : HasDerivAt (fun x => -Real.log x) (-r⁻¹) r := (Real.hasDerivAt_log hr0.ne').neg
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
    · funext x; simp
    · norm_num
  have h2 : HasDerivAt (fun x => -Real.log (1 - x)) ((1 - r)⁻¹) r := by
    have hlog := hlin.log (sub_pos.mpr hr1).ne'
    convert hlog.neg using 1
    ring
  exact h1.add h2

theorem pauliScalar1_hasDerivAt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt pauliScalar1 (pauliScalar2 r) r := by
  have h1 : HasDerivAt (fun x : ℝ => -x⁻¹) (r⁻¹ ^ 2) r := by
    have hi := hasDerivAt_inv hr0.ne'
    convert hi.neg using 1
    rw [inv_pow, neg_neg]
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
    · funext x; simp
    · norm_num
  have h2 : HasDerivAt (fun x : ℝ => (1 - x)⁻¹) ((1 - r)⁻¹ ^ 2) r := by
    have hi := hlin.inv (sub_pos.mpr hr1).ne'
    convert hi using 1
    rw [inv_pow]
    ring
  exact h1.add h2

theorem pauliScalar2_hasDerivAt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt pauliScalar2 (pauliScalar3 r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    convert (hasDerivAt_inv hr0.ne').pow 2 using 1
    ring
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
    · funext x; simp
    · norm_num
  have h2 : HasDerivAt (fun x : ℝ => (1 - x)⁻¹ ^ 2) (2 * (1 - r)⁻¹ ^ 3) r := by
    have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    exact ((hlin.inv hne).pow 2).congr_deriv (by
      norm_num
      field_simp [hne])
  exact h1.add h2

def pauliDirectional0 {n : ℕ} (r v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, pauliScalar0 (r i + t * v i)

def pauliDirectional1 {n : ℕ} (r v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, pauliScalar1 (r i + t * v i) * v i

def pauliDirectional2 {n : ℕ} (r v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, pauliScalar2 (r i + t * v i) * v i ^ 2

def pauliDirectional3 {n : ℕ} (r v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, pauliScalar3 (r i + t * v i) * v i ^ 3

theorem pauliDirectional0_hasDerivAt {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    HasDerivAt (pauliDirectional0 r v) (pauliDirectional1 r v 0) 0 := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => pauliScalar0 (r i + t * v i)) (pauliScalar1 (r i) * v i) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => r i + t * v i) (v i) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i) using 1
      · funext t; simp [mul_comm]
      · simp
    have h0 : r i + 0 * v i = r i := by simp
    exact HasDerivAt.comp (0 : ℝ) (by simpa [h0] using (pauliScalar0_hasDerivAt (hr i).1 (hr i).2)) hlin
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i
  convert hsum using 1
  · funext t; simp [pauliDirectional0]
  · simp [pauliDirectional1]

theorem pauliDirectional1_hasDerivAt {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    HasDerivAt (pauliDirectional1 r v) (pauliDirectional2 r v 0) 0 := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => pauliScalar1 (r i + t * v i) * v i)
        (pauliScalar2 (r i) * v i ^ 2) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => r i + t * v i) (v i) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i) using 1
      · funext t; simp [mul_comm]
      · simp
    have h0 : r i + 0 * v i = r i := by simp
    have hd := (HasDerivAt.comp (0 : ℝ)
      (by simpa [h0] using (pauliScalar1_hasDerivAt (hr i).1 (hr i).2)) hlin).mul_const (v i)
    convert hd using 1
    · funext t; simp [mul_comm]
    · ring
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i
  convert hsum using 1
  · funext t; simp [pauliDirectional1]
  · simp [pauliDirectional2]

theorem pauliDirectional2_hasDerivAt {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    HasDerivAt (pauliDirectional2 r v) (pauliDirectional3 r v 0) 0 := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => pauliScalar2 (r i + t * v i) * v i ^ 2)
        (pauliScalar3 (r i) * v i ^ 3) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => r i + t * v i) (v i) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (r i) using 1
      · funext t; simp [mul_comm]
      · simp
    have h0 : r i + 0 * v i = r i := by simp
    have hd := (HasDerivAt.comp (0 : ℝ)
      (by simpa [h0] using (pauliScalar2_hasDerivAt (hr i).1 (hr i).2)) hlin).mul_const (v i ^ 2)
    convert hd using 1
    · funext t; simp [mul_comm]
    · ring
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i
  convert hsum using 1
  · funext t; simp [pauliDirectional2]
  · simp [pauliDirectional3]

theorem pauliScalar_selfConcordant {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℝ) :
    |pauliScalar3 r * v ^ 3| ≤ 2 * (pauliScalar2 r * v ^ 2) ^ ((3 : ℝ) / 2) := by
  let a : ℝ := r⁻¹
  let b : ℝ := (1 - r)⁻¹
  have ha : 0 < a := inv_pos.mpr hr0
  have hb : 0 < b := inv_pos.mpr (sub_pos.mpr hr1)
  have h2 : pauliScalar2 r = a ^ 2 + b ^ 2 := rfl
  have h3 : pauliScalar3 r = 2 * (b ^ 3 - a ^ 3) := by
    unfold pauliScalar3; dsimp [a, b]; ring
  have hpoly : (b ^ 3 - a ^ 3) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 3 := by
    have hdiff : (a ^ 2 + b ^ 2) ^ 3 - (b ^ 3 - a ^ 3) ^ 2 =
        a ^ 2 * b ^ 2 * (3 * a ^ 2 + 2 * a * b + 3 * b ^ 2) := by ring
    have hnn : 0 ≤ a ^ 2 * b ^ 2 * (3 * a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
    linarith
  have hsq : (pauliScalar3 r * v ^ 3) ^ 2 ≤ 4 * (pauliScalar2 r * v ^ 2) ^ 3 := by
    rw [h3, h2]
    calc (2 * (b ^ 3 - a ^ 3) * v ^ 3) ^ 2
        = 4 * (b ^ 3 - a ^ 3) ^ 2 * (v ^ 2) ^ 3 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) ^ 3 * (v ^ 2) ^ 3 := by gcongr
      _ = 4 * ((a ^ 2 + b ^ 2) * v ^ 2) ^ 3 := by ring
  have hrhs_nn : 0 ≤ pauliScalar2 r * v ^ 2 := by rw [h2]; positivity
  have hsqrt_le : |pauliScalar3 r * v ^ 3| ≤
      2 * Real.sqrt ((pauliScalar2 r * v ^ 2) ^ 3) := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((pauliScalar3 r * v ^ 3) ^ 2)
        ≤ Real.sqrt (4 * (pauliScalar2 r * v ^ 2) ^ 3) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 ^ 2 * (pauliScalar2 r * v ^ 2) ^ 3) := by norm_num
      _ = 2 * Real.sqrt ((pauliScalar2 r * v ^ 2) ^ 3) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hrpow : (pauliScalar2 r * v ^ 2) ^ ((3 : ℝ) / 2) =
      Real.sqrt ((pauliScalar2 r * v ^ 2) ^ 3) := by
    rw [show ((3 : ℝ) / 2) = (3 : ℕ) * ((1 : ℝ) / 2) by norm_num,
      Real.rpow_mul hrhs_nn, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hrpow]
  exact hsqrt_le

theorem pauliDirectional_nesterov_selfConcordant {n : ℕ} (r v : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    |pauliDirectional3 r v 0| ≤ 2 * (pauliDirectional2 r v 0) ^ ((3 : ℝ) / 2) := by
  let x : Fin n → ℝ := fun i => Real.sqrt (pauliScalar2 (r i) * v i ^ 2)
  have hx_sq : ∀ i : Fin n, x i ^ 2 = pauliScalar2 (r i) * v i ^ 2 := fun i =>
    Real.sq_sqrt (by have h := (hr i).1; unfold pauliScalar2; positivity)
  have hd2_eq : pauliDirectional2 r v 0 = ∑ i : Fin n, x i ^ 2 := by
    simp only [pauliDirectional2, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => (hx_sq i).symm
  have hd2_nn : 0 ≤ pauliDirectional2 r v 0 := by
    rw [hd2_eq]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hterm : ∀ i : Fin n, |pauliScalar3 (r i) * v i ^ 3| ≤ 2 * x i ^ 3 := by
    intro i
    have hsc := pauliScalar_selfConcordant (hr i).1 (hr i).2 (v i)
    have hrpow : (pauliScalar2 (r i) * v i ^ 2) ^ ((3 : ℝ) / 2) = x i ^ 3 := by
      have hnn : 0 ≤ pauliScalar2 (r i) * v i ^ 2 := by unfold pauliScalar2; positivity
      dsimp [x]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]
      norm_num
    rwa [hrpow] at hsc
  have hxi_le : ∀ i : Fin n, x i ≤ Real.sqrt (pauliDirectional2 r v 0) := fun i => by
    have hle : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    calc x i = Real.sqrt (x i ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin n, x j ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (pauliDirectional2 r v 0) := by rw [hd2_eq]
  have hsum_le : ∑ i : Fin n, x i ^ 3 ≤
      Real.sqrt (pauliDirectional2 r v 0) * pauliDirectional2 r v 0 := by
    calc ∑ i : Fin n, x i ^ 3
        = ∑ i : Fin n, x i * x i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin n, Real.sqrt (pauliDirectional2 r v 0) * x i ^ 2 := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hxi_le i) (sq_nonneg _)
      _ = Real.sqrt (pauliDirectional2 r v 0) * pauliDirectional2 r v 0 := by
            rw [← Finset.mul_sum, ← hd2_eq]
  have hrpow_d2 : (pauliDirectional2 r v 0) ^ ((3 : ℝ) / 2) =
      Real.sqrt (pauliDirectional2 r v 0) * pauliDirectional2 r v 0 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add' hd2_nn (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  calc |pauliDirectional3 r v 0|
      ≤ ∑ i : Fin n, |pauliScalar3 (r i) * v i ^ 3| := by
          simp only [pauliDirectional3, zero_mul, add_zero]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 2 * x i ^ 3 := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i : Fin n, x i ^ 3 := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.sqrt (pauliDirectional2 r v 0) * pauliDirectional2 r v 0) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 2 * (pauliDirectional2 r v 0) ^ ((3 : ℝ) / 2) := by rw [hrpow_d2]

theorem damped_pauli_dikin_step_interior {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (Δ : Fin n → ℝ) :
    let g := pauliDirectional2 r Δ 0
    let step := fun i => Δ i / (1 + Real.sqrt g)
    ∀ i : Fin n, 0 < r i + step i ∧ r i + step i < 1 := by
  intro g step i
  have hg_eq : g = ∑ j : Fin n, pauliScalar2 (r j) * Δ j ^ 2 := by
    simp [g, pauliDirectional2]
  have hg_nn : 0 ≤ g := by
    rw [hg_eq]
    exact Finset.sum_nonneg fun j _ => by
      have h := (hr j).1; unfold pauliScalar2; positivity
  have hden_pos : 0 < 1 + Real.sqrt g := by linarith [Real.sqrt_nonneg g]
  have hri0 : 0 < r i := (hr i).1
  have hri1 : 0 < 1 - r i := sub_pos.mpr (hr i).2
  have hle_g : pauliScalar2 (r i) * Δ i ^ 2 ≤ g := by
    rw [hg_eq]
    exact Finset.single_le_sum (f := fun j => pauliScalar2 (r j) * Δ j ^ 2)
      (fun j _ => by have h := (hr j).1; unfold pauliScalar2; positivity)
      (Finset.mem_univ i)
  have h_r : (Δ i / r i) ^ 2 ≤ g := by
    have h1 : (Δ i / r i) ^ 2 ≤ pauliScalar2 (r i) * Δ i ^ 2 := by
      unfold pauliScalar2
      rw [div_pow, inv_pow, inv_pow]
      have hnn : 0 ≤ ((1 - r i) ^ 2)⁻¹ * Δ i ^ 2 := by positivity
      linarith [show (r i ^ 2)⁻¹ * Δ i ^ 2 = Δ i ^ 2 / r i ^ 2 by ring]
    exact h1.trans hle_g
  have h_1r : (Δ i / (1 - r i)) ^ 2 ≤ g := by
    have h1 : (Δ i / (1 - r i)) ^ 2 ≤ pauliScalar2 (r i) * Δ i ^ 2 := by
      unfold pauliScalar2
      rw [div_pow, inv_pow, inv_pow]
      have hnn : 0 ≤ (r i ^ 2)⁻¹ * Δ i ^ 2 := by positivity
      linarith [show ((1 - r i) ^ 2)⁻¹ * Δ i ^ 2 = Δ i ^ 2 / (1 - r i) ^ 2 by ring]
    exact h1.trans hle_g
  have habs_r : |Δ i| / r i < 1 + Real.sqrt g := by
    have hsq : |Δ i| / r i ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hri0.le), div_pow, sq_abs]
      exact Real.sqrt_le_sqrt (by simpa [div_pow] using h_r)
    linarith
  have habs_1r : |Δ i| / (1 - r i) < 1 + Real.sqrt g := by
    have hsq : |Δ i| / (1 - r i) ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hri1.le), div_pow, sq_abs]
      exact Real.sqrt_le_sqrt (by simpa [div_pow] using h_1r)
    linarith
  have hstep_abs_r : |step i| < r i := by
    dsimp [step]
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, mul_comm]
    exact (div_lt_iff₀ hri0).mp habs_r
  have hstep_abs_1r : |step i| < 1 - r i := by
    dsimp [step]
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, mul_comm]
    exact (div_lt_iff₀ hri1).mp habs_1r
  exact ⟨by linarith [(abs_lt.mp hstep_abs_r).1], by linarith [(abs_lt.mp hstep_abs_1r).2]⟩

private theorem posDef_eigenvector_spectral_bounds {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) (hIR : (1 - R).PosDef) :
    let U := (hR.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let r := hR.1.eigenvalues
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      R = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ ∧
      1 - R = U * Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ)) * Uᴴ ∧
      (∀ i : Fin n, 0 < r i ∧ r i < 1) := by
  intro U r
  have hU1 : U * Uᴴ = 1 := by
    have hm := Matrix.mem_unitaryGroup_iff.mp hR.1.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hm
  have hU2 : Uᴴ * U = 1 := by
    have hm := Matrix.mem_unitaryGroup_iff'.mp hR.1.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using hm
  have hspec : R = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := by
    have hs := hR.1.spectral_theorem
    simpa [U, r, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hspec1R : 1 - R = U * Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ)) * Uᴴ := by
    calc 1 - R
        = U * (1 : Matrix (Fin n) (Fin n) ℂ) * Uᴴ -
            U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hU1, ← hspec]
      _ = U * (1 - Matrix.diagonal (fun i => (r i : ℂ))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  have hr_bounds : ∀ i : Fin n, 0 < r i ∧ r i < 1 := by
    intro i
    refine ⟨hR.eigenvalues_pos i, ?_⟩
    let w : Fin n → ℂ := U *ᵥ Pi.single i (1 : ℂ)
    have hw : w ≠ 0 := by
      intro h0
      have hsingle : (Pi.single i (1 : ℂ) : Fin n → ℂ) = 0 := by
        calc (Pi.single i (1 : ℂ) : Fin n → ℂ)
            = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i (1 : ℂ) :=
                (Matrix.one_mulVec _).symm
          _ = (Uᴴ * U) *ᵥ Pi.single i (1 : ℂ) := by rw [hU2]
          _ = Uᴴ *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hi := congrFun hsingle i
      simp at hi
    have hpos := hIR.re_dotProduct_pos hw
    have hdot : star w ⬝ᵥ ((1 - R) *ᵥ w) = ((1 - r i : ℝ) : ℂ) := by
      have hmul : (1 - R) *ᵥ w = U *ᵥ (Matrix.diagonal (fun j => ((1 - r j : ℝ) : ℂ)) *ᵥ
          Pi.single i (1 : ℂ)) := by
        simp only [hspec1R, w, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU2, Matrix.mul_one]
      rw [hmul]
      have hvec : Matrix.diagonal (fun j => ((1 - r j : ℝ) : ℂ)) *ᵥ Pi.single i (1 : ℂ) =
          Pi.single i ((1 - r i : ℝ) : ℂ) := by
        ext j; by_cases hji : j = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hji]
      rw [hvec]
      dsimp [w]
      have hU_dot : star (U *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ
          (U *ᵥ Pi.single i ((1 - r i : ℝ) : ℂ)) =
          star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single i ((1 - r i : ℝ) : ℂ) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1
        calc star (U *ᵥ Pi.single i (1 : ℂ)) ᵥ* U
            = star (Uᴴ *ᵥ (U *ᵥ Pi.single i (1 : ℂ))) := by
                ext a
                simp [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
          _ = star (Pi.single i (1 : ℂ)) := by
                rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      rw [hU_dot]
      simp [dotProduct, Pi.single_apply]
    rw [hdot, RCLike.re_to_complex, Complex.ofReal_re] at hpos
    linarith
  exact ⟨hU1, hU2, hspec, hspec1R, hr_bounds⟩

private theorem posDef_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hdet
  have hpos := hA.re_dotProduct_pos hv0
  simp [hv] at hpos

private theorem spectral_inv_eq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℂ} (hAdet : A.det ≠ 0)
    (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    A⁻¹ = U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ := by
  let Ainv : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ
  have hmul : A * Ainv = 1 := by
    rw [hspec]
    dsimp [Ainv]
    calc U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
            Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply, hd i]
            · simp [Matrix.diagonal_apply, hij]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹ * (A * Ainv) := by rw [hmul]
    _ = (A⁻¹ * A) * Ainv := (Matrix.mul_assoc _ _ _).symm
    _ = Ainv := by rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.one_mul]

def pauliMatrixHessian {n : ℕ} (R V W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((R⁻¹ * V * R⁻¹ * W).trace).re + (((1 - R)⁻¹ * V * (1 - R)⁻¹ * W).trace).re

private theorem scalar_mul_conj_re_eq (d1 d2 : ℝ) (z : ℂ) :
    (d1 : ℂ) * z * ((d2 : ℂ) * star z) = ((d1 * d2 * Complex.normSq z : ℝ) : ℂ) := by
  calc (d1 : ℂ) * z * ((d2 : ℂ) * star z)
      = (d1 : ℂ) * (d2 : ℂ) * (z * star z) := by ring
    _ = ((d1 * d2 * Complex.normSq z : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]; push_cast; ring

private theorem pauliMatrixHessian_pos_aux {n : ℕ}
    (U V R : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℝ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hr_bounds : ∀ i : Fin n, 0 < r i ∧ r i < 1)
    (hRinv : R⁻¹ = U * Matrix.diagonal (fun i => ((r i)⁻¹ : ℂ)) * Uᴴ)
    (hIRinv : (1 - R)⁻¹ = U * Matrix.diagonal (fun i => (((1 - r i)⁻¹ : ℝ) : ℂ)) * Uᴴ)
    (hV : V.IsHermitian) (hVne : V ≠ 0) :
    0 < pauliMatrixHessian R V V := by
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V * U
  have hWH : Wᴴ = W := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hV.eq, Matrix.mul_assoc]
  have hWne : W ≠ 0 := by
    intro h0
    apply hVne
    calc V = 1 * V * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (U * Uᴴ) * V * (U * Uᴴ) := by rw [hU1]
      _ = U * W * Uᴴ := by dsimp [W]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hdiag_trace : ∀ d : Fin n → ℝ,
      let D := Matrix.diagonal (fun i => (d i : ℂ))
      ((U * D * Uᴴ * V * (U * D * Uᴴ) * V).trace).re =
        ∑ i : Fin n, ∑ j : Fin n, d i * d j * Complex.normSq (W i j) := by
    intro d D
    have hconj : U * D * Uᴴ * V * (U * D * Uᴴ) * V = U * (D * W * D * W) * Uᴴ := by
      calc U * D * Uᴴ * V * (U * D * Uᴴ) * V
          = U * D * (Uᴴ * V * U) * D * (Uᴴ * V * 1) := by
              simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = U * D * (Uᴴ * V * U) * D * (Uᴴ * V * (U * Uᴴ)) := by rw [hU1]
        _ = U * (D * W * D * W) * Uᴴ := by dsimp [W]; simp only [Matrix.mul_assoc]
    have htr : (U * (D * W * D * W) * Uᴴ).trace = (D * W * D * W).trace := by
      calc (U * (D * W * D * W) * Uᴴ).trace
          = (Uᴴ * (U * (D * W * D * W))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * (D * W * D * W)).trace := by rw [← Matrix.mul_assoc]
        _ = (D * W * D * W).trace := by rw [hU2, Matrix.one_mul]
    rw [hconj, htr]
    have htr_expand : (D * W * D * W).trace =
        ∑ i : Fin n, ∑ j : Fin n, ((d i * d j * Complex.normSq (W i j) : ℝ) : ℂ) := by
      have hDW : ∀ a b : Fin n, (D * W) a b = (d a : ℂ) * W a b := fun a b => by
        simp [D, Matrix.diagonal_mul]
      rw [show D * W * D * W = (D * W) * (D * W) by rw [Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hDW]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : W j i = star (W i j) := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hWH
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hji]
      exact scalar_mul_conj_re_eq (d i) (d j) (W i j)
    rw [htr_expand]
    simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (r i)⁻¹ * (r j)⁻¹ * Complex.normSq (W i j) := by
    have hne : ∃ i j : Fin n, W i j ≠ 0 := by
      by_contra hall; push_neg at hall; apply hWne; ext i j; exact hall i j
    obtain ⟨i₀, j₀, hij₀⟩ := hne
    have hterm_pos : 0 < (r i₀)⁻¹ * (r j₀)⁻¹ * Complex.normSq (W i₀ j₀) :=
      mul_pos (mul_pos (inv_pos.mpr (hr_bounds i₀).1) (inv_pos.mpr (hr_bounds j₀).1))
        (Complex.normSq_pos.mpr hij₀)
    have hle1 : (r i₀)⁻¹ * (r j₀)⁻¹ * Complex.normSq (W i₀ j₀) ≤
        ∑ j : Fin n, (r i₀)⁻¹ * (r j)⁻¹ * Complex.normSq (W i₀ j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg
        (inv_pos.mpr (hr_bounds i₀).1).le (inv_pos.mpr (hr_bounds j).1).le)
        (Complex.normSq_nonneg (W i₀ j))) (Finset.mem_univ j₀)
    have hle2 : ∑ j : Fin n, (r i₀)⁻¹ * (r j)⁻¹ * Complex.normSq (W i₀ j) ≤
        ∑ i : Fin n, ∑ j : Fin n, (r i)⁻¹ * (r j)⁻¹ * Complex.normSq (W i j) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (inv_pos.mpr (hr_bounds i).1).le (inv_pos.mpr (hr_bounds j).1).le)
          (Complex.normSq_nonneg (W i j))) (Finset.mem_univ i₀)
    linarith
  have h2_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (1 - r i)⁻¹ * (1 - r j)⁻¹ * Complex.normSq (W i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (inv_pos.mpr (sub_pos.mpr (hr_bounds i).2)).le
        (inv_pos.mpr (sub_pos.mpr (hr_bounds j).2)).le) (Complex.normSq_nonneg (W i j))
  have hRinv' : R⁻¹ = U * Matrix.diagonal (fun i => (((r i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    simpa [Complex.ofReal_inv] using hRinv
  unfold pauliMatrixHessian
  rw [hRinv', hIRinv, hdiag_trace (fun i => (r i)⁻¹), hdiag_trace (fun i => (1 - r i)⁻¹)]
  exact add_pos_of_pos_of_nonneg hsum_pos h2_nn

theorem pauliMatrixHessian_pos {n : ℕ} {R V : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosDef) (hIR : (1 - R).PosDef) (hV : V.IsHermitian) (hVne : V ≠ 0) :
    0 < pauliMatrixHessian R V V := by
  have hspec := posDef_eigenvector_spectral_bounds hR hIR
  generalize (hR.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hspec
  generalize hR.1.eigenvalues = r at hspec
  obtain ⟨hU1, hU2, hspecR, hspec1R, hr_bounds⟩ := hspec
  have hRinv : R⁻¹ = U * Matrix.diagonal (fun i => ((r i)⁻¹ : ℂ)) * Uᴴ :=
    spectral_inv_eq U hU1 hU2 r (fun i => (hr_bounds i).1.ne') (posDef_det_ne_zero hR) hspecR
  have hIRinv : (1 - R)⁻¹ = U * Matrix.diagonal (fun i => (((1 - r i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    simpa [Complex.ofReal_inv] using
      spectral_inv_eq U hU1 hU2 (fun i => 1 - r i)
        (fun i => (sub_pos.mpr (hr_bounds i).2).ne') (posDef_det_ne_zero hIR) hspec1R
  exact pauliMatrixHessian_pos_aux U V R r hU1 hU2 hr_bounds hRinv hIRinv hV hVne

def erlangenMatrixGeodesic {n : Type*} [Fintype n] [DecidableEq n]
    (Xhalf PowerTerm : Matrix n n ℂ) : Matrix n n ℂ :=
  Xhalf * PowerTerm * Xhalf

theorem erlangenMatrixGeodesic_congruence {n : ℕ}
    (G X Xhalf XhalfG PowerTerm : Matrix (Fin n) (Fin n) ℂ)
    (hXhalf : Xhalf * Xhalf = X) (hXhalfH : Xhalfᴴ = Xhalf)
    (hXG : XhalfG * XhalfG = G * X * Gᴴ) (hXGH : XhalfGᴴ = XhalfG)
    (hXGdet : XhalfG.det ≠ 0) :
    let U := XhalfG⁻¹ * G * Xhalf
    U * Uᴴ = 1 ∧
      erlangenMatrixGeodesic XhalfG (U * PowerTerm * Uᴴ) =
        G * erlangenMatrixGeodesic Xhalf PowerTerm * Gᴴ := by
  intro U
  have hL : XhalfG⁻¹ * XhalfG = 1 := Matrix.nonsing_inv_mul XhalfG (isUnit_iff_ne_zero.mpr hXGdet)
  have hR : XhalfG * XhalfG⁻¹ = 1 := Matrix.mul_nonsing_inv XhalfG (isUnit_iff_ne_zero.mpr hXGdet)
  have hinvH : (XhalfG⁻¹)ᴴ = XhalfG⁻¹ := by
    have h := congrArg Matrix.conjTranspose hR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hXGH] at h
    calc (XhalfG⁻¹)ᴴ = (XhalfG⁻¹)ᴴ * (XhalfG * XhalfG⁻¹) := by rw [hR, Matrix.mul_one]
      _ = ((XhalfG⁻¹)ᴴ * XhalfG) * XhalfG⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = XhalfG⁻¹ := by rw [h, Matrix.one_mul]
  have hU_conj : Uᴴ = Xhalf * Gᴴ * XhalfG⁻¹ := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXhalfH, hinvH, Matrix.mul_assoc]
  have hU : U * Uᴴ = 1 := by
    rw [hU_conj]
    dsimp [U]
    calc XhalfG⁻¹ * G * Xhalf * (Xhalf * Gᴴ * XhalfG⁻¹)
        = XhalfG⁻¹ * (G * (Xhalf * Xhalf) * Gᴴ) * XhalfG⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = XhalfG⁻¹ * (XhalfG * XhalfG) * XhalfG⁻¹ := by rw [hXhalf, hXG]
      _ = (XhalfG⁻¹ * XhalfG) * (XhalfG * XhalfG⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL, hR, Matrix.one_mul]
  have hG : XhalfG * U = G * Xhalf := by
    dsimp [U]
    calc XhalfG * (XhalfG⁻¹ * G * Xhalf)
        = (XhalfG * (XhalfG⁻¹ * G)) * Xhalf := by rw [← Matrix.mul_assoc]
      _ = ((XhalfG * XhalfG⁻¹) * G) * Xhalf := by rw [← Matrix.mul_assoc XhalfG XhalfG⁻¹ G]
      _ = G * Xhalf := by rw [hR, Matrix.one_mul]
  have hGH : Uᴴ * XhalfG = Xhalf * Gᴴ := by
    rw [hU_conj]
    calc Xhalf * Gᴴ * XhalfG⁻¹ * XhalfG
        = Xhalf * Gᴴ * (XhalfG⁻¹ * XhalfG) := by rw [Matrix.mul_assoc]
      _ = Xhalf * Gᴴ := by rw [hL, Matrix.mul_one]
  refine ⟨hU, ?_⟩
  unfold erlangenMatrixGeodesic
  calc XhalfG * (U * PowerTerm * Uᴴ) * XhalfG
      = (XhalfG * U) * PowerTerm * (Uᴴ * XhalfG) := by
          rw [Matrix.mul_assoc XhalfG (U * PowerTerm * Uᴴ) XhalfG]
          rw [Matrix.mul_assoc (U * PowerTerm) Uᴴ XhalfG]
          rw [Matrix.mul_assoc U PowerTerm (Uᴴ * XhalfG)]
          rw [← Matrix.mul_assoc XhalfG U (PowerTerm * (Uᴴ * XhalfG))]
          rw [← Matrix.mul_assoc (XhalfG * U) PowerTerm (Uᴴ * XhalfG)]
    _ = (G * Xhalf) * PowerTerm * (Xhalf * Gᴴ) := by rw [hG, hGH]
    _ = G * (Xhalf * PowerTerm * Xhalf) * Gᴴ := by
          simp only [Matrix.mul_assoc]

end PauliBarrierNesterovDikinAndErlangen

section BKMSusceptibilityAndCollectiveBarrier

private theorem IsHermPosDef_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : A⁻¹.PosDef :=
  hA.inv

private theorem trace_conjTranspose_mul_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ((Xᴴ * M * X).trace).re ∧
      (((Xᴴ * M * X).trace).re = 0 ↔ X = 0) := by
  have hcol : ((Xᴴ * M * X).trace).re =
      ∑ j : Fin n, (star (fun i => X i j) ⬝ᵥ (M *ᵥ fun i => X i j)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, dotProduct, Pi.star_apply, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  have hnn : ∀ j : Fin n, 0 ≤ (star (fun i => X i j) ⬝ᵥ (M *ᵥ fun i => X i j)).re := by
    intro j
    by_cases h0 : (fun i => X i j) = 0
    · simp [h0]
    · exact (hM.re_dotProduct_pos h0).le
  rw [hcol]
  refine ⟨Finset.sum_nonneg fun j _ => hnn j, ?_⟩
  constructor
  · intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)] at h0
    ext i j
    have hj := h0 j (Finset.mem_univ j)
    have hcol0 : (fun k => X k j) = 0 := by
      by_contra hne
      exact (hM.re_dotProduct_pos hne).ne' hj
    exact congrFun hcol0 i
  · intro hX
    subst hX
    exact Finset.sum_eq_zero fun j _ => by
      change (star (0 : Fin n → ℂ) ⬝ᵥ (M *ᵥ 0)).re = 0
      simp

theorem bkm_lyapunov_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (X : Matrix (Fin n) (Fin n) ℂ)
    (hlyap : A⁻¹ * X + X * A⁻¹ = 0) : X = 0 := by
  have hAinv : A⁻¹.PosDef := IsHermPosDef_inv hA
  have hmul : (Xᴴ * (A⁻¹ * X + X * A⁻¹)).trace = 0 := by
    rw [hlyap, Matrix.mul_zero, Matrix.trace_zero]
  have hsplit : ((Xᴴ * (A⁻¹ * X + X * A⁻¹)).trace).re =
      ((Xᴴ * A⁻¹ * X).trace).re + ((X * A⁻¹ * Xᴴ).trace).re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_assoc Xᴴ A⁻¹ X]
    congr 1
    rw [Matrix.trace_mul_comm]
  have h1 := trace_conjTranspose_mul_pos hAinv X
  have h2 := trace_conjTranspose_mul_pos hAinv Xᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h2
  have hre : ((Xᴴ * (A⁻¹ * X + X * A⁻¹)).trace).re = 0 := by rw [hmul, Complex.zero_re]
  rw [hsplit] at hre
  have h0 : ((Xᴴ * A⁻¹ * X).trace).re = 0 := by linarith [h1.1, h2.1]
  exact h1.2.mp h0

theorem bkm_primal_dual_identity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (X dΘ : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (hlyap : A⁻¹ * X + X * A⁻¹ = dΘ) :
    ((dΘ * X).trace).re = 2 * ((Xᴴ * A⁻¹ * X).trace).re ∧
      (X ≠ 0 → 0 < ((dΘ * X).trace).re) := by
  have hAinv : A⁻¹.PosDef := IsHermPosDef_inv hA
  have htr : (dΘ * X).trace = 2 * (Xᴴ * A⁻¹ * X).trace := by
    rw [← hlyap, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc A⁻¹ X X,
      Matrix.trace_mul_comm A⁻¹ (X * X)]
    have h1 : (X * X * A⁻¹).trace = (X * A⁻¹ * X).trace := by
      rw [Matrix.mul_assoc X X A⁻¹, Matrix.trace_mul_comm X (X * A⁻¹)]
    rw [h1, hX.eq]
    rw [two_mul]
  have hre : ((dΘ * X).trace).re = 2 * ((Xᴴ * A⁻¹ * X).trace).re := by
    rw [htr]; simp
  refine ⟨hre, fun hXne => ?_⟩
  rw [hre]
  have hpos := trace_conjTranspose_mul_pos hAinv X
  have hgt : 0 < ((Xᴴ * A⁻¹ * X).trace).re :=
    lt_of_le_of_ne hpos.1 (fun h0 => hXne (hpos.2.mp h0.symm))
  linarith

def collectiveRadicalBarrier (κI4 P Y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * P ^ 2 + κI4 / Y ^ 2

theorem collectiveRadicalBarrier_sublevel_bounded_away_from_zero
    {κI4 E₀ P Y : ℝ} (hκ : 0 < κI4) (hE : 0 < E₀) (hY : Y ≠ 0)
    (hle : collectiveRadicalBarrier κI4 P Y ≤ E₀) :
    κI4 / E₀ ≤ Y ^ 2 := by
  unfold collectiveRadicalBarrier at hle
  have hP : 0 ≤ (1 / 2 : ℝ) * P ^ 2 := by positivity
  have hκY : κI4 / Y ^ 2 ≤ E₀ := by linarith [hκ]
  have hY2 : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
  rw [div_le_iff₀ hE]
  have := (div_le_iff₀ hY2).mp hκY
  linarith

end BKMSusceptibilityAndCollectiveBarrier

section PureStateObstructionAndCayleyOrbit

def morrisonKaufmanOp {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R * (1 - R) * X + X * R * (1 - R)

theorem pure_state_metriplectic_obstruction {n : ℕ} (R X : Matrix (Fin n) (Fin n) ℂ)
    (hpure : R * R = R) :
    morrisonKaufmanOp R X = 0 := by
  have hR1R : R * (1 - R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hpure, sub_self]
  unfold morrisonKaufmanOp
  rw [hR1R, Matrix.zero_mul, zero_add, Matrix.mul_assoc X R (1 - R), hR1R, Matrix.mul_zero]

theorem pure_state_double_commutator_zero {n : ℕ} (R G : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : R * G - G * R = 0) :
    R * (R * G - G * R) - (R * G - G * R) * R = 0 := by
  rw [hcomm, Matrix.mul_zero, Matrix.zero_mul, sub_self]

theorem mixed_state_morrisonKaufman_pos {n : ℕ} {R X : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosDef) (hIR : (1 - R).PosDef) (hXH : X.IsHermitian) (hXne : X ≠ 0) :
    0 < ((X * morrisonKaufmanOp R X).trace).re := by
  obtain ⟨hU1, hU2, hspecR, hspec1R, hr_bounds⟩ := posDef_eigenvector_spectral_bounds hR hIR
  let U := (hR.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let r := hR.1.eigenvalues
  let D := Matrix.diagonal (fun i => (r i * (1 - r i) : ℂ))
  have hR1R : R * (1 - R) = U * D * Uᴴ := by
    calc R * (1 - R)
        = (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ)) * Uᴴ) :=
              congrArg₂ (· * ·) hspecR hspec1R
      _ = U * (Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (r i : ℂ)) *
            Matrix.diagonal (fun i => ((1 - r i : ℝ) : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]
      _ = U * D * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [D, hij]
  have htr : (X * morrisonKaufmanOp R X).trace = 2 * (Xᴴ * (U * D * Uᴴ) * X).trace := by
    unfold morrisonKaufmanOp
    have hR1R_r : X * (R * (1 - R) * X) = X * (U * D * Uᴴ) * X := by
      rw [hR1R, Matrix.mul_assoc X (U * D * Uᴴ) X]
    have hR1R_l : X * (X * R * (1 - R)) = X * (X * (U * D * Uᴴ)) := by
      rw [Matrix.mul_assoc X R (1 - R), hR1R]
    rw [Matrix.mul_add, Matrix.trace_add, hR1R_r, hR1R_l]
    have h1 : (X * (U * D * Uᴴ) * X).trace = (Xᴴ * (U * D * Uᴴ) * X).trace := by
      rw [hXH.eq]
    have h2 : (X * (X * (U * D * Uᴴ))).trace = (Xᴴ * (U * D * Uᴴ) * X).trace := by
      rw [Matrix.trace_mul_comm X (X * (U * D * Uᴴ)), hXH.eq]
    rw [h1, h2]
    ring
  have hposM : (U * D * Uᴴ).PosDef := by
    have hDH : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, Matrix.conjTranspose_apply]
      · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hH : (U * D * Uᴴ).IsHermitian := by
      change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hDH, Matrix.mul_assoc]
    refine ⟨hH, fun v hv => ?_⟩
    let w : Fin n → ℂ := Uᴴ *ᵥ ⇑v
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      ext i
      have hvi : (⇑v : Fin n → ℂ) = 0 := by
        calc (⇑v : Fin n → ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ ⇑v := (Matrix.one_mulVec _).symm
          _ = (U * Uᴴ) *ᵥ ⇑v := by rw [hU1]
          _ = U *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact congrFun hvi i
    have hdot : (star ⇑v ⬝ᵥ ((U * D * Uᴴ) *ᵥ ⇑v)) = star w ⬝ᵥ (D *ᵥ w) := by
      have h1 : (U * D * Uᴴ) *ᵥ ⇑v = U *ᵥ (D *ᵥ w) := by
        dsimp [w]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp [w, Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
    have hsum_eq : (v.sum fun i xi => v.sum fun j xj => star xi * (U * D * Uᴴ) i j * xj) =
        star ⇑v ⬝ᵥ ((U * D * Uᴴ) *ᵥ ⇑v) := by
      simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hsum_real : star w ⬝ᵥ (D *ᵥ w) =
        ((∑ i : Fin n, r i * (1 - r i) * Complex.normSq (w i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, D, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def]
      calc (starRingEnd ℂ) (w i) * ((↑(r i) * (1 - ↑(r i))) * w i)
          = ↑(r i) * (1 - ↑(r i)) * (w i * (starRingEnd ℂ) (w i)) := by ring
        _ = ↑(r i * (1 - r i) * Complex.normSq (w i)) := by
            rw [Complex.mul_conj]; push_cast; ring
    rw [hsum_eq, hdot, hsum_real, Complex.zero_lt_real]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hterm : 0 < r i₀ * (1 - r i₀) * Complex.normSq (w i₀) :=
      mul_pos (mul_pos (hr_bounds i₀).1 (sub_pos.mpr (hr_bounds i₀).2)) (Complex.normSq_pos.mpr hi₀)
    have hle := Finset.single_le_sum (fun i _ =>
      mul_nonneg (mul_nonneg (hr_bounds i).1.le (sub_pos.mpr (hr_bounds i).2).le)
        (Complex.normSq_nonneg (w i))) (Finset.mem_univ i₀)
    linarith
  have hpos := trace_conjTranspose_mul_pos hposM X
  have hgt : 0 < ((Xᴴ * (U * D * Uᴴ) * X).trace).re :=
    lt_of_le_of_ne hpos.1 (fun h0 => hXne (hpos.2.mp h0.symm))
  rw [htr]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

def projPerp {n : ℕ} (H Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Y - (((((Hᴴ * Y).trace).re / ((Hᴴ * H).trace).re : ℝ) : ℂ) • H)

theorem projected_metriplectic_conserves_energy {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H ≠ 0) (Y : Matrix (Fin n) (Fin n) ℂ) :
    ((Hᴴ * projPerp H Y).trace).re = 0 := by
  have hHtr : ((Hᴴ * H).trace).re ≠ 0 := (trace_conjTranspose_self_ne_zero_iff H).mpr hH
  unfold projPerp
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, div_mul_cancel₀ _ hHtr, sub_self]

theorem projected_metriplectic_entropy_ascent {n : ℕ}
    {R H dS : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosDef) (hIR : (1 - R).PosDef)
    (hHH : H.IsHermitian) (hHne : H ≠ 0) (hdSH : dS.IsHermitian) :
    let Y := projPerp H dS
    let dR := projPerp H (morrisonKaufmanOp R Y)
    0 ≤ ((dSᴴ * dR).trace).re := by
  intro Y dR
  have hYH : Y.IsHermitian := by
    change Yᴴ = Y
    dsimp [Y, projPerp]
    rw [Matrix.conjTranspose_sub, smul_real_conjTranspose, hdSH.eq, hHH.eq]
  have hsym : ((dSᴴ * dR).trace).re = ((Yᴴ * morrisonKaufmanOp R Y).trace).re := by
    have hdS_eq : dS = Y + (((((Hᴴ * dS).trace).re / ((Hᴴ * H).trace).re : ℝ) : ℂ) • H) := by
      dsimp [Y, projPerp]; abel
    have hH_orth := projected_metriplectic_conserves_energy hHne (morrisonKaufmanOp R Y)
    have h1 : ((dSᴴ * dR).trace).re = ((Yᴴ * dR).trace).re := by
      nth_rw 1 [hdS_eq]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_mul, Matrix.trace_add,
        Complex.add_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        hH_orth, mul_zero, add_zero]
    have h2 : ((Yᴴ * dR).trace).re = ((Yᴴ * morrisonKaufmanOp R Y).trace).re := by
      dsimp [dR, projPerp]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul]
      have hYH_H : ((Yᴴ * H).trace).re = 0 := by
        have hY_perp := projected_metriplectic_conserves_energy hHne dS
        have hconj : star (Hᴴ * Y).trace = (Yᴴ * H).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        have hre : ((Yᴴ * H).trace).re = ((Hᴴ * Y).trace).re := by
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hre, hY_perp]
      rw [Complex.smul_re, hYH_H, smul_eq_mul, mul_zero, sub_zero]
    exact h1.trans h2
  rw [hsym, hYH.eq]
  by_cases hY0 : Y = 0
  · rw [hY0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  · exact (mixed_state_morrisonKaufman_pos hR hIR hYH hY0).le

def seaSafeRotor {n : ℕ} (K R δmetric : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let Ωrot := R * δmetric - δmetric * R
  (1 / 2 : ℝ) • (Ωrot + K * Ωrot * K)

def kreinAdjoint {n : ℕ} (K X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  K * Xᴴ * K

theorem seaSafeRotor_properties {n : ℕ}
    (K R δmetric : Matrix (Fin n) (Fin n) ℂ)
    (hK2 : K * K = 1) (hKH : Kᴴ = K) (hRH : Rᴴ = R) (hδH : δmetricᴴ = δmetric) :
    let Ω := seaSafeRotor K R δmetric
    Ωᴴ = -Ω ∧ K * Ω = Ω * K ∧ kreinAdjoint K Ω = -Ω := by
  intro Ω
  let Ωrot := R * δmetric - δmetric * R
  have hrot_skew : Ωrotᴴ = -Ωrot := by
    dsimp [Ωrot]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRH, hδH]
    noncomm_ring
  have hskew : Ωᴴ = -Ω := by
    dsimp [Ω, seaSafeRotor]
    rw [smul_real_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hKH, hrot_skew, Matrix.neg_mul, Matrix.mul_neg,
      ← neg_add, smul_neg]
    dsimp [Ωrot]
    simp only [Matrix.mul_assoc]
  have hcomm : K * Ω = Ω * K := by
    dsimp [Ω, seaSafeRotor]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc K * (Ωrot + K * Ωrot * K)
        = K * Ωrot + K * (K * Ωrot * K) := by rw [Matrix.mul_add]
      _ = K * Ωrot + (K * K) * Ωrot * K := by simp only [Matrix.mul_assoc]
      _ = K * Ωrot + Ωrot * K := by rw [hK2, Matrix.one_mul]
      _ = Ωrot * K + K * Ωrot := add_comm _ _
      _ = Ωrot * K + K * Ωrot * (K * K) := by rw [hK2, Matrix.mul_one]
      _ = (Ωrot + K * Ωrot * K) * K := by
            rw [Matrix.add_mul]
            simp only [Matrix.mul_assoc]
  have hkrein : kreinAdjoint K Ω = -Ω := by
    unfold kreinAdjoint
    rw [hskew, Matrix.mul_neg, Matrix.neg_mul, hcomm, Matrix.mul_assoc, hK2, Matrix.mul_one]
  exact ⟨hskew, hcomm, hkrein⟩

theorem skewHermitian_one_add_det_ne_zero {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ωᴴ = -Ω) (τ : ℝ) :
    (1 + τ • Ω).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 + τ • Ω)).mpr hdet
  have h0 : (star v ⬝ᵥ ((1 + τ • Ω) *ᵥ v)).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
  have hskew_re : (star v ⬝ᵥ (Ω *ᵥ v)).re = 0 := by
    have hconj : star (star v ⬝ᵥ (Ω *ᵥ v)) = star v ⬝ᵥ (Ωᴴ *ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hneg : star (star v ⬝ᵥ (Ω *ᵥ v)) = -(star v ⬝ᵥ (Ω *ᵥ v)) := by
      rw [hconj, hΩ, Matrix.neg_mulVec, dotProduct_neg]
    have hre := congrArg Complex.re hneg
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hvv_re : (star v ⬝ᵥ v).re = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, hskew_re,
      mul_zero, add_zero] at h0
    exact h0
  have hnorm : (star v ⬝ᵥ v).re = ∑ i : Fin n, Complex.normSq (v i) := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at hvv_re
  apply hv0
  ext i
  exact Complex.normSq_eq_zero.mp (hvv_re i (Finset.mem_univ i))

def generatorDampingScale (τ₀ normΩ : ℝ) : ℝ :=
  τ₀ / (1 + normΩ)

theorem generatorDampingScale_bound {τ₀ normΩ : ℝ} (hτ : 0 < τ₀) (hΩ : 0 ≤ normΩ) :
    0 < generatorDampingScale τ₀ normΩ ∧
      generatorDampingScale τ₀ normΩ * normΩ < τ₀ := by
  have hden : 0 < 1 + normΩ := by linarith [hΩ]
  refine ⟨div_pos hτ hden, ?_⟩
  unfold generatorDampingScale
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  linarith

def cayleyTransform {n : ℕ} (τ : ℝ) (Ω : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - τ • Ω) * (1 + τ • Ω)⁻¹

theorem cayley_krein_unitary_and_preserves_projector {n : ℕ}
    (K R δmetric : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (hK2 : K * K = 1) (hKH : Kᴴ = K) (hRH : Rᴴ = R) (hδH : δmetricᴴ = δmetric)
    (hpure : R * R = R) :
    let Ω := seaSafeRotor K R δmetric
    let C := cayleyTransform τ Ω
    let Rnext := C * R * kreinAdjoint K C
    C * kreinAdjoint K C = 1 ∧ kreinAdjoint K C * C = 1 ∧ Rnext * Rnext = Rnext := by
  intro Ω C Rnext
  obtain ⟨hskew, hKΩ, hkrein⟩ := seaSafeRotor_properties K R δmetric hK2 hKH hRH hδH
  have hdet : (1 + τ • Ω).det ≠ 0 := skewHermitian_one_add_det_ne_zero hskew τ
  let W : Matrix (Fin n) (Fin n) ℂ := (1 + τ • Ω)⁻¹
  have hWL : W * (1 + τ • Ω) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hWR : (1 + τ • Ω) * W = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hcomm_pm : (1 - τ • Ω) * (1 + τ • Ω) = (1 + τ • Ω) * (1 - τ • Ω) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  have hcomm_W : (1 - τ • Ω) * W = W * (1 - τ • Ω) := by
    calc (1 - τ • Ω) * W
        = W * (1 + τ • Ω) * (1 - τ • Ω) * W := by rw [hWL, Matrix.one_mul]
      _ = W * ((1 + τ • Ω) * (1 - τ • Ω)) * W := by simp only [Matrix.mul_assoc]
      _ = W * ((1 - τ • Ω) * (1 + τ • Ω)) * W := by rw [hcomm_pm]
      _ = W * (1 - τ • Ω) * ((1 + τ • Ω) * W) := by simp only [Matrix.mul_assoc]
      _ = W * (1 - τ • Ω) := by rw [hWR, Matrix.mul_one]
  have hK_alg : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      kreinAdjoint K (X * Y) = kreinAdjoint K Y * kreinAdjoint K X := by
    intro X Y
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_mul]
    calc K * (Yᴴ * Xᴴ) * K
        = K * Yᴴ * (K * K) * Xᴴ * K := by rw [hK2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (K * Yᴴ * K) * (K * Xᴴ * K) := by simp only [Matrix.mul_assoc]
  have hK1 : kreinAdjoint K (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_one, Matrix.mul_one, hK2]
  have hK_sub : kreinAdjoint K (1 - τ • Ω) = 1 + τ • Ω := by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_sub, smul_real_conjTranspose, Matrix.conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK2, Matrix.mul_smul, Matrix.smul_mul]
    change 1 - τ • kreinAdjoint K Ω = 1 + τ • Ω
    rw [hkrein, smul_neg, sub_neg_eq_add]
  have hK_add : kreinAdjoint K (1 + τ • Ω) = 1 - τ • Ω := by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_add, smul_real_conjTranspose, Matrix.conjTranspose_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hK2, Matrix.mul_smul, Matrix.smul_mul]
    change 1 + τ • kreinAdjoint K Ω = 1 - τ • Ω
    rw [hkrein, smul_neg, ← sub_eq_add_neg]
  have hKW_L : kreinAdjoint K W * (1 - τ • Ω) = 1 := by
    calc kreinAdjoint K W * (1 - τ • Ω)
        = kreinAdjoint K W * kreinAdjoint K (1 + τ • Ω) := by rw [hK_add]
      _ = kreinAdjoint K ((1 + τ • Ω) * W) := (hK_alg (1 + τ • Ω) W).symm
      _ = 1 := by rw [hWR, hK1]
  have hKW_R : (1 - τ • Ω) * kreinAdjoint K W = 1 := by
    calc (1 - τ • Ω) * kreinAdjoint K W
        = kreinAdjoint K (1 + τ • Ω) * kreinAdjoint K W := by rw [hK_add]
      _ = kreinAdjoint K (W * (1 + τ • Ω)) := (hK_alg W (1 + τ • Ω)).symm
      _ = 1 := by rw [hWL, hK1]
  have hKC : kreinAdjoint K C = kreinAdjoint K W * (1 + τ • Ω) := by
    dsimp [C, cayleyTransform]
    rw [hK_alg, hK_sub]
  have hCR : C * kreinAdjoint K C = 1 := by
    calc C * kreinAdjoint K C
        = ((1 - τ • Ω) * W) * (kreinAdjoint K W * (1 + τ • Ω)) := by rw [hKC]; rfl
      _ = (W * (1 - τ • Ω)) * (kreinAdjoint K W * (1 + τ • Ω)) := by rw [hcomm_W]
      _ = W * ((1 - τ • Ω) * kreinAdjoint K W) * (1 + τ • Ω) := by simp only [Matrix.mul_assoc]
      _ = W * (1 + τ • Ω) := by rw [hKW_R, Matrix.mul_one]
      _ = 1 := hWL
  have hCL : kreinAdjoint K C * C = 1 := by
    calc kreinAdjoint K C * C
        = (kreinAdjoint K W * (1 + τ • Ω)) * ((1 - τ • Ω) * W) := by rw [hKC]; rfl
      _ = kreinAdjoint K W * ((1 + τ • Ω) * (1 - τ • Ω)) * W := by simp only [Matrix.mul_assoc]
      _ = kreinAdjoint K W * ((1 - τ • Ω) * (1 + τ • Ω)) * W := by rw [← hcomm_pm]
      _ = (kreinAdjoint K W * (1 - τ • Ω)) * ((1 + τ • Ω) * W) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hKW_L, hWR, Matrix.mul_one]
  have hproj : Rnext * Rnext = Rnext := by
    dsimp [Rnext]
    calc (C * R * kreinAdjoint K C) * (C * R * kreinAdjoint K C)
        = C * R * (kreinAdjoint K C * C) * R * kreinAdjoint K C := by simp only [Matrix.mul_assoc]
      _ = C * (R * R) * kreinAdjoint K C := by rw [hCL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C * R * kreinAdjoint K C := by rw [hpure]
  exact ⟨hCR, hCL, hproj⟩

end PureStateObstructionAndCayleyOrbit

def matE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def matE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem mat2c_noncomm_witness :
    matE01 * matE10 ≠ matE10 * matE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matE01, matE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed T16 non-commutativity witness for `Matrix (Fin n) (Fin n) ℂ` (`n = 2`). -/
theorem geodesic_mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨jordanIndex2, jordanIndex2MP, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [jordanIndex2, jordanIndex2MP, Matrix.mul_apply, Fin.sum_univ_two] at h00

end GeodesicSingularitiesResolution
