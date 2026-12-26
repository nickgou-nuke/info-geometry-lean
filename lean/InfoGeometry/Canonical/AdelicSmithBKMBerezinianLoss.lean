/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicTensorMeasurement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss

open Matrix
open scoped BigOperators

/-! ## 1. Unimodular Smith Invariant-Factor Decomposition (`n × n` over `ℤ`) -/

/-- Certified Smith normal form `U S V = diag(d)` over `ℤ` with `U, V ∈ GL_n(ℤ)`
and divisibility chain `d i ∣ d j` for `i ≤ j`. -/
structure SmithDecomposition {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) where
  U : (Matrix (Fin n) (Fin n) ℤ)ˣ
  V : (Matrix (Fin n) (Fin n) ℤ)ˣ
  d : Fin n → ℤ
  hUV : U.val * S * V.val = Matrix.diagonal d
  hdvd : ∀ i j : Fin n, i ≤ j → d i ∣ d j

/-- A concrete nonsingular Smith decomposition, fixing the normalization used by
the subsequent conditional lemmas without postulating decomposition data. -/
def smithDecomposition_one :
    SmithDecomposition (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  refine ⟨1, 1, fun _ => 1, ?_, ?_⟩
  · simp
  · intro i j hij
    simp

/-- Every unimodular integer matrix `U ∈ GL_n(ℤ)` has `|det U| = 1`. -/
theorem unimodular_det_natAbs_eq_one {n : ℕ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
    U.val.det.natAbs = 1 := by
  have hmul : U.val.det * U.inv.det = 1 := by
    rw [← Matrix.det_mul, show U.val * U.inv = (1 : Matrix (Fin n) (Fin n) ℤ) from U.mul_inv,
      Matrix.det_one]
  have habs : U.val.det.natAbs * U.inv.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, hmul]
    rfl
  exact Nat.eq_one_of_mul_eq_one_right habs

/-- The absolute determinant of an integer matrix equals the product of the
absolute values of its Smith invariant factors. -/
theorem smith_det_natAbs {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (h : SmithDecomposition S) :
    S.det.natAbs = ∏ i : Fin n, (h.d i).natAbs := by
  have hdet := congrArg Matrix.det h.hUV
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have habs := congrArg Int.natAbs hdet
  rw [Int.natAbs_mul, Int.natAbs_mul,
    unimodular_det_natAbs_eq_one h.U, unimodular_det_natAbs_eq_one h.V,
    one_mul, mul_one, Int.natAbs_prod] at habs
  exact habs

/-- Every Smith invariant factor is nonzero when `S` is nonsingular. -/
theorem smith_factor_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (h : SmithDecomposition S) (hS : S.det ≠ 0) (i : Fin n) :
    h.d i ≠ 0 := by
  intro h0
  have hprod : ∏ j : Fin n, (h.d j).natAbs = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  have hdet0 : S.det.natAbs = 0 := (smith_det_natAbs h).trans hprod
  exact hS (Int.natAbs_eq_zero.mp hdet0)

/-- The first Smith invariant factor `d₀` divides every matrix entry `S i j`. -/
theorem smith_first_dvd_entries {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (h : SmithDecomposition S) (hn : 0 < n) (i j : Fin n) :
    h.d ⟨0, hn⟩ ∣ S i j := by
  have hS : S = h.U.inv * Matrix.diagonal h.d * h.V.inv := by
    calc
      S = (1 : Matrix (Fin n) (Fin n) ℤ) * S * (1 : Matrix (Fin n) (Fin n) ℤ) := by
            rw [Matrix.one_mul, Matrix.mul_one]
      _ = (h.U.inv * h.U.val) * S * (h.V.val * h.V.inv) := by
            rw [show h.U.inv * h.U.val = (1 : Matrix (Fin n) (Fin n) ℤ) from h.U.inv_mul,
              show h.V.val * h.V.inv = (1 : Matrix (Fin n) (Fin n) ℤ) from h.V.mul_inv]
      _ = h.U.inv * (h.U.val * S * h.V.val) * h.V.inv := by simp only [Matrix.mul_assoc]
      _ = h.U.inv * Matrix.diagonal h.d * h.V.inv := by rw [h.hUV]
  have hentry : S i j = (h.U.inv * Matrix.diagonal h.d * h.V.inv) i j := congrFun (congrFun hS i) j
  rw [hentry, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  rw [Matrix.mul_apply]
  refine dvd_mul_of_dvd_left ?_ _
  apply Finset.dvd_sum
  intro l _
  by_cases hlk : l = k
  · subst hlk
    simp only [Matrix.diagonal_apply_eq]
    exact dvd_mul_of_dvd_right (h.hdvd ⟨0, hn⟩ l (Fin.le_def.mpr (Nat.zero_le _))) _
  · simp [Matrix.diagonal_apply_ne _ hlk]

/-- The `n`-th power of the first Smith invariant factor divides `det S`. -/
theorem smith_first_pow_dvd_det {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (h : SmithDecomposition S) (hn : 0 < n) :
    h.d ⟨0, hn⟩ ^ n ∣ S.det := by
  have hSdet : S.det = h.U.inv.det * (∏ i : Fin n, h.d i) * h.V.inv.det := by
    have hmul : S = h.U.inv * Matrix.diagonal h.d * h.V.inv := by
      calc
        S = (1 : Matrix (Fin n) (Fin n) ℤ) * S * (1 : Matrix (Fin n) (Fin n) ℤ) := by
              rw [Matrix.one_mul, Matrix.mul_one]
        _ = (h.U.inv * h.U.val) * S * (h.V.val * h.V.inv) := by
              rw [show h.U.inv * h.U.val = (1 : Matrix (Fin n) (Fin n) ℤ) from h.U.inv_mul,
                show h.V.val * h.V.inv = (1 : Matrix (Fin n) (Fin n) ℤ) from h.V.mul_inv]
        _ = h.U.inv * (h.U.val * S * h.V.val) * h.V.inv := by simp only [Matrix.mul_assoc]
        _ = h.U.inv * Matrix.diagonal h.d * h.V.inv := by rw [h.hUV]
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
    exact hd
  rw [hSdet]
  have hdvd_prod : h.d ⟨0, hn⟩ ^ n ∣ ∏ i : Fin n, h.d i := by
    calc
      h.d ⟨0, hn⟩ ^ n = ∏ _i : Fin n, h.d ⟨0, hn⟩ := by simp [Finset.prod_const]
      _ ∣ ∏ i : Fin n, h.d i :=
          Finset.prod_dvd_prod_of_dvd _ _
            (fun i _ => h.hdvd ⟨0, hn⟩ i (Fin.le_def.mpr (Nat.zero_le _)))
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_prod _) _

/-! ## 2. Prime Information Loss `L_p(S) = v_p(|det S|)` -/

/-- Accumulated arithmetic information loss at prime `p` for an `n × n` integer matrix,
defined using Mathlib's `multiplicity` (the non-deprecated form of `padicValNat`). -/
def primeLoss {n : ℕ} (p : ℕ) (S : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  multiplicity p S.det.natAbs

theorem primeLoss_unimodular_left {n : ℕ} (p : ℕ)
    (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) (S : Matrix (Fin n) (Fin n) ℤ) :
    primeLoss p (U.val * S) = primeLoss p S := by
  simp only [primeLoss, Matrix.det_mul, Int.natAbs_mul, unimodular_det_natAbs_eq_one U, one_mul]

theorem primeLoss_unimodular_right {n : ℕ} (p : ℕ)
    (S : Matrix (Fin n) (Fin n) ℤ) (V : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
    primeLoss p (S * V.val) = primeLoss p S := by
  simp only [primeLoss, Matrix.det_mul, Int.natAbs_mul, unimodular_det_natAbs_eq_one V, mul_one]

/-- Prime information loss is additive under composition of nonsingular integer operators. -/
theorem primeLoss_mul {n : ℕ} (p : ℕ) [Fact p.Prime]
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℤ} (h₁ : S₁.det ≠ 0) (h₂ : S₂.det ≠ 0) :
    primeLoss p (S₁ * S₂) = primeLoss p S₁ + primeLoss p S₂ := by
  unfold primeLoss
  rw [Matrix.det_mul, Int.natAbs_mul]
  exact Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr h₁) (Int.natAbs_ne_zero.mpr h₂)

/-- Smith invariant-factor expansion of the prime information loss:
`L_p(S) = ∑_i v_p(|d_i|)`. -/
theorem primeLoss_eq_sum_smith {n : ℕ} (p : ℕ) [Fact p.Prime]
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.det ≠ 0) (h : SmithDecomposition S) :
    primeLoss p S = ∑ i : Fin n, multiplicity p (h.d i).natAbs := by
  unfold primeLoss
  rw [smith_det_natAbs h]
  have hprod_ne : ∀ s : Finset (Fin n),
      (∀ i ∈ s, (h.d i).natAbs ≠ 0) →
      multiplicity p (∏ i ∈ s, (h.d i).natAbs) = ∑ i ∈ s, multiplicity p (h.d i).natAbs := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h1 : ¬(1 ≤ multiplicity p 1) := by
        rw [← multiplicity_dvd_iff_le (by norm_num : (1 : ℕ) ≠ 0), pow_one]
        exact (Fact.out : p.Prime).not_dvd_one
      omega
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : (h.d a).natAbs ≠ 0 := hs a (Finset.mem_insert_self a t)
      have ht0 : ∀ i ∈ t, (h.d i).natAbs ≠ 0 :=
        fun i hi => hs i (Finset.mem_insert_of_mem hi)
      have hp0 : ∏ i ∈ t, (h.d i).natAbs ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr ht0
      rw [Nat.multiplicity_mul ha0 hp0, ih ht0]
  exact hprod_ne Finset.univ (fun i _ => Int.natAbs_ne_zero.mpr (smith_factor_ne_zero h hS i))

/-- Exact divisibility characterization of prime information loss. -/
theorem prime_pow_dvd_det_iff {n : ℕ} (p k : ℕ) [Fact p.Prime]
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.det ≠ 0) :
    p ^ k ∣ S.det.natAbs ↔ k ≤ primeLoss p S := by
  exact multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hS)

/-! ## 3. Global Adelic Product-Formula Determinant Law -/

/-- Exact local-to-global determinant identity:
`log |det S| = ∑_{p ∣ det S} L_p(S) * log p`. -/
theorem log_abs_det_eq_sum_primeLoss {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) :
    Real.log |(S.det : ℝ)| =
      ∑ p ∈ S.det.natAbs.primeFactors, (primeLoss p S : ℝ) * Real.log (p : ℝ) := by
  let N : ℕ := S.det.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hS
  have habs : |(S.det : ℝ)| = (N : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hfac : N.factorization.prod (fun p e => p ^ e) = N :=
    Nat.prod_factorization_pow_eq_self hN0
  have hfacR : (∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p)) = (N : ℝ) := by
    have hnat : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N := by
      simpa [Finsupp.prod, Nat.support_factorization] using hfac
    exact_mod_cast hnat
  rw [habs, ← hfacR, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Real.log_pow, Nat.factorization_def N hprime]
    rfl
  · intro p hp
    have hpos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos.ne')

/-- Smith-factor expansion of `log |det S|`. -/
theorem log_abs_det_eq_sum_smith {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : S.det ≠ 0) (h : SmithDecomposition S) :
    Real.log |(S.det : ℝ)| =
      ∑ p ∈ S.det.natAbs.primeFactors,
        (∑ i : Fin n, (multiplicity p (h.d i).natAbs : ℝ)) * Real.log (p : ℝ) := by
  rw [log_abs_det_eq_sum_primeLoss hS]
  apply Finset.sum_congr rfl
  intro p hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [primeLoss_eq_sum_smith p hS h, Nat.cast_sum]

/-! ## 4. BKM–Grassmannian Gram Volume & Graded Berezinian Adelic Loss -/

/-- Pulled-back susceptibility Gram matrix `G = Sᵀ K S` for an integral synthesis `S`. -/
def gramMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (S.map (Int.cast : ℤ → ℝ))ᵀ * K * (S.map (Int.cast : ℤ → ℝ))

/-- Exact Gram determinant factorization `det(Sᵀ K S) = (det S)² * det K`. -/
theorem det_gramMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    (gramMatrix S K).det = (S.det : ℝ) ^ 2 * K.det := by
  have hdetmap : (S.map (Int.cast : ℤ → ℝ)).det = (S.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix S).det = Int.castRingHom ℝ S.det
    exact (RingHom.map_det (Int.castRingHom ℝ) S).symm
  unfold gramMatrix
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetmap]
  ring

/-- **Adelic Smith–BKM Gram Volume Law**:
`log det(Sᵀ K S) = 2 ∑_p L_p(S) log p + log det K`. -/
theorem log_det_gramMatrix_eq_adelic_loss {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℤ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.det ≠ 0) (hK : 0 < K.det) :
    Real.log (gramMatrix S K).det =
      2 * (∑ p ∈ S.det.natAbs.primeFactors, (primeLoss p S : ℝ) * Real.log (p : ℝ)) +
      Real.log K.det := by
  have hS_real : (S.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hS
  have hsq_pos : 0 < (S.det : ℝ) ^ 2 := sq_pos_of_ne_zero hS_real
  rw [det_gramMatrix, Real.log_mul hsq_pos.ne' hK.ne', Real.log_pow,
    ← Real.log_abs (S.det : ℝ), log_abs_det_eq_sum_primeLoss hS]
  ring

/-- `ℤ₂`-graded Berezinian ratio `det(G₀) / det(G₁)`. -/
def gradedBerezinian {n₀ n₁ : ℕ}
    (G₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (G₁ : Matrix (Fin n₁) (Fin n₁) ℝ) : ℝ :=
  G₀.det / G₁.det

/-- **Adelic Smith–BKM–Berezinian Signed Loss Law**:
For integral graded synthesis operators `(S₀, S₁)` and positive susceptibilities `(K₀, K₁)`,
`log Ber(S₀ᵀ K₀ S₀, S₁ᵀ K₁ S₁) = 2 (∑_p L_p(S₀) log p - ∑_p L_p(S₁) log p) + log Ber(K₀, K₁)`. -/
theorem log_gradedBerezinian_gramMatrix_eq_signed_adelic_loss {n₀ n₁ : ℕ}
    {S₀ : Matrix (Fin n₀) (Fin n₀) ℤ} {S₁ : Matrix (Fin n₁) (Fin n₁) ℤ}
    {K₀ : Matrix (Fin n₀) (Fin n₀) ℝ} {K₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    (hS₀ : S₀.det ≠ 0) (hS₁ : S₁.det ≠ 0) (hK₀ : 0 < K₀.det) (hK₁ : 0 < K₁.det) :
    Real.log (gradedBerezinian (gramMatrix S₀ K₀) (gramMatrix S₁ K₁)) =
      2 * ((∑ p ∈ S₀.det.natAbs.primeFactors, (primeLoss p S₀ : ℝ) * Real.log (p : ℝ)) -
           (∑ p ∈ S₁.det.natAbs.primeFactors, (primeLoss p S₁ : ℝ) * Real.log (p : ℝ))) +
      Real.log (gradedBerezinian K₀ K₁) := by
  have hG₀_pos : 0 < (gramMatrix S₀ K₀).det := by
    rw [det_gramMatrix]
    exact mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hS₀)) hK₀
  have hG₁_pos : 0 < (gramMatrix S₁ K₁).det := by
    rw [det_gramMatrix]
    exact mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hS₁)) hK₁
  unfold gradedBerezinian
  rw [Real.log_div hG₀_pos.ne' hG₁_pos.ne',
    Real.log_div hK₀.ne' hK₁.ne',
    log_det_gramMatrix_eq_adelic_loss hS₀ hK₀,
    log_det_gramMatrix_eq_adelic_loss hS₁ hK₁]
  ring

end InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss
