/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.YangLeeKreinSpinChainBridge

/-!
## 1. Exact Drazin Index Infrastructure, Plücker Null Cone, and the Hilbert No-Go Theorem
-/

structure IsDrazinAt {R : Type*} [Monoid R] (X Xd : R) (k : ℕ) : Prop where
  comm : X * Xd = Xd * X
  outer : Xd * X * Xd = Xd
  absorb : X ^ (k + 1) * Xd = X ^ k

/-- Constructive non-degeneracy witness for `IsDrazinAt` on the unit element. -/
theorem isDrazinAt_one_witness : IsDrazinAt (1 : ℂ) 1 0 :=
  ⟨rfl, by norm_num, by norm_num⟩

def HasDrazinBound {R : Type*} [Monoid R] (X : R) (k : ℕ) : Prop :=
  ∃ Xd : R, IsDrazinAt X Xd k

def HasExactDrazinIndex {R : Type*} [Monoid R] (X : R) (k : ℕ) : Prop :=
  HasDrazinBound X k ∧ ∀ m < k, ¬ HasDrazinBound X m

structure PluckerCoords (K : Type*) where
  p01 : K
  p02 : K
  p03 : K
  p12 : K
  p13 : K
  p23 : K
  deriving DecidableEq, Repr

instance {K : Type*} [Zero K] : Inhabited (PluckerCoords K) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Constructive non-degeneracy witness for `PluckerCoords`. -/
def pluckerCoords_unit_witness : PluckerCoords ℂ :=
  ⟨1, 0, 0, 0, 0, 1⟩

def graphPlucker {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) : PluckerCoords K where
  p01 := X.det
  p02 := -X 0 1
  p03 := X 0 0
  p12 := -X 1 1
  p13 := X 1 0
  p23 := 1

@[simp] lemma graphPlucker_p01 {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    (graphPlucker X).p01 = X.det := rfl

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨n + 2, h⟩ => omega

def jordanNilpotent2 (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

@[simp] lemma jordanNilpotent2_00 (K : Type*) [Zero K] [One K] :
    jordanNilpotent2 K 0 0 = 0 := rfl
@[simp] lemma jordanNilpotent2_01 (K : Type*) [Zero K] [One K] :
    jordanNilpotent2 K 0 1 = 1 := rfl
@[simp] lemma jordanNilpotent2_10 (K : Type*) [Zero K] [One K] :
    jordanNilpotent2 K 1 0 = 0 := rfl
@[simp] lemma jordanNilpotent2_11 (K : Type*) [Zero K] [One K] :
    jordanNilpotent2 K 1 1 = 0 := rfl

private def ncMatAK {K : Type*} [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
private def ncMatBK {K : Type*} [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]

theorem ncMatK_noncomm {K : Type*} [Ring K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨ncMatAK, ncMatBK, ?_⟩
  intro hcomm
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hcomm
  simp [ncMatAK, ncMatBK, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem ncMatR_noncomm {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A :=
  ncMatK_noncomm

private def etaMatC : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def ylMatC : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

theorem etaMatC_ylMatC_noncomm : etaMatC * ylMatC ≠ ylMatC * etaMatC := by
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hcomm
  simp [etaMatC, ylMatC, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

theorem cayley_hamilton_fin_two {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    X ^ 2 - X.trace • X + X.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two, Matrix.one_apply, Fin.ext_iff] <;>
    ring

theorem sq_eq_trace_smul_of_det_eq_zero {K : Type*} [CommRing K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) :
    X ^ 2 = X.trace • X := by
  have hch := cayley_hamilton_fin_two X
  rw [hdet, zero_smul, add_zero, sub_eq_zero] at hch
  exact hch

def offConeInverse {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.det)⁻¹ • (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X)

theorem not_hasDrazinBound_zero_of_det_eq_zero {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) :
    ¬ HasDrazinBound X 0 := by
  rintro ⟨Xd, hd⟩
  have habs : X * Xd = 1 := by
    simpa only [Nat.zero_add, pow_one, pow_zero] using hd.absorb
  have h1 : (X * Xd).det = (1 : Matrix (Fin 2) (Fin 2) K).det := congrArg Matrix.det habs
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem hasExactDrazinIndex_zero_of_det_ne_zero {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det ≠ 0) :
    HasExactDrazinIndex X 0 := by
  have hmul_r : X * (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X) =
      X.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
      ring
  have hmul_l : (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X) * X =
      X.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
      ring
  have hr : X * offConeInverse X = 1 := by
    unfold offConeInverse
    rw [mul_smul_comm, hmul_r, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hl : offConeInverse X * X = 1 := by
    unfold offConeInverse
    rw [smul_mul_assoc, hmul_l, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  refine ⟨⟨offConeInverse X, ?_⟩, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  exact
    { comm := hr.trans hl.symm
      outer := by rw [hl, one_mul]
      absorb := by simpa only [Nat.zero_add, pow_one, pow_zero] using hr }

def smoothShellDrazin {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.trace ^ 2)⁻¹ • X

def smoothShellProj {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.trace)⁻¹ • X

theorem hasExactDrazinIndex_one_of_smoothNullShell {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace ≠ 0) :
    HasExactDrazinIndex X 1 := by
  have hXX : X * X = X.trace • X := by
    rw [← sq]
    exact sq_eq_trace_smul_of_det_eq_zero hdet
  have hτ2 : X.trace ^ 2 ≠ 0 := pow_ne_zero 2 htr
  have hd : IsDrazinAt X (smoothShellDrazin X) 1 :=
    { comm := by
        unfold smoothShellDrazin
        rw [mul_smul_comm, smul_mul_assoc]
      outer := by
        unfold smoothShellDrazin
        rw [smul_mul_assoc, hXX, smul_smul, smul_mul_assoc, mul_smul_comm,
            hXX, smul_smul, smul_smul]
        have hscalar : (((X.trace ^ 2)⁻¹ * X.trace) * (X.trace ^ 2)⁻¹) * X.trace =
            (X.trace ^ 2)⁻¹ := by
          calc (((X.trace ^ 2)⁻¹ * X.trace) * (X.trace ^ 2)⁻¹) * X.trace
            _ = (X.trace ^ 2)⁻¹ * ((X.trace ^ 2)⁻¹ * (X.trace * X.trace)) := by
                simp only [mul_assoc, mul_left_comm, mul_comm]
            _ = (X.trace ^ 2)⁻¹ * ((X.trace ^ 2)⁻¹ * X.trace ^ 2) := by rw [← sq]
            _ = (X.trace ^ 2)⁻¹ * 1 := by rw [inv_mul_cancel₀ hτ2]
            _ = (X.trace ^ 2)⁻¹ := by rw [mul_one]
        rw [hscalar]
      absorb := by
        unfold smoothShellDrazin
        rw [pow_one, sq, mul_smul_comm, hXX, smul_mul_assoc, hXX, smul_smul, smul_smul]
        have hscalar : ((X.trace ^ 2)⁻¹ * X.trace) * X.trace = 1 := by
          rw [mul_assoc, ← sq, inv_mul_cancel₀ hτ2]
        rw [hscalar, one_smul] }
  refine ⟨⟨smoothShellDrazin X, hd⟩, ?_⟩
  intro m hm
  rw [Nat.lt_one_iff.mp hm]
  exact not_hasDrazinBound_zero_of_det_eq_zero hdet

theorem hasExactDrazinIndex_one_zero {K : Type*} [Field K] :
    HasExactDrazinIndex (0 : Matrix (Fin 2) (Fin 2) K) 1 := by
  have h0 : IsDrazinAt (0 : Matrix (Fin 2) (Fin 2) K) 0 1 :=
    { comm := rfl
      outer := by rw [zero_mul, zero_mul]
      absorb := by rw [mul_zero, pow_one] }
  have hdet0 : (0 : Matrix (Fin 2) (Fin 2) K).det = 0 := by
    simp [Matrix.det_fin_two]
  refine ⟨⟨0, h0⟩, ?_⟩
  intro m hm
  rw [Nat.lt_one_iff.mp hm]
  exact not_hasDrazinBound_zero_of_det_eq_zero hdet0

theorem hasExactDrazinIndex_two_of_tracelessNullCone {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K}
    (hdet : X.det = 0) (htr : X.trace = 0) (hne : X ≠ 0) :
    HasExactDrazinIndex X 2 := by
  have hsq : X ^ 2 = 0 := by
    rw [sq_eq_trace_smul_of_det_eq_zero hdet, htr, zero_smul]
  have hd2 : IsDrazinAt X 0 2 :=
    { comm := by rw [mul_zero, zero_mul]
      outer := by rw [zero_mul, zero_mul]
      absorb := by rw [mul_zero, hsq] }
  refine ⟨⟨0, hd2⟩, ?_⟩
  intro m hm
  match m with
  | 0 => exact not_hasDrazinBound_zero_of_det_eq_zero hdet
  | 1 =>
      rintro ⟨Xd, hd1⟩
      have habs : X ^ 2 * Xd = X := by simpa only [pow_one] using hd1.absorb
      rw [hsq, zero_mul] at habs
      exact hne habs.symm
  | n + 2 => omega

theorem similar_to_jordanNilpotent2_of_tracelessNullCone {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K}
    (hdet : X.det = 0) (htr : X.trace = 0) (hne : X ≠ 0) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) * X * (↑P : Matrix (Fin 2) (Fin 2) K) =
        jordanNilpotent2 K := by
  have htr0 : X 0 0 + X 1 1 = 0 := by rwa [Matrix.trace_fin_two] at htr
  have hd : X 1 1 = -X 0 0 := by linear_combination htr0
  have hdet0 : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet
  have habc : X 0 0 ^ 2 + X 0 1 * X 1 0 = 0 := by
    rw [hd] at hdet0
    linear_combination -hdet0
  by_cases hb : X 0 1 = 0
  · have ha2 : X 0 0 * X 0 0 = 0 := by
      rw [hb, zero_mul, add_zero, sq] at habc
      exact habc
    have ha0 : X 0 0 = 0 := mul_self_eq_zero.mp ha2
    have hd0 : X 1 1 = 0 := by rw [hd, ha0, neg_zero]
    have hc : X 1 0 ≠ 0 := by
      intro hc0
      apply hne
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [ha0, hb, hc0, hd0]
    let Pval : Matrix (Fin 2) (Fin 2) K := !![0, 1; X 1 0, 0]
    let Pinv : Matrix (Fin 2) (Fin 2) K := !![0, (X 1 0)⁻¹; 1, 0]
    have hval_inv : Pval * Pinv = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply, Fin.ext_iff, mul_inv_cancel₀ hc]
    have hinv_val : Pinv * Pval = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply, Fin.ext_iff, inv_mul_cancel₀ hc]
    have hXP : X * Pval = Pval * jordanNilpotent2 K := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Matrix.mul_apply, Fin.sum_univ_two, ha0, hb, hd0]
    refine ⟨⟨Pval, Pinv, hval_inv, hinv_val⟩, ?_⟩
    change Pinv * X * Pval = jordanNilpotent2 K
    calc Pinv * X * Pval
      _ = Pinv * (X * Pval) := mul_assoc Pinv X Pval
      _ = Pinv * (Pval * jordanNilpotent2 K) := by rw [hXP]
      _ = (Pinv * Pval) * jordanNilpotent2 K := (mul_assoc Pinv Pval (jordanNilpotent2 K)).symm
      _ = 1 * jordanNilpotent2 K := by rw [hinv_val]
      _ = jordanNilpotent2 K := one_mul (jordanNilpotent2 K)
  · let Pval : Matrix (Fin 2) (Fin 2) K := !![X 0 1, 0; -X 0 0, 1]
    let Pinv : Matrix (Fin 2) (Fin 2) K := !![(X 0 1)⁻¹, 0; X 0 0 * (X 0 1)⁻¹, 1]
    have hval_inv : Pval * Pinv = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply, Fin.ext_iff, mul_inv_cancel₀ hb] <;>
        ring
    have hinv_val : Pinv * Pval = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply, Fin.ext_iff, mul_assoc, inv_mul_cancel₀ hb] <;>
        ring
    have hXP : X * Pval = Pval * jordanNilpotent2 K := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      · simp [Pval, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Pval, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Pval, Matrix.mul_apply, Fin.sum_univ_two, hd]
        linear_combination habc
      · simp [Pval, Matrix.mul_apply, Fin.sum_univ_two, hd]
    refine ⟨⟨Pval, Pinv, hval_inv, hinv_val⟩, ?_⟩
    change Pinv * X * Pval = jordanNilpotent2 K
    calc Pinv * X * Pval
      _ = Pinv * (X * Pval) := mul_assoc Pinv X Pval
      _ = Pinv * (Pval * jordanNilpotent2 K) := by rw [hXP]
      _ = (Pinv * Pval) * jordanNilpotent2 K := (mul_assoc Pinv Pval (jordanNilpotent2 K)).symm
      _ = 1 * jordanNilpotent2 K := by rw [hinv_val]
      _ = jordanNilpotent2 K := one_mul (jordanNilpotent2 K)

private lemma eq_zero_of_star_mul_self_add_eq_zero {z w : ℂ}
    (h : star z * z + star w * w = 0) : z = 0 ∧ w = 0 := by
  have hre : (star z * z + star w * w).re = 0 := by rw [h]; rfl
  have hz_re : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by simp [sq]
  have hw_re : (star w * w).re = w.re ^ 2 + w.im ^ 2 := by simp [sq]
  rw [Complex.add_re, hz_re, hw_re] at hre
  have hzr0 : z.re * z.re = 0 := by
    have hsq : z.re ^ 2 = 0 := by
      linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg w.re, sq_nonneg w.im]
    rwa [sq] at hsq
  have hzi0 : z.im * z.im = 0 := by
    have hsq : z.im ^ 2 = 0 := by
      linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg w.re, sq_nonneg w.im]
    rwa [sq] at hsq
  have hwr0 : w.re * w.re = 0 := by
    have hsq : w.re ^ 2 = 0 := by
      linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg w.re, sq_nonneg w.im]
    rwa [sq] at hsq
  have hwi0 : w.im * w.im = 0 := by
    have hsq : w.im ^ 2 = 0 := by
      linarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg w.re, sq_nonneg w.im]
    rwa [sq] at hsq
  exact ⟨Complex.ext (mul_self_eq_zero.mp hzr0) (mul_self_eq_zero.mp hzi0),
         Complex.ext (mul_self_eq_zero.mp hwr0) (mul_self_eq_zero.mp hwi0)⟩

/-- **Hilbert-Space No-Go Theorem:** No `2 × 2` Euclidean Hermitian matrix (`Hᴴ = H`) can reach
    Drazin index `2`; indefinite Krein signature is required for an exceptional-point jump. -/
theorem hermitian_not_hasExactDrazinIndex_two
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.conjTranspose = H) :
    ¬ HasExactDrazinIndex H 2 := by
  intro hd2
  have hnot0 : ¬ HasDrazinBound H 0 := hd2.2 0 (by omega)
  have hnot1 : ¬ HasDrazinBound H 1 := hd2.2 1 (by omega)
  have hdet : H.det = 0 := by
    by_contra hne
    exact hnot0 (hasExactDrazinIndex_zero_of_det_ne_zero hne).1
  have htr : H.trace = 0 := by
    by_contra hne
    exact hnot1 (hasExactDrazinIndex_one_of_smoothNullShell hdet hne).1
  have hsq : H ^ 2 = 0 := by
    rw [sq_eq_trace_smul_of_det_eq_zero hdet, htr, zero_smul]
  have hmul : H.conjTranspose * H = 0 := by
    rw [hH, ← sq, hsq]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmul
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hmul
  simp only [Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.zero_apply] at h00 h11
  obtain ⟨ha, hc⟩ := eq_zero_of_star_mul_self_add_eq_zero h00
  obtain ⟨hb, hd⟩ := eq_zero_of_star_mul_self_add_eq_zero h11
  have hzero : H = 0 := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [ha, hb, hc, hd]
  rw [hzero] at hnot1
  exact hnot1 hasExactDrazinIndex_one_zero.1

/-!
## 2. Yang–Lee Krein Metric `kreinEta`, Isotropic Light Cone, and Lee–Yang Circle Equivalence
-/

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  apply Complex.ext <;> simp

private lemma star_I_complex : star (Complex.I) = -Complex.I := by
  apply Complex.ext <;> simp

private lemma star_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) : star z ≠ 0 := by
  intro h0
  apply hz
  rw [← star_star z, h0, star_zero]

private lemma star_div_complex (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    star (a / b) = star a / star b := by
  have hsb : star b ≠ 0 := star_ne_zero_of_ne_zero hb
  apply eq_div_of_mul_eq hsb
  rw [mul_comm, ← star_mul, div_mul_cancel₀ a hb]

private lemma star_inv_of_selfAdjoint {z : ℂ} (hz : z ≠ 0) (hsz : star z = z) :
    star (z⁻¹) = z⁻¹ := by
  apply mul_right_cancel₀ hz
  calc star (z⁻¹) * z
      = star (z⁻¹) * star z := by rw [hsz]
    _ = star (z * z⁻¹) := (star_mul z z⁻¹).symm
    _ = star (1 : ℂ) := by rw [mul_inv_cancel₀ hz]
    _ = 1 := by simp
    _ = z⁻¹ * z := (inv_mul_cancel₀ hz).symm

/-- Indefinite Pauli-Z Krein metric `η = diag(1, -1)` from `FibonacciYangLeeGalois`. -/
def kreinEta {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -1]

@[simp] lemma kreinEta_00 {R : Type*} [Ring R] : (kreinEta : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := rfl
@[simp] lemma kreinEta_01 {R : Type*} [Ring R] : (kreinEta : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := rfl
@[simp] lemma kreinEta_10 {R : Type*} [Ring R] : (kreinEta : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := rfl
@[simp] lemma kreinEta_11 {R : Type*} [Ring R] : (kreinEta : Matrix (Fin 2) (Fin 2) R) 1 1 = -1 := rfl

/-- Krein adjoint `M^# = η Mᴴ η`. -/
def kreinAdj {R : Type*} [Ring R] [StarRing R]
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  kreinEta * M.conjTranspose * kreinEta

/-- Anti-linear `𝒫𝒯` conjugation `η M* η` with parity `𝒫 = kreinEta` and `𝒯 = star`. -/
def ptConjugate {R : Type*} [Ring R] [Star R]
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  kreinEta * M.map star * kreinEta

theorem ptConjugate_eq_kreinAdj_of_isSymm {R : Type*} [Ring R] [StarRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hsym : M.transpose = M) :
    ptConjugate M = kreinAdj M := by
  unfold ptConjugate kreinAdj Matrix.conjTranspose
  have hmap : M.transpose.map star = M.map star := by rw [hsym]
  rw [hmap]

theorem kreinAdj_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kreinAdj (c • M) = star c • kreinAdj M := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [kreinAdj, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Indefinite Krein sesquilinear form `⟨v, w⟩_η = v₀* w₀ - v₁* w₁` on `ℂ²`. -/
def kreinInner (v w : Fin 2 → ℂ) : ℂ :=
  star (v 0) * w 0 - star (v 1) * w 1

/-- Null/isotropic light cone of `kreinEta`: `⟨v, v⟩_η = 0`. -/
def IsKreinIsotropic (v : Fin 2 → ℂ) : Prop :=
  kreinInner v v = 0

private theorem kreinInner_mulVec_left_scalar (m00 m01 m10 m11 v0 v1 w0 w1 : ℂ) :
    star (m00 * v0 + m01 * v1) * w0 - star (m10 * v0 + m11 * v1) * w1 =
      star v0 * (star m00 * w0 + -(star m10 * w1)) -
        star v1 * (-(star m01 * w0) + star m11 * w1) := by
  simp only [star_add, star_mul]
  ring

theorem kreinInner_mulVec_left (M : Matrix (Fin 2) (Fin 2) ℂ) (v w : Fin 2 → ℂ) :
    kreinInner (M.mulVec v) w = kreinInner v ((kreinAdj M).mulVec w) := by
  simp only [kreinInner, kreinAdj, Matrix.mulVec, dotProduct, Matrix.conjTranspose,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.map_apply,
    kreinEta_00, kreinEta_01, kreinEta_10, kreinEta_11,
    mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg,
    neg_zero, neg_neg]
  exact kreinInner_mulVec_left_scalar (M 0 0) (M 0 1) (M 1 0) (M 1 1) (v 0) (v 1) (w 0) (w 1)

/-- **Krein Jordan-Chain Isotropic Theorem:** Every index-2 Jordan chain (`N u = v`, `N v = 0`)
    of a Krein-self-adjoint operator `N` forces `v` onto the Krein light cone `⟨v, v⟩_η = 0`. -/
theorem kreinIsotropic_of_kreinSelfAdjoint_jordanChain
    {N : Matrix (Fin 2) (Fin 2) ℂ} (hK : kreinAdj N = N)
    {u v : Fin 2 → ℂ} (huv : N.mulVec u = v) (hv0 : N.mulVec v = 0) :
    IsKreinIsotropic v := by
  unfold IsKreinIsotropic
  calc kreinInner v v
      = kreinInner (N.mulVec u) v := by rw [huv]
    _ = kreinInner u ((kreinAdj N).mulVec v) := kreinInner_mulVec_left N u v
    _ = kreinInner u (N.mulVec v) := by rw [hK]
    _ = kreinInner u 0 := by rw [hv0]
    _ = 0 := by simp [kreinInner]

/-- Lee–Yang unit circle `|z|² = z z* = 1`. -/
def OnLeeYangCircle (z : ℂ) : Prop :=
  z * star z = 1

/-- Algebraic Cayley fugacity `z(κ) = (1 + κ) / (1 - κ)` of complex longitudinal coupling `κ`. -/
noncomputable def cayleyFugacity (κ : ℂ) : ℂ :=
  (1 + κ) / (1 - κ)

/-- Cayley coordinate map sending `|z| = 1` (`z ≠ 1`) to the critical line `Re(s) = 1/2`. -/
noncomputable def cayleyToCriticalLine (z : ℂ) : ℂ :=
  z / (z - 1)

/-- General complex-coupled fusion-basis Ising block `H(Δ, κ) = !![-Δ, κ; κ, Δ]`. -/
def ptCoupledHam (Δ : ℝ) (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(Δ : ℂ), κ; κ, (Δ : ℂ)]

@[simp] lemma ptCoupledHam_00 (Δ : ℝ) (κ : ℂ) : ptCoupledHam Δ κ 0 0 = -(Δ : ℂ) := rfl
@[simp] lemma ptCoupledHam_01 (Δ : ℝ) (κ : ℂ) : ptCoupledHam Δ κ 0 1 = κ := rfl
@[simp] lemma ptCoupledHam_10 (Δ : ℝ) (κ : ℂ) : ptCoupledHam Δ κ 1 0 = κ := rfl
@[simp] lemma ptCoupledHam_11 (Δ : ℝ) (κ : ℂ) : ptCoupledHam Δ κ 1 1 = (Δ : ℂ) := rfl

theorem kreinAdj_ptCoupledHam_eq_self_iff (Δ : ℝ) (κ : ℂ) :
    kreinAdj (ptCoupledHam Δ κ) = ptCoupledHam Δ κ ↔ star κ = -κ := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp only [kreinAdj, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.map_apply,
      kreinEta_00, kreinEta_01, kreinEta_10, kreinEta_11,
      ptCoupledHam_01, ptCoupledHam_10] at h01
    linear_combination -h01
  · intro hκ
    have hneg : -(starRingEnd ℂ) κ = κ := by
      rw [← Complex.star_def, hκ, neg_neg]
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [kreinAdj, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, hneg]

theorem onLeeYangCircle_cayleyFugacity_iff {κ : ℂ} (hpole : 1 - κ ≠ 0) :
    OnLeeYangCircle (cayleyFugacity κ) ↔ star κ = -κ := by
  unfold OnLeeYangCircle cayleyFugacity
  have hspole : 1 - star κ ≠ 0 := by
    have hst : star (1 - κ) ≠ 0 := star_ne_zero_of_ne_zero hpole
    rwa [star_sub, star_one] at hst
  rw [star_div_complex (1 + κ) hpole, star_add, star_sub, star_one,
      div_mul_div_comm, div_eq_iff (mul_ne_zero hpole hspole)]
  constructor
  · intro h
    linear_combination (1 / 2 : ℂ) * h
  · intro h
    rw [h]
    ring

/-- **Exact Lee–Yang Circle ↔ Krein Self-Adjointness Equivalence:**
    `ptCoupledHam Δ κ` is Krein-self-adjoint in `kreinEta` iff `cayleyFugacity κ` lies on `|z| = 1`. -/
theorem kreinSelfAdjoint_iff_onLeeYangCircle (Δ : ℝ) {κ : ℂ} (hpole : 1 - κ ≠ 0) :
    kreinAdj (ptCoupledHam Δ κ) = ptCoupledHam Δ κ ↔
      OnLeeYangCircle (cayleyFugacity κ) :=
  (kreinAdj_ptCoupledHam_eq_self_iff Δ κ).trans
    (onLeeYangCircle_cayleyFugacity_iff hpole).symm

theorem cayleyToCriticalLine_re {z : ℂ} (hz : OnLeeYangCircle z) (hne : z ≠ 1) :
    (cayleyToCriticalLine z).re = 1 / 2 := by
  unfold cayleyToCriticalLine
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsz1 : star z - 1 ≠ 0 := by
    have hst : star (z - 1) ≠ 0 := star_ne_zero_of_ne_zero hz1
    rwa [star_sub, star_one] at hst
  have hsum : z / (z - 1) + star (z / (z - 1)) = 1 := by
    rw [star_div_complex z hz1, star_sub, star_one]
    field_simp [hz1, hsz1]
    have hzz : z * star z = 1 := hz
    linear_combination hzz
  have hre_c : z / (z - 1) + star (z / (z - 1)) =
      ((2 * (z / (z - 1)).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [hre_c] at hsum
  have hre : 2 * (z / (z - 1)).re = 1 :=
    Complex.ofReal_inj.mp (by simpa using hsum)
  linarith

/-!
## 3. Hadamard Spin-Chain Duality and Exact Coincidence with Yang–Lee `fibF sYL`
-/

/-- Spin-flip parity `𝒫_spin = σₓ` in the ferromagnetic Ising `(↑, ↓)` configuration basis. -/
def spinFlipParity {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

@[simp] lemma spinFlipParity_00 {R : Type*} [Ring R] :
    (spinFlipParity : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := rfl
@[simp] lemma spinFlipParity_01 {R : Type*} [Ring R] :
    (spinFlipParity : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := rfl
@[simp] lemma spinFlipParity_10 {R : Type*} [Ring R] :
    (spinFlipParity : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := rfl
@[simp] lemma spinFlipParity_11 {R : Type*} [Ring R] :
    (spinFlipParity : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := rfl

/-- Ferromagnetic Ising block `H_Ising(Δ, h) = -Δ σₓ + i h σ_z` in the `(↑, ↓)` spin basis. -/
def isingSpinHam (Δ h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (h : ℂ), -(Δ : ℂ); -(Δ : ℂ), -(Complex.I * (h : ℂ))]

@[simp] lemma isingSpinHam_00 (Δ h : ℝ) : isingSpinHam Δ h 0 0 = Complex.I * (h : ℂ) := rfl
@[simp] lemma isingSpinHam_01 (Δ h : ℝ) : isingSpinHam Δ h 0 1 = -(Δ : ℂ) := rfl
@[simp] lemma isingSpinHam_10 (Δ h : ℝ) : isingSpinHam Δ h 1 0 = -(Δ : ℂ) := rfl
@[simp] lemma isingSpinHam_11 (Δ h : ℝ) : isingSpinHam Δ h 1 1 = -(Complex.I * (h : ℂ)) := rfl

/-- `𝒫𝒯`-symmetric Lee–Yang spin-chain operator `H_YL(Δ, h) = !![-Δ, i h; i h, Δ]` in the
    even/odd `(1, τ)` fusion basis (`κ = i h`, strictly on the Lee–Yang unit circle). -/
def ptYangLeeHam (Δ h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ptCoupledHam Δ (Complex.I * (h : ℂ))

@[simp] lemma ptYangLeeHam_00 (Δ h : ℝ) : ptYangLeeHam Δ h 0 0 = -(Δ : ℂ) := rfl
@[simp] lemma ptYangLeeHam_01 (Δ h : ℝ) : ptYangLeeHam Δ h 0 1 = Complex.I * (h : ℂ) := rfl
@[simp] lemma ptYangLeeHam_10 (Δ h : ℝ) : ptYangLeeHam Δ h 1 0 = Complex.I * (h : ℂ) := rfl
@[simp] lemma ptYangLeeHam_11 (Δ h : ℝ) : ptYangLeeHam Δ h 1 1 = (Δ : ℂ) := rfl

/-- Unitary Hadamard change of basis `U_Had` intertwining `(↑, ↓)` with `(1, τ)`. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  !![c, c; c, -c]

@[simp] lemma hadamard2_00 : hadamard2 0 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
@[simp] lemma hadamard2_01 : hadamard2 0 1 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
@[simp] lemma hadamard2_10 : hadamard2 1 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
@[simp] lemma hadamard2_11 : hadamard2 1 1 = -((Real.sqrt 2 : ℂ))⁻¹ := rfl

private lemma sqrt_two_complex_inv_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
  have hsq_re : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    have hc := congrArg Complex.ofReal hsq_re
    push_cast at hc
    exact hc
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have h2 : (2 : ℂ) = 0 := by rw [← hsq, h0, mul_zero]
    norm_num at h2
  field_simp [hne]
  linear_combination -hsq

theorem hadamard2_involutive_and_unitary :
    hadamard2.conjTranspose = hadamard2 ∧ hadamard2 * hadamard2 = 1 := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    intro h0
    exact (ne_of_gt hpos) (Complex.ofReal_inj.mp (by simpa using h0))
  have hsc : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ :=
    star_inv_of_selfAdjoint hne (star_ofReal_complex (Real.sqrt 2))
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [Matrix.conjTranspose, hsc]
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination sqrt_two_complex_inv_mul_self
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination sqrt_two_complex_inv_mul_self

/-- **Basis Duality (Parity ↦ `kreinEta`):** `hadamard2` maps Ising spin-flip parity `σₓ`
    directly to the Yang–Lee anyon Krein metric `kreinEta = diag(1, -1)`. -/
theorem hadamard2_spinFlipParity_eq_kreinEta :
    hadamard2 * (spinFlipParity : Matrix (Fin 2) (Fin 2) ℂ) * hadamard2 = kreinEta := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination sqrt_two_complex_inv_mul_self
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -sqrt_two_complex_inv_mul_self

/-- **Basis Duality (Ising Spin Chain ↦ Fusion-Basis `ptYangLeeHam`):** -/
theorem hadamard2_isingSpinHam_eq_ptYangLeeHam (Δ h : ℝ) :
    hadamard2 * isingSpinHam Δ h * hadamard2 = ptYangLeeHam Δ h := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(Δ : ℂ)) * sqrt_two_complex_inv_mul_self
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Complex.I * (h : ℂ)) * sqrt_two_complex_inv_mul_self
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Complex.I * (h : ℂ)) * sqrt_two_complex_inv_mul_self
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Δ : ℂ) * sqrt_two_complex_inv_mul_self

theorem kreinAdj_ptYangLeeHam (Δ h : ℝ) :
    kreinAdj (ptYangLeeHam Δ h) = ptYangLeeHam Δ h := by
  unfold ptYangLeeHam
  rw [kreinAdj_ptCoupledHam_eq_self_iff, star_mul, star_ofReal_complex, star_I_complex]
  ring

theorem ptConjugate_ptYangLeeHam (Δ h : ℝ) :
    ptConjugate (ptYangLeeHam Δ h) = ptYangLeeHam Δ h := by
  have hsym : (ptYangLeeHam Δ h).transpose = ptYangLeeHam Δ h := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      rfl
  rw [ptConjugate_eq_kreinAdj_of_isSymm hsym, kreinAdj_ptYangLeeHam]

theorem imaginaryField_onLeeYangCircle (h : ℝ) :
    OnLeeYangCircle (cayleyFugacity (Complex.I * (h : ℂ))) := by
  have hpole : 1 - Complex.I * (h : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  rw [onLeeYangCircle_cayleyFugacity_iff hpole, star_mul, star_ofReal_complex, star_I_complex]
  ring

/-- `F`-matrix constructor and golden-ratio Yang–Lee parameters from `FibonacciYangLeeGalois`. -/
def fibF {R : Type*} [Ring R] (s : R) : Matrix (Fin 2) (Fin 2) R :=
  !![s ^ 2, s; s, -(s ^ 2)]

@[simp] lemma fibF_00 {R : Type*} [Ring R] (s : R) : fibF s 0 0 = s ^ 2 := rfl
@[simp] lemma fibF_01 {R : Type*} [Ring R] (s : R) : fibF s 0 1 = s := rfl
@[simp] lemma fibF_10 {R : Type*} [Ring R] (s : R) : fibF s 1 0 = s := rfl
@[simp] lemma fibF_11 {R : Type*} [Ring R] (s : R) : fibF s 1 1 = -(s ^ 2) := rfl

noncomputable def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  unfold goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

theorem goldenRatio_gt_one : 1 < goldenRatio := by
  have h2lt : (2 : ℝ) < Real.sqrt 5 := by
    by_contra h
    push_neg at h
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hprod : 0 ≤ (2 - Real.sqrt 5) * (2 + Real.sqrt 5) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (2 - Real.sqrt 5) * (2 + Real.sqrt 5) = 4 - Real.sqrt 5 ^ 2 by ring]
  unfold goldenRatio
  linarith

theorem goldenRatio_pos : 0 < goldenRatio :=
  lt_trans zero_lt_one goldenRatio_gt_one

noncomputable def sYL : ℂ :=
  Complex.I * ((Real.sqrt goldenRatio : ℝ) : ℂ)

theorem sYL_sq : sYL ^ 2 = -((goldenRatio : ℝ) : ℂ) := by
  unfold sYL
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt goldenRatio_pos)]
  ring

/-- **Exact Operator Identity:** At `(Δ, h) = (φ, √φ)`, the `𝒫𝒯`-symmetric Lee–Yang spin-chain
    block `ptYangLeeHam φ (√φ)` is literally the Yang–Lee anyon fusion matrix `fibF sYL`. -/
theorem ptYangLeeHam_at_goldenRatio_eq_fibF :
    ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) = fibF sYL := by
  have h00 : ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) 0 0 = fibF sYL 0 0 := by
    simp only [ptYangLeeHam_00, fibF]
    exact sYL_sq.symm
  have h01 : ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) 0 1 = fibF sYL 0 1 := by
    simp only [ptYangLeeHam_01, fibF, sYL]
    rfl
  have h10 : ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) 1 0 = fibF sYL 1 0 := by
    simp only [ptYangLeeHam_10, fibF, sYL]
    rfl
  have h11 : ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) 1 1 = fibF sYL 1 1 := by
    simp only [ptYangLeeHam_11, fibF]
    rw [sYL_sq, neg_neg]
    rfl
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-!
## 4. Exceptional-Point Drazin Index Jump (`1 → 2` and `0 → 2`), Isotropic Jordan Chain & Flows
-/

theorem trace_ptYangLeeHam (Δ h : ℝ) :
    (ptYangLeeHam Δ h).trace = 0 := by
  simp [Matrix.trace_fin_two]

theorem det_ptYangLeeHam (Δ h : ℝ) :
    (ptYangLeeHam Δ h).det = ((h ^ 2 - Δ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [ptYangLeeHam_00, ptYangLeeHam_01, ptYangLeeHam_10, ptYangLeeHam_11]
  push_cast
  linear_combination -((h : ℂ) ^ 2) * Complex.I_sq

theorem ptYangLeeHam_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) (h : ℝ) :
    ptYangLeeHam Δ h ≠ 0 := by
  intro h0
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h0
  simp only [ptYangLeeHam_11, Matrix.zero_apply] at h11
  exact hΔ (Complex.ofReal_inj.mp (by simpa using h11))

/-- Off the exceptional point (`h² ≠ Δ²`), `ptYangLeeHam Δ h` has **exact Drazin index `0`**. -/
theorem ptYangLeeHam_hasExactDrazinIndex_zero {Δ h : ℝ} (hne : h ^ 2 ≠ Δ ^ 2) :
    HasExactDrazinIndex (ptYangLeeHam Δ h) 0 := by
  apply hasExactDrazinIndex_zero_of_det_ne_zero
  rw [det_ptYangLeeHam]
  intro h0
  have hsub : h ^ 2 - Δ ^ 2 = 0 := Complex.ofReal_inj.mp (by simpa using h0)
  exact hne (sub_eq_zero.mp hsub)

/-- **Exceptional-Point Characterization (`0 ↔ 2`):** For `Δ ≠ 0`, `ptYangLeeHam Δ h` reaches
    **exact Drazin index `2`** if and only if `h² = Δ²` (the Yang–Lee edge exceptional point). -/
theorem ptYangLeeHam_hasExactDrazinIndex_two_iff {Δ : ℝ} (hΔ : Δ ≠ 0) (h : ℝ) :
    HasExactDrazinIndex (ptYangLeeHam Δ h) 2 ↔ h ^ 2 = Δ ^ 2 := by
  constructor
  · intro hd2
    have hnot0 : ¬ HasDrazinBound (ptYangLeeHam Δ h) 0 := hd2.2 0 (by omega)
    have hdet : (ptYangLeeHam Δ h).det = 0 := by
      by_contra hne
      exact hnot0 (hasExactDrazinIndex_zero_of_det_ne_zero hne).1
    rw [det_ptYangLeeHam] at hdet
    have hsub : h ^ 2 - Δ ^ 2 = 0 := Complex.ofReal_inj.mp (by simpa using hdet)
    exact sub_eq_zero.mp hsub
  · intro hedge
    have hdet : (ptYangLeeHam Δ h).det = 0 := by
      rw [det_ptYangLeeHam, hedge, sub_self, Complex.ofReal_zero]
    exact hasExactDrazinIndex_two_of_tracelessNullCone
      hdet (trace_ptYangLeeHam Δ h) (ptYangLeeHam_ne_zero hΔ h)

/-- Shifted Plücker null-cone spectral defect operator `M₊(Δ, h) = H_YL(Δ, h) + √(Δ² - h²) I₂`. -/
noncomputable def ptNullShellOp (Δ h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ω : ℝ := Real.sqrt (Δ ^ 2 - h ^ 2)
  !![((ω - Δ : ℝ) : ℂ), Complex.I * (h : ℂ);
     Complex.I * (h : ℂ), ((ω + Δ : ℝ) : ℂ)]

@[simp] lemma ptNullShellOp_00 (Δ h : ℝ) :
    ptNullShellOp Δ h 0 0 = ((Real.sqrt (Δ ^ 2 - h ^ 2) - Δ : ℝ) : ℂ) := rfl
@[simp] lemma ptNullShellOp_01 (Δ h : ℝ) :
    ptNullShellOp Δ h 0 1 = Complex.I * (h : ℂ) := rfl
@[simp] lemma ptNullShellOp_10 (Δ h : ℝ) :
    ptNullShellOp Δ h 1 0 = Complex.I * (h : ℂ) := rfl
@[simp] lemma ptNullShellOp_11 (Δ h : ℝ) :
    ptNullShellOp Δ h 1 1 = ((Real.sqrt (Δ ^ 2 - h ^ 2) + Δ : ℝ) : ℂ) := rfl

theorem ptNullShellOp_eq_add_smul_one (Δ h : ℝ) :
    ptNullShellOp Δ h =
      ptYangLeeHam Δ h + (Real.sqrt (Δ ^ 2 - h ^ 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp <;> ring

theorem kreinAdj_ptNullShellOp (Δ h : ℝ) :
    kreinAdj (ptNullShellOp Δ h) = ptNullShellOp Δ h := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [kreinAdj, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
          star_ofReal_complex, star_I_complex] <;>
    ring

theorem ptNullShellOp_at_goldenRatio :
    ptNullShellOp goldenRatio (Real.sqrt goldenRatio) = fibF sYL + 1 := by
  have hgap : goldenRatio ^ 2 - Real.sqrt goldenRatio ^ 2 = 1 := by
    rw [Real.sq_sqrt (le_of_lt goldenRatio_pos), goldenRatio_sq]
    ring
  rw [ptNullShellOp_eq_add_smul_one, ptYangLeeHam_at_goldenRatio_eq_fibF,
      hgap, Real.sqrt_one, Complex.ofReal_one, one_smul]

theorem ptNullShellOp_mem_pluckerNullCone {Δ h : ℝ} (hle : h ^ 2 ≤ Δ ^ 2) :
    (graphPlucker (ptNullShellOp Δ h)).p01 = 0 := by
  rw [graphPlucker_p01, Matrix.det_fin_two]
  simp only [ptNullShellOp_00, ptNullShellOp_01, ptNullShellOp_10, ptNullShellOp_11]
  have hω : ((Real.sqrt (Δ ^ 2 - h ^ 2) : ℝ) : ℂ) ^ 2 = ((Δ ^ 2 - h ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hle)
  push_cast at hω ⊢
  linear_combination hω - ((h : ℂ) ^ 2) * Complex.I_sq

theorem trace_ptNullShellOp (Δ h : ℝ) :
    (ptNullShellOp Δ h).trace = ((2 * Real.sqrt (Δ ^ 2 - h ^ 2) : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, ptNullShellOp_00, ptNullShellOp_11]
  push_cast
  ring

/-- **Subcritical `𝒫𝒯`-Unbroken Arc (`h² < Δ²`):** `ptNullShellOp Δ h` has **exact Drazin index `1`**
    on the Plücker null cone, and its Drazin spectral projector is Krein-self-adjoint in `kreinEta`. -/
theorem ptNullShellOp_hasExactDrazinIndex_one_and_kreinProj {Δ h : ℝ} (hlt : h ^ 2 < Δ ^ 2) :
    HasExactDrazinIndex (ptNullShellOp Δ h) 1 ∧
      kreinAdj (smoothShellProj (ptNullShellOp Δ h)) = smoothShellProj (ptNullShellOp Δ h) := by
  have hdet : (ptNullShellOp Δ h).det = 0 :=
    ptNullShellOp_mem_pluckerNullCone (le_of_lt hlt)
  have hω_pos : 0 < Real.sqrt (Δ ^ 2 - h ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have htr_re_ne : 2 * Real.sqrt (Δ ^ 2 - h ^ 2) ≠ 0 := by linarith
  have htr : (ptNullShellOp Δ h).trace ≠ 0 := by
    rw [trace_ptNullShellOp]
    intro h0
    exact htr_re_ne (Complex.ofReal_inj.mp (by simpa using h0))
  have hstar_tr : star ((ptNullShellOp Δ h).trace) = (ptNullShellOp Δ h).trace := by
    rw [trace_ptNullShellOp]
    exact star_ofReal_complex _
  refine ⟨hasExactDrazinIndex_one_of_smoothNullShell hdet htr, ?_⟩
  unfold smoothShellProj
  rw [kreinAdj_smul, star_inv_of_selfAdjoint htr hstar_tr, kreinAdj_ptNullShellOp]

/-- **Exceptional-Point Null-Cone Jump (`1 → 2` at `h² = Δ²`):** At the Yang–Lee edge,
    `ptNullShellOp Δ h` collapses onto `ptYangLeeHam Δ h`, jumps from Drazin index `1` to `2`,
    becomes nilpotent (`H² = 0`), and is conjugate in `GL₂(ℂ)` to `jordanNilpotent2 ℂ`. -/
theorem ptNullShellOp_drazinJump_two_at_edge {Δ h : ℝ} (hΔ : Δ ≠ 0) (hedge : h ^ 2 = Δ ^ 2) :
    ptNullShellOp Δ h = ptYangLeeHam Δ h ∧
      HasExactDrazinIndex (ptNullShellOp Δ h) 2 ∧
      (ptYangLeeHam Δ h) ^ 2 = 0 ∧
      ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * ptYangLeeHam Δ h *
          (↑P : Matrix (Fin 2) (Fin 2) ℂ) = jordanNilpotent2 ℂ := by
  have heq : ptNullShellOp Δ h = ptYangLeeHam Δ h := by
    rw [ptNullShellOp_eq_add_smul_one, hedge, sub_self, Real.sqrt_zero,
        Complex.ofReal_zero, zero_smul, add_zero]
  have hdet : (ptYangLeeHam Δ h).det = 0 := by
    rw [det_ptYangLeeHam, hedge, sub_self, Complex.ofReal_zero]
  have htr : (ptYangLeeHam Δ h).trace = 0 := trace_ptYangLeeHam Δ h
  have hne : ptYangLeeHam Δ h ≠ 0 := ptYangLeeHam_ne_zero hΔ h
  have hsq : (ptYangLeeHam Δ h) ^ 2 = 0 := by
    rw [sq_eq_trace_smul_of_det_eq_zero hdet, htr, zero_smul]
  rw [heq]
  exact ⟨rfl,
    hasExactDrazinIndex_two_of_tracelessNullCone hdet htr hne,
    hsq,
    similar_to_jordanNilpotent2_of_tracelessNullCone hdet htr hne⟩

/-! ### Explicit Krein-Isotropic Jordan Basis and Unipotent `U(1,1; η)` Flows at `h = Δ` -/

/-- Coalescent exceptional-point eigenstate `v_EP = (1, -i)ᵀ`. -/
def epEigenvec : Fin 2 → ℂ :=
  ![1, -Complex.I]

/-- Generalized Jordan partner `u_EP(Δ) = (0, -i Δ⁻¹)ᵀ` satisfying `H_YL(Δ, Δ) u_EP = v_EP`. -/
noncomputable def epJordanPartner (Δ : ℝ) : Fin 2 → ℂ :=
  ![0, -Complex.I * ((Δ : ℂ))⁻¹]

theorem epEigenvec_ne_zero : epEigenvec ≠ 0 := by
  intro h0
  have h00 := congrFun h0 0
  simp [epEigenvec] at h00

theorem epEigenvec_kreinIsotropic : IsKreinIsotropic epEigenvec := by
  unfold IsKreinIsotropic kreinInner epEigenvec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    star_one, star_neg, star_I_complex, neg_neg]
  linear_combination Complex.I_sq

theorem epJordanChain_at_edge {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (ptYangLeeHam Δ Δ).mulVec epEigenvec = 0 ∧
      (ptYangLeeHam Δ Δ).mulVec (epJordanPartner Δ) = epEigenvec ∧
      kreinInner (epJordanPartner Δ) epEigenvec = -((Δ : ℂ))⁻¹ := by
  have hΔc : (Δ : ℂ) ≠ 0 := by
    intro h0
    exact hΔ (Complex.ofReal_inj.mp (by simpa using h0))
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epEigenvec,
        ptYangLeeHam_00, ptYangLeeHam_01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
      linear_combination -(Δ : ℂ) * Complex.I_sq
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epEigenvec,
        ptYangLeeHam_10, ptYangLeeHam_11,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
      ring
  · ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epJordanPartner, epEigenvec,
        ptYangLeeHam_00, ptYangLeeHam_01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hmul : (Δ : ℂ) * ((Δ : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hΔc
      have hI4 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf
      rw [hI4]
      linear_combination hmul
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, epJordanPartner, epEigenvec,
        ptYangLeeHam_10, ptYangLeeHam_11,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hmul : (Δ : ℂ) * ((Δ : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hΔc
      linear_combination (-Complex.I) * hmul
  · unfold kreinInner epJordanPartner epEigenvec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      star_zero, zero_mul, zero_sub, star_mul, star_neg, star_I_complex, neg_neg,
      star_inv_of_selfAdjoint hΔc (star_ofReal_complex Δ)]
    linear_combination (((Δ : ℂ))⁻¹) * Complex.I_sq

/-- Real LogCFT unipotent flow `E_log(t) = I₂ + t H_YL(Δ, h)`. -/
def logUnipotentFlow (Δ h t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (t : ℂ) • ptYangLeeHam Δ h

/-- Quantum time-evolution flow `U_EP(t) = I₂ - i t H_YL(Δ, h)` at the exceptional point. -/
def kreinQuantumFlow (Δ h t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (Complex.I * (t : ℂ)) • ptYangLeeHam Δ h

theorem logUnipotentFlow_kreinSelfAdjoint_and_add {Δ h : ℝ} (hedge : h ^ 2 = Δ ^ 2) (s t : ℝ) :
    kreinAdj (logUnipotentFlow Δ h t) = logUnipotentFlow Δ h t ∧
      logUnipotentFlow Δ h s * logUnipotentFlow Δ h t = logUnipotentFlow Δ h (s + t) := by
  have hc_edge : (h : ℂ) ^ 2 = (Δ : ℂ) ^ 2 := by exact_mod_cast hedge
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [logUnipotentFlow, kreinAdj, Matrix.conjTranspose, Matrix.mul_apply,
            Fin.sum_univ_two, star_ofReal_complex, star_I_complex] <;>
      ring
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp [logUnipotentFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination ((s : ℂ) * (t : ℂ) * (h : ℂ) ^ 2) * Complex.I_sq
        - ((s : ℂ) * (t : ℂ)) * hc_edge
    · simp [logUnipotentFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      ring
    · simp [logUnipotentFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      ring
    · simp [logUnipotentFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      linear_combination ((s : ℂ) * (t : ℂ) * (h : ℂ) ^ 2) * Complex.I_sq
        - ((s : ℂ) * (t : ℂ)) * hc_edge

/-- **Parabolic `U(1,1; η)` Unitarity:** At `h² = Δ²`, `kreinQuantumFlow Δ h t` forms an exact
    1-parameter Krein-unitary group preserving `kreinEta`. -/
theorem kreinQuantumFlow_kreinUnitary_and_add {Δ h : ℝ} (hedge : h ^ 2 = Δ ^ 2) (s t : ℝ) :
    (kreinQuantumFlow Δ h t).conjTranspose * kreinEta * kreinQuantumFlow Δ h t = kreinEta ∧
      kreinQuantumFlow Δ h s * kreinQuantumFlow Δ h t = kreinQuantumFlow Δ h (s + t) := by
  have hc_edge : (h : ℂ) ^ 2 = (Δ : ℂ) ^ 2 := by exact_mod_cast hedge
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  refine ⟨?_, ?_⟩
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp [kreinQuantumFlow, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [hc_edge, hI4, Complex.I_sq]
      ring
    · simp [kreinQuantumFlow, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [kreinQuantumFlow, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [kreinQuantumFlow, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [hc_edge, hI4, Complex.I_sq]
      ring
  · ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp [kreinQuantumFlow, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [hc_edge, hI4, Complex.I_sq]
      ring
    · simp [kreinQuantumFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      ring
    · simp [kreinQuantumFlow, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      ring
    · simp [kreinQuantumFlow, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [hc_edge, hI4, Complex.I_sq]
      ring

/-- T16 noncommutativity witness between `kreinEta` and `ptYangLeeHam Δ h` (`h ≠ 0`). -/
theorem ptYangLee_krein_noncomm_witness {Δ h : ℝ} (hh : h ≠ 0) :
    (kreinEta : Matrix (Fin 2) (Fin 2) ℂ) * ptYangLeeHam Δ h ≠
      ptYangLeeHam Δ h * kreinEta := by
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hcomm
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    kreinEta_00, kreinEta_01, kreinEta_10, kreinEta_11,
    ptYangLeeHam_00, ptYangLeeHam_01, ptYangLeeHam_11] at h01
  have hhc : (h : ℂ) = 0 := by
    have hIh : Complex.I * (h : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h01
    exact (mul_eq_zero.mp hIh).resolve_left Complex.I_ne_zero
  exact hh (Complex.ofReal_inj.mp (by simpa using hhc))

/-- **Master Golden-Ratio Yang–Lee Krein-to-Exceptional-Point Bridge (`Δ = φ`):**
    Joins Hadamard spin-parity duality, exact coincidence with `fibF sYL` at `h = √φ`
    (Drazin index `1` on `ptNullShellOp φ (√φ)`), and the critical Lee–Yang edge `h = φ`
    where `ptNullShellOp φ φ` jumps to **exact Drazin index `2`**, `H² = 0`, `H ~ J₂`,
    the coalescent state `epEigenvec` lies on the Krein light cone, and `kreinQuantumFlow`
    is Krein-unitary in `kreinEta`. -/
theorem yangLee_krein_exceptionalPoint_drazinJump_master (t : ℝ) :
    hadamard2 * (spinFlipParity : Matrix (Fin 2) (Fin 2) ℂ) * hadamard2 = kreinEta ∧
    ptYangLeeHam goldenRatio (Real.sqrt goldenRatio) = fibF sYL ∧
    OnLeeYangCircle (cayleyFugacity (Complex.I * (Real.sqrt goldenRatio : ℂ))) ∧
    HasExactDrazinIndex (ptNullShellOp goldenRatio (Real.sqrt goldenRatio)) 1 ∧
    OnLeeYangCircle (cayleyFugacity (Complex.I * (goldenRatio : ℂ))) ∧
    ptNullShellOp goldenRatio goldenRatio = ptYangLeeHam goldenRatio goldenRatio ∧
    HasExactDrazinIndex (ptNullShellOp goldenRatio goldenRatio) 2 ∧
    (ptYangLeeHam goldenRatio goldenRatio) ^ 2 = 0 ∧
    (∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * ptYangLeeHam goldenRatio goldenRatio *
        (↑P : Matrix (Fin 2) (Fin 2) ℂ) = jordanNilpotent2 ℂ) ∧
    IsKreinIsotropic epEigenvec ∧
    (kreinQuantumFlow goldenRatio goldenRatio t).conjTranspose * kreinEta *
      kreinQuantumFlow goldenRatio goldenRatio t = kreinEta := by
  have hlt : Real.sqrt goldenRatio ^ 2 < goldenRatio ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt goldenRatio_pos), goldenRatio_sq]
    linarith
  have hφ_ne : goldenRatio ≠ 0 := ne_of_gt goldenRatio_pos
  have hedge := ptNullShellOp_drazinJump_two_at_edge hφ_ne (rfl : goldenRatio ^ 2 = goldenRatio ^ 2)
  exact ⟨hadamard2_spinFlipParity_eq_kreinEta,
    ptYangLeeHam_at_goldenRatio_eq_fibF,
    imaginaryField_onLeeYangCircle (Real.sqrt goldenRatio),
    (ptNullShellOp_hasExactDrazinIndex_one_and_kreinProj hlt).1,
    imaginaryField_onLeeYangCircle goldenRatio,
    hedge.1,
    hedge.2.1,
    hedge.2.2.1,
    hedge.2.2.2,
    epEigenvec_kreinIsotropic,
    (kreinQuantumFlow_kreinUnitary_and_add (rfl : goldenRatio ^ 2 = goldenRatio ^ 2) 0 t).1⟩

end InfoGeometry.Physics.YangLeeKreinSpinChainBridge
