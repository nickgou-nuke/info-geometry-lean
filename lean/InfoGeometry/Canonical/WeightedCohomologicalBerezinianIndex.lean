/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Weighted Cohomological Berezinian Index & Three-Way Anomaly Separation

Extends `InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian` from equal Weil weights
on two sectors to:

1. **Independent-weight two-sector Berezinian & weighted superdimension:**
   `log (‖det F₀‖ / ‖det F₁‖) = (1/2) * (n₀ w₀ - n₁ w₁) * log q` and its exact integral adelic
   prime-valuation formula.
2. **Arbitrary finite graded cohomological complexes `H^• = ⨁_{i ∈ I} H^i`:**
   - `eulerChar deg V = ∑ i, (-1)^(deg i) * card (V i)`
   - `weightedEulerChar deg w V = ∑ i, (-1)^(deg i) * w i * card (V i)`
   - `complexBerezinian deg F = ∏ i, det(F i)^((-1)^(deg i))`
   - `cohomological_weighted_logBerezinian_eq`:
     `log ‖Ber F‖ = (log q / 2) * weightedEulerChar deg w V`
   - `cohomological_adelic_weighted_euler_formula`:
     `∑ i, (-1)^(deg i) * primeBudget (divisor (A i) (card (V i))) = (log q / 2) * weightedEulerChar deg w V`
   - `cohomological_neg_one_berezinian`:
     `Ber(-I) = (-1)^(eulerChar deg V)`
3. **Concrete integral witnesses separating the three anomaly invariants:**
   - `witness_balanced_cancellation` (`F₀ = 2, F₁ = 2, q = 4, w = 1`): conformal, phase, and adelic
     height all vanish.
   - `witness_unequal_weights_conformal_nonzero` (`F₀ = 2, F₁ = 4, q = 4, w₀ = 1, w₁ = 2`):
     `sdim = 0` and `Ber(-I) = 1`, yet `log |Ber F| = -log 2 ≠ 0`.
   - `witness_nontrivial_phase_zero_log_norm` (`F₀ = 2, F₁ = -2, q = 4, w = 1`):
     `log |Ber F| = 0`, yet `Ber F = -1 ≠ 1`.
-/

namespace InfoGeometry.Canonical.WeightedCohomologicalBerezinianIndex

noncomputable section

open InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
open InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open scoped Matrix ComplexOrder BigOperators

/-! ## 1. Independent-Weight Two-Sector Berezinian & Weighted Superdimension -/

/-- Weighted superdimension `χ_w(V₀ ⊕ V₁) = (card n₀) * w₀ - (card n₁) * w₁`. -/
def weightedSdim (n₀ n₁ : Type*) [Fintype n₀] [Fintype n₁] (w₀ w₁ : ℝ) : ℝ :=
  (Fintype.card n₀ : ℝ) * w₀ - (Fintype.card n₁ : ℝ) * w₁

/-- For a common Weil weight `w`, `weightedSdim` reduces to `w * sdim`. -/
theorem weightedSdim_common_weight (n₀ n₁ : Type*) [Fintype n₀] [Fintype n₁] (w : ℝ) :
    weightedSdim n₀ n₁ w w = w * (sdim n₀ n₁ : ℝ) := by
  unfold weightedSdim sdim
  push_cast
  linear_combination 1

/-- Independent-weight Berezinian log-volume law:
    `log (‖det F₀‖ / ‖det F₁‖) = (1/2) * (n₀ w₀ - n₁ w₁) * log q`. -/
theorem graded_independent_weights_logBerezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ H₀ : Matrix n₀ n₀ ℂ} {F₁ H₁ : Matrix n₁ n₁ ℂ} {q w₀ w₁ : ℝ}
    (hW₀ : HasWeilWeight F₀ H₀ q w₀) (hW₁ : HasWeilWeight F₁ H₁ q w₁) :
    Real.log (‖F₀.det‖ / ‖F₁.det‖) =
      (1 / 2 : ℝ) * weightedSdim n₀ n₁ w₀ w₁ * Real.log q := by
  have hne₀ : ‖F₀.det‖ ≠ 0 := by
    rw [weilWeight_det_norm hW₀]; exact (Real.rpow_pos_of_pos hW₀.1 _).ne'
  have hne₁ : ‖F₁.det‖ ≠ 0 := by
    rw [weilWeight_det_norm hW₁]; exact (Real.rpow_pos_of_pos hW₁.1 _).ne'
  rw [Real.log_div hne₀ hne₁, weilWeight_log_det_norm hW₀, weilWeight_log_det_norm hW₁]
  unfold weightedSdim
  linear_combination 1

/-- Independent-weight integral adelic prime-valuation formula. -/
theorem adelic_independent_weights_valuation_formula
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (A₀ : Matrix n₀ n₀ ℤ) (A₁ : Matrix n₁ n₁ ℤ)
    {H₀ : Matrix n₀ n₀ ℂ} {H₁ : Matrix n₁ n₁ ℂ} {q w₀ w₁ : ℝ}
    (hW₀ : HasWeilWeight (complexMatrix A₀) H₀ q w₀)
    (hW₁ : HasWeilWeight (complexMatrix A₁) H₁ q w₁) :
    primeBudget (divisor A₀ (Fintype.card n₀)) -
      primeBudget (divisor A₁ (Fintype.card n₁)) =
      (1 / 2 : ℝ) * weightedSdim n₀ n₁ w₀ w₁ * Real.log q := by
  rw [integral_weilWeight_adelic_height A₀ hW₀, integral_weilWeight_adelic_height A₁ hW₁]
  unfold weightedSdim
  linear_combination 1

/-! ## 2. Arbitrary Finite Graded Cohomological Complexes `H^• = ⨁_{i ∈ I} H^i` -/

/-- Ordinary Euler characteristic `∑ i, (-1)^(deg i) * dim H^i`. -/
def eulerChar {I : Type*} [Fintype I] (deg : I → ℕ)
    (V : I → Type*) [∀ i, Fintype (V i)] : ℤ :=
  ∑ i : I, (-1 : ℤ) ^ (deg i) * (Fintype.card (V i) : ℤ)

/-- Weighted Euler characteristic `∑ i, (-1)^(deg i) * w i * dim H^i`. -/
def weightedEulerChar {I : Type*} [Fintype I] (deg : I → ℕ) (w : I → ℝ)
    (V : I → Type*) [∀ i, Fintype (V i)] : ℝ :=
  ∑ i : I, (-1 : ℝ) ^ (deg i) * w i * (Fintype.card (V i) : ℝ)

/-- Common-weight specialization of `weightedEulerChar`. -/
theorem weightedEulerChar_common_weight {I : Type*} [Fintype I] (deg : I → ℕ)
    (V : I → Type*) [∀ i, Fintype (V i)] (w : ℝ) :
    weightedEulerChar deg (fun _ => w) V = w * (eulerChar deg V : ℝ) := by
  unfold weightedEulerChar eulerChar
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Cohomological Berezinian `∏ i, det(F i)^((-1)^(deg i))` of a graded operator family. -/
def complexBerezinian {I : Type*} [Fintype I] (deg : I → ℕ)
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i : I, Matrix (V i) (V i) ℂ) : ℂ :=
  ∏ i : I, (F i).det ^ ((-1 : ℤ) ^ (deg i))

/-- Logarithmic norm of the cohomological Berezinian as the alternating sum of log-det norms. -/
theorem log_norm_complexBerezinian {I : Type*} [Fintype I] (deg : I → ℕ)
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i : I, Matrix (V i) (V i) ℂ)
    (hne : ∀ i : I, (F i).det ≠ 0) :
    Real.log ‖complexBerezinian deg F‖ =
      ∑ i : I, (-1 : ℝ) ^ (deg i) * Real.log ‖(F i).det‖ := by
  unfold complexBerezinian
  rw [norm_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_zpow, Real.log_zpow]
    push_cast
    rfl
  · intro i _
    rw [norm_zpow]
    exact zpow_ne_zero _ (norm_ne_zero_iff.mpr (hne i))

/-- **Master Cohomological Weighted Berezinian Theorem:**
    `log ‖Ber F_{H^•}‖ = (log q / 2) * ∑ i, (-1)^(deg i) * w i * dim H^i`. -/
theorem cohomological_weighted_logBerezinian_eq {I : Type*} [Fintype I] (deg : I → ℕ)
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F H : ∀ i : I, Matrix (V i) (V i) ℂ) {q : ℝ} (w : I → ℝ)
    (hW : ∀ i : I, HasWeilWeight (F i) (H i) q (w i)) :
    Real.log ‖complexBerezinian deg F‖ =
      Real.log q / 2 * weightedEulerChar deg w V := by
  have hne : ∀ i : I, (F i).det ≠ 0 := fun i =>
    norm_ne_zero_iff.mp (by rw [weilWeight_det_norm (hW i)]; exact (Real.rpow_pos_of_pos (hW i).1 _).ne')
  rw [log_norm_complexBerezinian deg F hne]
  unfold weightedEulerChar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weilWeight_log_det_norm (hW i)]
  linear_combination 1

/-- **Master Adelic Cohomological Valuation Formula:**
    `∑ i, (-1)^(deg i) * primeBudget (divisor (A i) (dim H^i)) = (log q / 2) * weightedEulerChar`. -/
theorem cohomological_adelic_weighted_euler_formula {I : Type*} [Fintype I] (deg : I → ℕ)
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i : I, Matrix (V i) (V i) ℤ)
    (H : ∀ i : I, Matrix (V i) (V i) ℂ) {q : ℝ} (w : I → ℝ)
    (hW : ∀ i : I, HasWeilWeight (complexMatrix (A i)) (H i) q (w i)) :
    ∑ i : I, (-1 : ℝ) ^ (deg i) * primeBudget (divisor (A i) (Fintype.card (V i))) =
      Real.log q / 2 * weightedEulerChar deg w V := by
  unfold weightedEulerChar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_weilWeight_adelic_height (A i) (hW i)]
  linear_combination 1

/-- **Cohomological Central Pin Sign:** `Ber(-I_{H^•}) = (-1)^(eulerChar deg V)`. -/
theorem cohomological_neg_one_berezinian {I : Type*} [Fintype I] (deg : I → ℕ)
    (V : I → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] :
    complexBerezinian deg (fun i => -(1 : Matrix (V i) (V i) ℂ)) =
      (-1 : ℂ) ^ (eulerChar deg V) := by
  unfold complexBerezinian eulerChar
  have hprod_zpow : ∀ (s : Finset I) (f : I → ℤ),
      ∏ i ∈ s, (-1 : ℂ) ^ (f i) = (-1 : ℂ) ^ (∑ i ∈ s, f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [← hprod_zpow Finset.univ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.det_neg, Matrix.det_one, mul_one, ← zpow_natCast (-1 : ℂ) (Fintype.card (V i)),
    ← zpow_mul, mul_comm]

/-! ## 3. Exact Separation of the Three Anomaly Invariants (Integral Witnesses) -/

/-- `1 × 1` integer scalar matrix `c · I₁`. -/
def intScalarMat (c : ℤ) : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ => c

private lemma one_fin1_posDef : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv => ?_
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h0
  have hq : star v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v) =
      ((Complex.normSq (v 0) : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.one_mulVec, mul_comm, Complex.mul_conj]
  rw [hq, RCLike.pos_iff]
  exact ⟨by simpa [RCLike.re_to_complex] using Complex.normSq_pos.mpr hv0,
    by simp [RCLike.im_to_complex]⟩

private lemma intScalarMat_hasWeilWeight (c : ℤ) (q w : ℝ) (hq : 0 < q)
    (hsq : ((c : ℝ) ^ 2) = q ^ w) :
    HasWeilWeight (complexMatrix (intScalarMat c)) (1 : Matrix (Fin 1) (Fin 1) ℂ) q w := by
  refine ⟨hq, one_fin1_posDef, ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp only [complexMatrix, intScalarMat, Matrix.mul_apply,
    Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hc : (star (c : ℂ)) * (c : ℂ) = (((c : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp [pow_two]
  have hcast : (star ((Int.castRingHom ℂ) c)) * ((Int.castRingHom ℂ) c) =
      ((q ^ w : ℝ) : ℂ) := by
    rw [show (Int.castRingHom ℂ) c = (c : ℂ) from rfl, hc, hsq]
  exact hcast

/-- **Witness 1 (Balanced cancellation):** `F₀ = 2, F₁ = 2, q = 4, w = 1` gives zero conformal
    anomaly, trivial Berezinian phase `1`, and zero signed adelic height despite nonzero block
    heights. -/
theorem witness_balanced_cancellation :
    HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 ∧
      HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 ∧
      Real.log (‖(complexMatrix (intScalarMat 2)).det‖ / ‖(complexMatrix (intScalarMat 2)).det‖) = 0 ∧
      (complexMatrix (intScalarMat 2)).det / (complexMatrix (intScalarMat 2)).det = 1 ∧
      primeBudget (divisor (intScalarMat 2) 1) - primeBudget (divisor (intScalarMat 2) 1) = 0 := by
  have hW : HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 :=
    intScalarMat_hasWeilWeight 2 4 1 (by norm_num) (by norm_num)
  refine ⟨hW, hW, ?_, ?_, sub_self _⟩
  · simp [complexMatrix, intScalarMat]
  · simp [complexMatrix, intScalarMat]

/-- **Witness 2 (Equal dimensions, unequal weights):** `F₀ = 2, F₁ = 4, q = 4, w₀ = 1, w₁ = 2`
    has `sdim = 0` and trivial central Pin sign `Ber(-I) = 1`, yet nonzero conformal anomaly
    `log |Ber F| = -log 2 ≠ 0`. -/
theorem witness_unequal_weights_conformal_nonzero :
    sdim (Fin 1) (Fin 1) = 0 ∧
      (-(1 : Matrix (Fin 1) (Fin 1) ℂ)).det / (-(1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 1 ∧
      HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 ∧
      HasWeilWeight (complexMatrix (intScalarMat 4)) 1 4 2 ∧
      Real.log (‖(complexMatrix (intScalarMat 2)).det‖ / ‖(complexMatrix (intScalarMat 4)).det‖) =
        -Real.log 2 ∧
      Real.log (‖(complexMatrix (intScalarMat 2)).det‖ / ‖(complexMatrix (intScalarMat 4)).det‖) ≠ 0 := by
  have hW₀ : HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 :=
    intScalarMat_hasWeilWeight 2 4 1 (by norm_num) (by norm_num)
  have hW₁ : HasWeilWeight (complexMatrix (intScalarMat 4)) 1 4 2 :=
    intScalarMat_hasWeilWeight 4 4 2 (by norm_num) (by norm_num)
  have hlog : Real.log (‖(complexMatrix (intScalarMat 2)).det‖ /
      ‖(complexMatrix (intScalarMat 4)).det‖) = -Real.log 2 := by
    have h := graded_independent_weights_logBerezinian hW₀ hW₁
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h]
    unfold weightedSdim
    simp only [Fintype.card_fin, Nat.cast_one, h4]
    ring
  refine ⟨by simp [sdim], by simp, hW₀, hW₁, hlog, ?_⟩
  rw [hlog]
  exact neg_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- **Witness 3 (Zero conformal log-norm, nontrivial phase):** `F₀ = 2, F₁ = -2, q = 4, w = 1`
    has `log |Ber F| = 0`, yet `Ber F = -1 ≠ 1`. -/
theorem witness_nontrivial_phase_zero_log_norm :
    HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 ∧
      HasWeilWeight (complexMatrix (intScalarMat (-2))) 1 4 1 ∧
      Real.log (‖(complexMatrix (intScalarMat 2)).det‖ / ‖(complexMatrix (intScalarMat (-2))).det‖) = 0 ∧
      (complexMatrix (intScalarMat 2)).det / (complexMatrix (intScalarMat (-2))).det = -1 ∧
      (complexMatrix (intScalarMat 2)).det / (complexMatrix (intScalarMat (-2))).det ≠ 1 := by
  have hW₀ : HasWeilWeight (complexMatrix (intScalarMat 2)) 1 4 1 :=
    intScalarMat_hasWeilWeight 2 4 1 (by norm_num) (by norm_num)
  have hW₁ : HasWeilWeight (complexMatrix (intScalarMat (-2))) 1 4 1 :=
    intScalarMat_hasWeilWeight (-2) 4 1 (by norm_num) (by norm_num)
  have hber : (complexMatrix (intScalarMat 2)).det / (complexMatrix (intScalarMat (-2))).det = -1 := by
    simp [complexMatrix, intScalarMat]
  refine ⟨hW₀, hW₁, ?_, hber, ?_⟩
  · simp [complexMatrix, intScalarMat]
  · rw [hber]; norm_num

end

end InfoGeometry.Canonical.WeightedCohomologicalBerezinianIndex
