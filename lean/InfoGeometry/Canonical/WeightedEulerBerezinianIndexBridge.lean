/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
import InfoGeometry.Canonical.DrazinFrobeniusWDVVBKMUnification
import InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
import InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
import InfoGeometry.Arithmetic.IntegralDeterminantalIdeal

/-!
# Weighted Euler Characteristic, Cohomological Berezinian Index, and Anomaly Witnesses

Formalizes the independent-weight and cohomological generalization of the Adelic Weil
Character–Berezinian correspondence:

1. **Independent Weil Weights `w₊, w₋` & Weighted Euler Characteristic**:
   - `weightedEulerTwoBlock n₀ n₁ w₀ w₁ := (card n₀ : ℝ) * w₀ - (card n₁ : ℝ) * w₁`.
   - `graded_independent_weilWeight_logBerezinian_eq`:
     `log (‖F₀.det‖ / ‖F₁.det‖) = weightedEulerTwoBlock n₀ n₁ w₀ w₁ / 2 * log q`.
2. **Cohomological Graded Complex `χ_w(H•) = ∑_i (-1)^i w_i dim H^i`**:
   - `weightedEulerComplex d w := ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * (w i) * (d i : ℝ)`.
   - `cohomological_weighted_euler_berezinian_eq`:
     `∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * log ‖(F i).det‖ = (log q / 2) * weightedEulerComplex d w`.
   - `cohomological_weighted_euler_adelic_height_eq`:
     `∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * primeBudget (divisor (A i) (d i)) = (log q / 2) * weightedEulerComplex d w`.
3. **Three Independent Anomaly Invariants & Concrete 1×1 Integral Frobenius Witnesses**:
   - Balanced (`q = 4, F₊ = 2, F₋ = 2, w₊ = w₋ = 1`): `χ_w = 0`, `log |Ber F| = 0`, `Ber F = 1`.
   - Unequal weights (`q = 4, F₊ = 2, F₋ = 4, w₊ = 1, w₋ = 2`): `sdim = 0` yet `χ_w = -1 ≠ 0`
     and `log |Ber F| = -log 2 ≠ 0`.
   - Nontrivial phase (`q = 4, F₊ = 2, F₋ = -2, w₊ = w₋ = 1`): `log |Ber F| = 0`, yet `Ber F = -1 ≠ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.WeightedEulerBerezinianIndexBridge

open Matrix Finset BigOperators
open InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
open InfoGeometry.Canonical.DrazinFrobeniusWDVVBKMUnification
open InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
open InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
open InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction
open scoped ComplexOrder

section IndependentWeilWeights

/-- Weighted Euler characteristic `χ_w(V₀ ⊕ V₁) = n₀ w₀ - n₁ w₁` for independent weights. -/
def weightedEulerTwoBlock (n₀ n₁ : Type*) [Fintype n₀] [Fintype n₁] (w₀ w₁ : ℝ) : ℝ :=
  (Fintype.card n₀ : ℝ) * w₀ - (Fintype.card n₁ : ℝ) * w₁

/-- When `w₀ = w₁ = w`, `weightedEulerTwoBlock` reduces to `w * sdim`. -/
theorem weightedEulerTwoBlock_common (n₀ n₁ : Type*) [Fintype n₀] [Fintype n₁] (w : ℝ) :
    weightedEulerTwoBlock n₀ n₁ w w = w * (sdim n₀ n₁ : ℝ) := by
  unfold weightedEulerTwoBlock sdim
  simp only [Int.cast_sub, Int.cast_natCast, mul_sub, mul_comm]

private lemma norm_det_ne_zero_of_weilWeight
    {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    ‖F.det‖ ≠ 0 := by
  have hH_ne : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).mp hW.2.1.isUnit).ne_zero
  have hqw_ne : ((q ^ w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hW.1 w).ne'
  have hdet_eq : (Fᴴ * H * F).det = (((q ^ w : ℝ) : ℂ) • H).det :=
    congrArg Matrix.det hW.2.2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul] at hdet_eq
  intro hnorm
  have hF0 : F.det = 0 := norm_eq_zero.mp hnorm
  rw [hF0, mul_zero] at hdet_eq
  exact (mul_ne_zero (pow_ne_zero _ hqw_ne) hH_ne) hdet_eq.symm

/-- **Independent-Weight Graded Berezinian Volume Formula:**
    `log (‖F₀.det‖ / ‖F₁.det‖) = weightedEulerTwoBlock n₀ n₁ w₀ w₁ / 2 * log q`. -/
theorem graded_independent_weilWeight_logBerezinian_eq
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ H₀ : Matrix n₀ n₀ ℂ} {F₁ H₁ : Matrix n₁ n₁ ℂ} {q w₀ w₁ : ℝ}
    (hW₀ : HasWeilWeight F₀ H₀ q w₀) (hW₁ : HasWeilWeight F₁ H₁ q w₁) :
    Real.log (‖F₀.det‖ / ‖F₁.det‖) =
      weightedEulerTwoBlock n₀ n₁ w₀ w₁ / 2 * Real.log q := by
  rw [Real.log_div (norm_det_ne_zero_of_weilWeight hW₀) (norm_det_ne_zero_of_weilWeight hW₁),
    weilWeight_logDet_eq hW₀, weilWeight_logDet_eq hW₁]
  unfold weightedEulerTwoBlock
  rw [sub_div, sub_mul]

end IndependentWeilWeights

section CohomologicalComplex

/-- Weighted Euler characteristic `χ_w(H•) = ∑ i, (-1)^i * w_i * dim H^i` of a finite
    graded complex. -/
def weightedEulerComplex {m : ℕ} (d : Fin m → ℕ) (w : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * w i * (d i : ℝ)

/-- **Cohomological Weighted Euler–Berezinian Index Formula:**
    for a finite graded complex of Weil-pure blocks `F i` of weight `w i` over `q`,
    `∑ i, (-1)^i * log ‖det(F i)‖ = (log q / 2) * χ_w(H•)`. -/
theorem cohomological_weighted_euler_berezinian_eq
    {m : ℕ} {d : Fin m → ℕ} {q : ℝ} {w : Fin m → ℝ}
    (F H : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hW : ∀ i : Fin m, HasWeilWeight (F i) (H i) q (w i)) :
    (∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * Real.log ‖(F i).det‖) =
      (Real.log q / 2) * weightedEulerComplex d w := by
  unfold weightedEulerComplex
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi := weilWeight_logDet_eq (hW i)
  rw [Fintype.card_fin] at hi
  rw [hi]
  simp only [div_mul_eq_mul_div, mul_div_assoc', mul_comm, mul_assoc, mul_left_comm]

/-- **Cohomological Adelic Height Valuation Formula:**
    for integral blocks `A i` with Weil weights `w i`, the alternating prime-budget
    equals `(log q / 2) * χ_w(H•)`. -/
theorem cohomological_weighted_euler_adelic_height_eq
    {m : ℕ} {d : Fin m → ℕ} {q : ℝ} {w : Fin m → ℝ}
    (A : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℤ)
    (H : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hW : ∀ i : Fin m, HasWeilWeight (complexMatrix (A i)) (H i) q (w i)) :
    (∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * primeBudget (divisor (A i) (d i))) =
      (Real.log q / 2) * weightedEulerComplex d w := by
  unfold weightedEulerComplex
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi := weilWeight_adelicHeight_eq (A i) (hW i)
  rw [Fintype.card_fin] at hi
  rw [hi]
  simp only [div_mul_eq_mul_div, mul_div_assoc', mul_comm, mul_assoc, mul_left_comm]

end CohomologicalComplex

section ConcreteArithmeticWitnesses

private def scalar1 (c : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => c

private lemma det_scalar1 (c : ℂ) : (scalar1 c).det = c := by
  simp [scalar1]

private lemma scalar1_weilWeight {c : ℝ} {q w : ℝ} (hq : 1 < q)
    (hpow : c ^ 2 = q ^ w) :
    HasWeilWeight (scalar1 (c : ℂ)) (1 : Matrix (Fin 1) (Fin 1) ℂ) q w := by
  refine ⟨lt_trans zero_lt_one hq, Matrix.PosDef.one, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp only [scalar1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fin.sum_univ_one, Complex.star_def, Complex.conj_ofReal, mul_one, Matrix.smul_apply,
    smul_eq_mul, ↓reduceIte]
  norm_cast
  rw [← sq, hpow]

/-- **Witness 1 (Balanced Integral Frobenius `q = 4, F₊ = 2, F₋ = 2, w = 1`):**
    `χ_w = 0`, `log |Ber F| = 0`, and `Ber F = 1`. -/
theorem witness_balanced_cancel :
    let F₀ := scalar1 (2 : ℂ)
    let F₁ := scalar1 (2 : ℂ)
    HasWeilWeight F₀ 1 4 1 ∧ HasWeilWeight F₁ 1 4 1 ∧
      Real.log (‖F₀.det‖ / ‖F₁.det‖) = 0 ∧
      F₀.det / F₁.det = 1 := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hp : (2 : ℝ) ^ 2 = (4 : ℝ) ^ (1 : ℝ) := by norm_num
  refine ⟨scalar1_weilWeight h4 hp, scalar1_weilWeight h4 hp, ?_, ?_⟩
  · simp [scalar1]
  · simp [scalar1]

/-- **Witness 2 (Equal Dimensions `sdim = 0`, Unequal Weights `w₊ = 1, w₋ = 2`):**
    `F₊ = 2` (`w = 1`), `F₋ = 4` (`w = 2`) over `q = 4`:
    `sdim = 0`, yet `χ_w = -1 ≠ 0` and `log |Ber F| = -log 2 ≠ 0`. -/
theorem witness_unequal_weights_sdim_zero :
    let F₀ := scalar1 (2 : ℂ)
    let F₁ := scalar1 (4 : ℂ)
    HasWeilWeight F₀ 1 4 1 ∧ HasWeilWeight F₁ 1 4 2 ∧
      sdim (Fin 1) (Fin 1) = 0 ∧
      weightedEulerTwoBlock (Fin 1) (Fin 1) 1 2 = -1 ∧
      Real.log (‖F₀.det‖ / ‖F₁.det‖) = -Real.log 2 := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hp1 : (2 : ℝ) ^ 2 = (4 : ℝ) ^ (1 : ℝ) := by norm_num
  have hp2 : (4 : ℝ) ^ 2 = (4 : ℝ) ^ (2 : ℝ) := by norm_num
  refine ⟨scalar1_weilWeight h4 hp1, scalar1_weilWeight h4 hp2, ?_, ?_, ?_⟩
  · simp [sdim]
  · unfold weightedEulerTwoBlock
    norm_num
  · simp only [scalar1, Matrix.det_fin_one, Complex.norm_ofNat]
    rw [show (2 : ℝ) / 4 = 2⁻¹ by norm_num, Real.log_inv]

/-- **Witness 3 (Nontrivial Phase Anomaly `F₊ = 2, F₋ = -2, w = 1`):**
    `log |Ber F| = 0` (magnitude cancels), yet `Ber F = -1 ≠ 1` (phase survives). -/
theorem witness_nontrivial_phase :
    let F₀ := scalar1 (2 : ℂ)
    let F₁ := scalar1 (-2 : ℂ)
    HasWeilWeight F₀ 1 4 1 ∧ HasWeilWeight F₁ 1 4 1 ∧
      Real.log (‖F₀.det‖ / ‖F₁.det‖) = 0 ∧
      F₀.det / F₁.det = -1 := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hp1 : (2 : ℝ) ^ 2 = (4 : ℝ) ^ (1 : ℝ) := by norm_num
  have hp2 : (-2 : ℝ) ^ 2 = (4 : ℝ) ^ (1 : ℝ) := by norm_num
  refine ⟨scalar1_weilWeight h4 hp1, ?_, ?_, ?_⟩
  · simpa [scalar1] using scalar1_weilWeight h4 hp2
  · simp [scalar1]
  · simp [scalar1]

end ConcreteArithmeticWitnesses

end InfoGeometry.Canonical.WeightedEulerBerezinianIndexBridge
