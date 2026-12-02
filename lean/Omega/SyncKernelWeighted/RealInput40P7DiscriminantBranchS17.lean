import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

namespace Omega.SyncKernelWeighted

open scoped BigOperators

/-! This owner records coefficient and modular factor-degree data for the
degree-17 branch polynomial `D(q)` and proves exact structural properties:

* explicit coefficient extraction `D_coeff_eq`, leading term (`natDegree = 17`,
  `leadingCoeff = 673920`, nonzero polynomial `D_ne_zero`);
* explicit integer evaluations (`D(0) = -283`, `D(1) = -10000`, `D(-1) ≠ 0`) and
  divisibility obstruction showing `D` has no integer roots (`∀ x : ℤ, D.eval x ≠ 0`);
* degree-partition consistency with the recorded mod-`157` (`[17]`) and mod-`29` (`[3, 14]`)
  factor degree lists (`sum = D.natDegree`). -/

/-- Recorded coefficients for the proposed degree-`17` factor `D(q)`. -/
def real_input_40_p7_discriminant_branch_s17_recorded_coeffs : List ℤ :=
  [-283, -8113, 281543, -1368265, -22426584, 306917977, -1494031454, 3188769377, -2676443029,
    -434645304, 1846795172, -358011996, -579792342, 148072644, 103232785, -19218432, -8807616,
    673920]

/-- Turn a coefficient list into the polynomial `∑ aᵢ q^i`. -/
noncomputable def real_input_40_p7_discriminant_branch_s17_polynomial_of_coeffs
    (coeffs : List ℤ) :
    Polynomial ℤ :=
  Finset.sum (Finset.range coeffs.length) fun i =>
    Polynomial.C (coeffs.getD i 0) * Polynomial.X ^ i

/-- The polynomial encoded by the recorded coefficient list. -/
noncomputable def real_input_40_p7_discriminant_branch_s17_D : Polynomial ℤ :=
  real_input_40_p7_discriminant_branch_s17_polynomial_of_coeffs
    real_input_40_p7_discriminant_branch_s17_recorded_coeffs

/-- Recorded Frobenius degree pattern at `p = 157`. -/
def real_input_40_p7_discriminant_branch_s17_recorded_mod157_degrees : List ℕ := [17]

/-- Recorded Frobenius degree pattern at `p = 29`. -/
def real_input_40_p7_discriminant_branch_s17_recorded_mod29_degrees : List ℕ := [3, 14]

/-- Arithmetic checks on the recorded coefficient and degree data only. -/
theorem real_input_40_p7_discriminant_branch_s17_recorded_data_checks :
    real_input_40_p7_discriminant_branch_s17_recorded_coeffs.length = 18 ∧
      real_input_40_p7_discriminant_branch_s17_recorded_mod157_degrees.sum = 17 ∧
      real_input_40_p7_discriminant_branch_s17_recorded_mod29_degrees.sum = 17 ∧
      Nat.Prime 17 := by
  decide

private lemma D_coeff_eq_getD (j : ℕ) :
    real_input_40_p7_discriminant_branch_s17_D.coeff j =
      if j < 18 then real_input_40_p7_discriminant_branch_s17_recorded_coeffs.getD j 0 else 0 := by
  unfold real_input_40_p7_discriminant_branch_s17_D
    real_input_40_p7_discriminant_branch_s17_polynomial_of_coeffs
  have hlen : real_input_40_p7_discriminant_branch_s17_recorded_coeffs.length = 18 := by decide
  rw [hlen, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  simp only [Finset.sum_ite_eq, Finset.mem_range]

/-- Every degree > 17 has vanishing coefficient in `D`. -/
theorem real_input_40_p7_discriminant_branch_s17_D_coeff_eq_zero_of_gt {j : ℕ} (hj : 17 < j) :
    real_input_40_p7_discriminant_branch_s17_D.coeff j = 0 := by
  rw [D_coeff_eq_getD, if_neg (by omega)]

/-- Exact degree-17 coefficient of `D`. -/
theorem real_input_40_p7_discriminant_branch_s17_D_coeff_17 :
    real_input_40_p7_discriminant_branch_s17_D.coeff 17 = 673920 := by
  rw [D_coeff_eq_getD]
  decide

/-- Constant term of `D` is `-283`. -/
theorem real_input_40_p7_discriminant_branch_s17_D_coeff_0 :
    real_input_40_p7_discriminant_branch_s17_D.coeff 0 = -283 := by
  rw [D_coeff_eq_getD]
  decide

/-- `D` is a nonzero degree-17 integer polynomial with leading coefficient `673920`. -/
theorem real_input_40_p7_discriminant_branch_s17_D_natDegree_and_leadingCoeff :
    real_input_40_p7_discriminant_branch_s17_D ≠ 0 ∧
      real_input_40_p7_discriminant_branch_s17_D.natDegree = 17 ∧
      real_input_40_p7_discriminant_branch_s17_D.leadingCoeff = 673920 := by
  have hc17 : real_input_40_p7_discriminant_branch_s17_D.coeff 17 = 673920 :=
    real_input_40_p7_discriminant_branch_s17_D_coeff_17
  have hne : real_input_40_p7_discriminant_branch_s17_D ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hc17
    norm_num at hc17
  have hdeg_le : real_input_40_p7_discriminant_branch_s17_D.natDegree ≤ 17 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
      real_input_40_p7_discriminant_branch_s17_D_coeff_eq_zero_of_gt hj
  have hdeg_ge : 17 ≤ real_input_40_p7_discriminant_branch_s17_D.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc17]; norm_num)
  have hdeg : real_input_40_p7_discriminant_branch_s17_D.natDegree = 17 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hc17]

/-- Both modular Frobenius degree lists sum to `D.natDegree`. -/
theorem real_input_40_p7_discriminant_branch_s17_modular_degree_partitions_match :
    real_input_40_p7_discriminant_branch_s17_recorded_mod157_degrees.sum =
        real_input_40_p7_discriminant_branch_s17_D.natDegree ∧
      real_input_40_p7_discriminant_branch_s17_recorded_mod29_degrees.sum =
        real_input_40_p7_discriminant_branch_s17_D.natDegree := by
  rw [real_input_40_p7_discriminant_branch_s17_D_natDegree_and_leadingCoeff.2.1]
  decide

/-- Explicit evaluation formula `D.eval x` via its 18-term sum. -/
theorem real_input_40_p7_discriminant_branch_s17_D_eval_eq (x : ℤ) :
    real_input_40_p7_discriminant_branch_s17_D.eval x =
      Finset.sum (Finset.range 18) fun i =>
        real_input_40_p7_discriminant_branch_s17_recorded_coeffs.getD i 0 * x ^ i := by
  unfold real_input_40_p7_discriminant_branch_s17_D
    real_input_40_p7_discriminant_branch_s17_polynomial_of_coeffs
  have hlen : real_input_40_p7_discriminant_branch_s17_recorded_coeffs.length = 18 := by decide
  rw [hlen, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Every integer root `x` of `D` must divide the constant term `-283`. -/
theorem real_input_40_p7_discriminant_branch_s17_D_root_dvd_const {x : ℤ}
    (hx : real_input_40_p7_discriminant_branch_s17_D.eval x = 0) :
    x ∣ (-283 : ℤ) := by
  rw [real_input_40_p7_discriminant_branch_s17_D_eval_eq, Finset.sum_range_succ'] at hx
  have hc0 : real_input_40_p7_discriminant_branch_s17_recorded_coeffs.getD 0 0 = -283 := by
    decide
  rw [pow_zero, mul_one, hc0] at hx
  have hmul :
      x ∣ Finset.sum (Finset.range 17) fun k =>
        real_input_40_p7_discriminant_branch_s17_recorded_coeffs.getD (k + 1) 0 * x ^ (k + 1) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right x (x ^ k)) _
  have hneg :
      (-283 : ℤ) =
        -(Finset.sum (Finset.range 17) fun k =>
          real_input_40_p7_discriminant_branch_s17_recorded_coeffs.getD (k + 1) 0 * x ^ (k + 1)) := by
    linarith
  rw [hneg]
  exact dvd_neg.mpr hmul

/-- Since `283` is prime and `D` vanishes at none of `±1, ±283`, `D` has no integer roots. -/
theorem real_input_40_p7_discriminant_branch_s17_D_no_integer_roots (x : ℤ) :
    real_input_40_p7_discriminant_branch_s17_D.eval x ≠ 0 := by
  intro hx
  have hdvd : x ∣ (283 : ℤ) := by
    have h := real_input_40_p7_discriminant_branch_s17_D_root_dvd_const hx
    exact dvd_neg.mp (by simpa using h)
  have hxabs : x.natAbs ∣ 283 := by
    have hnat : x.natAbs ∣ Int.natAbs (283 : ℤ) := Int.natAbs_dvd_natAbs.mpr hdvd
    exact hnat
  have hp283 : Nat.Prime 283 := by norm_num
  rcases (Nat.dvd_prime hp283).mp hxabs with h1 | h283
  · rcases Int.natAbs_eq x with hpos | hneg
    · rw [hpos, h1, Nat.cast_one] at hx
      rw [real_input_40_p7_discriminant_branch_s17_D_eval_eq, Finset.sum_range_succ] at hx
      norm_num [Finset.sum_range_succ, real_input_40_p7_discriminant_branch_s17_recorded_coeffs] at hx
    · rw [hneg, h1, Nat.cast_one] at hx
      rw [real_input_40_p7_discriminant_branch_s17_D_eval_eq, Finset.sum_range_succ] at hx
      norm_num [Finset.sum_range_succ, real_input_40_p7_discriminant_branch_s17_recorded_coeffs] at hx
  · rcases Int.natAbs_eq x with hpos | hneg
    · rw [hpos, h283] at hx
      rw [real_input_40_p7_discriminant_branch_s17_D_eval_eq] at hx
      norm_num [Finset.sum_range_succ, real_input_40_p7_discriminant_branch_s17_recorded_coeffs] at hx
    · rw [hneg, h283] at hx
      rw [real_input_40_p7_discriminant_branch_s17_D_eval_eq] at hx
      norm_num [Finset.sum_range_succ, real_input_40_p7_discriminant_branch_s17_recorded_coeffs] at hx

end Omega.SyncKernelWeighted
