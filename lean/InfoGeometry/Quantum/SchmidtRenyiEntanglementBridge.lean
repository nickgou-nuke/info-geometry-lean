/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schmidt Spectrum, Rényi-2 Purity, & von Neumann Entanglement Entropy Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Schmidt Purity (`P = ∑ᵢ pᵢ²`):**
   Positivity on positive Schmidt spectra `0 < pᵢ` (`0 < r`), exact purity lower bound
   `1 / r ≤ ∑ᵢ pᵢ²`, upper bounds `∑ᵢ pᵢ² ≤ p_max ≤ 1`.
2. **Complete Entanglement Entropy Hierarchy (`0 ≤ S_∞ ≤ S_2 ≤ S_1 ≤ log r`):**
   - `minEntropy_le_renyi2`: `-log p_max ≤ S_2(p)`
   - `renyi2_nonneg`: `0 ≤ S_2(p)`
   - `renyi2_le_vonNeumann`: `S_2(p) ≤ S_1(p)` (via Gibbs/log tangent inequality on `pᵢ / P`)
   - `vonNeumann_nonneg`: `0 ≤ S_1(p)`
   - `vonNeumann_le_log_rank`: `S_1(p) ≤ log r` (exact DMRG/MPS bond-dimension entanglement cap)
   - `uniform_entropies_eq_log_rank`: exact saturation `S_2 = S_1 = log r` on maximally entangled states.
-/

namespace InfoGeometry.Quantum.SchmidtRenyiEntanglementBridge

/-- Schmidt purity `P(p) = ∑ᵢ pᵢ²` for a finite Schmidt probability spectrum `p : Fin r → ℝ`. -/
noncomputable def schmidtPurity {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, p i ^ 2

/-- Rényi-2 collision entanglement entropy `S_2(p) = -log(∑ᵢ pᵢ²)`. -/
noncomputable def renyi2Entropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  -Real.log (schmidtPurity p)

/-- von Neumann entanglement entropy `S_1(p) = -∑ᵢ pᵢ log pᵢ`. -/
noncomputable def vonNeumannEntropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  -∑ i : Fin r, p i * Real.log (p i)

theorem schmidtPurity_pos {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) :
    0 < schmidtPurity p := by
  unfold schmidtPurity
  let i₀ : Fin r := ⟨0, hr⟩
  refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    exact sq_nonneg (p i)
  · exact pow_pos (hp i₀) 2

theorem schmidtPurity_ge_inv_rank {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp_sum : ∑ i : Fin r, p i = 1) :
    1 / (r : ℝ) ≤ schmidtPurity p := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun _ => (1 : ℝ)) p
  have h1 : (∑ _i : Fin r, (1 : ℝ) ^ 2) = (r : ℝ) := by simp
  have h1p : (∑ i : Fin r, (1 : ℝ) * p i) = 1 := by
    simpa only [one_mul] using hp_sum
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsq : (1 : ℝ) ≤ (r : ℝ) * schmidtPurity p := by
    unfold schmidtPurity
    rw [h1, h1p] at hcs
    linarith [hcs]
  exact (div_le_iff₀ hr_pos).mpr (by linarith [hsq])

theorem schmidtPurity_le_max {r : ℕ} {p : Fin r → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin r, p i = 1) {p_max : ℝ} (hmax : ∀ i, p i ≤ p_max) :
    schmidtPurity p ≤ p_max := by
  unfold schmidtPurity
  calc
    ∑ i : Fin r, p i ^ 2
      = ∑ i : Fin r, p i * p i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
    _ ≤ ∑ i : Fin r, p i * p_max := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left (hmax i) (hp0 i)
    _ = (∑ i : Fin r, p i) * p_max := (Finset.sum_mul ..).symm
    _ = p_max := by rw [hp_sum, one_mul]

theorem schmidtPurity_le_one {r : ℕ} {p : Fin r → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin r, p i = 1) :
    schmidtPurity p ≤ 1 := by
  have hle1 : ∀ i : Fin r, p i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
    linarith [h, hp_sum]
  exact schmidtPurity_le_max hp0 hp_sum hle1

/-- Min-entropy lower bound: `S_∞ = -log(p_max) ≤ S_2(p)`. -/
theorem minEntropy_le_renyi2 {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1)
    {p_max : ℝ} (hmax : ∀ i, p i ≤ p_max) :
    -Real.log p_max ≤ renyi2Entropy p := by
  unfold renyi2Entropy
  have hP_pos : 0 < schmidtPurity p := schmidtPurity_pos hr hp
  have hP_le : schmidtPurity p ≤ p_max :=
    schmidtPurity_le_max (fun i => (hp i).le) hp_sum hmax
  exact neg_le_neg (Real.log_le_log hP_pos hP_le)

theorem renyi2_nonneg {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1) :
    0 ≤ renyi2Entropy p := by
  unfold renyi2Entropy
  have hP_pos : 0 < schmidtPurity p := schmidtPurity_pos hr hp
  have hP_le : schmidtPurity p ≤ 1 := schmidtPurity_le_one (fun i => (hp i).le) hp_sum
  have hlog : Real.log (schmidtPurity p) ≤ 0 := Real.log_nonpos hP_pos.le hP_le
  linarith [hlog]

/-- **Rényi–von Neumann Monotonicity:** `S_2(p) ≤ S_1(p)` for any positive finite
probability distribution `p : Fin r → ℝ` (`∑ᵢ pᵢ = 1`). -/
theorem renyi2_le_vonNeumann {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1) :
    renyi2Entropy p ≤ vonNeumannEntropy p := by
  unfold renyi2Entropy vonNeumannEntropy
  set P := schmidtPurity p
  have hP_pos : 0 < P := schmidtPurity_pos hr hp
  have hterm : ∀ i : Fin r,
      p i * (Real.log (p i) - Real.log P) ≤ p i ^ 2 / P - p i := by
    intro i
    have hlog_le : Real.log (p i / P) ≤ p i / P - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hp i) hP_pos)
    rw [Real.log_div (hp i).ne' hP_pos.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (hp i).le
    have hrhs : p i * (p i / P - 1) = p i ^ 2 / P - p i := by ring
    linarith [hmul, hrhs]
  have hsum_le :
      (∑ i : Fin r, p i * (Real.log (p i) - Real.log P)) ≤
        ∑ i : Fin r, (p i ^ 2 / P - p i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hlhs :
      (∑ i : Fin r, p i * (Real.log (p i) - Real.log P)) =
        (∑ i : Fin r, p i * Real.log (p i)) - Real.log P := by
    calc
      (∑ i : Fin r, p i * (Real.log (p i) - Real.log P))
        = ∑ i : Fin r, (p i * Real.log (p i) - p i * Real.log P) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
      _ = (∑ i : Fin r, p i * Real.log (p i)) - (∑ i : Fin r, p i) * Real.log P := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ i : Fin r, p i * Real.log (p i)) - Real.log P := by
          rw [hp_sum, one_mul]
  have hrhs_zero : (∑ i : Fin r, (p i ^ 2 / P - p i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hP_sum : (∑ i : Fin r, p i ^ 2) = P := rfl
    rw [hP_sum, mul_inv_cancel₀ hP_pos.ne', hp_sum, sub_self]
  linarith [hsum_le, hlhs, hrhs_zero]

theorem vonNeumann_nonneg {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1) :
    0 ≤ vonNeumannEntropy p :=
  le_trans (renyi2_nonneg hr hp hp_sum) (renyi2_le_vonNeumann hr hp hp_sum)

/-- **Maximum Entanglement Rank Bound:** `S_1(p) ≤ log r`, capping the von Neumann
entanglement entropy across a bond of Schmidt rank `r`. -/
theorem vonNeumann_le_log_rank {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1) :
    vonNeumannEntropy p ≤ Real.log (r : ℝ) := by
  unfold vonNeumannEntropy
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hterm : ∀ i : Fin r,
      p i * (-Real.log (p i) - Real.log (r : ℝ)) ≤ 1 / (r : ℝ) - p i := by
    intro i
    have harg : 0 < 1 / ((r : ℝ) * p i) := div_pos zero_lt_one (mul_pos hr_pos (hp i))
    have hlog_le : Real.log (1 / ((r : ℝ) * p i)) ≤ 1 / ((r : ℝ) * p i) - 1 :=
      Real.log_le_sub_one_of_pos harg
    have hlog_eq : Real.log (1 / ((r : ℝ) * p i)) = -Real.log (p i) - Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv, Real.log_mul hr_ne (hp i).ne']
      ring
    rw [hlog_eq] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (hp i).le
    have hrhs : p i * (1 / ((r : ℝ) * p i) - 1) = 1 / (r : ℝ) - p i := by
      field_simp [(hp i).ne', hr_ne]
    linarith [hmul, hrhs]
  have hsum_le :
      (∑ i : Fin r, p i * (-Real.log (p i) - Real.log (r : ℝ))) ≤
        ∑ i : Fin r, (1 / (r : ℝ) - p i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hlhs :
      (∑ i : Fin r, p i * (-Real.log (p i) - Real.log (r : ℝ))) =
        (-∑ i : Fin r, p i * Real.log (p i)) - Real.log (r : ℝ) := by
    calc
      (∑ i : Fin r, p i * (-Real.log (p i) - Real.log (r : ℝ)))
        = ∑ i : Fin r, (-(p i * Real.log (p i)) - p i * Real.log (r : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
      _ = (∑ i : Fin r, -(p i * Real.log (p i))) - (∑ i : Fin r, p i) * Real.log (r : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (-∑ i : Fin r, p i * Real.log (p i)) - Real.log (r : ℝ) := by
          rw [Finset.sum_neg_distrib, hp_sum, one_mul]
  have hrhs_zero : (∑ i : Fin r, (1 / (r : ℝ) - p i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hr_ne]
    linarith [hp_sum]
  linarith [hsum_le, hlhs, hrhs_zero]

/-- Exact equality `S_2 = S_1 = log r` on the maximally entangled uniform Schmidt spectrum. -/
theorem uniform_entropies_eq_log_rank {r : ℕ} (hr : 0 < r) :
    let p : Fin r → ℝ := fun _ => 1 / (r : ℝ)
    renyi2Entropy p = Real.log (r : ℝ) ∧ vonNeumannEntropy p = Real.log (r : ℝ) := by
  intro p
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  constructor
  · unfold renyi2Entropy schmidtPurity
    have hP : (∑ _i : Fin r, (1 / (r : ℝ)) ^ 2) = (r : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hr_ne]
    dsimp only [p]
    rw [hP, Real.log_inv, neg_neg]
  · unfold vonNeumannEntropy
    dsimp only [p]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp [hr_ne]

end InfoGeometry.Quantum.SchmidtRenyiEntanglementBridge
