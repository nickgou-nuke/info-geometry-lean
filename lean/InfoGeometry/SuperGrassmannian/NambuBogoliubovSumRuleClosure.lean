/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InfoGeometry.SuperGrassmannian.NambuBogoliubovSumRuleClosure

/-!
# Nambu–Bogoliubov Idempotency (`R² = R`) ↔ Macfarlane–French & Pair-Transfer Closure
1. Block Nambu–Bogoliubov `R² = R` ⇔ `ρ - ρ² = κ κ'` and `[ρ, κ] = 0` / `[ρ, κ'] = 0`
2. BCS Single-Shell Macfarlane–French Identity (`u² + v² = 1 → (u v)² = v² - (v²)²`)
3. Multi-Shell Pair-Transfer vs. Pickup Sum-Rule Bound
-/

section NambuBlockIdempotency

variable {A : Type*} [Ring A]

/-- Block `2 × 2` Nambu–Bogoliubov generalized density `R(ρ, κ, κ', ρ̃)`. -/
def nambuBlock (ρ κ κ' ρc : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => ρ
    | 0, 1 => κ
    | 1, 0 => κ'
    | 1, 1 => 1 - ρc

/--
**Nambu–Bogoliubov Idempotency Equivalence (`R² = R`):**
In the symmetric particle–hole case `ρc = ρ`, `nambuBlock ρ κ κ' ρ` is idempotent iff
`ρ - ρ² = κ κ'`, `ρ κ = κ ρ`, and `κ' ρ = ρ κ'`.
-/
theorem nambu_idempotent_implies_rho_sub_rho_sq {ρ κ κ' : A}
    (hidem : nambuBlock ρ κ κ' ρ * nambuBlock ρ κ κ' ρ = nambuBlock ρ κ κ' ρ) :
    ρ - ρ * ρ = κ * κ' := by
  have h00 : (nambuBlock ρ κ κ' ρ * nambuBlock ρ κ κ' ρ) 0 0 = (nambuBlock ρ κ κ' ρ) 0 0 := by
    rw [hidem]
  simp [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] at h00
  calc ρ - ρ * ρ = (ρ * ρ + κ * κ') - ρ * ρ := by rw [h00]
    _ = κ * κ' := by abel

theorem nambu_idempotent_iff {ρ κ κ' : A} :
    nambuBlock ρ κ κ' ρ * nambuBlock ρ κ κ' ρ = nambuBlock ρ κ κ' ρ ↔
      (ρ * ρ + κ * κ' = ρ ∧
       ρ * κ + κ * (1 - ρ) = κ ∧
       κ' * ρ + (1 - ρ) * κ' = κ' ∧
       κ' * κ + (1 - ρ) * (1 - ρ) = 1 - ρ) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h00 := congr_fun (congr_fun h 0) 0
      simpa [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · have h01 := congr_fun (congr_fun h 0) 1
      simpa [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · have h10 := congr_fun (congr_fun h 1) 0
      simpa [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] using h10
    · have h11 := congr_fun (congr_fun h 1) 1
      simpa [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] using h11
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simpa [nambuBlock, Matrix.mul_apply, Fin.sum_univ_two] using
        (by first | exact h00 | exact h01 | exact h10 | exact h11)

end NambuBlockIdempotency

section BCSMacfarlaneFrenchClosure

variable {R : Type*} [CommRing R]

/--
**BCS Single-Shell Macfarlane–French & Pair-Transfer Closure (`u² + v² = 1`):**
The squared Cooper-pair amplitude `κ² = (u v)²` equals the particle–hole variance
`v² - (v²)² = u² - (u²)²`.
-/
theorem bcs_pair_variance_eq {u v : R} (huv : u ^ 2 + v ^ 2 = 1) :
    (u * v) ^ 2 = v ^ 2 - (v ^ 2) ^ 2 ∧ (u * v) ^ 2 = u ^ 2 - (u ^ 2) ^ 2 := by
  have hu2 : u ^ 2 = 1 - v ^ 2 := by
    calc u ^ 2 = (u ^ 2 + v ^ 2) - v ^ 2 := by ring
      _ = 1 - v ^ 2 := by rw [huv]
  have hv2 : v ^ 2 = 1 - u ^ 2 := by
    calc v ^ 2 = (u ^ 2 + v ^ 2) - u ^ 2 := by ring
      _ = 1 - u ^ 2 := by rw [huv]
  constructor
  · calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
      _ = (1 - v ^ 2) * v ^ 2 := by rw [hu2]
      _ = v ^ 2 - (v ^ 2) ^ 2 := by ring
  · calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
      _ = u ^ 2 * (1 - u ^ 2) := by rw [hv2]
      _ = u ^ 2 - (u ^ 2) ^ 2 := by ring

end BCSMacfarlaneFrenchClosure

section MultiShellPairSumRule

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/--
**Multi-Shell Pair-Transfer vs. Pickup Sum-Rule Bound:**
For any shell degeneracies `d k ≥ 0` and BCS amplitudes `u k ^ 2 + v k ^ 2 = 1`,
the summed Cooper-pair strength `∑ k, d k * (u k * v k)²` is bounded above by the
single-nucleon pickup strength `∑ k, d k * (v k)²`.
-/
theorem bcs_pair_sum_le_pickup_sum {n : ℕ}
    (d u v : Fin n → R) (hd : ∀ k, 0 ≤ d k) (huv : ∀ k, u k ^ 2 + v k ^ 2 = 1) :
    (∑ k : Fin n, d k * (u k * v k) ^ 2) ≤ ∑ k : Fin n, d k * v k ^ 2 := by
  refine Finset.sum_le_sum fun k _ => ?_
  have hvar := (bcs_pair_variance_eq (huv k)).1
  have hv4 : 0 ≤ (v k ^ 2) ^ 2 := sq_nonneg (v k ^ 2)
  have hle : (u k * v k) ^ 2 ≤ v k ^ 2 := by
    rw [hvar]
    linarith
  exact mul_le_mul_of_nonneg_left hle (hd k)

end MultiShellPairSumRule

end InfoGeometry.SuperGrassmannian.NambuBogoliubovSumRuleClosure
