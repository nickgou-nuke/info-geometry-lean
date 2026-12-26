/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Tensor.ThreeWireCutRanks
import InfoGeometry.Spectral.MatrixCutPrice
import InfoGeometry.Geometry.PlanarMeanWidth
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.ThreeWirePriceSeparation

open InfoGeometry.Tensor.ThreeWireCutRanks
open InfoGeometry.Spectral.MatrixCutPrice
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open OAI.LinearAlgebra.SpectralBooks
open scoped NNReal

/-- 3-site embedding of `ThreeWireCutRanks.pairWire` into `SiteTensor.Raw (Fin 3) ℝ`. -/
def pairWireRaw (d : ℕ) [NeZero d] : SiteTensor.Raw (Fin 3) ℝ where
  Leg := fun _ => Fin d
  finiteLeg := fun _ => inferInstance
  coeff := fun a => pairWire (a 0) (a 1) (a 2)

/-- 3-site embedding of `ThreeWireCutRanks.ghzWire` into `SiteTensor.Raw (Fin 3) ℝ`. -/
def ghzWireRaw (d : ℕ) : SiteTensor.Raw (Fin 3) ℝ where
  Leg := fun _ => Fin d
  finiteLeg := fun _ => inferInstance
  coeff := fun a => ghzWire (a 0) (a 1) (a 2)

/-- Both `pairWire` and `ghzWire` have identical cut ranks `(d, d, d)` across all
three 1-vs-2 cuts of the 3-site triangle. -/
theorem pairWire_and_ghzWire_same_cut_ranks {d : ℕ} [NeZero d] :
    ((firstFlatten (d := d)).rank = d ∧ (secondFlatten (d := d)).rank = d ∧
      (thirdFlatten (d := d)).rank = d) ∧
    (ghzFlatten (d := d)).rank = d :=
  ⟨all_cut_ranks, ghz_rank⟩

/-- Exact crossover inequality in natural numbers: `(q - 1)^2 * 3^3 < q^3` for all `q ≥ 25`. -/
theorem crossover_nat_ineq {q : ℕ} (hq : 25 ≤ q) :
    (q - 1) ^ 2 * 3 ^ 3 < q ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hsub : 25 + m - 1 = 24 + m := by omega
  rw [hsub]
  nlinarith [sq_nonneg m, Nat.zero_le m]

/-- Explicit witness at `q = 32`: `31^2 * 3^3 = 25947 < 32768 = 32^3`. -/
theorem crossover_witness_32 :
    (31 : ℕ) ^ 2 * 3 ^ 3 = 25947 ∧ (32 : ℕ) ^ 3 = 32768 ∧
    (31 : ℕ) ^ 2 * 3 ^ 3 < (32 : ℕ) ^ 3 := by
  norm_num

/-- At `q = 24`, the crossover has not yet occurred: `23^2 * 3^3 = 14283 > 13824 = 24^3`. -/
theorem crossover_sharp_24 : (24 : ℕ) ^ 3 < (23 : ℕ) ^ 2 * 3 ^ 3 := by
  norm_num

/-- Logarithmic price separation on the unit equilateral triangle (`W = 3/2`):
for all `q ≥ 25`, the sum-of-3-wires upper bound `log₂(q - 1) + (3/2) log₂ 3`
falls strictly below the common-label price `(3/2) log₂ q`. -/
theorem crossover_log_price_sep {q : ℕ} (hq : 25 ≤ q) :
    Real.logb 2 ((q - 1 : ℕ) : ℝ) + (3 / 2 : ℝ) * Real.logb 2 3 <
      (3 / 2 : ℝ) * Real.logb 2 (q : ℝ) := by
  have hnat : ((q - 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ 3 < (q : ℝ) ^ 3 := by
    exact_mod_cast crossover_nat_ineq hq
  have hpos_qm1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 0 < q - 1 := by omega
    exact_mod_cast this
  have hpos_q : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hpos_lhs : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ 3 := by positivity
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos_lhs hnat
  have hlog_lhs :
      Real.logb 2 (((q - 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ 3) =
        2 * Real.logb 2 ((q - 1 : ℕ) : ℝ) + 3 * Real.logb 2 3 := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow]
    norm_num
  have hlog_rhs :
      Real.logb 2 ((q : ℝ) ^ 3) = 3 * Real.logb 2 (q : ℝ) := by
    rw [Real.logb_pow]
    norm_num
  rw [hlog_lhs, hlog_rhs] at hlog
  linarith

/-- Scaled `(3, 4, 5)` triangle separation (`W = 6 = 4 * (3/2)`):
the sum-of-3-wires upper bound `4 * log₂(q - 1) + 6 * log₂ 3` falls strictly
below the shared-label price `6 * log₂ q` (`meanWidth {triA, triB, triC} * log₂ q`)
for all `q ≥ 25`. -/
theorem tri345_sum_of_wires_strictly_cheaper {q : ℕ} (hq : 25 ≤ q) :
    4 * Real.logb 2 ((q - 1 : ℕ) : ℝ) + 6 * Real.logb 2 3 <
      sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) q := by
  unfold sharedInfoCost
  rw [tri345_meanWidth_eq_six]
  have h := crossover_log_price_sep hq
  linarith

/-- Unified cut-rank blindness + strict price separation on the `(3, 4, 5)` triangle:
for any `q ≥ 25`, both `pairWire` and `ghzWire` have all three cut ranks equal to `q`,
yet any 3-site price satisfying `price(pairWire) ≤ 4 log₂(q - 1) + 6 log₂ 3` and
`price(ghzWire) = sharedInfoCost {triA, triB, triC} q` strictly separates them. -/
theorem cut_rank_blind_price_separation {q : ℕ} [NeZero q] (hq : 25 ≤ q)
    (pricePair priceGHZ : ℝ)
    (hPair : pricePair ≤ 4 * Real.logb 2 ((q - 1 : ℕ) : ℝ) + 6 * Real.logb 2 3)
    (hGHZ : priceGHZ =
      sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) q) :
    ((firstFlatten (d := q)).rank = q ∧ (secondFlatten (d := q)).rank = q ∧
      (thirdFlatten (d := q)).rank = q) ∧
    (ghzFlatten (d := q)).rank = q ∧
    pricePair < priceGHZ := by
  refine ⟨all_cut_ranks, ghz_rank, ?_⟩
  rw [hGHZ]
  exact lt_of_le_of_lt hPair (tri345_sum_of_wires_strictly_cheaper hq)

end InfoGeometry.Canonical.ThreeWirePriceSeparation
