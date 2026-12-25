/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.NuclearDecayInference
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

/-!
# Octupole (E3) lifetime ↔ B(E3) bridge — RDDS conversion

Phase 3, item 7 of the AGATA ⁶⁴Ge plan: convert a measured nuclear lifetime
(as extracted by the Reaction Drift Distance Method, RDDS) into the reduced
octupole strength `B(E3)`.

The E3 radiative partial rate obeys `Γ_E3 = κ · Eγ^(2λ+1) · B(E3)` with multipole
rank `λ = 3`, hence `Γ_E3 = κ · Eγ^7 · B(E3)`. Here `κ` bundles the physical
constants and unit conventions; the `Eγ^7` dependence is the `λ = 3` multipole
phase space. The rate law is a physical model input (a hypothesis), not derived
from finite algebra. All results are finite-dimensional/rational identities.

These mirror `NuclearDecayInference.e2_from_gamma_branch` (which uses `Eγ^5` for
`λ = 2`) with the octupole power `2·3 + 1 = 7`.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearOctupoleLifetime

open InfoGeometry.Physics.NuclearDecayInference

variable {ι : Type*} [Fintype ι]

/-- **RDDS → B(E3)**: from an E3 partial-rate law `rate j = κ · Eγ^7 · B(E3)`,
the reduced octupole strength is recovered from the measured branch and mean
lifetime. Mirror of `e2_from_gamma_branch` with the `λ = 3` phase-space power 7. -/
theorem e3_from_gamma_branch (rates : ι → ℝ) (j : ι) (κ energy B : ℝ)
    (ht : 0 < totalRate rates) (hκ : 0 < κ) (hE : 0 < energy)
    (hRate : rates j = κ * energy ^ 7 * B) :
    B = branchFraction rates j / (meanLifetime rates * κ * energy ^ 7) := by
  have ht0 : totalRate rates ≠ 0 := ne_of_gt ht
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hE0 : energy ^ 7 ≠ 0 := pow_ne_zero 7 (ne_of_gt hE)
  unfold branchFraction meanLifetime
  rw [hRate]
  field_simp [ht0, hκ0, hE0]

/-- **Conversion-inclusive B(E3)**: when the observed branch counts photons AND
conversion electrons, recover the radiative `B(E3)` using its conversion
coefficient `α`. Mirror of `e2_from_conversion_inclusive_branch` with `λ = 3`. -/
theorem e3_from_conversion_inclusive_branch (rates : ι → ℝ) (j : ι)
    (κ energy alpha B : ℝ)
    (ht : 0 < totalRate rates) (hκ : 0 < κ) (hE : 0 < energy) (hα : 0 ≤ alpha)
    (hRate : rates j = (1 + alpha) * (κ * energy ^ 7 * B)) :
    B = branchFraction rates j /
      (meanLifetime rates * (1 + alpha) * κ * energy ^ 7) := by
  have ha : 1 + alpha ≠ 0 := ne_of_gt (by linarith [hα])
  have ht0 : totalRate rates ≠ 0 := ne_of_gt ht
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hE0 : energy ^ 7 ≠ 0 := pow_ne_zero 7 (ne_of_gt hE)
  unfold branchFraction meanLifetime
  rw [hRate]
  field_simp [ha, ht0, hκ0, hE0]

/-- The two total partial rates obtained from photon emission rates by applying
their respective internal-conversion coefficients. Index `0` is the E3 branch;
index `1` is the competing branch. -/
def twoBranchInclusiveRates (photonE3 photonOther alphaE3 alphaOther : ℝ) :
    Fin 2 → ℝ := fun j =>
  if j = 0 then (1 + alphaE3) * photonE3
  else (1 + alphaOther) * photonOther

/-- The total rate of the two-branch model is the sum of the two
conversion-inclusive partial rates. -/
theorem totalRate_twoBranchInclusiveRates (photonE3 photonOther alphaE3 alphaOther : ℝ) :
    totalRate (twoBranchInclusiveRates photonE3 photonOther alphaE3 alphaOther) =
      (1 + alphaE3) * photonE3 + (1 + alphaOther) * photonOther := by
  simp [totalRate, twoBranchInclusiveRates, Fin.sum_univ_succ]

/-- Conditional conversion from a detector-efficiency-corrected photon-rate
ratio of 100:5 to the E3 strength. The model has exactly two decay branches;
`photonOther = 20 * photonE3` encodes the stated gamma-intensity ratio, and
`alphaE3` / `alphaOther` convert photon rates to total partial rates. The E3
rate law remains an explicit physical hypothesis. No numerical conversion
coefficient or rate constant is supplied here. -/
theorem e3_strength_from_two_photon_branch_ratio
    (τ κ energy B photonE3 photonOther alphaE3 alphaOther : ℝ)
    (hτ : 0 < τ) (hκ : 0 < κ) (hE : 0 < energy)
    (hPhoton : 0 < photonE3)
    (hAlphaE3 : 0 ≤ alphaE3) (hAlphaOther : 0 ≤ alphaOther)
    (hRatio : photonOther = 20 * photonE3)
    (hE3Rate : photonE3 = κ * energy ^ 7 * B)
    (hLifetime : τ = meanLifetime
      (twoBranchInclusiveRates photonE3 photonOther alphaE3 alphaOther)) :
    B = 1 / (τ * κ * energy ^ 7 *
      ((1 + alphaE3) + 20 * (1 + alphaOther))) := by
  let conversionFactor := (1 + alphaE3) + 20 * (1 + alphaOther)
  have hConversionFactor : 0 < conversionFactor := by
    dsimp [conversionFactor]
    positivity
  have hTotalRate :
      totalRate (twoBranchInclusiveRates photonE3 photonOther alphaE3 alphaOther) =
        photonE3 * conversionFactor := by
    rw [totalRate_twoBranchInclusiveRates, hRatio]
    dsimp [conversionFactor]
    ring
  have hLifetimeRate : τ = 1 / (photonE3 * conversionFactor) := by
    simpa [meanLifetime, hTotalRate] using hLifetime
  have hTotalNonzero : photonE3 * conversionFactor ≠ 0 :=
    ne_of_gt (mul_pos hPhoton hConversionFactor)
  have hProduct : τ * (photonE3 * conversionFactor) = 1 := by
    rw [hLifetimeRate]
    field_simp [hTotalNonzero]
  rw [hE3Rate] at hProduct
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hκEne : κ * energy ^ 7 ≠ 0 :=
    mul_ne_zero (ne_of_gt hκ) (pow_ne_zero 7 (ne_of_gt hE))
  have hFactorNe : conversionFactor ≠ 0 := ne_of_gt hConversionFactor
  dsimp [conversionFactor] at hProduct ⊢
  field_simp [hτne, hκEne, hFactorNe]
  nlinarith [hProduct]

/-- In the same two-branch model, an upper bound on the E3 strength gives a
lower bound on the mean lifetime. The photon ratio, conversion coefficients,
and E3 rate law are explicit hypotheses; the conclusion is symbolic and does
not supply numerical values for the proposal's estimate `τ ≥ 20 ps`. -/
theorem e3_lifetime_lower_bound_of_strength_upper_bound
    (τ κ energy B photonE3 photonOther alphaE3 alphaOther Bmax : ℝ)
    (hτ : 0 < τ) (hκ : 0 < κ) (hE : 0 < energy)
    (hPhoton : 0 < photonE3)
    (hAlphaE3 : 0 ≤ alphaE3) (hAlphaOther : 0 ≤ alphaOther)
    (hRatio : photonOther = 20 * photonE3)
    (hE3Rate : photonE3 = κ * energy ^ 7 * B)
    (hLifetime : τ = meanLifetime
      (twoBranchInclusiveRates photonE3 photonOther alphaE3 alphaOther))
    (hBmax : 0 < Bmax) (hB : B ≤ Bmax) :
    1 / (Bmax * κ * energy ^ 7 *
      ((1 + alphaE3) + 20 * (1 + alphaOther))) ≤ τ := by
  let conversionFactor := (1 + alphaE3) + 20 * (1 + alphaOther)
  have hConversionFactor : 0 < conversionFactor := by
    dsimp [conversionFactor]
    positivity
  have hStrength := e3_strength_from_two_photon_branch_ratio
    τ κ energy B photonE3 photonOther alphaE3 alphaOther
    hτ hκ hE hPhoton hAlphaE3 hAlphaOther hRatio hE3Rate hLifetime
  rw [hStrength] at hB
  have hLifetimeDenominator : 0 < τ * κ * energy ^ 7 * conversionFactor := by
    positivity
  have hBoundDenominator : 0 < Bmax * κ * energy ^ 7 * conversionFactor := by
    positivity
  have hProduct :
      1 ≤ Bmax * (τ * κ * energy ^ 7 * conversionFactor) :=
    (div_le_iff₀ hLifetimeDenominator).mp hB
  apply (div_le_iff₀ hBoundDenominator).2
  calc
    1 ≤ Bmax * (τ * κ * energy ^ 7 * conversionFactor) := hProduct
    _ = τ * (Bmax * κ * energy ^ 7 * conversionFactor) := by ring

/-- The symbolic lower bound yields `τ ≥ 20` in the chosen time units if the
rate-scale condition `20 * Bmax * κ * E^7 * conversionFactor ≤ 1` is supplied.
This isolates the numerical input needed for the proposal's 20 ps claim; it
does not derive that input from the proposal's rounded values. -/
theorem e3_lifetime_at_least_twenty_of_rate_scale_bound
    (τ κ energy B photonE3 photonOther alphaE3 alphaOther Bmax : ℝ)
    (hτ : 0 < τ) (hκ : 0 < κ) (hE : 0 < energy)
    (hPhoton : 0 < photonE3)
    (hAlphaE3 : 0 ≤ alphaE3) (hAlphaOther : 0 ≤ alphaOther)
    (hRatio : photonOther = 20 * photonE3)
    (hE3Rate : photonE3 = κ * energy ^ 7 * B)
    (hLifetime : τ = meanLifetime
      (twoBranchInclusiveRates photonE3 photonOther alphaE3 alphaOther))
    (hBmax : 0 < Bmax) (hB : B ≤ Bmax)
    (hRateScale :
      20 * (Bmax * κ * energy ^ 7 *
        ((1 + alphaE3) + 20 * (1 + alphaOther))) ≤ 1) :
    20 ≤ τ := by
  have hConversionFactor : 0 < (1 + alphaE3) + 20 * (1 + alphaOther) := by
    positivity
  have hDenominator :
      0 < Bmax * κ * energy ^ 7 *
        ((1 + alphaE3) + 20 * (1 + alphaOther)) := by
    positivity
  have hTwentyLower :
      20 ≤ 1 / (Bmax * κ * energy ^ 7 *
        ((1 + alphaE3) + 20 * (1 + alphaOther))) :=
    (le_div_iff₀ hDenominator).2 hRateScale
  have hLifetimeLower := e3_lifetime_lower_bound_of_strength_upper_bound
    τ κ energy B photonE3 photonOther alphaE3 alphaOther Bmax
    hτ hκ hE hPhoton hAlphaE3 hAlphaOther hRatio hE3Rate hLifetime hBmax hB
  exact le_trans hTwentyLower hLifetimeLower

/-- **Direct RDDS lifetime readout**: the mean lifetime `τ` sets the total rate
`Γ = 1/τ`; for a pure E3 channel the E3 rate law `1/τ = κ · Eγ^7 · B(E3)` gives the
reduced strength `B(E3) = 1 / (τ · κ · Eγ^7)`. -/
theorem e3_strength_from_lifetime (τ κ energy B : ℝ)
    (hτ : 0 < τ) (hκ : 0 < κ) (hE : 0 < energy)
    (hRate : 1 / τ = κ * energy ^ 7 * B) :
    B = 1 / (τ * κ * energy ^ 7) := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hE0 : energy ^ 7 ≠ 0 := pow_ne_zero 7 (ne_of_gt hE)
  have hkE : κ * energy ^ 7 ≠ 0 := mul_ne_zero hκ0 hE0
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ', hkE] at hRate ⊢
  linarith [hRate]

/-- Weisskopf single-particle E3 estimate `B_W(E3) = c · A²`. For `λ = 3` the
mass-number scaling is `A^(2λ/3) = A²`; `c` bundles the constant and units. -/
def weisskopfE3 (c A : ℝ) : ℝ := c * A ^ 2

/-- The Weisskopf E3 estimate is positive for positive `c` and mass number `A`. -/
theorem weisskopfE3_pos (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    0 < weisskopfE3 c A := by
  unfold weisskopfE3
  exact mul_pos hc (sq_pos_of_pos hA)

/-- Collectivity (enhancement) factor of an E3 strength over the Weisskopf unit. -/
def e3Collectivity (B c A : ℝ) : ℝ := B / weisskopfE3 c A

/-- An E3 transition is collective (enhanced over one Weisskopf unit) iff its
reduced strength exceeds `B_W(E3)`. -/
theorem e3_collective_implies_greater (B c A : ℝ) (hW : 0 < weisskopfE3 c A) :
    1 < e3Collectivity B c A → weisskopfE3 c A < B := by
  unfold e3Collectivity
  have hw0 : weisskopfE3 c A ≠ 0 := ne_of_gt hW
  intro h1
  have h2 := mul_lt_mul_of_pos_right h1 hW
  rw [div_mul_cancel₀ _ hw0] at h2
  rw [one_mul] at h2
  exact h2

theorem e3_greater_implies_collective (B c A : ℝ) (hW : 0 < weisskopfE3 c A) :
    weisskopfE3 c A < B → 1 < e3Collectivity B c A := by
  unfold e3Collectivity
  intro h2
  have h3 : 1 < B / weisskopfE3 c A := by
    rw [lt_div_iff₀ hW]
    nlinarith
  exact h3

theorem e3_collective_iff (B c A : ℝ) (hW : 0 < weisskopfE3 c A) :
    1 < e3Collectivity B c A ↔ weisskopfE3 c A < B :=
  ⟨e3_collective_implies_greater B c A hW, e3_greater_implies_collective B c A hW⟩

/-- Recovery of the collectivity factor from a measured strength and Weisskopf unit. -/
theorem e3Collectivity_mul (B c A : ℝ) (hW : weisskopfE3 c A ≠ 0) :
    e3Collectivity B c A * weisskopfE3 c A = B := by
  unfold e3Collectivity
  exact div_mul_cancel₀ B hW

end InfoGeometry.Physics.NuclearOctupoleLifetime

#print axioms InfoGeometry.Physics.NuclearOctupoleLifetime.e3_strength_from_two_photon_branch_ratio
#print axioms InfoGeometry.Physics.NuclearOctupoleLifetime.e3_lifetime_lower_bound_of_strength_upper_bound
#print axioms InfoGeometry.Physics.NuclearOctupoleLifetime.e3_lifetime_at_least_twenty_of_rate_scale_bound
