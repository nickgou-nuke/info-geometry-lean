/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Nuclear T-Duality Audit: Rotor–Vibrator `I` vs. `β` Scaling & Universal `T`-Duality Obstruction

Critical mathematical audit of Manifestation 2 (Audit Item 2):
1. **Corrected Energy Functional & Equipartition**:
   - `rotorVibratorEnergy hbar I kappaJ C beta = ħ² I(I+1) / (2 κ_J β²) + ½ C β²` (where `J(β) = κ_J β²`,
     e.g. irrotational `κ_J = 3 B₂`).
   - Proves the AM–GM lower bound `rotorVibrator_amgm_bound`, exact minimum & equipartition
     `rotorVibrator_eq_min`, and levelwise inversion `rotorVibrator_levelwise_inversion`
     (`E(I, β_min(I)² / β) = E(I, β)` at fixed `I > 0`).
2. **Obstruction to Universal String-Like `T`-Duality**:
   - `rotorVibrator_no_universal_t_duality`: NO universal scale `β₀ > 0` can satisfy
     `E(I, β₀² / β) = E(I, β)` for all `β > 0` simultaneously at two distinct spins `0 ≤ I₁ < I₂`
     (explicitly instantiated for `I₁ = 2, I₂ = 4`), because the rotational coefficient depends on `I`
     while the stiffness `C` does not.
3. **Centrifugal Singularity Near `β = 0`**:
   - `rotorVibrator_centrifugal_unbounded_near_zero`: for any `I > 0`, `E(I, β) → +∞` as `β → 0⁺`,
     contrasting with the finite spherical vibrator `I = 2` phonon energy.
-/

namespace InfoGeometry.Nuclear.NuclearRotorVibratorTDualityAudit

/-- Rotor–vibrator energy `E(I, β) = ħ² I(I + 1) / (2 κ_J β²) + ½ C β²`. -/
noncomputable def rotorVibratorEnergy (hbar I kappaJ C beta : ℝ) : ℝ :=
  hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta ^ 2) + (1 / 2 : ℝ) * C * beta ^ 2

/-- Level-dependent equilibrium deformation `β_min(I) = (ħ² I(I + 1) / (κ_J C))^{1/4}`. -/
noncomputable def rotorVibratorBetaMin (hbar I kappaJ C : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C)))

/-- Minimum energy at fixed spin `I`: `E_min(I) = ħ √((C / κ_J) I(I + 1))`. -/
noncomputable def rotorVibratorEnergyMin (hbar I kappaJ C : ℝ) : ℝ :=
  hbar * Real.sqrt ((C / kappaJ) * (I * (I + 1)))

private lemma rotorVibratorBetaMin_pos {hbar I kappaJ C : ℝ}
    (hhbar : 0 < hbar) (hI : 0 < I) (hkappa : 0 < kappaJ) (hC : 0 < C) :
    0 < rotorVibratorBetaMin hbar I kappaJ C := by
  unfold rotorVibratorBetaMin
  refine Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ?_)
  exact div_pos (mul_pos (mul_pos (pow_pos hhbar 2) hI) (by linarith)) (mul_pos hkappa hC)

private lemma rotorVibratorBetaMin_pow_four {hbar I kappaJ C : ℝ}
    (hhbar : 0 ≤ hbar) (hI : 0 ≤ I) (hkappa : 0 < kappaJ) (hC : 0 < C) :
    (rotorVibratorBetaMin hbar I kappaJ C) ^ 4 = hbar ^ 2 * I * (I + 1) / (kappaJ * C) := by
  unfold rotorVibratorBetaMin
  have hnonneg : 0 ≤ hbar ^ 2 * I * (I + 1) / (kappaJ * C) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hhbar 2) hI) (by linarith))
      (mul_nonneg hkappa.le hC.le)
  have hsq1 : (Real.sqrt (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C)))) ^ 2 =
      Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsq2 : (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C))) ^ 2 =
      hbar ^ 2 * I * (I + 1) / (kappaJ * C) :=
    Real.sq_sqrt hnonneg
  calc
    (Real.sqrt (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C)))) ^ 4
        = ((Real.sqrt (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C)))) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (hbar ^ 2 * I * (I + 1) / (kappaJ * C))) ^ 2 := by rw [hsq1]
    _ = hbar ^ 2 * I * (I + 1) / (kappaJ * C) := hsq2

private lemma rotorVibratorEnergyMin_eq_C_mul_betaMin_sq {hbar I kappaJ C : ℝ}
    (hhbar : 0 < hbar) (hI : 0 < I) (hkappa : 0 < kappaJ) (hC : 0 < C) :
    rotorVibratorEnergyMin hbar I kappaJ C = C * (rotorVibratorBetaMin hbar I kappaJ C) ^ 2 := by
  have hβ4 := rotorVibratorBetaMin_pow_four hhbar.le hI.le hkappa hC
  have hsq : (C * (rotorVibratorBetaMin hbar I kappaJ C) ^ 2) ^ 2 =
      hbar ^ 2 * ((C / kappaJ) * (I * (I + 1))) := by
    calc
      (C * (rotorVibratorBetaMin hbar I kappaJ C) ^ 2) ^ 2
          = C ^ 2 * (rotorVibratorBetaMin hbar I kappaJ C) ^ 4 := by ring
      _ = C ^ 2 * (hbar ^ 2 * I * (I + 1) / (kappaJ * C)) := by rw [hβ4]
      _ = hbar ^ 2 * ((C / kappaJ) * (I * (I + 1))) := by
            field_simp [hkappa.ne', hC.ne']
  have hLHS : 0 ≤ C * (rotorVibratorBetaMin hbar I kappaJ C) ^ 2 := by positivity
  have hE : rotorVibratorEnergyMin hbar I kappaJ C =
      Real.sqrt (hbar ^ 2 * ((C / kappaJ) * (I * (I + 1)))) := by
    unfold rotorVibratorEnergyMin
    conv_rhs => rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hhbar.le]
  rw [hE, ← hsq, Real.sqrt_sq hLHS]

/-- Global AM–GM lower bound `E_min(I) ≤ E(I, β)` for all `β ≠ 0`. -/
theorem rotorVibrator_amgm_bound (hbar I kappaJ C beta : ℝ)
    (hhbar : 0 ≤ hbar) (hI : 0 ≤ I) (hkappa : 0 < kappaJ) (hC : 0 < C) (hbeta : beta ≠ 0) :
    rotorVibratorEnergyMin hbar I kappaJ C ≤ rotorVibratorEnergy hbar I kappaJ C beta := by
  set rot : ℝ := hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta ^ 2)
  set pot : ℝ := (1 / 2 : ℝ) * C * beta ^ 2
  have hrot : 0 ≤ rot :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hhbar 2) hI) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) hkappa.le) (sq_nonneg beta))
  have hpot : 0 ≤ pot := mul_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg beta)
  have ham : 2 * (Real.sqrt rot * Real.sqrt pot) ≤ rot + pot := by
    have hsq : 0 ≤ (Real.sqrt rot - Real.sqrt pot) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt rot - Real.sqrt pot) ^ 2 =
        (Real.sqrt rot) ^ 2 + (Real.sqrt pot) ^ 2 - 2 * (Real.sqrt rot * Real.sqrt pot) := by
      ring
    rw [Real.sq_sqrt hrot, Real.sq_sqrt hpot] at hexp
    linarith
  have hprod : 2 * (Real.sqrt rot * Real.sqrt pot) = rotorVibratorEnergyMin hbar I kappaJ C := by
    have h4 : 4 * (rot * pot) = hbar ^ 2 * ((C / kappaJ) * (I * (I + 1))) := by
      dsimp [rot, pot]
      field_simp [hkappa.ne', hbeta]
      ring
    calc
      2 * (Real.sqrt rot * Real.sqrt pot)
          = Real.sqrt 4 * Real.sqrt (rot * pot) := by
            rw [← Real.sqrt_mul hrot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * (rot * pot)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (hbar ^ 2 * ((C / kappaJ) * (I * (I + 1)))) := by rw [h4]
      _ = rotorVibratorEnergyMin hbar I kappaJ C := by
            unfold rotorVibratorEnergyMin
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hhbar]
  calc
    rotorVibratorEnergyMin hbar I kappaJ C = 2 * (Real.sqrt rot * Real.sqrt pot) := hprod.symm
    _ ≤ rot + pot := ham
    _ = rotorVibratorEnergy hbar I kappaJ C beta := rfl

/-- At `β_min(I)`, `E(I, β_min(I)) = E_min(I)` and exact AM–GM equipartition holds:
`E_rot = E_pot = ½ E_min(I)`. -/
theorem rotorVibrator_eq_min (hbar I kappaJ C : ℝ)
    (hhbar : 0 < hbar) (hI : 0 < I) (hkappa : 0 < kappaJ) (hC : 0 < C) :
    let b := rotorVibratorBetaMin hbar I kappaJ C
    rotorVibratorEnergy hbar I kappaJ C b = rotorVibratorEnergyMin hbar I kappaJ C ∧
      hbar ^ 2 * I * (I + 1) / (2 * kappaJ * b ^ 2) = (1 / 2 : ℝ) * C * b ^ 2 ∧
      (1 / 2 : ℝ) * C * b ^ 2 = (1 / 2 : ℝ) * rotorVibratorEnergyMin hbar I kappaJ C := by
  intro b
  have hb_pos : 0 < b := rotorVibratorBetaMin_pos hhbar hI hkappa hC
  have hb4 : b ^ 4 = hbar ^ 2 * I * (I + 1) / (kappaJ * C) :=
    rotorVibratorBetaMin_pow_four hhbar.le hI.le hkappa hC
  have hE : rotorVibratorEnergyMin hbar I kappaJ C = C * b ^ 2 :=
    rotorVibratorEnergyMin_eq_C_mul_betaMin_sq hhbar hI hkappa hC
  have hrot_eq : hbar ^ 2 * I * (I + 1) / (2 * kappaJ * b ^ 2) = (1 / 2 : ℝ) * C * b ^ 2 := by
    have hnum : hbar ^ 2 * I * (I + 1) = kappaJ * C * b ^ 4 := by
      rw [hb4]
      field_simp [hkappa.ne', hC.ne']
    rw [hnum]
    field_simp [hkappa.ne', hb_pos.ne']
  refine ⟨?_, hrot_eq, ?_⟩
  · unfold rotorVibratorEnergy
    rw [hrot_eq, hE]
    ring
  · rw [hE]
    ring

/-- **Levelwise Inversion Theorem**: at fixed spin `I > 0`, `E(I, β_min(I)² / β) = E(I, β)`
for all `β > 0`. -/
theorem rotorVibrator_levelwise_inversion (hbar I kappaJ C beta : ℝ)
    (hhbar : 0 < hbar) (hI : 0 < I) (hkappa : 0 < kappaJ) (hC : 0 < C) (hbeta : 0 < beta) :
    let b := rotorVibratorBetaMin hbar I kappaJ C
    rotorVibratorEnergy hbar I kappaJ C (b ^ 2 / beta) =
      rotorVibratorEnergy hbar I kappaJ C beta := by
  intro b
  have hb_pos : 0 < b := rotorVibratorBetaMin_pos hhbar hI hkappa hC
  have hb4 : b ^ 4 = hbar ^ 2 * I * (I + 1) / (kappaJ * C) :=
    rotorVibratorBetaMin_pow_four hhbar.le hI.le hkappa hC
  have hnum : hbar ^ 2 * I * (I + 1) = kappaJ * C * b ^ 4 := by
    rw [hb4]
    field_simp [hkappa.ne', hC.ne']
  unfold rotorVibratorEnergy
  rw [hnum]
  field_simp [hkappa.ne', hb_pos.ne', hbeta.ne']
  ring

/-- **Obstruction to Universal String-Like `T`-Duality**:
no universal scale `β₀ > 0` can satisfy `E(I, β₀² / β) = E(I, β)` for all `β > 0`
simultaneously at two distinct spins `0 ≤ I₁ < I₂`. -/
theorem rotorVibrator_no_universal_t_duality (hbar kappaJ C I₁ I₂ : ℝ)
    (hhbar : 0 < hbar) (hkappa : 0 < kappaJ)
    (hI₁ : 0 ≤ I₁) (hI₁₂ : I₁ < I₂) :
    ¬ ∃ beta0 : ℝ, 0 < beta0 ∧ ∀ beta : ℝ, 0 < beta →
      rotorVibratorEnergy hbar I₁ kappaJ C (beta0 ^ 2 / beta) =
        rotorVibratorEnergy hbar I₁ kappaJ C beta ∧
      rotorVibratorEnergy hbar I₂ kappaJ C (beta0 ^ 2 / beta) =
        rotorVibratorEnergy hbar I₂ kappaJ C beta := by
  rintro ⟨beta0, hbeta0, huniv⟩
  have h2beta : 0 < 2 * beta0 := by linarith
  obtain ⟨hE1, hE2⟩ := huniv (2 * beta0) h2beta
  have hinv_eq : ∀ I : ℝ,
      rotorVibratorEnergy hbar I kappaJ C (beta0 ^ 2 / (2 * beta0)) =
        rotorVibratorEnergy hbar I kappaJ C (2 * beta0) →
      hbar ^ 2 * I * (I + 1) / (2 * kappaJ) = (1 / 2 : ℝ) * C * beta0 ^ 4 := by
    intro I hEq
    unfold rotorVibratorEnergy at hEq
    have hsimp : beta0 ^ 2 / (2 * beta0) = beta0 / 2 := by
      field_simp [hbeta0.ne']
    rw [hsimp] at hEq
    have h15 :
        (15 / 4 : ℝ) * (hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta0 ^ 2)) =
          (15 / 4 : ℝ) * ((1 / 2 : ℝ) * C * beta0 ^ 2) := by
      have hdiff :
          hbar ^ 2 * I * (I + 1) / (2 * kappaJ * (beta0 / 2) ^ 2) -
              hbar ^ 2 * I * (I + 1) / (2 * kappaJ * (2 * beta0) ^ 2) =
            (1 / 2 : ℝ) * C * (2 * beta0) ^ 2 - (1 / 2 : ℝ) * C * (beta0 / 2) ^ 2 := by
        linarith
      have hL :
          hbar ^ 2 * I * (I + 1) / (2 * kappaJ * (beta0 / 2) ^ 2) -
              hbar ^ 2 * I * (I + 1) / (2 * kappaJ * (2 * beta0) ^ 2) =
            (15 / 4 : ℝ) * (hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta0 ^ 2)) := by
        field_simp [hkappa.ne', hbeta0.ne']
        ring
      have hR :
          (1 / 2 : ℝ) * C * (2 * beta0) ^ 2 - (1 / 2 : ℝ) * C * (beta0 / 2) ^ 2 =
            (15 / 4 : ℝ) * ((1 / 2 : ℝ) * C * beta0 ^ 2) := by
        ring
      rw [← hL, ← hR]
      exact hdiff
    have hbal :
        hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta0 ^ 2) = (1 / 2 : ℝ) * C * beta0 ^ 2 := by
      linarith
    calc
      hbar ^ 2 * I * (I + 1) / (2 * kappaJ)
          = (hbar ^ 2 * I * (I + 1) / (2 * kappaJ * beta0 ^ 2)) * beta0 ^ 2 := by
              field_simp [hkappa.ne', hbeta0.ne']
      _ = ((1 / 2 : ℝ) * C * beta0 ^ 2) * beta0 ^ 2 := by rw [hbal]
      _ = (1 / 2 : ℝ) * C * beta0 ^ 4 := by ring
  have h1 := hinv_eq I₁ hE1
  have h2 := hinv_eq I₂ hE2
  have hA : hbar ^ 2 * I₁ * (I₁ + 1) / (2 * kappaJ) = hbar ^ 2 * I₂ * (I₂ + 1) / (2 * kappaJ) :=
    h1.trans h2.symm
  have hII : I₁ * (I₁ + 1) = I₂ * (I₂ + 1) := by
    have hscaled := congrArg (· * (2 * kappaJ)) hA
    field_simp [hkappa.ne', hhbar.ne'] at hscaled
    exact hscaled
  have hstrict : I₁ * (I₁ + 1) < I₂ * (I₂ + 1) := by nlinarith [hI₁, hI₁₂]
  linarith

/-- Concrete yrast spin pair `I ∈ {2, 4}` obstruction to universal `T`-duality. -/
theorem rotorVibrator_no_universal_t_duality_two_four (hbar kappaJ C : ℝ)
    (hhbar : 0 < hbar) (hkappa : 0 < kappaJ) :
    ¬ ∃ beta0 : ℝ, 0 < beta0 ∧ ∀ beta : ℝ, 0 < beta →
      rotorVibratorEnergy hbar 2 kappaJ C (beta0 ^ 2 / beta) =
        rotorVibratorEnergy hbar 2 kappaJ C beta ∧
      rotorVibratorEnergy hbar 4 kappaJ C (beta0 ^ 2 / beta) =
        rotorVibratorEnergy hbar 4 kappaJ C beta :=
  rotorVibrator_no_universal_t_duality hbar kappaJ C 2 4 hhbar hkappa
    (by norm_num) (by norm_num)

/-- **Centrifugal Singularity Near `β = 0⁺`**: for any `I > 0`, `E(I, β)` is unbounded above
as `β → 0⁺` (unlike a spherical vibrator whose lowest `I = 2` phonon energy is finite). -/
theorem rotorVibrator_centrifugal_unbounded_near_zero (hbar I kappaJ C : ℝ)
    (hhbar : 0 < hbar) (hI : 0 < I) (hkappa : 0 < kappaJ) (hC : 0 ≤ C) :
    ∀ M : ℝ, ∃ beta : ℝ, 0 < beta ∧ M < rotorVibratorEnergy hbar I kappaJ C beta := by
  intro M
  let A : ℝ := hbar ^ 2 * I * (I + 1) / (2 * kappaJ)
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos (mul_pos (pow_pos hhbar 2) hI) (by linarith))
      (mul_pos (by norm_num) hkappa)
  let target : ℝ := max M 0 + 1
  have htarget : 0 < target := by
    dsimp [target]
    linarith [le_max_right M 0]
  let beta : ℝ := Real.sqrt (A / target)
  have hbeta_pos : 0 < beta := Real.sqrt_pos.mpr (div_pos hA htarget)
  have hbeta_sq : beta ^ 2 = A / target := Real.sq_sqrt (div_pos hA htarget).le
  refine ⟨beta, hbeta_pos, ?_⟩
  have hrot : A / beta ^ 2 = target := by
    rw [hbeta_sq]
    field_simp [htarget.ne']
  have hpot : 0 ≤ (1 / 2 : ℝ) * C * beta ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg beta)
  have hM_lt : M < target := by
    dsimp [target]
    linarith [le_max_left M 0]
  calc
    M < target := hM_lt
    _ = A / beta ^ 2 := hrot.symm
    _ ≤ A / beta ^ 2 + (1 / 2 : ℝ) * C * beta ^ 2 := by linarith
    _ = rotorVibratorEnergy hbar I kappaJ C beta := by
          unfold rotorVibratorEnergy A
          ring

end InfoGeometry.Nuclear.NuclearRotorVibratorTDualityAudit
