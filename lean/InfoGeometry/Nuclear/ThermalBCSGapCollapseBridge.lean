/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.ThermalBCSGapCollapseBridge

/-!
# Finite-Temperature BCS Gap Kernel & Mottelson–Valatin Thermal Collapse Bounds

Formalizes the finite-temperature BCS/FT-QRPA gap equation monotonicity laws
supporting the Mottelson–Valatin pairing collapse (e.g., in $^{120}\mathrm{Sn}$ across
$T_c \approx 0.7\text{--}0.8\text{ MeV}$):

1. **`ThermalBCSKernel`**:
   - Quasiparticle spectrum $E_k(\Delta) = \sqrt{(\varepsilon_k - \mu)^2 + \Delta^2}$,
   - Fermi–Dirac occupation $f(\beta, E) = (e^{\beta E} + 1)^{-1}$ and thermal blocking factor
     $\tanh(\beta E / 2) = \frac{e^{\beta E} - 1}{e^{\beta E} + 1} = 1 - 2 f(\beta, E)$,
   - Strict $(0, 1)$ bounds and strict monotonicity in inverse temperature $\beta = 1/T$,
   - Strict majorization of the finite-$T$ BCS gap-equation kernel
     $K_{\mathrm{BCS}}(\beta, \Delta) = \sum_k \frac{\tanh(\beta E_k / 2)}{2 E_k}$ below its
     $T = 0$ limit and strict monotonicity in $\beta$ (hence strict suppression as $T$ rises).
-/

section ThermalBCSKernel

/-- Quasiparticle energy `E_k(Δ) = √((ε - μ)² + Δ²)`. -/
noncomputable def quasiparticleEnergy (ε μ Δ : ℝ) : ℝ :=
  Real.sqrt ((ε - μ) ^ 2 + Δ ^ 2)

/-- Fermi–Dirac occupation `f(β, E) = 1 / (exp(β * E) + 1)` at inverse temperature `β = 1 / T`. -/
noncomputable def fermiDiracOcc (β E : ℝ) : ℝ :=
  1 / (Real.exp (β * E) + 1)

/-- Thermal BCS blocking factor `tanh(β E / 2) = (exp(β E) - 1) / (exp(β E) + 1)`. -/
noncomputable def thermalBlockingFactor (β E : ℝ) : ℝ :=
  (Real.exp (β * E) - 1) / (Real.exp (β * E) + 1)

/-- Exact identity relating `tanh(β E / 2)` to the Fermi–Dirac thermal factor `1 - 2 f(β, E)`. -/
theorem thermalBlockingFactor_eq_one_sub_two_occ (β E : ℝ) :
    thermalBlockingFactor β E = 1 - 2 * fermiDiracOcc β E := by
  have hden : Real.exp (β * E) + 1 ≠ 0 := (by positivity : 0 < Real.exp (β * E) + 1).ne'
  unfold thermalBlockingFactor fermiDiracOcc
  field_simp [hden]
  ring

/-- For positive `β` and `E`, the thermal blocking factor lies strictly in `(0, 1)`. -/
theorem thermalBlockingFactor_bounds {β E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    0 < thermalBlockingFactor β E ∧ thermalBlockingFactor β E < 1 := by
  have hexp_gt : 1 < Real.exp (β * E) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos hβ hE)
  have hden : 0 < Real.exp (β * E) + 1 := by linarith
  unfold thermalBlockingFactor
  constructor
  · exact div_pos (sub_pos.mpr hexp_gt) hden
  · have hdiff : 1 - (Real.exp (β * E) - 1) / (Real.exp (β * E) + 1) =
        2 / (Real.exp (β * E) + 1) := by
      field_simp [hden.ne']
      ring
    have hpos : 0 < 1 - (Real.exp (β * E) - 1) / (Real.exp (β * E) + 1) := by
      rw [hdiff]
      exact div_pos (by norm_num) hden
    linarith

/-- Lowering temperature (increasing `β₁ < β₂`) strictly increases `thermalBlockingFactor β E`. -/
theorem thermalBlockingFactor_strictMono_beta {E β₁ β₂ : ℝ} (hE : 0 < E) (hβ : β₁ < β₂) :
    thermalBlockingFactor β₁ E < thermalBlockingFactor β₂ E := by
  have hexp_lt : Real.exp (β₁ * E) < Real.exp (β₂ * E) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hβ hE)
  have hd₁ : 0 < Real.exp (β₁ * E) + 1 := by positivity
  have hd₂ : 0 < Real.exp (β₂ * E) + 1 := by positivity
  unfold thermalBlockingFactor
  have hdiff :
      (Real.exp (β₂ * E) - 1) / (Real.exp (β₂ * E) + 1) -
          (Real.exp (β₁ * E) - 1) / (Real.exp (β₁ * E) + 1) =
        2 * (Real.exp (β₂ * E) - Real.exp (β₁ * E)) /
          ((Real.exp (β₁ * E) + 1) * (Real.exp (β₂ * E) + 1)) := by
    field_simp [hd₁.ne', hd₂.ne']
    ring
  have hpos : 0 < (Real.exp (β₂ * E) - 1) / (Real.exp (β₂ * E) + 1) -
      (Real.exp (β₁ * E) - 1) / (Real.exp (β₁ * E) + 1) := by
    rw [hdiff]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hexp_lt)) (mul_pos hd₁ hd₂)
  linarith

/-- A strictly positive pairing gap `Δ > 0` guarantees strictly positive quasiparticle energy. -/
theorem quasiparticleEnergy_pos_of_gap_pos {ε μ Δ : ℝ} (hΔ : 0 < Δ) :
    0 < quasiparticleEnergy ε μ Δ := by
  have hsq : 0 < (ε - μ) ^ 2 + Δ ^ 2 := by
    have h1 : 0 ≤ (ε - μ) ^ 2 := sq_nonneg (ε - μ)
    have h2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    linarith
  unfold quasiparticleEnergy
  exact Real.sqrt_pos.mpr hsq

/-- Quasiparticle energy increases strictly with nonnegative pairing gap `Δ`. -/
theorem quasiparticleEnergy_strictMono_gap {ε μ Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ < Δ₂) :
    quasiparticleEnergy ε μ Δ₁ < quasiparticleEnergy ε μ Δ₂ := by
  have hnonneg : 0 ≤ (ε - μ) ^ 2 + Δ₁ ^ 2 := by positivity
  have hsq : Δ₁ ^ 2 < Δ₂ ^ 2 := by nlinarith [hΔ₁, hΔ]
  have hlt : (ε - μ) ^ 2 + Δ₁ ^ 2 < (ε - μ) ^ 2 + Δ₂ ^ 2 := by linarith
  unfold quasiparticleEnergy
  exact Real.sqrt_lt_sqrt hnonneg hlt

/-- Finite-temperature BCS gap-equation kernel `∑ k, tanh(β E_k / 2) / (2 E_k)`. -/
noncomputable def bcsGapKernel {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (μ Δ β : ℝ) : ℝ :=
  ∑ k ∈ s, thermalBlockingFactor β (quasiparticleEnergy (ε k) μ Δ) /
    (2 * quasiparticleEnergy (ε k) μ Δ)

/-- Zero-temperature (`T = 0`, `β → +∞`) BCS gap-equation kernel `∑ k, 1 / (2 E_k)`. -/
noncomputable def zeroTempBcsGapKernel {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (μ Δ : ℝ) : ℝ :=
  ∑ k ∈ s, 1 / (2 * quasiparticleEnergy (ε k) μ Δ)

/--
For any non-empty single-particle spectrum with `Δ > 0` and finite temperature (`β > 0`),
thermal quasiparticle occupations strictly suppress the BCS gap kernel below its `T = 0` value.
-/
theorem bcsGapKernel_lt_zeroTemp {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ) {μ Δ β : ℝ}
    (hΔ : 0 < Δ) (hβ : 0 < β) :
    bcsGapKernel s ε μ Δ β < zeroTempBcsGapKernel s ε μ Δ := by
  unfold bcsGapKernel zeroTempBcsGapKernel
  refine Finset.sum_lt_sum_of_nonempty hs fun k _ => ?_
  have hE : 0 < quasiparticleEnergy (ε k) μ Δ := quasiparticleEnergy_pos_of_gap_pos hΔ
  have hnum : thermalBlockingFactor β (quasiparticleEnergy (ε k) μ Δ) < 1 :=
    (thermalBlockingFactor_bounds hβ hE).2
  exact div_lt_div_of_pos_right hnum (by linarith)

/--
Increasing temperature (decreasing `β`) strictly weakens the BCS pairing kernel `bcsGapKernel`,
driving the Mottelson–Valatin transition above `T_c`.
-/
theorem bcsGapKernel_strictMono_beta {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ) {μ Δ β₁ β₂ : ℝ}
    (hΔ : 0 < Δ) (hβ : β₁ < β₂) :
    bcsGapKernel s ε μ Δ β₁ < bcsGapKernel s ε μ Δ β₂ := by
  unfold bcsGapKernel
  refine Finset.sum_lt_sum_of_nonempty hs fun k _ => ?_
  have hE : 0 < quasiparticleEnergy (ε k) μ Δ := quasiparticleEnergy_pos_of_gap_pos hΔ
  exact div_lt_div_of_pos_right (thermalBlockingFactor_strictMono_beta hE hβ) (by linarith)

end ThermalBCSKernel

end InfoGeometry.Nuclear.ThermalBCSGapCollapseBridge
