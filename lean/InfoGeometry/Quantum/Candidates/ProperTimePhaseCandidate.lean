/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

namespace InfoGeometry.Quantum.ProperTimePhaseCandidate

noncomputable section

def clockPhase (mass hbar properTime : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((mass * properTime / hbar : ℝ) : ℂ))

def relativePhase (mass hbar properTime₁ properTime₂ : ℝ) : ℂ :=
  clockPhase mass hbar properTime₁ * clockPhase mass hbar (-properTime₂)

def superposedClockAmplitude (α β : ℂ) (mass hbar properTime₁ properTime₂ : ℝ) : ℂ :=
  α * clockPhase mass hbar properTime₁ + β * clockPhase mass hbar properTime₂

theorem superposedClockAmplitude_eq_of_equal_properTimes
    (α β : ℂ) (mass hbar properTime₁ properTime₂ : ℝ)
    (h : properTime₁ = properTime₂) :
    superposedClockAmplitude α β mass hbar properTime₁ properTime₂ =
      (α + β) * clockPhase mass hbar properTime₂ := by
  rw [superposedClockAmplitude, h]
  ring

theorem relativePhase_eq_phase_of_time_difference
    (mass hbar properTime₁ properTime₂ : ℝ) :
    relativePhase mass hbar properTime₁ properTime₂ =
      Complex.exp (-Complex.I * ((mass * (properTime₁ - properTime₂) / hbar : ℝ) : ℂ)) := by
  rw [relativePhase, clockPhase, clockPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem clockPhase_eq_of_properTime_eq
    (mass hbar properTime₁ properTime₂ : ℝ)
    (h : properTime₁ = properTime₂) :
    clockPhase mass hbar properTime₁ = clockPhase mass hbar properTime₂ := by
  rw [h]

theorem relativePhase_eq_one_of_equal_properTimes
    (mass hbar properTime₁ properTime₂ : ℝ)
    (h : properTime₁ = properTime₂) :
    relativePhase mass hbar properTime₁ properTime₂ = 1 := by
  rw [relativePhase_eq_phase_of_time_difference, h, sub_self, mul_zero, zero_div,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]

end

end InfoGeometry.Quantum.ProperTimePhaseCandidate
