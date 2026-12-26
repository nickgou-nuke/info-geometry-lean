/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Gaussian reduction of the oscillator equation

Dimensionless units ℏ = m = ω = 1. The identities concern classical
pointwise derivatives. They do not specify an operator domain in L².
-/
noncomputable section

namespace InfoGeometry.Quantum.OscillatorGaugeReduction

def gaussian (x : ℝ) : ℝ := Real.exp (-(x^2) / 2)

def gauged (f : ℝ → ℝ) (x : ℝ) : ℝ := gaussian x * f x

def oscillator (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (deriv u) x) / 2 + x^2 * u x / 2

theorem gaussian_deriv (x : ℝ) : HasDerivAt gaussian (-x * gaussian x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp
  convert h using 1
  · funext y
    unfold gaussian
    congr 1
  · unfold gaussian
    dsimp at *
    ring

theorem gauged_deriv {f f₁ : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f₁ x) x) (x : ℝ) :
    HasDerivAt (gauged f) (gaussian x * (f₁ x - x * f x)) x := by
  have h := (gaussian_deriv x).mul (hf x)
  convert h using 1
  · rfl
  · ring

theorem gauged_second_deriv {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (x : ℝ) : deriv (deriv (gauged f)) x =
      gaussian x * (f₂ x - 2*x*f₁ x + (x^2 - 1)*f x) := by
  have hd : deriv (gauged f) = fun x => gaussian x * (f₁ x - x * f x) :=
    funext fun y => (gauged_deriv hf y).deriv
  rw [hd]
  have h := (gaussian_deriv x).mul
    ((hf₁ x).sub ((hasDerivAt_id x).mul (hf x)))
  have h' : HasDerivAt (fun x => gaussian x * (f₁ x - x * f x))
      (gaussian x * (f₂ x - 2*x*f₁ x + (x^2 - 1)*f x)) x := by
    convert h using 1
    · funext y
      dsimp
    · dsimp
      ring
  exact h'.deriv

theorem oscillator_gauged {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (x : ℝ) : oscillator (gauged f) x =
      gaussian x * (f x - f₂ x + 2*x*f₁ x) / 2 := by
  unfold oscillator
  rw [gauged_second_deriv hf hf₁]
  unfold gauged
  ring

theorem ground_reduction {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (he : ∀ x, f₂ x = 2*x*f₁ x) (x : ℝ) :
    oscillator (gauged f) x = gauged f x / 2 := by
  rw [oscillator_gauged hf hf₁, he]
  unfold gauged
  ring

theorem exponential_slope (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x^2)) (2*x*Real.exp (x^2)) x := by
  have h := ((hasDerivAt_id x).pow 2).exp
  convert h using 1 <;> dsimp at * <;> ring

theorem ground_gaussian (x : ℝ) : oscillator gaussian x = gaussian x / 2 := by
  have hf : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x :=
    fun x => hasDerivAt_const x 1
  have hf₁ : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x :=
    fun x => hasDerivAt_const x 0
  have h := ground_reduction hf hf₁ (fun x => by ring) x
  have he : gauged (fun _ : ℝ => 1) = gaussian := by
    funext y
    simp [gauged]
  simpa only [he] using h

/-- The nonconstant reduction-of-order solution, given a primitive of exp(x²). -/
theorem primitive_ground {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (Real.exp (x^2)) x) (x : ℝ) :
    oscillator (gauged f) x = gauged f x / 2 := by
  exact ground_reduction hf exponential_slope (fun x => rfl) x

/-- A primitive with the stated derivative cannot give a multiple of the
ordinary Gaussian. This does not assert square integrability. -/
theorem primitive_not_gaussian_multiple {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (Real.exp (x^2)) x) (c : ℝ) :
    gauged f ≠ fun x => c * gaussian x := by
  intro he
  have hc : f = fun _ => c := by
    funext x
    have hx := congrFun he x
    change gaussian x * f x = c * gaussian x at hx
    have hp : 0 < gaussian x := Real.exp_pos _
    nlinarith
  have h := (hf 0).unique (hc ▸ hasDerivAt_const (0 : ℝ) c)
  norm_num at h

/-- The inhomogeneous equation giving the generalized ground-state chain. -/
theorem generalized_ground {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (he : ∀ x, g₂ x - 2*x*g₁ x = -2 * f x) (x : ℝ) :
    oscillator (gauged g) x = gauged g x / 2 + gauged f x := by
  rw [oscillator_gauged hg hg₁]
  unfold gauged
  have h := he x
  linear_combination -(gaussian x / 2) * h

end InfoGeometry.Quantum.OscillatorGaugeReduction
