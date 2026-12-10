/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Finite-dimensional PDHG step conditions and entropy-prox scalar equation

This file records reusable conditional facts for a real Hilbert-space PDHG
model. It does not assert convergence for a nonlinear/state-dependent FMD
Hamiltonian, nor identify an angular-projection quadrature with a bounded
linear operator. The operator norm bound and strong convexity are explicit
hypotheses supplied by a concrete model.
-/

namespace InfoGeometry.Canonical.FMDPDHGStepTheorems

/-- The scalar eigenvalue stationarity equation for the Frobenius-proximal
von Neumann entropy objective. Here `a = τ / β > 0`. -/
def entropyProxEquation (a d ν : ℝ) : Prop :=
  0 < ν ∧ ν + a * (1 + Real.log ν) = d

/-- Strict monotonicity of `ν ↦ ν + a (1 + log ν)` on the positive half-line
makes the entropy-prox eigenvalue unique. This is the kernel-relevant
optimality equation; no analytic Lambert-W implementation is assumed. -/
theorem entropyProxEquation_unique {a d ν₁ ν₂ : ℝ} (ha : 0 < a)
    (h₁ : entropyProxEquation a d ν₁) (h₂ : entropyProxEquation a d ν₂) :
    ν₁ = ν₂ := by
  rcases h₁ with ⟨hν₁, hEq₁⟩
  rcases h₂ with ⟨hν₂, hEq₂⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlog : Real.log ν₁ < Real.log ν₂ :=
      Real.strictMonoOn_log (Set.mem_Ioi.mpr hν₁) (Set.mem_Ioi.mpr hν₂) hlt
    nlinarith [mul_pos ha (sub_pos.mpr hlog)]
  · have hlog : Real.log ν₂ < Real.log ν₁ :=
      Real.strictMonoOn_log (Set.mem_Ioi.mpr hν₂) (Set.mem_Ioi.mpr hν₁) hgt
    nlinarith [mul_pos ha (sub_pos.mpr hlog)]

/-- Stationarity for the stated, uncorrected relative-entropy term
`Tr (ρ (log ρ - log ρ₀))` gives the scalar log update with constant `-1`.
The `+1` in the derivative of `ρ log ρ` and the `+1` from differentiating
`ρ log ρ` in the divergence are both included. -/
theorem relativeEntropyMirror_log_update {β τ h η η₀ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ)
    (hstationary : β * τ * h + τ * (η + 1) +
        β * (η - η₀ + 1) = 0) :
    η = β / (τ + β) * η₀ - τ * β / (τ + β) * h - 1 := by
  have hsum : 0 < τ + β := add_pos hτ hβ
  field_simp [ne_of_gt hsum]
  nlinarith [hstationary]

/-- With the genuine Bregman divergence of `Tr (ρ log ρ)`, whose linear
correction removes the divergence's extra `+1`, the scalar log update has
constant `-τ/(τ+β)`. This distinguishes the two proximal objectives exactly. -/
theorem entropyBregmanMirror_log_update {β τ h η η₀ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ)
    (hstationary : β * τ * h + τ * (η + 1) +
        β * (η - η₀) = 0) :
    η = β / (τ + β) * η₀ - τ * β / (τ + β) * h - τ / (τ + β) := by
  have hsum : 0 < τ + β := add_pos hτ hβ
  field_simp [ne_of_gt hsum]
  nlinarith [hstationary]

/-- The strict step-size condition controls the constraint contribution on
every nonzero primal direction.  This is the vectorwise estimate needed in
the quadratic PDHG energy bound; it uses the norm of the actual constraint map
and does not replace it by a count of constraints. -/
theorem pdhg_constraint_quadratic_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ‖K‖ ^ 2 < 1)
    {x : E} (hx : x ≠ 0) :
    τ * σ * ‖K x‖ ^ 2 < ‖x‖ ^ 2 := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hKx : ‖K x‖ ≤ ‖K‖ * ‖x‖ := K.le_opNorm x
  have hprod : 0 < τ * σ := mul_pos hτ hσ
  calc
    τ * σ * ‖K x‖ ^ 2 ≤ τ * σ * (‖K‖ * ‖x‖) ^ 2 := by
      gcongr
    _ < ‖x‖ ^ 2 := by
      have hscaled := mul_lt_mul_of_pos_right hstep (sq_pos_of_pos hxnorm)
      nlinarith [hscaled, hprod]

end InfoGeometry.Canonical.FMDPDHGStepTheorems
