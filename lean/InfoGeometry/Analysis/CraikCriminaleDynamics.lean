/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Ring

/-!
# Real Craik–Criminale wavevector and amplitude dynamics

The carrier is a real Hilbert space, and the background velocity gradient is
an arbitrary continuous linear endomorphism. The pressure coefficient is
defined explicitly. Its cancellation gives a genuine derivative-zero theorem
for the amplitude/wavevector pairing and hence preservation on convex time
domains. The transverse amplitude energy identity is also proved.

The equations are the local Craik–Criminale system in Section 1 of
https://terrytao.wordpress.com/2026/11/23/finite-time-singularity-formation-for-the-three-dimensional-euler-equations/.

These results are conditional on supplied differentiable ODE trajectories.
They do not construct those trajectories or a spatial Euler solution, and
they do not establish finite-time singularity formation.
-/

noncomputable section

namespace InfoGeometry.Analysis.CraikCriminale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The real pressure correction coefficient, used away from the zero wavevector. -/
def pressureCoefficient (D : E →L[ℝ] E) (k a : E) : ℝ :=
  2 * inner ℝ k (D a) / ‖k‖ ^ 2

/-- The transported covector equation, represented by the real Hilbert adjoint. -/
def wavevectorRHS (D : E →L[ℝ] E) (k : E) : E :=
  -D.adjoint k

/-- The amplitude equation including its pressure correction. -/
def amplitudeRHS (D : E →L[ℝ] E) (k a : E) : E :=
  -D a + pressureCoefficient D k a • k

omit [CompleteSpace E] in
theorem pressureCoefficient_mul_norm_sq (D : E →L[ℝ] E) (k a : E)
    (hk : k ≠ 0) :
    pressureCoefficient D k a * ‖k‖ ^ 2 = 2 * inner ℝ k (D a) := by
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mpr hk).ne')

/-- The pressure coefficient cancels both contributions to the pairing derivative.
No transverse initial condition is needed for this cancellation. -/
theorem pairing_rhs_eq_zero (D : E →L[ℝ] E) (k a : E) (hk : k ≠ 0) :
    inner ℝ a (wavevectorRHS D k) + inner ℝ (amplitudeRHS D k a) k = 0 := by
  simp only [wavevectorRHS, amplitudeRHS, inner_neg_right, inner_add_left,
    inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    D.adjoint_inner_right]
  rw [pressureCoefficient_mul_norm_sq D k a hk]
  rw [real_inner_comm k (D a)]
  ring

/-- Along supplied Craik–Criminale trajectories, the actual pairing derivative is zero. -/
theorem hasDerivAt_pairing_zero
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {t : ℝ}
    (hk : k t ≠ 0)
    (ha : HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (hkd : HasDerivAt k (wavevectorRHS (D t) (k t)) t) :
    HasDerivAt (fun r => inner ℝ (a r) (k r)) 0 t := by
  simpa only [pairing_rhs_eq_zero (D t) (k t) (a t) hk] using ha.inner ℝ hkd

/-- The pairing is constant on every convex time domain of such trajectories.
In particular this applies to any interval on which the displayed derivatives hold. -/
theorem pairing_eq_on_convex
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hk : ∀ t ∈ s, k t ≠ 0)
    (ha : ∀ t ∈ s, HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (hkd : ∀ t ∈ s, HasDerivAt k (wavevectorRHS (D t) (k t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    inner ℝ (a t) (k t) = inner ℝ (a t₀) (k t₀) := by
  have hfd : ∀ r ∈ s, HasFDerivWithinAt
      (fun q => inner ℝ (a q) (k q)) (0 : ℝ →L[ℝ] ℝ) s r := by
    intro r hr
    simpa using
      (hasDerivAt_pairing_zero (hk r hr) (ha r hr) (hkd r hr)).hasFDerivAt.hasFDerivWithinAt
  have hbound := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := (0 : ℝ)) hfd (fun _ _ => by simp) hs ht₀ ht
  have hzero : ‖inner ℝ (a t) (k t) - inner ℝ (a t₀) (k t₀)‖ = 0 := by
    apply le_antisymm
    · simpa using hbound
    · exact norm_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- An initially transverse wave stays transverse wherever the ODE hypotheses hold. -/
theorem pairing_zero_on_convex
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hk : ∀ t ∈ s, k t ≠ 0)
    (ha : ∀ t ∈ s, HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (hkd : ∀ t ∈ s, HasDerivAt k (wavevectorRHS (D t) (k t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (horth : inner ℝ (a t₀) (k t₀) = 0) :
    inner ℝ (a t) (k t) = 0 := by
  rw [pairing_eq_on_convex hs hk ha hkd ht₀ ht, horth]

omit [CompleteSpace E] in
/-- For a transverse amplitude the pressure correction does no work. -/
theorem inner_amplitudeRHS_of_orthogonal
    (D : E →L[ℝ] E) (k a : E) (horth : inner ℝ a k = 0) :
    inner ℝ a (amplitudeRHS D k a) = -inner ℝ a (D a) := by
  simp only [amplitudeRHS, inner_add_right, inner_neg_right,
    real_inner_smul_right, horth, mul_zero, add_zero]

omit [CompleteSpace E] in
/-- Exact squared-amplitude derivative for a transverse wave. -/
theorem hasDerivAt_amplitude_norm_sq
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {t : ℝ}
    (ha : HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (horth : inner ℝ (a t) (k t) = 0) :
    HasDerivAt (fun r => ‖a r‖ ^ 2) (-2 * inner ℝ (a t) (D t (a t))) t := by
  have hc := inner_amplitudeRHS_of_orthogonal (D t) (k t) (a t) horth
  simpa only [hc, mul_neg, neg_mul] using ha.norm_sq

/-- The native symmetric part retains the complete real quadratic form. -/
theorem inner_selfAdjointPart (D : E →L[ℝ] E) (a : E) :
    inner ℝ a ((selfAdjointPart ℝ D : E →L[ℝ] E) a) = inner ℝ a (D a) := by
  rw [selfAdjointPart_apply_coe]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.star_eq_adjoint, real_inner_smul_right, inner_add_right,
    D.adjoint_inner_right, real_inner_comm (D a) a, invOf_eq_inv]
  ring

/-- The native antisymmetric part contributes zero to the real quadratic form. -/
theorem inner_skewAdjointPart (D : E →L[ℝ] E) (a : E) :
    inner ℝ a ((skewAdjointPart ℝ D : E →L[ℝ] E) a) = 0 := by
  rw [skewAdjointPart_apply_coe]
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.star_eq_adjoint, real_inner_smul_right, inner_sub_right,
    D.adjoint_inner_right, real_inner_comm (D a) a, sub_self, mul_zero]

/-- Transverse amplitude growth depends exactly on the native symmetric strain. -/
theorem hasDerivAt_amplitude_norm_sq_selfAdjointPart
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {t : ℝ}
    (ha : HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (horth : inner ℝ (a t) (k t) = 0) :
    HasDerivAt (fun r => ‖a r‖ ^ 2)
      (-2 * inner ℝ (a t) ((selfAdjointPart ℝ (D t) : E →L[ℝ] E) (a t))) t := by
  simpa only [inner_selfAdjointPart] using hasDerivAt_amplitude_norm_sq ha horth

/-- Covector transport cancels affine particle transport in the actual phase derivative.
No nonzero-wavevector assumption is needed for this linear transport identity. -/
theorem hasDerivAt_phase_zero
    {D : ℝ → E →L[ℝ] E} {k x : ℝ → E} {t : ℝ}
    (hk : HasDerivAt k (wavevectorRHS (D t) (k t)) t)
    (hx : HasDerivAt x (D t (x t)) t) :
    HasDerivAt (fun r => inner ℝ (k r) (x r)) 0 t := by
  simpa only [wavevectorRHS, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    add_neg_cancel] using hk.inner ℝ hx

end InfoGeometry.Analysis.CraikCriminale
