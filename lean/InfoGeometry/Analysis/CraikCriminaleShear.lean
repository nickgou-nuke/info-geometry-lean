/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.RankOneTrace
import InfoGeometry.Analysis.CraikCriminaleDynamics
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.NoncommRing

/-!
# Transverse Craik–Criminale shears on a real Hilbert space

The wave gradient is the native rank-one operator `a ⊗ k`. Transversality
makes its square and its finite-dimensional trace vanish. Its native
self-adjoint and skew-adjoint parts anticommute, with opposite squares.
The operator rate retains both ordered products with the background `D`;
their cancellation is the local Riccati compatibility used by affine Euler
waves.

The final spatial statements concern the actual Fréchet derivative of
`x ↦ F ⟪k,x⟫ • a`, rather than a separately supplied Jacobian.
No localized torus wave, boundary-value solver or singular Euler solution
is constructed in this module. See `docs/CRAIK_CRIMINALE_REAL_BRIDGE.md`.
-/

noncomputable section

namespace InfoGeometry.Analysis.CraikCriminale

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- A transverse rank-one shear is square-zero, in the full operator algebra. -/
theorem rankOne_mul_self_eq_zero (a k : E) (horth : inner ℝ k a = 0) :
    rankOne ℝ a k * rankOne ℝ a k = 0 := by
  simpa only [ContinuousLinearMap.mul_def, horth, zero_smul] using
    InfoGeometry.Analysis.rankOne_comp_rankOne a k

/-- Transversality is the finite-dimensional zero-divergence condition. -/
theorem trace_rankOne_eq_zero [FiniteDimensional ℝ E]
    (a k : E) (horth : inner ℝ k a = 0) :
    LinearMap.trace ℝ E (rankOne ℝ a k).toLinearMap = 0 := by
  rw [InfoGeometry.Analysis.trace_rankOne_eq_inner, horth]

/-- The strain is the native real self-adjoint projection of the shear. -/
theorem selfAdjointPart_rankOne (a k : E) :
    (selfAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) =
      (1 / 2 : ℝ) • (rankOne ℝ a k + rankOne ℝ k a) := by
  simp only [selfAdjointPart_apply_coe, invOf_eq_inv, one_div,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- The rotation is the native real skew-adjoint projection of the shear. -/
theorem skewAdjointPart_rankOne (a k : E) :
    (skewAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) =
      (1 / 2 : ℝ) • (rankOne ℝ a k - rankOne ℝ k a) := by
  simp only [skewAdjointPart_apply_coe, invOf_eq_inv, one_div,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- The two parts anticommute; they are not assumed to commute. -/
theorem rankOne_parts_anticommute (a k : E) (horth : inner ℝ k a = 0) :
    (selfAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) *
        (skewAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) +
      (skewAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) *
        (selfAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) = 0 := by
  have hrev : inner ℝ a k = 0 := by rw [real_inner_comm, horth]
  simp only [selfAdjointPart_rankOne, skewAdjointPart_rankOne,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
    rankOne_mul_self_eq_zero a k horth, rankOne_mul_self_eq_zero k a hrev]
  module

/-- The strain and rotation squares cancel exactly for a transverse wave. -/
theorem rankOne_parts_squares_add_eq_zero (a k : E) (horth : inner ℝ k a = 0) :
    (selfAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) ^ 2 +
      (skewAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) ^ 2 = 0 := by
  have hrev : inner ℝ a k = 0 := by rw [real_inner_comm, horth]
  simp only [pow_two, selfAdjointPart_rankOne, skewAdjointPart_rankOne,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
    rankOne_mul_self_eq_zero a k horth, rankOne_mul_self_eq_zero k a hrev]
  module

/-- The positive strain square is supported on the amplitude/wavevector plane. -/
theorem selfAdjointPart_rankOne_sq (a k : E) (horth : inner ℝ k a = 0) :
    (selfAdjointPart ℝ (rankOne ℝ a k) : E →L[ℝ] E) ^ 2 =
      (1 / 4 : ℝ) •
        (‖k‖ ^ 2 • rankOne ℝ a a + ‖a‖ ^ 2 • rankOne ℝ k k) := by
  have hrev : inner ℝ a k = 0 := by rw [real_inner_comm, horth]
  have h₁ : rankOne ℝ a k * rankOne ℝ k a = ‖k‖ ^ 2 • rankOne ℝ a a := by
    simpa only [ContinuousLinearMap.mul_def, real_inner_self_eq_norm_sq] using
      InnerProductSpace.rankOne_comp_rankOne (𝕜 := ℝ) a k k a
  have h₂ : rankOne ℝ k a * rankOne ℝ a k = ‖a‖ ^ 2 • rankOne ℝ k k := by
    simpa only [ContinuousLinearMap.mul_def, real_inner_self_eq_norm_sq] using
      InnerProductSpace.rankOne_comp_rankOne (𝕜 := ℝ) k a a k
  simp only [pow_two, selfAdjointPart_rankOne, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, rankOne_mul_self_eq_zero a k horth,
    rankOne_mul_self_eq_zero k a hrev, h₁, h₂]
  module

omit [CompleteSpace E] in
/-- The actual derivative of a rank-one operator-valued curve. -/
theorem hasDerivAt_rankOne {a k : ℝ → E} {a' k' : E} {t : ℝ}
    (ha : HasDerivAt a a' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun r => rankOne ℝ (a r) (k r))
      (rankOne ℝ a' (k t) + rankOne ℝ (a t) k') t := by
  let R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
  have hb : IsBoundedBilinearMap ℝ (fun p : E × E => rankOne ℝ p.1 p.2) :=
    R.isBoundedBilinearMap
  have h := (hb.hasFDerivAt (a t, k t)).comp_hasDerivAt t (ha.prodMk hk)
  simpa only [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using h

/-- The wave rank-one rate has two ordered background terms and one pressure term. -/
theorem rankOne_rate (D : E →L[ℝ] E) (k a : E) :
    rankOne ℝ (amplitudeRHS D k a) k + rankOne ℝ a (wavevectorRHS D k) =
      -(D * rankOne ℝ a k) - rankOne ℝ a k * D +
        pressureCoefficient D k a • rankOne ℝ k k := by
  ext x
  simp only [amplitudeRHS, wavevectorRHS, add_apply,
    sub_apply, neg_apply,
    smul_apply, mul_apply_eq_comp,
    rankOne_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    map_smul, smul_add, smul_neg, neg_smul, smul_smul]
  module

/-- The operator-valued shear curve satisfies the noncommutative rate equation. -/
theorem hasDerivAt_rankOne_craikCriminale
    {D : ℝ → E →L[ℝ] E} {k a : ℝ → E} {t : ℝ}
    (ha : HasDerivAt a (amplitudeRHS (D t) (k t) (a t)) t)
    (hk : HasDerivAt k (wavevectorRHS (D t) (k t)) t) :
    HasDerivAt (fun r => rankOne ℝ (a r) (k r))
      (-(D t * rankOne ℝ (a t) (k t)) - rankOne ℝ (a t) (k t) * D t +
        pressureCoefficient (D t) (k t) (a t) • rankOne ℝ (k t) (k t)) t := by
  simpa only [rankOne_rate] using hasDerivAt_rankOne ha hk

/-- Adding a transverse wave cancels both noncommutative cross terms in the
Riccati acceleration. The only extra term is a self-adjoint rank-one pressure. -/
theorem riccati_rankOne_add (D D' : E →L[ℝ] E) (k a : E)
    (horth : inner ℝ k a = 0) :
    D' + (rankOne ℝ (amplitudeRHS D k a) k + rankOne ℝ a (wavevectorRHS D k)) +
        (D + rankOne ℝ a k) ^ 2 =
      D' + D ^ 2 + pressureCoefficient D k a • rankOne ℝ k k := by
  rw [rankOne_rate]
  simp only [pow_two, add_mul, mul_add, rankOne_mul_self_eq_zero a k horth]
  noncomm_ring

/-- The real pressure correction is self-adjoint. -/
theorem isSelfAdjoint_pressure_rankOne (D : E →L[ℝ] E) (k a : E) :
    IsSelfAdjoint (pressureCoefficient D k a • rankOne ℝ k k) := by
  simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]

/-- The affine Euler self-adjoint acceleration condition is preserved at the
operator level. This is a local compatibility identity, not a PDE existence theorem. -/
theorem isSelfAdjoint_riccati_rankOne_add (D D' : E →L[ℝ] E) (k a : E)
    (horth : inner ℝ k a = 0) (hD : IsSelfAdjoint (D' + D ^ 2)) :
    IsSelfAdjoint
      (D' + (rankOne ℝ (amplitudeRHS D k a) k + rankOne ℝ a (wavevectorRHS D k)) +
        (D + rankOne ℝ a k) ^ 2) := by
  rw [riccati_rankOne_add D D' k a horth]
  exact hD.add (isSelfAdjoint_pressure_rankOne D k a)

omit [CompleteSpace E] in
/-- The derivative of a real-profile plane wave is its rank-one shear. -/
theorem hasFDerivAt_profile_wave (F : ℝ → ℝ) (a k x : E) (F' : ℝ)
    (hF : HasDerivAt F F' (inner ℝ k x)) :
    HasFDerivAt (fun y => F (inner ℝ k y) • a)
      (F' • rankOne ℝ a k) x := by
  have h := (hF.comp_hasFDerivAt x (innerSL ℝ k).hasFDerivAt).smul_const a
  have hmap : (F' • innerSL ℝ k).smulRight a = F' • rankOne ℝ a k := by
    ext y
    simp [rankOne_apply, smul_smul]
  simpa only [hmap, Function.comp_apply] using h

omit [CompleteSpace E] in
/-- A transverse profile wave has zero self-advection using its actual derivative. -/
theorem profile_wave_self_advection_eq_zero (F : ℝ → ℝ) (a k x : E) (F' : ℝ)
    (hF : HasDerivAt F F' (inner ℝ k x)) (horth : inner ℝ k a = 0) :
    fderiv ℝ (fun y => F (inner ℝ k y) • a) x (F (inner ℝ k x) • a) = 0 := by
  rw [(hasFDerivAt_profile_wave F a k x F' hF).fderiv]
  simp [rankOne_apply, horth]

/-- A transverse profile wave has zero divergence, read as the native derivative trace. -/
theorem trace_fderiv_profile_wave_eq_zero [FiniteDimensional ℝ E]
    (F : ℝ → ℝ) (a k x : E) (F' : ℝ)
    (hF : HasDerivAt F F' (inner ℝ k x)) (horth : inner ℝ k a = 0) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => F (inner ℝ k y) • a) x).toLinearMap = 0 := by
  rw [(hasFDerivAt_profile_wave F a k x F' hF).fderiv]
  simp [trace_rankOne_eq_zero a k horth]

end InfoGeometry.Analysis.CraikCriminale
