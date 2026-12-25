/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# C⋆-Algebraic Spectral Order, Peirce Decomposition, Positive Functionals, and Tomita Bridge

This module develops the foundational operator-algebraic toolkit over unital C⋆-algebras
(`CStarAlgebra A` with spectral order `[PartialOrder A] [StarOrderedRing A]`) and bridges it to
`RieffelVanDaeleSpectralTomitaBridge`:

1. **C⋆-Identity, Nonnegativity, & Conjugation Order**:
   - `0 ≤ star a * a`, `0 ≤ a * star a`, `‖star a * a‖ = ‖a‖ ^ 2`,
     `star a * a ≤ algebraMap ℝ A (‖a‖ ^ 2)`, `a ≤ algebraMap ℝ A ‖a‖` for `0 ≤ a`, and
     `star a * b * a ≤ ‖b‖ • (star a * a)` for self-adjoint `b`.
2. **`cfc` Spectral Positivity, Order, Inverse, & Tomita Resolvent Bounds**:
   - `cfc` positivity/monotonicity from spectral inequalities, `cfc (fun r => r⁻¹) a` inverse and
     upper norm bound under strict spectral lower bound `algebraMap ℝ A c ≤ a`, and exact
     C⋆-order bounds on `resolventFromB`, `coreA`, `cfcResolventR`, and `cfcBoundedOpB`.
3. **Orthogonal Projections & 4-Corner Peirce Decomposition**:
   - Equivalence `IsIdempotentElem p ∧ IsSelfAdjoint p → IsStarProjection p ∧ 0 ≤ p ∧ p ≤ 1 ∧ ‖p‖ ≤ 1`,
     4-corner Peirce decomposition `a = p a p + p a (1 - p) + (1 - p) a p + (1 - p) a (1 - p)`,
     corner orthogonality, diagonal positivity/domination, and corner norm bounds.
4. **Positive Linear Maps & Continuous Positive Functionals**:
   - Cauchy–Schwarz (`‖f (star x * y)‖ ≤ √‖f (star x * x)‖ * √‖f (star y * y)‖`), reality on
     self-adjoint elements (`(f x).im = 0`), and sharp state norm bound `‖f x‖ ≤ (f 1).re * ‖x‖`.
5. **Non-Commutative `Matrix (Fin 2) (Fin 2) ℂ` Projection Witness (`T16`)**:
   - Explicit Hermitian idempotents `projE00` and `projHadamard` in `Matrix (Fin 2) (Fin 2) ℂ`
     with `projE00 * projHadamard ≠ projHadamard * projE00`.
-/

noncomputable section

namespace InfoGeometry.Analysis.CStarSpectralBridge

open scoped ComplexOrder CStarAlgebra
open InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge

/-! ## Section 1: C⋆-Algebraic Nonnegativity, Norm Identity, & Conjugation Order -/

section CStarBasicOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem cstar_star_mul_nonneg (a : A) : 0 ≤ star a * a :=
  star_mul_self_nonneg a

theorem cstar_mul_star_nonneg (a : A) : 0 ≤ a * star a :=
  mul_star_self_nonneg a

theorem cstar_norm_star_mul_self (a : A) : ‖star a * a‖ = ‖a‖ ^ 2 := by
  rw [CStarRing.norm_star_mul_self, sq]

theorem cstar_norm_self_mul_star (a : A) : ‖a * star a‖ = ‖a‖ ^ 2 := by
  rw [CStarRing.norm_self_mul_star, sq]

theorem cstar_nonneg_le_algebraMap_norm {a : A} (ha : 0 ≤ a) :
    a ≤ algebraMap ℝ A ‖a‖ :=
  ha.isSelfAdjoint.le_algebraMap_norm_self

theorem cstar_star_mul_le_norm_sq (a : A) :
    star a * a ≤ algebraMap ℝ A (‖a‖ ^ 2) :=
  CStarAlgebra.star_mul_le_algebraMap_norm_sq a

theorem cstar_mul_star_le_norm_sq (a : A) :
    a * star a ≤ algebraMap ℝ A (‖a‖ ^ 2) :=
  CStarAlgebra.mul_star_le_algebraMap_norm_sq a

theorem cstar_conjugate_le_norm_smul (a : A) {b : A} (hb : IsSelfAdjoint b) :
    star a * b * a ≤ ‖b‖ • (star a * a) :=
  CStarAlgebra.star_left_conjugate_le_norm_smul a b hb

theorem cstar_norm_le_of_nonneg_of_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖a‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le hab ha

end CStarBasicOrder

/-! ## Section 2: `cfc` Spectral Positivity, Order, Inverse, & Tomita Resolvent Bounds -/

section CFCSpectralOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem cfc_nonneg_of_spectrum_nonneg {a : A} (ha : IsSelfAdjoint a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ a)) (hpos : ∀ r ∈ spectrum ℝ a, 0 ≤ f r) :
    0 ≤ cfc f a :=
  (cfc_nonneg_iff f a hf ha).mpr hpos

theorem cfc_le_cfc_of_spectrum_le {a : A} (ha : IsSelfAdjoint a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ a)) (hg : ContinuousOn g (spectrum ℝ a))
    (hle : ∀ r ∈ spectrum ℝ a, f r ≤ g r) :
    cfc f a ≤ cfc g a :=
  (cfc_le_iff f g a hf hg ha).mpr hle

/-- If `a : A` is bounded below by a positive scalar `c • 1 ≤ a` (`c > 0`), then `cfc r⁻¹ a` is
a nonnegative two-sided inverse of `a` bounded above by `c⁻¹ • 1`. -/
theorem cfc_inv_properties_of_pos_bound {a : A} (ha : IsSelfAdjoint a) {c : ℝ} (hc : 0 < c)
    (hca : algebraMap ℝ A c ≤ a) :
    0 ≤ cfc (fun r : ℝ => r⁻¹) a ∧
      a * cfc (fun r : ℝ => r⁻¹) a = 1 ∧
      cfc (fun r : ℝ => r⁻¹) a * a = 1 ∧
      cfc (fun r : ℝ => r⁻¹) a ≤ algebraMap ℝ A c⁻¹ := by
  have hspec : ∀ r ∈ spectrum ℝ a, c ≤ r :=
    (algebraMap_le_iff_le_spectrum ha).mp hca
  have hne : ∀ r ∈ spectrum ℝ a, r ≠ 0 := fun r hr => ne_of_gt (lt_of_lt_of_le hc (hspec r hr))
  have hCInv : ContinuousOn (fun r : ℝ => r⁻¹) (spectrum ℝ a) :=
    continuousOn_inv₀.mono fun r hr => hne r hr
  have hCId : ContinuousOn (fun r : ℝ => r) (spectrum ℝ a) := continuous_id.continuousOn
  have hnonneg : 0 ≤ cfc (fun r : ℝ => r⁻¹) a := by
    refine cfc_nonneg fun r hr => ?_
    exact inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hc (hspec r hr)))
  have hmulR : a * cfc (fun r : ℝ => r⁻¹) a = 1 := by
    calc
      a * cfc (fun r : ℝ => r⁻¹) a
          = cfc (fun r : ℝ => r) a * cfc (fun r : ℝ => r⁻¹) a := by rw [cfc_id' ℝ a]
      _ = cfc (fun r : ℝ => r * r⁻¹) a := (cfc_mul _ _ a hCId hCInv).symm
      _ = cfc (fun _ : ℝ => (1 : ℝ)) a := cfc_congr fun r hr => mul_inv_cancel₀ (hne r hr)
      _ = 1 := cfc_const_one ℝ a
  have hmulL : cfc (fun r : ℝ => r⁻¹) a * a = 1 := by
    calc
      cfc (fun r : ℝ => r⁻¹) a * a
          = cfc (fun r : ℝ => r⁻¹) a * cfc (fun r : ℝ => r) a := by rw [cfc_id' ℝ a]
      _ = cfc (fun r : ℝ => r⁻¹ * r) a := (cfc_mul _ _ a hCInv hCId).symm
      _ = cfc (fun _ : ℝ => (1 : ℝ)) a := cfc_congr fun r hr => inv_mul_cancel₀ (hne r hr)
      _ = 1 := cfc_const_one ℝ a
  have hle : cfc (fun r : ℝ => r⁻¹) a ≤ algebraMap ℝ A c⁻¹ := by
    rw [← cfc_const c⁻¹ a ha]
    refine (cfc_le_iff _ _ a hCInv continuousOn_const ha).mpr fun r hr => ?_
    exact (inv_le_inv₀ (lt_of_lt_of_le hc (hspec r hr)) hc).mpr (hspec r hr)
  exact ⟨hnonneg, hmulR, hmulL, hle⟩

end CFCSpectralOrder

section TomitaCFCSpectralBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- C⋆ spectral order bounds for `coreA B = R (1 - R)`: `0 ≤ coreA B ≤ (1/4) • 1` and
`coreA B ≤ resolventFromB B`. -/
theorem coreA_spectral_bounds {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ coreA B ∧
      coreA B ≤ (4⁻¹ : ℝ) • (1 : H →L[ℂ] H) ∧
      coreA B ≤ resolventFromB B := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hC1 : ContinuousOn (fun r : ℝ => r * (1 - r)) (spectrum ℝ (resolventFromB B)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hCId : ContinuousOn (fun r : ℝ => r) (spectrum ℝ (resolventFromB B)) :=
    continuous_id.continuousOn
  rw [coreA_eq_cfc B hSA]
  refine ⟨?_, ?_, ?_⟩
  · refine cfc_nonneg fun r hr => ?_
    have hrIcc := hSpec hr
    exact mul_nonneg hrIcc.1 (sub_nonneg.mpr hrIcc.2)
  · have hRHS : (4⁻¹ : ℝ) • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ => (4⁻¹ : ℝ)) (resolventFromB B) := by
      rw [← Algebra.algebraMap_eq_smul_one, cfc_const (4⁻¹ : ℝ) (resolventFromB B) hSAR]
    rw [hRHS]
    refine (cfc_le_iff _ _ (resolventFromB B) hC1 continuousOn_const hSAR).mpr fun r _ => ?_
    have hsq : 0 ≤ (r - 1 / 2) ^ 2 := sq_nonneg (r - 1 / 2)
    linarith
  · have hRHS : resolventFromB B = cfc (fun r : ℝ => r) (resolventFromB B) :=
      (cfc_id' ℝ (resolventFromB B)).symm
    nth_rw 2 [hRHS]
    refine (cfc_le_iff _ _ (resolventFromB B) hC1 hCId hSAR).mpr fun r hr => ?_
    have hrIcc := hSpec hr
    nlinarith [hrIcc.1, hrIcc.2]

private lemma denom_pos_on_real (r : ℝ) : 0 < r ^ 2 + (1 - r) ^ 2 := by
  have h : 0 ≤ (r - 1 / 2) ^ 2 := sq_nonneg (r - 1 / 2)
  linarith

/-- C⋆ spectral bounds for `cfcResolventR B` and `cfcBoundedOpB B` from
`RieffelVanDaeleSpectralTomitaBridge`: `0 ≤ cfcResolventR B ≤ 1` and
`0 ≤ cfcBoundedOpB B ≤ (1/2) • 1`. -/
theorem cfcResolvent_and_cfcBoundedOpB_bounds
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ cfcResolventR B ∧
      cfcResolventR B ≤ 1 ∧
      0 ≤ cfcBoundedOpB B ∧
      cfcBoundedOpB B ≤ (2⁻¹ : ℝ) • (1 : H →L[ℂ] H) := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hDenomCont : Continuous (fun r : ℝ => r ^ 2 + (1 - r) ^ 2) :=
    (continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2)
  have hCRCont : Continuous (fun r : ℝ => r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) :=
    (continuous_id.pow 2).div hDenomCont fun r => (denom_pos_on_real r).ne'
  have hCBCont : Continuous (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).div hDenomCont
      fun r => (denom_pos_on_real r).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cfcResolventR
    refine cfc_nonneg fun r _ => ?_
    exact div_nonneg (sq_nonneg r) (denom_pos_on_real r).le
  · unfold cfcResolventR
    rw [← cfc_const_one ℝ (resolventFromB B)]
    refine (cfc_le_iff _ _ (resolventFromB B) hCRCont.continuousOn continuousOn_const hSAR).mpr
      fun r _ => ?_
    rw [div_le_one (denom_pos_on_real r)]
    exact le_add_of_nonneg_right (sq_nonneg (1 - r))
  · unfold cfcBoundedOpB
    refine cfc_nonneg fun r hr => ?_
    have hrIcc := hSpec hr
    exact div_nonneg (mul_nonneg hrIcc.1 (sub_nonneg.mpr hrIcc.2)) (denom_pos_on_real r).le
  · unfold cfcBoundedOpB
    have hRHS : (2⁻¹ : ℝ) • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ => (2⁻¹ : ℝ)) (resolventFromB B) := by
      rw [← Algebra.algebraMap_eq_smul_one, cfc_const (2⁻¹ : ℝ) (resolventFromB B) hSAR]
    rw [hRHS]
    refine (cfc_le_iff _ _ (resolventFromB B) hCBCont.continuousOn continuousOn_const hSAR).mpr
      fun r _ => ?_
    rw [div_le_iff₀ (denom_pos_on_real r)]
    have hsq : 0 ≤ (2 * r - 1) ^ 2 := sq_nonneg (2 * r - 1)
    linarith

end TomitaCFCSpectralBridge

/-! ## Section 3: Orthogonal Projections & 4-Corner Peirce Decomposition -/

section ProjectionsAndPeirce

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem isStarProjection_of_idempotent_selfAdjoint {p : A}
    (hIdem : IsIdempotentElem p) (hSA : IsSelfAdjoint p) :
    IsStarProjection p ∧ 0 ≤ p ∧ p ≤ 1 ∧ ‖p‖ ≤ 1 := by
  have hp : IsStarProjection p := ⟨hIdem, hSA⟩
  have hnonneg : 0 ≤ p := hp.nonneg
  have hnorm : ‖p‖ ≤ 1 := hp.norm_le
  have hle1 : p ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg p hnonneg).mp hnorm
  exact ⟨hp, hnonneg, hle1, hnorm⟩

theorem isStarProjection_one_sub {p : A} (hp : IsStarProjection p) :
    IsStarProjection (1 - p) :=
  hp.one_sub

/-- Exact 4-corner Peirce decomposition relative to an idempotent `p : A`. -/
theorem peirce_four_corner_decomp (p a : A) :
    a = p * a * p + p * a * (1 - p) + (1 - p) * a * p + (1 - p) * a * (1 - p) := by
  noncomm_ring

/-- Corner orthogonality identities for any idempotent `p : A`. -/
theorem peirce_corner_orthogonality {p : A} (hp : IsIdempotentElem p) (a : A) :
    (1 - p) * (p * a * p) = 0 ∧
      (p * a * p) * (1 - p) = 0 ∧
      p * ((1 - p) * a * p) = 0 ∧
      (p * a * (1 - p)) * p = 0 := by
  have hpp : p * p = p := hp.eq
  have h1p : (1 - p) * p = 0 := by
    calc
      (1 - p) * p = p - p * p := by noncomm_ring
      _ = p - p := by rw [hpp]
      _ = 0 := sub_self p
  have hp1 : p * (1 - p) = 0 := by
    calc
      p * (1 - p) = p - p * p := by noncomm_ring
      _ = p - p := by rw [hpp]
      _ = 0 := sub_self p
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (1 - p) * (p * a * p) = ((1 - p) * p) * a * p := by noncomm_ring
      _ = 0 := by rw [h1p]; noncomm_ring
  · calc
      (p * a * p) * (1 - p) = p * a * (p * (1 - p)) := by noncomm_ring
      _ = 0 := by rw [hp1]; noncomm_ring
  · calc
      p * ((1 - p) * a * p) = (p * (1 - p)) * a * p := by noncomm_ring
      _ = 0 := by rw [hp1]; noncomm_ring
  · calc
      (p * a * (1 - p)) * p = p * a * ((1 - p) * p) := by noncomm_ring
      _ = 0 := by rw [h1p]; noncomm_ring

/-- Diagonal Peirce pinch preserves nonnegativity and satisfies `p a p ≤ ‖a‖ • p` and
`‖p a p‖ ≤ ‖a‖` for any orthogonal projection `p` and nonnegative `a`. -/
theorem peirce_diagonal_nonneg_and_le {p a : A}
    (hp : IsStarProjection p) (ha : 0 ≤ a) :
    0 ≤ p * a * p ∧
      0 ≤ (1 - p) * a * (1 - p) ∧
      p * a * p ≤ ‖a‖ • p ∧
      ‖p * a * p‖ ≤ ‖a‖ := by
  have h1p : IsStarProjection (1 - p) := hp.one_sub
  have hpStar : star p = p := hp.isSelfAdjoint.star_eq
  have h1pStar : star (1 - p) = 1 - p := h1p.isSelfAdjoint.star_eq
  have hnn1 : 0 ≤ p * a * p := by
    simpa only [hpStar] using star_left_conjugate_nonneg ha p
  have hnn2 : 0 ≤ (1 - p) * a * (1 - p) := by
    simpa only [h1pStar] using star_left_conjugate_nonneg ha (1 - p)
  have hdom : p * a * p ≤ ‖a‖ • p := by
    have hconj := CStarAlgebra.star_left_conjugate_le_norm_smul p a ha.isSelfAdjoint
    rwa [hpStar, hp.isIdempotentElem.eq] at hconj
  have hnorm : ‖p * a * p‖ ≤ ‖a‖ := by
    calc
      ‖p * a * p‖ ≤ ‖p * a‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ (‖p‖ * ‖a‖) * ‖p‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg p)
      _ ≤ (1 * ‖a‖) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hp.norm_le (norm_nonneg a))
            hp.norm_le (norm_nonneg p) (by positivity)
      _ = ‖a‖ := by ring
  exact ⟨hnn1, hnn2, hdom, hnorm⟩

theorem peirce_offdiag_norm_le {p : A} (hp : IsStarProjection p) (a : A) :
    ‖p * a * (1 - p)‖ ≤ ‖a‖ := by
  have h1p : IsStarProjection (1 - p) := hp.one_sub
  calc
    ‖p * a * (1 - p)‖ ≤ ‖p * a‖ * ‖1 - p‖ := norm_mul_le _ _
    _ ≤ (‖p‖ * ‖a‖) * ‖1 - p‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖a‖) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hp.norm_le (norm_nonneg a))
          h1p.norm_le (norm_nonneg _) (by positivity)
    _ = ‖a‖ := by ring

end ProjectionsAndPeirce

/-! ## Section 4: Positive Linear Maps & Continuous Functionals -/

section PositiveLinearMapsAndStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem positiveLinearMap_cauchy_schwarz (f : A →ₚ[ℂ] ℂ) (x y : A) :
    ‖f (star x * y)‖ ≤ Real.sqrt ‖f (star x * x)‖ * Real.sqrt ‖f (star y * y)‖ :=
  PositiveLinearMap.cauchy_schwarz_star_mul f x y

theorem positiveLinearMap_cauchy_schwarz_sq (f : A →ₚ[ℂ] ℂ) (x y : A) :
    ‖f (star x * y)‖ ^ 2 ≤ ‖f (star x * x)‖ * ‖f (star y * y)‖ :=
  PositiveLinearMap.norm_map_star_mul_sq_le f x y

/-- Every positive linear functional on a unital C⋆-algebra takes real values on self-adjoint
elements. -/
theorem positiveLinearMap_isSelfAdjoint_im_eq_zero (f : A →ₚ[ℂ] ℂ) {x : A}
    (hx : IsSelfAdjoint x) :
    (f x).im = 0 := by
  have hle : -(algebraMap ℝ A ‖x‖) ≤ x := hx.neg_algebraMap_norm_le_self
  have hnn : 0 ≤ x + algebraMap ℝ A ‖x‖ := by
    rw [← sub_neg_eq_add]
    exact sub_nonneg.mpr hle
  have h1 : 0 ≤ f (x + algebraMap ℝ A ‖x‖) := f.map_nonneg hnn
  have h2 : 0 ≤ f (algebraMap ℝ A ‖x‖) :=
    f.map_nonneg (by rw [Algebra.algebraMap_eq_smul_one]; exact smul_nonneg (norm_nonneg x) zero_le_one)
  have h1im : (f (x + algebraMap ℝ A ‖x‖)).im = 0 := (RCLike.nonneg_iff.mp h1).2
  have h2im : (f (algebraMap ℝ A ‖x‖)).im = 0 := (RCLike.nonneg_iff.mp h2).2
  rw [map_add, Complex.add_im, h2im, add_zero] at h1im
  exact h1im

/-- For a continuous positive linear functional `f : A →P[ℂ] ℂ` on a unital C⋆-algebra,
`‖f 1‖ = (f 1).re` and `‖f x‖ ≤ (f 1).re * ‖x‖` for all `x : A`. -/
theorem positiveContinuousLinearMap_norm_le_map_one_mul (f : A →P[ℂ] ℂ) (x : A) :
    0 ≤ (f 1).re ∧ ‖(f : A →L[ℂ] ℂ)‖ = (f 1).re ∧ ‖f x‖ ≤ (f 1).re * ‖x‖ := by
  have hf1_nn : 0 ≤ f 1 := f.map_nonneg zero_le_one
  have hf1_re : 0 ≤ (f 1).re := (Complex.nonneg_iff.mp hf1_nn).1
  have hOp : (‖(f : A →L[ℂ] ℂ)‖ : ℂ) = f 1 :=
    PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one f
  have hOpRe : ‖(f : A →L[ℂ] ℂ)‖ = (f 1).re := by
    have := congrArg Complex.re hOp
    simpa using this
  have hcs : ‖f x‖ ^ 2 ≤ ‖(f : A →L[ℂ] ℂ)‖ * ‖f (star x * x)‖ :=
    PositiveContinuousLinearMap.norm_map_sq_le_opNorm_mul f x
  have hfxx : ‖f (star x * x)‖ ≤ ‖(f : A →L[ℂ] ℂ)‖ * ‖x‖ ^ 2 := by
    calc
      ‖f (star x * x)‖ = ‖(f : A →L[ℂ] ℂ) (star x * x)‖ := rfl
      _ ≤ ‖(f : A →L[ℂ] ℂ)‖ * ‖star x * x‖ := (f : A →L[ℂ] ℂ).le_opNorm (star x * x)
      _ = ‖(f : A →L[ℂ] ℂ)‖ * ‖x‖ ^ 2 := by rw [cstar_norm_star_mul_self]
  have hsq : ‖f x‖ ^ 2 ≤ ((f 1).re * ‖x‖) ^ 2 := by
    calc
      ‖f x‖ ^ 2 ≤ ‖(f : A →L[ℂ] ℂ)‖ * ‖f (star x * x)‖ := hcs
      _ ≤ ‖(f : A →L[ℂ] ℂ)‖ * (‖(f : A →L[ℂ] ℂ)‖ * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfxx (norm_nonneg _)
      _ = (‖(f : A →L[ℂ] ℂ)‖ * ‖x‖) ^ 2 := by ring
      _ = ((f 1).re * ‖x‖) ^ 2 := by rw [hOpRe]
  have hbound : ‖f x‖ ≤ (f 1).re * ‖x‖ := by
    nlinarith [norm_nonneg (f x), mul_nonneg hf1_re (norm_nonneg x)]
  exact ⟨hf1_re, hOpRe, hbound⟩

end PositiveLinearMapsAndStates

/-! ## Section 5: Non-Commutative `Matrix (Fin 2) (Fin 2) ℂ` Projection Witness (`T16`) -/

section MatrixNonCommWitness

/-- Standard rank-1 coordinate projection `e₀₀ = !![1, 0; 0, 0]` in `M₂(ℂ)`. -/
def projE00 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

/-- Tilted rank-1 orthogonal projection `(1/2) !![1, 1; 1, 1]` in `M₂(ℂ)`. -/
def projHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • !![1, 1; 1, 1]

theorem projE00_isIdempotent : IsIdempotentElem projE00 := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projE00, Matrix.mul_apply, Fin.sum_univ_two]

theorem projE00_hermitian : Matrix.conjTranspose projE00 = projE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projE00, Matrix.conjTranspose_apply]

theorem projHadamard_isIdempotent : IsIdempotentElem projHadamard := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projHadamard, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem projHadamard_hermitian : Matrix.conjTranspose projHadamard = projHadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projHadamard, Matrix.conjTranspose_apply]

/-- Explicit `T16` non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℂ` via non-commuting
orthogonal projections `projE00` and `projHadamard`. -/
theorem matrix2_noncomm_projection_witness :
    projE00 * projHadamard ≠ projHadamard * projE00 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [projE00, projHadamard, Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixNonCommWitness

end InfoGeometry.Analysis.CStarSpectralBridge
