/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Analytic complementary Potapov–Ginzburg families

The globally defined expression is

`K z = denominator p (Θ z) * Ring.inverse (numerator p (Θ z))`.

On a set `U` where the input family is bi-expansive for the self-adjoint
projection `p`, the C⋆-algebra owner constructs a genuine unit certificate for
the numerator. Consequently `K` equals the certified complementary PG chart
there. Native analyticity of inversion on the unit group then gives an
analytic family, and the pointwise PG theorem gives `‖K z‖ ≤ 1` on `U`.

The analyticity statement uses `AnalyticOnNhd`, so `U` need not be open.
Invertibility of `Θ z` is not a hypothesis. The result is a theorem about
analytic operator families and does not construct a Livšic realization.
-/

namespace InfoGeometry.Analysis.PotapovGinzburgAnalytic

open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.PotapovGinzburg
open InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar

noncomputable section

section Ring

variable {A : Type*} [Ring A]

/-- The complementary PG family as a globally defined ordered ring fraction.
Its unit-domain hypotheses are supplied by the theorems below. -/
def complementFamily (p : A) (Θ : ℂ → A) (z : ℂ) : A :=
  denominator p (Θ z) * Ring.inverse (numerator p (Θ z))

/-- At every numerator-unit point, the total ring-inverse expression agrees
with the chart carrying an actual denominator-unit certificate. -/
theorem complementFamily_eq_transform (p : A) (Θ : ℂ → A) (z : ℂ)
    (hN : IsUnit (numerator p (Θ z))) :
    complementFamily p Θ z =
      transform (complementIdempotent p) (Θ z)
        (isUnit_denominator_complement p (Θ z) hN) := by
  symm
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_complement, denominator_complement]
  unfold complementFamily
  rw [mul_assoc, Ring.inverse_mul_cancel _ hN, mul_one]

end Ring

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Analyticity of the complementary fraction on its genuine unit domain in
an arbitrary complex Banach algebra. -/
theorem analyticOnNhd_complementFamily_of_isUnit (p : A) (Θ : ℂ → A) (U : Set ℂ)
    (hΘ : AnalyticOnNhd ℂ Θ U)
    (hunit : ∀ z ∈ U, IsUnit (numerator p (Θ z))) :
    AnalyticOnNhd ℂ (complementFamily p Θ) U := by
  have hN : AnalyticOnNhd ℂ (fun z => numerator p (Θ z)) U := by
    change AnalyticOnNhd ℂ (fun z => p * Θ z + complementIdempotent p) U
    exact (analyticOnNhd_const.mul hΘ).add analyticOnNhd_const
  have hD : AnalyticOnNhd ℂ (fun z => denominator p (Θ z)) U := by
    change AnalyticOnNhd ℂ (fun z => complementIdempotent p * Θ z + p) U
    exact (analyticOnNhd_const.mul hΘ).add analyticOnNhd_const
  have hInv : AnalyticOnNhd ℂ
      (fun z => Ring.inverse (numerator p (Θ z))) U :=
    (analyticOnNhd_inverse (𝕜 := ℂ) (A := A)).comp hN (by
      intro z hz
      exact hunit z hz)
  exact hD.mul hInv

/-- The corresponding statement from a native differentiability hypothesis
also holds on arbitrary sets. -/
theorem differentiableOn_complementFamily_of_isUnit (p : A) (Θ : ℂ → A) (U : Set ℂ)
    (hΘ : DifferentiableOn ℂ Θ U)
    (hunit : ∀ z ∈ U, IsUnit (numerator p (Θ z))) :
    DifferentiableOn ℂ (complementFamily p Θ) U := by
  have hN : DifferentiableOn ℂ (fun z => numerator p (Θ z)) U := by
    change DifferentiableOn ℂ (fun z => p * Θ z + complementIdempotent p) U
    exact ((differentiableOn_const p).mul hΘ).add
      (differentiableOn_const (complementIdempotent p))
  have hD : DifferentiableOn ℂ (fun z => denominator p (Θ z)) U := by
    change DifferentiableOn ℂ (fun z => complementIdempotent p * Θ z + p) U
    exact ((differentiableOn_const (complementIdempotent p)).mul hΘ).add
      (differentiableOn_const p)
  exact hD.mul (hN.inverse hunit)

end BanachAlgebra

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Bi-expansivity supplies every denominator certificate needed for the
analytic complementary PG family, including at nonunit input values. -/
theorem analyticOnNhd_complementFamily (p : A) (Θ : ℂ → A) (U : Set ℂ)
    (hp : IsStarProjection p) (hΘ : AnalyticOnNhd ℂ Θ U)
    (h : ∀ z ∈ U, BiExpansive p (Θ z)) :
    AnalyticOnNhd ℂ (complementFamily p Θ) U :=
  analyticOnNhd_complementFamily_of_isUnit p Θ U hΘ
    (fun z hz => isUnit_numerator_of_biExpansive p (Θ z) hp (h z hz))

/-- The differentiable-family version uses the same automatic unit-domain theorem. -/
theorem differentiableOn_complementFamily (p : A) (Θ : ℂ → A) (U : Set ℂ)
    (hp : IsStarProjection p) (hΘ : DifferentiableOn ℂ Θ U)
    (h : ∀ z ∈ U, BiExpansive p (Θ z)) :
    DifferentiableOn ℂ (complementFamily p Θ) U :=
  differentiableOn_complementFamily_of_isUnit p Θ U hΘ
    (fun z hz => isUnit_numerator_of_biExpansive p (Θ z) hp (h z hz))

/-- Contractivity of the analytic chart is pointwise and does not need an
inverse of the input operator. -/
theorem norm_complementFamily_le_one (p : A) (Θ : ℂ → A) (z : ℂ)
    (hp : IsStarProjection p) (h : BiExpansive p (Θ z)) :
    ‖complementFamily p Θ z‖ ≤ 1 := by
  rw [complementFamily_eq_transform p Θ z
    (isUnit_numerator_of_biExpansive p (Θ z) hp h)]
  exact norm_complement_transform_le_one p (Θ z) hp h

/-- The complete analytic-contraction statement on `U`, with the numerator
units constructed from the two order inequalities. -/
theorem analytic_contraction_of_biExpansive (p : A) (Θ : ℂ → A) (U : Set ℂ)
    (hp : IsStarProjection p) (hΘ : AnalyticOnNhd ℂ Θ U)
    (h : ∀ z ∈ U, BiExpansive p (Θ z)) :
    AnalyticOnNhd ℂ (complementFamily p Θ) U ∧
      ∀ z ∈ U, ‖complementFamily p Θ z‖ ≤ 1 :=
  ⟨analyticOnNhd_complementFamily p Θ U hp hΘ h,
    fun z hz => norm_complementFamily_le_one p Θ z hp (h z hz)⟩

end CStarAlgebra

end

end InfoGeometry.Analysis.PotapovGinzburgAnalytic
