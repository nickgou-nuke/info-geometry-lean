/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OperatorFrechetForms
import InfoGeometry.OperatorAlgebra.PeirceSpine.UniversalNoncommutativeOneForms
set_option autoImplicit false

/-!
# Universal algebraic one-forms and Fréchet differentials

The two carriers are not identified: universal one-forms are algebraic
representatives evaluated on derivations, while Fréchet forms are continuous
alternating maps on tangent vectors.  For a smooth operator-valued function,
their degree-one images agree after both are sent to the existing
Chevalley–Eilenberg form lane.
-/

noncomputable section

namespace InfoGeometry.Canonical.UniversalFrechetOneFormBridge

open InfoGeometry.Canonical.OperatorFrechetForms
open InfoGeometry.OperatorAlgebra.DerivationDifferentialForms
open InfoGeometry.OperatorAlgebra.PeirceSpine.UniversalNoncommutativeOneForms
open InfoGeometry.Optics.OperatorDerivationForms

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A smooth operator-valued function, regarded as a Fréchet zero-form. -/
def smoothOpMapZeroForm (f : SmoothOpMap ℂ A) :
    OperatorFrechetFormK ℂ A A A 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℂ A (Fin 0) (f x)

/-- The zero-form conversion preserves smoothness. -/
theorem contDiff_smoothOpMapZeroForm (f : SmoothOpMap ℂ A) :
    ContDiff ℂ (⊤ : WithTop ℕ∞) (smoothOpMapZeroForm f) := by
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ A A (Fin 0)).toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff.comp f.contDiff

/-- At degree zero, the Fréchet-to-CE map agrees with the canonical
degree-zero alternating-form equivalence on a smooth operator-valued map. -/
theorem frechetFormToCEForm_zero_eq_zeroFormAlternatingEquiv
    (f : SmoothOpMap ℂ A) :
    frechetFormToCEForm 0 (smoothOpMapZeroForm f) (contDiff_smoothOpMapZeroForm f) =
      zeroFormAlternatingEquiv (frechetVectorFieldDerivationLane ℂ A) f := by
  ext v x
  simp [frechetFormToCEForm, smoothOpMapZeroForm]

/-- The universal differential of a smooth operator-valued map, represented on
Fréchet vector fields, is exactly the CE image of its Fréchet exterior
derivative.  This compares the two differential constructions in the common
CE carrier; it does not assert an equivalence of their source form spaces. -/
theorem universal_differential_eq_frechet_extDeriv
    (f : SmoothOpMap ℂ A) :
    universalOneFormToDerivationForm
        (frechetVectorFieldDerivationLane ℂ A)
        (differential (SmoothOpMap ℂ A) f) =
      frechetFormToCEForm 1
        (frechetExtDerivK (𝕜 := ℂ) (A := A) (M := A) (n := 0)
          (smoothOpMapZeroForm f))
        (contDiff_frechetExtDerivK (ω := smoothOpMapZeroForm f)
          (contDiff_smoothOpMapZeroForm f)) := by
  rw [universalOneFormToDerivationForm_differential]
  rw [frechetExtDerivK_linear_eq_ceExteriorDerivative 0
    (smoothOpMapZeroForm f) (contDiff_smoothOpMapZeroForm f)]
  rw [frechetFormToCEForm_zero_eq_zeroFormAlternatingEquiv]

end InfoGeometry.Canonical.UniversalFrechetOneFormBridge

end
