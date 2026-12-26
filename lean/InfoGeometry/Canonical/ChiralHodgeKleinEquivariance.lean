/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeIndexTrace
import InfoGeometry.Canonical.KleinRelativeWeilDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ChiralHodgeKleinEquivariance
open Matrix ChiralHodgeDrazinAlgebra DrazinPeirceSpectralResolvent
open ChiralHodgeIndexTrace RealHodgeHarmonicProjector
open KleinEquivariantMaurerCartan KleinPinSpectralEquivariance GradedModularKuboCurvature
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinBerezinianCocycle KleinPinMultiplierComparison CategoryTheory groupCohomology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transpose (hence Hodge adjoint) is covariant under orthogonal frames. -/
theorem transpose_transport (U : (Matrix ι ι ℝ)ˣ)
    (hU : (↑U⁻¹ : Matrix ι ι ℝ) = (↑U : Matrix ι ι ℝ)ᵀ) (d : Matrix ι ι ℝ) :
    (transport U d)ᵀ = transport U dᵀ := by
  have ht : (↑U⁻¹ : Matrix ι ι ℝ)ᵀ = (↑U : Matrix ι ι ℝ) := by
    rw [hU,transpose_transpose]
  unfold transport
  rw [transpose_mul,transpose_mul,← hU,ht,mul_assoc]

theorem hodge_laplacian_transport (U : (Matrix ι ι ℝ)ˣ)
    (hU : (↑U⁻¹ : Matrix ι ι ℝ) = (↑U : Matrix ι ι ℝ)ᵀ) (d : Matrix ι ι ℝ) :
    laplacian (transport U d) (transport U d)ᵀ = transport U (laplacian d dᵀ) := by
  rw [transpose_transport U hU]
  unfold laplacian
  rw [transport_product,transport_product,transport_add]

theorem chiral_trace_transport (U : (Matrix ι ι ℝ)ˣ) (Γ X : Matrix ι ι ℝ) :
    chiralTrace (transport U Γ) (transport U X) = chiralTrace Γ X := by
  unfold chiralTrace
  rw [transport_product]
  exact Matrix.trace_units_conj' U _

theorem harmonic_index_transport (U : (Matrix ι ι ℝ)ˣ) (Γ H : Matrix ι ι ℝ)
    (C : DrazinWitness H) :
    chiralTrace (transport U Γ) (transportDrazin U H C).radical =
      chiralTrace Γ C.radical := by
  rw [transported_radical,chiral_trace_transport]

theorem harmonic_curvature_transport (U : (Matrix ι ι ℝ)ˣ) (Γ H A B : Matrix ι ι ℝ)
    (C : DrazinWitness H) :
    chiralTrace (transport U Γ)
      (SouriauMaurerCartanQuantization.compressedCurvature
        (transportDrazin U H C).radical (transport U A) (transport U B)) =
      chiralTrace Γ (SouriauMaurerCartanQuantization.compressedCurvature C.radical A B) := by
  rw [transported_radical,transport_compressed_curvature,chiral_trace_transport]

variable {X : Type*} [MulAction KleinGroup X]

/-- Actual orbit descent of the harmonic chiral observable. The given
projector and chirality transform by simultaneous conjugation. -/
def descendedHarmonicIndex (Γ Q : X → Matrix ι ι ℝ)
    (U : KleinGroup → (Matrix ι ι ℝ)ˣ)
    (hΓ : ∀ g x, Γ (g • x) = transport (U g) (Γ x))
    (hQ : ∀ g x, Q (g • x) = transport (U g) (Q x)) :
    StrictFactor.BaseQuot (X := X) → ℝ :=
  Quotient.lift (fun x => chiralTrace (Γ x) (Q x)) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,hΓ,hQ,chiral_trace_transport])

/-- The grading imbalance is the dimension-weighted binary Pin defect.
This is the finite full-complex Euler index, not an analytic Dirac family index. -/
theorem hodge_pin_class {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier = defect O.multiplier) :
    H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
        (dimensionMultiplier (Fintype.card β) O.multiplier))) =
      kleinClass ((((Fintype.card α : ℤ)-(Fintype.card β : ℤ)) : F₂) * defect E.multiplier) := by
  rw [matrix_ber_pin_class, ← h]
  congr 1
  push_cast
  rw [sub_mul]

end InfoGeometry.Canonical.ChiralHodgeKleinEquivariance
