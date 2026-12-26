/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularKleinPinBerezinianQuantization

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularParaKahlerCartanHodgeBerezinianQuantization
open Matrix FaithfulModularDrazin FiniteTomitaKuboMori
open SouriauModularGibbs SouriauFiniteGibbsEquivariance SouriauLegendreMomentum
open ModularParaKahlerHessian ModularCartanHodgePeirce
open ModularKleinPinBerezinianQuantization DrazinPeirceSpectralResolvent
open ChiralHodgeDrazinAlgebra ChiralHodgeIndexTrace
open SouriauMaurerCartanQuantization KleinEquivariantMaurerCartan
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinPinMultiplierComparison KleinBerezinianCocycle KleinPinSpectralEquivariance
open CategoryTheory groupCohomology

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix (Mode n) (Mode n) ℝ

/-- Compatibility is real data: the modular centralizer must coincide
with the selected Hodge harmonic space. It is not true for arbitrary d. -/
theorem hodge_modular_active (p : n → ℝ) (d : Mat)
    (D : DrazinWitness (laplacian d dᵀ))
    (hQ : D.radical=(generatorDrazin p).radical) :
    D.stable=(generatorDrazin p).stable := by
  have h := hQ
  unfold DrazinWitness.radical at h
  have hh := congrArg (fun M : Mat => 1-M) h
  calc
    _ = 1-(1-D.stable) := by abel
    _ = 1-(1-(generatorDrazin p).stable) := hh
    _ = _ := by abel

/-- A single local system shares the actual Gibbs Hessian metric, the
modular active space, and the Hodge harmonic projector. -/
theorem modular_para_kahler_cartan_hodge_correspondence
    (C a : n → ℝ) (d A B Γ : Mat)
    (D : DrazinWitness (laplacian d dᵀ))
    (hQ : D.radical=(generatorDrazin (probability C)).radical)
    (hA : MetricSkew (kuboMatrix (probability C)) A)
    (hB : MetricSkew (kuboMatrix (probability C)) B) :
    let p := probability C
    let x := diagonal (centered C a)
    let W := kuboMatrix p
    neutralMetric (x,bkmForm p x) (x,bkmForm p x) =
      2*deriv (deriv (fun t : ℝ => Real.log (partition (costRay C a t)))) 0 ∧
    W.PosDef ∧
    W*compressedCurvature D.stable A B =
      (solder D.stable A)ᵀ*W*solder D.stable B -
        (solder D.stable B)ᵀ*W*solder D.stable A ∧
    d*D.radical=0 ∧ dᵀ*D.radical=0 ∧
    (∀ j : ℕ, j≠0 →
      chiralMoment D.radical (laplacian d dᵀ*D.radical) W Γ A B j=0) := by
  dsimp only
  refine ⟨gibbs_hessian_graph C a,kubo_posDef _ (probability_pos C),?_,?_,?_,?_⟩
  · rw [hodge_modular_active _ _ D hQ]
    exact modular_weighted_cartan _ A B hA hB
  · exact (RealHodgeHarmonicProjector.hodge_radical_harmonic d D).1
  · exact (RealHodgeHarmonicProjector.hodge_radical_harmonic d D).2
  · intro j hj
    exact chiralMoment_hodge _ _ _ _ _ D j hj

/-- Capstone: a chiral harmonic index readout and the common Pin
multiplier are related by reduction of the integer index modulo two.
The supplied integer trace match records the chosen graded spaces.
The separate rephasing theorem constructs the global factor. -/
theorem modular_para_kahler_cartan_hodge_berezinian_quantization
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C a : n → ℝ) (d A B Γ : Mat) (hd : d*d=0)
    (D : DrazinWitness (laplacian d dᵀ))
    (hQ : D.radical=(generatorDrazin (probability C)).radical)
    (hA : MetricSkew (kuboMatrix (probability C)) A)
    (hB : MetricSkew (kuboMatrix (probability C)) B)
    (hΓ : Γ*d= -(d*Γ)) (hΓ' : Γ*dᵀ= -(dᵀ*Γ))
    (hindex : Γ.trace=(eulerIndex α β : ℝ))
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hpin : defect E.multiplier=defect O.multiplier) :
    let p := probability C
    let x := diagonal (centered C a)
    let W := kuboMatrix p
    neutralMetric (x,bkmForm p x) (x,bkmForm p x) =
      2*deriv (deriv (fun t : ℝ => Real.log (partition (costRay C a t)))) 0 ∧
    W.PosDef ∧
    W*compressedCurvature D.stable A B =
      (solder D.stable A)ᵀ*W*solder D.stable B -
        (solder D.stable B)ᵀ*W*solder D.stable A ∧
    chiralTrace Γ D.radical=(eulerIndex α β : ℝ) ∧
    H2π Coeff (nativeCocycle (quantizationMultiplier E O)) =
      kleinClass ((eulerIndex α β : F₂)*defect E.multiplier) := by
  dsimp only
  obtain ⟨hh,hp,hcurv,_,_,_⟩ :=
    modular_para_kahler_cartan_hodge_correspondence C a d A B Γ D hQ hA hB
  exact ⟨hh,hp,hcurv,(harmonic_chiral_index Γ d hd D hΓ hΓ').trans hindex,
    quantization_class E O hpin⟩

end InfoGeometry.Canonical.ModularParaKahlerCartanHodgeBerezinianQuantization
end
