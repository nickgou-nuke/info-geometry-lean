/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.CartanKreinWeilFaithfulness

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularCartanKreinPolarizationEquivariantChernWeilIndex
open Matrix ModularCartanKreinMetric EquivariantCartanKreinChernWeil
open ModularKleinPinBerezinianQuantization CartanKreinWeilFaithfulness
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinPinMultiplierComparison KleinBerezinianCocycle KleinPinSpectralEquivariance
open CategoryTheory groupCohomology
open DrazinPeirceSpectralResolvent ChiralHodgeDrazinAlgebra ChiralHodgeIndexTrace
open SynthesisFaithfulnessCriterion

variable {α β n X : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype n] [DecidableEq n] [MulAction KleinGroup X]

/-- At the index degree the graded trace matches the Euler index of the
actual Hodge complex. Its reduction controls the binary class. Positive
scalar curvature energy descends even when the binary class is nonzero.
No identification of spectral reflection with the deck action is made. -/
theorem modular_cartan_krein_equivariant_index
    (F : PolarizedFamily X n) (j : ℕ)
    (d : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hd : d*d=0)
    (D : DrazinWitness (laplacian d dᵀ))
    (hΓ : grading*d= -(d*grading)) (hΓ' : grading*dᵀ= -(dᵀ*grading))
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    (∀ q : StrictFactor.BaseQuot (X := X),0≤F.descendedEnergy j q) ∧
    chiralTrace grading D.radical=(eulerIndex α β : ℝ) ∧
    H2π Coeff (nativeCocycle (quantizationMultiplier E O))=
      kleinClass ((eulerIndex α β : F₂)*defect E.multiplier) :=
  ⟨F.descendedEnergy_nonnegative j,
    (harmonic_index_controls_class d hd D hΓ hΓ' E O h).1,
    (harmonic_index_controls_class d hd D hΓ hΓ' E O h).2⟩

theorem index_anomaly_zero_iff
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    H2π Coeff (nativeCocycle (quantizationMultiplier E O))=0 ↔
      (eulerIndex α β : F₂)*defect E.multiplier=0 := by
  rw [quantization_class E O h,kleinClass_eq_zero_iff]

/-- Scalar positivity and binary line descent are genuinely distinct.
An honest Berezinian factor is constructed from the index criterion. -/
def indexStrictFactor
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t,(↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t,(↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier)
    (h0 : (eulerIndex α β : F₂)*defect E.multiplier=0) :
    StrictFactor X :=
  strictQuantization E O hE hO (by rw [common_pin_defect E O h,h0])

/-- Capstone on actual quotient-indexed probes: sample a Drazin feature
family at x_k and synthesize the operator moments of prescribed orders.
The arithmetic TailRealization and relative separation are explicit
input, not consequences of the Chern--Weil/Pin construction. -/
theorem modular_cartan_krein_polarization_equivariant_chern_weil_index
    {I Test : Type*} [Fintype I] (F : PolarizedFamily X n)
    (x : ℕ → X) (orders : ℕ → I → ℕ)
    (σ : I → I) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hr : ∀ i,ρ (σ i)=1-star (ρ i))
    (Weil : Test → ℝ)
    (R : TailRealization (reflect σ)
      (fun k => synthesis (fun i => F.observable (orders k i) (x k)))
      (fun k => kreinGram (F.m (x k))) Weil)
    (ht : FamilyTransverse
      (fun k => synthesis (fun i => F.observable (orders k i) (x k))) (reflect σ))
    (hWeil : ∀ g,0≤Weil g)
    (d : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hd : d*d=0)
    (D : DrazinWitness (laplacian d dᵀ))
    (hΓ : grading*d= -(d*grading)) (hΓ' : grading*dᵀ= -(dᵀ*grading))
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hpin : defect E.multiplier=defect O.multiplier) :
    (∀ j q,0≤F.descendedEnergy j q) ∧
    chiralTrace grading D.radical=(eulerIndex α β : ℝ) ∧
    H2π Coeff (nativeCocycle (quantizationMultiplier E O))=
      kleinClass ((eulerIndex α β : F₂)*defect E.multiplier) ∧
    (∀ i,(ρ i).re=1/2) := by
  exact ⟨F.descendedEnergy_nonnegative,
    (harmonic_index_controls_class d hd D hΓ hΓ' E O hpin).1,
    quantization_class E O hpin,
    arithmetic_critical_line σ hs ρ hr _ (fun k => F.positive (x k))
      _ Weil R ht hWeil⟩

end InfoGeometry.Canonical.ModularCartanKreinPolarizationEquivariantChernWeilIndex
end
