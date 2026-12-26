/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularCartanHodgePeirce
import InfoGeometry.Canonical.ChiralHodgeKleinEquivariance
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularKleinPinBerezinianQuantization
open Matrix DrazinPeirceSpectralResolvent CurvatureDrazinSpectralJet
open SouriauMaurerCartanQuantization KleinEquivariantMaurerCartan
open GradedModularKuboCurvature ChiralHodgeDrazinAlgebra ChiralHodgeIndexTrace
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinPinMultiplierComparison KleinBerezinianCocycle KleinPinSpectralEquivariance
open CategoryTheory groupCohomology

section Jet
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Chiral susceptibility-weighted Peirce moments. The observable weight
need not commute with the nilpotent radical. -/
def chiralMoment (Q N W Γ A B : Mat) (j : ℕ) : ℝ :=
  (Γ*W*compressedCurvature Q A B*N^j*Q).trace

theorem chiralMoment_transport (U : Matˣ) (Q N W Γ A B : Mat) (j : ℕ) :
    chiralMoment (transport U Q) (transport U N) (transport U W)
      (transport U Γ) (transport U A) (transport U B) j =
      chiralMoment Q N W Γ A B j := by
  unfold chiralMoment
  rw [transport_compressed_curvature, ← transport_pow]
  simp only [Matrix.mul_assoc, transport_product]
  exact Matrix.trace_units_conj' U _

theorem chiralMoment_drazin (G W Γ A B : Mat) (D : DrazinWitness G) (j : ℕ) :
    chiralMoment D.radical (G*D.radical) W Γ A B j =
      moment G D (Γ*W*compressedCurvature D.radical A B) j := rfl

theorem chiralMoment_truncation (G W Γ A B : Mat) (D : DrazinWitness G)
    (j : ℕ) (hj : D.index+1 ≤ j) :
    chiralMoment D.radical (G*D.radical) W Γ A B j=0 := by
  have hn : (G*D.radical)^(D.index+1)=0 := by
    rw [D.radical_commutes.mul_pow,D.radical_pow_succ,pow_succ',
      mul_assoc,D.power_radical_zero,mul_zero]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk,chiralMoment,pow_add,hn,zero_mul,mul_zero,zero_mul,Matrix.trace_zero]

theorem chiralMoment_hodge (d W Γ A B : Mat)
    (D : DrazinWitness (laplacian d dᵀ)) (j : ℕ) (hj : j ≠ 0) :
    chiralMoment D.radical (laplacian d dᵀ*D.radical) W Γ A B j=0 := by
  rw [chiralMoment_drazin]
  exact ModularCartanHodgePeirce.hodge_higher_moments_zero _ _ D j hj

variable {X : Type*} [MulAction KleinGroup X]

/-- Covariance of actual pointwise Drazin witnesses is supplied as
covariance of their radical projectors and nilpotent parts. -/
structure EquivariantJetFamily (X n : Type*) [MulAction KleinGroup X]
    [Fintype n] [DecidableEq n] where
  G : X → Matrix n n ℝ
  D : ∀ x, DrazinWitness (G x)
  W : X → Matrix n n ℝ
  Γ : X → Matrix n n ℝ
  A : X → Matrix n n ℝ
  B : X → Matrix n n ℝ
  U : KleinGroup → (Matrix n n ℝ)ˣ
  Q_cov : ∀ g x, (D (g • x)).radical=transport (U g) (D x).radical
  N_cov : ∀ g x, G (g • x)*(D (g • x)).radical=
    transport (U g) (G x*(D x).radical)
  W_cov : ∀ g x, W (g • x)=transport (U g) (W x)
  Γ_cov : ∀ g x, Γ (g • x)=transport (U g) (Γ x)
  A_cov : ∀ g x, A (g • x)=transport (U g) (A x)
  B_cov : ∀ g x, B (g • x)=transport (U g) (B x)

/-- Concrete one-mode equivariant jet family used to witness the structure:
all observables vanish, the generator is zero with its index-one Drazin
witness, and the group acts through the identity unit. -/
def oneModeJetZeroDrazin :
    DrazinWitness (0 : Matrix (Fin 1) (Fin 1) ℝ) where
  inverse := 0
  index := 1
  commute := by simp
  reflexive := by simp
  power := by simp

def oneModeEquivariantJetFamily :
    EquivariantJetFamily KleinGroup (Fin 1) where
  G := fun _ => 0
  D := fun _ => oneModeJetZeroDrazin
  W := fun _ => 0
  Γ := fun _ => 0
  A := fun _ => 0
  B := fun _ => 0
  U := fun _ => 1
  Q_cov := by simp [transport]
  N_cov := by simp [transport]
  W_cov := by simp [transport]
  Γ_cov := by simp [transport]
  A_cov := by simp [transport]
  B_cov := by simp [transport]

namespace EquivariantJetFamily
variable (F : EquivariantJetFamily X n)

def readout (j : ℕ) (x : X) : ℝ :=
  chiralMoment (F.D x).radical (F.G x*(F.D x).radical)
    (F.W x) (F.Γ x) (F.A x) (F.B x) j

theorem invariant (j : ℕ) (g : KleinGroup) (x : X) :
    F.readout j (g • x)=F.readout j x := by
  unfold readout
  rw [F.N_cov,F.Q_cov,F.W_cov,F.Γ_cov,F.A_cov,F.B_cov,chiralMoment_transport]

def descended (j : ℕ) : StrictFactor.BaseQuot (X := X) → ℝ :=
  Quotient.lift (F.readout j) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,F.invariant])

theorem descended_mk (j : ℕ) (x : X) :
    F.descended j (Quotient.mk _ x)=F.readout j x := rfl

theorem descended_truncation (j : ℕ) (x : X) (h : (F.D x).index+1 ≤ j) :
    F.descended j (Quotient.mk _ x)=0 :=
  chiralMoment_truncation _ _ _ _ _ (F.D x) j h

end EquivariantJetFamily
end Jet

section Pin
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {X : Type*} [MulAction KleinGroup X]

/-- Integer Euler index of the actual finite graded complex. -/
def eulerIndex (α β : Type*) [Fintype α] [Fintype β] : ℤ :=
  (Fintype.card α : ℤ)-(Fintype.card β : ℤ)

def quantizationMultiplier
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ) :
    Multiplier :=
  subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
    (dimensionMultiplier (Fintype.card β) O.multiplier)

theorem quantization_defect
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ) :
    defect (quantizationMultiplier E O)=
      (Fintype.card α : F₂)*defect E.multiplier -
        (Fintype.card β : F₂)*defect O.multiplier := by
  rw [quantizationMultiplier,defect_subtract,dimension_defect,dimension_defect]

theorem common_pin_defect
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    defect (quantizationMultiplier E O)=
      (eulerIndex α β : F₂)*defect E.multiplier := by
  rw [quantization_defect,← h]
  simp only [eulerIndex,Int.cast_sub,Int.cast_natCast]
  noncomm_ring

theorem quantization_class
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    H2π Coeff (nativeCocycle (quantizationMultiplier E O)) =
      kleinClass ((eulerIndex α β : F₂)*defect E.multiplier) := by
  rw [comparison_class,common_pin_defect E O h]

theorem harmonic_index_controls_class
    (d : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hd : d*d=0)
    (D : DrazinWitness (laplacian d dᵀ))
    (hΓ : grading*d= -(d*grading)) (hΓ' : grading*dᵀ= -(dᵀ*grading))
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    chiralTrace grading D.radical=(eulerIndex α β : ℝ) ∧
    H2π Coeff (nativeCocycle (quantizationMultiplier E O)) =
      kleinClass ((eulerIndex α β : F₂)*defect E.multiplier) := by
  refine ⟨?_,quantization_class E O h⟩
  rw [graded_hodge_index d hd D hΓ hΓ']
  simp [eulerIndex]

/-- Actual Berezinian factors of the two supplied projective matrix lifts. -/
def quantizationFactor
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1) :
    ProjectiveFactor X (quantizationMultiplier E O) :=
  berFactor (determinantFactor E hE) (determinantFactor O hO)

/-- Native H² obstruction is exactly the binary constant rephasing obstruction. -/
theorem quantization_rephase_iff [Nonempty X]
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier) :
    (∃ f : KleinGroup → F₂, ∀ g k (x : X),
      corrected (quantizationFactor E O hE hO) f g (k • x) *
        corrected (quantizationFactor E O hE hO) f k x =
      corrected (quantizationFactor E O hE hO) f (g*k) x) ↔
      (eulerIndex α β : F₂)*defect E.multiplier=0 := by
  constructor
  · rintro ⟨f,hf⟩
    have hz := defect_zero_of_primitive (quantizationMultiplier E O) f
      ((corrected_product_iff (quantizationFactor (X := X) E O hE hO) f).1 hf)
    rwa [common_pin_defect E O h] at hz
  · intro hz
    obtain ⟨f,hf⟩ := primitive_of_defect_zero (quantizationMultiplier E O)
      (by rw [common_pin_defect E O h,hz])
    exact ⟨f,(corrected_product_iff (quantizationFactor (X := X) E O hE hO) f).2 hf⟩

/-- Construct the honest factor from the cochain primitive. -/
def strictQuantization
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (hz : defect (quantizationMultiplier E O)=0) : StrictFactor X :=
  strictOfPrimitive (quantizationFactor E O hE hO)
    (Classical.choose (primitive_of_defect_zero _ hz))
    (Classical.choose_spec (primitive_of_defect_zero _ hz))

/-- The honest factor supports a connection on equivariant sections
when the actual Leibniz and seam hypotheses hold. -/
def strictQuantizationConnection
    (T : StrictFactor X) (D : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hD : Leibniz D) (γ : X → ℝ)
    (hpull : ∀ g s, D (StrictFactor.pull g s)=StrictFactor.pull g (D s))
    (hseam : ∀ g x, D (T.factor g) x + γ (g • x)*T.factor g x =
       T.factor g x*γ x) : T.sections →ₗ[ℝ] T.sections :=
  T.descendedConnection D hD γ hpull hseam

/-- An honest real line bundle over a free quotient atlas. Matrix
determinant factors are base-independent, so the deck continuity
hypothesis supplies the two continuity conditions of the existing core. -/
def quantizationLineCore {i : Type*} [TopologicalSpace X]
    (atlas : KleinBerezinianVectorBundleCore.Atlas X i)
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (hz : defect (quantizationMultiplier E O)=0)
    (hdeck : ∀ (f : KleinGroup → ℝ) j k,
      ContinuousOn (fun x => f (atlas.deck j k x))
        (atlas.baseSet j ∩ atlas.baseSet k)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ i := by
  have he : defect (dimensionMultiplier (Fintype.card α) E.multiplier) =
      defect (dimensionMultiplier (Fintype.card β) O.multiplier) := by
    unfold quantizationMultiplier at hz
    rw [defect_subtract,sub_eq_zero] at hz
    exact hz
  exact atlas.globalBerezinianCore (determinantFactor E hE) (determinantFactor O hO)
    he hdeck
    (fun j k => hdeck (fun g => (↑(E.U g) : Matrix α α ℝ).det) j k)
    (fun j k => hdeck (fun g => (↑(O.U g) : Matrix β β ℝ).det) j k)

end Pin
end InfoGeometry.Canonical.ModularKleinPinBerezinianQuantization
end
