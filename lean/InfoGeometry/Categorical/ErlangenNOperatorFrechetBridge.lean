/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.Erlangen2FunctorOntology
import InfoGeometry.Canonical.CEOneFormNOperatorBridge
import InfoGeometry.Canonical.OperatorFrechetDerivationJet
import InfoGeometry.Optics.OperatorDerivationForms
import InfoGeometry.OperatorAlgebra.DerivationDifferentialForms

/-!
# Erlangen functoriality of operator one-form families and Fréchet directions

For each associative operator algebra, an observable family `a : Fin n → A`
defines an actual `NOperatorForm` on the commutator Lie algebra by
`X ↦ [X,aᵢ]`. The existing `Erlangen` functor transports this family
covariantly along its algebra map. On normed complete algebras, the same
commutator is the degree-zero Chevalley--Eilenberg form evaluated on the
continuous inner Fréchet derivation, and is the Fréchet derivative of that
derivation at every base point.

Here `NOperatorForm n` retains the repository owner's precise meaning: a
finite family of pointwise operator one-forms. The linearity of this specific
commutator family is proved below; it is not inferred for arbitrary families.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.ErlangenNOperatorFrechetBridge

open CategoryTheory
open InfoGeometry.Categorical.Erlangen2FunctorOntology
open InfoGeometry.Canonical.CEOneFormNOperatorBridge
open InfoGeometry.Canonical.OperatorFrechetDerivationJet
open InfoGeometry.Optics.OperatorDerivationForms
open InfoGeometry.OperatorAlgebra.DerivationDifferentialForms

universe u

section AlgebraicErlangenForm

variable {A : Type u} [Ring A] [Algebra ℝ A]

/-- The commutator action of the Erlangen Lie algebra on a finite family of
operator observables, stored in the existing `NOperatorForm` carrier. -/
def erlangenAdjointNOperatorForm (n : ℕ) (a : Fin n → A) :
    NOperatorForm n (Point := Unit) (Tangent := AssocLie A) (Value := A) :=
  fun i _ x => x.val * a i - a i * x.val

omit [Algebra ℝ A] in
@[simp] theorem erlangenAdjointNOperatorForm_apply
    (n : ℕ) (a : Fin n → A) (i : Fin n) (x : AssocLie A) :
    erlangenAdjointNOperatorForm n a i () x = x.val * a i - a i * x.val :=
  rfl

omit [Algebra ℝ A] in
/-- Each component of the commutator `NOperatorForm` is additive in its
Erlangen tangent direction. -/
theorem erlangenAdjointNOperatorForm_add
    (n : ℕ) (a : Fin n → A) (i : Fin n) (x y : AssocLie A) :
    erlangenAdjointNOperatorForm n a i () (x + y) =
      erlangenAdjointNOperatorForm n a i () x + erlangenAdjointNOperatorForm n a i () y := by
  simp [erlangenAdjointNOperatorForm, AssocLie.add_val]
  noncomm_ring

/-- Each component of the commutator `NOperatorForm` is real-linear in its
Erlangen tangent direction. -/
theorem erlangenAdjointNOperatorForm_smul
    (n : ℕ) (a : Fin n → A) (i : Fin n) (r : ℝ) (x : AssocLie A) :
    erlangenAdjointNOperatorForm n a i () (r • x) =
      r • erlangenAdjointNOperatorForm n a i () x := by
  simp only [erlangenAdjointNOperatorForm, AssocLie.smul_val]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

/-- Naturality of the commutator `NOperatorForm` along the existing
`Erlangen : SymPairCat ⥤ HomSpaceCat` functor. The observable family in the
target is its actual image under the non-unital algebra homomorphism. -/
theorem erlangenAdjointNOperatorForm_natural
    {X Y : SymPairObj.{u}} (f : SymPairHom X Y)
    (n : ℕ) (a : Fin n → X.A) (i : Fin n) (x : AssocLie X.A) :
    erlangenAdjointNOperatorForm n (fun j => f.toNonUnitalAlgHom (a j)) i ()
        ((Erlangen.map f).lieHom x) =
      f.toNonUnitalAlgHom (erlangenAdjointNOperatorForm n a i () x) := by
  change f.toNonUnitalAlgHom x.val * f.toNonUnitalAlgHom (a i) -
      f.toNonUnitalAlgHom (a i) * f.toNonUnitalAlgHom x.val =
    f.toNonUnitalAlgHom (x.val * a i - a i * x.val)
  rw [← map_mul f.toNonUnitalAlgHom, ← map_mul f.toNonUnitalAlgHom,
    ← map_sub f.toNonUnitalAlgHom]

end AlgebraicErlangenForm

section FrechetCERealization

variable {A : Type u}
  [NormedRing A] [NormedAlgebra ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- Complex-linear inner derivation as a continuous Fréchet derivation. Its
real restriction uses the existing scalar-forgetting adapter below, avoiding
a second, incompatible `NormedSpace ℝ A` structure. -/
def erlangenComplexInnerCLM (a : A) : A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A) a - (ContinuousLinearMap.mul ℂ A).flip a

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
@[simp] theorem erlangenComplexInnerCLM_apply (a x : A) :
    erlangenComplexInnerCLM a x = a * x - x * a := by
  simp [erlangenComplexInnerCLM, ContinuousLinearMap.mul_apply']

def erlangenComplexInnerFrechetDerivation (a : A) :
    FrechetOperatorDerivation ℂ A where
  toContinuousLinearMap := erlangenComplexInnerCLM a
  leibniz := by
    intro x y
    rw [erlangenComplexInnerCLM_apply, erlangenComplexInnerCLM_apply,
      erlangenComplexInnerCLM_apply]
    noncomm_ring

/-- The canonical continuous inner derivation direction associated with an
Erlangen tangent operator. -/
def erlangenInnerFrechetDirection (x : AssocLie A) :
    (realDerivationsLane A).L :=
  FrechetBridge.toRealDerivation
    (restrictScalarsReal (erlangenComplexInnerFrechetDerivation x.val))

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
@[simp] theorem erlangenInnerFrechetDirection_action
    (x : AssocLie A) (z : A) :
    (realDerivationsLane A).operatorAction (erlangenInnerFrechetDirection x) z =
      x.val * z - z * x.val := by
  rfl

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- The finite CE `NOperatorForm` family of the observable family `a`, built
from the native degree-zero CE differential already owned by
`DerivationDifferentialForms`. -/
def erlangenCEOperatorFamily (n : ℕ) (a : Fin n → A) :
    NOperatorForm n (Point := Unit) (Tangent := (realDerivationsLane A).L)
      (Value := A) :=
  ofCEFamily (realDerivationsLane A) n
    (fun i => exteriorDerivativeZero (realDerivationsLane A) (a i))

@[simp] theorem erlangenCEOperatorFamily_inner_eq_adjoint
    (n : ℕ) (a : Fin n → A) (i : Fin n) (x : AssocLie A) :
    erlangenCEOperatorFamily n a i () (erlangenInnerFrechetDirection x) =
      erlangenAdjointNOperatorForm n a i () x := by
  change (realDerivationsLane A).operatorAction
      (erlangenInnerFrechetDirection x) (a i) = _
  exact erlangenInnerFrechetDirection_action x (a i)

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
/-- The Erlangen commutator form is exactly the derivative of its inner
Fréchet derivation; the base point is arbitrary because this derivation is a
continuous linear map. -/
theorem erlangenAdjointNOperatorForm_eq_frechetDerivative
    (n : ℕ) (a : Fin n → A) (i : Fin n) (x : AssocLie A) (b : A) :
    erlangenAdjointNOperatorForm n a i () x =
      fderiv ℝ
        (restrictScalarsReal (erlangenComplexInnerFrechetDerivation x.val))
        b (a i) := by
  change x.val * a i - a i * x.val =
    fderiv ℝ
      (restrictScalarsReal (erlangenComplexInnerFrechetDerivation x.val))
      b (a i)
  symm
  exact congrArg (fun L : A →L[ℝ] A => L (a i))
    (FrechetOperatorDerivation.hasFDerivAt
      (restrictScalarsReal (erlangenComplexInnerFrechetDerivation x.val)) b).fderiv

/-- One commutative square packages the two identifications used by the
Erlangen functor: the CE `NOperatorForm` evaluated on the inner Fréchet
direction is the transported commutator form, and that value is the Fréchet
derivative readout. -/
theorem erlangen_noperator_ce_frechet_square
    (n : ℕ) (a : Fin n → A) (i : Fin n) (x : AssocLie A) (b : A) :
    erlangenCEOperatorFamily n a i () (erlangenInnerFrechetDirection x) =
        erlangenAdjointNOperatorForm n a i () x ∧
      erlangenAdjointNOperatorForm n a i () x =
        fderiv ℝ
          (restrictScalarsReal (erlangenComplexInnerFrechetDerivation x.val))
          b (a i) := by
  exact ⟨erlangenCEOperatorFamily_inner_eq_adjoint n a i x,
    erlangenAdjointNOperatorForm_eq_frechetDerivative n a i x b⟩

end FrechetCERealization

#print axioms erlangenAdjointNOperatorForm_natural
#print axioms erlangenCEOperatorFamily_inner_eq_adjoint
#print axioms erlangenAdjointNOperatorForm_eq_frechetDerivative
#print axioms erlangen_noperator_ce_frechet_square

end InfoGeometry.Categorical.ErlangenNOperatorFrechetBridge

end
