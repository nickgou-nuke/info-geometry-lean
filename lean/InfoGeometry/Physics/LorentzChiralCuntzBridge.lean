/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.ChiralCausalCone
import InfoGeometry.Physics.ChiralPoincareSouriauBridge
import InfoGeometry.Physics.CuntzDeformedSuperPoincare
import InfoGeometry.Physics.FierzIdentities

/-!
# Lorentz action on the chiral algebra and Cuntz-deformed super-Poincaré layer

This file keeps the Lorentz/Poincaré lift finite and algebraic:

* the chiral Lorentz spin group is the concrete matrix group `SL(2,ℂ)`;
* conjugation `X ↦ g X g⁻¹` acts on the chiral matrix algebra;
* a soldered four-vector matrix transforms by the distinct congruence
  `X ↦ g X gᴴ`, which preserves the Hermitian subspace and determinant;
* the induced action on complexified four-momenta obeys the group law and
  preserves the Minkowski quadratic form; explicit infinitesimal Pauli-basis
  formulas give the standard boost and rotation actions;
* the chiral Fierz identity is imported as the completeness/swap theorem;
* the Cuntz-deformed super-Poincaré bracket layer is reused through its native API.

No global analytic covering theorem is claimed here.  The global group law is the
existing Lean group structure on `Matrix.SpecialLinearGroup (Fin 2) ℂ`.
-/

noncomputable section

namespace InfoGeometry.Physics.LorentzChiralCuntzBridge

open Matrix
open ChiralPoincareSouriauBridge

/-- The finite chiral Lorentz spin group used here: concrete `SL(2,ℂ)`. -/
abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- Coerce an `SL(2,ℂ)` element to its concrete `2×2` matrix. -/
def spinMatrix (g : SL2C) : M2C := (g : M2C)

@[simp] theorem spinMatrix_det (g : SL2C) : (spinMatrix g).det = 1 := by
  exact Matrix.SpecialLinearGroup.det_coe g

@[simp] theorem spinMatrix_mul (g h : SL2C) :
    spinMatrix (g * h) = spinMatrix g * spinMatrix h := rfl

@[simp] theorem spinMatrix_one : spinMatrix (1 : SL2C) = (1 : M2C) := rfl

/-- A concrete diagonal `SL(2,ℂ)` element.  The nonzero parameter is explicit. -/
def diagSL2 (a : ℂ) (ha : a ≠ 0) : SL2C :=
  ⟨!![a, 0; 0, a⁻¹], by
    simp [Matrix.det_fin_two, ha]⟩

/-- Exponential diagonal `SL(2,ℂ)` element. -/
def expDiagSL2 (η : ℂ) : SL2C := diagSL2 (Complex.exp η) (Complex.exp_ne_zero η)

@[simp] theorem expDiagSL2_matrix (η : ℂ) :
    spinMatrix (expDiagSL2 η) = !![Complex.exp η, 0; 0, (Complex.exp η)⁻¹] := rfl

/-- Multiplication law for the explicit diagonal one-parameter subgroup. -/
theorem expDiagSL2_mul (η ξ : ℂ) :
    expDiagSL2 η * expDiagSL2 ξ = expDiagSL2 (η + ξ) := by
  apply Subtype.ext
  change spinMatrix (expDiagSL2 η * expDiagSL2 ξ) =
    spinMatrix (expDiagSL2 (η + ξ))
  rw [spinMatrix_mul]
  rw [expDiagSL2_matrix, expDiagSL2_matrix, expDiagSL2_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Complex.exp_add, mul_comm]

/-- The identity member of the explicit diagonal subgroup. -/
theorem expDiagSL2_zero : expDiagSL2 0 = (1 : SL2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expDiagSL2, diagSL2]

/-- Chiral Lorentz action on the matrix/chiral algebra by conjugation. -/
def chiralConjAct (g : SL2C) (X : M2C) : M2C :=
  spinMatrix g * X * spinMatrix g⁻¹

@[simp] theorem chiralConjAct_one (X : M2C) :
    chiralConjAct (1 : SL2C) X = X := by
  simp [chiralConjAct]

/-- The concrete `SL(2,ℂ)` action law on the chiral algebra. -/
theorem chiralConjAct_mul (g h : SL2C) (X : M2C) :
    chiralConjAct (g * h) X = chiralConjAct g (chiralConjAct h X) := by
  simp [chiralConjAct, mul_assoc]

/-- Conjugation is additive on the chiral algebra. -/
theorem chiralConjAct_add (g : SL2C) (X Y : M2C) :
    chiralConjAct g (X + Y) = chiralConjAct g X + chiralConjAct g Y := by
  simp [chiralConjAct, mul_add, add_mul]

/-- Conjugation is multiplicative on the chiral algebra. -/
theorem chiralConjAct_mul_matrix (g : SL2C) (X Y : M2C) :
    chiralConjAct g (X * Y) = chiralConjAct g X * chiralConjAct g Y := by
  calc
    chiralConjAct g (X * Y) = spinMatrix g * X * Y * spinMatrix g⁻¹ := by
      simp [chiralConjAct, mul_assoc]
    _ = spinMatrix g * X * (spinMatrix g⁻¹ * spinMatrix g) * Y * spinMatrix g⁻¹ := by
      rw [← spinMatrix_mul (g⁻¹) g, inv_mul_cancel, spinMatrix_one]
      simp [mul_assoc]
    _ = chiralConjAct g X * chiralConjAct g Y := by
      simp [chiralConjAct, mul_assoc]

/-- The chiral conjugation action preserves the matrix determinant. -/
theorem det_chiralConjAct (g : SL2C) (X : M2C) :
    (chiralConjAct g X).det = X.det := by
  simp [chiralConjAct, Matrix.det_mul]

/-- Adjoint conjugation fixes the scalar matrix; it is therefore distinct
from the Lorentz-vector action, which mixes time and space components. -/
theorem chiralConjAct_fixes_identity (g : SL2C) :
    chiralConjAct g (1 : M2C) = 1 := by
  simp only [chiralConjAct, mul_one]
  rw [← spinMatrix_mul, mul_inv_cancel, spinMatrix_one]

/-- The Lorentz-vector action on a Pauli-soldered matrix is congruence
`X ↦ g X gᴴ`.  This is distinct from `chiralConjAct`, which is conjugation
`X ↦ g X g⁻¹` on the matrix algebra. -/
def lorentzVectorMatrixAction (g : SL2C) (X : M2C) : M2C :=
  spinMatrix g * X * (spinMatrix g)ᴴ

@[simp] theorem lorentzVectorMatrixAction_one (X : M2C) :
    lorentzVectorMatrixAction (1 : SL2C) X = X := by
  simp [lorentzVectorMatrixAction]

/-- Congruence by the spin matrix is a group action. -/
theorem lorentzVectorMatrixAction_mul (g h : SL2C) (X : M2C) :
    lorentzVectorMatrixAction (g * h) X =
      lorentzVectorMatrixAction g (lorentzVectorMatrixAction h X) := by
  simp only [lorentzVectorMatrixAction, spinMatrix_mul, Matrix.conjTranspose_mul]
  noncomm_ring

/-- The Lorentz-vector action is additive in the vector matrix. -/
theorem lorentzVectorMatrixAction_add (g : SL2C) (X Y : M2C) :
    lorentzVectorMatrixAction g (X + Y) =
      lorentzVectorMatrixAction g X + lorentzVectorMatrixAction g Y := by
  simp [lorentzVectorMatrixAction, mul_add, add_mul]

/-- The congruence action preserves the determinant because `det g = 1`. -/
theorem det_lorentzVectorMatrixAction (g : SL2C) (X : M2C) :
    (lorentzVectorMatrixAction g X).det = X.det := by
  simp [lorentzVectorMatrixAction, Matrix.det_mul]

/-- Congruence preserves Hermitian matrices, so it restricts to the real
Minkowski-vector subspace inside the complex matrix carrier. -/
theorem lorentzVectorMatrixAction_preserves_hermitian (g : SL2C) (X : M2C)
    (hX : Xᴴ = X) :
    (lorentzVectorMatrixAction g X)ᴴ = lorentzVectorMatrixAction g X := by
  simp [lorentzVectorMatrixAction, hX]
  noncomm_ring

/-- Infinitesimal action associated with matrix congruence
`X ↦ g X gᴴ`: a tangent matrix `A` acts by `X ↦ AX + XAᴴ`. -/
def lorentzVectorInfinitesimal (A X : M2C) : M2C :=
  A * X + X * Aᴴ

/-- The infinitesimal congruence action is a Lie algebra representation:
commutators of its endomorphisms are induced by matrix commutators. -/
theorem lorentzVectorInfinitesimal_bracket (A B X : M2C) :
    lorentzVectorInfinitesimal A (lorentzVectorInfinitesimal B X) -
      lorentzVectorInfinitesimal B (lorentzVectorInfinitesimal A X) =
    lorentzVectorInfinitesimal (A * B - B * A) X := by
  simp only [lorentzVectorInfinitesimal, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul]
  noncomm_ring

/-- Pauli basis for the four-vector soldering: the scalar direction is `I`,
and the three spatial directions are `σ₁, σ₂, σ₃`. -/
def pauliBasis (i : Fin 3) : M2C :=
  if i = 0 then σ1 else if i = 1 then σ2 else σ3

/-- Three-dimensional Levi-Civita coefficients with the convention
`ε₀₁₂ = ε₁₂₀ = ε₂₀₁ = 1`. -/
def epsilon3 (i j k : Fin 3) : ℤ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 1 else
  if i = 1 ∧ j = 2 ∧ k = 0 then 1 else
  if i = 2 ∧ j = 0 ∧ k = 1 then 1 else
  if i = 0 ∧ j = 2 ∧ k = 1 then -1 else
  if i = 2 ∧ j = 1 ∧ k = 0 then -1 else
  if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0

/-- Hermitian boost generators in the defining Weyl representation. -/
def boostSpinorGenerator (i : Fin 3) : M2C :=
  (1 / 2 : ℂ) • pauliBasis i

/-- Anti-Hermitian rotation generators in the defining Weyl representation. -/
def rotationSpinorGenerator (i : Fin 3) : M2C :=
  (-Complex.I / 2 : ℂ) • pauliBasis i

/-- A boost sends the time basis vector to the matching spatial Pauli matrix. -/
theorem boostInfinitesimal_time (i : Fin 3) :
    lorentzVectorInfinitesimal (boostSpinorGenerator i) 1 = pauliBasis i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [lorentzVectorInfinitesimal, boostSpinorGenerator, pauliBasis,
      σ1, σ2, σ3, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two] <;> ring

/-- A boost sends a spatial Pauli basis vector to the time vector exactly
when the boost axis matches that spatial index. -/
theorem boostInfinitesimal_space (i j : Fin 3) :
    lorentzVectorInfinitesimal (boostSpinorGenerator i) (pauliBasis j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [lorentzVectorInfinitesimal, boostSpinorGenerator, pauliBasis,
      σ1, σ2, σ3, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_sq]

/-- Spatial rotations fix the time basis vector. -/
theorem rotationInfinitesimal_time (i : Fin 3) :
    lorentzVectorInfinitesimal (rotationSpinorGenerator i) 1 = 0 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [lorentzVectorInfinitesimal, rotationSpinorGenerator,
      pauliBasis, σ1, σ2, σ3, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMul_eq_sum,
      Fin.sum_univ_two] <;> ring

/-- Rotations act on the spatial Pauli basis by the standard vector cross
product, with coefficients fixed by `epsilon3`. -/
theorem rotationInfinitesimal_space (i j : Fin 3) :
    lorentzVectorInfinitesimal (rotationSpinorGenerator i) (pauliBasis j) =
      ∑ k : Fin 3, (epsilon3 i j k : ℂ) • pauliBasis k := by
  fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [lorentzVectorInfinitesimal, rotationSpinorGenerator,
      pauliBasis, epsilon3, σ1, σ2, σ3, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMul_eq_sum,
      Fin.sum_univ_three, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_sq]

/-- Recover a complexified four-momentum from an arbitrary `2×2` matrix by Pauli traces. -/
def fourMomentumOfMatrix (X : M2C) : FourMomentum where
  E := recoverE X
  px := recoverPx X
  py := recoverPy X
  pz := recoverPz X

/-- Pauli soldering and trace recovery round-trip for every `2×2` complex matrix. -/
theorem pauliMomentum_fourMomentumOfMatrix (X : M2C) :
    pauliMomentum (fourMomentumOfMatrix X) = X := by
  have hI_sq : (Complex.I : ℂ) ^ 2 = -1 := by
    rw [sq, Complex.I_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourMomentumOfMatrix, pauliMomentum, recoverE, recoverPx, recoverPy, recoverPz,
      σ1, σ2, σ3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  all_goals rw [hI_sq]
  all_goals ring_nf

/-- Equality of Pauli-soldered matrices detects equality of complexified four-momenta. -/
theorem fourMomentum_ext_of_pauliMomentum_eq {P Q : FourMomentum}
    (h : pauliMomentum P = pauliMomentum Q) : P = Q := by
  cases P with
  | mk E px py pz =>
  cases Q with
  | mk E' px' py' pz' =>
    have hE : E = E' := by simpa using congrArg recoverE h
    have hpx : px = px' := by simpa using congrArg recoverPx h
    have hpy : py = py' := by simpa using congrArg recoverPy h
    have hpz : pz = pz' := by simpa using congrArg recoverPz h
    subst hE
    subst hpx
    subst hpy
    subst hpz
    rfl

/-- Addition of complexified four-momenta, kept local to avoid typeclass commitments. -/
def addFourMomentum (P Q : FourMomentum) : FourMomentum where
  E := P.E + Q.E
  px := P.px + Q.px
  py := P.py + Q.py
  pz := P.pz + Q.pz

/-- Zero complexified four-momentum, kept local to avoid typeclass commitments. -/
def zeroFourMomentum : FourMomentum where
  E := 0
  px := 0
  py := 0
  pz := 0

/-- Pauli soldering is additive for the local four-momentum addition. -/
theorem pauliMomentum_add (P Q : FourMomentum) :
    pauliMomentum (addFourMomentum P Q) = pauliMomentum P + pauliMomentum Q := by
  cases P
  cases Q
  ext i j
  fin_cases i <;> fin_cases j <;> simp [addFourMomentum, pauliMomentum] <;> ring

/-- Pauli soldering sends the local zero four-momentum to the zero matrix. -/
theorem pauliMomentum_zero : pauliMomentum zeroFourMomentum = (0 : M2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroFourMomentum, pauliMomentum]

/-- The induced Lorentz-vector action on complexified soldered four-momenta,
transported through the Pauli matrix by `X ↦ g X gᴴ`. -/
def spinLorentzAction (g : SL2C) (P : FourMomentum) : FourMomentum :=
  fourMomentumOfMatrix (lorentzVectorMatrixAction g (pauliMomentum P))

/-- Pauli soldering intertwines the four-vector action with matrix congruence. -/
theorem pauliMomentum_spinLorentzAction (g : SL2C) (P : FourMomentum) :
    pauliMomentum (spinLorentzAction g P) =
      lorentzVectorMatrixAction g (pauliMomentum P) := by
  exact pauliMomentum_fourMomentumOfMatrix _

/-- The induced four-vector action preserves the Hermitian Pauli slice, which
is the real Minkowski form inside the complexified momentum carrier. -/
theorem spinLorentzAction_preserves_hermitianSlice (g : SL2C) (P : FourMomentum)
    (hP : (pauliMomentum P)ᴴ = pauliMomentum P) :
    (pauliMomentum (spinLorentzAction g P))ᴴ =
      pauliMomentum (spinLorentzAction g P) := by
  rw [pauliMomentum_spinLorentzAction]
  exact lorentzVectorMatrixAction_preserves_hermitian g _ hP

/-- Identity acts as the identity on soldered complexified four-momenta. -/
theorem spinLorentzAction_one (P : FourMomentum) :
    spinLorentzAction (1 : SL2C) P = P := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  rw [pauliMomentum_spinLorentzAction]
  simp

/-- The soldered Lorentz action obeys the group law. -/
theorem spinLorentzAction_mul (g h : SL2C) (P : FourMomentum) :
    spinLorentzAction (g * h) P = spinLorentzAction g (spinLorentzAction h P) := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  rw [pauliMomentum_spinLorentzAction, pauliMomentum_spinLorentzAction,
    pauliMomentum_spinLorentzAction]
  exact lorentzVectorMatrixAction_mul g h (pauliMomentum P)

/-- The soldered Lorentz action is additive on complexified four-momenta. -/
theorem spinLorentzAction_add (g : SL2C) (P Q : FourMomentum) :
    spinLorentzAction g (addFourMomentum P Q) =
      addFourMomentum (spinLorentzAction g P) (spinLorentzAction g Q) := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  rw [pauliMomentum_spinLorentzAction, pauliMomentum_add,
    lorentzVectorMatrixAction_add,
    ← pauliMomentum_spinLorentzAction, ← pauliMomentum_spinLorentzAction,
    ← pauliMomentum_add]

/-- The induced soldered action preserves the complexified Minkowski quadratic form. -/
theorem spinLorentzAction_preserves_minkowskiSq (g : SL2C) (P : FourMomentum) :
    minkowskiSq (spinLorentzAction g P) = minkowskiSq P := by
  rw [← det_pauliMomentum, pauliMomentum_spinLorentzAction,
    det_lorentzVectorMatrixAction, det_pauliMomentum]

/-- The diagonal `SL(2,ℂ)` element `diag(2, 1/2)` acts as a genuine boost:
the rest unit four-vector acquires nonzero energy and z-momentum components. -/
theorem spinLorentzAction_diagBoost_rest :
    spinLorentzAction (diagSL2 (2 : ℂ) (by norm_num))
        ⟨1, 0, 0, 0⟩ = ⟨(17 / 8 : ℂ), 0, 0, (15 / 8 : ℂ)⟩ := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  rw [pauliMomentum_spinLorentzAction]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lorentzVectorMatrixAction, diagSL2, spinMatrix,
      pauliMomentum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  all_goals
    rw [starRingEnd_apply]
    norm_num

/-! ## Complexified Poincaré action built over the chiral Lorentz action -/

/-- A finite complexified Poincaré element: chiral Lorentz spin element plus translation. -/
structure ChiralPoincareElement where
  Λ : SL2C
  a : FourMomentum

/-- Affine action on complexified soldered vectors: `P ↦ ΛP + a`. -/
def chiralPoincareAct (g : ChiralPoincareElement) (P : FourMomentum) : FourMomentum :=
  addFourMomentum (spinLorentzAction g.Λ P) g.a

/-- Identity complexified Poincaré element. -/
def chiralPoincareId : ChiralPoincareElement where
  Λ := 1
  a := zeroFourMomentum

/-- Semidirect-product composition: `(Λ,a)(Μ,b)=(ΛΜ, a + Λb)`. -/
def chiralPoincareComp (g h : ChiralPoincareElement) : ChiralPoincareElement where
  Λ := g.Λ * h.Λ
  a := addFourMomentum g.a (spinLorentzAction g.Λ h.a)

/-- The identity complexified Poincaré element acts as the identity. -/
theorem chiralPoincareAct_id (P : FourMomentum) :
    chiralPoincareAct chiralPoincareId P = P := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  simp [chiralPoincareAct, chiralPoincareId, addFourMomentum, zeroFourMomentum,
    spinLorentzAction_one]

/-- The affine Poincaré action obeys the semidirect-product group law. -/
theorem chiralPoincareAct_comp (g h : ChiralPoincareElement) (P : FourMomentum) :
    chiralPoincareAct (chiralPoincareComp g h) P =
      chiralPoincareAct g (chiralPoincareAct h P) := by
  apply fourMomentum_ext_of_pauliMomentum_eq
  simp only [chiralPoincareAct, chiralPoincareComp]
  rw [spinLorentzAction_mul, spinLorentzAction_add]
  repeat rw [pauliMomentum_add]
  abel

/-- The Lorentz part of a complexified Poincaré element preserves the mass Casimir. -/
theorem chiralPoincare_lorentzPart_preserves_minkowskiSq
    (g : ChiralPoincareElement) (P : FourMomentum) :
    minkowskiSq (spinLorentzAction g.Λ P) = minkowskiSq P :=
  spinLorentzAction_preserves_minkowskiSq g.Λ P

/-! ## Cuntz-deformed transport over the same chiral Lorentz matrices -/

/-- Cuntz super-Poincaré spin transport by an `SL(2,ℂ)` chiral matrix. -/
def sl2cSpinTransport (g : SL2C) (X : M2C) : M2C :=
  CuntzDeformedSuperPoincare.spinTransport (spinMatrix g) (spinMatrix g⁻¹) X

/-- The Cuntz spin transport is exactly the chiral conjugation action. -/
theorem sl2cSpinTransport_eq_chiralConjAct (g : SL2C) (X : M2C) :
    sl2cSpinTransport g X = chiralConjAct g X := rfl

/-- The transported operator-valued super-Poincaré relation over `SL(2,ℂ)`. -/
theorem sl2c_transportedRelation_holds
    (g : SL2C) (S : CuntzDeformedSuperPoincare.ChiralOperatorPresentation) :
    CuntzDeformedSuperPoincare.transportedRelation
      (spinMatrix g) (spinMatrix g⁻¹) S :=
  CuntzDeformedSuperPoincare.transportedRelation_holds (spinMatrix g) (spinMatrix g⁻¹) S

/-! ## Weyl/chiral Lorentz generators in the `2×2` representation -/

/-- Rotations in the left Weyl/chiral spin representation. -/
def Jx : M2C := (1 / 2 : ℂ) • σ1
def Jy : M2C := (1 / 2 : ℂ) • σ2
def Jz : M2C := (1 / 2 : ℂ) • σ3

/-- Boosts in the left Weyl/chiral spin representation. -/
def Kx : M2C := Complex.I • Jx
def Ky : M2C := Complex.I • Jy
def Kz : M2C := Complex.I • Jz

def commM (A B : M2C) : M2C := A * B - B * A

theorem comm_Jx_Jy : commM Jx Jy = Complex.I • Jz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commM, Jx, Jy, Jz, σ1, σ2, σ3, Matrix.smul_apply, Matrix.sub_apply] <;>
    ring_nf

theorem comm_Jx_Ky : commM Jx Ky = Complex.I • Kz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commM, Jx, Ky, Kz, Jy, Jz, σ1, σ2, σ3, Matrix.smul_apply,
      Matrix.sub_apply] <;>
    ring_nf

theorem comm_Kx_Ky : commM Kx Ky = -Complex.I • Jz := by
  have hI_sq : (Complex.I : ℂ) ^ 2 = -1 := by
    rw [sq, Complex.I_mul_I]
  have hI_cube : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc
      (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = (-1) * Complex.I := by rw [hI_sq]
      _ = -Complex.I := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commM, Kx, Ky, Jx, Jy, Jz, σ1, σ2, σ3, Matrix.smul_apply,
      Matrix.sub_apply] <;>
    ring_nf
  all_goals rw [hI_cube]
  all_goals ring_nf

/- The imported Fierz completeness proposition on the concrete chiral carrier. -/
def chiralFierzStatement : Prop :=
    (1/2 : ℂ) • (Matrix.kroneckerMap (fun (a b : ℂ) => a * b)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.kroneckerMap (fun (a b : ℂ) => a * b)
        ChiralCausalCone.σ3c ChiralCausalCone.σ3c) +
    Matrix.kroneckerMap (fun (a b : ℂ) => a * b)
      ChiralCausalCone.σPlus ChiralCausalCone.σMinus +
    Matrix.kroneckerMap (fun (a b : ℂ) => a * b)
      ChiralCausalCone.σMinus ChiralCausalCone.σPlus = FierzIdentities.Swap

/- The concrete chiral Fierz proposition is proved by the imported owner theorem. -/
theorem chiralFierzStatement_proof : chiralFierzStatement := by
  exact FierzIdentities.chiral_fierz_identity

/-- The finite Lorentz/chiral/Cuntz synthesis theorem. -/
theorem lorentz_chiral_cuntz_synthesis (g h : SL2C) (P : FourMomentum)
    (β : ℂ) (x y : M2C) :
    chiralConjAct (g * h) (pauliMomentum P) =
      chiralConjAct g (chiralConjAct h (pauliMomentum P)) ∧
    spinLorentzAction (g * h) P = spinLorentzAction g (spinLorentzAction h P) ∧
    minkowskiSq (spinLorentzAction g P) = minkowskiSq P ∧
    commM Jx Jy = Complex.I • Jz ∧
    commM Jx Ky = Complex.I • Kz ∧
    commM Kx Ky = -Complex.I • Jz ∧
    chiralFierzStatement ∧
    SupergradedCuntzBdG.affineSuperBracket β SupergradedCuntzBdG.Z2Parity.odd
        SupergradedCuntzBdG.Z2Parity.odd x y =
      (1 - β) • SupergradedCuntzBdG.lieBracket x y +
        β • SupergradedCuntzBdG.jordanProduct x y := by
  constructor
  · simpa using chiralConjAct_mul g h (pauliMomentum P)
  constructor
  · simpa using spinLorentzAction_mul g h P
  constructor
  · simpa using spinLorentzAction_preserves_minkowskiSq g P
  constructor
  · simpa using comm_Jx_Jy
  constructor
  · simpa using comm_Jx_Ky
  constructor
  · simpa using comm_Kx_Ky
  constructor
  · exact chiralFierzStatement_proof
  · simpa using CuntzDeformedSuperPoincare.cuntzDeformed_odd_odd_lie_jordan_split β x y

/-- Full finite synthesis: adjoint action on chiral matrices, the distinct
soldered vector action, Fierz completeness, complexified Poincaré semidirect
product, and Cuntz-deformed operator super-Poincaré transport. -/
theorem lorentz_chiral_poincare_cuntz_synthesis
    (g h : SL2C) (G H : ChiralPoincareElement) (P : FourMomentum)
    (S : CuntzDeformedSuperPoincare.ChiralOperatorPresentation)
    (β : ℂ) (x y : M2C) :
    chiralConjAct (g * h) (pauliMomentum P) =
      chiralConjAct g (chiralConjAct h (pauliMomentum P)) ∧
    spinLorentzAction (g * h) P = spinLorentzAction g (spinLorentzAction h P) ∧
    chiralPoincareAct (chiralPoincareComp G H) P =
      chiralPoincareAct G (chiralPoincareAct H P) ∧
    minkowskiSq (spinLorentzAction g P) = minkowskiSq P ∧
    chiralFierzStatement ∧
    CuntzDeformedSuperPoincare.transportedRelation
      (spinMatrix g) (spinMatrix g⁻¹) S ∧
    SupergradedCuntzBdG.affineSuperBracket β SupergradedCuntzBdG.Z2Parity.odd
        SupergradedCuntzBdG.Z2Parity.odd x y =
      (1 - β) • SupergradedCuntzBdG.lieBracket x y +
        β • SupergradedCuntzBdG.jordanProduct x y := by
  constructor
  · simpa using chiralConjAct_mul g h (pauliMomentum P)
  constructor
  · simpa using spinLorentzAction_mul g h P
  constructor
  · simpa using chiralPoincareAct_comp G H P
  constructor
  · simpa using spinLorentzAction_preserves_minkowskiSq g P
  constructor
  · exact chiralFierzStatement_proof
  constructor
  · simpa using sl2c_transportedRelation_holds g S
  · simpa using CuntzDeformedSuperPoincare.cuntzDeformed_odd_odd_lie_jordan_split β x y

end InfoGeometry.Physics.LorentzChiralCuntzBridge

end noncomputable section
