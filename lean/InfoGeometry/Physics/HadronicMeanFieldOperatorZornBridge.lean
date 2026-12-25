/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.DiracPauliGamma
import InfoGeometry.Canonical.EmergentSpinorElectromagnetism
import InfoGeometry.Algebra.ZornAlternativeLaws
import InfoGeometry.Physics.OperatorCoefficientZornBdGBridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Dirac hadronic mean-field observables in the operator-Zorn carrier

This owner proves the local finite-dimensional Dirac identities behind the
scalar and vector source terms used by relativistic mean-field models.  It
uses the existing operator-coefficient Zorn product and the existing Dirac
bilinear owner.

The scalar self-energy `S` acts by `S γ⁰` in the one-particle Hamiltonian and
its expectation is `S ψ̄ψ`.  For a real contravariant vector self-energy
`V = (V⁰, Vⁱ)`, the upper diagonal coefficient of the operator-Zorn product
with the Dirac current operators is `V⁰ I - Σᵢ Vⁱ γ⁰γⁱ`; its spinor
expectation is the Lorentz contraction `V⁰ j⁰ - Σᵢ Vⁱ jⁱ`.

The theorem is a finite spinor/operator identity.  `NCZorn DiracMatrix` is
the existing operator-coefficient extension; its product does not construct
an algebra embedding from the non-associative split-octonion Zorn algebra.
These identities do not derive NL3 or DD-PC1 coupling constants, or identify
the massive ω and ρ meson fields as gauge connections.
-/

noncomputable section

namespace InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge

open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Canonical.EmergentSpinorElectromagnetism
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Algebra
open InfoGeometry.Physics.OperatorCoefficientZornBdG.OperatorCoefficientExtension

abbrev DiracOperatorZorn := NCZorn DiracMatrix

/-- The Hilbert-space current operator `γ⁰γᵘ` whose expectation is the
Dirac vector bilinear `ψ̄γᵘψ`. -/
def diracCurrentOperator (mu : Fin 4) : DiracMatrix := gamma0 * gamma mu

/-- The four current operators in the operator-coefficient Zorn four-vector
carrier.  Its diagonal entries are `±I`; the upper and lower three-vector
lanes carry `±αⁱ`, where `αⁱ = γ⁰γⁱ`. -/
def diracCurrentZornOperator : DiracOperatorZorn where
  a := 1
  u := fun i => diracCurrentOperator i.succ
  v := fun i => -diracCurrentOperator i.succ
  b := -1

/-- A real contravariant hadronic vector self-energy, embedded as scalar
operator coefficients in the split-octonion four-vector pattern. -/
def hadronicVectorFieldZornOperator (V : Fin 4 → ℝ) : DiracOperatorZorn where
  a := (V 0 : ℂ) • (1 : DiracMatrix)
  u := fun i => (V i.succ : ℂ) • (1 : DiracMatrix)
  v := fun i => -((V i.succ : ℂ) • (1 : DiracMatrix))
  b := -((V 0 : ℂ) • (1 : DiracMatrix))

/-- The vector-channel Dirac operator obtained from the upper diagonal
coefficient of the operator-Zorn product. -/
def hadronicVectorInteractionOperator (V : Fin 4 → ℝ) : DiracMatrix :=
  (ncZornMul (hadronicVectorFieldZornOperator V) diracCurrentZornOperator).a

/-- Exact operator-level readout of the vector channel.  The minus signs on
the spatial components are the `(+---)` Minkowski metric signs. -/
theorem hadronicVectorInteractionOperator_eq (V : Fin 4 → ℝ) :
    hadronicVectorInteractionOperator V =
      (V 0 : ℂ) • (1 : DiracMatrix) -
        ((V 1 : ℂ) • diracCurrentOperator 1 +
         (V 2 : ℂ) • diracCurrentOperator 2 +
         (V 3 : ℂ) • diracCurrentOperator 3) := by
  simp [hadronicVectorInteractionOperator, hadronicVectorFieldZornOperator,
    diracCurrentZornOperator, diracCurrentOperator, ncZornMul, dotNC]; abel

/-- Spinor expectation is additive in its operator argument. -/
theorem spinorExpectation_add (A B : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (A + B) ψ =
      spinorExpectation A ψ + spinorExpectation B ψ := by
  unfold spinorExpectation
  simp only [Matrix.add_mulVec, Pi.add_apply, _root_.mul_add,
    Finset.sum_add_distrib]

/-- Spinor expectation is additive for differences of operators. -/
theorem spinorExpectation_sub (A B : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (A - B) ψ =
      spinorExpectation A ψ - spinorExpectation B ψ := by
  unfold spinorExpectation
  simp only [Matrix.sub_mulVec, Pi.sub_apply, _root_.mul_sub,
    Finset.sum_sub_distrib]

/-- Spinor expectation is complex-linear in its operator argument. -/
theorem spinorExpectation_smul (c : ℂ) (A : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (c • A) ψ = c * spinorExpectation A ψ := by
  unfold spinorExpectation
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i : Fin 4, star (ψ i) * (c * (A.mulVec ψ i))) =
        ∑ i : Fin 4, c * (star (ψ i) * (A.mulVec ψ i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = c * (∑ i : Fin 4, star (ψ i) * (A.mulVec ψ i)) := by
          rw [← Finset.mul_sum]

/-- The vector mean-field expectation is precisely the Minkowski contraction
of the hadronic self-energy with the Dirac current readouts. -/
theorem hadronicVectorZornProductExpectation_eq_current_pairing
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    spinorExpectation
      (ncZornMul (hadronicVectorFieldZornOperator V) diracCurrentZornOperator).a ψ =
      (V 0 : ℂ) * vectorBilinear 0 ψ -
        ((V 1 : ℂ) * vectorBilinear 1 ψ +
         (V 2 : ℂ) * vectorBilinear 2 ψ +
         (V 3 : ℂ) * vectorBilinear 3 ψ) := by
  change spinorExpectation (hadronicVectorInteractionOperator V) ψ = _
  rw [hadronicVectorInteractionOperator_eq]
  rw [spinorExpectation_sub, spinorExpectation_smul,
    spinorExpectation_add, spinorExpectation_add,
    spinorExpectation_smul, spinorExpectation_smul, spinorExpectation_smul]
  simp [vectorBilinear, diracCurrentOperator, gamma, gamma0_mul_self]

/-- The real-valued Dirac current readout used as the coefficient vector in
the canonical, non-associative split-octonion Zorn algebra. -/
def realDiracCurrent (ψ : DiracSpinor) (μ : Fin 4) : ℝ :=
  (vectorBilinear μ ψ).re

/-- The real current coefficients are unchanged by a pointwise unitary phase
of the Dirac spinor. -/
theorem realDiracCurrent_unit_phase_invariant
    (c : ℂ) (hc : star c * c = 1) (ψ : DiracSpinor) (μ : Fin 4) :
    realDiracCurrent (c • ψ) μ = realDiracCurrent ψ μ := by
  unfold realDiracCurrent
  rw [vectorBilinear_unit_phase_invariant c hc μ ψ]

/-- Embed a real contravariant four-vector into the canonical Zorn
four-potential carrier. -/
def zornMeanFieldFourPotential (V : Fin 4 → ℝ) : ZornVectorMatrix ℝ :=
  zornFourPotential (V 0) (fun i => V i.succ)

/-- Embed the real Dirac current into the same canonical Zorn
four-potential carrier. -/
def zornDiracCurrent (ψ : DiracSpinor) : ZornVectorMatrix ℝ :=
  zornFourPotential (realDiracCurrent ψ 0) (fun i => realDiracCurrent ψ i.succ)

/-- The scalar coordinate of the genuine split-octonion Zorn product of the
mean-field four-vector and the real Dirac current is their (+---) Lorentz
pairing. This uses the canonical non-associative Zorn multiplication. -/
theorem splitOctonionZorn_scalar_pairing
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a =
      V 0 * realDiracCurrent ψ 0 -
        (V 1 * realDiracCurrent ψ 1 +
         V 2 * realDiracCurrent ψ 2 +
         V 3 * realDiracCurrent ψ 3) := by
  simp [zornMeanFieldFourPotential, zornDiracCurrent, realDiracCurrent,
    zornFourPotential, InfoGeometry.Algebra.zvm_mul_def,
    InfoGeometry.Algebra.ZornVectorMatrix.mul, ZornVec3.dot,
    Fin.sum_univ_three]
  ring

/-- Compatibility of the two carriers: the canonical split-octonion Zorn
scalar pairing of the hadronic field and Dirac current equals the real part
of the noncommutative operator-coefficient Zorn expectation. -/
theorem splitOctonionZorn_pairing_eq_dirac_operator_expectation
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a =
      (spinorExpectation
        (ncZornMul (hadronicVectorFieldZornOperator V)
          diracCurrentZornOperator).a ψ).re := by
  rw [splitOctonionZorn_scalar_pairing,
    hadronicVectorZornProductExpectation_eq_current_pairing]
  simp [realDiracCurrent, Complex.mul_re, vectorBilinear_im_eq_zero]

/-- The genuine split-octonion Zorn scalar readout of the field-current
product is invariant under a pointwise unitary spinor phase. -/
theorem splitOctonionZorn_scalar_pairing_unit_phase_invariant
    (V : Fin 4 → ℝ) (c : ℂ) (hc : star c * c = 1) (ψ : DiracSpinor) :
    (zornMeanFieldFourPotential V * zornDiracCurrent (c • ψ)).a =
      (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a := by
  rw [splitOctonionZorn_scalar_pairing V (c • ψ),
    splitOctonionZorn_scalar_pairing V ψ]
  simp only [realDiracCurrent_unit_phase_invariant c hc ψ]

/-- With real field coefficients, the vector-channel operator-Zorn
expectation is real; this reuses the Dirac current reality theorem. -/
theorem hadronicVectorZornProductExpectation_im_eq_zero
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    (spinorExpectation
      (ncZornMul (hadronicVectorFieldZornOperator V) diracCurrentZornOperator).a ψ).im = 0 := by
  rw [hadronicVectorZornProductExpectation_eq_current_pairing]
  simp [Complex.mul_im, vectorBilinear_im_eq_zero]

/-- The field scalar source enters the Dirac Hamiltonian as `S γ⁰`, and its
expectation is exactly `S ψ̄ψ`. -/
def hadronicScalarInteractionOperator (S : ℝ) : DiracMatrix :=
  (S : ℂ) • gamma0

theorem hadronicScalarOperatorExpectation_eq_scalar_density
    (S : ℝ) (ψ : DiracSpinor) :
    spinorExpectation (hadronicScalarInteractionOperator S) ψ =
      (S : ℂ) * scalarBilinear ψ := by
  unfold hadronicScalarInteractionOperator scalarBilinear
  rw [spinorExpectation_smul]

/-- The combined scalar-plus-vector one-particle mean-field Hamiltonian in
the finite Dirac carrier. -/
def hadronicOneBodyMeanFieldOperator (S : ℝ) (V : Fin 4 → ℝ) : DiracMatrix :=
  hadronicScalarInteractionOperator S + hadronicVectorInteractionOperator V

/-- Exact Dirac expectation of the combined scalar and vector mean fields.
The spatial vector signs use the `(+---)` convention. -/
theorem hadronicOneBodyMeanFieldOperator_expectation_eq
    (S : ℝ) (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    spinorExpectation (hadronicOneBodyMeanFieldOperator S V) ψ =
      (S : ℂ) * scalarBilinear ψ +
        ((V 0 : ℂ) * vectorBilinear 0 ψ -
          ((V 1 : ℂ) * vectorBilinear 1 ψ +
           (V 2 : ℂ) * vectorBilinear 2 ψ +
           (V 3 : ℂ) * vectorBilinear 3 ψ)) := by
  unfold hadronicOneBodyMeanFieldOperator
  rw [spinorExpectation_add,
    hadronicScalarOperatorExpectation_eq_scalar_density]
  have hvec : spinorExpectation (hadronicVectorInteractionOperator V) ψ =
      (V 0 : ℂ) * vectorBilinear 0 ψ -
        ((V 1 : ℂ) * vectorBilinear 1 ψ +
         (V 2 : ℂ) * vectorBilinear 2 ψ +
         (V 3 : ℂ) * vectorBilinear 3 ψ) := by
    simpa [hadronicVectorInteractionOperator] using
      hadronicVectorZornProductExpectation_eq_current_pairing V ψ
  rw [hvec]

/-- The combined scalar-plus-vector expectation is invariant under a
pointwise unitary phase when the real mean fields are fixed. -/
theorem hadronicOneBodyMeanFieldOperator_unit_phase_invariant
    (S : ℝ) (V : Fin 4 → ℝ) (c : ℂ) (hc : star c * c = 1)
    (ψ : DiracSpinor) :
    spinorExpectation (hadronicOneBodyMeanFieldOperator S V) (c • ψ) =
      spinorExpectation (hadronicOneBodyMeanFieldOperator S V) ψ := by
  rw [hadronicOneBodyMeanFieldOperator_expectation_eq S V (c • ψ),
    hadronicOneBodyMeanFieldOperator_expectation_eq S V ψ]
  simp [scalarBilinear_unit_phase_invariant c hc,
    vectorBilinear_unit_phase_invariant c hc]

/-- The scalar source occupies the diagonal Zorn channel; its upper
coefficient is the same operator whose expectation gives `S ψ̄ψ`. -/
def hadronicScalarFieldZornOperator (S : ℝ) : DiracOperatorZorn where
  a := hadronicScalarInteractionOperator S
  u := fun _ => 0
  v := fun _ => 0
  b := hadronicScalarInteractionOperator S

@[simp] theorem hadronicScalarFieldZornOperator_readout (S : ℝ) :
    (hadronicScalarFieldZornOperator S).a = hadronicScalarInteractionOperator S := rfl

/-- The scalar-channel state expectation is the upper diagonal coefficient
of the operator-coefficient Zorn element. -/
theorem hadronicScalarZornExpectation_eq_scalar_density
    (S : ℝ) (ψ : DiracSpinor) :
    spinorExpectation (hadronicScalarFieldZornOperator S).a ψ =
      (S : ℂ) * scalarBilinear ψ := by
  simpa [hadronicScalarFieldZornOperator] using
    hadronicScalarOperatorExpectation_eq_scalar_density S ψ

/-- Real scalar self-energy and real Dirac scalar bilinear give a real
operator-Zorn expectation. -/
theorem hadronicScalarZornExpectation_im_eq_zero (S : ℝ) (ψ : DiracSpinor) :
    (spinorExpectation (hadronicScalarFieldZornOperator S).a ψ).im = 0 := by
  rw [hadronicScalarZornExpectation_eq_scalar_density]
  simp [Complex.mul_im, scalarBilinear_im_eq_zero]

/-- Real scalar-density readout used in the scalar subalgebra of the
canonical split-octonion Zorn carrier. -/
def realDiracScalarDensity (ψ : DiracSpinor) : ℝ :=
  (scalarBilinear ψ).re

/-- Embed a real scalar mean field in the central scalar line of the
canonical Zorn algebra. -/
def zornScalarMeanField (S : ℝ) : ZornVectorMatrix ℝ :=
  ZornVectorMatrix.scalar S

/-- Embed the real Dirac scalar density in the same scalar line. -/
def zornDiracScalarDensity (ψ : DiracSpinor) : ZornVectorMatrix ℝ :=
  ZornVectorMatrix.scalar (realDiracScalarDensity ψ)

/-- The actual Zorn product on its scalar subalgebra returns the product of
the scalar mean field and the real Dirac scalar-density readout. -/
theorem splitOctonionZorn_scalar_density_pairing
    (S : ℝ) (ψ : DiracSpinor) :
    (zornScalarMeanField S * zornDiracScalarDensity ψ).a =
      S * realDiracScalarDensity ψ := by
  change (InfoGeometry.Algebra.ZornVectorMatrix.mul
    (ZornVectorMatrix.scalar S)
    (ZornVectorMatrix.scalar (realDiracScalarDensity ψ))).a = _
  rw [InfoGeometry.Algebra.ZornVectorMatrix.scalar_mul]
  rfl

/-- Compatibility of the scalar-channel Dirac expectation with the actual
canonical Zorn scalar product. -/
theorem splitOctonionZorn_scalar_density_eq_dirac_expectation
    (S : ℝ) (ψ : DiracSpinor) :
    (zornScalarMeanField S * zornDiracScalarDensity ψ).a =
      (spinorExpectation (hadronicScalarFieldZornOperator S).a ψ).re := by
  rw [splitOctonionZorn_scalar_density_pairing,
    hadronicScalarZornExpectation_eq_scalar_density]
  simp [realDiracScalarDensity, Complex.mul_re, scalarBilinear_im_eq_zero]

/-- The combined scalar and vector Dirac expectation is the sum of the two
actual canonical Zorn scalar readouts. The vector readout uses the
`(+---)` pairing; the scalar-density readout uses the central scalar line. -/
theorem hadronicOneBodyExpectation_re_eq_zorn_pairings
    (S : ℝ) (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    (zornScalarMeanField S * zornDiracScalarDensity ψ).a +
        (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a =
      (spinorExpectation (hadronicOneBodyMeanFieldOperator S V) ψ).re := by
  rw [splitOctonionZorn_scalar_density_eq_dirac_expectation,
    splitOctonionZorn_pairing_eq_dirac_operator_expectation]
  rw [hadronicOneBodyMeanFieldOperator_expectation_eq]
  rw [hadronicScalarZornExpectation_eq_scalar_density,
    hadronicVectorZornProductExpectation_eq_current_pairing]
  simp [Complex.add_re, Complex.mul_re,
    scalarBilinear_im_eq_zero, vectorBilinear_im_eq_zero]

end InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge

end noncomputable section
