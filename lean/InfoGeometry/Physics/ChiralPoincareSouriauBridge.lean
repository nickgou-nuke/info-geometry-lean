/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Chiral supercharges, Poincaré momentum, and Souriau beta vector

This file is the finite Pauli-soldering bridge:

* the carrier is the complexification of four-momentum; when its four
  coordinates are real, Pauli soldering gives the Hermitian spinor matrix
  `P_{α dotα}=P_μ σ^μ_{α dotα}`;
* the chiral SUSY relation is recorded as
  `{Q_α,Q̄_dotα}=2 P_{α dotα}`;
* the inverse Pauli traces recover `E,px,py,pz`;
* `det(P_μ σ^μ)=E²-px²-py²-pz²`, the mass Casimir;
* a Souriau inverse-temperature vector `β^μ=u^μ/T` is the dual covector paired
  with momentum.

This file does not construct Weyl-supercharge operators.  `ChiralSUSYRelationWitness`
is relation data supplied with a proof of the displayed anticommutator equation;
the file proves only the Pauli/Poincaré/Souriau identities that follow from
that equation.  A representation with four odd operators and their graded
commutation relations is a separate construction.
-/

noncomputable section

namespace InfoGeometry.Physics.ChiralPoincareSouriauBridge

open Matrix
open scoped BigOperators

abbrev M2C := InfoGeometry.Algebra.FiniteSpin.Mat2C

/-- Pauli σ₁. -/
def σ1 : M2C := !![0, 1; 1, 0]

/-- Pauli σ₂. -/
def σ2 : M2C := !![0, -Complex.I; Complex.I, 0]

/-- Pauli σ₃. -/
def σ3 : M2C := !![1, 0; 0, -1]

/-- A complexified momentum four-vector; the real Minkowski vectors are the
subspace whose Pauli-soldered matrices are Hermitian. -/
structure FourMomentum where
  E : ℂ
  px : ℂ
  py : ℂ
  pz : ℂ

/-- Rest-frame unit momentum, a concrete nonzero point of the complexified
four-momentum carrier. -/
def restFrameMomentum : FourMomentum := ⟨1, 0, 0, 0⟩

/-- Minkowski quadratic/Casimir with mostly-minus convention. -/
def minkowskiSq (P : FourMomentum) : ℂ :=
  P.E ^ 2 - P.px ^ 2 - P.py ^ 2 - P.pz ^ 2

/-- Pauli soldering: `P_{α dotα}=P_μ σ^μ_{α dotα}`. -/
def pauliMomentum (P : FourMomentum) : M2C :=
  !![P.E + P.pz, P.px - Complex.I * P.py;
     P.px + Complex.I * P.py, P.E - P.pz]

/-- Explicit determinant of the Pauli-soldered momentum matrix: the mass Casimir. -/
theorem det_pauliMomentum (P : FourMomentum) :
    (pauliMomentum P).det = minkowskiSq P := by
  cases P with
  | mk E px py pz =>
    simp [pauliMomentum, minkowskiSq]
    ring_nf
    simp
    ring

/-- A witness for the displayed chiral super-Poincaré relation.

This record stores the momentum and a matrix already assumed to equal its
Pauli-soldered value.  It does not contain the odd operators `Q_α` and
`Q̄_dotα` whose anticommutator would construct `antiQQbar`; therefore it is
relation data, not a representation of the super-Poincaré algebra. -/
structure ChiralSUSYRelationWitness where
  P : FourMomentum
  antiQQbar : M2C
  relation_holds : antiQQbar = (2 : ℂ) • pauliMomentum P

/-- A concrete rest-frame witness of the matrix relation.  This witnesses
only the stored equation, not an underlying odd-operator representation. -/
def restFrameSUSYRelationWitness : ChiralSUSYRelationWitness where
  P := restFrameMomentum
  antiQQbar := (2 : ℂ) • pauliMomentum restFrameMomentum
  relation_holds := rfl

/-- Momentum spinor matrix read from the relation witness. -/
def momentumSpinorFromRelationWitness (S : ChiralSUSYRelationWitness) : M2C :=
  (1 / 2 : ℂ) • S.antiQQbar

/-- The supplied matrix relation recovers the Pauli-soldered momentum. -/
theorem momentum_from_relation_witness (S : ChiralSUSYRelationWitness) :
    momentumSpinorFromRelationWitness S = pauliMomentum S.P := by
  rw [momentumSpinorFromRelationWitness, S.relation_holds]
  ext i j
  simp [Matrix.smul_apply]

/-- Energy recovered by inverse Pauli trace. -/
def recoverE (A : M2C) : ℂ := (1 / 2 : ℂ) * Matrix.trace A

/-- x-momentum recovered by inverse Pauli trace. -/
def recoverPx (A : M2C) : ℂ := (1 / 2 : ℂ) * Matrix.trace (A * σ1)

/-- y-momentum recovered by inverse Pauli trace. -/
def recoverPy (A : M2C) : ℂ := (1 / 2 : ℂ) * Matrix.trace (A * σ2)

/-- z-momentum recovered by inverse Pauli trace. -/
def recoverPz (A : M2C) : ℂ := (1 / 2 : ℂ) * Matrix.trace (A * σ3)

@[simp] theorem recoverE_pauliMomentum (P : FourMomentum) :
    recoverE (pauliMomentum P) = P.E := by
  cases P with
  | mk E px py pz =>
    have hscalar : (1 / 2 : ℂ) * ((E + pz) + (E - pz)) = E := by ring
    simpa [recoverE, pauliMomentum, Matrix.trace, Fin.sum_univ_two] using hscalar

@[simp] theorem recoverPx_pauliMomentum (P : FourMomentum) :
    recoverPx (pauliMomentum P) = P.px := by
  cases P with
  | mk E px py pz =>
    have hscalar : (1 / 2 : ℂ) * ((px - Complex.I * py) + (px + Complex.I * py)) = px := by ring
    simpa [recoverPx, pauliMomentum, σ1, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] using hscalar

@[simp] theorem recoverPy_pauliMomentum (P : FourMomentum) :
    recoverPy (pauliMomentum P) = P.py := by
  cases P with
  | mk E px py pz =>
    have hscalar : (1 / 2 : ℂ) * ((px - Complex.I * py) * Complex.I + -((px + Complex.I * py) * Complex.I)) = py := by
      calc
        (1 / 2 : ℂ) *
            ((px - Complex.I * py) * Complex.I + -((px + Complex.I * py) * Complex.I)) =
            -(Complex.I ^ 2 * py) := by ring
        _ = py := by rw [Complex.I_sq]; ring
    simpa [recoverPy, pauliMomentum, σ2, Matrix.trace, Fin.sum_univ_two] using hscalar

@[simp] theorem recoverPz_pauliMomentum (P : FourMomentum) :
    recoverPz (pauliMomentum P) = P.pz := by
  cases P with
  | mk E px py pz =>
    have hscalar : (1 / 2 : ℂ) * ((E + pz) + (pz - E)) = pz := by ring
    simpa [recoverPz, pauliMomentum, σ3, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] using hscalar

/-- The inverse Pauli transform recovers all four components from `{Q,Q̄}/2`. -/
theorem relation_witness_pauli_inverse (S : ChiralSUSYRelationWitness) :
    recoverE (momentumSpinorFromRelationWitness S) = S.P.E ∧
    recoverPx (momentumSpinorFromRelationWitness S) = S.P.px ∧
    recoverPy (momentumSpinorFromRelationWitness S) = S.P.py ∧
    recoverPz (momentumSpinorFromRelationWitness S) = S.P.pz := by
  rw [momentum_from_relation_witness S]
  simp

/-! ## Twistor/null factorization -/

/-- Rank-one spinor-helicity/twistor momentum `λ_α \tilde λ_{dotα}`. -/
def spinorOuter (lam mu : Fin 2 → ℂ) : M2C := fun i j => lam i * mu j

/-- A factorized twistor momentum is null: its determinant vanishes. -/
theorem det_spinorOuter_zero (lam mu : Fin 2 → ℂ) :
    (spinorOuter lam mu).det = 0 := by
  simp [spinorOuter, Matrix.det_fin_two]
  ring

/--
A complex `2 × 2` matrix has zero determinant exactly when it is a spinor
outer product.  This is the rank-at-most-one factorization used by the
spinor-helicity carrier; no Hermitian or positivity condition is asserted.
-/
theorem det_eq_zero_iff_spinorOuter (A : M2C) :
    A.det = 0 ↔ ∃ lam mu : Fin 2 → ℂ, A = spinorOuter lam mu := by
  constructor
  · intro hA
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
      simpa [Matrix.det_fin_two] using hA
    by_cases h00 : A 0 0 = 0
    · by_cases h01 : A 0 1 = 0
      · refine ⟨![0, 1], (fun j => A 1 j), ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [spinorOuter, h00, h01]
      · have hprod : A 0 1 * A 1 0 = 0 := by
          simpa [h00] using hdet
        have h10 : A 1 0 = 0 := (mul_eq_zero.mp hprod).resolve_left h01
        refine ⟨(fun i => A i 1), ![0, 1], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [spinorOuter, h00, h10]
    · refine ⟨(fun i => A i 0), (fun j => A 0 j / A 0 0), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [spinorOuter, h00]
      · simp [spinorOuter]
        field_simp [h00]
      · simp [spinorOuter, h00]
      · simp [spinorOuter]
        field_simp [h00]
        calc
          A 1 1 * A 0 0 = A 0 0 * A 1 1 := mul_comm _ _
          _ = A 0 1 * A 1 0 := sub_eq_zero.mp hdet
          _ = A 1 0 * A 0 1 := mul_comm _ _
  · rintro ⟨lam, mu, rfl⟩
    exact det_spinorOuter_zero lam mu

/-! ## Souriau beta vector -/

/-- Complexified Souriau inverse-temperature four-vector. -/
structure BetaVector where
  b0 : ℂ
  bx : ℂ
  bY : ℂ
  bz : ℂ

/-- Rest-frame unit covector, a concrete nonzero point of the beta carrier. -/
def restFrameBetaVector : BetaVector := ⟨1, 0, 0, 0⟩

/-- Mostly-minus pairing `β·P`. -/
def betaPair (β : BetaVector) (P : FourMomentum) : ℂ :=
  β.b0 * P.E - β.bx * P.px - β.bY * P.py - β.bz * P.pz

/-- The beta vector is soldered by the same Pauli map. -/
def pauliBeta (β : BetaVector) : M2C :=
  pauliMomentum ⟨β.b0, β.bx, β.bY, β.bz⟩

/-- `det(β_μ σ^μ)=β²`, the thermal/Souriau norm. -/
theorem det_pauliBeta (β : BetaVector) :
    (pauliBeta β).det = β.b0 ^ 2 - β.bx ^ 2 - β.bY ^ 2 - β.bz ^ 2 := by
  simpa [pauliBeta, minkowskiSq] using
    det_pauliMomentum ⟨β.b0, β.bx, β.bY, β.bz⟩

/-- If `β^μ = γ/T (1,vx,vy,vz)` and `γ²(1-v²)=1`, then `β²=1/T²`. -/
theorem souriau_beta_norm
    (T γ vx vy vz : ℂ)
    (hγ : γ ^ 2 * (1 - vx ^ 2 - vy ^ 2 - vz ^ 2) = 1) :
    let β : BetaVector :=
      ⟨γ / T, γ * vx / T, γ * vy / T, γ * vz / T⟩
    β.b0 ^ 2 - β.bx ^ 2 - β.bY ^ 2 - β.bz ^ 2 = (T ^ 2)⁻¹ := by
  dsimp
  calc
    (γ / T) ^ 2 - (γ * vx / T) ^ 2 - (γ * vy / T) ^ 2 - (γ * vz / T) ^ 2
        = (γ ^ 2 * (1 - vx ^ 2 - vy ^ 2 - vz ^ 2)) / T ^ 2 := by ring
    _ = (T ^ 2)⁻¹ := by rw [hγ]; ring

/-- Compact synthesis of the algebraic relation-witness readout. -/
theorem chiral_poincare_souriau_relation_synthesis (S : ChiralSUSYRelationWitness) :
    momentumSpinorFromRelationWitness S = pauliMomentum S.P ∧
    (pauliMomentum S.P).det = minkowskiSq S.P ∧
    recoverE (momentumSpinorFromRelationWitness S) = S.P.E ∧
    recoverPx (momentumSpinorFromRelationWitness S) = S.P.px ∧
    recoverPy (momentumSpinorFromRelationWitness S) = S.P.py ∧
    recoverPz (momentumSpinorFromRelationWitness S) = S.P.pz := by
  exact ⟨momentum_from_relation_witness S, det_pauliMomentum S.P,
    (relation_witness_pauli_inverse S).1,
    (relation_witness_pauli_inverse S).2.1,
    (relation_witness_pauli_inverse S).2.2.1,
    (relation_witness_pauli_inverse S).2.2.2⟩

#check det_pauliMomentum
#check momentum_from_relation_witness
#check det_spinorOuter_zero
#check souriau_beta_norm
#check chiral_poincare_souriau_relation_synthesis

end InfoGeometry.Physics.ChiralPoincareSouriauBridge
