/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
import InfoGeometry.Clifford.DiracPauliGamma
import InfoGeometry.Nuclear.ManyNucleonFockAlgebra
import InfoGeometry.Physics.NuclearWignerDensityProjectorBridge
import InfoGeometry.Physics.PoincarePauliLubanskiCovarianceBridge
import InfoGeometry.Optics.LocalGaugeCovariantDerivative
import InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Dirac Lorentz and nucleon-charge operator closure

This file composes the existing exact Dirac matrices and the existing proton / neutron
projectors. It does not introduce a second gamma representation or a surrogate species
space. The spinor matrices and their Lorentz/CPT operators are the checked
`DiracPauliGamma` / `DiracCl13KreinCayleyCPT` owners; the species convention is the
`t = 0` proton and `t = 1` neutron representation in `ManyNucleonFockAlgebra`.

The claims here concern finite-dimensional matrix operators and their algebraic maps.
They do not identify the separate real `Cl(3,1)` representation with this complex
spinor representation, and they do not claim a continuum field equation from a finite
matrix identity.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.DiracLorentzGaugeClosure

open Matrix
open scoped Matrix Kronecker

open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra
open InfoGeometry.Physics.PoincarePauliLubanskiCovarianceBridge
open InfoGeometry.Optics.LocalGaugeCovariantDerivative
open InfoGeometry.Optics.LocalGaugeQGTCovariance
open InfoGeometry.Optics.OperatorValuedConnection
open InfoGeometry.OperatorAlgebra

abbrev DiracMatrix := InfoGeometry.Clifford.DiracPauliGamma.DiracMatrix

/-- The spinor generators are aliases to the checked Pauli--Dirac Clifford
representation. This module does not define another gamma table. -/
abbrev diracGamma := InfoGeometry.Clifford.DiracPauliGamma.gamma

/-- Chirality is the existing Clifford generator with its established convention. -/
abbrev diracGamma5 := InfoGeometry.Clifford.DiracPauliGamma.gamma5

/-- The adjoint is the Clifford owner's `γ⁰ Aᴴ γ⁰` involution. -/
abbrev diracKreinAdjoint (A : DiracMatrix) : DiracMatrix :=
  InfoGeometry.Twistor.CayleyMinkowskiCartanDomain.diracAdjoint
    InfoGeometry.Clifford.DiracPauliGamma.gamma0 A

/-- The spin generators are the Clifford owner's `Σᵘᵛ = (i/4)[γᵘ,γᵛ]`. -/
abbrev diracSpinBivector := InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator

/-- The matrix generator used here is definitionally the same Pauli--Dirac
generator whose Clifford homomorphism and `P,C,T` action are owned by
`DiracCl13KreinCayleyCPT`. -/
theorem diracGamma_eq_cliffordOwner (μ : Fin 4) :
    diracGamma μ = InfoGeometry.Clifford.DiracPauliGamma.gamma μ := rfl

/-- Every existing Clifford generator is self-adjoint for the physical Dirac adjoint. -/
theorem diracGamma_kreinAdjoint (μ : Fin 4) :
    diracKreinAdjoint (diracGamma μ) = diracGamma μ :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.diracAdjoint_gamma μ

/-- The chirality matrix is the existing Clifford owner's `gamma5`, not a second
independent representation. -/
theorem diracGamma5_eq_cliffordOwner :
    diracGamma5 = InfoGeometry.Clifford.DiracPauliGamma.gamma5 := rfl

/-- The verified Dirac pseudoscalar squares to the identity. -/
theorem diracGamma5_sq : diracGamma5 * diracGamma5 = 1 :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.gamma5_sq

set_option maxHeartbeats 400000
/-- The verified chirality generator anticommutes with each Dirac generator. -/
theorem diracGamma5_anticomm (μ : Fin 4) :
    diracGamma5 * diracGamma μ + diracGamma μ * diracGamma5 = 0 :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.gamma5_anticomm_gamma μ
set_option maxHeartbeats 200000

/-- The Dirac-Krein adjoint reverses products and is an involution. -/
theorem diracKreinAdjoint_mul (A B : DiracMatrix) :
    diracKreinAdjoint (A * B) = diracKreinAdjoint B * diracKreinAdjoint A := by
  exact InfoGeometry.Twistor.CayleyMinkowskiCartanDomain.diracAdjoint_mul
    InfoGeometry.Clifford.DiracPauliGamma.gamma0_mul_self A B

/-- Equality with the repository's already-proved Dirac adjoint. -/
theorem diracKreinAdjoint_eq_cliffordOwner (A : DiracMatrix) :
    diracKreinAdjoint A =
      InfoGeometry.Twistor.CayleyMinkowskiCartanDomain.diracAdjoint
        InfoGeometry.Clifford.DiracPauliGamma.gamma0 A := by
  simp [diracKreinAdjoint,
    InfoGeometry.Twistor.CayleyMinkowskiCartanDomain.diracAdjoint,
    diracGamma_eq_cliffordOwner 0]

/-- The pseudoscalar reverses sign under the physical Dirac/Krein adjoint. -/
theorem diracGamma5_kreinAdjoint : diracKreinAdjoint diracGamma5 = -diracGamma5 := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.diracAdjoint_gamma5

@[simp] theorem diracSpinBivector_swap (μ ν : Fin 4) :
    diracSpinBivector ν μ = -diracSpinBivector μ ν := by
  simp only [diracSpinBivector,
    InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator]
  rw [show diracGamma ν * diracGamma μ - diracGamma μ * diracGamma ν =
      -(diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ) by noncomm_ring,
    smul_neg]

@[simp] theorem diracSpinBivector_self (μ : Fin 4) : diracSpinBivector μ μ = 0 := by
  simp [diracSpinBivector,
    InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator]

/-- The complexified Minkowski metric used by the existing Pauli--Lubanski owner.
This is a scalar extension of that owner’s `(+---)` metric, not a second metric convention. -/
def diracMetricCoefficient (μ ν : Fin 4) : ℂ :=
  InfoGeometry.Clifford.DiracPauliGamma.eta μ ν

private theorem diracMetricCoefficient_eq (μ ν : Fin 4) :
    diracMetricCoefficient μ ν =
      Complex.ofReal (PoincarePauliLubanskiCovarianceBridge.eta μ ν) := by
  fin_cases μ <;> fin_cases ν <;>
    norm_num [diracMetricCoefficient,
      InfoGeometry.Clifford.DiracPauliGamma.eta,
      PoincarePauliLubanskiCovarianceBridge.eta,
      PoincarePauliLubanskiCovarianceBridge.etaSign]

/-- The Clifford metric coefficient is the complexification of the same real
`(+---)` metric used by the Poincaré charge owner. -/
theorem diracMetricCoefficient_eq_poincare (μ ν : Fin 4) :
    diracMetricCoefficient μ ν =
      Complex.ofReal (PoincarePauliLubanskiCovarianceBridge.eta μ ν) :=
  diracMetricCoefficient_eq μ ν

/-- The existing Dirac generators satisfy the same metric convention as the
repository’s Poincaré charge operators. -/
theorem diracGamma_anticomm_metric (μ ν : Fin 4) :
    diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ =
      (2 * diracMetricCoefficient μ ν) • (1 : DiracMatrix) :=
  InfoGeometry.Clifford.DiracPauliGamma.gamma_anticomm μ ν

private theorem commutator_of_two_clifford_relations
    (X Y Z : DiracMatrix) (a b : ℂ)
    (hXZ : X * Z + Z * X = (2 * a) • (1 : DiracMatrix))
    (hYZ : Y * Z + Z * Y = (2 * b) • (1 : DiracMatrix)) :
    (X * Y - Y * X) * Z - Z * (X * Y - Y * X) =
      (4 * b) • X - (4 * a) • Y := by
  have hXZ' : X * Z = (2 * a) • (1 : DiracMatrix) - Z * X := by
    calc
      X * Z = (X * Z + Z * X) - Z * X := by noncomm_ring
      _ = (2 * a) • (1 : DiracMatrix) - Z * X := by rw [hXZ]
  have hYZ' : Y * Z = (2 * b) • (1 : DiracMatrix) - Z * Y := by
    calc
      Y * Z = (Y * Z + Z * Y) - Z * Y := by noncomm_ring
      _ = (2 * b) • (1 : DiracMatrix) - Z * Y := by rw [hYZ]
  calc
    _ = X * (Y * Z) - Y * (X * Z) - Z * (X * Y) + Z * (Y * X) := by noncomm_ring
    _ = X * ((2 * b) • (1 : DiracMatrix) - Z * Y) -
        Y * ((2 * a) • (1 : DiracMatrix) - Z * X) - Z * (X * Y) + Z * (Y * X) := by
          rw [hYZ', hXZ']
    _ = (2 * b) • X - (X * Z + Z * X) * Y +
        (Y * Z + Z * Y) * X - (2 * a) • Y := by noncomm_ring
    _ = (2 * b) • X - ((2 * a) • (1 : DiracMatrix)) * Y +
        ((2 * b) • (1 : DiracMatrix)) * X - (2 * a) • Y := by rw [hXZ, hYZ]
    _ = (4 * b) • X - (4 * a) • Y := by
      simp only [smul_mul_assoc, Matrix.one_mul]
      module

/-- Exact infinitesimal Lorentz-vector action of the CAS spin bivector
`Σᵘᵛ = (i/4)[γᵘ,γᵛ]` on the already-verified Dirac generators. -/
theorem diracSpinBivector_commutator (μ ν ρ : Fin 4) :
    diracSpinBivector μ ν * diracGamma ρ -
        diracGamma ρ * diracSpinBivector μ ν =
      Complex.I • (diracMetricCoefficient ν ρ • diracGamma μ -
        diracMetricCoefficient μ ρ • diracGamma ν) := by
  have hcliff := commutator_of_two_clifford_relations
    (diracGamma μ) (diracGamma ν) (diracGamma ρ)
    (diracMetricCoefficient μ ρ) (diracMetricCoefficient ν ρ)
    (diracGamma_anticomm_metric μ ρ) (diracGamma_anticomm_metric ν ρ)
  have hscale₁ : (Complex.I / 4) * (4 * diracMetricCoefficient ν ρ) =
      Complex.I * diracMetricCoefficient ν ρ := by ring
  have hscale₂ : (Complex.I / 4) * (4 * diracMetricCoefficient μ ρ) =
      Complex.I * diracMetricCoefficient μ ρ := by ring
  change (Complex.I / 4) •
      (diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ) * diracGamma ρ -
      diracGamma ρ * ((Complex.I / 4) •
        (diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ)) = _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hcliff]
  simp only [smul_sub, smul_smul]
  rw [hscale₁, hscale₂]

private theorem commutator_of_commutator
    (A B C : DiracMatrix) :
    A * (B * C - C * B) - (B * C - C * B) * A =
      (A * B - B * A) * C + B * (A * C - C * A) -
        (A * C - C * A) * B - C * (A * B - B * A) := by
  noncomm_ring

/-- The six Pauli--Dirac spin generators close under the full Lorentz Lie
bracket.  The normalization is for the owner convention
`Σᵘᵛ = (i/4)[γᵘ,γᵛ]`; the proof derives the bracket from the already-proved
vector action and Clifford relations. -/
theorem diracSpinBivector_bracket (μ ν ρ σ : Fin 4) :
    diracSpinBivector μ ν * diracSpinBivector ρ σ -
        diracSpinBivector ρ σ * diracSpinBivector μ ν =
    Complex.I • (
        diracMetricCoefficient ν ρ • diracSpinBivector μ σ -
        diracMetricCoefficient μ ρ • diracSpinBivector ν σ -
        diracMetricCoefficient ν σ • diracSpinBivector μ ρ +
        diracMetricCoefficient μ σ • diracSpinBivector ν ρ) := by
  let A := diracSpinBivector μ ν
  let gμ := diracGamma μ
  let gν := diracGamma ν
  let gρ := diracGamma ρ
  let gσ := diracGamma σ
  let a := diracMetricCoefficient ν ρ
  let b := diracMetricCoefficient μ ρ
  let c := diracMetricCoefficient ν σ
  let d := diracMetricCoefficient μ σ
  have hρ : A * gρ - gρ * A = Complex.I • (a • gμ - b • gν) := by
    dsimp [A, a, b, gμ, gν, gρ]
    exact diracSpinBivector_commutator μ ν ρ
  have hσ : A * gσ - gσ * A = Complex.I • (c • gμ - d • gν) := by
    dsimp [A, c, d, gμ, gν, gσ]
    exact diracSpinBivector_commutator μ ν σ
  change A * ((Complex.I / 4) • (gρ * gσ - gσ * gρ)) -
      ((Complex.I / 4) • (gρ * gσ - gσ * gρ)) * A =
    Complex.I • (a • ((Complex.I / 4) • (gμ * gσ - gσ * gμ)) -
      b • ((Complex.I / 4) • (gν * gσ - gσ * gν)) -
      c • ((Complex.I / 4) • (gμ * gρ - gρ * gμ)) +
      d • ((Complex.I / 4) • (gν * gρ - gρ * gν)) )
  rw [show A * ((Complex.I / 4) • (gρ * gσ - gσ * gρ)) -
        ((Complex.I / 4) • (gρ * gσ - gσ * gρ)) * A =
      (Complex.I / 4) • (A * (gρ * gσ - gσ * gρ) -
        (gρ * gσ - gσ * gρ) * A) by
      simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]]
  rw [commutator_of_commutator, hρ, hσ]
  simp only [smul_sub, smul_add, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcoef (x : ℂ) :
      (Complex.I / 4) * (Complex.I * x) = Complex.I * (x * (Complex.I / 4)) := by
    ring
  rw [hcoef a, hcoef b, hcoef c, hcoef d]
  module

/-- The bivector is exactly the existing Clifford owner's spin generator. -/
theorem diracSpinBivector_eq_cliffordOwner (μ ν : Fin 4) :
    diracSpinBivector μ ν =
      InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator μ ν := by
  simp only [diracSpinBivector,
    InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator,
    diracGamma_eq_cliffordOwner]

/-- The Hamiltonian spatial alpha matrices are derived from the same checked
Dirac generators, `αⁱ = γ⁰γⁱ`.  Julia's current and vector-potential contractions
use this convention through `CovariantSouriauBakamjianThomas.dirac_gamma_matrices`.
-/
abbrev diracAlpha (i : Fin 3) : DiracMatrix := diracGamma 0 * diracGamma i.succ

theorem diracAlpha_eq_gammaOwner (i : Fin 3) :
    diracAlpha i =
      InfoGeometry.Clifford.DiracPauliGamma.gamma0 *
        InfoGeometry.Clifford.DiracPauliGamma.gamma i.succ := rfl

/-- Anticommutation of the time-like generator with each spatial Clifford generator,
reused from the existing Dirac–Pauli owner. -/
theorem diracGamma0_anticomm_spatial (i : Fin 3) :
    diracGamma 0 * diracGamma i.succ + diracGamma i.succ * diracGamma 0 = 0 := by
  fin_cases i
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma0_gamma1_anticomm
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma0_gamma2_anticomm
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma0_gamma3_anticomm

/-- The squared spatial Clifford generators retain the `(+---)` convention. -/
theorem diracGammaSpatial_sq (i : Fin 3) :
    diracGamma i.succ * diracGamma i.succ = -1 := by
  fin_cases i
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma1_mul_self
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma2_mul_self
  · exact InfoGeometry.Clifford.DiracPauliGamma.gamma3_mul_self

/-- The Hamiltonian velocity generators `αⁱ = γ⁰γⁱ` are Hermitian in the
ordinary matrix adjoint. This follows from the owner’s gamma adjoints and
anticommutation relation. -/
theorem diracAlpha_star (i : Fin 3) : star (diracAlpha i) = diracAlpha i := by
  change star (diracGamma 0 * diracGamma i.succ) = _
  rw [star_mul]
  have hstar : star (diracGamma i.succ) = -diracGamma i.succ := by
    fin_cases i <;> simp [diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma]
  have hstar0 : star (diracGamma 0) = diracGamma 0 := by
    simp [diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma]
  rw [hstar, hstar0]
  have hanti := diracGamma0_anticomm_spatial i
  calc
    (-diracGamma i.succ) * diracGamma 0 =
        -(diracGamma i.succ * diracGamma 0) := by simp
    _ = diracGamma 0 * diracGamma i.succ := by
        rw [eq_neg_of_add_eq_zero_right hanti]
        simp [diracAlpha]

/-- Under the physical Dirac/Krein adjoint the same Hamiltonian alpha generator
is Krein-skew-adjoint: `αⁱ♯ = -αⁱ`. -/
theorem diracAlpha_kreinAdjoint (i : Fin 3) :
    diracKreinAdjoint (diracAlpha i) = -diracAlpha i := by
  change diracKreinAdjoint (diracGamma 0 * diracGamma i.succ) = _
  rw [diracKreinAdjoint_mul, diracGamma_kreinAdjoint, diracGamma_kreinAdjoint]
  exact eq_neg_of_add_eq_zero_right (diracGamma0_anticomm_spatial i)

/-- Each spatial Hamiltonian alpha generator squares to the identity, derived
from the temporal square, spatial square, and Clifford anticommutation owner. -/
theorem diracAlpha_sq (i : Fin 3) : diracAlpha i * diracAlpha i = 1 := by
  change (diracGamma 0 * diracGamma i.succ) *
      (diracGamma 0 * diracGamma i.succ) = 1
  have hswap := eq_neg_of_add_eq_zero_right (diracGamma0_anticomm_spatial i)
  have h0sq : diracGamma 0 * diracGamma 0 = 1 := by
    simpa [diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma] using
      InfoGeometry.Clifford.DiracPauliGamma.gamma0_mul_self
  calc
    (diracGamma 0 * diracGamma i.succ) *
        (diracGamma 0 * diracGamma i.succ) =
        diracGamma 0 * (diracGamma i.succ * diracGamma 0) *
          diracGamma i.succ := by noncomm_ring
    _ = diracGamma 0 * (-(diracGamma 0 * diracGamma i.succ)) *
        diracGamma i.succ := by rw [hswap]
    _ = -((diracGamma 0 * diracGamma 0) *
        (diracGamma i.succ * diracGamma i.succ)) := by noncomm_ring
    _ = 1 := by
        rw [h0sq, diracGammaSpatial_sq]
        simp

/-- The three Hamiltonian alpha matrices satisfy the Euclidean Clifford
anticommutator, derived from the same `(+---)` gamma owner. -/
theorem diracAlpha_anticomm (i j : Fin 3) :
    diracAlpha i * diracAlpha j + diracAlpha j * diracAlpha i =
      (2 * if i = j then (1 : ℂ) else 0) • (1 : DiracMatrix) := by
  have h0sq : diracGamma 0 * diracGamma 0 = 1 := by
    simpa [diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma] using
      InfoGeometry.Clifford.DiracPauliGamma.gamma0_mul_self
  have hconj (k : Fin 3) :
      diracGamma 0 * diracGamma k.succ * diracGamma 0 =
        -diracGamma k.succ := by
    calc
      diracGamma 0 * diracGamma k.succ * diracGamma 0 =
          -(diracGamma k.succ * diracGamma 0) * diracGamma 0 := by
            rw [eq_neg_of_add_eq_zero_left (diracGamma0_anticomm_spatial k)]
      _ = -(diracGamma k.succ * (diracGamma 0 * diracGamma 0)) := by
            noncomm_ring
      _ = -diracGamma k.succ := by rw [h0sq, mul_one]
  have halphaMul (k l : Fin 3) :
      diracAlpha k * diracAlpha l =
        -(diracGamma k.succ * diracGamma l.succ) := by
    change (diracGamma 0 * diracGamma k.succ) *
        (diracGamma 0 * diracGamma l.succ) = _
    calc
      (diracGamma 0 * diracGamma k.succ) *
          (diracGamma 0 * diracGamma l.succ) =
          (diracGamma 0 * diracGamma k.succ * diracGamma 0) *
            diracGamma l.succ := by noncomm_ring
      _ = (-diracGamma k.succ) * diracGamma l.succ := by rw [hconj k]
      _ = -(diracGamma k.succ * diracGamma l.succ) := by noncomm_ring
  by_cases hij : i = j
  · subst j
    rw [diracAlpha_sq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.smul_apply, Matrix.one_apply] <;> norm_num
  · have hsp : diracGamma i.succ * diracGamma j.succ +
        diracGamma j.succ * diracGamma i.succ = 0 := by
      have h := diracGamma_anticomm_metric i.succ j.succ
      simpa [diracMetricCoefficient,
        InfoGeometry.Clifford.DiracPauliGamma.eta, hij] using h
    rw [halphaMul i j, halphaMul j i]
    have hzero :
        -(diracGamma i.succ * diracGamma j.succ) +
          -(diracGamma j.succ * diracGamma i.succ) = 0 := by
      calc
        _ = -(diracGamma i.succ * diracGamma j.succ +
            diracGamma j.succ * diracGamma i.succ) := by rw [neg_add]
        _ = 0 := by rw [hsp]; simp
    rw [if_neg hij]
    simpa using hzero

/-- The physical spin axes are the spatial bivectors `(Σ²³, Σ³¹, Σ¹²)` from
the existing Lorentz-generator owner, in the `(+---)` convention. -/
abbrev diracSpinX : DiracMatrix := diracSpinBivector 2 3
abbrev diracSpinY : DiracMatrix := diracSpinBivector 3 1
abbrev diracSpinZ : DiracMatrix := diracSpinBivector 1 2

/-- Exact spin-`1/2` commutator for the three CAS-defined Lorentz bivectors.
This is a concrete `4 × 4` matrix identity over `ℂ`, with no second Pauli
matrix table or scalar spin surrogate. -/
theorem diracSpatialSpinX_comm_Y :
    diracSpinX * diracSpinY - diracSpinY * diracSpinX =
      Complex.I • diracSpinZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diracSpinX, diracSpinY, diracSpinZ,
      diracSpinBivector,
      InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator,
      diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma,
      InfoGeometry.Clifford.DiracPauliGamma.gamma0,
      InfoGeometry.Clifford.DiracPauliGamma.gamma1,
      InfoGeometry.Clifford.DiracPauliGamma.gamma2,
      InfoGeometry.Clifford.DiracPauliGamma.gamma3,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem diracSpatialSpinY_comm_Z :
    diracSpinY * diracSpinZ - diracSpinZ * diracSpinY =
      Complex.I • diracSpinX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diracSpinX, diracSpinY, diracSpinZ,
      diracSpinBivector,
      InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator,
      diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma,
      InfoGeometry.Clifford.DiracPauliGamma.gamma0,
      InfoGeometry.Clifford.DiracPauliGamma.gamma1,
      InfoGeometry.Clifford.DiracPauliGamma.gamma2,
      InfoGeometry.Clifford.DiracPauliGamma.gamma3,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem diracSpatialSpinZ_comm_X :
    diracSpinZ * diracSpinX - diracSpinX * diracSpinZ =
      Complex.I • diracSpinY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diracSpinX, diracSpinY, diracSpinZ,
      diracSpinBivector,
      InfoGeometry.Clifford.DiracPauliGamma.lorentzGenerator,
      diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma,
      InfoGeometry.Clifford.DiracPauliGamma.gamma0,
      InfoGeometry.Clifford.DiracPauliGamma.gamma1,
      InfoGeometry.Clifford.DiracPauliGamma.gamma2,
      InfoGeometry.Clifford.DiracPauliGamma.gamma3,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

/-! The concrete Cayley rotor and discrete-symmetry operators below are aliases to the
CAS-checked, Lean-proved `Cl(1,3)` owner. This closure file adds no second operator table. -/

abbrev casSampleRationalBivector : DiracMatrix :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector

abbrev casSampleRationalRotor : DiracMatrix :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalRotor

abbrev diracParityOperator : DiracMatrix :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.parityP

abbrev diracChargeConjugationOperator : DiracMatrix :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.chargeConjC

abbrev diracTimeReversalLinearOperator : DiracMatrix :=
  InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.timeRevLinearT

theorem casSampleRationalRotor_diracKreinUnitary :
    diracKreinAdjoint casSampleRationalRotor * casSampleRationalRotor = 1 ∧
    casSampleRationalRotor * diracKreinAdjoint casSampleRationalRotor = 1 ∧
    star casSampleRationalRotor * diracGamma 0 * casSampleRationalRotor = diracGamma 0 ∧
    casSampleRationalRotor * diracGamma 0 * star casSampleRationalRotor = diracGamma 0 := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalRotor_diracKreinUnitary

theorem casSampleRationalRotor_preserves_chirality :
    Commute casSampleRationalRotor diracGamma5 := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalRotor_comm_gamma5

theorem diracParityOperator_spatial_action (i : Fin 3) :
    diracParityOperator * diracGamma i.succ * diracParityOperator =
      -diracGamma i.succ := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.parityP_conj_gamma_spatial i

theorem diracChargeConjugationOperator_action (μ : Fin 4) :
    diracChargeConjugationOperator * (diracGamma μ)ᵀ *
      (-diracChargeConjugationOperator) = -diracGamma μ := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.chargeConjC_conj_gamma_transpose μ

theorem diracTimeReversalLinearOperator_kramers :
    diracTimeReversalLinearOperator *
      (diracTimeReversalLinearOperator.map star) = -1 := by
  exact InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.timeRevLinearT_kramers

/-- Exact matrix entries of the rational Cayley rotor already defined and proved
by the `DiracCl13KreinCayleyCPT` owner.  This is a coordinate readout of that
operator, using the Sage-checked coefficients over `ℚ(i)`. -/
def casSampleRationalRotorMatrix : DiracMatrix :=
  !![((158319 : ℂ) + 70560 * Complex.I) / 154481, 0,
      ((-71800 : ℂ) - 32000 * Complex.I) / 154481, 0;
      0, ((158319 : ℂ) - 70560 * Complex.I) / 154481, 0,
      (71800 : ℂ) / 154481 - 32000 * Complex.I / 154481;
      ((-71800 : ℂ) - 32000 * Complex.I) / 154481, 0,
      ((158319 : ℂ) + 70560 * Complex.I) / 154481, 0;
      0, (71800 : ℂ) / 154481 - 32000 * Complex.I / 154481, 0,
      ((158319 : ℂ) - 70560 * Complex.I) / 154481]

/-- Exact Krein adjoint of the CAS rotor, recorded as a coefficient readout of
the Dirac adjoint rather than an independently chosen spinor operator. -/
def casSampleRationalRotorKreinAdjointMatrix : DiracMatrix :=
  !![((158319 : ℂ) - 70560 * Complex.I) / 154481, 0,
      (71800 : ℂ) / 154481 - 32000 * Complex.I / 154481, 0;
      0, ((158319 : ℂ) + 70560 * Complex.I) / 154481, 0,
      (-71800 : ℂ) / 154481 - 32000 * Complex.I / 154481;
      (71800 : ℂ) / 154481 - 32000 * Complex.I / 154481, 0,
      ((158319 : ℂ) - 70560 * Complex.I) / 154481, 0;
      0, (-71800 : ℂ) / 154481 - 32000 * Complex.I / 154481, 0,
      ((158319 : ℂ) + 70560 * Complex.I) / 154481]

/-- The exact Lorentz matrix computed from the same CAS-checked Cayley rotor. -/
def casSampleLorentzMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(234481 : ℂ) / 154481, 0, 0, (176400 : ℂ) / 154481;
      0, (103281 : ℂ) / 154481, (114880 : ℂ) / 154481, 0;
      0, (-114880 : ℂ) / 154481, (103281 : ℂ) / 154481, 0;
      (176400 : ℂ) / 154481, 0, 0, (234481 : ℂ) / 154481]

private theorem complex_I_cube : Complex.I ^ 3 = -Complex.I := by
  calc
    Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private theorem starRingEnd_complex_I :
    starRingEnd ℂ (Complex.I : ℂ) = -Complex.I := by
  change star (Complex.I : ℂ) = -Complex.I
  exact Complex.conj_I

/-- Matrix entries of the existing Clifford owner's rational rotor are exactly
the coefficients returned by the external exact CAS calculation. -/
theorem casSampleRationalRotor_eq_matrix :
    casSampleRationalRotor = casSampleRationalRotorMatrix := by
  let B := InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector
  have hB : (1 + B) * casSampleRationalRotorMatrix = 1 - B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, casSampleRationalRotorMatrix,
        InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector,
        InfoGeometry.Clifford.DiracPauliGamma.gamma0,
        InfoGeometry.Clifford.DiracPauliGamma.gamma1,
        InfoGeometry.Clifford.DiracPauliGamma.gamma2,
        InfoGeometry.Clifford.DiracPauliGamma.gamma3,
        Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
      field_simp <;> ring_nf <;> (try rw [Complex.I_sq]) <;> ring
  have hS : (1 + B) * casSampleRationalRotor = 1 - B := by
    rw [casSampleRationalRotor,
      InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalRotor,
      InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.cayleyRotor_eq_inv_mul B
        InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector_isUnit]
    have hUnit : IsUnit (1 + B) := by
      simpa [B] using
        InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector_isUnit
    have hdet : IsUnit (1 + B).det := (1 + B).isUnit_iff_isUnit_det.mp hUnit
    calc
      (1 + B) * ((1 + B)⁻¹ * (1 - B)) =
          ((1 + B) * (1 + B)⁻¹) * (1 - B) := by rw [← Matrix.mul_assoc]
      _ = 1 - B := by
          rw [Matrix.mul_nonsing_inv (1 + B) hdet, Matrix.one_mul]
  exact (InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalBivector_isUnit
    ).mul_right_inj.mp (hS.trans hB.symm)

/-- The Sage/CAS Lorentz matrix is a proper orthochronous Lorentz transformation
for the same `(+---)` metric as the Dirac generator owner. -/
theorem casSampleLorentzMatrix_preserves_metric :
    casSampleLorentzMatrix.transpose *
        Matrix.of (fun μ ν => InfoGeometry.Clifford.DiracPauliGamma.eta μ ν) *
        casSampleLorentzMatrix =
      Matrix.of (fun μ ν => InfoGeometry.Clifford.DiracPauliGamma.eta μ ν) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [casSampleLorentzMatrix,
      InfoGeometry.Clifford.DiracPauliGamma.eta,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

private def casLorentzBlockEquiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).trans
    ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3))).symm

theorem casSampleLorentzMatrix_det : casSampleLorentzMatrix.det = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(234481 : ℂ) / 154481, (176400 : ℂ) / 154481;
       (176400 : ℂ) / 154481, (234481 : ℂ) / 154481]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(103281 : ℂ) / 154481, (114880 : ℂ) / 154481;
       (-114880 : ℂ) / 154481, (103281 : ℂ) / 154481]
  have hblocks : Matrix.reindex casLorentzBlockEquiv casLorentzBlockEquiv
      casSampleLorentzMatrix = Matrix.fromBlocks A 0 0 B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [casLorentzBlockEquiv, casSampleLorentzMatrix, A, B,
        Matrix.reindex_apply, Equiv.trans_apply, Equiv.swap_apply_def]
  calc
    casSampleLorentzMatrix.det =
        (Matrix.reindex casLorentzBlockEquiv casLorentzBlockEquiv
          casSampleLorentzMatrix).det := (Matrix.det_reindex_self _ _).symm
    _ = (Matrix.fromBlocks A 0 0 B).det := congrArg Matrix.det hblocks
    _ = A.det * B.det := Matrix.det_fromBlocks_zero₁₂ A 0 B
    _ = 1 := by norm_num [A, B, Matrix.det_fin_two]

theorem casSampleLorentzMatrix_time_orienting :
    0 < (casSampleLorentzMatrix 0 0).re := by
  norm_num [casSampleLorentzMatrix]

set_option maxHeartbeats 400000
/-- The explicit CAS adjoint entries are exactly the checked Dirac--Krein adjoint. -/
theorem casSampleRationalRotor_kreinAdjoint_eq_matrix :
    diracKreinAdjoint casSampleRationalRotorMatrix =
      casSampleRationalRotorKreinAdjointMatrix := by
  change InfoGeometry.Clifford.DiracPauliGamma.gamma0 *
      star casSampleRationalRotorMatrix *
        InfoGeometry.Clifford.DiracPauliGamma.gamma0 =
      casSampleRationalRotorKreinAdjointMatrix
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [casSampleRationalRotorMatrix, casSampleRationalRotorKreinAdjointMatrix,
    InfoGeometry.Clifford.DiracPauliGamma.gamma0,
    Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_add, map_mul, map_div₀, map_ofNat, starRingEnd_complex_I,
    Matrix.of_apply, Matrix.vecMul, Matrix.vecMul_apply_eq_sum, dotProduct,
    Fin.sum_univ_succ]
  all_goals field_simp
  all_goals (try rw [complex_I_cube])
  all_goals (try rw [Complex.I_sq])
  all_goals norm_num <;> ring

/-- Exact finite Lorentz covariance for the concrete CAS rotor, using the
Dirac--Krein adjoint proved by the existing Clifford/CPT owner. -/
theorem casSampleRationalRotor_vector_covariance (μ : Fin 4) :
    casSampleRationalRotor * diracGamma μ *
        diracKreinAdjoint casSampleRationalRotor =
      ∑ ν : Fin 4, (casSampleLorentzMatrix ν μ) • diracGamma ν := by
  rw [casSampleRationalRotor_eq_matrix, casSampleRationalRotor_kreinAdjoint_eq_matrix]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j
  all_goals norm_num [casSampleRationalRotorMatrix, casSampleRationalRotorKreinAdjointMatrix,
    casSampleLorentzMatrix,
    InfoGeometry.Clifford.DiracPauliGamma.gamma,
    InfoGeometry.Clifford.DiracPauliGamma.gamma0,
    InfoGeometry.Clifford.DiracPauliGamma.gamma1,
    InfoGeometry.Clifford.DiracPauliGamma.gamma2,
    InfoGeometry.Clifford.DiracPauliGamma.gamma3,
    Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.vecMul, Matrix.vecMul_apply_eq_sum,
    dotProduct, Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring_nf
  all_goals (try rw [complex_I_cube])
  all_goals (try rw [Complex.I_sq])
  all_goals norm_num <;> ring
set_option maxHeartbeats 200000

/-- Exact proton projector on the repository's one-nucleon carrier. -/
def protonCharge (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  protonProj1 nOrb

/-- Exact neutron projector on the repository's one-nucleon carrier. -/
def neutronCharge (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  neutronProj1 nOrb

/-- Baryon number on the one-nucleon proton/neutron doublet. -/
def baryonCharge (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  protonCharge nOrb + neutronCharge nOrb

/-- The neutral isovector generator with the repository convention `τ₃(p)=+1`,
`τ₃(n)=-1`, matching the NL3 proton-minus-neutron source. -/
def isovectorCharge (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  protonCharge nOrb - neutronCharge nOrb

/-- Electric charge in units of the proton charge, using the verified proton projector. -/
def electricCharge (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  protonCharge nOrb

/-- Diagonal nucleon gauge frame in the exact proton/neutron Peirce decomposition.
The two coefficients are the finite `U(1)_p × U(1)_n` phases; baryon and electric
phases are obtained by `(u_p,u_n)=(u_B u_Q,u_B)`. -/
def nucleonGaugeFrame (nOrb : ℕ) (uP uN : ℂ) :
    Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  uP • protonCharge nOrb + uN • neutronCharge nOrb

/-- Algebraic inverse of the diagonal gauge frame. -/
def nucleonGaugeFrameInv (nOrb : ℕ) (uP uN : ℂ) :
    Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  uP⁻¹ • protonCharge nOrb + uN⁻¹ • neutronCharge nOrb

theorem proton_neutron_projectors_peirce (nOrb : ℕ) :
    protonCharge nOrb * protonCharge nOrb = protonCharge nOrb ∧
    neutronCharge nOrb * neutronCharge nOrb = neutronCharge nOrb ∧
    protonCharge nOrb * neutronCharge nOrb = 0 ∧
    neutronCharge nOrb * protonCharge nOrb = 0 ∧
    protonCharge nOrb + neutronCharge nOrb = 1 := by
  have hpp := protonProj1_sq nOrb
  have hnn := neutronProj1_sq nOrb
  have hpn := protonProj1_mul_neutronProj1 nOrb
  have hnp : neutronProj1 nOrb * protonProj1 nOrb = 0 := by
    unfold neutronProj1 protonProj1
    rw [← map_mul liftIsospinAlg]
    have h :
        (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
          !![(1 : ℂ), 0; 0, 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, map_zero]
  have hsum := protonProj1_add_neutronProj1 nOrb
  exact ⟨by simpa [protonCharge] using hpp,
    by simpa [neutronCharge] using hnn,
    by simpa [protonCharge, neutronCharge] using hpn,
    by simpa [protonCharge, neutronCharge] using hnp,
    by simpa [protonCharge, neutronCharge] using hsum⟩

theorem nucleon_charge_operators_commute (nOrb : ℕ) :
    protonCharge nOrb * neutronCharge nOrb = neutronCharge nOrb * protonCharge nOrb := by
  obtain ⟨_, _, hpn, hnp, _⟩ := proton_neutron_projectors_peirce nOrb
  rw [hpn, hnp]

/-- The checked proton/neutron projectors reconstruct the baryon and neutral-isovector
generators without a separate species table. -/
theorem nucleon_charge_channel_decomposition (nOrb : ℕ) :
    2 • protonCharge nOrb = baryonCharge nOrb + isovectorCharge nOrb ∧
    2 • neutronCharge nOrb = baryonCharge nOrb - isovectorCharge nOrb := by
  constructor <;> simp [baryonCharge, isovectorCharge, sub_eq_add_neg, two_smul] <;> abel

/-- Products of any two diagonal nucleon charges commute, proved from the actual
orthogonal proton/neutron projectors. -/
theorem nucleonDiagonalCharge_commute (nOrb : ℕ) (a b c d : ℂ) :
    nucleonGaugeFrame nOrb a b * nucleonGaugeFrame nOrb c d =
      nucleonGaugeFrame nOrb c d * nucleonGaugeFrame nOrb a b := by
  obtain ⟨hpp, hnn, hpn, hnp, _⟩ := proton_neutron_projectors_peirce nOrb
  have hprod (x y z w : ℂ) :
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
        (z • protonCharge nOrb + w • neutronCharge nOrb) =
      (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
    calc
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
          (z • protonCharge nOrb + w • neutronCharge nOrb)
          = (x • protonCharge nOrb) * (z • protonCharge nOrb) +
              (x • protonCharge nOrb) * (w • neutronCharge nOrb) +
              (y • neutronCharge nOrb) * (z • protonCharge nOrb) +
              (y • neutronCharge nOrb) * (w • neutronCharge nOrb) := by
                rw [add_mul, mul_add, mul_add]
                abel
      _ = (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
            rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
              smul_mul_smul_comm, hpp, hpn, hnp, hnn]
            simp
  dsimp [nucleonGaugeFrame]
  rw [hprod a b c d, hprod c d a b]
  rw [mul_comm a c, mul_comm b d]

/-- Every diagonal nucleon charge has a two-sided inverse-frame action. -/
theorem nucleonGaugeFrame_inverse (nOrb : ℕ) (uP uN : ℂ)
    (huP : uP ≠ 0) (huN : uN ≠ 0) :
    nucleonGaugeFrame nOrb uP uN * nucleonGaugeFrameInv nOrb uP uN = 1 ∧
    nucleonGaugeFrameInv nOrb uP uN * nucleonGaugeFrame nOrb uP uN = 1 := by
  obtain ⟨hpp, hnn, hpn, hnp, hsum⟩ := proton_neutron_projectors_peirce nOrb
  have hprod (x y z w : ℂ) :
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
        (z • protonCharge nOrb + w • neutronCharge nOrb) =
      (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
    calc
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
          (z • protonCharge nOrb + w • neutronCharge nOrb)
          = (x • protonCharge nOrb) * (z • protonCharge nOrb) +
              (x • protonCharge nOrb) * (w • neutronCharge nOrb) +
              (y • neutronCharge nOrb) * (z • protonCharge nOrb) +
              (y • neutronCharge nOrb) * (w • neutronCharge nOrb) := by
                rw [add_mul, mul_add, mul_add]
                abel
      _ = (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
            rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
              smul_mul_smul_comm, hpp, hpn, hnp, hnn]
            simp
  constructor
  · dsimp [nucleonGaugeFrame, nucleonGaugeFrameInv]
    rw [hprod uP uN uP⁻¹ uN⁻¹]
    have hp : uP * uP⁻¹ = 1 := mul_inv_cancel₀ huP
    have hn : uN * uN⁻¹ = 1 := mul_inv_cancel₀ huN
    rw [hp, hn, one_smul, one_smul, hsum]
  · dsimp [nucleonGaugeFrame, nucleonGaugeFrameInv]
    rw [hprod uP⁻¹ uN⁻¹ uP uN]
    have hp : uP⁻¹ * uP = 1 := inv_mul_cancel₀ huP
    have hn : uN⁻¹ * uN = 1 := inv_mul_cancel₀ huN
    rw [hp, hn, one_smul, one_smul, hsum]

/-- The proton/neutron phase frames form the finite `U(1) × U(1)` product law
on the repository's exact charge projectors. -/
theorem nucleonGaugeFrame_mul (nOrb : ℕ) (a b c d : ℂ) :
    nucleonGaugeFrame nOrb a b * nucleonGaugeFrame nOrb c d =
      nucleonGaugeFrame nOrb (a * c) (b * d) := by
  obtain ⟨hpp, hnn, hpn, hnp, _⟩ := proton_neutron_projectors_peirce nOrb
  have hprod (x y z w : ℂ) :
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
        (z • protonCharge nOrb + w • neutronCharge nOrb) =
      (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
    calc
      (x • protonCharge nOrb + y • neutronCharge nOrb) *
          (z • protonCharge nOrb + w • neutronCharge nOrb) =
          (x • protonCharge nOrb) * (z • protonCharge nOrb) +
            (x • protonCharge nOrb) * (w • neutronCharge nOrb) +
            (y • neutronCharge nOrb) * (z • protonCharge nOrb) +
            (y • neutronCharge nOrb) * (w • neutronCharge nOrb) := by
              rw [add_mul, mul_add, mul_add]
              abel
      _ = (x * z) • protonCharge nOrb + (y * w) • neutronCharge nOrb := by
            rw [smul_mul_smul_comm, smul_mul_smul_comm,
              smul_mul_smul_comm, smul_mul_smul_comm, hpp, hpn, hnp, hnn]
            simp
  dsimp [nucleonGaugeFrame]
  rw [hprod]

/-- The identity phase pair acts as the identity on the complete proton/neutron carrier. -/
theorem nucleonGaugeFrame_one (nOrb : ℕ) :
    nucleonGaugeFrame nOrb 1 1 = 1 := by
  obtain ⟨_, _, _, _, hsum⟩ := proton_neutron_projectors_peirce nOrb
  simpa [nucleonGaugeFrame] using hsum

/-- The four-current operator on the tensor product of the existing Dirac and nucleon
carriers: `γᵘ ⊗ G`. -/
def diracGaugeCurrent (nOrb : ℕ) (μ : Fin 4)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    Matrix (Fin 4 × Nucleon1Idx nOrb) (Fin 4 × Nucleon1Idx nOrb) ℂ :=
  diracGamma μ ⊗ₖ G

/-- A Lorentz generator acting trivially on nucleon species acts on the Dirac factor only.
The identity factor keeps the carrier and tensor convention explicit. -/
def diracGaugeLorentzGenerator (nOrb : ℕ) (S : DiracMatrix) :
    Matrix (Fin 4 × Nucleon1Idx nOrb) (Fin 4 × Nucleon1Idx nOrb) ℂ :=
  S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)

/-- A nucleon gauge generator represented on the same Dirac–isospin carrier. -/
def diracGaugeGenerator (nOrb : ℕ)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    Matrix (Fin 4 × Nucleon1Idx nOrb) (Fin 4 × Nucleon1Idx nOrb) ℂ :=
  (1 : DiracMatrix) ⊗ₖ G

/-- The tensor representation preserves the full noncommutative bracket of
internal gauge generators. -/
theorem diracGaugeGenerator_commutator (nOrb : ℕ)
    (H G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracGaugeGenerator nOrb H * diracGaugeGenerator nOrb G -
      diracGaugeGenerator nOrb G * diracGaugeGenerator nOrb H =
        (1 : DiracMatrix) ⊗ₖ (H * G - G * H) := by
  change ((1 : DiracMatrix) ⊗ₖ H) * ((1 : DiracMatrix) ⊗ₖ G) -
      ((1 : DiracMatrix) ⊗ₖ G) * ((1 : DiracMatrix) ⊗ₖ H) = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.kroneckerMap_apply]
  ring

@[simp] theorem diracGaugeGenerator_smul (nOrb : ℕ) (c : ℂ)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracGaugeGenerator nOrb (c • G) = c • diracGaugeGenerator nOrb G := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [diracGaugeGenerator, Matrix.kroneckerMap_apply]
  ring

/-- The tensor representation preserves the full noncommutative bracket of
Lorentz operators. This statement is on the actual finite
`Dirac ⊗ proton/neutron` carrier. -/
theorem diracGaugeLorentzGenerator_commutator (nOrb : ℕ) (S T : DiracMatrix) :
    diracGaugeLorentzGenerator nOrb S * diracGaugeLorentzGenerator nOrb T -
      diracGaugeLorentzGenerator nOrb T * diracGaugeLorentzGenerator nOrb S =
        (S * T - T * S) ⊗ₖ
          (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) := by
  change (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
      (T ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) -
    (T ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
      (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.kroneckerMap_apply]
  ring

/-- The six CAS/Clifford Lorentz generators close under their complete Lie
bracket after lifting to the same nucleon carrier as the current. -/
theorem diracGaugeLorentzGenerator_lorentz_bracket (nOrb : ℕ)
    (μ ν ρ σ : Fin 4) :
    diracGaugeLorentzGenerator nOrb (diracSpinBivector μ ν) *
        diracGaugeLorentzGenerator nOrb (diracSpinBivector ρ σ) -
      diracGaugeLorentzGenerator nOrb (diracSpinBivector ρ σ) *
        diracGaugeLorentzGenerator nOrb (diracSpinBivector μ ν) =
      (Complex.I • (
        diracMetricCoefficient ν ρ • diracSpinBivector μ σ -
        diracMetricCoefficient μ ρ • diracSpinBivector ν σ -
        diracMetricCoefficient ν σ • diracSpinBivector μ ρ +
        diracMetricCoefficient μ σ • diracSpinBivector ν ρ)) ⊗ₖ
          (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) := by
  rw [diracGaugeLorentzGenerator_commutator, diracSpinBivector_bracket]

/-- Hamiltonian-form current operator gamma-zero gamma-mu tensor G on the same
checked Dirac–nucleon carrier. Its temporal component is the density operator
and its three spatial components are the alpha velocity operators used by the
finite-grid RHB current extraction. -/
def diracHamiltonianCurrent (nOrb : ℕ) (μ : Fin 4)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    Matrix (Fin 4 × Nucleon1Idx nOrb) (Fin 4 × Nucleon1Idx nOrb) ℂ :=
  (diracGamma 0 * diracGamma μ) ⊗ₖ G

/-- Multiplying the covariant current by gamma-zero tensor one gives exactly
the Hamiltonian density/current operator used in the RHB implementation. -/
theorem diracHamiltonianCurrent_factor (nOrb : ℕ) (μ : Fin 4)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    (diracGamma 0 ⊗ₖ
        (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
      diracGaugeCurrent nOrb μ G = diracHamiltonianCurrent nOrb μ G := by
  rw [diracGaugeCurrent, diracHamiltonianCurrent, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul]

/-- The temporal Hamiltonian current is precisely the proton/neutron density
operator one tensor G. -/
theorem diracHamiltonianCurrent_time (nOrb : ℕ)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracHamiltonianCurrent nOrb 0 G = (1 : DiracMatrix) ⊗ₖ G := by
  change (diracGamma 0 * diracGamma 0) ⊗ₖ G =
    (1 : DiracMatrix) ⊗ₖ G
  have hγ₀ : diracGamma 0 * diracGamma 0 = (1 : DiracMatrix) := by
    simpa [diracGamma, InfoGeometry.Clifford.DiracPauliGamma.gamma] using
      InfoGeometry.Clifford.DiracPauliGamma.gamma0_mul_self
  rw [hγ₀]

/-- Each spatial Hamiltonian current component is the existing alpha generator
lifted through the verified nucleon charge operator. -/
theorem diracHamiltonianCurrent_space (nOrb : ℕ) (i : Fin 3)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracHamiltonianCurrent nOrb i.succ G = diracAlpha i ⊗ₖ G := rfl

/-- Matrix-level tensor functoriality for the noncommutative Lorentz operator and a
commuting, verified nucleon charge generator. -/
theorem diracGaugeCurrent_commutator (nOrb : ℕ) (S : DiracMatrix)
    (μ : Fin 4)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracGaugeLorentzGenerator nOrb S * diracGaugeCurrent nOrb μ G -
      diracGaugeCurrent nOrb μ G * diracGaugeLorentzGenerator nOrb S =
        (S * diracGamma μ - diracGamma μ * S) ⊗ₖ G := by
  change (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
      (diracGamma μ ⊗ₖ G) - (diracGamma μ ⊗ₖ G) *
      (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) = _
  have h₁ := Matrix.mul_kronecker_mul S (diracGamma μ)
    (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) G
  have h₂ := Matrix.mul_kronecker_mul (diracGamma μ) S G
    (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
  rw [← h₁, ← h₂]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

/-- The verified Dirac Lorentz generators act on the tensor-product current as
the Lorentz vector law, leaving the independently typed nuclear charge factor fixed. -/
theorem diracGaugeCurrent_lorentz_covariant (nOrb : ℕ)
    (μ ν ρ : Fin 4)
    (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracGaugeLorentzGenerator nOrb (diracSpinBivector μ ν) *
        diracGaugeCurrent nOrb ρ G -
      diracGaugeCurrent nOrb ρ G *
        diracGaugeLorentzGenerator nOrb (diracSpinBivector μ ν) =
      (Complex.I • (diracMetricCoefficient ν ρ • diracGamma μ -
        diracMetricCoefficient μ ρ • diracGamma ν)) ⊗ₖ G := by
  rw [diracGaugeCurrent_commutator, diracSpinBivector_commutator]

/-- Tensor-product commutator: a nucleon gauge generator acts on the charge
factor of the Dirac current and does not alter the Clifford factor. -/
theorem diracGaugeGenerator_current_commutator (nOrb : ℕ)
    (H G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (μ : Fin 4) :
    diracGaugeGenerator nOrb H * diracGaugeCurrent nOrb μ G -
      diracGaugeCurrent nOrb μ G * diracGaugeGenerator nOrb H =
        diracGamma μ ⊗ₖ (H * G - G * H) := by
  change ((1 : DiracMatrix) ⊗ₖ H) * (diracGamma μ ⊗ₖ G) -
      (diracGamma μ ⊗ₖ G) * ((1 : DiracMatrix) ⊗ₖ H) = _
  have h₁ := Matrix.mul_kronecker_mul
    (1 : DiracMatrix) (diracGamma μ) H G
  have h₂ := Matrix.mul_kronecker_mul
    (diracGamma μ) (1 : DiracMatrix) G H
  rw [← h₁, ← h₂]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

/-- Gauge-frame conjugation of the current is the adjoint action on its exact
nucleon charge generator. -/
theorem diracGaugeCurrent_conjugation (nOrb : ℕ)
    (U Uinv : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (μ : Fin 4) (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    ((1 : DiracMatrix) ⊗ₖ U) * diracGaugeCurrent nOrb μ G *
        ((1 : DiracMatrix) ⊗ₖ Uinv) =
      diracGaugeCurrent nOrb μ (U * G * Uinv) := by
  change ((1 : DiracMatrix) ⊗ₖ U) * (diracGamma μ ⊗ₖ G) *
      ((1 : DiracMatrix) ⊗ₖ Uinv) = _
  have h₁ := Matrix.mul_kronecker_mul
    (1 : DiracMatrix) (diracGamma μ) U G
  have h₂ := Matrix.mul_kronecker_mul
    (diracGamma μ) (1 : DiracMatrix) (U * G) Uinv
  rw [← h₁]
  simp only [Matrix.one_mul]
  rw [← h₂]
  simp only [Matrix.one_mul, Matrix.mul_one, diracGaugeCurrent]

/-- Finite Lorentz and nucleon-gauge factors commute because they act on different
factors of the repository's Dirac ⊗ nucleon carrier. -/
theorem diracGaugeLorentzGenerator_commutes_gaugeGenerator (nOrb : ℕ)
    (S : DiracMatrix) (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    diracGaugeLorentzGenerator nOrb S * diracGaugeGenerator nOrb G =
      diracGaugeGenerator nOrb G * diracGaugeLorentzGenerator nOrb S := by
  change (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
      ((1 : DiracMatrix) ⊗ₖ G) =
    ((1 : DiracMatrix) ⊗ₖ G) *
      (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ))
  have hleft := Matrix.mul_kronecker_mul S (1 : DiracMatrix)
    (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) G
  have hright := Matrix.mul_kronecker_mul (1 : DiracMatrix) S G
    (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
  calc
    (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) *
        ((1 : DiracMatrix) ⊗ₖ G) =
      ((S * 1) ⊗ₖ (1 * G)) := hleft.symm
    _ = ((1 * S) ⊗ₖ (G * 1)) := by simp
    _ = ((1 : DiracMatrix) ⊗ₖ G) *
        (S ⊗ₖ (1 : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)) := hright

/-- Exact factorization of a simultaneous finite Lorentz and gauge conjugation.
The matrices may be noncommutative within each carrier; only the tensor factors
are separated. -/
theorem diracGaugeCurrent_joint_conjugation (nOrb : ℕ)
    (S T : DiracMatrix)
    (U V : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (μ : Fin 4) (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    ((S ⊗ₖ U) * diracGaugeCurrent nOrb μ G) * (T ⊗ₖ V) =
      (S * diracGamma μ * T) ⊗ₖ (U * G * V) := by
  change ((S ⊗ₖ U) * (diracGamma μ ⊗ₖ G)) * (T ⊗ₖ V) = _
  have h₁ := Matrix.mul_kronecker_mul S (diracGamma μ) U G
  have h₂ := Matrix.mul_kronecker_mul (S * diracGamma μ) T (U * G) V
  calc
    ((S ⊗ₖ U) * (diracGamma μ ⊗ₖ G)) * (T ⊗ₖ V) =
        ((S * diracGamma μ) ⊗ₖ (U * G)) * (T ⊗ₖ V) := by rw [h₁]
    _ = ((S * diracGamma μ) * T) ⊗ₖ ((U * G) * V) := h₂.symm
    _ = (S * diracGamma μ * T) ⊗ₖ (U * G * V) := by
          simp only [Matrix.mul_assoc]

/-- Finite Lorentz covariance and gauge adjoint action close together on the
actual four-current `γᵘ ⊗ G`. The only Lorentz premise is the displayed vector
law for the chosen source-owned spinor operator. -/
theorem diracGaugeCurrent_joint_covariant (nOrb : ℕ)
    (S T : DiracMatrix)
    (Λ : Matrix (Fin 4) (Fin 4) ℂ)
    (U V : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (hLorentz : ∀ μ : Fin 4,
      S * diracGamma μ * T = ∑ ν : Fin 4, (Λ ν μ) • diracGamma ν)
    (μ : Fin 4) (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    ((S ⊗ₖ U) * diracGaugeCurrent nOrb μ G) * (T ⊗ₖ V) =
      ∑ ν : Fin 4, (Λ ν μ) • diracGaugeCurrent nOrb ν (U * G * V) := by
  rw [diracGaugeCurrent_joint_conjugation, hLorentz μ]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [diracGaugeCurrent, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.sum_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ν hν
  ring

/-- The checked rational Cayley rotor acts on the tensor current with the exact
CAS Lorentz matrix while an arbitrary nucleon gauge frame acts by conjugation. -/
theorem casSampleLorentzGaugeCurrent_covariant (nOrb : ℕ)
    (U V : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (μ : Fin 4) (G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ) :
    ((casSampleRationalRotor ⊗ₖ U) * diracGaugeCurrent nOrb μ G) *
        (diracKreinAdjoint casSampleRationalRotor ⊗ₖ V) =
      ∑ ν : Fin 4, (casSampleLorentzMatrix ν μ) •
        diracGaugeCurrent nOrb ν (U * G * V) := by
  exact diracGaugeCurrent_joint_covariant nOrb casSampleRationalRotor
    (diracKreinAdjoint casSampleRationalRotor) casSampleLorentzMatrix U V
    casSampleRationalRotor_vector_covariance μ G

/-- A charge generator fixed by an invertible gauge frame gives an invariant
Dirac current. -/
theorem diracGaugeCurrent_invariant_of_commutes (nOrb : ℕ)
    (U Uinv G : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ)
    (hcomm : U * G = G * U) (hUinv : U * Uinv = 1) (μ : Fin 4) :
    ((1 : DiracMatrix) ⊗ₖ U) * diracGaugeCurrent nOrb μ G *
        ((1 : DiracMatrix) ⊗ₖ Uinv) = diracGaugeCurrent nOrb μ G := by
  rw [diracGaugeCurrent_conjugation]
  congr 1
  calc
    U * G * Uinv = (G * U) * Uinv := by rw [hcomm]
    _ = G := by rw [Matrix.mul_assoc, hUinv, Matrix.mul_one]

/-- The finite proton/neutron gauge frame leaves each diagonal baryon, electric,
and neutral-isovector current invariant. The frame and its inverse are constructed
from the verified species projectors; no species generator is supplied by hand. -/
theorem nucleonGaugeFrame_invariant_diagonal_currents (nOrb : ℕ)
    (uP uN : ℂ) (huP : uP ≠ 0) (huN : uN ≠ 0) (μ : Fin 4) :
    ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrame nOrb uP uN) *
        diracGaugeCurrent nOrb μ (protonCharge nOrb) *
        ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrameInv nOrb uP uN) =
      diracGaugeCurrent nOrb μ (protonCharge nOrb) ∧
    ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrame nOrb uP uN) *
        diracGaugeCurrent nOrb μ (neutronCharge nOrb) *
        ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrameInv nOrb uP uN) =
      diracGaugeCurrent nOrb μ (neutronCharge nOrb) ∧
    ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrame nOrb uP uN) *
        diracGaugeCurrent nOrb μ (baryonCharge nOrb) *
        ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrameInv nOrb uP uN) =
      diracGaugeCurrent nOrb μ (baryonCharge nOrb) ∧
    ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrame nOrb uP uN) *
        diracGaugeCurrent nOrb μ (isovectorCharge nOrb) *
        ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrameInv nOrb uP uN) =
      diracGaugeCurrent nOrb μ (isovectorCharge nOrb) ∧
    ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrame nOrb uP uN) *
        diracGaugeCurrent nOrb μ (electricCharge nOrb) *
        ((1 : DiracMatrix) ⊗ₖ nucleonGaugeFrameInv nOrb uP uN) =
      diracGaugeCurrent nOrb μ (electricCharge nOrb) := by
  let U := nucleonGaugeFrame nOrb uP uN
  let Uinv := nucleonGaugeFrameInv nOrb uP uN
  have hU : U * Uinv = 1 :=
    (nucleonGaugeFrame_inverse nOrb uP uN huP huN).1
  have hP : U * protonCharge nOrb = protonCharge nOrb * U := by
    have h := nucleonDiagonalCharge_commute nOrb uP uN 1 0
    simpa [U, nucleonGaugeFrame] using h
  have hN : U * neutronCharge nOrb = neutronCharge nOrb * U := by
    have h := nucleonDiagonalCharge_commute nOrb uP uN 0 1
    simpa [U, nucleonGaugeFrame] using h
  have hB : U * baryonCharge nOrb = baryonCharge nOrb * U := by
    dsimp [baryonCharge]
    rw [Matrix.mul_add, Matrix.add_mul, hP, hN]
  have hI : U * isovectorCharge nOrb = isovectorCharge nOrb * U := by
    dsimp [isovectorCharge]
    rw [Matrix.mul_sub, Matrix.sub_mul, hP, hN]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact diracGaugeCurrent_invariant_of_commutes nOrb U Uinv
      (protonCharge nOrb) hP hU μ
  · exact diracGaugeCurrent_invariant_of_commutes nOrb U Uinv
      (neutronCharge nOrb) hN hU μ
  · exact diracGaugeCurrent_invariant_of_commutes nOrb U Uinv
      (baryonCharge nOrb) hB hU μ
  · exact diracGaugeCurrent_invariant_of_commutes nOrb U Uinv
      (isovectorCharge nOrb) hI hU μ
  · exact diracGaugeCurrent_invariant_of_commutes nOrb U Uinv
      (electricCharge nOrb) (by simpa [electricCharge] using hP) hU μ

/-- The checked `T₃,T₊,T₋` matrices are the charge generators already used by
the repository's `isospinSU2Rep`. -/
def isospinGenerator3 (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3

def isospinGeneratorPlus (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus

def isospinGeneratorMinus (nOrb : ℕ) : Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ :=
  liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus

/-- The single-nucleon isospin generators retain the exact `su(2)` brackets after
the repository's algebra-homomorphic orbital/spin lift. -/
theorem isospinGenerator_su2 (nOrb : ℕ) :
    isospinGenerator3 nOrb * isospinGeneratorPlus nOrb -
        isospinGeneratorPlus nOrb * isospinGenerator3 nOrb = isospinGeneratorPlus nOrb ∧
    isospinGenerator3 nOrb * isospinGeneratorMinus nOrb -
        isospinGeneratorMinus nOrb * isospinGenerator3 nOrb = -isospinGeneratorMinus nOrb ∧
    isospinGeneratorPlus nOrb * isospinGeneratorMinus nOrb -
        isospinGeneratorMinus nOrb * isospinGeneratorPlus nOrb =
          (2 : ℂ) • isospinGenerator3 nOrb := by
  constructor
  · change liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus -
      liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 = _
    rw [← map_mul liftIsospinAlg, ← map_mul liftIsospinAlg, ← map_sub liftIsospinAlg,
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_plus]
    rfl
  constructor
  · change liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus -
      liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 = _
    rw [← map_mul liftIsospinAlg, ← map_mul liftIsospinAlg, ← map_sub liftIsospinAlg,
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_minus]
    rw [map_neg]
    rfl
  · change liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus -
      liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus = _
    rw [← map_mul liftIsospinAlg, ← map_mul liftIsospinAlg, ← map_sub liftIsospinAlg,
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_plus_minus,
      map_smul]
    rfl

/-- The actual tensor-lifted nucleon operators retain all three `su(2)` Lie
brackets on the Dirac–isospin carrier. The structure constants are inherited
from `NuclearWignerSupermultiplet.isospinSU2Rep`. -/
theorem diracGaugeGenerator_isospin_su2 (nOrb : ℕ) :
    diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) -
      diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
          diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) ∧
    diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) -
      diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
          -diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) ∧
    diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) -
      diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) =
          (2 : ℂ) • diracGaugeGenerator nOrb (isospinGenerator3 nOrb) := by
  obtain ⟨h3p, h3m, hpm⟩ := isospinGenerator_su2 nOrb
  constructor
  · rw [diracGaugeGenerator_commutator, h3p]
    rfl
  constructor
  · rw [diracGaugeGenerator_commutator, h3m]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [diracGaugeGenerator, Matrix.kroneckerMap_apply, Matrix.neg_apply]
  · rw [diracGaugeGenerator_commutator, hpm]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [diracGaugeGenerator, Matrix.kroneckerMap_apply, Matrix.smul_apply]
    ring

/-- Proton-minus-neutron charge is twice the verified isospin `T₃` generator;
the factor follows from the existing convention `T₃ = σ₃/2`. -/
theorem isovectorCharge_eq_two_isospinGenerator3 (nOrb : ℕ) :
    isovectorCharge nOrb = (2 : ℂ) • isospinGenerator3 nOrb := by
  simp only [isovectorCharge, protonCharge, neutronCharge, protonProj1,
    neutronProj1, isospinGenerator3]
  rw [← map_sub liftIsospinAlg, ← map_smul liftIsospinAlg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3,
      InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli3]

/-- The exact non-Abelian isospin action on the charged current multiplet. -/
theorem diracIsospinCurrent_plus_transforms (nOrb : ℕ) (μ : Fin 4) :
    diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) := by
  rw [diracGaugeGenerator_current_commutator]
  change diracGamma μ ⊗ₖ
      (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus -
       liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3) = _
  rw [← map_mul liftIsospinAlg, ← map_mul liftIsospinAlg,
    ← map_sub liftIsospinAlg,
    InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_plus]
  rfl

theorem diracIsospinCurrent_minus_transforms (nOrb : ℕ) (μ : Fin 4) :
    diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
      -diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) := by
  rw [diracGaugeGenerator_current_commutator]
  change diracGamma μ ⊗ₖ
      (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus -
       liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus *
        liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3) = _
  rw [← map_mul liftIsospinAlg, ← map_mul liftIsospinAlg,
    ← map_sub liftIsospinAlg,
    InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_minus]
  rw [map_neg]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [diracGaugeCurrent, isospinGeneratorMinus, liftIsospinAlg_apply,
    Matrix.kroneckerMap_apply]

/-- The raising generator sends the lowering current to the neutral isovector current. -/
theorem diracIsospinCurrent_plus_minus_transforms (nOrb : ℕ) (μ : Fin 4) :
    diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) =
      (2 : ℂ) • diracGaugeCurrent nOrb μ (isospinGenerator3 nOrb) := by
  rw [diracGaugeGenerator_current_commutator]
  obtain ⟨_, _, hpm⟩ := isospinGenerator_su2 nOrb
  rw [hpm]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [diracGaugeCurrent, diracGaugeGenerator, Matrix.kroneckerMap_apply,
    Matrix.smul_apply]
  ring

/-- The lowering generator sends the raising current to the negative neutral current. -/
theorem diracIsospinCurrent_minus_plus_transforms (nOrb : ℕ) (μ : Fin 4) :
    diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) =
      -(2 : ℂ) • diracGaugeCurrent nOrb μ (isospinGenerator3 nOrb) := by
  rw [diracGaugeGenerator_current_commutator]
  obtain ⟨_, _, hpm⟩ := isospinGenerator_su2 nOrb
  have hmp : isospinGeneratorMinus nOrb * isospinGeneratorPlus nOrb -
      isospinGeneratorPlus nOrb * isospinGeneratorMinus nOrb =
        -(2 : ℂ) • isospinGenerator3 nOrb := by
    rw [← neg_sub, hpm, neg_smul]
  rw [hmp]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [diracGaugeCurrent, diracGaugeGenerator, Matrix.kroneckerMap_apply,
    Matrix.smul_apply]
  ring

/-- Equal-charge ladder currents commute with their own raising/lowering generator. -/
theorem diracIsospinCurrent_same_ladder_transforms (nOrb : ℕ) (μ : Fin 4) :
    diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) = 0 ∧
    diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) = 0 := by
  constructor <;> rw [diracGaugeGenerator_current_commutator]
  · have h := isospinGenerator_su2 nOrb
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [diracGaugeCurrent, diracGaugeGenerator, isospinGeneratorPlus,
      liftIsospinAlg_apply, Matrix.kroneckerMap_apply]
  · have h := isospinGenerator_su2 nOrb
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [diracGaugeCurrent, diracGaugeGenerator, isospinGeneratorMinus,
      liftIsospinAlg_apply, Matrix.kroneckerMap_apply]

/-- Complete adjoint `su(2)` action on the Lorentz four-current multiplet, on the
actual lifted proton/neutron isospin carrier. -/
theorem diracIsospinCurrent_su2_closure (nOrb : ℕ) (μ : Fin 4) :
    (diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb)) ∧
    (diracGaugeGenerator nOrb (isospinGenerator3 nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGenerator3 nOrb) =
        -diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb)) ∧
    (diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) =
        (2 : ℂ) • diracGaugeCurrent nOrb μ (isospinGenerator3 nOrb)) ∧
    (diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) =
        -(2 : ℂ) • diracGaugeCurrent nOrb μ (isospinGenerator3 nOrb)) ∧
    (diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorPlus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorPlus nOrb) = 0) ∧
    (diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) *
        diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) -
      diracGaugeCurrent nOrb μ (isospinGeneratorMinus nOrb) *
        diracGaugeGenerator nOrb (isospinGeneratorMinus nOrb) = 0) := by
  exact ⟨diracIsospinCurrent_plus_transforms nOrb μ,
    diracIsospinCurrent_minus_transforms nOrb μ,
    diracIsospinCurrent_plus_minus_transforms nOrb μ,
    diracIsospinCurrent_minus_plus_transforms nOrb μ,
    (diracIsospinCurrent_same_ladder_transforms nOrb μ).1,
    (diracIsospinCurrent_same_ladder_transforms nOrb μ).2⟩

section LocalNucleonGauge

variable {Point Tangent : Type*} {nOrb : ℕ}

abbrev NucleonGaugeMatrix (nOrb : ℕ) :=
  Matrix (Nucleon1Idx nOrb) (Nucleon1Idx nOrb) ℂ

/-- Point-dependent proton/neutron phases with explicit directional derivative
channels. The derivatives are supplied by the selected geometric backend. -/
structure NucleonDiagonalGaugeField (nOrb : ℕ) where
  uP : Point → ℂ
  uN : Point → ℂ
  dP : Point → Tangent → ℂ
  dN : Point → Tangent → ℂ
  uP_ne : ∀ p, uP p ≠ 0
  uN_ne : ∀ p, uN p ≠ 0

/-- The gauge value is built from the repository's verified charge projectors. -/
def NucleonDiagonalGaugeField.value (F : NucleonDiagonalGaugeField
    (Point := Point) (Tangent := Tangent) nOrb) (p : Point) :
    NucleonGaugeMatrix nOrb :=
  nucleonGaugeFrame nOrb (F.uP p) (F.uN p)

/-- The directional derivative uses the same proton/neutron projectors. -/
def NucleonDiagonalGaugeField.derivative (F : NucleonDiagonalGaugeField
    (Point := Point) (Tangent := Tangent) nOrb) (p : Point) (X : Tangent) :
    NucleonGaugeMatrix nOrb :=
  nucleonGaugeFrame nOrb (F.dP p X) (F.dN p X)

/-- Right logarithmic derivative `dU * U⁻¹` of the diagonal gauge frame. -/
def NucleonDiagonalGaugeField.theta (F : NucleonDiagonalGaugeField
    (Point := Point) (Tangent := Tangent) nOrb) (p : Point) (X : Tangent) :
    NucleonGaugeMatrix nOrb :=
  nucleonGaugeFrame nOrb
    (F.dP p X * (F.uP p)⁻¹)
    (F.dN p X * (F.uN p)⁻¹)

/-- The point-dependent connection one-form is exactly the derivative of the
frame multiplied by the inverse from the verified Peirce decomposition. -/
theorem NucleonDiagonalGaugeField.theta_eq_derivative_mul_inverse
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (p : Point) (X : Tangent) :
    F.theta p X = F.derivative p X *
      nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p) := by
  change nucleonGaugeFrame nOrb
      (F.dP p X * (F.uP p)⁻¹) (F.dN p X * (F.uN p)⁻¹) =
    nucleonGaugeFrame nOrb (F.dP p X) (F.dN p X) *
      nucleonGaugeFrame nOrb ((F.uP p)⁻¹) ((F.uN p)⁻¹)
  exact (nucleonGaugeFrame_mul nOrb (F.dP p X) (F.dN p X)
    ((F.uP p)⁻¹) ((F.uN p)⁻¹)).symm

/-- The exact proton/neutron phase field gives the invertible frame and
Maurer--Cartan form consumed by the existing local-gauge connection owner. -/
def NucleonDiagonalGaugeField.toRightMaurerCartanFrame
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb) :
    RightMaurerCartanFrame (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb) where
  frame p := Units.mk (F.value p)
    (nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p))
    (nucleonGaugeFrame_inverse nOrb (F.uP p) (F.uN p)
      (F.uP_ne p) (F.uN_ne p)).1
    (nucleonGaugeFrame_inverse nOrb (F.uP p) (F.uN p)
      (F.uP_ne p) (F.uN_ne p)).2
  theta := F.theta

end LocalNucleonGauge

section LocalCurrentCovariantDerivative

variable {Point Tangent : Type*} {nOrb : ℕ}

abbrev DiracNucleonMatrix (nOrb : ℕ) :=
  Matrix (Fin 4 × Nucleon1Idx nOrb) (Fin 4 × Nucleon1Idx nOrb) ℂ

/-- The actual tensor-product representation of the nucleon operator algebra
on the repository's Dirac ⊗ nucleon carrier. -/
def diracNucleonRepresentation (nOrb : ℕ) :
    NucleonGaugeMatrix nOrb →+* DiracNucleonMatrix nOrb where
  toFun := diracGaugeGenerator nOrb
  map_one' := by
    change (1 : DiracMatrix) ⊗ₖ
        (1 : NucleonGaugeMatrix nOrb) = 1
    ext ⟨i, a⟩ ⟨j, b⟩
    change (if i = j then (1 : ℂ) else 0) *
        (if a = b then (1 : ℂ) else 0) =
      (if (i, a) = (j, b) then (1 : ℂ) else 0)
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]
  map_mul' A B := by
    dsimp [diracGaugeGenerator]
    rw [← Matrix.mul_kronecker_mul]
    simp
  map_zero' := by
    change (1 : DiracMatrix) ⊗ₖ (0 : NucleonGaugeMatrix nOrb) = 0
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kroneckerMap_apply]
  map_add' A B := by
    change (1 : DiracMatrix) ⊗ₖ (A + B) =
      (1 : DiracMatrix) ⊗ₖ A + (1 : DiracMatrix) ⊗ₖ B
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kroneckerMap_apply]
    ring

@[simp] theorem diracGaugeCurrent_add (nOrb : ℕ) (μ : Fin 4)
    (A B : NucleonGaugeMatrix nOrb) :
    diracGaugeCurrent nOrb μ (A + B) =
      diracGaugeCurrent nOrb μ A + diracGaugeCurrent nOrb μ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [diracGaugeCurrent, Matrix.kroneckerMap_apply]
  ring

/-- Lift a species-space connection through the verified tensor-product
representation; its matrix products remain the original noncommutative products. -/
def liftNucleonConnection
    (C : Connection (Point := Point) (Tangent := Tangent)
      (Value := NucleonGaugeMatrix nOrb)) :
    Connection (Point := Point) (Tangent := Tangent)
      (Value := DiracNucleonMatrix nOrb) :=
  mapConnection (diracNucleonRepresentation nOrb) C

/-- Lift a nucleon-valued adjoint field to the Dirac four-current `γᵘ ⊗ j`.
The directional derivative channel is lifted by the same operator. -/
def diracGaugeCurrentDifferentialField (μ : Fin 4)
    (s : AdjointDifferentialField (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb)) :
    AdjointDifferentialField (Point := Point) (Tangent := Tangent)
      (A := DiracNucleonMatrix nOrb) where
  value p := diracGaugeCurrent nOrb μ (s.value p)
  derivative p X := diracGaugeCurrent nOrb μ (s.derivative p X)

/-- On the lifted carrier, the covariant derivative of `γᵘ ⊗ j` factors as
`γᵘ ⊗ D j`. This uses the checked tensor commutator, not a commuting surrogate. -/
theorem adjointCovariantDerivative_diracGaugeCurrent (μ : Fin 4)
    (C : Connection (Point := Point) (Tangent := Tangent)
      (Value := NucleonGaugeMatrix nOrb))
    (s : AdjointDifferentialField (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb))
    (p : Point) (X : Tangent) :
    adjointCovariantDerivative (liftNucleonConnection C)
        (diracGaugeCurrentDifferentialField μ s) p X =
      diracGaugeCurrent nOrb μ (adjointCovariantDerivative C s p X) := by
  change diracGaugeCurrent nOrb μ (s.derivative p X) +
      (diracGaugeGenerator nOrb (C.form p X) *
          diracGaugeCurrent nOrb μ (s.value p) -
        diracGaugeCurrent nOrb μ (s.value p) *
          diracGaugeGenerator nOrb (C.form p X)) =
    diracGaugeCurrent nOrb μ
      (s.derivative p X +
        (C.form p X * s.value p - s.value p * C.form p X))
  rw [diracGaugeGenerator_current_commutator]
  rw [diracGaugeCurrent_add]
  rfl

/-- Lift the verified right Maurer--Cartan frame from the proton/neutron carrier
to the actual Dirac ⊗ nucleon carrier. The group element is transported through
the multiplicative representation and the logarithmic derivative through the
same operator map. -/
def NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb) :
    RightMaurerCartanFrame (Point := Point) (Tangent := Tangent)
      (A := DiracNucleonMatrix nOrb) where
  frame p := Units.map (diracNucleonRepresentation nOrb).toMonoidHom
    ((F.toRightMaurerCartanFrame).frame p)
  theta p X := diracGaugeGenerator nOrb (F.theta p X)

@[simp] theorem NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame_val
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (p : Point) :
    ((F.toDiracRightMaurerCartanFrame.frame p : DiracNucleonMatrix nOrb)) =
      diracGaugeGenerator nOrb (F.value p) := by
  simp [NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame,
    NucleonDiagonalGaugeField.toRightMaurerCartanFrame,
    NucleonDiagonalGaugeField.value, diracNucleonRepresentation,
    diracGaugeGenerator]

@[simp] theorem NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame_inv_val
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (p : Point) :
    (((F.toDiracRightMaurerCartanFrame.frame p)⁻¹ :
      (DiracNucleonMatrix nOrb)ˣ) : DiracNucleonMatrix nOrb) =
      diracGaugeGenerator nOrb
        (nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p)) := by
  simp [NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame,
    NucleonDiagonalGaugeField.toRightMaurerCartanFrame,
    NucleonDiagonalGaugeField.value, diracNucleonRepresentation,
    diracGaugeGenerator]

/-- The lifted Maurer--Cartan one-form is exactly the derivative of the lifted
phase frame times its inverse, inherited from the checked proton/neutron frame. -/
theorem NucleonDiagonalGaugeField.toDirac_theta_eq_derivative_mul_inverse
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (p : Point) (X : Tangent) :
    (F.toDiracRightMaurerCartanFrame).theta p X =
      diracGaugeGenerator nOrb (F.derivative p X) *
        (((F.toDiracRightMaurerCartanFrame.frame p)⁻¹ :
          (DiracNucleonMatrix nOrb)ˣ) : DiracNucleonMatrix nOrb) := by
  rw [NucleonDiagonalGaugeField.toDiracRightMaurerCartanFrame_inv_val]
  change diracGaugeGenerator nOrb (F.theta p X) =
    diracGaugeGenerator nOrb (F.derivative p X) *
      diracGaugeGenerator nOrb
        (nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p))
  rw [F.theta_eq_derivative_mul_inverse]
  change (diracNucleonRepresentation nOrb)
      (F.derivative p X * nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p)) = _
  rw [map_mul]
  rfl

/-- The lifted gauge frame conjugates `γᵘ ⊗ G` by conjugating only the nucleon
factor. This is the finite matrix representation of the adjoint gauge action. -/
theorem NucleonDiagonalGaugeField.diracCurrent_conjugation
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (μ : Fin 4) (G : NucleonGaugeMatrix nOrb) (p : Point) :
    innerConjugation (F.toDiracRightMaurerCartanFrame.frame p)
        (diracGaugeCurrent nOrb μ G) =
      diracGaugeCurrent nOrb μ
        (innerConjugation ((F.toRightMaurerCartanFrame).frame p) G) := by
  change diracGaugeGenerator nOrb (F.value p) *
      diracGaugeCurrent nOrb μ G *
        diracGaugeGenerator nOrb
          (nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p)) =
    diracGaugeCurrent nOrb μ
      (nucleonGaugeFrame nOrb (F.uP p) (F.uN p) * G *
        nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p))
  exact diracGaugeCurrent_conjugation nOrb
    (nucleonGaugeFrame nOrb (F.uP p) (F.uN p))
    (nucleonGaugeFrameInv nOrb (F.uP p) (F.uN p)) μ G

/-- Full point-dependent gauge covariance for the Dirac four-current on the
finite Dirac ⊗ proton/neutron carrier. The connection and current use the
repository's local-gauge Maurer--Cartan implementation and the exact charge
projectors. Derivatives here are the explicitly supplied directional channels. -/
theorem diracGaugeCurrent_localCovariantDerivative
    (F : NucleonDiagonalGaugeField (Point := Point) (Tangent := Tangent) nOrb)
    (C : Connection (Point := Point) (Tangent := Tangent)
      (Value := NucleonGaugeMatrix nOrb))
    (s : AdjointDifferentialField (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb))
    (μ : Fin 4) (p : Point) (X : Tangent) :
    adjointCovariantDerivative
        (localGaugeConnection F.toDiracRightMaurerCartanFrame
          (liftNucleonConnection C))
        (localGaugeField F.toDiracRightMaurerCartanFrame
          (diracGaugeCurrentDifferentialField μ s)) p X =
      diracGaugeCurrent nOrb μ
        (innerConjugation ((F.toRightMaurerCartanFrame).frame p)
          (adjointCovariantDerivative C s p X)) := by
  rw [localGaugeField_covariantDerivative,
    adjointCovariantDerivative_diracGaugeCurrent]
  exact F.diracCurrent_conjugation μ
    (adjointCovariantDerivative C s p X) p

end LocalCurrentCovariantDerivative

section LocalIsospinGauge

variable {Point Tangent : Type*} {nOrb : ℕ}

abbrev IsospinFundamentalMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- A pointwise `SU(2)` isospin frame on the exact fundamental carrier. Its
right logarithmic derivative and directional derivative are explicit data,
matching the local-gauge owner rather than postulating manifold calculus. -/
structure NucleonIsospinSU2GaugeField where
  value : Point → IsospinFundamentalMatrix
  inverse : Point → IsospinFundamentalMatrix
  derivative : Point → Tangent → IsospinFundamentalMatrix
  theta : Point → Tangent → IsospinFundamentalMatrix
  value_mul_inverse : ∀ p, value p * inverse p = 1
  inverse_mul_value : ∀ p, inverse p * value p = 1
  unitary : ∀ p, star (value p) * value p = 1
  special : ∀ p, (value p).det = 1
  theta_eq : ∀ p X, theta p X = derivative p X * inverse p
  theta_skew : ∀ p X, star (theta p X) = -theta p X
  theta_trace_zero : ∀ p X, Matrix.trace (theta p X) = 0

namespace NucleonIsospinSU2GaugeField

variable (F : NucleonIsospinSU2GaugeField (Point := Point) (Tangent := Tangent))

/-- Unitarity and the two-sided inverse identify the inverse with the adjoint. -/
theorem inverse_eq_adjoint (p : Point) : F.inverse p = star (F.value p) := by
  calc
    F.inverse p = (star (F.value p) * F.value p) * F.inverse p := by
      rw [F.unitary p, one_mul]
    _ = star (F.value p) * (F.value p * F.inverse p) := by
      rw [Matrix.mul_assoc]
    _ = star (F.value p) := by rw [F.value_mul_inverse p, mul_one]

/-- The existing fundamental isospin representation is lifted through
`liftIsospinAlg` to the repository's nucleon carrier. -/
def toNucleonRightMaurerCartanFrame (nOrb : ℕ) :
    RightMaurerCartanFrame (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb) where
  frame p := Units.mk (liftIsospinAlg (F.value p))
    (liftIsospinAlg (F.inverse p)) (by
      rw [← map_mul liftIsospinAlg, F.value_mul_inverse p, map_one]) (by
      rw [← map_mul liftIsospinAlg, F.inverse_mul_value p, map_one])
  theta p X := liftIsospinAlg (F.theta p X)

/-- Lift the exact isospin frame to the Dirac tensor carrier by the verified
multiplicative representation. -/
def toDiracRightMaurerCartanFrame (nOrb : ℕ) :
    RightMaurerCartanFrame (Point := Point) (Tangent := Tangent)
      (A := DiracNucleonMatrix nOrb) where
  frame p := Units.map (diracNucleonRepresentation nOrb).toMonoidHom
    ((F.toNucleonRightMaurerCartanFrame nOrb).frame p)
  theta p X := diracGaugeGenerator nOrb (liftIsospinAlg (F.theta p X))

@[simp] theorem toNucleonRightMaurerCartanFrame_val (nOrb : ℕ) (p : Point) :
    (((F.toNucleonRightMaurerCartanFrame nOrb).frame p :
      NucleonGaugeMatrix nOrb)) = liftIsospinAlg (F.value p) := by
  simp [toNucleonRightMaurerCartanFrame]

@[simp] theorem toNucleonRightMaurerCartanFrame_inv_val (nOrb : ℕ) (p : Point) :
    ((((F.toNucleonRightMaurerCartanFrame nOrb).frame p)⁻¹ :
      (NucleonGaugeMatrix nOrb)ˣ) : NucleonGaugeMatrix nOrb) =
        liftIsospinAlg (F.inverse p) := by
  simp [toNucleonRightMaurerCartanFrame]

@[simp] theorem toDiracRightMaurerCartanFrame_val (nOrb : ℕ) (p : Point) :
    (((F.toDiracRightMaurerCartanFrame nOrb).frame p :
      DiracNucleonMatrix nOrb)) =
      diracGaugeGenerator nOrb (liftIsospinAlg (F.value p)) := by
  simp [toDiracRightMaurerCartanFrame, diracNucleonRepresentation,
    diracGaugeGenerator]

@[simp] theorem toDiracRightMaurerCartanFrame_inv_val (nOrb : ℕ) (p : Point) :
    ((((F.toDiracRightMaurerCartanFrame nOrb).frame p)⁻¹ :
      (DiracNucleonMatrix nOrb)ˣ) : DiracNucleonMatrix nOrb) =
      diracGaugeGenerator nOrb (liftIsospinAlg (F.inverse p)) := by
  simp only [toDiracRightMaurerCartanFrame, Units.coe_map_inv,
    toNucleonRightMaurerCartanFrame_inv_val, diracNucleonRepresentation,
    diracGaugeGenerator]
  rfl

/-- The finite local adjoint action on the actual Dirac four-current. -/
theorem diracCurrent_conjugation (nOrb : ℕ) (μ : Fin 4)
    (G : NucleonGaugeMatrix nOrb) (p : Point) :
    innerConjugation ((F.toDiracRightMaurerCartanFrame nOrb).frame p)
        (diracGaugeCurrent nOrb μ G) =
      diracGaugeCurrent nOrb μ
        (innerConjugation ((F.toNucleonRightMaurerCartanFrame nOrb).frame p) G) := by
  change diracGaugeGenerator nOrb (liftIsospinAlg (F.value p)) *
      diracGaugeCurrent nOrb μ G *
        diracGaugeGenerator nOrb (liftIsospinAlg (F.inverse p)) =
    diracGaugeCurrent nOrb μ
      (liftIsospinAlg (F.value p) * G * liftIsospinAlg (F.inverse p))
  exact diracGaugeCurrent_conjugation nOrb
    (liftIsospinAlg (F.value p)) (liftIsospinAlg (F.inverse p)) μ G

/-- Full finite-dimensional local `SU(2)` gauge covariance of the Dirac
four-current and its noncommutative adjoint covariant derivative. -/
theorem diracGaugeCurrent_localSU2CovariantDerivative (nOrb : ℕ)
    (C : Connection (Point := Point) (Tangent := Tangent)
      (Value := NucleonGaugeMatrix nOrb))
    (s : AdjointDifferentialField (Point := Point) (Tangent := Tangent)
      (A := NucleonGaugeMatrix nOrb))
    (μ : Fin 4) (p : Point) (X : Tangent) :
    adjointCovariantDerivative
        (localGaugeConnection (F.toDiracRightMaurerCartanFrame nOrb)
          (liftNucleonConnection C))
        (localGaugeField (F.toDiracRightMaurerCartanFrame nOrb)
          (diracGaugeCurrentDifferentialField μ s)) p X =
      diracGaugeCurrent nOrb μ
        (innerConjugation ((F.toNucleonRightMaurerCartanFrame nOrb).frame p)
          (adjointCovariantDerivative C s p X)) := by
  rw [localGaugeField_covariantDerivative,
    adjointCovariantDerivative_diracGaugeCurrent]
  exact F.diracCurrent_conjugation nOrb μ
    (adjointCovariantDerivative C s p X) p

end NucleonIsospinSU2GaugeField

end LocalIsospinGauge

end InfoGeometry.Physics.DiracLorentzGaugeClosure
