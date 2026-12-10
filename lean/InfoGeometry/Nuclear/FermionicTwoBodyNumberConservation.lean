/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge

set_option autoImplicit false

/-!
# Fermionic two-body operators preserve total particle number

This bridge reuses the repository's abstract CAR owner. It proves that every
quartic monomial with two creation and two annihilation operators commutes with
the total number operator, and hence so does any finite real linear combination
whose modes lie in the declared finite support. This is the operator-algebraic
number-conservation theorem underlying the Julia FCI assembly; it is not yet a
refinement proof for the Julia bitmask implementation.
-/

noncomputable section

namespace InfoGeometry.Nuclear.FermionicTwoBodyNumberConservation

open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR

variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The ordered quartic word in the Hamiltonian convention
`a†_p a†_q a_s a_r`. -/
def twoBodyWord (car : QuasiparticleCAR ι A) (p q r s : ι) : A :=
  car.adag p * car.adag q * car.a s * car.a r

/-- The total quasiparticle number on a finite set of modes commutes with each
number-conserving quartic CAR monomial. -/
theorem totalNumber_comm_twoBodyWord (car : QuasiparticleCAR ι A)
    (support : Finset ι) (p q r s : ι)
    (hp : p ∈ support) (hq : q ∈ support)
    (hr : r ∈ support) (hs : s ∈ support) :
    comm (car.totalNumberOp support) (twoBodyWord car p q r s) = 0 := by
  dsimp [twoBodyWord]
  simp only [comm_mul_right,
    car.comm_totalNumberOp_adag support p hp,
    car.comm_totalNumberOp_adag support q hq,
    car.comm_totalNumberOp_a support s hs,
    car.comm_totalNumberOp_a support r hr]
  noncomm_ring

/-- A finite real linear combination of supported two-body words. -/
def finiteTwoBodyHamiltonian (car : QuasiparticleCAR ι A)
    (terms : Finset (ι × ι × ι × ι))
    (V : ι × ι × ι × ι → ℝ) : A :=
  ∑ x ∈ terms,
    V x • twoBodyWord car x.1 x.2.1 x.2.2.1 x.2.2.2

/-- A finite real linear combination of supported one-body scattering words. -/
def finiteOneBodyHamiltonian (car : QuasiparticleCAR ι A)
    (terms : Finset (ι × ι)) (T : ι × ι → ℝ) : A :=
  ∑ x ∈ terms, T x • (car.adag x.1 * car.a x.2)

/-- Any finite supported one-body Hamiltonian commutes with total number. -/
theorem totalNumber_comm_finiteOneBodyHamiltonian
    (car : QuasiparticleCAR ι A) (support : Finset ι)
    (terms : Finset (ι × ι)) (T : ι × ι → ℝ)
    (hterms : ∀ x ∈ terms, x.1 ∈ support ∧ x.2 ∈ support) :
    comm (car.totalNumberOp support) (finiteOneBodyHamiltonian car terms T) = 0 := by
  dsimp [finiteOneBodyHamiltonian]
  rw [car.comm_totalNumberOp_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rcases hterms x hx with ⟨hi, hj⟩
  have hscattering := car.comm_totalNumberOp_scattering support hi hj
  have hsmul :
      comm (car.totalNumberOp support) (T x • (car.adag x.1 * car.a x.2)) =
        T x • comm (car.totalNumberOp support) (car.adag x.1 * car.a x.2) := by
    dsimp [InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR.comm]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  rw [hsmul, hscattering, smul_zero]

/-- Any finite supported two-body Hamiltonian commutes with total number. -/
theorem totalNumber_comm_finiteTwoBodyHamiltonian
    (car : QuasiparticleCAR ι A) (support : Finset ι)
    (terms : Finset (ι × ι × ι × ι))
    (V : ι × ι × ι × ι → ℝ)
    (hterms : ∀ x ∈ terms,
      x.1 ∈ support ∧ x.2.1 ∈ support ∧ x.2.2.1 ∈ support ∧ x.2.2.2 ∈ support) :
    comm (car.totalNumberOp support)
      (finiteTwoBodyHamiltonian car terms V) = 0 := by
  dsimp [finiteTwoBodyHamiltonian]
  rw [car.comm_totalNumberOp_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rcases hterms x hx with ⟨hp, hq, hr, hs⟩
  have hword := totalNumber_comm_twoBodyWord car support x.1 x.2.1 x.2.2.1 x.2.2.2
    hp hq hr hs
  have hsmul :
      comm (car.totalNumberOp support)
          (V x • twoBodyWord car x.1 x.2.1 x.2.2.1 x.2.2.2) =
        V x • comm (car.totalNumberOp support)
          (twoBodyWord car x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    dsimp [InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR.comm]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  rw [hsmul, hword, smul_zero]

/-- The finite particle-number-preserving Hamiltonian consisting of the
one- and two-body terms above. -/
def finiteFermionicHamiltonian (car : QuasiparticleCAR ι A)
    (oneBodyTerms : Finset (ι × ι)) (T : ι × ι → ℝ)
    (twoBodyTerms : Finset (ι × ι × ι × ι))
    (V : ι × ι × ι × ι → ℝ) : A :=
  finiteOneBodyHamiltonian car oneBodyTerms T +
    finiteTwoBodyHamiltonian car twoBodyTerms V

/-- Any finite supported Hamiltonian made of one-body scattering terms and
quartic two-body terms commutes with total number. No Hermiticity or coefficient
symmetry is assumed. -/
theorem totalNumber_comm_finiteFermionicHamiltonian
    (car : QuasiparticleCAR ι A) (support : Finset ι)
    (oneBodyTerms : Finset (ι × ι)) (T : ι × ι → ℝ)
    (twoBodyTerms : Finset (ι × ι × ι × ι))
    (V : ι × ι × ι × ι → ℝ)
    (honeBody : ∀ x ∈ oneBodyTerms, x.1 ∈ support ∧ x.2 ∈ support)
    (htwoBody : ∀ x ∈ twoBodyTerms,
      x.1 ∈ support ∧ x.2.1 ∈ support ∧ x.2.2.1 ∈ support ∧ x.2.2.2 ∈ support) :
    comm (car.totalNumberOp support)
      (finiteFermionicHamiltonian car oneBodyTerms T twoBodyTerms V) = 0 := by
  change comm (car.totalNumberOp support)
    (finiteOneBodyHamiltonian car oneBodyTerms T +
      finiteTwoBodyHamiltonian car twoBodyTerms V) = 0
  have h1 := totalNumber_comm_finiteOneBodyHamiltonian car support oneBodyTerms T honeBody
  have h2 := totalNumber_comm_finiteTwoBodyHamiltonian car support twoBodyTerms V htwoBody
  dsimp [InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR.comm] at h1 h2 ⊢
  rw [mul_add, add_mul, add_sub_add_comm, h1, h2, add_zero]

end InfoGeometry.Nuclear.FermionicTwoBodyNumberConservation
