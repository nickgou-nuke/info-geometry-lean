import InfoGeometry.Arithmetic.PrimeSuperalgebraReadback
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.PrimeMertensDefectBoundary
import InfoGeometry.Meta.SocketTarget

/-!
# InfoGeometry.Canonical.PrimeSUSYVacuum

SUSY vacuum readout capstone for the prime Lee--Yang architecture.

This module keeps the finite arithmetic facts separate from the analytic
spectral laws:

* finite Mobius parity is owned by
  `InfoGeometry.Arithmetic.PrimeSuperalgebraReadback`;
* analytic and spectral interpretations must be imported from their concrete
  owner files.

Scope: this capstone proves the finite arithmetic SUSY Witten-index
cancellation and empty-register dichotomy from `PrimeSuperalgebraReadback`,
while spectral determinant identities remain in dedicated analytic owners.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeSUSYVacuum

open InfoGeometry.Arithmetic.PrimeSuperalgebraReadback
open InfoGeometry.Canonical.PrimeMertensDefectBoundary

/-! ## Finite arithmetic parity readback -/

/-- Finite fermion parity readout from the arithmetic prime-superalgebra layer. -/
abbrev finiteFermionParity
    (P : FermionicPrimeRegister)
    (psi : FermionicPrimeState P) : ℤ :=
  fermionParity P psi

/-- Mobius equals finite fermion parity on represented square-free prime-bit states. -/
theorem finite_mobius_eq_fermionParity
    (P : FermionicPrimeRegister)
    (psi : FermionicPrimeState P) :
    ArithmeticFunction.moebius (representedSquarefreeNat P psi) =
      finiteFermionParity P psi := by
  exact mobius_eq_fermionParity P psi

/-- Finite Witten-index cancellation over a nonempty prime register. -/
theorem finite_wittenIndex_cancel
    (P : FermionicPrimeRegister)
    (hP : P.primes.Nonempty) :
    (∑ S ∈ P.primes.powerset, (-1 : ℤ) ^ S.card) = 0 :=
  finiteBooleanWittenIndex_cancel P hP

/-- Finite Witten-index sum over all fermionic prime subsets. -/
def finiteWittenIndexSum (P : FermionicPrimeRegister) : ℤ :=
  ∑ S ∈ P.primes.powerset, (-1 : ℤ) ^ S.card

/-- Lemma 1: the finite Witten-index sum is exactly the powerset parity sum. -/
theorem finiteWittenIndexSum_eq_powerset_sum
    (P : FermionicPrimeRegister) :
    finiteWittenIndexSum P =
      ∑ S ∈ P.primes.powerset, (-1 : ℤ) ^ S.card := by
  rfl

/-- Lemma 2: a nonempty finite fermion register has a cancelling parity powerset sum. -/
theorem powerset_parity_sum_cancel_of_nonempty
    (P : FermionicPrimeRegister)
    (hP : P.primes.Nonempty) :
    (∑ S ∈ P.primes.powerset, (-1 : ℤ) ^ S.card) = 0 := by
  exact finiteBooleanWittenIndex_cancel P hP

/-- Lemma 3: therefore the named finite Witten-index sum vanishes. -/
theorem finiteWittenIndexSum_cancel_of_nonempty
    (P : FermionicPrimeRegister)
    (hP : P.primes.Nonempty) :
    finiteWittenIndexSum P = 0 := by
  rw [finiteWittenIndexSum_eq_powerset_sum]
  exact powerset_parity_sum_cancel_of_nonempty P hP

/-- Theorem: finite SUSY vacuum cancellation is a theorem of finite fermion parity. -/
theorem finiteSUSYVacuum_wittenIndexCancellation
    (P : FermionicPrimeRegister)
    (hP : P.primes.Nonempty) :
    finiteWittenIndexSum P = 0 ∧
      (∑ S ∈ P.primes.powerset, (-1 : ℤ) ^ S.card) = 0 := by
  exact ⟨finiteWittenIndexSum_cancel_of_nonempty P hP,
    powerset_parity_sum_cancel_of_nonempty P hP⟩

/-- For an empty prime register (unique Fock vacuum), the finite Witten-index sum
is strictly `1`. -/
theorem finiteWittenIndexSum_empty
    (P : FermionicPrimeRegister) (hempty : P.primes = ∅) :
    finiteWittenIndexSum P = 1 := by
  unfold finiteWittenIndexSum
  rw [hempty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- Complete dichotomy: the finite Witten-index sum vanishes if and only if the
fermionic prime register is nonempty. -/
theorem finiteWittenIndexSum_eq_zero_iff_nonempty (P : FermionicPrimeRegister) :
    finiteWittenIndexSum P = 0 ↔ P.primes.Nonempty := by
  constructor
  · intro hz
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h1 := finiteWittenIndexSum_empty P hne
    omega
  · exact finiteWittenIndexSum_cancel_of_nonempty P

end InfoGeometry.Canonical.PrimeSUSYVacuum
