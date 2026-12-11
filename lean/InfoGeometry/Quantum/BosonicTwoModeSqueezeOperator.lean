/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Twistor.TwistorConstituentCCR
import InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR
set_option autoImplicit false

/-!
# Two-mode Bogoliubov transformations on the polynomial operator carrier

The generic RPA squeeze theorem is instantiated on the actual endomorphisms
of `MvPolynomial (Fin 2) ℂ`.  The `PhononRPA` fields are filled by proofs from
the coordinate/derivative operators, not supplied as assumptions.  This is
an algebraic Fock carrier: no bounded Hilbert-space implementer, normalized
vacuum vector, or thermal density operator is asserted.
-/

namespace InfoGeometry.Quantum.BosonicTwoModeSqueezeOperator

noncomputable section

open InfoGeometry.Twistor.TwistorConstituentCCR
open InfoGeometry.Physics.NuclearPhononRPA
open InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR

local notation "Op" => Operator (Fin 2)

/-- Concrete two-mode bosonic annihilation operator on `MvPolynomial (Fin 2) ℂ`. -/
def twoModeAnnihilation (i : Fin 2) : Op := partialOp i

/-- Concrete two-mode bosonic creation operator on `MvPolynomial (Fin 2) ℂ`. -/
def twoModeCreation (i : Fin 2) : Op := coordinate i

theorem twoModeAnnihilation_commute (i j : Fin 2) :
    twoModeAnnihilation i * twoModeAnnihilation j =
      twoModeAnnihilation j * twoModeAnnihilation i := by
  apply LinearMap.ext
  intro p
  simp [twoModeAnnihilation, partialOp, Module.End.mul_apply, partials_commute]

theorem twoModeCreation_commute (i j : Fin 2) :
    twoModeCreation i * twoModeCreation j =
      twoModeCreation j * twoModeCreation i :=
  coordinate_ZZ i j

theorem twoModeCCR (i j : Fin 2) :
    twoModeAnnihilation i * twoModeCreation j -
      twoModeCreation j * twoModeAnnihilation i =
        if i = j then (1 : Op) else 0 := by
  apply LinearMap.ext
  intro p
  by_cases hij : i = j
  · subst hij
    simp [twoModeAnnihilation, twoModeCreation, Module.End.mul_apply,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  · simp [twoModeAnnihilation, twoModeCreation, Module.End.mul_apply,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, hij, Ne.symm hij]

/-- The RPA commutator structure realized by actual polynomial
creation/annihilation endomorphisms. -/
def polynomialPhononRPA : PhononRPA (Fin 2) Op where
  Q := twoModeAnnihilation
  Qdag := twoModeCreation
  comm_Q_Q i j := by
    change twoModeAnnihilation i * twoModeAnnihilation j -
      twoModeAnnihilation j * twoModeAnnihilation i = 0
    rw [twoModeAnnihilation_commute]
    simp
  comm_Qdag_Qdag i j := by
    change twoModeCreation i * twoModeCreation j -
      twoModeCreation j * twoModeCreation i = 0
    rw [twoModeCreation_commute]
    simp
  comm_Q_Qdag i j := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using twoModeCCR i j

/-- The actual two-mode squeezed annihilator, acting on polynomial waves. -/
def polynomialSqueezedAnnihilator (u v : ℝ) (i j : Fin 2) : Op :=
  (u : ℝ) • twoModeAnnihilation i - (v : ℝ) • twoModeCreation j

/-- The actual paired creation-side operator on polynomial waves. -/
def polynomialSqueezedCreator (u v : ℝ) (i j : Fin 2) : Op :=
  (u : ℝ) • twoModeCreation i - (v : ℝ) • twoModeAnnihilation j

/-- The represented Bogoliubov CCR on the genuine polynomial endomorphism
carrier.  The proof reuses the general RPA calculation only after constructing
its CCR fields from the actual operators above. -/
theorem polynomial_bogoliubov_CCR (u v : ℝ) (i j : Fin 2)
    (hnorm : u ^ 2 - v ^ 2 = 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
      (polynomialSqueezedAnnihilator u v i j)
      (polynomialSqueezedCreator u v i j) = 1 := by
  change InfoGeometry.Physics.NuclearPhononRPA.comm
      (squeezedAnnihilator polynomialPhononRPA i j u v)
      (squeezedCreator polynomialPhononRPA i j u v) = 1
  exact squeezed_CCR polynomialPhononRPA i j u v hnorm

/-- Full two-mode CCR matrix after the Bogoliubov transformation: both
diagonal brackets retain unit strength and the two mixed brackets vanish.
All four relations are now stated for the concrete polynomial operators. -/
theorem polynomial_twoMode_bogoliubov_CCR (u v : ℝ) (i j : Fin 2)
    (hij : i ≠ j) (hnorm : u ^ 2 - v ^ 2 = 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
        (polynomialSqueezedAnnihilator u v i j)
        (polynomialSqueezedCreator u v i j) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (polynomialSqueezedAnnihilator u v j i)
        (polynomialSqueezedCreator u v j i) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (polynomialSqueezedAnnihilator u v i j)
        (polynomialSqueezedCreator u v j i) = 0 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (polynomialSqueezedAnnihilator u v j i)
        (polynomialSqueezedCreator u v i j) = 0 := by
  change
    InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedAnnihilator polynomialPhononRPA i j u v)
        (squeezedCreator polynomialPhononRPA i j u v) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedAnnihilator polynomialPhononRPA j i u v)
        (squeezedCreator polynomialPhononRPA j i u v) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedAnnihilator polynomialPhononRPA i j u v)
        (squeezedCreator polynomialPhononRPA j i u v) = 0 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedAnnihilator polynomialPhononRPA j i u v)
        (squeezedCreator polynomialPhononRPA i j u v) = 0
  exact twoMode_squeezed_CCR polynomialPhononRPA i j hij u v hnorm

/-- The actual polynomial operators preserve CCR for every real squeeze
rapidity, by the hyperbolic identity `cosh² r - sinh² r = 1`. -/
theorem polynomial_hyperbolic_bogoliubov_CCR (r : ℝ) (i j : Fin 2) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
      (polynomialSqueezedAnnihilator (Real.cosh r) (Real.sinh r) i j)
      (polynomialSqueezedCreator (Real.cosh r) (Real.sinh r) i j) = 1 := by
  apply polynomial_bogoliubov_CCR
  exact Real.cosh_sq_sub_sinh_sq r

/-- Positive temperature and frequency identify the thermal amplitude as the
rapidity's hyperbolic tangent and preserve the concrete polynomial CCR. -/
theorem thermal_parameters_give_polynomial_bogoliubov
    (beta omega : ℝ)
    (hbeta : 0 < beta) (homega : 0 < omega) (i j : Fin 2) :
    Real.tanh (thermalSqueezeRapidity beta omega) =
        thermalPairCreationAmplitude beta omega ∧
    InfoGeometry.Physics.NuclearPhononRPA.comm
      (polynomialSqueezedAnnihilator
        (Real.cosh (thermalSqueezeRapidity beta omega))
        (Real.sinh (thermalSqueezeRapidity beta omega)) i j)
      (polynomialSqueezedCreator
        (Real.cosh (thermalSqueezeRapidity beta omega))
        (Real.sinh (thermalSqueezeRapidity beta omega)) i j) = 1 := by
  exact ⟨tanh_thermalSqueezeRapidity beta omega hbeta homega,
    polynomial_hyperbolic_bogoliubov_CCR
      (thermalSqueezeRapidity beta omega) i j⟩

end

end InfoGeometry.Quantum.BosonicTwoModeSqueezeOperator
