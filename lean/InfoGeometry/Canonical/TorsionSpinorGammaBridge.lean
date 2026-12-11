/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Complex.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic
import InfoGeometry.Clifford.DiracPauliGamma
import InfoGeometry.Canonical.TorsionSpinorEinsteinFinite
import InfoGeometry.Canonical.DiracTripleReality

/-!
# Gamma spinor source with three active lower indices

The public `gammaSpinorSource : DiracSpinor → SpinorSourcePacket` and the
existing `gammaSpinorTorsion_antisymm` theorem are preserved.  The old
two-index bivector source ignored its first index; this definition uses the
normalized alternating gamma triple in all three slots.

Reality and variance are explicit.  Raw grade three is Dirac anti-adjoint,
so taking its real part without a phase gives zero.  The source uses
`Re(bar psi * i gamma_[a gamma_b gamma_c] * psi)`, with lower gamma indices
in the existing `(+---)` convention.  The source is nonzero and fully
alternating.  No continuum variational identity is claimed.
-/

noncomputable section

namespace InfoGeometry.Canonical.TorsionSpinorGammaBridge

open InfoGeometry.Clifford.DiracPauliGamma
open TorsionSpinorEinsteinFinite
open InfoGeometry.Canonical.DiracTripleReality

abbrev Idx : Type := Fin 4

/-- Real readout of a complex scalar, using the real part. -/
def realPartReadout (z : ℂ) : ℝ := z.re

theorem lorentzGenerator_swap (mu nu : Idx) :
    lorentzGenerator nu mu = -lorentzGenerator mu nu := by
  ext i j
  simp [lorentzGenerator, sub_eq_add_neg, Matrix.neg_apply]
  ring

theorem bivectorBilinear_antisymm (psi : DiracSpinor) (mu nu : Idx) :
    bivectorBilinear nu mu psi = -bivectorBilinear mu nu psi := by
  unfold bivectorBilinear spinorExpectation
  rw [lorentzGenerator_swap]
  have hleft :
      gamma0 * -lorentzGenerator mu nu = -(gamma0 * lorentzGenerator mu nu) := by
    simp
  rw [hleft]
  have hmulVec :
      Matrix.mulVec (-(gamma0 * lorentzGenerator mu nu)) psi
        = -Matrix.mulVec (gamma0 * lorentzGenerator mu nu) psi := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [hmulVec]
  simp_rw [Pi.neg_apply]
  simp_rw [mul_neg]
  rw [← Finset.sum_neg_distrib]

/-- All three free gamma indices are lowered with the owner metric. -/
def loweredGammaTrivector (a b c : Idx) : DiracMatrix :=
  (eta a a * eta b b * eta c c) • gammaTrivector a b c

/-- Same public source API, with an actual alternating three-index current.
The minus sign is `Re(i*z) = -Im(z)`; the three real metric entries lower
the three free upper-gamma indices. -/
def gammaSpinorSource (psi : DiracSpinor) : SpinorSourcePacket where
  S := fun a b c =>
    -((eta a a).re * (eta b b).re * (eta c c).re) *
      imaginarySpinCurrent psi a b c
  antisymm := by
    intro a b c
    rw [imaginarySpinCurrent_swap23 psi a b c]
    ring

/-- The source is exactly the phase-normalized lower-gamma expectation,
not an unphased real part that vanishes identically. -/
theorem gammaSpinorSource_eq_phase_triple (psi : DiracSpinor) (a b c : Idx) :
    (gammaSpinorSource psi).S a b c =
      realPartReadout (spinorExpectation
        (gamma0 * (Complex.I • loweredGammaTrivector a b c)) psi) := by
  change -((eta a a).re * (eta b b).re * (eta c c).re) *
      imaginarySpinCurrent psi a b c =
    (spinorExpectation
      (gamma0 * (Complex.I • loweredGammaTrivector a b c)) psi).re
  unfold loweredGammaTrivector
  rw [Matrix.mul_smul, spinorExpectation_smul,
    Matrix.mul_smul, spinorExpectation_smul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [eta, imaginarySpinCurrent, rawTripleBilinear, Complex.mul_re,
      Complex.mul_im]

theorem gammaSpinorSource_swap12 (psi : DiracSpinor) (a b c : Idx) :
    (gammaSpinorSource psi).S b a c = -(gammaSpinorSource psi).S a b c := by
  change -((eta b b).re * (eta a a).re * (eta c c).re) *
      imaginarySpinCurrent psi b a c =
    -(-((eta a a).re * (eta b b).re * (eta c c).re) *
      imaginarySpinCurrent psi a b c)
  rw [imaginarySpinCurrent_swap12 psi a b c]
  ring

theorem gammaSpinorSource_swap13 (psi : DiracSpinor) (a b c : Idx) :
    (gammaSpinorSource psi).S c b a = -(gammaSpinorSource psi).S a b c := by
  change -((eta c c).re * (eta b b).re * (eta a a).re) *
      imaginarySpinCurrent psi c b a =
    -(-((eta a a).re * (eta b b).re * (eta c c).re) *
      imaginarySpinCurrent psi a b c)
  rw [imaginarySpinCurrent_swap13 psi a b c]
  ring

theorem gammaSpinorSource_nonzero_witness :
    (gammaSpinorSource tripleWitness).S 0 1 2 = 1 := by
  change -((eta 0 0).re * (eta 1 1).re * (eta 2 2).re) *
    imaginarySpinCurrent tripleWitness 0 1 2 = 1
  rw [imaginarySpinCurrent_witness]
  norm_num [eta]

theorem gammaSpinorSource_first_index_changes :
    (gammaSpinorSource tripleWitness).S 0 1 2 ≠
      (gammaSpinorSource tripleWitness).S 1 1 2 := by
  rw [gammaSpinorSource_nonzero_witness]
  change (1 : ℝ) ≠ -((eta 1 1).re * (eta 1 1).re * (eta 2 2).re) *
    imaginarySpinCurrent tripleWitness 1 1 2
  rw [imaginarySpinCurrent_repeat12]
  norm_num

/-- Existing consumer theorem, with its type and proof preserved. -/
theorem gammaSpinorTorsion_antisymm
    (κ β : ℝ) (psi : DiracSpinor) (lam mu nu : Idx) :
    spinorTorsion κ β (gammaSpinorSource psi).S lam mu nu
      = -spinorTorsion κ β (gammaSpinorSource psi).S lam nu mu := by
  exact spinorTorsion_antisymm κ β (gammaSpinorSource psi) lam mu nu

end InfoGeometry.Canonical.TorsionSpinorGammaBridge
