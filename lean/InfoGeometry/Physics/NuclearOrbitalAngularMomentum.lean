/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearPhononRPAAlgebra
import Mathlib.Tactic

/-!
# Orbital rotations from the oscillator operator algebra

This owner derives the Cartesian orbital rotation generators from the existing
quasiboson creation/annihilation operators.  It does not define transition
tables for the angular momentum matrices.  The theorem is conditional on the
CCR fields of `PhononRPA`; the separate finite-matrix CCR obstruction in
`NuclearPhononRPAAlgebra` remains in force.

The real operators below are the anti-symmetric bilinears
`a†_y a_z - a†_z a_y`, cyclically.  Multiplication by `-i` gives the
Hermitian quantum-mechanical orbital angular momenta and their standard
`[Lx,Ly] = i Lz` convention.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.NuclearOrbitalAngularMomentum

open InfoGeometry.Physics.NuclearPhononRPA

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The associative commutator convention shared with the RPA operator owner. -/
abbrev opComm (x y : A) : A := InfoGeometry.Physics.NuclearPhononRPA.comm x y

/-- The number-conserving oscillator bilinear `a†ᵢ aⱼ`. -/
def oscillatorBilinear {ι : Type*} [DecidableEq ι]
    (rpa : PhononRPA ι A) (i j : ι) : A := rpa.Qdag i * rpa.Q j

/-- Associative expansion of a commutator of two products. -/
theorem opComm_mul_mul (a b c d : A) :
    opComm (a * b) (c * d) =
      a * opComm b c * d + opComm a c * b * d +
      c * a * opComm b d + c * opComm a d * b := by
  dsimp [opComm, InfoGeometry.Physics.NuclearPhononRPA.comm]
  noncomm_ring

namespace PhononRPA

variable {ι : Type*} [DecidableEq ι]
variable (rpa : PhononRPA ι A)

/-- The oscillator bilinears represent the general linear Lie algebra:
`[a†ᵢ aⱼ, a†ₖ aₗ] = δⱼₖ a†ᵢ aₗ - δₗᵢ a†ₖ aⱼ`.
This follows directly from the owner CCR and requires no commuting/diagonal
surrogate for the operators. -/
theorem comm_oscillatorBilinear (i j k l : ι) :
    opComm (oscillatorBilinear rpa i j) (oscillatorBilinear rpa k l) =
      (if j = k then oscillatorBilinear rpa i l else 0) -
      (if l = i then oscillatorBilinear rpa k j else 0) := by
  have hBC : opComm (rpa.Q j) (rpa.Qdag k) = (if j = k then (1 : A) else 0) :=
    rpa.comm_Q_Qdag j k
  have hAC : opComm (rpa.Qdag i) (rpa.Qdag k) = 0 := rpa.comm_Qdag_Qdag i k
  have hBD : opComm (rpa.Q j) (rpa.Q l) = 0 := rpa.comm_Q_Q j l
  have hAD : opComm (rpa.Qdag i) (rpa.Q l) =
      -(if l = i then (1 : A) else 0) := by
    have hrev : opComm (rpa.Qdag i) (rpa.Q l) =
        -opComm (rpa.Q l) (rpa.Qdag i) := by
      dsimp [opComm, InfoGeometry.Physics.NuclearPhononRPA.comm]
      abel
    calc
      opComm (rpa.Qdag i) (rpa.Q l) =
          -opComm (rpa.Q l) (rpa.Qdag i) := hrev
      _ = -(if l = i then (1 : A) else 0) := by
        change -InfoGeometry.Physics.NuclearPhononRPA.comm
          (rpa.Q l) (rpa.Qdag i) = _
        rw [rpa.comm_Q_Qdag l i]
  change opComm (rpa.Qdag i * rpa.Q j) (rpa.Qdag k * rpa.Q l) =
    (if j = k then rpa.Qdag i * rpa.Q l else 0) -
    (if l = i then rpa.Qdag k * rpa.Q j else 0)
  rw [opComm_mul_mul, hBC, hAC, hBD, hAD]
  by_cases hjk : j = k <;> by_cases hli : l = i <;>
    simp [hjk, hli, oscillatorBilinear] <;> noncomm_ring

end PhononRPA

variable (rpa : PhononRPA (Fin 3) A)

/-- The real `x`-axis infinitesimal rotation, derived from oscillator bilinears. -/
def orbitalKx : A := oscillatorBilinear rpa 1 2 - oscillatorBilinear rpa 2 1

/-- The real `y`-axis infinitesimal rotation, derived from oscillator bilinears. -/
def orbitalKy : A := oscillatorBilinear rpa 2 0 - oscillatorBilinear rpa 0 2

/-- The real `z`-axis infinitesimal rotation, derived from oscillator bilinears. -/
def orbitalKz : A := oscillatorBilinear rpa 0 1 - oscillatorBilinear rpa 1 0

theorem orbitalKx_comm_orbitalKy : opComm (orbitalKx rpa) (orbitalKy rpa) =
    -orbitalKz rpa := by
  calc
    opComm (orbitalKx rpa) (orbitalKy rpa) =
        opComm (oscillatorBilinear rpa 1 2) (oscillatorBilinear rpa 2 0) -
        opComm (oscillatorBilinear rpa 1 2) (oscillatorBilinear rpa 0 2) -
        opComm (oscillatorBilinear rpa 2 1) (oscillatorBilinear rpa 2 0) +
        opComm (oscillatorBilinear rpa 2 1) (oscillatorBilinear rpa 0 2) := by
          dsimp [orbitalKx, orbitalKy, opComm,
            InfoGeometry.Physics.NuclearPhononRPA.comm]
          noncomm_ring
    _ = -orbitalKz rpa := by
      rw [PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear,
        PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear]
      simp [orbitalKz, oscillatorBilinear]
      noncomm_ring

theorem orbitalKy_comm_orbitalKz : opComm (orbitalKy rpa) (orbitalKz rpa) =
    -orbitalKx rpa := by
  calc
    opComm (orbitalKy rpa) (orbitalKz rpa) =
        opComm (oscillatorBilinear rpa 2 0) (oscillatorBilinear rpa 0 1) -
        opComm (oscillatorBilinear rpa 2 0) (oscillatorBilinear rpa 1 0) -
        opComm (oscillatorBilinear rpa 0 2) (oscillatorBilinear rpa 0 1) +
        opComm (oscillatorBilinear rpa 0 2) (oscillatorBilinear rpa 1 0) := by
          dsimp [orbitalKy, orbitalKz, opComm,
            InfoGeometry.Physics.NuclearPhononRPA.comm]
          noncomm_ring
    _ = -orbitalKx rpa := by
      rw [PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear,
        PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear]
      simp [orbitalKx, oscillatorBilinear]
      noncomm_ring

theorem orbitalKz_comm_orbitalKx : opComm (orbitalKz rpa) (orbitalKx rpa) =
    -orbitalKy rpa := by
  calc
    opComm (orbitalKz rpa) (orbitalKx rpa) =
        opComm (oscillatorBilinear rpa 0 1) (oscillatorBilinear rpa 1 2) -
        opComm (oscillatorBilinear rpa 0 1) (oscillatorBilinear rpa 2 1) -
        opComm (oscillatorBilinear rpa 1 0) (oscillatorBilinear rpa 1 2) +
        opComm (oscillatorBilinear rpa 1 0) (oscillatorBilinear rpa 2 1) := by
          dsimp [orbitalKz, orbitalKx, opComm,
            InfoGeometry.Physics.NuclearPhononRPA.comm]
          noncomm_ring
    _ = -orbitalKy rpa := by
      rw [PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear,
        PhononRPA.comm_oscillatorBilinear, PhononRPA.comm_oscillatorBilinear]
      simp [orbitalKy, oscillatorBilinear]
      noncomm_ring

section PhysicalComplexGenerators

variable [Algebra ℂ A]

/-- Complex scalar multiplication on commutators is bilinear over the center. -/
theorem opComm_smul_smul (c d : ℂ) (x y : A) :
    opComm (c • x) (d • y) = (c * d) • opComm x y := by
  dsimp [opComm, InfoGeometry.Physics.NuclearPhononRPA.comm]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_sub]
  rw [mul_comm d c]

/-- Hermitian quantum-mechanical orbital angular momentum about `x`, obtained
by multiplying the oscillator `so(3)` generator by `-i`. -/
def orbitalLx : A := (-Complex.I) • orbitalKx rpa

/-- Hermitian quantum-mechanical orbital angular momentum about `y`. -/
def orbitalLy : A := (-Complex.I) • orbitalKy rpa

/-- Hermitian quantum-mechanical orbital angular momentum about `z`. -/
def orbitalLz : A := (-Complex.I) • orbitalKz rpa

theorem orbitalLx_comm_orbitalLy : opComm (orbitalLx rpa) (orbitalLy rpa) =
    Complex.I • orbitalLz rpa := by
  calc
    opComm (orbitalLx rpa) (orbitalLy rpa) =
        ((-Complex.I) * (-Complex.I)) • opComm (orbitalKx rpa) (orbitalKy rpa) :=
          opComm_smul_smul (-Complex.I) (-Complex.I) _ _
    _ = Complex.I • orbitalLz rpa := by
      rw [orbitalKx_comm_orbitalKy]
      change ((-Complex.I) * (-Complex.I)) • (-orbitalKz rpa) =
        Complex.I • ((-Complex.I) • orbitalKz rpa)
      simp only [Complex.I_sq, smul_neg, smul_smul]
      module

theorem orbitalLy_comm_orbitalLz : opComm (orbitalLy rpa) (orbitalLz rpa) =
    Complex.I • orbitalLx rpa := by
  calc
    opComm (orbitalLy rpa) (orbitalLz rpa) =
        ((-Complex.I) * (-Complex.I)) • opComm (orbitalKy rpa) (orbitalKz rpa) :=
          opComm_smul_smul (-Complex.I) (-Complex.I) _ _
    _ = Complex.I • orbitalLx rpa := by
      rw [orbitalKy_comm_orbitalKz]
      change ((-Complex.I) * (-Complex.I)) • (-orbitalKx rpa) =
        Complex.I • ((-Complex.I) • orbitalKx rpa)
      simp only [Complex.I_sq, smul_neg, smul_smul]
      module

theorem orbitalLz_comm_orbitalLx : opComm (orbitalLz rpa) (orbitalLx rpa) =
    Complex.I • orbitalLy rpa := by
  calc
    opComm (orbitalLz rpa) (orbitalLx rpa) =
        ((-Complex.I) * (-Complex.I)) • opComm (orbitalKz rpa) (orbitalKx rpa) :=
          opComm_smul_smul (-Complex.I) (-Complex.I) _ _
    _ = Complex.I • orbitalLy rpa := by
      rw [orbitalKz_comm_orbitalKx]
      change ((-Complex.I) * (-Complex.I)) • (-orbitalKy rpa) =
        Complex.I • ((-Complex.I) • orbitalKy rpa)
      simp only [Complex.I_sq, smul_neg, smul_smul]
      module

end PhysicalComplexGenerators

end InfoGeometry.Physics.NuclearOrbitalAngularMomentum

end noncomputable section
