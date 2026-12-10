/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-! # Finite real matrix state-orbit and centered tangent interface

This owner connects the finite real Gibbs orbit to a centered Jordan
perturbation.  It proves spectral-moment invariance on orthogonal conjugacy
orbits.  For tangent orthogonality, it records the necessary commutation
hypothesis and gives a concrete counterexample when that hypothesis is
removed.  This is finite-dimensional matrix algebra; it is not a formalization
of Araki relative entropy or Naudts' von Neumann algebra exponential arcs.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealStateOrbitExponentialTangents

open SouriauHilbertSchmidtOnsager
open InfoGeometry.Physics
open RealMatrixGibbs
open RealDensityRadialFlow
open RealMatrixGibbsOrbit
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section Core
variable {n : ℕ}
local notation "Mat" => MatrixSpace n
local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-- A state power paired with a simultaneously transported observable has the
same trace on the orthogonal conjugacy orbit. -/
theorem trace_pow_mul_unitary_conjugate (U : unitary Mat) (ρ A : Mat) (k : ℕ) :
    Matrix.trace (((U : Mat) * ρ * star (U : Mat)) ^ k *
      ((U : Mat) * A * star (U : Mat))) = Matrix.trace (ρ ^ k * A) := by
  let φ := Unitary.conjStarAlgAut ℝ Mat U
  have hpow : ((U : Mat) * ρ * star (U : Mat)) ^ k = φ (ρ ^ k) := by
    simpa only [φ, Unitary.conjStarAlgAut_apply] using
      (map_pow (Unitary.conjStarAlgAut ℝ Mat U) ρ k).symm
  have hA : (U : Mat) * A * star (U : Mat) = φ A := by
    rfl
  have hprod :
      ((U : Mat) * ρ * star (U : Mat)) ^ k *
          ((U : Mat) * A * star (U : Mat)) = φ (ρ ^ k * A) := by
    rw [hpow, hA, ← map_mul]
  rw [hprod]
  exact InfoGeometry.Thermodynamics.FiniteEntropyLeaves.trace_conjugate
    (U : Mat) (star (U : Mat)) (ρ ^ k * A) (by simp)

/-- The centered Jordan direction based at a trace-one real matrix. -/
def centeredJordanDirection (ρ H : Mat) : Mat :=
  (1 / 2 : ℝ) •
    ((H - Matrix.trace (ρ * H) • (1 : Mat)) * ρ +
      ρ * (H - Matrix.trace (ρ * H) • (1 : Mat)))

/-- The centered Jordan direction is orthogonal to the orbit commutator when
the perturbation commutes with the state.  Without that condition the claim
is false; see `centeredJordanDirection_not_always_orthogonal` below. -/
theorem centeredJordanDirection_orthogonal_of_commute
    (K ρ H : Mat) (hHρ : Commute H ρ) :
    Matrix.trace (commutatorActionNative K ρ *
      centeredJordanDirection ρ H) = 0 := by
  have hcomm : Commute ρ (centeredJordanDirection ρ H) := by
    unfold centeredJordanDirection
    have hρH : Commute ρ H := hHρ.symm
    have hscalar : Commute ρ (Matrix.trace (ρ * H) • (1 : Mat)) := by
      exact (Commute.one_right ρ).smul_right (Matrix.trace (ρ * H))
    have hcenter : Commute ρ (H - Matrix.trace (ρ * H) • (1 : Mat)) :=
      hρH.sub_right hscalar
    have hleft := hcenter.mul_right (Commute.refl ρ)
    have hright := ((Commute.refl ρ).mul_left hcenter.symm).symm
    have hsum : Commute ρ
        ((H - Matrix.trace (ρ * H) • (1 : Mat)) * ρ +
          ρ * (H - Matrix.trace (ρ * H) • (1 : Mat))) := hleft.add_right hright
    exact hsum.smul_right _
  have htrace : Matrix.trace (commutatorActionNative K ρ *
      centeredJordanDirection ρ H) = 0 := by
    dsimp [commutatorActionNative, leftActionNative, rightActionNative]
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have hcyc : Matrix.trace (K * ρ * centeredJordanDirection ρ H) =
        Matrix.trace (ρ * centeredJordanDirection ρ H * K) := by
      calc
        Matrix.trace (K * ρ * centeredJordanDirection ρ H) =
            Matrix.trace (K * (ρ * centeredJordanDirection ρ H)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((ρ * centeredJordanDirection ρ H) * K) :=
              Matrix.trace_mul_comm K _
        _ = Matrix.trace (ρ * centeredJordanDirection ρ H * K) := rfl
    rw [hcyc]
    have hcycle' : Matrix.trace (ρ * centeredJordanDirection ρ H * K) =
        Matrix.trace (ρ * K * centeredJordanDirection ρ H) := by
      calc
        Matrix.trace (ρ * centeredJordanDirection ρ H * K) =
            Matrix.trace (centeredJordanDirection ρ H * ρ * K) := by rw [hcomm.eq]
        _ = Matrix.trace ((ρ * K) * centeredJordanDirection ρ H) := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (ρ * K * centeredJordanDirection ρ H) := rfl
    exact sub_eq_zero.mpr hcycle'
  exact htrace

/-- An exact 2x2 counterexample: the unrestricted centered Jordan direction
need not be orthogonal to an orbit tangent.  Thus an orthogonality theorem
requires a specified metric and a compatibility condition on H and ρ. -/
theorem centeredJordanDirection_not_always_orthogonal :
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 0; 0, (1 / 4 : ℝ)]
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    Matrix.trace (commutatorActionNative K ρ * centeredJordanDirection ρ H) =
      (1 / 2 : ℝ) := by
  norm_num [commutatorActionNative, leftActionNative, rightActionNative,
    centeredJordanDirection, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

end Core

theorem mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by
    norm_num [Matrix.ext_iff, Matrix.mul_apply]⟩

end InfoGeometry.Thermo.RealStateOrbitExponentialTangents

end
