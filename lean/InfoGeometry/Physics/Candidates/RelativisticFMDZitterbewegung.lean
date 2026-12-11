/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Two-sector mass-gap commutator contract for a Zitterbewegung mechanism

This finite model represents two energy sectors with independent positive
energy magnitudes `E₊` and `E₋`, and an operator that couples the sectors.
The ordinary commutator with the block-diagonal Hamiltonian maps the coupling
to the opposite oriented cross-sector generator, with coefficient `E₊ + E₋`;
a second commutator returns the original coupling with coefficient
`(E₊ + E₋)^2`.

This is an exact 2-by-2 algebraic mechanism, not a derivation of an observable
Zitterbewegung signal, a relativistic many-body Hamiltonian, or FMD dynamics.
In particular, independent sector energies are retained; equality of their
mass magnitudes is not assumed.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.RelativisticFMDZitterbewegung

local notation "Op" => Matrix (Fin 2) (Fin 2) ℝ

def comm (A B : Op) : Op := A * B - B * A

/-- Diagonal two-sector Hamiltonian with independent positive-energy
magnitudes. -/
def sectorHamiltonian (Eplus Eminus : ℝ) : Op :=
  !![Eplus, 0; 0, -Eminus]

/-- General real coupling between the two sectors. -/
def crossSectorCoupling (a b : ℝ) : Op :=
  !![0, a; b, 0]

/-- The oriented cross-sector generator produced by one Hamiltonian
commutator. -/
def crossSectorVelocity (a b : ℝ) : Op :=
  !![0, a; -b, 0]

/-- Energy gap between the positive and negative sectors. -/
def sectorGap (Eplus Eminus : ℝ) : ℝ := Eplus + Eminus

theorem hamiltonian_comm_crossSectorCoupling (Eplus Eminus a b : ℝ) :
    comm (sectorHamiltonian Eplus Eminus) (crossSectorCoupling a b) =
      sectorGap Eplus Eminus • crossSectorVelocity a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, sectorHamiltonian, crossSectorCoupling, crossSectorVelocity,
      sectorGap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem hamiltonian_comm_crossSectorVelocity (Eplus Eminus a b : ℝ) :
    comm (sectorHamiltonian Eplus Eminus) (crossSectorVelocity a b) =
      sectorGap Eplus Eminus • crossSectorCoupling a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, sectorHamiltonian, crossSectorCoupling, crossSectorVelocity,
      sectorGap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The double commutator is a genuine oscillation identity: it returns the
original inter-sector operator, scaled by the squared total energy gap. -/
theorem hamiltonian_double_comm_crossSector (Eplus Eminus a b : ℝ) :
    comm (sectorHamiltonian Eplus Eminus)
        (comm (sectorHamiltonian Eplus Eminus) (crossSectorCoupling a b)) =
      sectorGap Eplus Eminus ^ 2 • crossSectorCoupling a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, sectorHamiltonian, crossSectorCoupling, crossSectorVelocity,
      sectorGap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Positive energy magnitudes in both sectors force a strictly positive gap,
without requiring that the two magnitudes coincide. -/
theorem sectorGap_pos {Eplus Eminus : ℝ} (hplus : 0 < Eplus)
    (hminus : 0 < Eminus) :
    0 < sectorGap Eplus Eminus := by
  exact add_pos hplus hminus

/-- The first commutator vanishes exactly when the mass gap or the coupling
vanishes. This statement keeps the two sector energies independent. -/
theorem hamiltonian_comm_crossSectorCoupling_eq_zero_iff
    (Eplus Eminus a b : ℝ) :
    comm (sectorHamiltonian Eplus Eminus) (crossSectorCoupling a b) = 0 ↔
      sectorGap Eplus Eminus = 0 ∨ (a = 0 ∧ b = 0) := by
  rw [hamiltonian_comm_crossSectorCoupling]
  constructor
  · intro h
    by_cases hgap : sectorGap Eplus Eminus = 0
    · exact Or.inl hgap
    · right
      have hmul := congrArg (fun M : Op => M 0 1) h
      have hmul' := congrArg (fun M : Op => M 1 0) h
      simp [crossSectorVelocity, Matrix.smul_apply] at hmul hmul'
      exact ⟨hmul.resolve_left hgap, hmul'.resolve_left hgap⟩
  · rintro (hgap | ⟨ha, hb⟩)
    · simp [hgap]
    · simp [crossSectorVelocity, ha, hb]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl

/-- Independent positive sector-energy magnitudes generate a nonzero
cross-sector commutator whenever the coupling is nonzero. No equality relation
between the two sector magnitudes is imposed. -/
theorem independent_sector_energies_generate_crossSector
    {Eplus Eminus a b : ℝ} (hplus : 0 < Eplus) (hminus : 0 < Eminus)
    (hcouple : a ≠ 0 ∨ b ≠ 0) :
    comm (sectorHamiltonian Eplus Eminus) (crossSectorCoupling a b) ≠ 0 := by
  rw [hamiltonian_comm_crossSectorCoupling]
  have hgap : sectorGap Eplus Eminus ≠ 0 := (sectorGap_pos hplus hminus).ne'
  intro hzero
  have hupper := congrArg (fun M : Op => M 0 1) hzero
  have hlower := congrArg (fun M : Op => M 1 0) hzero
  simp [crossSectorVelocity, Matrix.smul_apply] at hupper hlower
  rcases hcouple with ha | hb
  · exact ha (hupper.resolve_left hgap)
  · exact hb (hlower.resolve_left hgap)

/-- The cross-sector operators have zero diagonal corners; the interaction
never becomes an in-sector observable in this finite model. -/
theorem crossSectorCoupling_diagonal_zero (a b : ℝ) :
    crossSectorCoupling a b 0 0 = 0 ∧ crossSectorCoupling a b 1 1 = 0 := by
  simp [crossSectorCoupling]

/-- Explicit `2 × 2` real matrix non-commutativity witness on `Op`. -/
theorem sectorHamiltonian_crossSectorCoupling_noncomm :
    sectorHamiltonian 1 2 * crossSectorCoupling 1 0 ≠
      crossSectorCoupling 1 0 * sectorHamiltonian 1 2 := by
  intro h
  exact independent_sector_energies_generate_crossSector
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (Or.inl one_ne_zero) (sub_eq_zero.mpr h)

end InfoGeometry.Physics.RelativisticFMDZitterbewegung
