/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic

/-!
# Formal series and finite character probes

The power-series model of the one-variable Iwasawa algebra depends on a
choice of topological generator of the procyclic group. The finite character
identity is the algebraic orthogonality underlying Fourier analysis.
-/

namespace InfoGeometry.NumberTheory.IwasawaCharacters

noncomputable section

abbrev Series (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

/-- The formal variable corresponding to a chosen generator minus one. -/
def generator (p : ℕ) [Fact p.Prime] : Series p := 1 + PowerSeries.X

theorem generator_constant (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (generator p) = 1 := by
  simp [generator]

theorem generator_unit (p : ℕ) [Fact p.Prime] : IsUnit (generator p) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [generator_constant]
  exact isUnit_one

/-- Finite Fourier probing distinguishes additive characters by cancellation. -/
theorem character_orthogonality {G R : Type*} [AddCommGroup G] [Fintype G]
    [CommRing R] [IsDomain R] [DecidableEq (AddChar G R)]
    (ψ χ : AddChar G R) :
    (∑ x, (ψ - χ) x) = if ψ = χ then (Fintype.card G : R) else 0 := by
  rw [AddChar.sum_eq_ite]
  simp only [sub_eq_zero]

end

end InfoGeometry.NumberTheory.IwasawaCharacters
