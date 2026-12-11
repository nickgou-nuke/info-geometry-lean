/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.AlbertCayleyDickson
set_option autoImplicit false

/-!
# A concrete noncommutative obstruction for the operator Zorn carrier

The witness is specialized to the repository's multiplication, whose vector
cross term is skew-symmetrized.  It therefore proves the actual repeated
associator defect, rather than importing a naive-cross formula.
-/

namespace InfoGeometry.Canonical.OpZornNoncommAlternativityWitness

open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion

private def e12 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
private def e21 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- Matrix units do not commute, with a nonzero doubled commutator. -/
theorem doubled_matrix_unit_commutator_ne_zero :
    (2 : Matrix (Fin 2) (Fin 2) ℤ) * (e12 * e21 - e21 * e12) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  change (2 : ℤ) = 0 at h00
  norm_num at h00

/-- The native operator Zorn algebra over `M₂(ℤ)` fails left alternativity
for this explicit pair: `(X * X) * Z ≠ X * (X * Z)`. -/
theorem opZornMatrix_not_left_alternative :
    ∃ X Z : OpZornMatrix (Matrix (Fin 2) (Fin 2) ℤ),
      opAssociator X X Z ≠ 0 := by
  let X : OpZornMatrix (Matrix (Fin 2) (Fin 2) ℤ) := ⟨0, ⟨e12, e21, 0⟩, 0, 0⟩
  let Z : OpZornMatrix (Matrix (Fin 2) (Fin 2) ℤ) := ⟨0, ⟨0, 0, 1⟩, 0, 0⟩
  refine ⟨X, Z, ?_⟩
  intro h
  have hcorner := congrArg OpZornMatrix.a h
  rw [opAssociator_repeated_a_corner] at hcorner
  exact doubled_matrix_unit_commutator_ne_zero (by
    ext i j
    exact congrFun (congrFun hcorner i) j)

end InfoGeometry.Canonical.OpZornNoncommAlternativityWitness
