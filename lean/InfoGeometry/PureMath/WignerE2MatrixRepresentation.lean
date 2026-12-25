/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.NarainSpacetimeDrazin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The contracted `e(2)` bracket in its null-stabilizer matrix carrier

The source module defines the Inönü–Wigner special-fiber bracket on `Fin 3 → ℝ`
and a separate matrix basis for the `e(2)` stabilizer of a fixed null vector in
`ℝ^(3,1)`. This file supplies the missing finite-carrier map: it is an injective
Lie-algebra homomorphism from the special-fiber bracket into the 4×4 matrix
commutator algebra.

The theorem is about Lie algebras and explicit finite matrices. It does not
identify the matrix translations with a Drazin radical or construct a group
representation/contraction.
-/

namespace InfoGeometry.PureMath.WignerE2MatrixRepresentation

open InfoGeometry.PureMath.NarainSpacetimeDrazin
open scoped Matrix

/-- The coordinate-linear realization of the ordered `(R,T₁,T₂)` basis in
the explicit four-dimensional null-stabilizer matrices. -/
def toNullStabilizerMatrix (x : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  x 0 • e2RotZ + x 1 • e2Shear1 + x 2 • e2Shear2

/-- The Minkowski metric `diag(-1,1,1,1)` used by the null-stabilizer model. -/
def wignerMinkowskiEta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Additivity of the coordinate realization. -/
theorem toNullStabilizerMatrix_add (x y : Fin 3 → ℝ) :
    toNullStabilizerMatrix (x + y) =
      toNullStabilizerMatrix x + toNullStabilizerMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toNullStabilizerMatrix, e2RotZ, e2Shear1, e2Shear2] <;> ring

/-- Real homogeneity of the coordinate realization. -/
theorem toNullStabilizerMatrix_smul (c : ℝ) (x : Fin 3 → ℝ) :
    toNullStabilizerMatrix (c • x) = c • toNullStabilizerMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toNullStabilizerMatrix, Pi.smul_apply, e2RotZ, e2Shear1, e2Shear2] <;> ring

/-- The linear map underlying the concrete matrix realization. -/
def toNullStabilizerLinearMap :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := toNullStabilizerMatrix
  map_add' := toNullStabilizerMatrix_add
  map_smul' := toNullStabilizerMatrix_smul

@[simp] theorem toNullStabilizerMatrix_entry_01 (x : Fin 3 → ℝ) :
    toNullStabilizerMatrix x 0 1 = x 1 := by
  simp [toNullStabilizerMatrix, e2RotZ, e2Shear1, e2Shear2]

@[simp] theorem toNullStabilizerMatrix_entry_02 (x : Fin 3 → ℝ) :
    toNullStabilizerMatrix x 0 2 = x 2 := by
  simp [toNullStabilizerMatrix, e2RotZ, e2Shear1, e2Shear2]

@[simp] theorem toNullStabilizerMatrix_entry_12 (x : Fin 3 → ℝ) :
    toNullStabilizerMatrix x 1 2 = -x 0 := by
  simp [toNullStabilizerMatrix, e2RotZ, e2Shear1, e2Shear2]

/-- The coordinate map is injective. -/
theorem toNullStabilizerMatrix_injective :
    Function.Injective toNullStabilizerMatrix := by
  intro x y h
  ext i
  fin_cases i
  · have hxy := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 1 2) h
    simpa using congrArg Neg.neg hxy
  · have hxy := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) h
    simpa using hxy
  · have hxy := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 2) h
    simpa using hxy

/-- Injectivity of the linear-map form of the matrix realization. -/
theorem toNullStabilizerLinearMap_injective :
    Function.Injective toNullStabilizerLinearMap :=
  toNullStabilizerMatrix_injective

/-- The special-fiber `e(2)` bracket is represented exactly by the matrix
commutator in the null-stabilizer carrier. -/
theorem toNullStabilizerMatrix_lieBracket (x y : Fin 3 → ℝ) :
    lieBracketMat (toNullStabilizerMatrix x) (toNullStabilizerMatrix y) =
      toNullStabilizerMatrix (wignerIWBracket 0 x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracketMat, toNullStabilizerMatrix, wignerIWBracket,
      e2RotZ, e2Shear1, e2Shear2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The linear realization preserves the contracted Lie bracket. Together
with its linear-map structure, this makes it an injective Lie-algebra map. -/
theorem toNullStabilizerLinearMap_lieBracket (x y : Fin 3 → ℝ) :
    lieBracketMat (toNullStabilizerLinearMap x) (toNullStabilizerLinearMap y) =
      toNullStabilizerLinearMap (wignerIWBracket 0 x y) :=
  toNullStabilizerMatrix_lieBracket x y

/-- Every matrix in the image fixes the chosen null vector infinitesimally. -/
theorem toNullStabilizerMatrix_fixes_null_vector (x : Fin 3 → ℝ) :
    toNullStabilizerMatrix x *ᵥ ![1, 0, 0, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [toNullStabilizerMatrix, e2RotZ, e2Shear1, e2Shear2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Every matrix in the image is skew-adjoint for the Minkowski form, so the
linear realization lands in `so(3,1)` as well as fixing the chosen null vector. -/
theorem toNullStabilizerMatrix_lorentz_skew_adjoint (x : Fin 3 → ℝ) :
    (toNullStabilizerMatrix x)ᵀ * wignerMinkowskiEta4 +
      wignerMinkowskiEta4 * toNullStabilizerMatrix x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toNullStabilizerMatrix, wignerMinkowskiEta4,
      e2RotZ, e2Shear1, e2Shear2, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The image of either contracted translation generator is nilpotent of
order exactly three: its cube vanishes, while its square is nonzero. This
distinguishes these concrete `e(2)` matrices from a square-zero Drazin radical. -/
theorem translation1_nilpotency_order_three :
    e2Shear1 ^ 3 = 0 ∧ e2Shear1 ^ 2 ≠ 0 := by
  constructor
  · rcases wigner_little_groups_5graded with ⟨_, ⟨_, _, _, hcube, _, _, _, _⟩, _⟩
    simpa [pow_succ, pow_two] using hcube
  · intro h
    have h00 : (e2Shear1 ^ 2) 0 0 = 1 := by
      norm_num [pow_two, e2Shear1, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h] at h00
    norm_num at h00

/-- The second contracted translation has the same exact nilpotency order. -/
theorem translation2_nilpotency_order_three :
    e2Shear2 ^ 3 = 0 ∧ e2Shear2 ^ 2 ≠ 0 := by
  constructor
  · rcases wigner_little_groups_5graded with ⟨_, ⟨_, _, _, _, hcube, _, _, _⟩, _⟩
    simpa [pow_succ, pow_two] using hcube
  · intro h
    have h00 : (e2Shear2 ^ 2) 0 0 = 1 := by
      norm_num [pow_two, e2Shear2, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h] at h00
    norm_num at h00

/-- The first concrete translation matrix has no index-two Drazin inverse:
its cube vanishes, so the index-two Drazin power axiom would force its
nonzero square to vanish, independently of the proposed inverse. -/
theorem translation1_has_no_index_two_drazin_inverse :
    ¬ ∃ D : Matrix (Fin 4) (Fin 4) ℝ,
      InfoGeometry.Canonical.Drazin.IsDrazinInverse e2Shear1 D 2 := by
  rintro ⟨D, hD⟩
  apply translation1_nilpotency_order_three.2
  calc
    e2Shear1 ^ 2 = e2Shear1 ^ 3 * D := hD.power.symm
    _ = 0 := by rw [translation1_nilpotency_order_three.1]; simp

#print axioms toNullStabilizerMatrix_injective
#print axioms toNullStabilizerLinearMap_injective
#print axioms toNullStabilizerMatrix_lieBracket
#print axioms toNullStabilizerLinearMap_lieBracket
#print axioms toNullStabilizerMatrix_lorentz_skew_adjoint
#print axioms translation1_nilpotency_order_three
#print axioms translation2_nilpotency_order_three
#print axioms translation1_has_no_index_two_drazin_inverse

end InfoGeometry.PureMath.WignerE2MatrixRepresentation
