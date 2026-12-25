/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornVectorMatrix
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# The compact three-dimensional Lie algebra in the Zorn product

The dedicated real carrier has bracket `⁅x,y⁆ = -2 • cross x y`.  Its imaginary
Zorn embedding preserves that bracket, whereas its diagonal tangent embedding
reads the nonassociative Zorn associator as the Cartan trilinear form.

These are finite algebraic statements.  The module does not construct a smooth
group, a global invariant differential form, an integral period or a cohomology
quotient.  The full Zorn element commutator is not given a Lie-ring instance.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra

/-- A dedicated carrier prevents the compact bracket from replacing the
componentwise associative-ring commutator on the underlying function space. -/
def Compact : Type := ZornVec3 ℝ

instance compactAddCommGroup : AddCommGroup Compact :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

instance compactModule : Module ℝ Compact :=
  inferInstanceAs (Module ℝ (Fin 3 → ℝ))

@[simp] theorem compact_zero_apply (i : Fin 3) : (0 : Compact) i = 0 := rfl

@[simp] theorem compact_add_apply (x y : Compact) (i : Fin 3) :
    (x + y) i = x i + y i := rfl

@[simp] theorem compact_neg_apply (x : Compact) (i : Fin 3) :
    (-x) i = -x i := rfl

@[simp] theorem compact_sub_apply (x y : Compact) (i : Fin 3) :
    (x - y) i = x i - y i := rfl

@[simp] theorem compact_smul_apply (r : ℝ) (x : Compact) (i : Fin 3) :
    (r • x) i = r * x i := rfl

@[simp] theorem compact_nsmul_apply (n : ℕ) (x : Compact) (i : Fin 3) :
    (n • x) i = n • x i := rfl

@[simp] theorem compact_zsmul_apply (n : ℤ) (x : Compact) (i : Fin 3) :
    (n • x) i = n • x i := rfl

/-- The sign and factor induced by the imaginary quaternion slice of Zorn. -/
def compactBracket (x y : Compact) : Compact :=
  (-2 : ℝ) • ZornVec3.cross x y

@[simp] theorem compactBracket_apply (x y : Compact) (i : Fin 3) :
    compactBracket x y i = -2 * ZornVec3.cross x y i := rfl

instance compactLieRing : LieRing Compact where
  bracket := compactBracket
  add_lie x y z := by
    change compactBracket (x + y) z = compactBracket x z + compactBracket y z
    funext i
    fin_cases i <;> simp [ZornVec3.cross] <;> ring
  lie_add x y z := by
    change compactBracket x (y + z) = compactBracket x y + compactBracket x z
    funext i
    fin_cases i <;> simp [ZornVec3.cross] <;> ring
  lie_self x := by
    change compactBracket x x = 0
    funext i
    fin_cases i <;> simp [ZornVec3.cross] <;> ring
  leibniz_lie x y z := by
    change compactBracket x (compactBracket y z) =
      compactBracket (compactBracket x y) z + compactBracket y (compactBracket x z)
    funext i
    fin_cases i <;> simp [ZornVec3.cross] <;> ring

instance compactLieAlgebra : LieAlgebra ℝ Compact where
  lie_smul t x y := by
    change compactBracket x (t • y) = t • compactBracket x y
    funext i
    fin_cases i <;> simp [ZornVec3.cross] <;> ring

instance compactFinite : Module.Finite ℝ Compact :=
  inferInstanceAs (Module.Finite ℝ (Fin 3 → ℝ))

@[simp] theorem bracket_apply (x y : Compact) (i : Fin 3) :
    ⁅x, y⁆ i = -2 * ZornVec3.cross x y i := rfl

theorem bracket_eq (x y : Compact) :
    ⁅x, y⁆ = (-2 : ℝ) • ZornVec3.cross x y := rfl

/-- The coordinate equivalence retains all three real coordinates. -/
def coordinates : Compact ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinates_apply (x : Compact) : coordinates x = x := rfl

@[simp] theorem coordinates_symm_apply (x : Fin 3 → ℝ) :
    coordinates.symm x = x := rfl

/-- Coordinate basis of the dedicated compact carrier. -/
def basis : Module.Basis (Fin 3) ℝ Compact :=
  Pi.basisFun ℝ (Fin 3)

@[simp] theorem basis_apply (i j : Fin 3) :
    basis i j = if j = i then 1 else 0 := by
  change (Pi.basisFun ℝ (Fin 3) i) j = if j = i then 1 else 0
  simp only [Pi.basisFun_apply, Pi.single_apply]

@[simp] theorem basis_repr (x : Compact) (i : Fin 3) :
    basis.repr x i = x i := by
  exact Pi.basisFun_repr ℝ (Fin 3) (fun j => x j) i

theorem compact_finrank : Module.finrank ℝ Compact = 3 := by
  change Module.finrank ℝ (Fin 3 → ℝ) = 3
  simp

/-- The imaginary part of the associative quaternion slice inside the actual
Zorn carrier. -/
def imaginaryZorn (x : Compact) : ZornVectorMatrix ℝ :=
  ZornVectorMatrix.offDiagonal x (-x)

theorem imaginaryZorn_injective : Function.Injective imaginaryZorn := by
  intro x y h
  exact congrArg ZornVectorMatrix.v h

/-- The compact bracket is the actual product commutator on this slice. -/
theorem imaginaryZorn_bracket (x y : Compact) :
    imaginaryZorn ⁅x, y⁆ =
      ZornVectorMatrix.commutator (imaginaryZorn x) (imaginaryZorn y) := by
  apply ZornVectorMatrix.ext
  · simp [imaginaryZorn, ZornVectorMatrix.commutator, ZornVectorMatrix.offDiagonal,
      ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;>
      simp [imaginaryZorn, ZornVectorMatrix.commutator, ZornVectorMatrix.offDiagonal,
        ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
  · funext i
    fin_cases i <;>
      simp [imaginaryZorn, ZornVectorMatrix.commutator, ZornVectorMatrix.offDiagonal,
        ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
  · simp [imaginaryZorn, ZornVectorMatrix.commutator, ZornVectorMatrix.offDiagonal,
      ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    ring

/-- The other three-plane, obtained by left multiplication by the chirality
element; it is not asserted to be closed under the Zorn commutator. -/
def tangentZorn (x : Compact) : ZornVectorMatrix ℝ :=
  ZornVectorMatrix.offDiagonal x x

theorem tangentZorn_injective : Function.Injective tangentZorn := by
  intro x y h
  exact congrArg ZornVectorMatrix.v h

theorem chirality_mul_imaginaryZorn (x : Compact) :
    ZornVectorMatrix.mul (ZornVectorMatrix.diagonal 1 (-1)) (imaginaryZorn x) =
      tangentZorn x := by
  apply ZornVectorMatrix.ext <;>
    simp [imaginaryZorn, tangentZorn, ZornVectorMatrix.offDiagonal,
      ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot,
      ZornVec3.cross]

/-- The invariant Cartan trilinear function with the attachment's normalization. -/
def cartan (x y z : Compact) : ℝ :=
  2 * ZornVec3.dot x (⁅y, z⁆ : Compact)

theorem cartan_eq_neg_four_triple (x y z : Compact) :
    cartan x y z = -4 * ZornVec3.dot x (ZornVec3.cross y z) := by
  simp [cartan, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Invariance of the positive coordinate pairing under the native bracket. -/
theorem dot_bracket_invariant (x y z : Compact) :
    ZornVec3.dot (⁅x, y⁆ : Compact) z = ZornVec3.dot x (⁅y, z⁆ : Compact) := by
  simp [ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  ring

theorem cartan_cyclic (x y z : Compact) :
    cartan y z x = cartan x y z := by
  simp [cartan, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  ring

theorem cartan_swap_left (x y z : Compact) :
    cartan y x z = -cartan x y z := by
  simp [cartan, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  ring

theorem cartan_swap_right (x y z : Compact) :
    cartan x z y = -cartan x y z := by
  simp [cartan, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  ring

@[simp] theorem cartan_basis : cartan (basis 0) (basis 1) (basis 2) = -4 := by
  norm_num [cartan, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]

/-- The tangent-plane associator is a genuine nonzero Zorn element when the
scalar triple product is nonzero. -/
theorem tangentZorn_associator (x y z : Compact) :
    ZornVectorMatrix.associator (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      ZornVectorMatrix.smul (-2 * ZornVec3.dot x (ZornVec3.cross y z))
        (ZornVectorMatrix.diagonal 1 (-1)) := by
  apply ZornVectorMatrix.ext
  · simp [tangentZorn, ZornVectorMatrix.associator, ZornVectorMatrix.offDiagonal,
      ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVectorMatrix.diagonal,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;>
      simp [tangentZorn, ZornVectorMatrix.associator, ZornVectorMatrix.offDiagonal,
        ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVectorMatrix.diagonal,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · funext i
    fin_cases i <;>
      simp [tangentZorn, ZornVectorMatrix.associator, ZornVectorMatrix.offDiagonal,
        ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVectorMatrix.diagonal,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · simp [tangentZorn, ZornVectorMatrix.associator, ZornVectorMatrix.offDiagonal,
      ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVectorMatrix.diagonal,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
    ring

/-- The chiral coordinate readout is the Cartan form; no cyclic trace property
is assumed for this readout. -/
theorem tangentZorn_associator_chiral (x y z : Compact) :
    (ZornVectorMatrix.associator (tangentZorn x) (tangentZorn y) (tangentZorn z)).a -
      (ZornVectorMatrix.associator (tangentZorn x) (tangentZorn y) (tangentZorn z)).b =
        cartan x y z := by
  rw [tangentZorn_associator, cartan_eq_neg_four_triple]
  simp [ZornVectorMatrix.smul, ZornVectorMatrix.diagonal]
  ring

/-- Real Hamilton quaternion realization, with the required reversed vector
sign.  This is the imaginary part of `Q(a,x) ↦ (a,-x)`. -/
def quaternion : Compact →ₗ[ℝ] Quaternion ℝ where
  toFun x := ⟨0, -x 0, -x 1, -x 2⟩
  map_add' x y := by
    apply Quaternion.ext <;> simp <;> ring
  map_smul' r x := by
    apply Quaternion.ext <;> simp [mul_neg]

@[simp] theorem quaternion_re (x : Compact) : (quaternion x).re = 0 := rfl
@[simp] theorem quaternion_imI (x : Compact) : (quaternion x).imI = -x 0 := rfl
@[simp] theorem quaternion_imJ (x : Compact) : (quaternion x).imJ = -x 1 := rfl
@[simp] theorem quaternion_imK (x : Compact) : (quaternion x).imK = -x 2 := rfl

theorem quaternion_injective : Function.Injective quaternion := by
  intro x y h
  funext i
  fin_cases i
  · exact neg_injective (congrArg (fun q : Quaternion ℝ => q.imI) h)
  · exact neg_injective (congrArg (fun q : Quaternion ℝ => q.imJ) h)
  · exact neg_injective (congrArg (fun q : Quaternion ℝ => q.imK) h)

/-- Compatibility with the ordinary associative quaternion commutator. -/
theorem quaternion_bracket (x y : Compact) :
    quaternion ⁅x, y⁆ = quaternion x * quaternion y - quaternion y * quaternion x := by
  apply Quaternion.ext <;> simp [ZornVec3.cross] <;> ring

theorem quaternion_normSq (x : Compact) :
    Quaternion.normSq (quaternion x) = ZornVec3.dot x x := by
  simp [Quaternion.normSq_def', ZornVec3.dot, Fin.sum_univ_three]
  ring

end InfoGeometry.Lie.CompactZorn
