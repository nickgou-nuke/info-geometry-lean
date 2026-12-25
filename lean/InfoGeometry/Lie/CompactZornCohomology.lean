/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornLie
import Mathlib.Algebra.Lie.Cochain
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar Chevalley--Eilenberg cohomology of the compact Zorn slice

The coefficient action is explicitly trivial. Degrees one and two and their
differentials reuse `LieModule.Cohomology`. Degree three is the native module
of alternating trilinear forms. We prove that the native degree-two
differential and the degree-three CE formula vanish on this carrier, then
compute the actual quotient of closed three-cochains by boundaries.

The zero differentials in the reduced complex are justified by comparison
theorems with their full CE formulas. They are not hypotheses. No comparison
with de Rham, integral, relative, or group cohomology is asserted.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra
open LieModule.Cohomology

local instance scalarLieRingModule : LieRingModule Compact ℝ :=
  inferInstanceAs (LieRingModule Compact (TrivialLieModule ℝ Compact ℝ))

local instance scalarLieModule : LieModule ℝ Compact ℝ :=
  inferInstanceAs (LieModule ℝ Compact (TrivialLieModule ℝ Compact ℝ))

local instance scalarTrivial : LieModule.IsTrivial Compact ℝ :=
  inferInstanceAs (LieModule.IsTrivial Compact (TrivialLieModule ℝ Compact ℝ))

abbrev OneCochain := oneCochain ℝ Compact ℝ
abbrev TwoCochain : Type := ↥(twoCochain ℝ Compact ℝ)
abbrev ThreeCochain := AlternatingMap ℝ Compact ℝ (Fin 3)
abbrev FourCochain := AlternatingMap ℝ Compact ℝ (Fin 4)

/-- The native CE differential with the trivial scalar coefficient action. -/
def differential1 : OneCochain →ₗ[ℝ] TwoCochain := d₁₂ ℝ Compact ℝ

@[simp] theorem differential1_apply (f : OneCochain) (x y : Compact) :
    differential1 f x y = -f ⁅x, y⁆ := by
  rw [differential1, d₁₂_apply_apply_ofTrivial]

@[simp] theorem bracket_basis_zero_one :
    ⁅basis 0, basis 1⁆ = (-2 : ℝ) • basis 2 := by
  funext i
  fin_cases i <;> norm_num [bracket_apply, ZornVec3.cross]

@[simp] theorem bracket_basis_one_two :
    ⁅basis 1, basis 2⁆ = (-2 : ℝ) • basis 0 := by
  funext i
  fin_cases i <;> norm_num [bracket_apply, ZornVec3.cross]

@[simp] theorem bracket_basis_two_zero :
    ⁅basis 2, basis 0⁆ = (-2 : ℝ) • basis 1 := by
  funext i
  fin_cases i <;> norm_num [bracket_apply, ZornVec3.cross]

@[simp] theorem bracket_basis_one_zero :
    ⁅basis 1, basis 0⁆ = (2 : ℝ) • basis 2 := by
  rw [← lie_skew, bracket_basis_zero_one]
  simp

@[simp] theorem bracket_basis_two_one :
    ⁅basis 2, basis 1⁆ = (2 : ℝ) • basis 0 := by
  rw [← lie_skew, bracket_basis_one_two]
  simp

@[simp] theorem bracket_basis_zero_two :
    ⁅basis 0, basis 2⁆ = (2 : ℝ) • basis 1 := by
  rw [← lie_skew, bracket_basis_two_zero]
  simp

/-- An explicit primitive of every alternating two-cochain. -/
def twoPrimitive (q : TwoCochain) : OneCochain where
  toFun x :=
    (q (basis 1) (basis 2) * x 0 +
      q (basis 2) (basis 0) * x 1 + q (basis 0) (basis 1) * x 2) / 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp [smul_eq_mul]; ring

theorem differential1_twoPrimitive (q : TwoCochain) :
    differential1 (twoPrimitive q) = q := by
  apply Subtype.ext
  apply basis.ext
  intro i
  apply basis.ext
  intro j
  change differential1 (twoPrimitive q) (basis i) (basis j) = q (basis i) (basis j)
  have h01 := twoCochain_skew q (basis 0) (basis 1)
  have h12 := twoCochain_skew q (basis 1) (basis 2)
  have h20 := twoCochain_skew q (basis 2) (basis 0)
  fin_cases i <;> fin_cases j <;>
    simp [twoPrimitive, smul_eq_mul] <;> linarith

theorem differential1_surjective : Function.Surjective differential1 :=
  fun q => ⟨twoPrimitive q, differential1_twoPrimitive q⟩

/-- Vanishing of the actual native degree-two coboundary, derived from the
constructed primitive and Mathlib's `d₂₃ ∘ d₁₂ = 0`. -/
theorem native_differential2_eq_zero (q : TwoCochain) :
    d₂₃ ℝ Compact ℝ q = 0 := by
  calc
    d₂₃ ℝ Compact ℝ q = d₂₃ ℝ Compact ℝ (differential1 (twoPrimitive q)) :=
      congrArg (d₂₃ ℝ Compact ℝ) (differential1_twoPrimitive q).symm
    _ = 0 := LinearMap.congr_fun (d₂₃_comp_d₁₂ ℝ Compact ℝ) (twoPrimitive q)

/-- The determinant in the compact coordinate basis. -/
def volumeForm : ThreeCochain := basis.det

theorem volumeForm_apply (v : Fin 3 → Compact) :
    volumeForm v = ZornVec3.dot (v 0) (ZornVec3.cross (v 1) (v 2)) := by
  rw [volumeForm, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, ZornVec3.dot, ZornVec3.cross,
    Fin.sum_univ_three]
  ring

@[simp] theorem volumeForm_basis : volumeForm basis = 1 := basis.det_self

/-- Every scalar three-cochain is its oriented coefficient times volume. -/
theorem threeCochain_eq_smul_volume (f : ThreeCochain) :
    f = f basis • volumeForm := f.eq_smul_basis_det basis

/-- There are no nonzero alternating four-cochains on this three-dimensional
carrier. The argument uses the actual coordinate basis. -/
theorem fourCochain_eq_zero (f : FourCochain) : f = 0 := by
  apply basis.ext_alternating
  intro v hv
  have hcard := Fintype.card_le_of_injective v hv
  norm_num at hcard

/-- Degree two of the reduced CE complex. The following comparison theorem
identifies it with the native CE differential on every input. -/
def differential2 : TwoCochain →ₗ[ℝ] ThreeCochain := 0

theorem differential2_eq_native (q : TwoCochain) (v : Fin 3 → Compact) :
    differential2 q v = d₂₃ ℝ Compact ℝ q (v 0) (v 1) (v 2) := by
  rw [native_differential2_eq_zero]
  rfl

/-- Degree three of the reduced CE complex, with its six-term formula proved
below rather than supplied as a structure assumption. -/
def differential3 : ThreeCochain →ₗ[ℝ] FourCochain := 0

/-- Lagrange's identity keeps the degree-three CE calculation in dot products. -/
theorem volumeForm_bracket (w x y z : Compact) :
    volumeForm ![⁅w, x⁆, y, z] =
      -2 * (ZornVec3.dot w y * ZornVec3.dot x z - ZornVec3.dot w z * ZornVec3.dot x y) := by
  rw [volumeForm_apply]
  change ZornVec3.dot ((-2 : ℝ) • ZornVec3.cross w x) (ZornVec3.cross y z) = _
  rw [ZornVec3.dot_smul_left]
  exact congrArg (fun r : ℝ => -2 * r) (ZornVec3.dot_cross_cross w x y z)

theorem differential3_eq_ce (f : ThreeCochain) (w x y z : Compact) :
    differential3 f ![w, x, y, z] =
      -f ![⁅w, x⁆, y, z] + f ![⁅w, y⁆, x, z] - f ![⁅w, z⁆, x, y] -
        f ![⁅x, y⁆, w, z] + f ![⁅x, z⁆, w, y] - f ![⁅y, z⁆, w, x] := by
  rw [threeCochain_eq_smul_volume f]
  simp only [differential3, LinearMap.zero_apply, AlternatingMap.zero_apply,
    AlternatingMap.smul_apply, smul_eq_mul, volumeForm_bracket]
  rw [ZornVec3.dot_comm x w, ZornVec3.dot_comm y w, ZornVec3.dot_comm z w,
    ZornVec3.dot_comm y x, ZornVec3.dot_comm z x, ZornVec3.dot_comm z y]
  ring

theorem all_threeCochains_closed : LinearMap.ker differential3 = ⊤ := by
  simp [differential3]

/-- The Cartan form as an actual native alternating map. -/
def cartanForm : ThreeCochain := (-4 : ℝ) • volumeForm

theorem cartanForm_apply (x y z : Compact) :
    cartanForm ![x, y, z] = cartan x y z := by
  simp [cartanForm, volumeForm_apply, cartan_eq_neg_four_triple]

@[simp] theorem cartanForm_basis : cartanForm basis = -4 := by
  simp [cartanForm]

theorem cartanForm_not_boundary (q : TwoCochain) : differential2 q ≠ cartanForm := by
  intro h
  have h' := congrArg (fun f : ThreeCochain => f basis) h
  norm_num [differential2] at h'

/-- An explicit primitive for the pointwise difference of any two scalar
two-cochains, using the actual scalar differential. -/
theorem twoDifference_primitive (q r : TwoCochain) :
    ∃ f : OneCochain, ∀ x y : Compact, differential1 f x y = q x y - r x y := by
  refine ⟨twoPrimitive q - twoPrimitive r, ?_⟩
  intro x y
  calc
    _ = differential1 (twoPrimitive q) x y - differential1 (twoPrimitive r) x y := by
      simp only [differential1_apply, LinearMap.sub_apply]
      ring
    _ = _ := by rw [differential1_twoPrimitive, differential1_twoPrimitive]

/-- Use pointwise subtraction of real values for the native CE coboundary
relation. The primitive above witnesses equivalence for every pair. -/
def secondBoundaryRelation : Setoid TwoCochain where
  r q r := ∃ f : OneCochain, ∀ x y : Compact, differential1 f x y = q x y - r x y
  iseqv := by
    constructor
    · intro q
      exact twoDifference_primitive q q
    · intro q r _
      exact twoDifference_primitive r q
    · intro q r s _ _
      exact twoDifference_primitive q s

/-- The actual second quotient. Every two-cochain is closed by
`native_differential2_eq_zero`. -/
abbrev SecondCohomology := Quotient secondBoundaryRelation

/-- Every pair of two-cocycles represents the same class. -/
theorem secondCohomology_eq_zero : Subsingleton SecondCohomology := by
  constructor
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro q r
  apply Quotient.sound
  exact twoDifference_primitive q r

/-- The actual degree-three quotient: every three-cochain is closed and the
boundary map agrees with the native CE differential by `differential2_eq_native`. -/
abbrev ThirdCohomology := ThreeCochain ⧸ LinearMap.range differential2

/-- Coefficient evaluation is a linear equivalence, with a constructed inverse. -/
def threeCochainCoefficient : ThreeCochain ≃ₗ[ℝ] ℝ where
  toFun f := f basis
  invFun r := r • volumeForm
  left_inv f := (threeCochain_eq_smul_volume f).symm
  right_inv r := by simp
  map_add' f g := rfl
  map_smul' r f := rfl

/-- An explicit real linear equivalence for the computed third cohomology. -/
def thirdCohomologyEquiv : ThirdCohomology ≃ₗ[ℝ] ℝ :=
  ((LinearMap.range differential2).quotEquivOfEqBot
    (by simp [differential2])).trans threeCochainCoefficient

/-- The genuine quotient class of the Cartan alternating form. -/
def cartanClass : ThirdCohomology := (LinearMap.range differential2).mkQ cartanForm

theorem thirdCohomologyEquiv_cartanClass : thirdCohomologyEquiv cartanClass = -4 := by
  simp [thirdCohomologyEquiv, cartanClass, threeCochainCoefficient]

theorem cartanClass_ne_zero : cartanClass ≠ 0 := by
  intro h
  have h' := congrArg thirdCohomologyEquiv h
  rw [thirdCohomologyEquiv_cartanClass, map_zero] at h'
  norm_num at h'

end InfoGeometry.Lie.CompactZorn
