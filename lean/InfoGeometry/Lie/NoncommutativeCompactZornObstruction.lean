/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
import InfoGeometry.NCG.ZornLeftRegularOperatorDefect
import InfoGeometry.Projective.KleinQuadric
import InfoGeometry.Lie.CompactZornLieAndGeometry

/-!
# Noncommutative Operator-Valued Lift and Obstructions for Compact Zorn Geometry

Lifts the real/commutative-ring constructions of the Compact Zorn suite to the
noncommutative operator-valued Zorn algebra `OpZornMatrix A` (`[Ring A]`), reusing
`InfoGeometry.Canonical.AlbertCayleyDickson`,
`InfoGeometry.NCG.ZornLeftRegularOperatorDefect`, and
`InfoGeometry.Projective.KleinQuadric.Plucker6`:

1. **Left-multiplication bracket defect vs. non-alternativity**:
   - Proves `opLeftBracketDefect_eq_neg_assoc_add_swap` and `opLeftBracketDefect_self = 0`
     over any associative ring `A`, while constructing an explicit `M₂(ℝ)` witness showing
     `opLeftBracketDefect X Y Z ≠ -(opAssociator X Y Z + opAssociator X Y Z)` in general
     (the scalar real identity `L_X L_Y - L_Y L_X - L_[X,Y] = -2 • Assoc` fails when `A`
     is noncommutative).
2. **Transverse associator on `opTangentZorn`**:
   - Proves `opTangentZorn_associator_trace_zero` (`a + b = 0`) over arbitrary `[Ring A]`,
     while witnessing over `M₂(ℝ)` both that `(opAssociator (T x) (T x) (T z)).a ≠ 0`
     (breaking alternation) and `(opAssociator (T x) (T y) (T z)).v.y ≠ 0` (breaking
     diagonality along `opZornGamma` / `K0`).
3. **Noncommutative Plücker–Klein defect**:
   - Reuses `Plucker6.kleinQ` (`opKleinQ`) over `[Ring A]`, recovers vanishing over any
     `[CommRing R]`, proves the exact commutator formula `opKleinQ_sparse_eq_commutator`,
     and constructs an explicit `M₂(ℝ)` counterexample `opKleinQ_matrix2_ne_zero`.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZornUnified

open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpZornMatrix
open InfoGeometry.NCG.ZornLeftRegularOperatorDefect
open InfoGeometry.Projective.KleinQuadric

/-! ## 1. Noncommutative Left-Action Bracket Defect vs. Alternativity Obstruction -/

/-- `[kernel_verified]`: Left-multiplication bracket defect on `OpZornMatrix A`:
`opLeftBracketDefect X Y Z := L_X (L_Y Z) - L_Y (L_X Z) - L_{[X, Y]} Z`. -/
def opLeftBracketDefect {A : Type*} [Ring A] (X Y Z : OpZornMatrix A) : OpZornMatrix A :=
  leftZornOperator X (leftZornOperator Y Z) -
    leftZornOperator Y (leftZornOperator X Z) -
    leftZornOperator (X * Y - Y * X) Z

theorem opZornMatrix_sub_mul {A : Type*} [Ring A] (X Y Z : OpZornMatrix A) :
    (X - Y) * Z = X * Z - Y * Z := by
  ext <;>
    simp [OpVec3.dot, OpVec3.leftScale, OpVec3.rightScale, OpVec3.skewCross,
      OpVec3.naiveCross] <;>
    noncomm_ring

theorem opLeftBracketDefect_eq_neg_assoc_add_swap {A : Type*} [Ring A]
    (X Y Z : OpZornMatrix A) :
    opLeftBracketDefect X Y Z = -opAssociator X Y Z + opAssociator Y X Z := by
  have hsub : (X * Y - Y * X) * Z = (X * Y) * Z - (Y * X) * Z :=
    opZornMatrix_sub_mul (X * Y) (Y * X) Z
  change X * (Y * Z) - Y * (X * Z) - (X * Y - Y * X) * Z =
    -((X * Y) * Z - X * (Y * Z)) + ((Y * X) * Z - Y * (X * Z))
  rw [hsub]
  ext <;> simp <;> noncomm_ring

theorem opLeftBracketDefect_self {A : Type*} [Ring A] (X Z : OpZornMatrix A) :
    opLeftBracketDefect X X Z = 0 := by
  rw [opLeftBracketDefect_eq_neg_assoc_add_swap]
  ext <;> simp

private abbrev Mat2R := Matrix (Fin 2) (Fin 2) ℝ

/-- `[kernel_verified]`: Matrix unit `E₁₁` in `M₂(ℝ)`. -/
def mat2E11 : Mat2R := !![1, 0; 0, 0]

/-- `[kernel_verified]`: Matrix unit `E₁₂` in `M₂(ℝ)`. -/
def mat2E12 : Mat2R := !![0, 1; 0, 0]

/-- `[kernel_verified]`: Matrix unit `E₂₁` in `M₂(ℝ)`. -/
def mat2E21 : Mat2R := !![0, 0; 1, 0]

@[simp] lemma mat2E12_mul_E21 : mat2E12 * mat2E21 = mat2E11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E12, mat2E21, mat2E11, Matrix.mul_apply]

theorem mat2_noncomm : mat2E12 * mat2E21 ≠ mat2E21 * mat2E12 := by
  intro h
  have h00 := congrArg (fun M : Mat2R => M 0 0) h
  simp [mat2E12, mat2E21, Matrix.mul_apply] at h00

@[simp] lemma mat2E21_mul_E12 : mat2E21 * mat2E12 = !![0, 0; 0, (1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E21, mat2E12, Matrix.mul_apply]

@[simp] lemma mat2E11_mul_E11 : mat2E11 * mat2E11 = mat2E11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E11, Matrix.mul_apply]

@[simp] lemma mat2E11_mul_E21 : mat2E11 * mat2E21 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E11, mat2E21, Matrix.mul_apply]

@[simp] lemma mat2E21_mul_E21 : mat2E21 * mat2E21 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E21, Matrix.mul_apply]

theorem opLeftBracketDefect_ne_neg_two_opAssociator :
    ¬ ∀ X Y Z : OpZornMatrix Mat2R,
      opLeftBracketDefect X Y Z = -(opAssociator X Y Z + opAssociator X Y Z) := by
  intro hall
  let X : OpZornMatrix Mat2R := ⟨0, ⟨mat2E12, mat2E21, 0⟩, 0, 0⟩
  let Z : OpZornMatrix Mat2R := ⟨0, ⟨0, 0, 1⟩, 0, 0⟩
  have hspec := hall X X Z
  rw [opLeftBracketDefect_self] at hspec
  have hzero : (opAssociator X X Z + opAssociator X X Z).a = 0 := by
    have hneg_a : (-(opAssociator X X Z + opAssociator X X Z)).a = 0 :=
      congrArg OpZornMatrix.a hspec.symm
    rw [OpZornMatrix.neg_a, neg_eq_zero] at hneg_a
    exact hneg_a
  have ha : (opAssociator X X Z).a = 2 * (mat2E12 * mat2E21 - mat2E21 * mat2E12) :=
    opAssociator_repeated_a_corner mat2E12 mat2E21
  have hsum_a : ((opAssociator X X Z).a + (opAssociator X X Z).a) 0 0 = 0 :=
    congrArg (fun M : Mat2R => M 0 0) hzero
  rw [ha, two_mul] at hsum_a
  simp [mat2E12_mul_E21, mat2E21_mul_E12, mat2E11] at hsum_a

/-! ## 2. Noncommutative Transverse Associator on `opTangentZorn` -/

/-- `[kernel_verified]`: Operator-valued odd tangent slice `opTangentZorn y := ⟨0, y, y, 0⟩`. -/
def opTangentZorn {A : Type*} [Ring A] (y : OpVec3 A) : OpZornMatrix A :=
  opKasparovZornJ y y

/-- `[kernel_verified]`: Operator-valued imaginary slice `opImaginaryZorn x := ⟨0, x, -x, 0⟩`. -/
def opImaginaryZorn {A : Type*} [Ring A] (x : OpVec3 A) : OpZornMatrix A :=
  opKasparovZornJ x (-x)

theorem opTangentZorn_associator_a {A : Type*} [Ring A] (x y z : OpVec3 A) :
    (opAssociator (opTangentZorn x) (opTangentZorn y) (opTangentZorn z)).a =
      OpVec3.dot (OpVec3.skewCross x y) z + OpVec3.dot x (OpVec3.skewCross y z) := by
  simp [opAssociator, opTangentZorn, opKasparovZornJ, OpVec3.dot,
    OpVec3.leftScale, OpVec3.rightScale, OpVec3.skewCross, OpVec3.naiveCross]
  noncomm_ring

theorem opTangentZorn_associator_b {A : Type*} [Ring A] (x y z : OpVec3 A) :
    (opAssociator (opTangentZorn x) (opTangentZorn y) (opTangentZorn z)).b =
      -(OpVec3.dot (OpVec3.skewCross x y) z + OpVec3.dot x (OpVec3.skewCross y z)) := by
  simp [opAssociator, opTangentZorn, opKasparovZornJ, OpVec3.dot,
    OpVec3.leftScale, OpVec3.rightScale, OpVec3.skewCross, OpVec3.naiveCross]
  noncomm_ring

theorem opTangentZorn_associator_trace_zero {A : Type*} [Ring A] (x y z : OpVec3 A) :
    (opAssociator (opTangentZorn x) (opTangentZorn y) (opTangentZorn z)).a +
      (opAssociator (opTangentZorn x) (opTangentZorn y) (opTangentZorn z)).b = 0 := by
  rw [opTangentZorn_associator_a, opTangentZorn_associator_b, add_neg_cancel]

theorem opTangentZorn_associator_repeated_ne_zero :
    let x : OpVec3 Mat2R := ⟨mat2E12, mat2E21, 0⟩
    let z : OpVec3 Mat2R := ⟨0, 0, 1⟩
    (opAssociator (opTangentZorn x) (opTangentZorn x) (opTangentZorn z)).a ≠ 0 := by
  intro x z hzero
  have ha := opTangentZorn_associator_a x x z
  rw [hzero] at ha
  have hskew : OpVec3.skewCross x x = 0 :=
    (opVec3_naive_commutator_curvature_and_skewCross_alternating x x).2.1
  rw [hskew] at ha
  have h00 := congrArg (fun M : Mat2R => M 0 0) ha.symm
  simp [x, z, OpVec3.dot, OpVec3.skewCross, OpVec3.naiveCross, mat2E12, mat2E21] at h00

theorem opTangentZorn_associator_offDiagonal_ne_zero :
    let x : OpVec3 Mat2R := ⟨mat2E12, 0, 0⟩
    let y : OpVec3 Mat2R := ⟨0, mat2E21, 0⟩
    let z : OpVec3 Mat2R := ⟨mat2E21, 0, 0⟩
    (opAssociator (opTangentZorn x) (opTangentZorn y) (opTangentZorn z)).v.y ≠ 0 := by
  intro x y z hzero
  have h10 := congrArg (fun M : Mat2R => M 1 0) hzero
  simp [opAssociator, opTangentZorn, opKasparovZornJ, x, y, z, OpVec3.dot,
    OpVec3.leftScale, OpVec3.rightScale, OpVec3.skewCross, OpVec3.naiveCross,
    mat2E12, mat2E21] at h10

/-! ## 3. Noncommutative Plücker–Klein Defect (`Plucker6.kleinQ` over `[Ring A]`) -/

/-- `[kernel_verified]`: Noncommutative Klein quadric form reusing `Plucker6.kleinQ`. -/
abbrev opKleinQ {A : Type*} [Ring A] (p : Plucker6 A) : A :=
  Plucker6.kleinQ p

theorem opKleinQ_eq_kleinQ {R : Type*} [CommRing R] (p : Plucker6 R) :
    opKleinQ p = Plucker6.kleinQ p := rfl

/-- `[kernel_verified]`: Ordered `2 × 4` row-minor Plücker coordinates over an arbitrary `[Ring A]`. -/
def opRowPlucker {A : Type*} [Ring A] (r₁ r₂ : Fin 4 → A) : Plucker6 A where
  p01 := r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0
  p02 := r₁ 0 * r₂ 2 - r₁ 2 * r₂ 0
  p03 := r₁ 0 * r₂ 3 - r₁ 3 * r₂ 0
  p12 := r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1
  p13 := r₁ 1 * r₂ 3 - r₁ 3 * r₂ 1
  p23 := r₁ 2 * r₂ 3 - r₁ 3 * r₂ 2

theorem opKleinQ_commRing_eq_zero {R : Type*} [CommRing R] (r₁ r₂ : Fin 4 → R) :
    opKleinQ (opRowPlucker r₁ r₂) = 0 := by
  simp [opKleinQ, Plucker6.kleinQ, opRowPlucker]
  ring

theorem opKleinQ_sparse_eq_commutator {A : Type*} [Ring A] (a b c d : A) :
    opKleinQ (opRowPlucker ![a, 0, c, 0] ![0, b, 0, d]) = a * (b * c * d - d * c * b) := by
  simp [opKleinQ, Plucker6.kleinQ, opRowPlucker]
  noncomm_ring

theorem opKleinQ_matrix2_ne_zero :
    opKleinQ (opRowPlucker (![1, 0, mat2E21, 0] : Fin 4 → Mat2R) ![0, mat2E12, 0, mat2E11]) ≠ 0 := by
  rw [opKleinQ_sparse_eq_commutator]
  intro hzero
  have h00 := congrArg (fun M : Mat2R => M 0 0) hzero
  simp [mat2E12_mul_E21, mat2E11] at h00

end InfoGeometry.Lie.CompactZornUnified

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
