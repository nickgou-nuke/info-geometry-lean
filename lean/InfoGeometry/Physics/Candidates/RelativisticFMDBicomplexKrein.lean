/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Physics.Candidates.RelativisticFMDChiralTubeRotor

noncomputable section

/-!
# Bicomplex tube/spin structures and the finite Krein split

This candidate realizes two commuting real complex structures on an
8-dimensional block carrier: `Jtube` acts on the tube-pair factor and `Jspin`
acts identically on each four-dimensional spin block. Their product is a
finite-dimensional involution, not a third complex structure. The carriers
below are recursively nested block matrices: the built-in transpose flips only
the outer block indices, so the projector identities proved here are algebraic
complementarity, not self-adjointness in a flattened real Euclidean inner
product. The result does not identify the eigenspaces with Penrose twistor
domains or prove a Robinson-congruence interpretation.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.RelativisticFMDBicomplexKrein
open scoped Matrix

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M4" => Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)
local notation "M8" => Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ))

/- `ᵀ` on `M4` and `M8` transposes only the outer block indices; it does not
recursively transpose the matrix-valued entries. -/

/-- The internal real-plane complex structure. -/
def Jspin2 : M2 := !![0, -1; 1, 0]

/-- Spin complex structure on the four-dimensional realified Pauli carrier. -/
def Jspin4 : M4 := !![Jspin2, 0; 0, Jspin2]

/-- Independent tube complex structure on the doubled four-dimensional
carrier. -/
def Jtube8 : M8 := !![0, -(1 : M4); (1 : M4), 0]

/-- The spin complex structure acts identically on both tube copies. -/
def Jspin8 : M8 := !![Jspin4, 0; 0, Jspin4]

/-- The sign-corrected real product involution distinguishing the two twist
sectors. With this convention the `+1` eigenspace obeys
`Jtube8 = -Jspin8`, and the `-1` eigenspace obeys `Jtube8 = Jspin8`.
These are finite-dimensional algebraic sign statements only; no twistor
handedness interpretation is asserted here. -/
def twistInvolution : M8 := Jtube8 * Jspin8

/-- The tube complexification `X + Jtube Y`, written as a real 2-by-2 block
matrix over the realified Pauli carrier. -/
def tubeOperator (X Y : M4) : M8 := !![X, -Y; Y, X]

/-- The `+1` twist sector is represented by the graph `v ↦ (v,Jspin4 v)`.
The pair is stored as a two-component vector over the block algebra `M4`. -/
def rightSectorVector (v : M4) : Fin 2 → M4 := ![v, Jspin4 * v]

/-- The `-1` twist sector is represented by the graph `v ↦ (v,-Jspin4 v)`. -/
def leftSectorVector (v : M4) : Fin 2 → M4 := ![v, -(Jspin4 * v)]

theorem Jspin2_sq : Jspin2 * Jspin2 = -(1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Jspin2, Matrix.mul_apply, Fin.sum_univ_two]

theorem Jspin4_sq : Jspin4 * Jspin4 = -(1 : M4) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Jspin4, Matrix.mul_apply, Fin.sum_univ_two, Jspin2_sq]

theorem Jtube8_sq : Jtube8 * Jtube8 = -(1 : M8) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Jtube8, Matrix.mul_apply, Fin.sum_univ_two]

theorem Jspin8_sq : Jspin8 * Jspin8 = -(1 : M8) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Jspin8, Matrix.mul_apply, Fin.sum_univ_two, Jspin4_sq]

theorem Jspin4_transpose : Jspin4ᵀ = Jspin4 := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Jspin4, Matrix.transpose_apply]

theorem Jtube8_transpose : Jtube8ᵀ = -Jtube8 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jtube8, Matrix.transpose_apply, Matrix.neg_apply]

theorem Jspin8_transpose : Jspin8ᵀ = Jspin8 := by
  ext i j k l m n
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases m <;> fin_cases n <;>
      simp [Jspin8, Matrix.transpose_apply]

theorem Jtube8_comm_Jspin8 : Jtube8 * Jspin8 = Jspin8 * Jtube8 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Jtube8, Jspin8, Matrix.mul_apply, Fin.sum_univ_two]

theorem twistInvolution_block :
    twistInvolution = !![0, -Jspin4; Jspin4, 0] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [twistInvolution, Jtube8, Jspin8, Matrix.mul_apply, Fin.sum_univ_two]

/-- The graph vectors `v ↦ (v,Jspin4 v)` are actual `+1` eigenvectors of
the corrected twist involution. -/
theorem twistInvolution_rightSectorVector (v : M4) :
    twistInvolution.mulVec (rightSectorVector v) = rightSectorVector v := by
  rw [twistInvolution_block]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, rightSectorVector, Fin.sum_univ_two]
    rw [← mul_assoc, Jspin4_sq]
    simp
  · simp [Matrix.mulVec, dotProduct, rightSectorVector, Fin.sum_univ_two]

/-- Every `+1` eigenvector is uniquely determined by its first block and lies
in the graph of `Jspin4`. -/
theorem twistInvolution_rightEigenspace_iff_graph (v : Fin 2 → M4) :
    twistInvolution.mulVec v = v ↔
      ∃ w : M4, v = rightSectorVector w := by
  constructor
  · intro h
    refine ⟨v 0, ?_⟩
    rw [twistInvolution_block] at h
    funext i
    fin_cases i
    · simp [rightSectorVector]
    · have h1 := congrFun h 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        rightSectorVector] using h1.symm
  · rintro ⟨w, rfl⟩
    exact twistInvolution_rightSectorVector w

/-- The graph vectors `v ↦ (v,-Jspin4 v)` are actual `-1` eigenvectors of
the corrected twist involution. -/
theorem twistInvolution_leftSectorVector (v : M4) :
    twistInvolution.mulVec (leftSectorVector v) = -leftSectorVector v := by
  rw [twistInvolution_block]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, leftSectorVector, Fin.sum_univ_two]
    rw [← mul_assoc, Jspin4_sq]
    simp
  · simp [Matrix.mulVec, dotProduct, leftSectorVector, Fin.sum_univ_two]

/-- Every `-1` eigenvector is uniquely determined by its first block and lies
in the graph of `-Jspin4`. -/
theorem twistInvolution_leftEigenspace_iff_graph (v : Fin 2 → M4) :
    twistInvolution.mulVec v = -v ↔
      ∃ w : M4, v = leftSectorVector w := by
  constructor
  · intro h
    refine ⟨v 0, ?_⟩
    rw [twistInvolution_block] at h
    funext i
    fin_cases i
    · simp [leftSectorVector]
    · have h1 := congrFun h 1
      have h1' : Jspin4 * v 0 = -(v 1) := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
      calc
        v 1 = -(-v 1) := by simp
        _ = -(Jspin4 * v 0) := by rw [← h1']
  · rintro ⟨w, rfl⟩
    exact twistInvolution_leftSectorVector w

theorem twistInvolution_sq : twistInvolution * twistInvolution = (1 : M8) := by
  unfold twistInvolution
  calc
    (Jtube8 * Jspin8) * (Jtube8 * Jspin8) =
        Jtube8 * (Jspin8 * Jtube8) * Jspin8 := by noncomm_ring
    _ = Jtube8 * (Jtube8 * Jspin8) * Jspin8 := by
      rw [← Jtube8_comm_Jspin8]
    _ = (Jtube8 * Jtube8) * (Jspin8 * Jspin8) := by noncomm_ring
    _ = (-(1 : M8)) * (-(1 : M8)) := by rw [Jtube8_sq, Jspin8_sq]
    _ = 1 := by noncomm_ring

/-- Complementary algebraic projectors onto the `+1` and `-1` twist eigenspaces. -/
def rightProjector : M8 := (1 / 2 : ℝ) • ((1 : M8) + twistInvolution)
def leftProjector : M8 := (1 / 2 : ℝ) • ((1 : M8) - twistInvolution)

theorem twistProjectors_sum : rightProjector + leftProjector = (1 : M8) := by
  ext i j
  simp [rightProjector, leftProjector, Matrix.add_apply, Matrix.smul_apply]
  ring

theorem twistInvolution_transpose : twistInvolutionᵀ = -twistInvolution := by
  rw [twistInvolution_block]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply]

/-- A tube operator whose two blocks commute with `Jspin4` commutes with the
twist involution. This is an algebraic invariant-sector statement; it does not
assert Hilbert-space orthogonality for a flattened real carrier. -/
theorem tubeOperator_commutes_twist (X Y : M4)
    (hX : X * Jspin4 = Jspin4 * X) (hY : Y * Jspin4 = Jspin4 * Y) :
    tubeOperator X Y * twistInvolution = twistInvolution * tubeOperator X Y := by
  rw [twistInvolution_block]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [tubeOperator, Matrix.mul_apply, Fin.sum_univ_two, hX, hY]

/-- Actual Pauli-coordinate tube blocks commute with the twist involution,
so the right/left projector split is invariant under their tube operator. -/
theorem pauliTubeOperator_commutes_twist (tx xx yx zx ty xy yy zy : ℝ) :
    tubeOperator
        (InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector
          tx xx yx zx)
        (InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector
          ty xy yy zy) * twistInvolution =
      twistInvolution * tubeOperator
        (InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector
          tx xx yx zx)
        (InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector
          ty xy yy zy) := by
  apply tubeOperator_commutes_twist
  · simpa [Jspin4, Jspin2,
      InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliSpinComplexStructure,
      InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.bivectorI] using
        InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector_commutes_spinComplexStructure
          tx xx yx zx
  · simpa [Jspin4, Jspin2,
      InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliSpinComplexStructure,
      InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.bivectorI] using
        InfoGeometry.Physics.RelativisticFMDChiralTubeRotor.pauliRealFourVector_commutes_spinComplexStructure
          ty xy yy zy

/-- On the `+1` twist graph, the real doubled tube operator reduces to the
single `M4` operator `X - Jspin4 * Y`. This is the finite algebraic form of
the forced minus sign in the right-sector restriction; the theorem makes no
claim identifying the sector with a twistor domain. -/
theorem tubeOperator_rightSectorVector (X Y v : M4)
    (hX : X * Jspin4 = Jspin4 * X) (hY : Y * Jspin4 = Jspin4 * Y) :
    (tubeOperator X Y).mulVec (rightSectorVector v) =
      ![(X - Jspin4 * Y) * v,
        Jspin4 * ((X - Jspin4 * Y) * v)] := by
  have hJJY : Jspin4 * (Jspin4 * Y) = -Y := by
    rw [← mul_assoc, Jspin4_sq]
    simp
  have hFirst : X * v - Y * (Jspin4 * v) = (X - Jspin4 * Y) * v := by
    calc
      X * v - Y * (Jspin4 * v) = X * v - (Jspin4 * Y) * v := by
        rw [← mul_assoc, hY]
      _ = (X - Jspin4 * Y) * v := by noncomm_ring
  have hSecond : Y * v + X * (Jspin4 * v) =
      Jspin4 * ((X - Jspin4 * Y) * v) := by
    calc
      Y * v + X * (Jspin4 * v) = Y * v + (X * Jspin4) * v := by
        rw [← mul_assoc]
      _ = Y * v + (Jspin4 * X) * v := by rw [hX]
      _ = (Jspin4 * X + Y) * v := by noncomm_ring
      _ = (Jspin4 * (X - Jspin4 * Y)) * v := by
        rw [mul_sub, hJJY]
        noncomm_ring
      _ = Jspin4 * ((X - Jspin4 * Y) * v) := by rw [← mul_assoc]
  funext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, rightSectorVector, tubeOperator,
      Fin.sum_univ_two, sub_eq_add_neg] using hFirst
  · simpa [Matrix.mulVec, dotProduct, rightSectorVector, tubeOperator,
      Fin.sum_univ_two] using hSecond

/-- On the `-1` twist graph, the tube operator reduces to `X + Jspin4 * Y`.
Together with `tubeOperator_rightSectorVector`, this fixes both sector signs
at the level of the actual block action. -/
theorem tubeOperator_leftSectorVector (X Y v : M4)
    (hX : X * Jspin4 = Jspin4 * X) (hY : Y * Jspin4 = Jspin4 * Y) :
    (tubeOperator X Y).mulVec (leftSectorVector v) =
      ![(X + Jspin4 * Y) * v,
        -(Jspin4 * ((X + Jspin4 * Y) * v))] := by
  have hJJY : Jspin4 * (Jspin4 * Y) = -Y := by
    rw [← mul_assoc, Jspin4_sq]
    simp
  have hFirst : X * v + Y * (Jspin4 * v) = (X + Jspin4 * Y) * v := by
    calc
      X * v + Y * (Jspin4 * v) = X * v + (Jspin4 * Y) * v := by
        rw [← mul_assoc, hY]
      _ = (X + Jspin4 * Y) * v := by noncomm_ring
  have hSecond : Y * v - X * (Jspin4 * v) =
      -(Jspin4 * ((X + Jspin4 * Y) * v)) := by
    calc
      Y * v - X * (Jspin4 * v) = Y * v - (X * Jspin4) * v := by
        rw [← mul_assoc]
      _ = Y * v - (Jspin4 * X) * v := by rw [hX]
      _ = (Y - Jspin4 * X) * v := by noncomm_ring
      _ = -(Jspin4 * (X + Jspin4 * Y)) * v := by
        rw [mul_add, hJJY]
        noncomm_ring
      _ = -(Jspin4 * ((X + Jspin4 * Y) * v)) := by
        rw [Matrix.neg_mul, mul_assoc]
  funext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, leftSectorVector, tubeOperator,
      Fin.sum_univ_two] using hFirst
  · simpa [Matrix.mulVec, dotProduct, leftSectorVector, tubeOperator,
      Fin.sum_univ_two, sub_eq_add_neg] using hSecond

theorem rightProjector_transpose : rightProjectorᵀ = leftProjector := by
  rw [rightProjector, leftProjector, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, twistInvolution_transpose]
  simp [sub_eq_add_neg]

theorem leftProjector_transpose : leftProjectorᵀ = rightProjector := by
  rw [leftProjector, rightProjector, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, twistInvolution_transpose]
  simp [sub_eq_add_neg]

private theorem twist_complement_product :
    ((1 : M8) + twistInvolution) * ((1 : M8) - twistInvolution) = 0 := by
  calc
    ((1 : M8) + twistInvolution) * ((1 : M8) - twistInvolution) =
        (1 : M8) - twistInvolution * twistInvolution := by noncomm_ring
    _ = 0 := by rw [twistInvolution_sq]; noncomm_ring

private theorem twist_complement_product_rev :
    ((1 : M8) - twistInvolution) * ((1 : M8) + twistInvolution) = 0 := by
  calc
    ((1 : M8) - twistInvolution) * ((1 : M8) + twistInvolution) =
        (1 : M8) - twistInvolution * twistInvolution := by noncomm_ring
    _ = 0 := by rw [twistInvolution_sq]; noncomm_ring

theorem twist_rightProjector_eigen :
    twistInvolution * rightProjector = rightProjector := by
  rw [rightProjector, Matrix.mul_smul]
  apply congrArg (fun A : M8 => (1 / 2 : ℝ) • A)
  calc
    twistInvolution * ((1 : M8) + twistInvolution) =
        twistInvolution + twistInvolution * twistInvolution := by
          rw [mul_add, mul_one]
    _ = (1 : M8) + twistInvolution := by
      rw [twistInvolution_sq]
      abel

theorem twist_leftProjector_eigen :
    twistInvolution * leftProjector = -leftProjector := by
  rw [leftProjector, Matrix.mul_smul, ← smul_neg]
  apply congrArg (fun A : M8 => (1 / 2 : ℝ) • A)
  calc
    twistInvolution * ((1 : M8) - twistInvolution) =
        twistInvolution - twistInvolution * twistInvolution := by
          rw [mul_sub, mul_one]
    _ = -((1 : M8) - twistInvolution) := by
      rw [twistInvolution_sq]
      abel

/-- On the `+1` eigenspace, the two commuting complex structures act with
opposite signs. The theorem is stated as an operator identity after projection,
so it does not assume an eigenspace vector is nonzero. -/
theorem rightProjector_tube_spin_sign :
    Jtube8 * rightProjector = -(Jspin8 * rightProjector) := by
  have hprod : Jtube8 * twistInvolution = -Jspin8 := by
    unfold twistInvolution
    rw [← mul_assoc, Jtube8_sq]
    simp
  calc
    Jtube8 * rightProjector = Jtube8 * (twistInvolution * rightProjector) := by
      rw [twist_rightProjector_eigen]
    _ = (Jtube8 * twistInvolution) * rightProjector := by rw [← mul_assoc]
    _ = -(Jspin8 * rightProjector) := by rw [hprod, Matrix.neg_mul]

/-- On the `-1` eigenspace, the two commuting complex structures act with
the same sign. -/
theorem leftProjector_tube_spin_sign :
    Jtube8 * leftProjector = Jspin8 * leftProjector := by
  have hprod : Jtube8 * twistInvolution = -Jspin8 := by
    unfold twistInvolution
    rw [← mul_assoc, Jtube8_sq]
    simp
  calc
    Jtube8 * leftProjector = -(Jtube8 * (twistInvolution * leftProjector)) := by
      rw [twist_leftProjector_eigen]
      simp
    _ = -((Jtube8 * twistInvolution) * leftProjector) := by rw [← mul_assoc]
    _ = Jspin8 * leftProjector := by rw [hprod, Matrix.neg_mul, neg_neg]

theorem rightProjector_idempotent : rightProjector * rightProjector = rightProjector := by
  rw [rightProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsum : ((1 : M8) + twistInvolution) *
      ((1 : M8) + twistInvolution) = (2 : ℝ) •
        ((1 : M8) + twistInvolution) := by
    calc
      ((1 : M8) + twistInvolution) * ((1 : M8) + twistInvolution) =
          (1 : M8) + twistInvolution + twistInvolution +
            twistInvolution * twistInvolution := by noncomm_ring
      _ = (2 : ℝ) • ((1 : M8) + twistInvolution) := by
        rw [twistInvolution_sq]
        module
  have hhalf : ((1 / 2 : ℝ) * (1 / 2)) * 2 = 1 / 2 := by norm_num
  rw [hsum, smul_smul, hhalf]

theorem leftProjector_idempotent : leftProjector * leftProjector = leftProjector := by
  rw [leftProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsum : ((1 : M8) - twistInvolution) *
      ((1 : M8) - twistInvolution) = (2 : ℝ) •
        ((1 : M8) - twistInvolution) := by
    calc
      ((1 : M8) - twistInvolution) * ((1 : M8) - twistInvolution) =
          (1 : M8) - twistInvolution - twistInvolution +
            twistInvolution * twistInvolution := by noncomm_ring
      _ = (2 : ℝ) • ((1 : M8) - twistInvolution) := by
        rw [twistInvolution_sq]
        module
  have hhalf : ((1 / 2 : ℝ) * (1 / 2)) * 2 = 1 / 2 := by norm_num
  rw [hsum, smul_smul, hhalf]

theorem twistProjectors_product_zero :
    rightProjector * leftProjector = 0 ∧ leftProjector * rightProjector = 0 := by
  constructor
  · rw [rightProjector, leftProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      twist_complement_product]
    simp
  · rw [leftProjector, rightProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      twist_complement_product_rev]
    simp

/-- Explicit `2 × 2` real matrix non-commutativity witness on `M2`. -/
theorem jspin2_diagonal_noncomm :
    Jspin2 * (!![(1 : ℝ), 0; 0, -1] : M2) ≠ !![(1 : ℝ), 0; 0, -1] * Jspin2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [Jspin2, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem matrix2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨Jspin2, !![(1 : ℝ), 0; 0, -1], jspin2_diagonal_noncomm⟩

theorem matrix2_M2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ), A * B ≠ B * A := by
  refine ⟨!![(1 : M2), 0; 0, -(1 : M2)], !![0, (1 : M2); (1 : M2), 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h01_00 := congrFun (congrFun h01 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01_00

theorem matrix2_M4_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)),
      A * B ≠ B * A := by
  refine ⟨!![(1 : M4), 0; 0, -(1 : M4)], !![0, (1 : M4); (1 : M4), 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h01_00 := congrFun (congrFun h01 0) 0
  have h01_00_00 := congrFun (congrFun h01_00 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01_00_00

end InfoGeometry.Physics.RelativisticFMDBicomplexKrein
