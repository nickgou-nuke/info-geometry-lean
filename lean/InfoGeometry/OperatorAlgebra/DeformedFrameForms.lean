/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.FiniteOperatorFrame
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
# Ordered deformed frame forms

The carrier is a rectangular matrix over an arbitrary associative star ring.
Native matrix products give the exact quadratic deformation and right fiber
invariance. For diagonal reference weights, symmetry is equivalent to the
vanishing of the contracted coefficient commutators. The symmetric and skew
entries have their exact star parities; no closedness, nondegeneracy,
symplectic structure, or spacetime torsion is inferred from that algebra.
-/

namespace InfoGeometry.OperatorAlgebra.DeformedFrameForms

open Matrix
open scoped BigOperators
open InfoGeometry.OperatorAlgebra.FiniteOperatorFrame

variable {B : Type*} [Ring B] [StarRing B]

variable {ι κ : Type*} [Fintype ι]

/-- Exact deformation of an ordered Hermitian frame contraction. The two
linear terms retain their order over a noncommutative coefficient ring. -/
theorem frameForm_add_expand (S D : Matrix κ ι B) (H : Matrix ι ι B) :
    (S + D) * H * (S + D)ᴴ =
      S * H * Sᴴ + (S * H * Dᴴ + D * H * Sᴴ) + D * H * Dᴴ := by
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Vanishing first variation leaves the exact quadratic defect; it does
not assert preservation of the frame form by a linearized gauge change. -/
theorem frameForm_quadratic_defect (S D : Matrix κ ι B) (H : Matrix ι ι B)
    (hlinear : S * H * Dᴴ + D * H * Sᴴ = 0) :
    (S + D) * H * (S + D)ᴴ - S * H * Sᴴ = D * H * Dᴴ := by
  rw [frameForm_add_expand, hlinear, add_zero]
  abel

/-- Right fiber changes preserve the contraction when they preserve the
reference form. No commutation of frame entries or coefficients is used. -/
theorem frameForm_right_gauge (S : Matrix κ ι B) (H U : Matrix ι ι B)
    (hU : U * H * Uᴴ = H) :
    (S * U) * H * (S * U)ᴴ = S * H * Sᴴ := by
  calc
    _ = S * (U * H * Uᴴ) * Sᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hU]

variable [DecidableEq ι]

/-- The transpose defect of a self-adjoint-entry frame with commuting diagonal
weights is the contracted commutator sum. Individual nonzero commutators
can cancel in this sum. -/
theorem matrixMultiplier_sub_transpose_apply
    (S : Matrix κ ι B) (b : ι → B)
    (hS : ∀ r i, star (S r i) = S r i)
    (hb : ∀ r i, Commute (b i) (S r i)) (r s : κ) :
    matrixMultiplier S b r s - matrixMultiplier S b s r =
      ∑ i, (S r i * S s i - S s i * S r i) * b i := by
  rw [matrixMultiplier_apply, matrixMultiplier_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hS s i, hS r i]
  calc
    _ = S r i * S s i * b i - S s i * S r i * b i := by
      simp only [mul_assoc, (hb s i).eq, (hb r i).eq]
    _ = _ := (sub_mul _ _ _).symm

/-- Symmetry requires vanishing of the whole contracted commutator, rather
than pairwise commutativity of every frame coefficient. -/
theorem matrixMultiplier_symmetric_iff
    (S : Matrix κ ι B) (b : ι → B)
    (hS : ∀ r i, star (S r i) = S r i)
    (hb : ∀ r i, Commute (b i) (S r i)) :
    (∀ r s, matrixMultiplier S b r s = matrixMultiplier S b s r) ↔
      ∀ r s, (∑ i, (S r i * S s i - S s i * S r i) * b i) = 0 := by
  simp only [← matrixMultiplier_sub_transpose_apply S b hS hb, sub_eq_zero]

/-- Star-fixed weights give entrywise Hermitian symmetry without requiring
self-adjoint frame entries. -/
theorem matrixMultiplier_star_entry (S : Matrix κ ι B) (b : ι → B)
    (hb : ∀ i, star (b i) = b i) (r s : κ) :
    star (matrixMultiplier S b r s) = matrixMultiplier S b s r := by
  have h : (matrixMultiplier S b)ᴴ = matrixMultiplier S b := by
    rw [matrixMultiplier_adjoint]
    congr 1
    funext i
    exact hb i
  exact congrArg (fun M : Matrix κ κ B => M s r) h

/-- The unnormalized symmetric entry is self-adjoint. This assertion has
no positivity or nondegeneracy content over a general star ring. -/
theorem matrixMultiplier_symmetric_entry_star (S : Matrix κ ι B) (b : ι → B)
    (hb : ∀ i, star (b i) = b i) (r s : κ) :
    star (matrixMultiplier S b r s + matrixMultiplier S b s r) =
      matrixMultiplier S b r s + matrixMultiplier S b s r := by
  rw [star_add, matrixMultiplier_star_entry S b hb,
    matrixMultiplier_star_entry S b hb, add_comm]

/-- The unnormalized skew entry is anti-self-adjoint. A symplectic or
closed differential form requires additional constructions and hypotheses. -/
theorem matrixMultiplier_skew_entry_star (S : Matrix κ ι B) (b : ι → B)
    (hb : ∀ i, star (b i) = b i) (r s : κ) :
    star (matrixMultiplier S b r s - matrixMultiplier S b s r) =
      -(matrixMultiplier S b r s - matrixMultiplier S b s r) := by
  rw [star_sub, matrixMultiplier_star_entry S b hb,
    matrixMultiplier_star_entry S b hb, neg_sub]

/-- When rational scalar multiplication is available, the normalized
symmetric and skew entries reconstruct the original contraction exactly. -/
theorem matrixMultiplier_entry_split [Module ℚ B]
    (S : Matrix κ ι B) (b : ι → B) (r s : κ) :
    (1 / 2 : ℚ) • (matrixMultiplier S b r s + matrixMultiplier S b s r) +
      (1 / 2 : ℚ) • (matrixMultiplier S b r s - matrixMultiplier S b s r) =
        matrixMultiplier S b r s := by
  rw [smul_add, smul_sub]
  calc
    _ = (1 / 2 : ℚ) • matrixMultiplier S b r s +
        (1 / 2 : ℚ) • matrixMultiplier S b r s := by abel
    _ = ((1 / 2 : ℚ) + 1 / 2) • matrixMultiplier S b r s :=
      (add_smul _ _ _).symm
    _ = _ := by norm_num

/-- Compatible rational scalar multiplication preserves the self-adjoint
parity of the normalized symmetric entry. -/
theorem matrixMultiplier_half_symmetric_star [Module ℚ B] [StarModule ℚ B]
    (S : Matrix κ ι B) (b : ι → B) (hb : ∀ i, star (b i) = b i) (r s : κ) :
    star ((1 / 2 : ℚ) • (matrixMultiplier S b r s + matrixMultiplier S b s r)) =
      (1 / 2 : ℚ) • (matrixMultiplier S b r s + matrixMultiplier S b s r) := by
  rw [star_smul, star_trivial, matrixMultiplier_symmetric_entry_star S b hb]

/-- The normalized skew entry is anti-self-adjoint, with no automatic
identification as a closed or nondegenerate two-form. -/
theorem matrixMultiplier_half_skew_star [Module ℚ B] [StarModule ℚ B]
    (S : Matrix κ ι B) (b : ι → B) (hb : ∀ i, star (b i) = b i) (r s : κ) :
    star ((1 / 2 : ℚ) • (matrixMultiplier S b r s - matrixMultiplier S b s r)) =
      -((1 / 2 : ℚ) • (matrixMultiplier S b r s - matrixMultiplier S b s r)) := by
  rw [star_smul, star_trivial, matrixMultiplier_skew_entry_star S b hb, smul_neg]

/-- Two actual self-adjoint real matrices give a nonsymmetric operator-valued
frame contraction. The nonzero skew term is proved by its `(0,1)` entry. -/
theorem exists_selfAdjoint_frame_with_skew_contraction :
    ∃ S : Matrix (Fin 2) Unit (Matrix (Fin 2) (Fin 2) ℝ),
      (∀ r i, star (S r i) = S r i) ∧
        matrixMultiplier S (fun _ => 1) 0 1 ≠
          matrixMultiplier S (fun _ => 1) 1 0 := by
  let S : Matrix (Fin 2) Unit (Matrix (Fin 2) (Fin 2) ℝ) :=
    fun r _ => if r = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]
  refine ⟨S, ?_, ?_⟩
  · intro r i
    fin_cases r <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      norm_num [S, Matrix.star_apply, Matrix.conjTranspose_apply]
  · intro h
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hleft : matrixMultiplier S (fun _ => 1) 0 1 = A * B := by
      rw [matrixMultiplier_apply]
      ext j k
      fin_cases j <;> fin_cases k <;>
        norm_num [S, A, B, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.transpose_apply, Matrix.vecMul,
          Matrix.vecHead, Matrix.vecTail, Function.swap]
    have hright : matrixMultiplier S (fun _ => 1) 1 0 = B * A := by
      rw [matrixMultiplier_apply]
      ext j k
      fin_cases j <;> fin_cases k <;>
        norm_num [S, A, B, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.transpose_apply, Matrix.vecMul,
          Matrix.vecHead, Matrix.vecTail, Function.swap]
    have hAB : A * B ≠ B * A := by
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul]
    exact hAB (hleft.symm.trans (h.trans hright))

/-- An actual invertible square frame over the noncommutative ring of real
two-by-two matrices. Its upper-right entry is the Hermitian involution
`diag(1,-1)` and its lower-right entry is the Hermitian swap involution.
The inverse has upper-right entry `-A*B`, in that order. -/
def invertibleSelfAdjointFrame :
    (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ))ˣ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  refine {
    val := !![1, A; 0, B]
    inv := !![1, -(A * B); 0, B]
    val_inv := ?_
    inv_val := ?_
  }
  all_goals
    ext i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Every coefficient of the concrete square frame is self-adjoint. The
frame matrix itself need not equal its conjugate transpose. -/
theorem invertibleSelfAdjointFrame_entry_star (r s : Fin 2) :
    star ((invertibleSelfAdjointFrame :
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)) r s) =
        (invertibleSelfAdjointFrame :
          Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)) r s := by
  fin_cases r <;> fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [invertibleSelfAdjointFrame, Matrix.star_apply, Matrix.conjTranspose_apply]

/-- Invertibility does not remove the skew entry of the Hermitian Gram
contraction: the two off-diagonal entries are the distinct products `A*B`
and `B*A` of concrete anticommuting Hermitian involutions. -/
theorem invertibleSelfAdjointFrame_gram_offDiagonal :
    let E : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) :=
      invertibleSelfAdjointFrame
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (E * Eᴴ) 0 1 = A * B ∧ (E * Eᴴ) 1 0 = B * A ∧
      (E * Eᴴ) 0 1 ≠ (E * Eᴴ) 1 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invertibleSelfAdjointFrame, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.star_apply,
        Matrix.transpose_apply, Matrix.vecMul, vecMul_transpose, Matrix.vecMul_apply_eq_sum,
        Matrix.mulVec_apply_eq_sum]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invertibleSelfAdjointFrame, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.star_apply,
        Matrix.transpose_apply, Matrix.vecMul, vecMul_transpose, Matrix.vecMul_apply_eq_sum,
        Matrix.mulVec_apply_eq_sum]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [invertibleSelfAdjointFrame, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.star_apply,
      vecMul_transpose, Matrix.mulVec, Matrix.mulVec_apply_eq_sum] at h01


/-- The upper-right and lower-right coefficients of the actual invertible
frame do not commute. The witness is extracted from its proved Gram entries,
so it uses the same self-adjoint coefficients as the frame construction. -/
theorem invertibleSelfAdjointFrame_noncommuting_coefficients :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A * B ≠ B * A ∧
        A = (invertibleSelfAdjointFrame :
          Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ∧
        B = (invertibleSelfAdjointFrame :
          Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)) 1 1 := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], ?_, rfl, rfl⟩
  have hGram := invertibleSelfAdjointFrame_gram_offDiagonal
  dsimp only at hGram
  intro h
  exact hGram.2.2 (hGram.1.trans (h.trans hGram.2.1.symm))

/-- The same invertible frame fails to be normal: it does not commute with
its adjoint. The `(0,0)` coefficient of the two outer products is `2` versus
`1`, respectively, as witnessed by the `(0,0)` entry of those coefficients. -/
theorem invertibleSelfAdjointFrame_noncommuting_adjoint :
    ∃ E F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ),
      E * F ≠ F * E ∧
        E = (invertibleSelfAdjointFrame :
          Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)) ∧ F = Eᴴ := by
  refine ⟨(invertibleSelfAdjointFrame :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)),
    (invertibleSelfAdjointFrame :
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ))ᴴ, ?_, rfl, rfl⟩
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) => M 0 0 0 0) h
  norm_num [invertibleSelfAdjointFrame, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.star_apply,
    Matrix.transpose_apply, vecMul_transpose, Matrix.vecMul_apply_eq_sum,
    Matrix.mulVec_apply_eq_sum, Matrix.one_apply] at h00

end InfoGeometry.OperatorAlgebra.DeformedFrameForms

#print axioms InfoGeometry.OperatorAlgebra.DeformedFrameForms.frameForm_add_expand
#print axioms InfoGeometry.OperatorAlgebra.DeformedFrameForms.matrixMultiplier_symmetric_iff
#print axioms InfoGeometry.OperatorAlgebra.DeformedFrameForms.invertibleSelfAdjointFrame_gram_offDiagonal
