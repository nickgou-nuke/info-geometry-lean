/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Core.TripotentIntegerGrading
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
set_option autoImplicit false

/-!
# The horizon boost as a concrete tripotent and its native five-grading

This module specializes the repository's existing tripotent/adjoint-grading
machinery to the actual `K3` matrix.  The three polynomial spectral projectors
are exactly the existing horizon projectors `P1`, `P0`, and `P2`.  On the
operator carrier `M₄(ℝ)`, the existing five-grade projectors are thereby
identified with the nine-block Peirce decomposition grouped by adjoint weight.
No new grading carrier or assumed projector laws are introduced.
-/

noncomputable section

namespace InfoGeometry.Canonical.LoxodromicTripotentFiveGrading

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Physics.Algebra
open InfoGeometry.Core.TripotentAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The boost generator is a tripotent in the associative matrix algebra. -/
theorem K3_trip : K3 * K3 * K3 = K3 := boost_algebra.2.2

/-- The positive polynomial tripotent projector is the outgoing null-line
projector. -/
theorem projPos_K3_eq_P1 : projPos K3 = P1 := by
  have hK := boost_algebra.1
  have hK2 := boost_algebra.2.1
  have hsum : K3 * K3 + K3 = (2 : ℝ) • P1 := by
    rw [hK2, hK]
    module
  rw [projPos, hsum, smul_smul]
  norm_num

/-- The zero polynomial tripotent projector is the rank-two horizon screen. -/
theorem projZero_K3_eq_P0 : projZero K3 = P0 := by
  rw [projZero, boost_algebra.2.1]
  have hsum := projectors_sum_one
  rw [← hsum]
  noncomm_ring

/-- The negative polynomial tripotent projector is the ingoing null-line
projector. -/
theorem projNeg_K3_eq_P2 : projNeg K3 = P2 := by
  have hK := boost_algebra.1
  have hK2 := boost_algebra.2.1
  have hsub : K3 * K3 - K3 = (2 : ℝ) • P2 := by
    rw [hK2, hK]
    module
  rw [projNeg, hsub, smul_smul]
  norm_num

/-- Polynomial identity `P₀ = I - K₃²`, reusing the tripotent projector. -/
theorem P0_eq_one_sub_K3_sq : P0 = 1 - K3 * K3 := by
  rw [← projZero_K3_eq_P0, projZero]

/-- The horizon screen is the intrinsic zero-mode space of the longitudinal
boost: its projector range equals the boost kernel. -/
theorem K3_screen_range_eq_kernel :
    LinearMap.range (Matrix.toLin' P0) = LinearMap.ker (Matrix.toLin' K3) := by
  rw [P0_eq_one_sub_K3_sq]
  have hK : K3 * ((1 : Matrix (Fin 4) (Fin 4) ℝ) - K3 * K3) = 0 := by
    calc
      K3 * (1 - K3 * K3) = K3 - K3 * K3 * K3 := by simp [mul_sub, mul_assoc]
      _ = 0 := by rw [K3_trip]; simp
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    change Matrix.toLin' K3 (Matrix.toLin' (1 - K3 * K3) y) = 0
    rw [← Matrix.toLin'_mul_apply, hK]
    simp
  · intro x hx
    refine ⟨x, ?_⟩
    have hlin : Matrix.toLin' (1 - K3 * K3) =
        LinearMap.id - Matrix.toLin' (K3 * K3) := by simp
    rw [hlin]
    change x - Matrix.toLin' (K3 * K3) x = x
    rw [Matrix.toLin'_mul_apply, hx]
    simp

/-- Finite-dimensional rank/trace identity for idempotent real matrices. -/
private theorem finrank_range_eq_trace_of_idempotent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = A) :
    (Module.finrank ℝ (LinearMap.range (Matrix.toLin' A)) : ℝ) = Matrix.trace A := by
  let P : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' A
  have hProj : LinearMap.IsProj (LinearMap.range P) P := by
    refine ⟨fun v => ⟨v, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    change Matrix.toLin' A (Matrix.toLin' A w) = Matrix.toLin' A w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA]
  have hTrP : LinearMap.trace ℝ (Fin n → ℝ) P =
      (Module.finrank ℝ (LinearMap.range P) : ℝ) := hProj.trace
  have hTrMat : LinearMap.trace ℝ (Fin n → ℝ) P = Matrix.trace A := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)) P]
    congr 1
    ext i j
    simp [P, Matrix.mulVec_single]
  rw [← hTrP, hTrMat]

/-- The outgoing null eigenspace of the vector boost has dimension one. -/
theorem P1_range_finrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' P1)) = 1 := by
  have h := finrank_range_eq_trace_of_idempotent P1 projectors_idempotent.1
  have ht := projectors_traces.1
  exact Nat.cast_injective (R := ℝ) (by simpa using h.trans ht)

/-- The ingoing null eigenspace of the vector boost has dimension one. -/
theorem P2_range_finrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' P2)) = 1 := by
  have h := finrank_range_eq_trace_of_idempotent P2 projectors_idempotent.2.1
  have ht := projectors_traces.2.1
  exact Nat.cast_injective (R := ℝ) (by simpa using h.trans ht)

/-- The zero-boost screen eigenspace has dimension two. -/
theorem P0_range_finrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' P0)) = 2 := by
  have h := finrank_range_eq_trace_of_idempotent P0 projectors_idempotent.2.2
  have ht := projectors_traces.2.2
  exact Nat.cast_injective (R := ℝ) (by simpa using h.trans ht)

/-- The transverse generator induces a real complex structure on the
boost-zero screen: its square is minus the identity on the projector range. -/
theorem J3_squared_eq_neg_on_screen (x : Fin 4 → ℝ)
    (hx : x ∈ LinearMap.range (Matrix.toLin' P0)) :
    Matrix.toLin' J3 (Matrix.toLin' J3 x) = -x := by
  rcases hx with ⟨y, rfl⟩
  rw [← Matrix.toLin'_mul_apply, spin_algebra.1]
  simp [projectors_idempotent.2.2]

/-- The native integer grading support and direct-sum theorem apply to the
concrete horizon boost. -/
theorem K3_adGrade_isInternal : DirectSum.IsInternal (adGrade K3) :=
  adGrade_isInternal K3_trip

/-- Native Mathlib eigenspace identification for every concrete boost grade. -/
theorem K3_adGrade_eq_eigenspace (k : ℤ) :
    adGrade K3 k = (LieAlgebra.ad ℝ (Matrix (Fin 4) (Fin 4) ℝ) K3).eigenspace (k : ℝ) :=
  adGrade_eq_eigenspace K3 k

/-- The two extreme grade-`-2` operators are exactly the `P₂ X P₁` corner. -/
theorem K3_grade_negTwo_apply (X : Matrix (Fin 4) (Fin 4) ℝ) :
    fiveGradeProjector K3 .negTwo X = P2 * X * P1 := by
  simp [fiveGradeProjector, gradeNegTwoProjector, jointPeirceProjector_apply,
    peirceProjector, projNeg_K3_eq_P2, projPos_K3_eq_P1, mul_assoc]

/-- The adjoint grade `-1` is the sum of corners `P₀ X P₁` and `P₂ X P₀`. -/
theorem K3_grade_negOne_apply (X : Matrix (Fin 4) (Fin 4) ℝ) :
    fiveGradeProjector K3 .negOne X = P0 * X * P1 + P2 * X * P0 := by
  simp [fiveGradeProjector, gradeNegOneProjector, jointPeirceProjector_apply,
    peirceProjector, projNeg_K3_eq_P2, projZero_K3_eq_P0,
    projPos_K3_eq_P1, mul_assoc]

/-- The adjoint grade zero consists of the three diagonal Peirce corners. -/
theorem K3_grade_zero_apply (X : Matrix (Fin 4) (Fin 4) ℝ) :
    fiveGradeProjector K3 .zero X = P1 * X * P1 + P0 * X * P0 + P2 * X * P2 := by
  simp [fiveGradeProjector, gradeZeroProjector, jointPeirceProjector_apply,
    peirceProjector, projNeg_K3_eq_P2, projZero_K3_eq_P0,
    projPos_K3_eq_P1, mul_assoc]

/-- The adjoint grade `+1` is the sum of corners `P₁ X P₀` and `P₀ X P₂`. -/
theorem K3_grade_posOne_apply (X : Matrix (Fin 4) (Fin 4) ℝ) :
    fiveGradeProjector K3 .posOne X = P1 * X * P0 + P0 * X * P2 := by
  simp [fiveGradeProjector, gradePosOneProjector, jointPeirceProjector_apply,
    peirceProjector, projNeg_K3_eq_P2, projZero_K3_eq_P0,
    projPos_K3_eq_P1, mul_assoc]

/-- The extreme grade `+2` operators are exactly the `P₁ X P₂` corner. -/
theorem K3_grade_posTwo_apply (X : Matrix (Fin 4) (Fin 4) ℝ) :
    fiveGradeProjector K3 .posTwo X = P1 * X * P2 := by
  simp [fiveGradeProjector, gradePosTwoProjector, jointPeirceProjector_apply,
    peirceProjector, projNeg_K3_eq_P2, projPos_K3_eq_P1, mul_assoc]

end InfoGeometry.Canonical.LoxodromicTripotentFiveGrading
