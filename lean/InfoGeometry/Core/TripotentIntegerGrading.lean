/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.TripotentEigenspaces
import InfoGeometry.OperatorAlgebra.PeirceSpine.TripotentSuperbracket
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The native integer grading of a tripotent algebra

The existing `adGrade S k` family is a Mathlib internal direct sum and graded
algebra when `S³ = S`. No second grade carrier is introduced. The signed
bracket has a uniform integer formulation, including intermediate weights
outside `[-2,2]`; those components are the zero submodule.
-/

noncomputable section

namespace InfoGeometry.Core.TripotentAdjoint

open InfoGeometry.Physics.Algebra
open InfoGeometry.Algebra.SupergradedBracket
open InfoGeometry.OperatorAlgebra.PeirceSpine
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The existing integer eigenspaces are multiplicatively graded, even without
tripotence. -/
instance adGradeGradedMonoid (S : A) : SetLike.GradedMonoid (adGrade S) where
  one_mem := by simp [mem_adGrade_iff, adOp]
  mul_mem := by
    intro i j X Y hX hY
    exact mul_mem_adGrade_add hX hY

/-- Distinct integer adjoint eigenspaces are independent. -/
theorem adGrade_iSupIndep (S : A) : iSupIndep (adGrade S) := by
  have hf : adGrade S = fun k : ℤ => (LieAlgebra.ad ℝ A S).eigenspace (k : ℝ) :=
    funext (adGrade_eq_eigenspace S)
  rw [hf]
  exact (LieAlgebra.ad ℝ A S).eigenspaces_iSupIndep.comp
    (Int.cast_injective (α := ℝ))

/-- An integer outside the five existing labels has zero grade. -/
theorem adGrade_eq_bot_of_not_mem {S : A} (hS : S * S * S = S) {k : ℤ}
    (hk : k ∉ Set.range fiveGradeValue) : adGrade S k = ⊥ := by
  rw [adGrade_eq_eigenspace]
  apply eigenspace_eq_bot_of_not_mem_fiveGradeValue hS
  rintro ⟨j, hj⟩
  apply hk
  exact ⟨j, Int.cast_injective hj⟩

/-- The native integer grading is supported on the closed interval `[-2,2]`. -/
theorem adGrade_eq_bot_of_outside {S : A} (hS : S * S * S = S) {k : ℤ}
    (hk : k < -2 ∨ 2 < k) : adGrade S k = ⊥ := by
  apply adGrade_eq_bot_of_not_mem hS
  rintro ⟨j, rfl⟩
  cases j <;> norm_num [fiveGradeValue] at hk

/-- The old finite projector ranges are exactly the corresponding integer grades. -/
theorem fiveGradeRange_eq_adGrade {S : A} (hS : S * S * S = S) (k : FiveGrade) :
    fiveGradeRange S k = adGrade S (fiveGradeValue k) := by
  rw [fiveGradeRange_eq_eigenspace hS, adGrade_eq_eigenspace]

/-- Compatibility orientation for clients that state the integer grade first. -/
theorem adGrade_fiveGradeValue {S : A} (hS : S * S * S = S) (k : FiveGrade) :
    adGrade S (fiveGradeValue k) = fiveGradeRange S k :=
  (fiveGradeRange_eq_adGrade hS k).symm

/-- Five-component reconstruction proves that the integer eigenspaces span
the entire algebra. -/
theorem iSup_adGrade_eq_top {S : A} (hS : S * S * S = S) :
    (⨆ k : ℤ, adGrade S k) = ⊤ := by
  apply top_unique
  intro x _
  have hm (k : FiveGrade) :
      fiveGradeProjector S k x ∈ ⨆ j : ℤ, adGrade S j := by
    apply (le_iSup (adGrade S) (fiveGradeValue k))
    rw [← fiveGradeRange_eq_adGrade hS]
    exact ⟨x, rfl⟩
  have hrec := fiveGrade_recompose_decompose S x
  change fiveGradeProjector S .negTwo x + fiveGradeProjector S .negOne x +
    fiveGradeProjector S .zero x + fiveGradeProjector S .posOne x +
    fiveGradeProjector S .posTwo x = x at hrec
  rw [← hrec]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hm .negTwo) (hm .negOne)) (hm .zero)) (hm .posOne))
    (hm .posTwo)

/-- Compatibility name for the spanning theorem. -/
theorem adGrade_iSup_eq_top {S : A} (hS : S * S * S = S) :
    (⨆ k : ℤ, adGrade S k) = ⊤ := iSup_adGrade_eq_top hS

/-- The original algebra is the native internal direct sum of its integer grades. -/
theorem adGrade_isInternal {S : A} (hS : S * S * S = S) :
    DirectSum.IsInternal (adGrade S) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (adGrade_iSupIndep S) (iSup_adGrade_eq_top hS)

/-- A genuine Mathlib graded-algebra structure on the existing integer family. -/
@[instance_reducible]
def adGradeGradedAlgebra {S : A} (hS : S * S * S = S) : GradedAlgebra (adGrade S) :=
  (adGrade_isInternal hS).gradedAlgebra

/-- Decomposition preserves the original associative multiplication and unit. -/
def adGradeDecomposeAlgEquiv {S : A} (hS : S * S * S = S) :
    A ≃ₐ[ℝ] DirectSum ℤ (fun k => adGrade S k) :=
  (adGrade_isInternal hS).coeAlgEquiv.symm

/-- Compatibility name with the direct sum equivalence oriented toward `A`. -/
def tripotentIntegerGradedAlgebra {S : A} (hS : S * S * S = S) :
    GradedAlgebra (adGrade S) := adGradeGradedAlgebra hS

def tripotentIntegerDirectSumEquiv {S : A} (hS : S * S * S = S) :
    (⨁ k : ℤ, adGrade S k) ≃ₐ[ℝ] A := (adGrade_isInternal hS).coeAlgEquiv

/-- Integer degree modulo two, with negative odd integers also odd. -/
def integerGradeParity (k : ℤ) : Bool := decide (k % 2 = 1)

theorem integerGradeParity_add (i j : ℤ) :
    integerGradeParity (i + j) = (integerGradeParity i ^^ integerGradeParity j) := by
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    simp [integerGradeParity, Int.add_emod, hi, hj, Bool.xor]

/-- The integer parity agrees with the existing middle-projector involution. -/
theorem parityConj_projZero_of_mem_adGrade {S X : A}
    (hS : S * S * S = S) {k : ℤ} (hX : X ∈ adGrade S k) :
    parityConj (projZero S) X = if integerGradeParity k then -X else X := by
  by_cases hk : k ∈ Set.range fiveGradeValue
  · obtain ⟨j, rfl⟩ := hk
    rw [← fiveGradeRange_eq_adGrade hS] at hX
    simpa only [integerGradeParity, ← fiveGradeParity_eq_mod_two] using
      parityConj_projZero_eq_fiveGradeParity hS j hX
  · rw [adGrade_eq_bot_of_not_mem hS hk, Submodule.mem_bot] at hX
    simp [hX, parityConj]

/-- The signed associative bracket lands in the summed integer grade. -/
theorem superBracket_mem_adGrade {S X Y : A} {i j : ℤ}
    (hX : X ∈ adGrade S i) (hY : Y ∈ adGrade S j) :
    superBracket (integerGradeParity i) (integerGradeParity j) X Y ∈
      adGrade S (i + j) := by
  have hXY := mul_mem_adGrade_add hX hY
  have hYX : Y * X ∈ adGrade S (i + j) := by
    simpa only [add_comm] using mul_mem_adGrade_add hY hX
  unfold superBracket anticommutator InfoGeometry.Algebra.SupergradedBracket.commutator
  split_ifs
  · exact (adGrade S (i + j)).add_mem hXY hYX
  · exact (adGrade S (i + j)).sub_mem hXY hYX

/-- Homogeneous signed bracket, with no finite-label sum premise. -/
def adGradeSuperBracket {S : A} {i j : ℤ}
    (X : adGrade S i) (Y : adGrade S j) : adGrade S (i + j) :=
  ⟨superBracket (integerGradeParity i) (integerGradeParity j) (X : A) (Y : A),
    superBracket_mem_adGrade X.property Y.property⟩

/-- Uniform signed Jacobi for the integer grading. The equality is in the
ambient algebra so associative reindexing needs no artificial casts. -/
theorem adGradeSuperBracket_jacobi {S : A} {i j k : ℤ}
    (X : adGrade S i) (Y : adGrade S j) (Z : adGrade S k) :
    gradedSign (R := ℝ) (integerGradeParity i) (integerGradeParity k) •
        (adGradeSuperBracket X (adGradeSuperBracket Y Z) : A) +
      gradedSign (R := ℝ) (integerGradeParity j) (integerGradeParity i) •
        (adGradeSuperBracket Y (adGradeSuperBracket Z X) : A) +
      gradedSign (R := ℝ) (integerGradeParity k) (integerGradeParity j) •
        (adGradeSuperBracket Z (adGradeSuperBracket X Y) : A) = 0 := by
  have h := superBracket_superJacobi (R := ℝ) (integerGradeParity i)
    (integerGradeParity j) (integerGradeParity k) (X : A) (Y : A) (Z : A)
  rw [← integerGradeParity_add j k, ← integerGradeParity_add k i,
    ← integerGradeParity_add i j] at h
  exact h

/-- Opposite integer degrees multiply into the degree-zero centralizer. -/
theorem opposite_degree_product_commute {S X Y : A} {k : ℤ}
    (hX : X ∈ adGrade S k) (hY : Y ∈ adGrade S (-k)) : Commute S (X * Y) := by
  have h := mul_mem_adGrade_add hX hY
  rw [add_neg_cancel, mem_adGrade_iff] at h
  change S * (X * Y) = (X * Y) * S
  simpa only [Int.cast_zero, zero_smul, adOp, sub_eq_zero] using h

/-- A nonzero obstruction can only occupy one of the five tripotent grades. -/
theorem nonzero_superBracket_fiveGrade_sum {S X Y : A} {i j : ℤ}
    (hS : S * S * S = S) (hX : X ∈ adGrade S i) (hY : Y ∈ adGrade S j)
    (hne : superBracket (integerGradeParity i) (integerGradeParity j) X Y ≠ 0) :
    i + j ∈ Set.range fiveGradeValue := by
  by_contra hnot
  have hm := superBracket_mem_adGrade hX hY
  rw [adGrade_eq_bot_of_not_mem hS hnot, Submodule.mem_bot] at hm
  exact hne hm

/-- For a tripotent grading the signed obstruction vanishes whenever its
formal grade is outside `[-2,2]`.  Higher grades are not independently
introduced: the tripotence obstruction kills them. -/
theorem superBracket_eq_zero_of_sum_outside {S X Y : A} {i j : ℤ}
    (hS : S * S * S = S) (hX : X ∈ adGrade S i) (hY : Y ∈ adGrade S j)
    (hij : i + j < -2 ∨ 2 < i + j) :
    superBracket (integerGradeParity i) (integerGradeParity j) X Y = 0 := by
  have hm := superBracket_mem_adGrade hX hY
  rw [adGrade_eq_bot_of_outside hS hij, Submodule.mem_bot] at hm
  exact hm

/-- The grade `+2` obstruction against a grade `+1` element is forced to
vanish: grade `+3` is outside the tripotent support. -/
theorem grade_two_grade_one_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S 2) (hY : Y ∈ adGrade S 1) :
    superBracket (integerGradeParity 2) (integerGradeParity 1) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- The dual grade `-2` obstruction against grade `-1` is also zero. -/
theorem grade_neg_two_grade_neg_one_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S (-2)) (hY : Y ∈ adGrade S (-1)) :
    superBracket (integerGradeParity (-2)) (integerGradeParity (-1)) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- A nonzero grade `+1`/`+1` obstruction necessarily lands in the existing
grade `+2`; no new carrier is added. -/
theorem grade_one_obstruction_mem_two {S X Y : A}
    (hX : X ∈ adGrade S 1) (hY : Y ∈ adGrade S 1) :
    superBracket (integerGradeParity 1) (integerGradeParity 1) X Y ∈ adGrade S 2 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- Opposite grade-one obstruction is grade zero: the obstruction itself is
the conserved symmetry generator. -/
theorem opposite_grade_one_obstruction_mem_zero {S X Y : A}
    (hX : X ∈ adGrade S 1) (hY : Y ∈ adGrade S (-1)) :
    superBracket (integerGradeParity 1) (integerGradeParity (-1)) X Y ∈ adGrade S 0 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- A grade `+2` obstruction against grade `-1` lands back in grade `+1`;
the obstruction does not create a new label outside the five-grade range. -/
theorem grade_two_neg_one_obstruction_mem_one {S X Y : A}
    (hX : X ∈ adGrade S 2) (hY : Y ∈ adGrade S (-1)) :
    superBracket (integerGradeParity 2) (integerGradeParity (-1)) X Y ∈ adGrade S 1 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- The top-grade obstruction against the bottom grade is grade zero. -/
theorem grade_two_neg_two_obstruction_mem_zero {S X Y : A}
    (hX : X ∈ adGrade S 2) (hY : Y ∈ adGrade S (-2)) :
    superBracket (integerGradeParity 2) (integerGradeParity (-2)) X Y ∈ adGrade S 0 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- The reverse ordered top/bottom pair also lands in grade zero. -/
theorem grade_neg_two_grade_two_obstruction_mem_zero {S X Y : A}
    (hX : X ∈ adGrade S (-2)) (hY : Y ∈ adGrade S 2) :
    superBracket (integerGradeParity (-2)) (integerGradeParity 2) X Y ∈ adGrade S 0 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- A grade `-2` obstruction against grade `+1` lands in grade `-1`. -/
theorem grade_neg_two_grade_one_obstruction_mem_neg_one {S X Y : A}
    (hX : X ∈ adGrade S (-2)) (hY : Y ∈ adGrade S 1) :
    superBracket (integerGradeParity (-2)) (integerGradeParity 1) X Y ∈ adGrade S (-1) := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- Reverse grade-one pair also lands in grade zero. -/
theorem opposite_grade_one_obstruction_mem_zero_rev {S X Y : A}
    (hX : X ∈ adGrade S (-1)) (hY : Y ∈ adGrade S 1) :
    superBracket (integerGradeParity (-1)) (integerGradeParity 1) X Y ∈ adGrade S 0 := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- Two grade `-1` obstructions generate grade `-2`, the negative memory. -/
theorem grade_neg_one_obstruction_mem_neg_two {S X Y : A}
    (hX : X ∈ adGrade S (-1)) (hY : Y ∈ adGrade S (-1)) :
    superBracket (integerGradeParity (-1)) (integerGradeParity (-1)) X Y ∈ adGrade S (-2) := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- The top-grade self obstruction vanishes: grade `+4` is outside the
tripotent support. -/
theorem grade_two_grade_two_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S 2) (hY : Y ∈ adGrade S 2) :
    superBracket (integerGradeParity 2) (integerGradeParity 2) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- The bottom-grade self obstruction vanishes: grade `-4` is outside the
tripotent support. -/
theorem grade_neg_two_grade_neg_two_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S (-2)) (hY : Y ∈ adGrade S (-2)) :
    superBracket (integerGradeParity (-2)) (integerGradeParity (-2)) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- Ordered top-then-odd obstruction vanishes: grade `+3` is outside support. -/
theorem grade_one_grade_two_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S 1) (hY : Y ∈ adGrade S 2) :
    superBracket (integerGradeParity 1) (integerGradeParity 2) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- Ordered bottom-then-odd obstruction vanishes: grade `-3` is outside support. -/
theorem grade_neg_one_grade_neg_two_obstruction_zero {S X Y : A}
    (hS : S * S * S = S) (hX : X ∈ adGrade S (-1)) (hY : Y ∈ adGrade S (-2)) :
    superBracket (integerGradeParity (-1)) (integerGradeParity (-2)) X Y = 0 := by
  exact superBracket_eq_zero_of_sum_outside hS hX hY (by norm_num)

/-- Full closure law for signed obstructions: the formal sum grade either is
one of the five existing grades, or the obstruction vanishes. -/
theorem superBracket_mem_or_zero_of_tripotent {S X Y : A} {i j : ℤ}
    (hS : S * S * S = S) (hX : X ∈ adGrade S i) (hY : Y ∈ adGrade S j) :
    (i + j ∈ Set.range fiveGradeValue →
      superBracket (integerGradeParity i) (integerGradeParity j) X Y ∈ adGrade S (i + j)) ∧
    (i + j ∉ Set.range fiveGradeValue →
      superBracket (integerGradeParity i) (integerGradeParity j) X Y = 0) := by
  constructor
  · intro _
    exact superBracket_mem_adGrade hX hY
  · intro hnot
    have hm := superBracket_mem_adGrade hX hY
    rw [adGrade_eq_bot_of_not_mem hS hnot, Submodule.mem_bot] at hm
    exact hm

/-- The homogeneous obstruction carries the same dichotomy on grade elements. -/
theorem adGradeSuperBracket_mem_or_zero_of_tripotent {S : A} {i j : ℤ}
    (hS : S * S * S = S) (X : adGrade S i) (Y : adGrade S j) :
    (i + j ∈ Set.range fiveGradeValue → (adGradeSuperBracket X Y : A) ∈ adGrade S (i + j)) ∧
    (i + j ∉ Set.range fiveGradeValue → (adGradeSuperBracket X Y : A) = 0) := by
  simpa [adGradeSuperBracket] using
    (superBracket_mem_or_zero_of_tripotent hS X.property Y.property)

/-- Grade zero acts on every grade without changing it. -/
theorem grade_zero_obstruction_preserves_grade {S X Y : A} {k : ℤ}
    (hX : X ∈ adGrade S 0) (hY : Y ∈ adGrade S k) :
    superBracket (integerGradeParity 0) (integerGradeParity k) X Y ∈ adGrade S k := by
  simpa using (superBracket_mem_adGrade hX hY)

/-- The same preservation law with grade zero on the right. -/
theorem grade_obstruction_with_zero_preserves_grade {S X Y : A} {k : ℤ}
    (hX : X ∈ adGrade S k) (hY : Y ∈ adGrade S 0) :
    superBracket (integerGradeParity k) (integerGradeParity 0) X Y ∈ adGrade S k := by
  simpa using (superBracket_mem_adGrade hX hY)

end InfoGeometry.Core.TripotentAdjoint
