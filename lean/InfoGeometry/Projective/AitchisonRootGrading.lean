/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Probability.AitchisonFinite
import InfoGeometry.Core.TripotentAdjoint
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Centered log ratios as diagonal Cartan matrices

The trace pairing gives the finite Aitchison pairing. The native adjoint
weights are log ratios. A specified ternary axis is an arc of the Veronese
conic and its unit parameter gives the tripotent five-grade decomposition
on the full algebra of three by three real matrices.
-/

noncomputable section

namespace InfoGeometry.Projective.AitchisonRootGrading

open InfoGeometry.Probability.AitchisonFinite
open InfoGeometry.Physics.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {n : ℕ}

/-- Embed a positive composition into the trace-free diagonal subspace. -/
def cartan (p : PositiveSimplex n) (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (clr p hn)

@[simp] theorem trace_cartan (p : PositiveSimplex n) (hn : 0 < n) :
    Matrix.trace (cartan p hn) = 0 := by
  simp [cartan, Matrix.trace, sum_clr]

theorem trace_cartan_mul (p q : PositiveSimplex n) (hn : 0 < n) :
    Matrix.trace (cartan p hn * cartan q hn) =
      InfoGeometry.Probability.AitchisonFinite.inner p q hn := by
  rw [cartan, cartan, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace, InfoGeometry.Probability.AitchisonFinite.inner]

theorem cartan_injective (hn : 0 < n) :
    Function.Injective (fun p : PositiveSimplex n => cartan p hn) := by
  intro p q h
  have hc : clr p hn = clr q hn := by
    funext i
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h
    simpa [cartan] using he
  calc
    p = softmax n (clr p hn) hn := (softmax_clr p hn).symm
    _ = softmax n (clr q hn) hn := by rw [hc]
    _ = q := softmax_clr q hn

/-- Each entry is acted on by its own root. -/
theorem cartan_ad_apply (p : PositiveSimplex n) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (LieAlgebra.ad ℝ (Matrix (Fin n) (Fin n) ℝ) (cartan p hn) X) i j =
      Real.log (p.1 i / p.1 j) * X i j := by
  change (cartan p hn * X - X * cartan p hn) i j = _
  rw [Matrix.sub_apply, cartan, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ← clr_sub_eq_log_ratio p hn i j]
  ring

theorem cartan_ad_single (p : PositiveSimplex n) (hn : 0 < n) (i j : Fin n) :
    LieAlgebra.ad ℝ (Matrix (Fin n) (Fin n) ℝ) (cartan p hn)
      (Matrix.single i j 1) =
      Real.log (p.1 i / p.1 j) • Matrix.single i j 1 := by
  ext a b
  rw [cartan_ad_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      rfl
    · simp [hj]
  · simp [hi]

private theorem single_one_ne_zero (i j : Fin n) :
    (Matrix.single i j (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
  intro h
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) h
  simp at he

theorem cartan_hasEigenvector (p : PositiveSimplex n) (hn : 0 < n) (i j : Fin n) :
    (LieAlgebra.ad ℝ (Matrix (Fin n) (Fin n) ℝ) (cartan p hn)).HasEigenvector
      (Real.log (p.1 i / p.1 j)) (Matrix.single i j 1) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (cartan_ad_single p hn i j), single_one_ne_zero i j⟩

end General

def weights : Fin 3 → ℝ := ![1, 0, -1]

theorem sum_weights : ∑ i, weights i = 0 := by
  norm_num [Fin.sum_univ_three, weights]

def distinguishedComposition : PositiveSimplex 3 := softmax 3 weights (by decide)

theorem clr_distinguishedComposition (i : Fin 3) :
    clr distinguishedComposition (by decide) i = weights i :=
  clr_softmax_centered weights (by decide) sum_weights i

def distinguishedCartan : Matrix (Fin 3) (Fin 3) ℝ :=
  cartan distinguishedComposition (by decide)

theorem distinguishedCartan_eq_diagonal :
    distinguishedCartan = Matrix.diagonal weights := by
  exact congrArg Matrix.diagonal (funext clr_distinguishedComposition)

/-- A symmetric ternary embedding of one log ratio. -/
def axisComposition (t : ℝ) : PositiveSimplex 3 :=
  softmax 3 (fun i => t * weights i) (by decide)

theorem clr_axisComposition (t : ℝ) (i : Fin 3) :
    clr (axisComposition t) (by decide) i = t * weights i := by
  have hs : ∑ j, t * weights j = 0 := by
    rw [← Finset.mul_sum, sum_weights, mul_zero]
  exact clr_softmax_centered (fun j => t * weights j) (by decide) hs i

theorem cartan_axisComposition (t : ℝ) :
    cartan (axisComposition t) (by decide) = t • distinguishedCartan := by
  rw [distinguishedCartan_eq_diagonal]
  ext i j
  by_cases h : i = j <;> simp [cartan, Matrix.diagonal, h, clr_axisComposition]

theorem axis_log_ratio (t : ℝ) (i j : Fin 3) :
    Real.log ((axisComposition t).1 i / (axisComposition t).1 j) =
      t * (weights i - weights j) := by
  rw [← clr_sub_eq_log_ratio (axisComposition t) (by decide) i j,
    clr_axisComposition, clr_axisComposition, mul_sub]

/-- Shifting the three logits expresses the axis by normalized quadratic monomials. -/
theorem axisComposition_monomial_coordinates (t : ℝ) :
    (axisComposition t).val =
      fun i : Fin 3 => ![Real.exp t ^ 2, Real.exp t, 1] i /
        (Real.exp t ^ 2 + Real.exp t + 1) := by
  have hs := softmax_uniform_shift (fun i : Fin 3 => t * weights i) t
    (by decide : 0 < 3)
  change (softmax 3 (fun i => t * weights i) (by decide)).val = _
  rw [← hs]
  funext i
  rw [softmax_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [weights, Real.exp_add, pow_two]

/-- The selected positive axis satisfies the quadratic Veronese equation. -/
theorem axisComposition_veronese (t : ℝ) :
    (axisComposition t).val 0 * (axisComposition t).val 2 =
      ((axisComposition t).val 1) ^ 2 := by
  simp [axisComposition_monomial_coordinates, pow_two, div_eq_mul_inv]
  ring

theorem axis_ad_single (t : ℝ) (i j : Fin 3) :
    LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
        (cartan (axisComposition t) (by decide)) (Matrix.single i j 1) =
      (t * (weights i - weights j)) • Matrix.single i j 1 := by
  rw [cartan_ad_single, axis_log_ratio]

@[simp] theorem trace_distinguishedCartan : Matrix.trace distinguishedCartan = 0 :=
  trace_cartan distinguishedComposition (by decide)

theorem distinguishedCartan_tripotent :
    distinguishedCartan * distinguishedCartan * distinguishedCartan =
      distinguishedCartan := by
  rw [distinguishedCartan_eq_diagonal]
  simp only [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [weights]

/-- The existing five-range decomposition has a compositional instance. -/
def distinguishedFiveGradeEquiv :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] FiveGradeCoordinates distinguishedCartan :=
  tripotentFiveGradeLinearEquiv distinguishedCartan distinguishedCartan_tripotent

theorem distinguished_ad_quintic :
    LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan ^ 5 -
      (5 : ℝ) • LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan ^ 3 +
      (4 : ℝ) • LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan = 0 :=
  InfoGeometry.Core.TripotentAdjoint.ad_quintic distinguishedCartan_tripotent

theorem distinguished_log_ratio (i j : Fin 3) :
    Real.log (distinguishedComposition.1 i / distinguishedComposition.1 j) =
      weights i - weights j := by
  rw [← clr_sub_eq_log_ratio distinguishedComposition (by decide) i j]
  rw [clr_distinguishedComposition, clr_distinguishedComposition]

theorem distinguished_ad_single (i j : Fin 3) :
    LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan
        (Matrix.single i j 1) =
      (weights i - weights j) • Matrix.single i j 1 := by
  simpa only [distinguishedCartan, distinguished_log_ratio] using
    cartan_ad_single distinguishedComposition (by decide) i j

theorem distinguished_hasEigenvector (i j : Fin 3) :
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      (weights i - weights j) (Matrix.single i j 1) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (distinguished_ad_single i j),
    single_one_ne_zero i j⟩

/-- The eigenspace consists of matrices supported on the matching roots. -/
theorem distinguished_mem_eigenspace_iff
    (X : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) :
    X ∈ (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).eigenspace k ↔
      ∀ i j, weights i - weights j ≠ k → X i j = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro h i j hweight
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h
    change (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      (cartan distinguishedComposition (by decide)) X) i j = k * X i j at hentry
    rw [cartan_ad_apply, distinguished_log_ratio] at hentry
    have hz : (weights i - weights j - k) * X i j = 0 := by
      nlinarith only [hentry]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hweight)
  · intro h
    ext i j
    change (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      (cartan distinguishedComposition (by decide)) X) i j = k * X i j
    rw [cartan_ad_apply, distinguished_log_ratio]
    by_cases hweight : weights i - weights j = k
    · rw [hweight]
    · rw [h i j hweight, mul_zero, mul_zero]

theorem distinguished_lie_mem_eigenspace_add {i j : ℤ}
    {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      distinguishedCartan).eigenspace (i : ℝ))
    (hY : Y ∈ (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      distinguishedCartan).eigenspace (j : ℝ)) :
    ⁅X, Y⁆ ∈ (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      distinguishedCartan).eigenspace ((i + j : ℤ) : ℝ) := by
  rw [← InfoGeometry.Core.TripotentAdjoint.adGrade_eq_eigenspace] at hX hY ⊢
  exact commutator_mem_adGrade_add hX hY

/-- All five weights occur on explicit nonzero matrix units. -/
theorem all_five_weights_occur :
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      (-2) (Matrix.single 2 0 1) ∧
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      (-1) (Matrix.single 1 0 1) ∧
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      0 (Matrix.single 0 0 1) ∧
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      1 (Matrix.single 0 1 1) ∧
    (LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ) distinguishedCartan).HasEigenvector
      2 (Matrix.single 0 2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert distinguished_hasEigenvector 2 0 using 1
    norm_num [weights]
  · simpa [weights] using distinguished_hasEigenvector 1 0
  · simpa [weights] using distinguished_hasEigenvector 0 0
  · simpa [weights] using distinguished_hasEigenvector 0 1
  · convert distinguished_hasEigenvector 0 2 using 1
    norm_num [weights]

theorem positive_root_commutator :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ),
      (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ)⁆ =
      Matrix.single 0 2 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 2 1
  change A * B - B * A = _
  unfold A B
  simp

theorem exists_noncommuting_root_arrows :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 2 1, ?_⟩
  intro h
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
  simp at he

end InfoGeometry.Projective.AitchisonRootGrading
