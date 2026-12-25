/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AlignmentPolytope
import InfoGeometry.LLM.EdgeMask
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three cyclic alignments and the limits of entry masks

The allowed permutations are translations modulo three. The hard alignments
cover every edge, but all mixtures have identical diagonal entries. The
positive bistochastic witness violates this affine constraint. Its entrywise
transforms, including the negative log cost, pair with every allowed mixture
at the same value. This is a statement about the supplied permutation readout.
-/

noncomputable section
namespace InfoGeometry.BalancedAttention

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

theorem cyclicShift_entry (k i j : Fin 3) :
    (cyclicShift k).permMatrix ℝ i j = if k = j - i then 1 else 0 := by
  simp [cyclicShift, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def,
    eq_sub_iff_add_eq]

/-- Every edge occurs in a permitted permutation matrix. -/
theorem cyclicShift_permMatrix_covers (i j : Fin 3) :
    ∃ σ ∈ Set.range cyclicShift, σ.permMatrix ℝ i j = 1 := by
  refine ⟨cyclicShift (j - i), ⟨j - i, rfl⟩, ?_⟩
  rw [cyclicShift_entry, if_pos rfl]

theorem cyclicShift_mixture_entry (w : Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k, w k • (cyclicShift k).permMatrix ℝ) i j = w (j - i) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cyclicShift_entry,
    mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq' (j - i) w

/-- Allowed couplings depend only on the difference of the two labels.
The converse constructs the actual distribution on the three shifts. -/
theorem mem_cyclic_alignmentHull_iff (P : M₃) :
    P ∈ alignmentHull (Set.range cyclicShift) ↔
      ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        ∀ i j, P i j = w (j - i) := by
  rw [mem_alignmentHull_range_iff]
  constructor
  · rintro ⟨w, hw, hs, rfl⟩
    exact ⟨w, hw, hs, cyclicShift_mixture_entry w⟩
  · rintro ⟨w, hw, hs, he⟩
    refine ⟨w, hw, hs, Matrix.ext fun i j => ?_⟩
    exact (cyclicShift_mixture_entry w i j).trans (he i j).symm

theorem cyclic_alignment_diagonal {P : M₃} (h : P ∈ alignmentHull (Set.range cyclicShift))
    (i j : Fin 3) : P i i = P j j := by
  obtain ⟨w, _, _, he⟩ := (mem_cyclic_alignmentHull_iff P).mp h
  simp only [he, sub_self]

theorem uniform_mem_cyclic_alignmentHull :
    (Matrix.of fun _ _ : Fin 3 => (1 / 3 : ℝ)) ∈ alignmentHull (Set.range cyclicShift) := by
  refine (mem_cyclic_alignmentHull_iff _).mpr
    ⟨fun _ => 1 / 3, fun _ => by norm_num, ?_, fun _ _ => rfl⟩
  norm_num [Fin.sum_univ_three]

/-- Entries of weight 10/12 follow the transposition of 0 and 1. -/
def cyclicMaskWitness : M₃ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 10 / 12 else 1 / 12

/-- Link the rational table to the integer certificate. -/
theorem cyclicMaskWitness_entry (i j : Fin 3) :
    cyclicMaskWitness i j = (EdgeMask.numerator i j : ℝ) / 12 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cyclicMaskWitness, EdgeMask.numerator, EdgeMask.swap01]

theorem cyclicMaskWitness_pos (i j : Fin 3) : 0 < cyclicMaskWitness i j := by
  rw [cyclicMaskWitness, Matrix.of_apply]
  split <;> norm_num

theorem cyclicMaskWitness_bistochastic : cyclicMaskWitness ∈ doublyStochastic ℝ (Fin 3) := by
  refine mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (cyclicMaskWitness_pos i j).le, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [cyclicMaskWitness, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> norm_num [cyclicMaskWitness, Fin.sum_univ_three]

theorem cyclicMaskWitness_not_mem :
    cyclicMaskWitness ∉ alignmentHull (Set.range cyclicShift) := by
  intro h
  obtain ⟨w, _, _, he⟩ := (mem_cyclic_alignmentHull_iff _).mp h
  apply EdgeMask.no_cyclic_weights (fun k => (k : ℝ) / 12) (by norm_num)
  exact ⟨w, fun i j => (cyclicMaskWitness_entry i j).symm.trans (he i j)⟩

/-- No support predicate, even with both unit-marginal constraints imposed,
accepts exactly these mixtures. -/
theorem cyclic_alignment_no_entry_mask :
    ¬ ∃ edge : Fin 3 → Fin 3 → Prop, ∀ P ∈ doublyStochastic ℝ (Fin 3),
      P ∈ alignmentHull (Set.range cyclicShift) ↔ ∀ i j, P i j ≠ 0 → edge i j := by
  rintro ⟨edge, h⟩
  apply cyclicMaskWitness_not_mem
  apply (h cyclicMaskWitness cyclicMaskWitness_bistochastic).mpr
  intro i j _
  obtain ⟨σ, hσ, he⟩ := cyclicShift_permMatrix_covers i j
  have hm := (permMatrix_mem_alignmentHull_iff (Set.range cyclicShift) σ).mpr hσ
  apply (h (σ.permMatrix ℝ) permMatrix_mem_doublyStochastic).mp hm i j
  rw [he]
  exact one_ne_zero

/-- Each allowed shift selects one high entry and two low entries.
Taking `f x = -Real.log x` gives the linear term of the restricted objective. -/
theorem cyclicMaskWitness_cost (f : ℝ → ℝ) (P : M₃)
    (h : P ∈ alignmentHull (Set.range cyclicShift)) :
    (∑ i, ∑ j, f (cyclicMaskWitness i j) * P i j) = f (10 / 12) + 2 * f (1 / 12) := by
  obtain ⟨w, _, hs, he⟩ := (mem_cyclic_alignmentHull_iff P).mp h
  rw [Fin.sum_univ_three] at hs
  let a := f (1 / 12)
  let b := f (10 / 12)
  simp only [Fin.sum_univ_three, he]
  change a * w 0 + b * w 1 + a * w 2 +
      (b * w 2 + a * w 0 + a * w 1) +
      (a * w 1 + a * w 2 + b * w 0) = b + 2 * a
  calc
    _ = (b + 2 * a) * (w 0 + w 1 + w 2) := by ring
    _ = _ := by rw [hs, mul_one]

end InfoGeometry.BalancedAttention
