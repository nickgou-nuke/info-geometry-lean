/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.HodgeTheorems

set_option autoImplicit false

/-!
# The executable chiral compatibility check does not validate grading signs

`ChiralGrading` stores a rational array and its length, but does not require
entries to be `1` or `-1`. Since `chiralAnticommutes` tests only the matrix
anticommutator, the zero array passes vacuously. The theorem below records the
exact limitation and a predicate for sign-valued inputs.
-/

namespace DAG.ChiralGradingZeroCounterexample

/-- A length-correct grading record whose entries are all zero. -/
def zeroGrading : ChiralGrading canonicalChainComplex.base.toGraph.nodes.size :=
  { signs := Array.replicate canonicalChainComplex.base.toGraph.nodes.size 0
    size_eq := by simp }

/-- The zero operator anticommutes with every graph Dirac operator, so the
compatibility Boolean accepts this invalid grading record. -/
private lemma list_foldl_add_zero (f : Nat → Rat) (hf : ∀ x, f x = 0) (l : List Nat) :
    l.foldl (fun sum x => sum + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.foldl_cons, hf x, ih]

private lemma default_rat_eq_zero : (default : Rat) = 0 := rfl

private lemma empty_array_getElem!_rat (j : Nat) : ((#[] : Array Rat)[j]!) = 0 := by
  simp [default_rat_eq_zero]

private lemma getElem!_of_forall_rat {α : Type*} [Inhabited α] (a : Array α) (i : Nat)
    (hi : i < a.size) : a[i]! = a[i] := by
  simp [hi]

private lemma zeroGrading_sign_eq_zero (k : Nat) : zeroGrading.signs[k]! = 0 := by
  simp only [zeroGrading, Array.getElem!_eq_getD, Array.getD, Array.size_replicate]
  split
  · simp
  · rfl

private lemma getElem!_ofFn_nested_zero {m n : Nat} (f : Fin m → Fin n → Rat)
    (hf : ∀ i j, f i j = 0) (i j : Nat) :
    ((Array.ofFn fun r => Array.ofFn fun c => f r c)[i]!)[j]! = 0 := by
  by_cases hi : i < m
  · have hrow : (Array.ofFn fun r => Array.ofFn fun c => f r c)[i]! =
        Array.ofFn fun c => f ⟨i, hi⟩ c := by
      simp [hi]
    rw [hrow]
    by_cases hj : j < n
    · simp [hj, hf]
    · simp [hj, default_rat_eq_zero]
  · simp [hi]
    exact empty_array_getElem!_rat j

private lemma extendedChiralGrading_zero_entry (i j : Nat) :
    ((extendedChiralGrading canonicalChainComplex zeroGrading)[i]!)[j]! = 0 := by
  dsimp [extendedChiralGrading]
  refine getElem!_ofFn_nested_zero _ (fun r c => ?_) i j
  split
  · rfl
  · split
    · exact zeroGrading_sign_eq_zero _
    · simp [zeroGrading_sign_eq_zero]

private lemma matMul_entry_zero_of_mul_zero (A B : Array (Array Rat))
    (hAB : ∀ r k c : Nat, (A[r]!)[k]! * (B[k]!)[c]! = 0) (i j : Nat) :
    ((matMul A B)[i]!)[j]! = 0 := by
  dsimp [matMul]
  split
  · exact empty_array_getElem!_rat j
  · split
    · exact empty_array_getElem!_rat j
    · refine getElem!_ofFn_nested_zero _ (fun r c => ?_) i j
      exact list_foldl_add_zero _ (fun k => hAB r.1 k c.1) _

private lemma matAdd_zero (A B : Array (Array Rat))
    (hA : ∀ i j : Nat, (A[i]!)[j]! = 0) (hB : ∀ i j : Nat, (B[i]!)[j]! = 0) (i j : Nat) :
    ((matAdd A B)[i]!)[j]! = 0 := by
  dsimp [matAdd]
  refine getElem!_ofFn_nested_zero _ (fun r c => ?_) i j
  rw [hA r.1 c.1, hB r.1 c.1, add_zero]

theorem zero_grading_passes_anticommutation_check :
    chiralAnticommutes canonicalChainComplex zeroGrading = true := by
  dsimp [chiralAnticommutes]
  have hM : ∀ i j : Nat,
      ((matAdd
        (matMul (extendedChiralGrading canonicalChainComplex zeroGrading)
          (graphDirac canonicalChainComplex))
        (matMul (graphDirac canonicalChainComplex)
          (extendedChiralGrading canonicalChainComplex zeroGrading)))[i]!)[j]! = (0 : Rat) :=
    matAdd_zero _ _
      (matMul_entry_zero_of_mul_zero
        (extendedChiralGrading canonicalChainComplex zeroGrading)
        (graphDirac canonicalChainComplex) fun r k _ => by
        rw [extendedChiralGrading_zero_entry r k, zero_mul])
      (matMul_entry_zero_of_mul_zero
        (graphDirac canonicalChainComplex)
        (extendedChiralGrading canonicalChainComplex zeroGrading) fun _ k c => by
        rw [extendedChiralGrading_zero_entry k c, mul_zero])
  rw [Array.all_eq_true]
  intro i hi
  rw [Array.all_eq_true]
  intro j hj
  have hij := hM i j
  rw [getElem!_of_forall_rat _ i hi, getElem!_of_forall_rat _ j hj] at hij
  simp [hij]

/-- The additional input invariant required for a genuine sign grading. -/
def HasSignValues {n : Nat} (γ : ChiralGrading n) : Prop :=
  ∀ i : Fin n, γ.signs[i.val]! = 1 ∨ γ.signs[i.val]! = -1

/-- The accepted zero grading is not sign-valued. -/
theorem zero_grading_is_not_sign_valued :
    ¬ HasSignValues zeroGrading := by
  intro h
  have hzero := h ⟨0, by decide⟩
  simp only [zeroGrading, Array.getElem!_eq_getD, Array.getD, Array.size_replicate] at hzero
  split at hzero
  · norm_num at hzero
  · exact absurd hzero (by decide)

end DAG.ChiralGradingZeroCounterexample
