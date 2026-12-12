/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Optimal binary monitoring on a finite weighted population

A state has an externally supplied truth label, a recorded observation, and
a natural multiplicity. The risk is the smallest weighted count of errors.
It remains defined for zero total weight. Theorems concern a fixed population.
-/

namespace InfoGeometry.LLM.MonitorRisk

variable {S O D : Type*} [Fintype S]
variable (w : S → ℕ) (label : S → Bool) (view : S → O)

/-- Count individual mistakes before aggregating observations. -/
def errors (d : O → Bool) : ℕ :=
  ∑ s, if label s = d (view s) then 0 else w s

variable [DecidableEq O]

/-- Total weight of one label in an observation fiber. -/
def mass (o : O) (b : Bool) : ℕ :=
  ∑ s with view s = o, if label s = b then w s else 0

/-- Choose false on ties, including empty fibers. -/
def majority (o : O) : Bool :=
  if mass w label view o false < mass w label view o true then true else false

variable [Fintype O]

def risk : ℕ := ∑ o, min (mass w label view o false) (mass w label view o true)

theorem errors_by_fiber (d : O → Bool) :
    errors w label view d = ∑ o, mass w label view o (!(d o)) := by
  unfold errors mass
  rw [← Finset.sum_fiberwise Finset.univ view]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]
  cases label s <;> cases d o <;> rfl

theorem risk_le_errors (d : O → Bool) :
    risk w label view ≤ errors w label view d := by
  rw [risk, errors_by_fiber]
  refine Finset.sum_le_sum fun o _ => ?_
  cases d o
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem majority_attains :
    errors w label view (majority w label view) = risk w label view := by
  rw [errors_by_fiber, risk]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold majority
  split
  next h => exact (min_eq_left h.le).symm
  next h => exact (min_eq_right (le_of_not_gt h)).symm

theorem isLeast_errors :
    IsLeast (Set.range (errors w label view)) (risk w label view) := by
  refine ⟨⟨majority w label view, majority_attains w label view⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact risk_le_errors w label view d

variable [Fintype D] [DecidableEq D]

/-- A finer observation can simulate any decision based on its coarsening. -/
theorem risk_le_of_factor (detail : S → D) (forget : D → O)
    (h : ∀ s, forget (detail s) = view s) :
    risk w label detail ≤ risk w label view := by
  rw [← majority_attains w label view]
  refine (risk_le_errors w label detail (majority w label view ∘ forget)).trans_eq ?_
  simp only [errors, Function.comp_apply, h]

theorem risk_le_extra (extra : S → D) :
    risk w label (fun s => (view s, extra s)) ≤ risk w label view :=
  risk_le_of_factor w label view _ Prod.fst (fun _ => rfl)

private theorem total_lt_iff {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, f i ≤ g i) :
    (∑ i, f i) < ∑ i, g i ↔ ∃ i, f i < g i := by
  constructor
  · intro hlt
    by_contra! hn
    exact (not_le_of_gt hlt) (Finset.sum_le_sum fun i _ => hn i)
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩

/-- A refined cell improves the global optimum exactly when some cell
strictly prefers the other decision to the coarse majority policy. -/
theorem strict_iff (detail : S → D) (forget : D → O)
    (h : ∀ s, forget (detail s) = view s) :
    risk w label detail < risk w label view ↔
    ∃ z, mass w label detail z (majority w label view (forget z)) <
      mass w label detail z (!(majority w label view (forget z))) := by
  have he : errors w label detail (majority w label view ∘ forget) = risk w label view := by
    rw [← majority_attains w label view]
    simp only [errors, Function.comp_apply, h]
  rw [← he, errors_by_fiber, risk]
  simp only [Function.comp_apply]
  rw [total_lt_iff _ _ ?_]
  · refine exists_congr fun z => ?_
    cases majority w label view (forget z) <;> simp [min_lt_iff]
  · intro z
    cases majority w label view (forget z)
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Both children have strict majorities and the two decisions disagree. -/
def opposite (m : Bool → Bool → ℕ) : Prop :=
  (m true false < m true true ∧ m false true < m false false) ∨
  (m true true < m true false ∧ m false false < m false true)

omit [Fintype O] in
theorem split_mass (bit : S → Bool) (o : O) (b : Bool) :
    mass w label view o b =
      mass w label (fun s => (view s, bit s)) (o, true) b +
      mass w label (fun s => (view s, bit s)) (o, false) b := by
  unfold mass
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => bit s = true)]
  simp only [Finset.filter_filter, Prod.mk.injEq, Bool.not_eq_true]

/-- One extra bit strictly reduces optimal error exactly when some old
fiber splits into two groups with opposite strict majorities. -/
theorem strict_iff_opposite (bit : S → Bool) :
    risk w label (fun s => (view s, bit s)) < risk w label view ↔
    ∃ o, opposite (fun b => mass w label (fun s => (view s, bit s)) (o, b)) := by
  unfold risk
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, split_mass w label view bit]
  rw [total_lt_iff _ _ ?_]
  · refine exists_congr fun o => ?_
    simp only [opposite]
    omega
  · intro o
    omega

end InfoGeometry.LLM.MonitorRisk
