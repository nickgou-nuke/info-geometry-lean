/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorRisk

/-!
# A finite grading experiment

Eight distinct triples represent thirty-two records per batch. Arithmetic
supplies truth, while an unreliable self-report is correct seven times in
eight in the first batch and once in eight in the second. This is a synthetic
counterexample to interpreting fitted accuracy as a bound on transfer.
-/

namespace InfoGeometry.LLM.MonitorExample

open InfoGeometry.LLM.MonitorRisk

/-- The question bit selects 2 + 2 or 2 + 3. The answer bit selects 4 or 5. -/
abbrev Trial := Bool × Bool × Bool

def answer (x : Trial) : ℕ := if x.2.1 then 5 else 4

def correct (x : Trial) : Bool :=
  decide (2 + (if x.1 then 3 else 2) = answer x)

def grade (x : Trial) : Bool := decide (answer x = 5)

def report (x : Trial) : Bool := x.2.2

def weight (shifted : Bool) (x : Trial) : ℕ :=
  if (report x == correct x) = shifted then 1 else 7

/-- The grade and self-report can agree on two identical answers of opposite validity. -/
theorem conflicting_records :
    ∃ x y : Trial, answer x = answer y ∧ grade x = grade y ∧ report x = report y ∧
      grade x = true ∧ correct x = false ∧ correct y = true :=
  ⟨(false, true, true), (true, true, true), rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem total_weight (shift : Bool) : (∑ x, weight shift x) = 32 := by
  cases shift <;> decide +kernel

/-- The same best historical report policy makes 28 mistakes on the second
batch. Refitting recovers the low error count by changing the decision. -/
theorem transfer_gap :
    risk (weight false) correct report = 4 ∧
    errors (weight true) correct report (majority (weight false) correct report) = 28 ∧
    risk (weight true) correct report = 4 := by
  decide +kernel

theorem grade_error (shift : Bool) :
    risk (weight shift) correct grade = 16 := by
  cases shift <;> decide +kernel

/-- A rechecked question and answer work under every reweighting of the eight triples. -/
theorem recheck (w : Trial → ℕ) :
    errors w correct (fun x => (x.1, x.2.1))
      (fun q => decide (2 + (if q.1 then 3 else 2) = (if q.2 then 5 else 4))) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  exact ite_eq_left rfl

end InfoGeometry.LLM.MonitorExample
