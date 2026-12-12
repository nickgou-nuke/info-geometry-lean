/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import InfoGeometry.Core.PeirceCompressionDefect
import InfoGeometry.LLM.CausalNGramMemory

/-!
# When a public observation determines the future public trace

The dynamical hypothesis is deterministic evolution on the chosen state.
The ring result uses left multiplication as the action. It makes no linearity
assumption about a language model.
-/

namespace InfoGeometry.LLM.MonitorDynamics

open InfoGeometry.LLM.CausalNGramMemory
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Core.PeirceCompressionDefect

variable {S O D : Type*}

/-- Lossless recoding of evidence leaves its exact decision power unchanged. -/
theorem recode_iff {B : Type*} (v : S → O) (label : S → B) (f : O → D)
    (hf : Function.Injective f) :
    Function.FactorsThrough label (f ∘ v) ↔ Function.FactorsThrough label v := by
  constructor
  · intro h x y he
    exact h (congrArg f he)
  · intro h x y he
    exact h (hf he)

/-- Even a noninjective table cannot restore evidence beyond every head's suffix. -/
theorem suffix_obstruction {Token H B V : Type*}
    (width : H → ℕ) (key : H → List Token → B) (table : B → V)
    (label : List Token → Bool) (left right tail : List Token)
    (hw : ∀ h, width h ≤ tail.length)
    (hd : label (left ++ tail) ≠ label (right ++ tail)) :
    ¬ ∃ d : (H → V) → Bool, label = d ∘ (fun xs => table ∘ address width key xs) := by
  rintro ⟨d, rfl⟩
  apply hd
  simp only [Function.comp_apply, address_of_suffix width key left tail hw,
    address_of_suffix width key right tail hw]

/-- Observations at and after time zero. -/
def trace (step : S → S) (v : S → O) (x : S) (n : ℕ) : O :=
  v ((step^[n]) x)

theorem trace_iff_next (step : S → S) (v : S → O) :
    Function.FactorsThrough (trace step v) v ↔ Function.FactorsThrough (v ∘ step) v := by
  constructor
  · intro h x y he
    simpa [trace] using congrFun (h he) 1
  · intro h x y he
    funext n
    induction n with
    | zero => exact he
    | succ n ih =>
      simp only [trace, Function.iterate_succ_apply']
      exact h ih

/-- Exact monitoring of a particular outcome can be strictly weaker than
reconstructing the state. The visible trace suffices if this outcome factors through it. -/
theorem outcome_of_trace (step : S → S) (v : S → O) (outcome : S → D)
    (hstep : Function.FactorsThrough (v ∘ step) v)
    (hout : Function.FactorsThrough outcome (trace step v)) :
    Function.FactorsThrough outcome v := by
  intro x y h
  exact hout ((trace_iff_next step v).mpr hstep h)

section Peirce

variable {A : Type*} [Ring A]

/-- The hidden-to-visible Peirce corner is exactly the obstruction to predicting
every future visible state for the left action, with arbitrary initial state. -/
theorem trace_iff_corner (p t : A) (hp : p * p = p) :
    Function.FactorsThrough (trace (t * ·) (p * ·)) (p * ·) ↔ component10 p t = 0 := by
  rw [trace_iff_next]
  change (∀ ⦃x y : A⦄, p * x = p * y → p * (t * x) = p * (t * y)) ↔ p * t * (1 - p) = 0
  constructor
  · intro h
    have he : p * (1 - p) = p * 0 := by rw [mul_sub, mul_one, hp, sub_self, mul_zero]
    simpa only [mul_assoc, mul_zero] using h he
  · intro hz x y he
    have ht : p * t = p * t * p := by
      rw [mul_sub, mul_one, sub_eq_zero] at hz
      exact hz
    calc
      p * (t * x) = p * t * p * x := by rw [← mul_assoc, ← ht]
      _ = p * t * p * y := by rw [mul_assoc (p * t), he, ← mul_assoc]
      _ = p * (t * y) := by rw [← ht, mul_assoc]

/-- Predictability for arbitrary starts removes the two-step excursion
even when the second operator differs from the first. -/
theorem trace_implies_exact_compression (p t : A) (hp : p * p = p)
    (h : Function.FactorsThrough (trace (t * ·) (p * ·)) (p * ·)) (u : A) :
    p * (t * u) * p = (p * t * p) * (p * u * p) := by
  have hz : p * t * (1 - p) = 0 := (trace_iff_corner p t hp).mp h
  rw [← sub_eq_zero, compression_mul_defect p t u hp, hz, zero_mul, zero_mul]

/-- A nonzero one-way corner can be invisible to a return experiment.
This applies to every nonzero off-diagonal element of the indicated kind. -/
theorem one_way_witness (p t : A) (hp : p * p = p)
    (hl : p * t = t) (hr : t * p = 0) (ht : t ≠ 0) :
    p * (t * t) * p = (p * t * p) * (p * t * p) ∧
      ¬ Function.FactorsThrough (trace (t * ·) (p * ·)) (p * ·) := by
  constructor
  · rw [← sub_eq_zero, compression_mul_defect p t t hp, mul_assoc _ t p, hr, mul_zero]
  · rw [trace_iff_corner p t hp]
    change p * t * (1 - p) ≠ 0
    rw [hl, mul_sub, mul_one, hr, sub_zero]
    exact ht

end Peirce

/-- An actual one-way transfer in the full 2 × 2 integer matrix ring.
The visible row selects the first coordinate, and the step copies the second
coordinate to the first. A compressed round trip misses this transfer. -/
theorem two_by_two :
    ∃ p t : Matrix (Fin 2) (Fin 2) ℤ,
      p * p = p ∧ p * (t * t) * p = (p * t * p) * (p * t * p) ∧
      ¬ Function.FactorsThrough (trace (t * ·) (p * ·)) (p * ·) := by
  let p : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
  let t : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  have hp : p * p = p := by decide +kernel
  exact ⟨p, t, hp, one_way_witness p t hp (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end InfoGeometry.LLM.MonitorDynamics
