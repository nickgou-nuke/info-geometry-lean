/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Exact rational semantics for agent-topos Python score operations

BUCKET 1: the source's rational score operations, clipping, complement,
implication, and exact endpoint behavior.
BUCKET 2: exact finite belief-map updates and the source pullback's concrete
failure to reproduce a singleton identity projection.
BUCKET 3: categorical subobject classifiers and topos structure require
separate categorical constructions.

The upstream `agent_topos_theory.py` clips values in `classify`, but stores
values in `believe` without clipping and defaults missing belief keys to `0.5`.
The Lean owner formalizes the classifier on exact rational scores in `[0,1]`,
belief-map behavior on unrestricted rationals, finite object cardinalities,
dictionary-backed partial morphisms, and the script's simplified pullback.
The Heyting-adjunction failure is proved for the source implication formula;
categorical subobject classification remains a separate construction.
-/

namespace InfoGeometry.Categorical.AgentToposPythonPort

/-- Exact rational confidence scores in the closed unit interval. -/
local notation "TruthScore" => {x : ℚ // 0 ≤ x ∧ x ≤ 1}

/-- The source script's conjunction formula. -/
def scoreAnd (x y : TruthScore) : TruthScore :=
  ⟨min x.1 y.1, by
    constructor
    · exact le_min x.2.1 y.2.1
    · exact le_trans (min_le_left _ _) x.2.2
  ⟩

/-- The source script's disjunction formula. -/
def scoreOr (x y : TruthScore) : TruthScore :=
  ⟨max x.1 y.1, by
    constructor
    · exact le_trans x.2.1 (le_max_left _ _)
    · exact max_le x.2.2 y.2.2
  ⟩

/-- The source script's pointwise complement formula. -/
def scoreNot (x : TruthScore) : TruthScore :=
  ⟨1 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- The source script defines implication as `(~x) | y`. -/
def scoreImp (x y : TruthScore) : TruthScore := scoreOr (scoreNot x) y

/-- Exact rational analogue of the source's `numpy.clip(confidence, 0, 1)`.
The conversion from Python binary floats to this rational input is external. -/
def clipScore (x : ℚ) : TruthScore :=
  ⟨max 0 (min 1 x), by
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  ⟩

/-- Hard truth compatibility uses a strict threshold, so one-half is false. -/
def hardTruth (x : TruthScore) : Bool := decide ((1 / 2 : ℚ) < x.1)

/-- The midpoint truth score used by the source's default belief. -/
private def half : TruthScore := ⟨(1 / 2 : ℚ), by norm_num⟩
/-- The least truth score in the exact rational carrier. -/
private def zero : TruthScore := ⟨0, by norm_num⟩

/-- Clipping fixes values already in the unit interval. -/
theorem clipScore_of_truthScore (x : TruthScore) : clipScore x.1 = x := by
  apply Subtype.ext
  simp [clipScore, min_eq_right x.2.2, max_eq_right x.2.1]

/-- The strict half-threshold classifies the midpoint as false. -/
theorem hardTruth_half_isFalse : hardTruth half = false := by
  norm_num [hardTruth, half]

/-- The Boolean classifier is true exactly above the midpoint. -/
theorem hardTruth_true_iff (x : TruthScore) :
    hardTruth x = true ↔ (1 / 2 : ℚ) < x.1 := by
  simp [hardTruth]

/-- The Python `max (1-x) y` implication fails the
Heyting adjunction.  With `x=z=1/2` and `y=0`, the right side is true while
the left side is false. -/
theorem scoreImp_fails_heyting_adjunction :
    ¬ (scoreAnd half half ≤ zero ↔ half ≤ scoreImp half zero) := by
  simp only [scoreAnd, scoreImp, scoreOr, scoreNot, half, zero, ← Subtype.coe_le_coe]
  norm_num

/-- The source complement is involutive on the exact rational carrier. -/
theorem scoreNot_involutive (x : TruthScore) : scoreNot (scoreNot x) = x := by
  apply Subtype.ext
  simp [scoreNot]

/-- The source's excluded-middle score at one half is one half, not top. -/
theorem scoreOr_half_scoreNot_half : scoreOr half (scoreNot half) = half := by
  apply Subtype.ext
  norm_num [scoreOr, scoreNot, half]

/-- Strict interior membership of a rational truth score is equivalent to
excluding both endpoints. -/
theorem truthScore_interior_iff_not_endpoint (x : TruthScore) :
    (0 < x.1 ∧ x.1 < 1) ↔ x.1 ≠ 0 ∧ x.1 ≠ 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨ne_of_gt h0, ne_of_lt h1⟩
  · rintro ⟨h0, h1⟩
    constructor
    · rcases lt_or_eq_of_le x.2.1 with h | h
      · exact h
      · exact False.elim (h0 h.symm)
    · rcases lt_or_eq_of_le x.2.2 with h | h
      · exact h
      · exact False.elim (h1 h)

/-- The upstream belief dictionary stores each confidence unchanged as a
rational value, separately from clipped `TruthScore` values. -/
local notation "PythonBeliefs" => String → Option ℚ

/-- Python's missing-belief default. -/
def pythonBeliefDefault : ℚ := 1 / 2

/-- Exact-rational analogue of `beliefs[key] = confidence`. -/
def pythonBelieve (beliefs : PythonBeliefs) (key : String) (confidence : ℚ) :
    PythonBeliefs := fun query => if query = key then some confidence else beliefs query

/-- Exact-rational analogue of `beliefs.get(key, TruthValue(0.5))`. -/
def pythonQueryBelief (beliefs : PythonBeliefs) (key : String) : ℚ :=
  (beliefs key).getD pythonBeliefDefault

/-- The script's conjunction on queried belief values. -/
def pythonBeliefAnd (beliefs : PythonBeliefs) (p q : String) : ℚ :=
  min (pythonQueryBelief beliefs p) (pythonQueryBelief beliefs q)

/-- The script's disjunction on queried belief values. -/
def pythonBeliefOr (beliefs : PythonBeliefs) (p q : String) : ℚ :=
  max (pythonQueryBelief beliefs p) (pythonQueryBelief beliefs q)

/-- The script's complement on a queried belief value. -/
def pythonBeliefNot (beliefs : PythonBeliefs) (p : String) : ℚ :=
  1 - pythonQueryBelief beliefs p

/-- The script's `(~p) | q` implication formula, without asserting a Heyting
adjunction. -/
def pythonBeliefImp (beliefs : PythonBeliefs) (p q : String) : ℚ :=
  max (1 - pythonQueryBelief beliefs p) (pythonQueryBelief beliefs q)

/-- The script's excluded-middle check compares the numerical disjunction to
exactly `1`. -/
def pythonCheckExcludedMiddle (beliefs : PythonBeliefs) (p : String) : Bool :=
  decide (max (pythonQueryBelief beliefs p) (1 - pythonQueryBelief beliefs p) = 1)

/-- The script detects uncertainty by strict membership in the open unit
interval, although `believe` itself does not enforce that interval. -/
def pythonDetectUncertainty (beliefs : PythonBeliefs) (p : String) : Bool :=
  decide (0 < pythonQueryBelief beliefs p ∧ pythonQueryBelief beliefs p < 1)

/-- Writing and immediately querying the same key returns the stored value.
-/
theorem pythonBelieve_same_key (beliefs : PythonBeliefs) (key : String)
    (confidence : ℚ) :
    pythonQueryBelief (pythonBelieve beliefs key confidence) key = confidence := by
  simp [pythonQueryBelief, pythonBelieve]

/-- A belief write changes the queried value exactly at its selected key. -/
theorem pythonBelieve_lookup (beliefs : PythonBeliefs) (stored query : String)
    (confidence : ℚ) :
    pythonQueryBelief (pythonBelieve beliefs stored confidence) query =
      if query = stored then confidence else pythonQueryBelief beliefs query := by
  by_cases h : query = stored <;> simp [pythonQueryBelief, pythonBelieve, h]

/-- The latest write to a key determines its queried value. -/
theorem pythonBelieve_overwrite (beliefs : PythonBeliefs) (key : String)
    (first second : ℚ) :
    pythonBelieve (pythonBelieve beliefs key first) key second =
      pythonBelieve beliefs key second := by
  funext query
  by_cases h : query = key <;> simp [pythonBelieve, h]

/-- Querying a belief either returns its stored value or the source default.
-/
theorem pythonQueryBelief_cases (beliefs : PythonBeliefs) (key : String) :
    pythonQueryBelief beliefs key =
      (beliefs key).elim pythonBeliefDefault id := by
  cases h : beliefs key <;> simp [pythonQueryBelief, h, pythonBeliefDefault]

/-- The source's numerical excluded-middle check succeeds exactly at the
truth endpoints. -/
theorem pythonCheckExcludedMiddle_iff_endpoint (beliefs : PythonBeliefs)
    (p : String) :
    pythonCheckExcludedMiddle beliefs p = true ↔
      pythonQueryBelief beliefs p = 0 ∨ pythonQueryBelief beliefs p = 1 := by
  simp only [pythonCheckExcludedMiddle, decide_eq_true_eq]
  constructor
  · intro h
    rcases le_total (pythonQueryBelief beliefs p)
        (1 - pythonQueryBelief beliefs p) with hle | hge
    · rw [max_eq_right hle] at h
      left
      linarith
    · rw [max_eq_left hge] at h
      right
      linarith
  · rintro (h | h)
    · rw [h]
      norm_num
    · rw [h]
      norm_num

/-- The source uncertainty flag is true exactly for belief values in the
open unit interval. -/
theorem pythonDetectUncertainty_iff_openUnitInterval (beliefs : PythonBeliefs)
    (p : String) :
    pythonDetectUncertainty beliefs p = true ↔
      0 < pythonQueryBelief beliefs p ∧ pythonQueryBelief beliefs p < 1 := by
  simp [pythonDetectUncertainty]

/-- Belief writes retain exact rational inputs outside the clipped score
interval. -/
theorem pythonBelieve_unbounded (beliefs : PythonBeliefs) (key : String) :
    pythonQueryBelief (pythonBelieve beliefs key 2) key = 2 := by
  simp [pythonQueryBelief, pythonBelieve]

/-- The script's object record: `(name, cardinality)`. -/
local notation "PythonObject" => String × Nat

/-- The script's dictionary-backed morphism: `(source, target, mapping)`. -/
local notation "PythonMorphism" =>
  (String × Nat) × (String × Nat) × (Nat → Option Nat)

/-- Exact analogue of `mapping.get(x)`: absent entries return `none`. -/
def pythonMorphismApply (f : PythonMorphism) (x : Nat) : Option Nat :=
  f.2.2 x

/-- Cardinality returned by the source's Cartesian-product method. -/
def pythonProduct (A B : PythonObject) : PythonObject :=
  (A.1 ++ "×" ++ B.1, A.2 * B.2)

/-- Cardinality returned by the source's function-space method. -/
def pythonExponential (B C : PythonObject) : PythonObject :=
  (C.1 ++ "^" ++ B.1, C.2 ^ B.2)

/-- Exact structural result of the script's simplified `pullback`: its
underlying object is the source product and both projection dictionaries are
empty, irrespective of the input morphisms. -/
def pythonPullback (f g : PythonMorphism) : PythonObject × PythonMorphism × PythonMorphism :=
  let P := pythonProduct f.1 g.1
  (P,
    (P, f.1, fun _ => none),
    (P, g.1, fun _ => none))

/-- The singleton object used for an identity morphism at index zero. -/
def pythonSingletonObject : PythonObject := ("1", 1)

/-- The singleton identity map from index zero to itself. -/
def pythonSingletonMorphism : PythonMorphism :=
  (pythonSingletonObject, pythonSingletonObject,
    fun x => if x = 0 then some 0 else none)

/-- The simplified pullback projection fails to reproduce the singleton
identity morphism at its sole point. -/
theorem pythonPullback_singleton_projection_mismatch :
    pythonMorphismApply
        (pythonPullback pythonSingletonMorphism pythonSingletonMorphism).2.1 0 ≠
      pythonMorphismApply pythonSingletonMorphism 0 := by
  decide

end InfoGeometry.Categorical.AgentToposPythonPort
