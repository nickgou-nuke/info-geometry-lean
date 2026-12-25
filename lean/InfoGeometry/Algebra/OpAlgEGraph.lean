/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Core.PeirceDecomposition
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Tier 2 Verified Noncommutative Operator-Algebra E-Graph (`OpAlgEGraph`)

Reflected AST, denotational semantics, rewrite rules, contextual path tracing,
and bounded BFS rewrite-search engine for a unital associative ring `[Ring R]`
equipped with a distinguished Peirce idempotent `P` (`P * P = P`).

Canonical owner links:
- Reuses `InfoGeometry.Core.PeirceDecomposition` (`complementIdempotent`,
  `complementIdempotent_sq`, `idempotent_mul_complement`,
  `complement_mul_idempotent`, `peirce01_peirce10_commutator_eq_graded_roundtrip_sum`,
  `component10_sq_eq_zero`, `component01_sq_eq_zero`) for underlying ring-level
  Peirce identities (see also `InfoGeometry.Core.IdempotentCartan` and
  `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic`).
- Reuses `InfoGeometry.Algebra.FiniteSpin.Mat2Z` for the concrete noncommutative
  `M₂(ℤ)` witness.

No commutativity assumption is ever introduced: `[A, B] = A * B - B * A` is
non-trivial, and every rewrite trace emitted by `findTrace` is checked by
`applyTrace` / `applyTrace_sound` before closing any theorem. Failure of the
bounded BFS (`findTrace`) returns `none` and never refutes equality.
-/

namespace InfoGeometry.Algebra.OpAlgEGraph

open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.FiniteSpin

/-- Reflected AST for unital noncommutative ring expressions with a distinguished
idempotent `proj`, commutator `comm`, and anticommutator `anticomm`. -/
inductive OpAlgExpr where
  | zero : OpAlgExpr
  | one : OpAlgExpr
  | proj : OpAlgExpr
  | var : Nat → OpAlgExpr
  | neg : OpAlgExpr → OpAlgExpr
  | add : OpAlgExpr → OpAlgExpr → OpAlgExpr
  | sub : OpAlgExpr → OpAlgExpr → OpAlgExpr
  | mul : OpAlgExpr → OpAlgExpr → OpAlgExpr
  | comm : OpAlgExpr → OpAlgExpr → OpAlgExpr
  | anticomm : OpAlgExpr → OpAlgExpr → OpAlgExpr
deriving DecidableEq, Repr, Inhabited, Hashable

/-- Complementary Peirce projector `Q = 1 - P`. -/
def qProj : OpAlgExpr := .sub .one .proj

/-- Peirce grading reflection `Z_P = P - Q`. -/
def zRefl : OpAlgExpr := .sub .proj qProj

/-- Peirce `(1,1)` block `P * x * P`. -/
def peirce11 (x : OpAlgExpr) : OpAlgExpr := .mul .proj (.mul x .proj)

/-- Peirce `(1,2)` block `P * x * Q`. -/
def peirce12 (x : OpAlgExpr) : OpAlgExpr := .mul .proj (.mul x qProj)

/-- Peirce `(2,1)` block `Q * x * P`. -/
def peirce21 (x : OpAlgExpr) : OpAlgExpr := .mul qProj (.mul x .proj)

/-- Peirce `(2,2)` block `Q * x * Q`. -/
def peirce22 (x : OpAlgExpr) : OpAlgExpr := .mul qProj (.mul x qProj)

/-- Denotation into any unital associative ring `[Ring R]` with distinguished
element `P : R` and variable assignment `env : Nat → R`. -/
def eval {R : Type*} [Ring R] (P : R) (env : Nat → R) : OpAlgExpr → R
  | .zero => 0
  | .one => 1
  | .proj => P
  | .var n => env n
  | .neg a => -(eval P env a)
  | .add a b => eval P env a + eval P env b
  | .sub a b => eval P env a - eval P env b
  | .mul a b => eval P env a * eval P env b
  | .comm a b => eval P env a * eval P env b - eval P env b * eval P env a
  | .anticomm a b => eval P env a * eval P env b + eval P env b * eval P env a

section AlgebraicIdentities

variable {R : Type*} [Ring R] {P : R}

private lemma q_sq_of_idemp (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simpa [complementIdempotent] using complementIdempotent_sq P hP

private lemma p_mul_q_of_idemp (hP : P * P = P) : P * (1 - P) = 0 := by
  simpa [complementIdempotent] using idempotent_mul_complement P hP

private lemma q_mul_p_of_idemp (hP : P * P = P) : (1 - P) * P = 0 := by
  simpa [complementIdempotent] using complement_mul_idempotent P hP

private lemma z_sq_of_idemp (hP : P * P = P) :
    (P - (1 - P)) * (P - (1 - P)) = 1 := by
  calc
    (P - (1 - P)) * (P - (1 - P)) = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
    _ = 1 := by rw [hP]; noncomm_ring

private lemma p12_mul_p12_of_idemp (hP : P * P = P) (x : R) :
    (P * (x * (1 - P))) * (P * (x * (1 - P))) = 0 := by
  simpa [component10, peirceCorner, complementIdempotent, mul_assoc] using
    component10_sq_eq_zero P x hP

private lemma p21_mul_p21_of_idemp (hP : P * P = P) (x : R) :
    ((1 - P) * (x * P)) * ((1 - P) * (x * P)) = 0 := by
  simpa [component01, peirceCorner, complementIdempotent, mul_assoc] using
    component01_sq_eq_zero P x hP

private lemma peirce_comm_zRefl_of_idemp (hP : P * P = P) (x y : R) :
    (P * (x * (1 - P))) * ((1 - P) * (y * P)) -
        ((1 - P) * (y * P)) * (P * (x * (1 - P))) =
      (P - (1 - P)) *
        ((P * (x * (1 - P))) * ((1 - P) * (y * P)) +
          ((1 - P) * (y * P)) * (P * (x * (1 - P)))) := by
  have hx01 : (1 - P) * (y * P) ∈ peirce01 P :=
    ⟨y, by simp [complementIdempotent, mul_assoc]⟩
  have hy10 : P * (x * (1 - P)) ∈ peirce10 P :=
    ⟨x, by simp [complementIdempotent, mul_assoc]⟩
  simpa [complementIdempotent, add_comm] using
    peirce01_peirce10_commutator_eq_graded_roundtrip_sum P hP hx01 hy10

end AlgebraicIdentities

/-- Verified equational rewrite rules for noncommutative Peirce operator rings. -/
inductive Rule where
  | addZero
  | zeroAdd
  | mulOne
  | oneMul
  | mulZero
  | zeroMul
  | addAssoc
  | mulAssoc
  | leftDistrib
  | rightDistrib
  | subDef
  | subSelf
  | negNeg
  | projSq
  | qProjSq
  | pqZero
  | qpZero
  | zReflSq
  | peirce12Sq
  | peirce21Sq
  | commDef
  | anticommDef
  | commSelf
  | commAntiSymm
  | anticommSymm
  | commAddLeft
  | commAddRight
  | leibnizRight
  | peirceCommZRefl
deriving DecidableEq, Repr, Inhabited

/-- Ordered catalog of all rewrite rules. -/
def allRules : List Rule :=
  [ .addZero, .zeroAdd, .mulOne, .oneMul, .mulZero, .zeroMul
  , .addAssoc, .mulAssoc, .leftDistrib, .rightDistrib, .subDef, .subSelf, .negNeg
  , .projSq, .qProjSq, .pqZero, .qpZero, .zReflSq, .peirce12Sq, .peirce21Sq
  , .commDef, .anticommDef, .commSelf, .commAntiSymm, .anticommSymm
  , .commAddLeft, .commAddRight, .leibnizRight, .peirceCommZRefl ]

/-- Forward rewrite step at the root of `e`. -/
def stepFwd (r : Rule) (e : OpAlgExpr) : Option OpAlgExpr :=
  match r with
  | .addZero => match e with | .add a .zero => some a | _ => none
  | .zeroAdd => match e with | .add .zero a => some a | _ => none
  | .mulOne => match e with | .mul a .one => some a | _ => none
  | .oneMul => match e with | .mul .one a => some a | _ => none
  | .mulZero => match e with | .mul _ .zero => some .zero | _ => none
  | .zeroMul => match e with | .mul .zero _ => some .zero | _ => none
  | .addAssoc => match e with | .add (.add a b) c => some (.add a (.add b c)) | _ => none
  | .mulAssoc => match e with | .mul (.mul a b) c => some (.mul a (.mul b c)) | _ => none
  | .leftDistrib => match e with | .mul a (.add b c) => some (.add (.mul a b) (.mul a c)) | _ => none
  | .rightDistrib => match e with | .mul (.add a b) c => some (.add (.mul a c) (.mul b c)) | _ => none
  | .subDef => match e with | .sub a b => some (.add a (.neg b)) | _ => none
  | .subSelf => match e with | .sub a b => if a == b then some .zero else none | _ => none
  | .negNeg => match e with | .neg (.neg a) => some a | _ => none
  | .projSq => match e with | .mul .proj .proj => some .proj | _ => none
  | .qProjSq => match e with | .mul (.sub .one .proj) (.sub .one .proj) => some qProj | _ => none
  | .pqZero => match e with | .mul .proj (.sub .one .proj) => some .zero | _ => none
  | .qpZero => match e with | .mul (.sub .one .proj) .proj => some .zero | _ => none
  | .zReflSq =>
      match e with
      | .mul (.sub .proj (.sub .one .proj)) (.sub .proj (.sub .one .proj)) => some .one
      | _ => none
  | .peirce12Sq =>
      match e with
      | .mul (.mul .proj (.mul x (.sub .one .proj)))
          (.mul .proj (.mul y (.sub .one .proj))) =>
          if x == y then some .zero else none
      | _ => none
  | .peirce21Sq =>
      match e with
      | .mul (.mul (.sub .one .proj) (.mul x .proj))
          (.mul (.sub .one .proj) (.mul y .proj)) =>
          if x == y then some .zero else none
      | _ => none
  | .commDef => match e with | .comm a b => some (.sub (.mul a b) (.mul b a)) | _ => none
  | .anticommDef => match e with | .anticomm a b => some (.add (.mul a b) (.mul b a)) | _ => none
  | .commSelf => match e with | .comm a b => if a == b then some .zero else none | _ => none
  | .commAntiSymm => match e with | .comm a b => some (.neg (.comm b a)) | _ => none
  | .anticommSymm => match e with | .anticomm a b => some (.anticomm b a) | _ => none
  | .commAddLeft => match e with | .comm (.add a b) c => some (.add (.comm a c) (.comm b c)) | _ => none
  | .commAddRight => match e with | .comm a (.add b c) => some (.add (.comm a b) (.comm a c)) | _ => none
  | .leibnizRight =>
      match e with
      | .comm a (.mul b c) => some (.add (.mul (.comm a b) c) (.mul b (.comm a c)))
      | _ => none
  | .peirceCommZRefl =>
      match e with
      | .comm (.mul .proj (.mul x (.sub .one .proj)))
          (.mul (.sub .one .proj) (.mul y .proj)) =>
          some (.mul zRefl (.anticomm (peirce12 x) (peirce21 y)))
      | _ => none

/-- Backward (symmetric) rewrite step at the root of `e`. -/
def stepBwd (r : Rule) (e : OpAlgExpr) : Option OpAlgExpr :=
  match r with
  | .addZero => some (.add e .zero)
  | .zeroAdd => some (.add .zero e)
  | .mulOne => some (.mul e .one)
  | .oneMul => some (.mul .one e)
  | .mulZero => none
  | .zeroMul => none
  | .addAssoc => match e with | .add a (.add b c) => some (.add (.add a b) c) | _ => none
  | .mulAssoc => match e with | .mul a (.mul b c) => some (.mul (.mul a b) c) | _ => none
  | .leftDistrib =>
      match e with
      | .add (.mul a b) (.mul c d) => if a == c then some (.mul a (.add b d)) else none
      | _ => none
  | .rightDistrib =>
      match e with
      | .add (.mul a c) (.mul b d) => if c == d then some (.mul (.add a b) c) else none
      | _ => none
  | .subDef => match e with | .add a (.neg b) => some (.sub a b) | _ => none
  | .subSelf => none
  | .negNeg => some (.neg (.neg e))
  | .projSq => match e with | .proj => some (.mul .proj .proj) | _ => none
  | .qProjSq => match e with | .sub .one .proj => some (.mul qProj qProj) | _ => none
  | .pqZero => none
  | .qpZero => none
  | .zReflSq => none
  | .peirce12Sq => none
  | .peirce21Sq => none
  | .commDef =>
      match e with
      | .sub (.mul a b) (.mul b' a') => if a == a' && b == b' then some (.comm a b) else none
      | _ => none
  | .anticommDef =>
      match e with
      | .add (.mul a b) (.mul b' a') => if a == a' && b == b' then some (.anticomm a b) else none
      | _ => none
  | .commSelf => none
  | .commAntiSymm => match e with | .neg (.comm b a) => some (.comm a b) | _ => none
  | .anticommSymm => match e with | .anticomm b a => some (.anticomm a b) | _ => none
  | .commAddLeft =>
      match e with
      | .add (.comm a c) (.comm b c') => if c == c' then some (.comm (.add a b) c) else none
      | _ => none
  | .commAddRight =>
      match e with
      | .add (.comm a b) (.comm a' c) => if a == a' then some (.comm a (.add b c)) else none
      | _ => none
  | .leibnizRight =>
      match e with
      | .add (.mul (.comm a b) c) (.mul b' (.comm a' c')) =>
          if a == a' && b == b' && c == c' then some (.comm a (.mul b c)) else none
      | _ => none
  | .peirceCommZRefl =>
      match e with
      | .mul (.sub .proj (.sub .one .proj))
          (.anticomm (.mul .proj (.mul x (.sub .one .proj)))
            (.mul (.sub .one .proj) (.mul y .proj))) =>
          some (.comm (peirce12 x) (peirce21 y))
      | _ => none

/-- Execute rule `r` in direction `dir` (`true` = forward, `false` = backward)
at the root of `e`. -/
def step (r : Rule) (dir : Bool) (e : OpAlgExpr) : Option OpAlgExpr :=
  if dir then stepFwd r e else stepBwd r e

theorem stepFwd_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R)
    (r : Rule) {e e' : OpAlgExpr} (h : stepFwd r e = some e') :
    eval P env e = eval P env e' := by
  cases r <;> dsimp only [stepFwd] at h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]; abel
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h; · cases h; simp [eval, sub_eq_add_neg]
    cases h
  · split at h
    · rename_i a b
      by_cases hab : a = b
      · subst hab; simp at h; cases h; simp [eval]
      · simp [beq_false_of_ne hab] at h
    · cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simpa [eval] using hP
    cases h
  · split at h; · cases h; simpa [eval, qProj] using q_sq_of_idemp hP
    cases h
  · split at h; · cases h; simpa [eval] using p_mul_q_of_idemp hP
    cases h
  · split at h; · cases h; simpa [eval] using q_mul_p_of_idemp hP
    cases h
  · split at h; · cases h; simpa [eval] using z_sq_of_idemp hP
    cases h
  · split at h
    · rename_i x y
      by_cases hxy : x = y
      · subst hxy; simp at h; cases h
        simpa [eval] using p12_mul_p12_of_idemp hP (eval P env x)
      · simp [beq_false_of_ne hxy] at h
    · cases h
  · split at h
    · rename_i x y
      by_cases hxy : x = y
      · subst hxy; simp at h; cases h
        simpa [eval] using p21_mul_p21_of_idemp hP (eval P env x)
      · simp [beq_false_of_ne hxy] at h
    · cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h
    · rename_i a b
      by_cases hab : a = b
      · subst hab; simp at h; cases h; simp [eval]
      · simp [beq_false_of_ne hab] at h
    · cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]; abel
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h
    · cases h; rename_i x y
      simpa [eval, zRefl, qProj, peirce12, peirce21] using
        peirce_comm_zRefl_of_idemp hP (eval P env x) (eval P env y)
    · cases h

theorem stepBwd_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R)
    (r : Rule) {e e' : OpAlgExpr} (h : stepBwd r e = some e') :
    eval P env e = eval P env e' := by
  cases r <;> dsimp only [stepBwd] at h
  · cases h; simp [eval]
  · cases h; simp [eval]
  · cases h; simp [eval]
  · cases h; simp [eval]
  · cases h
  · cases h
  · split at h; · cases h; simp [eval]; abel
    cases h
  · split at h; · cases h; simp [eval]; noncomm_ring
    cases h
  · split at h
    · rename_i a b c d
      by_cases hac : a = c
      · subst hac; simp at h; cases h; simp [eval]; noncomm_ring
      · simp [beq_false_of_ne hac] at h
    · cases h
  · split at h
    · rename_i a c b d
      by_cases hcd : c = d
      · subst hcd; simp at h; cases h; simp [eval]; noncomm_ring
      · simp [beq_false_of_ne hcd] at h
    · cases h
  · split at h; · cases h; simp [eval, sub_eq_add_neg]
    cases h
  · cases h
  · cases h; simp [eval]
  · split at h; · cases h; simpa [eval] using hP.symm
    cases h
  · split at h; · cases h; simpa [eval, qProj] using (q_sq_of_idemp hP).symm
    cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next hcond => rcases hcond with ⟨rfl, rfl⟩; cases h; simp [eval]
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next hcond => rcases hcond with ⟨rfl, rfl⟩; cases h; simp [eval]
      · cases h
    · cases h
  · cases h
  · split at h; · cases h; simp [eval]
    cases h
  · split at h; · cases h; simp [eval]; abel
    cases h
  · split at h
    · rename_i a c b c'
      by_cases hc : c = c'
      · subst hc; simp at h; cases h; simp [eval]; noncomm_ring
      · simp [beq_false_of_ne hc] at h
    · cases h
  · split at h
    · rename_i a b a' c
      by_cases ha : a = a'
      · subst ha; simp at h; cases h; simp [eval]; noncomm_ring
      · simp [beq_false_of_ne ha] at h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next hcond => rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩; cases h; simp [eval]; noncomm_ring
      · cases h
    · cases h
  · split at h
    · cases h; rename_i x y
      simpa [eval, zRefl, qProj, peirce12, peirce21] using
        (peirce_comm_zRefl_of_idemp hP (eval P env x) (eval P env y)).symm
    · cases h

/-- Root rewrite soundness for both forward and backward steps. -/
theorem step_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R)
    (r : Rule) (dir : Bool) {e e' : OpAlgExpr} (h : step r dir e = some e') :
    eval P env e = eval P env e' := by
  cases dir
  · exact stepBwd_sound hP env r h
  · exact stepFwd_sound hP env r h

/-- Apply rule `(r, dir)` at a structural subterm coordinate `path`. -/
def applyAtPath : List Nat → Rule → Bool → OpAlgExpr → Option OpAlgExpr
  | [], r, dir, e => step r dir e
  | 0 :: rest, r, dir, .neg a => .neg <$> applyAtPath rest r dir a
  | 0 :: rest, r, dir, .add a b => (fun a' => .add a' b) <$> applyAtPath rest r dir a
  | 1 :: rest, r, dir, .add a b => (fun b' => .add a b') <$> applyAtPath rest r dir b
  | 0 :: rest, r, dir, .sub a b => (fun a' => .sub a' b) <$> applyAtPath rest r dir a
  | 1 :: rest, r, dir, .sub a b => (fun b' => .sub a b') <$> applyAtPath rest r dir b
  | 0 :: rest, r, dir, .mul a b => (fun a' => .mul a' b) <$> applyAtPath rest r dir a
  | 1 :: rest, r, dir, .mul a b => (fun b' => .mul a b') <$> applyAtPath rest r dir b
  | 0 :: rest, r, dir, .comm a b => (fun a' => .comm a' b) <$> applyAtPath rest r dir a
  | 1 :: rest, r, dir, .comm a b => (fun b' => .comm a b') <$> applyAtPath rest r dir b
  | 0 :: rest, r, dir, .anticomm a b =>
      (fun a' => .anticomm a' b) <$> applyAtPath rest r dir a
  | 1 :: rest, r, dir, .anticomm a b =>
      (fun b' => .anticomm a b') <$> applyAtPath rest r dir b
  | _, _, _, _ => none

theorem applyAtPath_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R) :
    ∀ (path : List Nat) (r : Rule) (dir : Bool) {e e' : OpAlgExpr},
      applyAtPath path r dir e = some e' → eval P env e = eval P env e'
  | [], r, dir, e, e', h => step_sound hP env r dir h
  | 0 :: rest, r, dir, .neg a, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h
          subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 0 :: rest, r, dir, .add a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 1 :: rest, r, dir, .add a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir b with
      | none => simp [hSub] at h
      | some b' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 0 :: rest, r, dir, .sub a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 1 :: rest, r, dir, .sub a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir b with
      | none => simp [hSub] at h
      | some b' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 0 :: rest, r, dir, .mul a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 1 :: rest, r, dir, .mul a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir b with
      | none => simp [hSub] at h
      | some b' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 0 :: rest, r, dir, .comm a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 1 :: rest, r, dir, .comm a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir b with
      | none => simp [hSub] at h
      | some b' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 0 :: rest, r, dir, .anticomm a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir a with
      | none => simp [hSub] at h
      | some a' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | 1 :: rest, r, dir, .anticomm a b, e', h => by
      simp only [applyAtPath] at h
      cases hSub : applyAtPath rest r dir b with
      | none => simp [hSub] at h
      | some b' =>
          simp [hSub] at h; subst h
          simp [eval, applyAtPath_sound hP env rest r dir hSub]
  | _ :: _, _, _, .zero, _, h => by simp [applyAtPath] at h
  | _ :: _, _, _, .one, _, h => by simp [applyAtPath] at h
  | _ :: _, _, _, .proj, _, h => by simp [applyAtPath] at h
  | _ :: _, _, _, .var _, _, h => by simp [applyAtPath] at h
  | (_ + 1) :: _, _, _, .neg _, _, h => by simp [applyAtPath] at h
  | (_ + 2) :: _, _, _, .add _ _, _, h => by simp [applyAtPath] at h
  | (_ + 2) :: _, _, _, .sub _ _, _, h => by simp [applyAtPath] at h
  | (_ + 2) :: _, _, _, .mul _ _, _, h => by simp [applyAtPath] at h
  | (_ + 2) :: _, _, _, .comm _ _, _, h => by simp [applyAtPath] at h
  | (_ + 2) :: _, _, _, .anticomm _ _, _, h => by simp [applyAtPath] at h

/-- Sequentially replay a concrete rewrite trace `[(path, rule, dir), ...]`. -/
def applyTrace : List (List Nat × Rule × Bool) → OpAlgExpr → Option OpAlgExpr
  | [], e => some e
  | (path, r, dir) :: rest, e => do
      let e1 ← applyAtPath path r dir e
      applyTrace rest e1

theorem applyTrace_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R) :
    ∀ (tr : List (List Nat × Rule × Bool)) {e e' : OpAlgExpr},
      applyTrace tr e = some e' → eval P env e = eval P env e'
  | [], e, e', h => by
      simp only [applyTrace] at h
      cases h
      rfl
  | (path, r, dir) :: rest, e, e', h => by
      simp only [applyTrace, Option.bind_eq_bind] at h
      cases h1 : applyAtPath path r dir e with
      | none => simp [h1] at h
      | some e1 =>
          simp [h1] at h
          exact (applyAtPath_sound hP env path r dir h1).trans
            (applyTrace_sound hP env rest h)

/-- Collect all valid structural coordinate paths inside an `OpAlgExpr`. -/
def allPaths : OpAlgExpr → List (List Nat)
  | .zero | .one | .proj | .var _ => [[]]
  | .neg a => [] :: (allPaths a).map (0 :: ·)
  | .add a b | .sub a b | .mul a b | .comm a b | .anticomm a b =>
      [] :: ((allPaths a).map (0 :: ·) ++ (allPaths b).map (1 :: ·))

/-- Search rules (forward all rules + backward structural associative rules). -/
def searchRuleDirs : List (Rule × Bool) :=
  allRules.map (fun r => (r, true)) ++
    [(.mulAssoc, false), (.addAssoc, false), (.commDef, false), (.anticommDef, false)]

/-- Enumerate single-step rewrites from `e`. -/
def oneStepNeighbors (e : OpAlgExpr) : List ((List Nat × Rule × Bool) × OpAlgExpr) :=
  (allPaths e).flatMap fun path =>
    searchRuleDirs.filterMap fun (r, dir) =>
      (applyAtPath path r dir e).map fun e' => ((path, r, dir), e')

private def bfsFuel (target : OpAlgExpr) (maxVisited : Nat) :
    Nat → List (OpAlgExpr × List (List Nat × Rule × Bool)) → List OpAlgExpr →
      Option (List (List Nat × Rule × Bool))
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, (cur, trRev) :: queue, visited =>
      if cur == target then
        some trRev.reverse
      else if visited.length >= maxVisited then
        bfsFuel target maxVisited fuel queue visited
      else
        let nbrs := oneStepNeighbors cur
        let (queue', visited') := nbrs.foldl
          (init := (queue, visited))
          fun (q, vis) (stepInfo, nxt) =>
            if vis.elem nxt then (q, vis)
            else (q ++ [(nxt, stepInfo :: trRev)], nxt :: vis)
        bfsFuel target maxVisited fuel queue' visited'

/-- Bounded BFS rewrite finder over `OpAlgExpr` using kernel-reducible `List`
visited tracking (not full congruence-closure E-graph saturation), guarded by
`applyTrace` certification before returning `some tr`. Returning `none` never
refutes equality. -/
def findTrace (fuel maxVisited : Nat) (start target : OpAlgExpr) :
    Option (List (List Nat × Rule × Bool)) :=
  match bfsFuel target maxVisited fuel [(start, [])] [start] with
  | none => none
  | some tr =>
      if applyTrace tr start == some target then some tr else none

theorem findTrace_sound {R : Type*} [Ring R] {P : R} (hP : P * P = P) (env : Nat → R)
    {fuel maxVisited : Nat} {start target : OpAlgExpr}
    {tr : List (List Nat × Rule × Bool)}
    (h : findTrace fuel maxVisited start target = some tr) :
    eval P env start = eval P env target := by
  simp only [findTrace] at h
  cases hBfs : bfsFuel target maxVisited fuel [(start, [])] [start] with
  | none => simp [hBfs] at h
  | some cand =>
      simp only [hBfs] at h
      cases hApp : applyTrace cand start with
      | none => simp [hApp] at h
      | some out =>
          simp only [hApp] at h
          by_cases hEq : out = target
          · subst hEq
            simp at h
            subst h
            exact applyTrace_sound hP env cand hApp
          · have : (out == target) = false := beq_false_of_ne hEq
            simp [this] at h

section VerifiedShowcases

private def env2 {R : Type*} (x y : R) : Nat → R
  | 0 => x
  | _ => y

/-- `(P x Q)(P x Q) = 0` certified via trace replay. -/
theorem peirce12_mul_self_eq_zero_via_trace {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (x : R) :
    (P * (x * (1 - P))) * (P * (x * (1 - P))) = 0 := by
  have hTr :
      applyTrace [([], .peirce12Sq, true)] (.mul (peirce12 (.var 0)) (peirce12 (.var 0))) =
        some .zero := rfl
  simpa [eval, peirce12, qProj, env2] using applyTrace_sound hP (env2 x x) _ hTr

/-- `[P x Q, Q y P] = Z_P * {P x Q, Q y P}` certified via trace replay. -/
theorem peirce_comm_eq_zRefl_mul_anticomm_via_trace {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (x y : R) :
    (P * (x * (1 - P))) * ((1 - P) * (y * P)) -
        ((1 - P) * (y * P)) * (P * (x * (1 - P))) =
      (P - (1 - P)) *
        ((P * (x * (1 - P))) * ((1 - P) * (y * P)) +
          ((1 - P) * (y * P)) * (P * (x * (1 - P)))) := by
  have hTr :
      applyTrace [([], .peirceCommZRefl, true)]
          (.comm (peirce12 (.var 0)) (peirce21 (.var 1))) =
        some (.mul zRefl (.anticomm (peirce12 (.var 0)) (peirce21 (.var 1)))) := rfl
  simpa [eval, peirce12, peirce21, zRefl, qProj, env2] using
    applyTrace_sound hP (env2 x y) _ hTr

/-- `[x, x] = 0` certified via trace replay. -/
theorem comm_self_eq_zero_via_trace {R : Type*} [Ring R] (x : R) :
    x * x - x * x = 0 := by
  have hTr : applyTrace [([], .commSelf, true)] (.comm (.var 0) (.var 0)) = some .zero := rfl
  exact applyTrace_sound (P := (0 : R)) (zero_mul 0) (env2 x x) _ hTr

/-- `Z_P * Z_P = 1` certified via trace replay. -/
theorem zRefl_sq_eq_one_via_trace {R : Type*} [Ring R] {P : R} (hP : P * P = P) :
    (P - (1 - P)) * (P - (1 - P)) = (1 : R) := by
  have hTr : applyTrace [([], .zReflSq, true)] (.mul zRefl zRefl) = some .one := rfl
  simpa [eval, zRefl, qProj, env2] using applyTrace_sound hP (env2 (0 : R) (0 : R)) _ hTr

/-- `[P x P, P] = 0` certified via multi-step trace replay combining associativity,
`P * P = P`, and `a - a = 0`. -/
theorem comm_peirce11_proj_eq_zero_via_trace {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (x : R) :
    (P * (x * P)) * P - P * (P * (x * P)) = 0 := by
  let start := OpAlgExpr.comm (peirce11 (.var 0)) .proj
  let tr : List (List Nat × Rule × Bool) :=
    [ ([], .commDef, true)
    , ([0], .mulAssoc, true)
    , ([0, 1], .mulAssoc, true)
    , ([0, 1, 1], .projSq, true)
    , ([1], .mulAssoc, false)
    , ([1, 0], .projSq, true)
    , ([], .subSelf, true) ]
  have hTr : applyTrace tr start = some .zero := rfl
  simpa [start, eval, peirce11, env2] using applyTrace_sound hP (env2 x x) tr hTr

/-- Adversarial noncommutativity check: bounded search refuses to equate `x * y`
and `y * x`. -/
theorem findTrace_noncomm_refuted :
    findTrace 8 32 (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)) = none := by
  rfl

/-- Positive discovery check: `findTrace` actually synthesizes a certified trace
for `(P x Q)(P x Q) = 0`. -/
theorem findTrace_peirce12_sq_discovers_trace :
    (findTrace 8 32 (.mul (peirce12 (.var 0)) (peirce12 (.var 0))) .zero).isSome = true := by
  rfl

end VerifiedShowcases

section MatrixWitness

/-- Concrete rank-1 Peirce projector in `FiniteSpin.Mat2Z`. -/
def matP : Mat2Z := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Off-diagonal `(1,2)` matrix unit in `FiniteSpin.Mat2Z`. -/
def matE12 : Mat2Z := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Off-diagonal `(2,1)` matrix unit in `FiniteSpin.Mat2Z`. -/
def matE21 : Mat2Z := fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem matP_idempotent : matP * matP = matP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matP, Matrix.mul_apply]

theorem matrix2_noncomm_witness :
    matE12 * matE21 ≠ matE21 * matE12 ∧
      (matP * (matE12 * (1 - matP))) * ((1 - matP) * (matE21 * matP)) -
          ((1 - matP) * (matE21 * matP)) * (matP * (matE12 * (1 - matP))) =
        (matP - (1 - matP)) *
          ((matP * (matE12 * (1 - matP))) * ((1 - matP) * (matE21 * matP)) +
            ((1 - matP) * (matE21 * matP)) * (matP * (matE12 * (1 - matP)))) := by
  refine ⟨?_, peirce_comm_eq_zRefl_mul_anticomm_via_trace matP_idempotent matE12 matE21⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [matE12, matE21, Matrix.mul_apply] at h00

end MatrixWitness

end InfoGeometry.Algebra.OpAlgEGraph
