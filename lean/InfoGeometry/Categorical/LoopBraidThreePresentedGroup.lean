/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A presented three-strand loop-braid group

This file records the standard three-strand presentation algebraically.  The
group is defined by generators and relators, rather than by a structure whose
fields assume the desired relations.  The additional welded relation (L3) is
deliberately not included: adding it defines a quotient of the loop braid
group, not the loop braid group itself.
-/

namespace InfoGeometry.Categorical.LoopBraidThreePresentedGroup

inductive Generator where
  | sigmaOne
  | sigmaTwo
  | tauOne
  | tauTwo
  deriving DecidableEq

open Generator

private def wordBraid : FreeGroup Generator :=
  FreeGroup.of sigmaOne * FreeGroup.of sigmaTwo * FreeGroup.of sigmaOne *
    (FreeGroup.of sigmaTwo * FreeGroup.of sigmaOne * FreeGroup.of sigmaTwo)⁻¹

private def wordTauBraid : FreeGroup Generator :=
  FreeGroup.of tauOne * FreeGroup.of tauTwo * FreeGroup.of tauOne *
    (FreeGroup.of tauTwo * FreeGroup.of tauOne * FreeGroup.of tauTwo)⁻¹

private def wordTauOneSq : FreeGroup Generator :=
  FreeGroup.of tauOne * FreeGroup.of tauOne

private def wordTauTwoSq : FreeGroup Generator :=
  FreeGroup.of tauTwo * FreeGroup.of tauTwo

/- The reverse form of (L1), valid in the standard presentation. -/
private def wordMixedL1 : FreeGroup Generator :=
  FreeGroup.of sigmaOne * FreeGroup.of tauTwo * FreeGroup.of tauOne *
    (FreeGroup.of tauTwo * FreeGroup.of tauOne * FreeGroup.of sigmaTwo)⁻¹

/- The standard (L2) relation.  The distinct relation (L3) is not imposed. -/
private def wordMixedL2 : FreeGroup Generator :=
  FreeGroup.of sigmaOne * FreeGroup.of sigmaTwo * FreeGroup.of tauOne *
    (FreeGroup.of tauTwo * FreeGroup.of sigmaOne * FreeGroup.of sigmaTwo)⁻¹

def relations : Set (FreeGroup Generator) :=
  {wordBraid, wordTauBraid, wordTauOneSq, wordTauTwoSq, wordMixedL1, wordMixedL2}

/-- The algebraic three-strand loop-braid presentation. -/
abbrev LoopBraid3 := PresentedGroup relations

def sigmaOne : LoopBraid3 := PresentedGroup.of Generator.sigmaOne
def sigmaTwo : LoopBraid3 := PresentedGroup.of Generator.sigmaTwo
def tauOne : LoopBraid3 := PresentedGroup.of Generator.tauOne
def tauTwo : LoopBraid3 := PresentedGroup.of Generator.tauTwo

theorem sigmaOne_sigmaTwo_artin :
    sigmaOne * sigmaTwo * sigmaOne = sigmaTwo * sigmaOne * sigmaTwo := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordBraid)
    (by simp [relations])
  dsimp [wordBraid] at h
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

theorem tauOne_tauTwo_coxeter :
    tauOne * tauTwo * tauOne = tauTwo * tauOne * tauTwo := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordTauBraid)
    (by simp [relations])
  dsimp [wordTauBraid] at h
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

@[simp] theorem tauOne_sq : tauOne * tauOne = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordTauOneSq)
    (by simp [relations])
  dsimp [wordTauOneSq] at h
  change PresentedGroup.mk relations (FreeGroup.of Generator.tauOne) *
    PresentedGroup.mk relations (FreeGroup.of Generator.tauOne) = 1
  exact h

@[simp] theorem tauTwo_sq : tauTwo * tauTwo = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordTauTwoSq)
    (by simp [relations])
  dsimp [wordTauTwoSq] at h
  change PresentedGroup.mk relations (FreeGroup.of Generator.tauTwo) *
    PresentedGroup.mk relations (FreeGroup.of Generator.tauTwo) = 1
  exact h

theorem sigmaOne_tauTwo_tauOne_mixed :
    sigmaOne * tauTwo * tauOne = tauTwo * tauOne * sigmaTwo := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordMixedL1)
    (by simp [relations])
  dsimp [wordMixedL1] at h
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

theorem sigmaOne_sigmaTwo_tauOne_mixed :
    sigmaOne * sigmaTwo * tauOne = tauTwo * sigmaOne * sigmaTwo := by
  have h := PresentedGroup.one_of_mem (rels := relations) (x := wordMixedL2)
    (by simp [relations])
  dsimp [wordMixedL2] at h
  simp only [map_mul, map_inv] at h
  exact eq_of_mul_inv_eq_one h

/-- The product of the adjacent permutation generators conjugates the first
braid generator to the second.  This follows from (L1) and the two involution
relators. -/
theorem tauCycle_conjugates_sigmaOne :
    (tauOne * tauTwo) * sigmaOne * (tauOne * tauTwo)⁻¹ = sigmaTwo := by
  have hinv : (tauOne * tauTwo)⁻¹ = tauTwo * tauOne := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left tauOne_sq,
      inv_eq_of_mul_eq_one_left tauTwo_sq]
  rw [hinv]
  calc
    tauOne * tauTwo * sigmaOne * (tauTwo * tauOne) =
        tauOne * tauTwo * (sigmaOne * tauTwo * tauOne) := by
          simp only [mul_assoc]
    _ = tauOne * tauTwo * (tauTwo * tauOne * sigmaTwo) := by
          rw [sigmaOne_tauTwo_tauOne_mixed]
    _ = tauOne * (tauTwo * tauTwo) * tauOne * sigmaTwo := by
          simp only [mul_assoc]
    _ = tauOne * 1 * tauOne * sigmaTwo := by rw [tauTwo_sq]
    _ = sigmaTwo := by simp [tauOne_sq]

/-- The adjacent welded transpositions have a cycle whose cube is the
identity. This follows from the Coxeter relation and the two involution
relations in the presented group; it does not assert that the cycle is
nontrivial. -/
theorem tauCycle_cube : (tauOne * tauTwo) ^ 3 = 1 := by
  calc
    (tauOne * tauTwo) ^ 3 =
        (tauOne * tauTwo * tauOne) * (tauTwo * tauOne * tauTwo) := by
          simp [pow_succ, mul_assoc]
    _ = (tauTwo * tauOne * tauTwo) * (tauTwo * tauOne * tauTwo) := by
          rw [tauOne_tauTwo_coxeter]
    _ = tauTwo * tauOne * (tauTwo * tauTwo) * tauOne * tauTwo := by
          simp only [mul_assoc]
    _ = tauTwo * tauOne * 1 * tauOne * tauTwo := by rw [tauTwo_sq]
    _ = tauTwo * (tauOne * tauOne) * tauTwo := by simp only [mul_one, mul_assoc]
    _ = tauTwo * 1 * tauTwo := by rw [tauOne_sq]
    _ = 1 := by simp [tauTwo_sq]

private def countermodelBraid : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2 * Equiv.swap 0 1

private def countermodelTauOne : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def countermodelTauTwo : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem countermodelTau_braid :
    countermodelTauOne * countermodelTauTwo * countermodelTauOne =
      countermodelTauTwo * countermodelTauOne * countermodelTauTwo := by
  ext i
  fin_cases i <;> decide

private theorem countermodel_mixed_one :
    countermodelBraid * countermodelTauTwo * countermodelTauOne =
      countermodelTauTwo * countermodelTauOne * countermodelBraid := by
  ext i
  fin_cases i <;> decide

private theorem countermodel_mixed_two :
    countermodelBraid * countermodelBraid * countermodelTauOne =
      countermodelTauTwo * countermodelBraid * countermodelBraid := by
  ext i
  fin_cases i <;> decide

private def loopBraidCountermodelGenerator : Generator → Equiv.Perm (Fin 3)
  | .sigmaOne | .sigmaTwo => countermodelBraid
  | .tauOne => countermodelTauOne
  | .tauTwo => countermodelTauTwo

/-- An explicit three-letter representation of the presented loop-braid
group. Its defining relators are checked against the actual permutations. -/
noncomputable def toS3Countermodel :
    LoopBraid3 →* Equiv.Perm (Fin 3) :=
  PresentedGroup.toGroup (rels := relations) (f := loopBraidCountermodelGenerator) (by
    intro r hr
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h | h | h | h | h | h
    · subst r
      simp [wordBraid, loopBraidCountermodelGenerator]
    · subst r
      simp [wordTauBraid, loopBraidCountermodelGenerator, countermodelTau_braid]
    · subst r
      simp [wordTauOneSq, loopBraidCountermodelGenerator, countermodelTauOne]
    · subst r
      simp [wordTauTwoSq, loopBraidCountermodelGenerator, countermodelTauTwo]
    · subst r
      simp [wordMixedL1, loopBraidCountermodelGenerator, countermodel_mixed_one]
    · subst r
      simp [wordMixedL2, loopBraidCountermodelGenerator, countermodel_mixed_two])

/-- The cycle has exact order three: its cube is one and its first two
positive powers are nonidentity. -/
theorem tauCycle_has_exact_order_three :
    (tauOne * tauTwo) ^ 3 = 1 ∧
      tauOne * tauTwo ≠ 1 ∧ (tauOne * tauTwo) ^ 2 ≠ 1 := by
  have hcube := tauCycle_cube
  have hne : tauOne * tauTwo ≠ 1 := by
    intro h
    have hm := congrArg toS3Countermodel h
    have hperm : countermodelTauOne * countermodelTauTwo = 1 := by
      simpa [toS3Countermodel, tauOne, tauTwo,
        loopBraidCountermodelGenerator] using hm
    have hzero := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hperm
    norm_num [countermodelTauOne, countermodelTauTwo, Equiv.swap_apply_def] at hzero
  have hsq : (tauOne * tauTwo) ^ 2 ≠ 1 := by
    intro h
    apply hne
    have hpow : (tauOne * tauTwo) ^ 3 = tauOne * tauTwo := by
      calc
        (tauOne * tauTwo) ^ 3 = (tauOne * tauTwo) ^ 2 * (tauOne * tauTwo) := by
          rw [pow_succ]
        _ = 1 * (tauOne * tauTwo) := by rw [h]
        _ = tauOne * tauTwo := one_mul _
    rw [hcube] at hpow
    exact hpow.symm
  exact ⟨hcube, hne, hsq⟩

/-- The crossed equation `τ₁ σ₂ σ₁ = σ₂ σ₁ τ₂` is not a relator of the
loop-braid group: the explicit three-letter representation satisfies the
standard presentation but separates the two sides. This is the forbidden
move obstruction, not a relation to add to the presentation. -/
theorem forbidden_mixed_move_fails :
    tauOne * sigmaTwo * sigmaOne ≠ sigmaTwo * sigmaOne * tauTwo := by
  intro h
  have hm := congrArg toS3Countermodel h
  have hperm :
      countermodelTauOne * countermodelBraid * countermodelBraid =
        countermodelBraid * countermodelBraid * countermodelTauTwo := by
    simpa [toS3Countermodel, tauOne, tauTwo, sigmaOne, sigmaTwo,
      loopBraidCountermodelGenerator] using hm
  have hzero := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hperm
  norm_num [countermodelBraid, countermodelTauOne, countermodelTauTwo,
    Equiv.swap_apply_def] at hzero

end InfoGeometry.Categorical.LoopBraidThreePresentedGroup
