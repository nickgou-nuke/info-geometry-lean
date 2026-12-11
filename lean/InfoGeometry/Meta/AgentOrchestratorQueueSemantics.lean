/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Lean semantics of the Python queue's ordered selection and completion rule

BUCKET 1: Kernel-checked finite-state semantics of the ordered selection,
stage-result rule, and normal-return queue run.
BUCKET 2: Stage outcomes classify subprocess returns and skips from the
modeled environment predicates supplied to the transition relation. Ordinary
exceptions caught at a stage boundary become returned failures, matching the
Python runner's `{ok: false, skipped: false}` result.
BUCKET 3: Python execution, file mutation, JSON decoding, and report I/O are
open implementation surfaces.

This module formalizes ordered task selection and the queue's fail-closed
completion gate in `tools/infra/agent_orchestrator_queue.py`. Researcher,
Formalist, and Critic must execute successfully; Algebraist must also execute
when a SymPy witness is requested. The trace retains skipped outcomes instead
of identifying them with successful execution.
-/

namespace InfoGeometry.Meta.AgentOrchestratorQueueSemantics

/-- Index of the first status equal to the Python queue's literal
`"pending"`. -/
def firstPendingIndex? : List String → Option Nat
  | [] => none
  | status :: rest =>
      if status = "pending" then some 0
      else (firstPendingIndex? rest).map Nat.succ

theorem firstPendingIndex?_none_iff (statuses : List String) :
    firstPendingIndex? statuses = none ↔
      ∀ status, status ∈ statuses → status ≠ "pending" := by
  induction statuses with
  | nil => simp [firstPendingIndex?]
  | cons head tail ih =>
      by_cases h : head = "pending"
      · simp [firstPendingIndex?, h]
      · simp [firstPendingIndex?, h, ih]

theorem firstPendingIndex?_head (statuses : List String)
    (h : firstPendingIndex? statuses = some 0) :
    statuses.head? = some "pending" := by
  cases statuses with
  | nil => simp [firstPendingIndex?] at h
  | cons head tail =>
      by_cases hh : head = "pending"
      · simp [hh]
      · simp [firstPendingIndex?, hh] at h

theorem firstPendingIndex?_tail (head : String) (tail : List String)
    (h : head ≠ "pending") (index : Nat)
    (hi : firstPendingIndex? (head :: tail) = some (index + 1)) :
    firstPendingIndex? tail = some index := by
  have hh : head ≠ "pending" := h
  simp [firstPendingIndex?, hh] at hi
  cases index with
  | zero => simpa using hi
  | succ index => simpa using hi

/-- A selected pending task has a decomposition into a prefix with no pending
status, the selected task, and an arbitrary suffix. The returned index is
exactly the prefix length. -/
theorem firstPendingIndex?_decomposition (statuses : List String) (index : Nat)
    (h : firstPendingIndex? statuses = some index) :
    ∃ before after,
      statuses = before ++ "pending" :: after ∧
      (∀ status, status ∈ before → status ≠ "pending") ∧
      before.length = index := by
  induction statuses generalizing index with
  | nil => simp [firstPendingIndex?] at h
  | cons head tail ih =>
      by_cases hh : head = "pending"
      · subst head
        have hindex : index = 0 := by
          simpa [firstPendingIndex?] using h.symm
        subst index
        exact ⟨[], tail, by simp, by simp, rfl⟩
      · cases ht : firstPendingIndex? tail with
        | none => simp [firstPendingIndex?, hh, ht] at h
        | some selected =>
        have hindex : Nat.succ selected = index := by
          simpa [firstPendingIndex?, hh, ht] using h
        obtain ⟨before, after, hdecomp, hclean, hlen⟩ := ih selected ht
        refine ⟨head :: before, after, ?_, ?_, ?_⟩
        · simp [hdecomp]
        · intro status hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hh
          · exact hclean status hs
        · simp [hlen]
          omega

/-- Exact exit-code rule used by `run_command`: `some code` for exit, `none` for raised exception. -/
local notation "CommandTermination" => Option Int

def commandSucceeded (allowExitOne : Bool) : Option Int → Bool
  | some code => (code == 0) || (allowExitOne && (code == 1))
  | none => false

theorem commandSucceeded_exitZero (allowExitOne : Bool) :
    commandSucceeded allowExitOne (some 0) = true := by
  simp [commandSucceeded]

theorem commandSucceeded_exitOne_iff (allowExitOne : Bool) :
    commandSucceeded allowExitOne (some 1) = true ↔ allowExitOne = true := by
  cases allowExitOne <;> simp [commandSucceeded]

theorem commandSucceeded_otherExit_false (allowExitOne : Bool) (code : Int)
    (hzero : code ≠ 0) (hone : code ≠ 1) :
    commandSucceeded allowExitOne (some code) = false := by
  simp [commandSucceeded, hzero, hone]

/-- Normal-return result of the formalist branch, including source/snapshot
identity before and after the locked Lean invocation. -/
def formalistOK (leanFileExists leanProofRequested snapshotCopied
    initialSnapshotEqual buildLockAcquired : Bool)
    (termination : CommandTermination) (finalSnapshotEqual : Bool) : Bool :=
  if leanFileExists then
    snapshotCopied && initialSnapshotEqual && buildLockAcquired &&
      commandSucceeded false termination && finalSnapshotEqual
  else !leanProofRequested

theorem formalistOK_skips_unrequested_missing_file :
    formalistOK false false false false false none false = true := by
  decide

theorem formalistOK_rejects_requested_missing_file :
    formalistOK false true false false false (some (0 : Int)) false = false := by
  decide

theorem formalistOK_rejects_incomplete_execution
    (snapshotCopied initialSnapshotEqual buildLockAcquired : Bool)
    (termination : CommandTermination) (finalSnapshotEqual : Bool)
    (h : snapshotCopied = false ∨ initialSnapshotEqual = false ∨
      buildLockAcquired = false ∨ commandSucceeded false termination = false ∨
      finalSnapshotEqual = false) :
    formalistOK true true snapshotCopied initialSnapshotEqual
      buildLockAcquired termination finalSnapshotEqual = false := by
  rcases h with h | h | h | h | h
  · simp [formalistOK, h]
  · simp [formalistOK, h]
  · simp [formalistOK, h]
  · simp [formalistOK, h]
  · simp [formalistOK, h]

/-- Normal-return result of the critic branch. -/
def criticOK (criticInputExists linterExists separateSourceAndSnapshot
    initialSnapshotEqual : Bool) (termination : CommandTermination)
    (finalSnapshotEqual : Bool) : Bool :=
  if criticInputExists then
    if linterExists then
      (!separateSourceAndSnapshot || initialSnapshotEqual) &&
        commandSucceeded false termination &&
        (!separateSourceAndSnapshot || finalSnapshotEqual)
    else true
  else true

theorem criticOK_skips_without_input :
    criticOK false false false false none false = true := by
  decide

theorem criticOK_skips_without_linter :
    criticOK true false true false none false = true := by
  decide

theorem criticOK_requires_stable_snapshot :
    criticOK true true true true (some 0) false = false := by
  decide

theorem criticOK_rejects_initial_snapshot_mismatch
    (termination : CommandTermination) (finalSnapshotEqual : Bool) :
    criticOK true true true false termination finalSnapshotEqual = false := by
  simp [criticOK]

/-- A subprocess stage either did not run (`none`) or returned an `ok` result (`some ok`). -/
local notation "StageResult" => Option Bool

/-- A required stage succeeds only when it ran and returned success. -/
def stagePasses (required : Bool) : Option Bool → Bool
  | none => !required
  | some ok => ok

/-- The queue's completion gate: research, Lean, and critic must run; the
algebraist must run exactly when a SymPy witness was requested. Every stage
that did run must also report success. -/
def queueAllRequiredPasses (sympyRequired : Bool)
    (researcher algebraist formalist critic : StageResult) : Bool :=
  stagePasses true researcher && stagePasses sympyRequired algebraist &&
    stagePasses true formalist && stagePasses true critic

/-- Stage-result semantics for the labelled list consumed by Python's
`required_stages_pass`. -/
def labelledStagePasses (sympyRequired : Bool) : String × Option Bool → Bool
  | ("researcher", result) => stagePasses true result
  | ("algebraist", result) => stagePasses sympyRequired result
  | ("formalist", result) => stagePasses true result
  | ("critic", result) => stagePasses true result
  | (_, _) => false

/-- The four stage labels required by the Python queue, each exactly once. -/
def requiredStageNames : List String :=
  ["researcher", "algebraist", "formalist", "critic"]

/-- Executable validation of the Python queue's exact stage-name multiset. -/
def requiredStageLabelsValid (names : List String) : Bool :=
  names.length == 4 && names.count "researcher" == 1 &&
    names.count "algebraist" == 1 && names.count "formalist" == 1 &&
    names.count "critic" == 1

/-- List-level completion check matching the Python runner. -/
def requiredStageListPasses (sympyRequired : Bool)
    (stages : List (String × StageResult)) : Bool :=
  requiredStageLabelsValid (stages.map Prod.fst) &&
    stages.all (labelledStagePasses sympyRequired)

theorem requiredStageListPasses_length (sympyRequired : Bool)
    (stages : List (String × StageResult))
    (h : requiredStageListPasses sympyRequired stages = true) :
    stages.length = requiredStageNames.length := by
  unfold requiredStageListPasses at h
  simp only [Bool.and_eq_true, requiredStageLabelsValid] at h
  have hlen : (stages.map Prod.fst).length = 4 :=
    (Nat.beq_eq_true_eq _ _).mp h.1.1.1.1.1
  simpa [requiredStageNames] using hlen

/-- Concurrent completion order does not affect the labelled-stage gate. -/
theorem requiredStageListPasses_permutation (sympyRequired : Bool)
    (left right : List (String × StageResult))
    (hperm : List.Perm left right) :
    requiredStageListPasses sympyRequired left =
      requiredStageListPasses sympyRequired right := by
  have hnames : List.Perm (left.map Prod.fst) (right.map Prod.fst) :=
    hperm.map Prod.fst
  have hall : left.all (labelledStagePasses sympyRequired) =
      right.all (labelledStagePasses sympyRequired) :=
    List.Perm.all_eq hperm
  have hlabels : requiredStageLabelsValid (left.map Prod.fst) =
      requiredStageLabelsValid (right.map Prod.fst) := by
    simp only [requiredStageLabelsValid]
    rw [hnames.length_eq, hnames.count_eq "researcher",
      hnames.count_eq "algebraist", hnames.count_eq "formalist",
      hnames.count_eq "critic"]
  unfold requiredStageListPasses
  rw [hlabels, hall]

/-- The fixed-order tuple semantics is the list-level gate on its canonical
label ordering. -/
theorem requiredStageListPasses_canonical (sympyRequired : Bool)
    (researcher algebraist formalist critic : StageResult) :
    requiredStageListPasses sympyRequired
      [("researcher", researcher), ("algebraist", algebraist),
       ("formalist", formalist), ("critic", critic)] =
      queueAllRequiredPasses sympyRequired researcher algebraist formalist critic := by
  simp [requiredStageListPasses, labelledStagePasses,
    queueAllRequiredPasses, stagePasses]
  ac_rfl

/-- A completed label list with a duplicate required stage is rejected. -/
theorem requiredStageListPasses_duplicate_rejected :
    requiredStageListPasses false
      [("researcher", some true), ("researcher", some true),
       ("algebraist", none), ("formalist", some true),
       ("critic", some true)] = false := by
  decide

/-- A completed label list containing an unknown stage is rejected. -/
theorem requiredStageListPasses_unknown_rejected :
    requiredStageListPasses false
      [("researcher", some true), ("algebraist", none),
       ("formalist", some true), ("critic", some true),
       ("archivist", some true)] = false := by
  decide

/-- Arbitrary concurrent completion order preserves a valid queue result. -/
theorem requiredStageListPasses_concurrent_order_fixture :
    requiredStageListPasses false
      [("critic", some true), ("researcher", some true),
       ("formalist", some true), ("algebraist", none)] = true := by
  decide

def queueCompletion (sympyRequired : Bool) (researcher algebraist formalist critic : StageResult) :
    String :=
  if queueAllRequiredPasses sympyRequired researcher algebraist formalist critic then
    "done" else "failed"

theorem queueCompletion_researcher_skip_fails (sympyRequired : Bool)
    (algebraist formalist critic : StageResult) :
    queueCompletion sympyRequired none algebraist formalist critic = "failed" := by
  cases sympyRequired <;>
    simp [queueCompletion, queueAllRequiredPasses, stagePasses]

theorem queueCompletion_formalist_skip_fails (sympyRequired : Bool)
    (researcher algebraist critic : StageResult) :
    queueCompletion sympyRequired researcher algebraist none critic = "failed" := by
  cases sympyRequired <;> cases researcher <;> cases algebraist <;>
    cases critic <;> simp [queueCompletion, queueAllRequiredPasses, stagePasses]

theorem queueCompletion_critic_skip_fails (sympyRequired : Bool)
    (researcher algebraist formalist : StageResult) :
    queueCompletion sympyRequired researcher algebraist formalist none = "failed" := by
  cases sympyRequired <;> cases researcher <;> cases algebraist <;>
    cases formalist <;>
    simp [queueCompletion, queueAllRequiredPasses, stagePasses]

theorem queueCompletion_requested_algebraist_skip_fails
    (researcher formalist critic : StageResult) :
    queueCompletion true researcher none formalist critic = "failed" := by
  cases researcher <;> cases formalist <;> cases critic <;>
    simp [queueCompletion, queueAllRequiredPasses, stagePasses]

/-- Source behavior for the Researcher subprocess. -/
def researcherResult (hasSearchRoots hasRipgrep : Bool)
    (termination : CommandTermination) : StageResult :=
  if hasSearchRoots && hasRipgrep then
    some (commandSucceeded true termination)
  else none

/-- Source behavior for the optional SymPy stage. -/
def algebraistResult (sympyFileExists sympyRequired pythonHasSympy : Bool)
    (termination : CommandTermination) : StageResult :=
  if sympyFileExists then
    if pythonHasSympy then some (commandSucceeded false termination)
    else some false
  else if sympyRequired then some false else none

/-- Source behavior for Lean elaboration. -/
def formalistResult (leanFileExists leanProofRequested snapshotCopied
    initialSnapshotEqual buildLockAcquired : Bool)
    (termination : CommandTermination) (finalSnapshotEqual : Bool) : StageResult :=
  if leanFileExists then
    some (formalistOK leanFileExists leanProofRequested snapshotCopied
      initialSnapshotEqual buildLockAcquired termination finalSnapshotEqual)
  else if leanProofRequested then some false else none

/-- Source behavior for the critic stage; absent input or linter is a skip. -/
def criticResult (criticInputExists linterExists separateSourceAndSnapshot
    initialSnapshotEqual : Bool) (termination : CommandTermination)
    (finalSnapshotEqual : Bool) : StageResult :=
  if criticInputExists && linterExists then
    some (criticOK criticInputExists linterExists separateSourceAndSnapshot
      initialSnapshotEqual termination finalSnapshotEqual)
  else none

/-- Queue execution state: `(phase : Fin 7, sympyRequired, researcher, algebraist, formalist, critic)`. -/
local notation "QueueRun" =>
  Fin 7 × Bool × Option Bool × Option Bool × Option Bool × Option Bool

def qrPending : QueueRun := (0, false, none, none, none, none)
def qrRunning : QueueRun := (1, false, none, none, none, none)
def qrGrounded (sympyRequired : Bool) (r a : Option Bool) : QueueRun :=
  (2, sympyRequired, r, a, none, none)
def qrFormalized (sympyRequired : Bool) (r a f : Option Bool) : QueueRun :=
  (3, sympyRequired, r, a, f, none)
def qrCriticized (sympyRequired : Bool) (r a f c : Option Bool) : QueueRun :=
  (4, sympyRequired, r, a, f, c)
def qrDone (sympyRequired : Bool) (r a f c : Option Bool) : QueueRun :=
  (5, sympyRequired, r, a, f, c)
def qrFailed (sympyRequired : Bool) (r a f c : Option Bool) : QueueRun :=
  (6, sympyRequired, r, a, f, c)

def queueStep (left right : QueueRun) : Prop :=
  (left = qrPending ∧ right = qrRunning) ∨
  (∃ (sympyRequired hasSearchRoots hasRipgrep sympyFileExists pythonHasSympy : Bool)
      (researcherTermination algebraistTermination : CommandTermination),
    left = qrRunning ∧
    right = qrGrounded sympyRequired
      (researcherResult hasSearchRoots hasRipgrep researcherTermination)
      (algebraistResult sympyFileExists sympyRequired pythonHasSympy algebraistTermination)) ∨
  (∃ (sympyRequired hasSearchRoots hasRipgrep sympyFileExists pythonHasSympy : Bool)
      (algebraistTermination : CommandTermination),
    left = qrRunning ∧
    right = qrGrounded sympyRequired (some false)
      (algebraistResult sympyFileExists sympyRequired pythonHasSympy algebraistTermination)) ∨
  (∃ (sympyRequired hasSearchRoots hasRipgrep sympyFileExists : Bool)
      (researcherTermination : CommandTermination),
    left = qrRunning ∧
    right = qrGrounded sympyRequired
      (researcherResult hasSearchRoots hasRipgrep researcherTermination) (some false)) ∨
  (∃ (sympyRequired : Bool) (researcher algebraist : StageResult)
      (leanFileExists leanProofRequested snapshotCopied initialSnapshotEqual
        buildLockAcquired : Bool) (termination : CommandTermination) (finalSnapshotEqual : Bool),
    left = qrGrounded sympyRequired researcher algebraist ∧
    right = qrFormalized sympyRequired researcher algebraist
      (formalistResult leanFileExists leanProofRequested snapshotCopied
        initialSnapshotEqual buildLockAcquired termination finalSnapshotEqual)) ∨
  (∃ (sympyRequired : Bool) (researcher algebraist : StageResult),
    left = qrGrounded sympyRequired researcher algebraist ∧
    right = qrFormalized sympyRequired researcher algebraist (some false)) ∨
  (∃ (sympyRequired : Bool) (researcher algebraist formalist : StageResult)
      (criticInputExists linterExists separateSourceAndSnapshot initialSnapshotEqual : Bool)
      (termination : CommandTermination) (finalSnapshotEqual : Bool),
    left = qrFormalized sympyRequired researcher algebraist formalist ∧
    right = qrCriticized sympyRequired researcher algebraist formalist
      (criticResult criticInputExists linterExists separateSourceAndSnapshot
        initialSnapshotEqual termination finalSnapshotEqual)) ∨
  (∃ (sympyRequired : Bool) (researcher algebraist formalist : StageResult),
    left = qrFormalized sympyRequired researcher algebraist formalist ∧
    right = qrCriticized sympyRequired researcher algebraist formalist (some false)) ∨
  (∃ (sympyRequired : Bool) (researcher algebraist formalist critic : StageResult),
    left = qrCriticized sympyRequired researcher algebraist formalist critic ∧
    right = if queueAllRequiredPasses sympyRequired researcher algebraist formalist critic then
        qrDone sympyRequired researcher algebraist formalist critic
      else qrFailed sympyRequired researcher algebraist formalist critic)

local notation "queueReaches" => Relation.ReflTransGen queueStep

def queueInvariant : QueueRun → Prop
  | (5, sympyRequired, researcher, algebraist, formalist, critic) =>
      queueAllRequiredPasses sympyRequired researcher algebraist formalist critic = true
  | (6, sympyRequired, researcher, algebraist, formalist, critic) =>
      queueAllRequiredPasses sympyRequired researcher algebraist formalist critic = false
  | _ => True

theorem queueStep_target_invariant {left right : QueueRun}
    (h : queueStep left right) : queueInvariant right := by
  rcases h with ⟨_, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ |
    ⟨sympyRequired, researcher, algebraist, formalist, critic, _, rfl⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · by_cases hpass : queueAllRequiredPasses sympyRequired researcher algebraist formalist critic = true
    · simp [queueInvariant, qrDone, hpass]
    · simp [queueInvariant, qrFailed, hpass]

theorem queueReaches_preserves_invariant {left right : QueueRun}
    (h : queueReaches left right) (hinvariant : queueInvariant left) :
    queueInvariant right := by
  cases h with
  | refl => exact hinvariant
  | tail _ hstep => exact queueStep_target_invariant hstep

/-- A completed queue run has executed every mandatory stage successfully. -/
theorem queueReaches_done_requires_success (sympyRequired : Bool)
    (researcher algebraist formalist critic : StageResult)
    (h : queueReaches qrPending
      (qrDone sympyRequired researcher algebraist formalist critic)) :
    stagePasses true researcher = true ∧
      stagePasses sympyRequired algebraist = true ∧
      stagePasses true formalist = true ∧ stagePasses true critic = true := by
  have hInvariant := queueReaches_preserves_invariant h trivial
  simp only [queueInvariant, qrDone, queueAllRequiredPasses, Bool.and_eq_true] at hInvariant
  rcases hInvariant with ⟨⟨⟨hResearcher, hAlgebraist⟩, hFormalist⟩, hCritic⟩
  exact ⟨hResearcher, hAlgebraist, hFormalist, hCritic⟩

/-- Constructive path with all mandatory stages executed successfully and
the optional SymPy stage intentionally skipped. -/
theorem all_success_queue_reaches_done :
    queueReaches qrPending (qrDone false (some true) none
      (some true) (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, true, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, some true, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, none, some true, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A researcher skip cannot pass the queue's completion gate. -/
theorem skipped_researcher_queue_reaches_failed :
    queueReaches qrPending (qrFailed false none none
      (some true) (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, false, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, none, none, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, none, none, some true, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, none, none, some true, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A Lean stage skip cannot pass even when all other checks succeed. -/
theorem skipped_formalist_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some true) none
      none (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, true, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, false, false, false, false, false, some 0, false, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, none, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, none, none, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A critic skip cannot pass even when the proof and other stages succeeded. -/
theorem skipped_critic_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some true) none
      (some true) none) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, true, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, some true, false, false, false, false, none, false, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, none, some true, none, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A researcher runner exception is caught as `ok = false` and carried
through the remaining stages to terminal failure. -/
theorem researcher_exception_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some false) none
      (some true) (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨false, true, true, false, false, none, rfl, rfl⟩))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some false, none, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some false, none, some true, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some false, none, some true, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- An algebraist runner exception is retained as a failed stage even when
SymPy was optional, so task completion still fails. -/
theorem algebraist_exception_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some true) (some false)
      (some true) (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, true, true, false, some 0, rfl, rfl⟩)))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, some false, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, some false, some true, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, some false, some true, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A formalist runner exception is caught and reaches terminal task failure. -/
theorem formalist_exception_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some true) none
      (some false) (some true)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, true, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, rfl, rfl⟩)))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, some false, true, true, true, true, some 0, true, rfl, rfl⟩))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, none, some false, some true, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

/-- A critic runner exception is caught and reaches terminal task failure. -/
theorem critic_exception_queue_reaches_failed :
    queueReaches qrPending (qrFailed false (some true) none
      (some true) (some false)) := by
  refine Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inl ⟨false, true, true, false, false, some 0, none, rfl, rfl⟩)) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, true, true, true, true, true, some 0, true, rfl, rfl⟩))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, some true, none, some true, rfl, rfl⟩)))))))) ?_
  refine Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, some true, none, some true, some false, rfl, rfl⟩)))))))) ?_
  exact Relation.ReflTransGen.refl

end InfoGeometry.Meta.AgentOrchestratorQueueSemantics
