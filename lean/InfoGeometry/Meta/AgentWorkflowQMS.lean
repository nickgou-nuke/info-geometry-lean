/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# Finite transition semantics for contract-gated theorem review

The event list is the executable history of one task. Candidate checks are
recorded as ordinary protocol events; QMS acceptance is reachable only after
the contract event, the ordered check sequence, and distinct review identities.
Retries and requested revisions advance the attempt generation and reset the
active check sequence while retaining the history.
-/

namespace InfoGeometry.Meta.AgentWorkflowQMS

abbrev CheckId := Fin 6
private def cidLeanFile : CheckId := 0
private def cidTargetedBuild : CheckId := 1
private def cidStrictChecks : CheckId := 2
private def cidAxiomAudit : CheckId := 3
private def cidAuthorReview : CheckId := 4
private def cidQualityReview : CheckId := 5

abbrev Result := Fin 4
private def resPassed : Result := 0
private def resFailed : Result := 1
private def resSkipped : Result := 2
private def resChangesRequested : Result := 3

abbrev Phase := Fin 5
private def phIntake : Phase := 0
private def phContractAccepted : Phase := 1
private def phCandidateFixed : Phase := 2
private def phQmsAccepted : Phase := 3
private def phBlocked : Phase := 4

/-- A result event:
`((taskKey, contractKey, sourceManifestKey, attempt, revision, check, result, producer, commandKey, artifactKey),`
` (referenceTaskKey, referenceContractKey, referenceManifestKey, referenceAttempt, referenceRevision, referenceCheck, referenceCommandKey, referenceArtifactKey))`. -/
abbrev CheckEvent :=
  (Nat × Nat × Nat × Nat × Nat × Fin 6 × Fin 4 × Nat × Nat × Nat) ×
  (Nat × Nat × Nat × Nat × Nat × Fin 6 × Nat × Nat)

private def ceTaskKey (e : CheckEvent) : Nat := e.1.1
private def ceContractKey (e : CheckEvent) : Nat := e.1.2.1
private def ceSourceManifestKey (e : CheckEvent) : Nat := e.1.2.2.1
private def ceAttempt (e : CheckEvent) : Nat := e.1.2.2.2.1
private def ceRevision (e : CheckEvent) : Nat := e.1.2.2.2.2.1
private def ceCheck (e : CheckEvent) : CheckId := e.1.2.2.2.2.2.1
private def ceResult (e : CheckEvent) : Result := e.1.2.2.2.2.2.2.1
private def ceProducer (e : CheckEvent) : Nat := e.1.2.2.2.2.2.2.2.1
private def ceCommandKey (e : CheckEvent) : Nat := e.1.2.2.2.2.2.2.2.2.1
private def ceArtifactKey (e : CheckEvent) : Nat := e.1.2.2.2.2.2.2.2.2.2
private def ceRefTaskKey (e : CheckEvent) : Nat := e.2.1
private def ceRefContractKey (e : CheckEvent) : Nat := e.2.2.1
private def ceRefManifestKey (e : CheckEvent) : Nat := e.2.2.2.1
private def ceRefAttempt (e : CheckEvent) : Nat := e.2.2.2.2.1
private def ceRefRevision (e : CheckEvent) : Nat := e.2.2.2.2.2.1
private def ceRefCheck (e : CheckEvent) : CheckId := e.2.2.2.2.2.2.1
private def ceRefCommandKey (e : CheckEvent) : Nat := e.2.2.2.2.2.2.2.1
private def ceRefArtifactKey (e : CheckEvent) : Nat := e.2.2.2.2.2.2.2.2

/-- Protocol event `(tag, manifestKey, author, checkEventOpt)`. -/
abbrev Event := Fin 7 × Nat × Nat × Option CheckEvent

local instance : DecidableEq (Fin 6 × Fin 4 × Nat × Nat × Nat) :=
  fun a b => instDecidableEqProd a b
local instance : DecidableEq (Nat × Nat × Nat × Nat × Nat × Fin 6 × Fin 4 × Nat × Nat × Nat) :=
  fun a b => instDecidableEqProd a b
local instance : DecidableEq (Nat × Fin 6 × Nat × Nat) :=
  fun a b => instDecidableEqProd a b
local instance : DecidableEq (Nat × Nat × Nat × Nat × Nat × Fin 6 × Nat × Nat) :=
  fun a b => instDecidableEqProd a b
local instance : DecidableEq CheckEvent :=
  fun a b => instDecidableEqProd a b
local instance : DecidableEq Event :=
  fun a b => instDecidableEqProd a b
private def evAcceptContract : Event := (0, 0, 0, none)
private def evSubmitCandidate (manifest author : Nat) : Event := (1, manifest, author, none)
private def evRecordCheck (item : CheckEvent) : Event := (2, 0, 0, some item)
private def evRetry : Event := (3, 0, 0, none)
private def evReviseCandidate (manifest author : Nat) : Event := (4, manifest, author, none)
private def evAcceptQMS : Event := (5, 0, 0, none)
private def evMalformedInput : Event := (6, 0, 0, none)

/-- QMS acceptance record: `(taskKey, contractKey, initialManifestKey, sourceManifestKey, attempt, author, authorReviewer, qualityReviewer)`. -/
abbrev AcceptanceRecord := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
private def arTaskKey (r : AcceptanceRecord) : Nat := r.1
private def arContractKey (r : AcceptanceRecord) : Nat := r.2.1
private def arInitialManifestKey (r : AcceptanceRecord) : Nat := r.2.2.1
private def arSourceManifestKey (r : AcceptanceRecord) : Nat := r.2.2.2.1
private def arAttempt (r : AcceptanceRecord) : Nat := r.2.2.2.2.1
private def arAuthor (r : AcceptanceRecord) : Nat := r.2.2.2.2.2.1
private def arAuthorReviewer (r : AcceptanceRecord) : Nat := r.2.2.2.2.2.2.1
private def arQualityReviewer (r : AcceptanceRecord) : Nat := r.2.2.2.2.2.2.2

/-- Protocol state: `((phase, taskKey, contractKey, initialManifestKey, sourceManifestKey, attempt, revision, author), (history, currentChecks, acceptance))`. -/
abbrev State :=
  (Fin 5 × Nat × Nat × Nat × Nat × Nat × Nat × Nat) ×
  (List Event × List CheckEvent × Option AcceptanceRecord)

private def stPhase (s : State) : Phase := s.1.1
private def stTaskKey (s : State) : Nat := s.1.2.1
private def stContractKey (s : State) : Nat := s.1.2.2.1
private def stInitialManifestKey (s : State) : Nat := s.1.2.2.2.1
private def stSourceManifestKey (s : State) : Nat := s.1.2.2.2.2.1
private def stAttempt (s : State) : Nat := s.1.2.2.2.2.2.1
private def stRevision (s : State) : Nat := s.1.2.2.2.2.2.2.1
private def stAuthor (s : State) : Nat := s.1.2.2.2.2.2.2.2
private def stHistory (s : State) : List Event := s.2.1
private def stCurrentChecks (s : State) : List CheckEvent := s.2.2.1
private def stAcceptance (s : State) : Option AcceptanceRecord := s.2.2.2

def initial (taskKey contractKey sourceManifestKey : Nat) : State :=
  ((phIntake, taskKey, contractKey, sourceManifestKey, sourceManifestKey, 0, 0, 0),
   ([], [], none))

def requiredChecks : List CheckId :=
  [cidLeanFile, cidTargetedBuild, cidStrictChecks, cidAxiomAudit, cidAuthorReview, cidQualityReview]

def checkCode (c : CheckId) : Nat := c.1 + 1

def nextRequiredCheck (checks : List CheckEvent) : Option CheckId :=
  requiredChecks.find? (fun check => !(checks.any (fun item => ceCheck item == check)))

def eventBelongsTo (state : State) (item : CheckEvent) : Bool :=
  ceTaskKey item == stTaskKey state &&
    ceContractKey item == stContractKey state &&
    ceSourceManifestKey item == stSourceManifestKey state &&
    ceAttempt item == stAttempt state &&
    ceRevision item == stRevision state

def referenceMatches (item : CheckEvent) : Bool :=
  ceTaskKey item == ceRefTaskKey item &&
    ceContractKey item == ceRefContractKey item &&
    ceSourceManifestKey item == ceRefManifestKey item &&
    ceAttempt item == ceRefAttempt item &&
    ceRevision item == ceRefRevision item &&
    ceCheck item == ceRefCheck item &&
    ceCommandKey item == ceRefCommandKey item &&
    ceArtifactKey item == ceRefArtifactKey item

def reviewerDistinct (state : State) : Bool := Id.run do
  let authors := (stCurrentChecks state).filter (fun item => ceCheck item == cidAuthorReview)
  let quality := (stCurrentChecks state).filter (fun item => ceCheck item == cidQualityReview)
  let authorsApart := authors.all (fun item => ceProducer item != stAuthor state)
  let qualityApart := quality.all (fun item => ceProducer item != stAuthor state)
  let reviewsApart := authors.all (fun authorReview =>
    quality.all (fun qualityReview => ceProducer authorReview != ceProducer qualityReview))
  return authorsApart && qualityApart && reviewsApart

/-- Equal events collapse under `eraseDups`; distinct events for one check
remain visible and fail the consistency test. -/
def noConflictingResults (checks : List CheckEvent) : Bool :=
  checks.all (fun left => checks.all (fun right =>
    if ceCheck left == ceCheck right then left == right else true))

def qmsReady (state : State) : Bool := Id.run do
  let canonical := (stCurrentChecks state).eraseDups
  let everyCheck := requiredChecks.all (fun check =>
    canonical.any (fun item => ceCheck item == check))
  let eachResultCurrentAndPassed := canonical.all (fun item =>
    eventBelongsTo state item && referenceMatches item && ceResult item == resPassed)
  return everyCheck && eachResultCurrentAndPassed &&
    noConflictingResults (stCurrentChecks state) && reviewerDistinct state

def producerOfCheck (state : State) (check : CheckId) : Option Nat :=
  ((stCurrentChecks state).find? (fun item => ceCheck item == check)).map ceProducer

def acceptanceRecordFor (state : State) : Option AcceptanceRecord :=
  if qmsReady state then
    match producerOfCheck state cidAuthorReview,
        producerOfCheck state cidQualityReview with
    | some authorReviewer, some qualityReviewer =>
        some (stTaskKey state, stContractKey state, stInitialManifestKey state,
          stSourceManifestKey state, stAttempt state, stAuthor state,
          authorReviewer, qualityReviewer)
    | _, _ => none
  else none

theorem acceptanceRecordFor_binds_task_contract_manifest
    (state : State) (record : AcceptanceRecord)
    (h : acceptanceRecordFor state = some record) :
    arTaskKey record = stTaskKey state ∧
      arContractKey record = stContractKey state ∧
      arInitialManifestKey record = stInitialManifestKey state ∧
      arSourceManifestKey record = stSourceManifestKey state ∧
      arAttempt record = stAttempt state := by
  by_cases hready : qmsReady state
  · cases hauthor : producerOfCheck state cidAuthorReview with
    | none => simp [acceptanceRecordFor, hready, hauthor] at h
    | some authorReviewer =>
        cases hquality : producerOfCheck state cidQualityReview with
        | none => simp [acceptanceRecordFor, hready, hauthor, hquality] at h
        | some qualityReviewer =>
            simp [acceptanceRecordFor, hready, hauthor, hquality] at h
            cases h
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [acceptanceRecordFor, hready] at h

theorem acceptanceRecordFor_binds_participant_ids
    (state : State) (record : AcceptanceRecord)
    (h : acceptanceRecordFor state = some record) :
    arAuthor record = stAuthor state ∧
      ∃ authorReviewer qualityReviewer,
        producerOfCheck state cidAuthorReview = some authorReviewer ∧
        producerOfCheck state cidQualityReview = some qualityReviewer ∧
        arAuthorReviewer record = authorReviewer ∧
        arQualityReviewer record = qualityReviewer := by
  by_cases hready : qmsReady state
  · cases hauthor : producerOfCheck state cidAuthorReview with
    | none => simp [acceptanceRecordFor, hready, hauthor] at h
    | some authorReviewer =>
        cases hquality : producerOfCheck state cidQualityReview with
        | none => simp [acceptanceRecordFor, hready, hauthor, hquality] at h
        | some qualityReviewer =>
            simp [acceptanceRecordFor, hready, hauthor, hquality] at h
            cases h
            exact ⟨rfl, authorReviewer, qualityReviewer, rfl, rfl, rfl, rfl⟩
  · simp [acceptanceRecordFor, hready] at h

def authorReviewRequestedChanges (state : State) : Bool :=
  (stCurrentChecks state).any (fun item =>
    ceCheck item == cidAuthorReview && ceResult item == resChangesRequested &&
      eventBelongsTo state item)

def canRecord (state : State) (item : CheckEvent) : Bool := Id.run do
  let duplicateCheck := (stCurrentChecks state).any (fun old => ceCheck old == ceCheck item)
  let nextCheck := nextRequiredCheck (stCurrentChecks state) == some (ceCheck item)
  let priorAuthorReviewPassed :=
    if ceCheck item == cidQualityReview then
      (stCurrentChecks state).any (fun old => ceCheck old == cidAuthorReview &&
        ceResult old == resPassed && eventBelongsTo state old)
    else true
  return eventBelongsTo state item && (duplicateCheck || nextCheck) &&
    priorAuthorReviewPassed

def appendHistory (state : State) (event : Event) (phase : Phase) : State :=
  ((phase, stTaskKey state, stContractKey state, stInitialManifestKey state,
    stSourceManifestKey state, stAttempt state, stRevision state, stAuthor state),
   (stHistory state ++ [event], stCurrentChecks state, stAcceptance state))

def checkResultPhase : Result → Phase
  | ⟨1, _⟩ | ⟨2, _⟩ => phBlocked
  | ⟨0, _⟩ | ⟨3, _⟩ => phCandidateFixed

private def advance (state : State) (event : Event) : Option State :=
  match event.1 with
  | ⟨0, _⟩ =>
      if stPhase state == phIntake then
        some (appendHistory state evAcceptContract phContractAccepted)
      else none
  | ⟨1, _⟩ =>
      let manifest := event.2.1
      let author := event.2.2.1
      if stPhase state == phContractAccepted && decide (evAcceptContract ∈ stHistory state) then
        let s' := appendHistory state (evSubmitCandidate manifest author) phCandidateFixed
        some ((stPhase s', stTaskKey s', stContractKey s', stInitialManifestKey s',
          manifest, stAttempt s', stRevision s', author),
          (stHistory s', [], none))
      else none
  | ⟨2, _⟩ =>
      match event.2.2.2 with
      | some item =>
          if stPhase state == phCandidateFixed && canRecord state item then
            let s' := appendHistory state (evRecordCheck item) (checkResultPhase (ceResult item))
            some (s'.1, (stHistory s', stCurrentChecks s' ++ [item], stAcceptance s'))
          else none
      | none => none
  | ⟨3, _⟩ =>
      if (stPhase state == phCandidateFixed || stPhase state == phBlocked) &&
          decide (evAcceptContract ∈ stHistory state) then
        let s' := appendHistory state evRetry phCandidateFixed
        some ((stPhase s', stTaskKey s', stContractKey s', stInitialManifestKey s',
          stSourceManifestKey s', stAttempt s' + 1, stRevision s', stAuthor s'),
          (stHistory s', [], none))
      else none
  | ⟨4, _⟩ =>
      let manifest := event.2.1
      let author := event.2.2.1
      if stPhase state == phCandidateFixed && authorReviewRequestedChanges state then
        let s' := appendHistory state (evReviseCandidate manifest author) phCandidateFixed
        some ((stPhase s', stTaskKey s', stContractKey s', stInitialManifestKey s',
          manifest, stAttempt s' + 1, stRevision s' + 1, author),
          (stHistory s', [], none))
      else none
  | ⟨5, _⟩ =>
      if stPhase state == phCandidateFixed && decide (evAcceptContract ∈ stHistory state) then
        match acceptanceRecordFor state with
        | some acceptance =>
            let s' := appendHistory state evAcceptQMS phQmsAccepted
            some (s'.1, (stHistory s', stCurrentChecks s', some acceptance))
        | none => none
      else none
  | ⟨6, _⟩ =>
      if stPhase state == phQmsAccepted then none
      else some (appendHistory state evMalformedInput phBlocked)

def originKeys (state : State) : Nat × Nat × Nat :=
  (stTaskKey state, stContractKey state, stInitialManifestKey state)

theorem advance_preserves_origin_keys
    (state next : State) (event : Event)
    (hstep : advance state event = some next) :
    originKeys next = originKeys state := by
  rcases event with ⟨tag, manifest, author, itemOpt⟩
  fin_cases tag
  · simp [advance, evAcceptContract, originKeys, appendHistory, stPhase,
      stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
    rcases hstep with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · simp [advance, evSubmitCandidate, originKeys, appendHistory, stPhase,
      stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
    rcases hstep with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · cases itemOpt with
    | none => simp [advance] at hstep
    | some item =>
        simp [advance, evRecordCheck, originKeys, appendHistory, stPhase,
          stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
        rcases hstep with ⟨_, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
  · simp [advance, evRetry, originKeys, appendHistory, stPhase,
      stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
    rcases hstep with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · simp [advance, evReviseCandidate, originKeys, appendHistory, stPhase,
      stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
    rcases hstep with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · by_cases hallowed :
        stPhase state == phCandidateFixed && evAcceptContract ∈ stHistory state
    · cases hrecord : acceptanceRecordFor state with
      | none => simp [advance, hallowed, hrecord] at hstep
      | some record =>
          simp [advance, hallowed, hrecord] at hstep
          cases hstep
          rfl
    · simp [advance, hallowed] at hstep
  · simp [advance, evMalformedInput, originKeys, appendHistory, stPhase,
      stTaskKey, stContractKey, stInitialManifestKey] at hstep ⊢
    rcases hstep with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

theorem advance_acceptQMS_stores_bound_record
    (state next : State) (hstep : advance state evAcceptQMS = some next) :
    ∃ record, stAcceptance next = some record ∧
      arTaskKey record = stTaskKey next ∧
      arContractKey record = stContractKey next ∧
      arInitialManifestKey record = stInitialManifestKey next ∧
      arSourceManifestKey record = stSourceManifestKey next ∧
      arAttempt record = stAttempt next ∧
      arAuthor record = stAuthor next ∧
      (∃ authorReviewer qualityReviewer,
        producerOfCheck state cidAuthorReview = some authorReviewer ∧
        producerOfCheck state cidQualityReview = some qualityReviewer ∧
        arAuthorReviewer record = authorReviewer ∧
        arQualityReviewer record = qualityReviewer) := by
  by_cases hallowed :
      stPhase state == phCandidateFixed && evAcceptContract ∈ stHistory state
  · cases hrecord : acceptanceRecordFor state with
    | none =>
        simp [advance, evAcceptQMS, hallowed, hrecord] at hstep
    | some record =>
        have hkeys := acceptanceRecordFor_binds_task_contract_manifest state record hrecord
        have hparticipants := acceptanceRecordFor_binds_participant_ids state record hrecord
        simp [advance, evAcceptQMS, hallowed, hrecord] at hstep
        cases hstep
        refine ⟨record, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stAcceptance]
        · simpa [stTaskKey, appendHistory] using hkeys.1
        · simpa [stContractKey, appendHistory] using hkeys.2.1
        · simpa [stInitialManifestKey, appendHistory] using hkeys.2.2.1
        · simpa [stSourceManifestKey, appendHistory] using hkeys.2.2.2.1
        · simpa [stAttempt, appendHistory] using hkeys.2.2.2.2
        · simpa [stAuthor, appendHistory] using hparticipants.1
        · exact hparticipants.2
  · simp [advance, evAcceptQMS, hallowed] at hstep

def qmsAcceptanceBindingsInvariant (state : State) : Prop :=
  stPhase state = phQmsAccepted →
    ∃ record, stAcceptance state = some record ∧
      arTaskKey record = stTaskKey state ∧
      arContractKey record = stContractKey state ∧
      arInitialManifestKey record = stInitialManifestKey state ∧
      arSourceManifestKey record = stSourceManifestKey state ∧
      arAttempt record = stAttempt state ∧
      arAuthor record = stAuthor state ∧
      (∃ authorReviewer qualityReviewer,
        producerOfCheck state cidAuthorReview = some authorReviewer ∧
        producerOfCheck state cidQualityReview = some qualityReviewer ∧
        arAuthorReviewer record = authorReviewer ∧
        arQualityReviewer record = qualityReviewer)

theorem advance_preserves_qms_acceptance_bindings
    (state next : State) (event : Event)
    (hstep : advance state event = some next) :
    qmsAcceptanceBindingsInvariant next := by
  intro haccepted
  rcases event with ⟨tag, manifest, author, itemOpt⟩
  fin_cases tag
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [stPhase, appendHistory, phContractAccepted, phQmsAccepted] at haccepted
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [stPhase, appendHistory, phCandidateFixed, phQmsAccepted] at haccepted
  · cases itemOpt with
    | none => simp [advance] at hstep
    | some item =>
        simp [advance] at hstep
        rcases hstep with ⟨_, rfl⟩
        generalize hres : ceResult item = res at haccepted ⊢
        fin_cases res <;>
          simp [stPhase, appendHistory, checkResultPhase, phBlocked,
            phCandidateFixed, phQmsAccepted] at haccepted
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [stPhase, appendHistory, phCandidateFixed, phQmsAccepted] at haccepted
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [stPhase, appendHistory, phCandidateFixed, phQmsAccepted] at haccepted
  · by_cases hallowed :
        stPhase state == phCandidateFixed && evAcceptContract ∈ stHistory state
    · cases hrecord : acceptanceRecordFor state with
      | none => simp [advance, hallowed, hrecord] at hstep
      | some record =>
          have hkeys := acceptanceRecordFor_binds_task_contract_manifest
            state record hrecord
          have hparticipants := acceptanceRecordFor_binds_participant_ids
            state record hrecord
          simp [advance, hallowed, hrecord] at hstep
          cases hstep
          refine ⟨record, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [stAcceptance]
          · simpa [stTaskKey, appendHistory] using hkeys.1
          · simpa [stContractKey, appendHistory] using hkeys.2.1
          · simpa [stInitialManifestKey, appendHistory] using hkeys.2.2.1
          · simpa [stSourceManifestKey, appendHistory] using hkeys.2.2.2.1
          · simpa [stAttempt, appendHistory] using hkeys.2.2.2.2
          · simpa [stAuthor, appendHistory] using hparticipants.1
          · simpa [producerOfCheck, stCurrentChecks, appendHistory] using hparticipants.2
    · simp [advance, hallowed] at hstep
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [stPhase, appendHistory, phBlocked, phQmsAccepted] at haccepted

private def runEventsFrom : State → List Event → Option State
  | state, [] => some state
  | state, event :: rest =>
      match advance state event with
      | none => none
      | some next => runEventsFrom next rest

/-- Total agent-runtime semantics for the QMS protocol. -/
def qmsRuntime : SelfReference.Agent where
  State := State
  Input := Event
  Output := Bool
  step state event :=
    match advance state event with
    | none => (state, false)
    | some next => (next, true)

private theorem runEventsFrom_iff_qmsRuntime (state : State)
    (events : List Event) (final : State) :
    runEventsFrom state events = some final ↔
      (SelfReference.AgentTraceCategory.runExecution qmsRuntime state events).1 = final ∧
        ((SelfReference.AgentTraceCategory.runExecution qmsRuntime state events).2.all id) =
          true := by
  induction events generalizing state with
  | nil =>
      simp [runEventsFrom, SelfReference.AgentTraceCategory.runExecution, List.all]
      exact Iff.rfl
  | cons event rest ih =>
      cases hstep : advance state event with
      | none =>
          simp [runEventsFrom, hstep, qmsRuntime,
            SelfReference.AgentTraceCategory.runExecution]
      | some middle =>
          simp [runEventsFrom, hstep, qmsRuntime,
            SelfReference.AgentTraceCategory.runExecution, ih middle]

private theorem runEventsFrom_preserves_origin_keys (state : State)
    (events : List Event) (next : State)
    (h : runEventsFrom state events = some next) :
    originKeys next = originKeys state := by
  induction events generalizing state with
  | nil =>
      simp [runEventsFrom] at h
      cases h
      rfl
  | cons event rest ih =>
      simp only [runEventsFrom] at h
      cases hstep : advance state event with
      | none => simp [hstep] at h
      | some middle =>
          rw [hstep] at h
          calc
            originKeys next = originKeys middle := ih middle h
            _ = originKeys state :=
              advance_preserves_origin_keys state middle event hstep

/-- Execute a trace from the protocol's initial state. -/
def runEvents (taskKey contractKey sourceManifestKey : Nat) (events : List Event) :
    Option State :=
  runEventsFrom (initial taskKey contractKey sourceManifestKey) events

theorem runEvents_matches_agent_trace (taskKey contractKey sourceManifestKey : Nat)
    (events : List Event) (final : State) :
    runEvents taskKey contractKey sourceManifestKey events = some final ↔
      (SelfReference.AgentTraceCategory.runExecution qmsRuntime
        (initial taskKey contractKey sourceManifestKey) events).1 = final ∧
        ((SelfReference.AgentTraceCategory.runExecution qmsRuntime
          (initial taskKey contractKey sourceManifestKey) events).2.all id) = true := by
  exact runEventsFrom_iff_qmsRuntime
    (initial taskKey contractKey sourceManifestKey) events final

theorem runEvents_preserves_origin_keys
    (taskKey contractKey sourceManifestKey : Nat)
    (events : List Event) (final : State)
    (h : runEvents taskKey contractKey sourceManifestKey events = some final) :
    stTaskKey final = taskKey ∧ stContractKey final = contractKey ∧
      stInitialManifestKey final = sourceManifestKey := by
  have hkeys := runEventsFrom_preserves_origin_keys
    (initial taskKey contractKey sourceManifestKey) events final h
  simpa [originKeys, initial, stTaskKey, stContractKey, stInitialManifestKey] using hkeys

/-- Contract acceptance is a phase invariant for every state at or after the
contract gate that can proceed to candidate work or QMS acceptance. -/
def contractMilestoneInvariant (state : State) : Prop :=
  (stPhase state = phContractAccepted ∨ stPhase state = phCandidateFixed ∨
    stPhase state = phQmsAccepted) →
      evAcceptContract ∈ stHistory state

theorem advance_preserves_contract_milestone (state next : State) (event : Event)
    (hstep : advance state event = some next)
    (hinvariant : contractMilestoneInvariant state) :
    contractMilestoneInvariant next := by
  rcases event with ⟨tag, manifest, author, itemOpt⟩
  fin_cases tag
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [contractMilestoneInvariant, stHistory, appendHistory]
  · simp [advance] at hstep
    rcases hstep with ⟨⟨hphase, hhistory⟩, rfl⟩
    have hcontract : evAcceptContract ∈ state.2.1 := by simpa [stHistory] using hhistory
    simp [contractMilestoneInvariant, stHistory, appendHistory, hcontract]
  · cases itemOpt with
    | none => simp [advance] at hstep
    | some item =>
        simp [advance] at hstep
        rcases hstep with ⟨⟨hphase, _⟩, rfl⟩
        have hcontract : evAcceptContract ∈ state.2.1 := by
          simpa [stHistory] using hinvariant (Or.inr (Or.inl hphase))
        generalize ceResult item = res
        fin_cases res <;>
          simp [contractMilestoneInvariant, stHistory, stPhase, appendHistory,
            checkResultPhase, phBlocked, phCandidateFixed,
            phContractAccepted, phQmsAccepted, hcontract]
  · simp [advance] at hstep
    rcases hstep with ⟨hphase, rfl⟩
    have hcontract : evAcceptContract ∈ state.2.1 := by
      simpa [stHistory] using hphase.2
    simp [contractMilestoneInvariant, stHistory, appendHistory, hcontract]
  · simp [advance] at hstep
    rcases hstep with ⟨⟨hphase, _⟩, rfl⟩
    have hcontract : evAcceptContract ∈ state.2.1 := by
      simpa [stHistory] using hinvariant (Or.inr (Or.inl hphase))
    simp [contractMilestoneInvariant, stHistory, appendHistory, hcontract]
  · have hphase : stPhase state = phCandidateFixed := by
      by_contra hn
      simp [advance, hn] at hstep
    have hcontract : evAcceptContract ∈ stHistory state := by
      by_contra hn
      simp [advance, hphase, hn] at hstep
    cases hrecord : acceptanceRecordFor state with
    | none =>
        simp [advance, hphase, hcontract, hrecord] at hstep
    | some acceptance =>
        simp [advance, hphase, hcontract, hrecord] at hstep
        cases hstep
        have hcontract' : evAcceptContract ∈ state.2.1 := by
          simpa [stHistory] using hcontract
        simp [contractMilestoneInvariant, stHistory, appendHistory, hcontract']
  · simp [advance] at hstep
    rcases hstep with ⟨_, rfl⟩
    simp [contractMilestoneInvariant, stPhase, stHistory, appendHistory,
      phBlocked, phContractAccepted, phCandidateFixed, phQmsAccepted]

private theorem runEventsFrom_preserves_contract_milestone (state : State)
    (events : List Event) (next : State) (h : runEventsFrom state events = some next)
    (hinvariant : contractMilestoneInvariant state) :
    contractMilestoneInvariant next := by
  induction events generalizing state with
  | nil =>
      simp [runEventsFrom] at h
      cases h
      exact hinvariant
  | cons event rest ih =>
      simp only [runEventsFrom] at h
      cases hstep : advance state event with
      | none => simp [hstep] at h
      | some middle =>
          rw [hstep] at h
          exact ih middle h (advance_preserves_contract_milestone state middle event
            hstep hinvariant)

private theorem runEventsFrom_preserves_qms_acceptance_bindings (state : State)
    (events : List Event) (next : State) (h : runEventsFrom state events = some next)
    (hinvariant : qmsAcceptanceBindingsInvariant state) :
    qmsAcceptanceBindingsInvariant next := by
  induction events generalizing state with
  | nil =>
      simp [runEventsFrom] at h
      cases h
      exact hinvariant
  | cons event rest ih =>
      simp only [runEventsFrom] at h
      cases hstep : advance state event with
      | none => simp [hstep] at h
      | some middle =>
          rw [hstep] at h
          exact ih middle h
            (advance_preserves_qms_acceptance_bindings state middle event hstep)

theorem runEvents_preserves_qms_acceptance_bindings
    (taskKey contractKey sourceManifestKey : Nat)
    (events : List Event) (next : State)
    (h : runEvents taskKey contractKey sourceManifestKey events = some next) :
    qmsAcceptanceBindingsInvariant next := by
  exact runEventsFrom_preserves_qms_acceptance_bindings
    (initial taskKey contractKey sourceManifestKey) events next h
    (by intro hphase; simp [initial, stPhase, phIntake, phQmsAccepted] at hphase)

theorem every_qms_accepted_trace_has_bound_acceptance_record
    (taskKey contractKey sourceManifestKey : Nat)
    (events : List Event) (final : State)
    (h : runEvents taskKey contractKey sourceManifestKey events = some final)
    (haccepted : stPhase final = phQmsAccepted) :
    ∃ record, stAcceptance final = some record ∧
      arTaskKey record = taskKey ∧
      arContractKey record = contractKey ∧
      arInitialManifestKey record = sourceManifestKey ∧
      arSourceManifestKey record = stSourceManifestKey final ∧
      arAttempt record = stAttempt final ∧
      arAuthor record = stAuthor final ∧
      (∃ authorReviewer qualityReviewer,
        producerOfCheck final cidAuthorReview = some authorReviewer ∧
        producerOfCheck final cidQualityReview = some qualityReviewer ∧
        arAuthorReviewer record = authorReviewer ∧
        arQualityReviewer record = qualityReviewer) := by
  have hkeys := runEvents_preserves_origin_keys
    taskKey contractKey sourceManifestKey events final h
  obtain ⟨record, hrecord, htask, hcontract, hinitialManifest, hmanifest,
      hattempt, hauthor, hreviewers⟩ :=
    runEvents_preserves_qms_acceptance_bindings
      taskKey contractKey sourceManifestKey events final h haccepted
  refine ⟨record, hrecord, ?_, ?_, ?_, hmanifest, hattempt, hauthor, hreviewers⟩
  · exact htask.trans hkeys.1
  · exact hcontract.trans hkeys.2.1
  · exact hinitialManifest.trans hkeys.2.2

theorem runEvents_preserves_contract_milestone (taskKey contractKey sourceManifestKey : Nat)
    (events : List Event) (next : State)
    (h : runEvents taskKey contractKey sourceManifestKey events = some next) :
    contractMilestoneInvariant next := by
  exact runEventsFrom_preserves_contract_milestone
    (initial taskKey contractKey sourceManifestKey) events next h
    (by simp [contractMilestoneInvariant, initial, stPhase,
          phIntake, phContractAccepted, phCandidateFixed, phQmsAccepted])

theorem progress_beyond_contract_gate_requires_contract_acceptance
    (task contract manifest : Nat) (events : List Event) (final : State)
    (h : runEvents task contract manifest events = some final)
    (hphase : stPhase final = phCandidateFixed ∨ stPhase final = phQmsAccepted) :
    evAcceptContract ∈ stHistory final := by
  have hinvariant := runEvents_preserves_contract_milestone
    task contract manifest events final h
  rcases hphase with hCandidate | hAccepted
  · exact hinvariant (Or.inr (Or.inl hCandidate))
  · exact hinvariant (Or.inr (Or.inr hAccepted))

def makeCheckEvent (task contract manifest attempt revision : Nat) (check : CheckId)
    (result : Result) (producer : Nat) : CheckEvent :=
  ( (task, contract, manifest, attempt, revision, check, result, producer,
     checkCode check + 100, checkCode check + 200)
  , (task, contract, manifest, attempt, revision, check,
     checkCode check + 100, checkCode check + 200) )

def successfulChecks : List CheckEvent :=
  [ makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44
  , makeCheckEvent 11 22 33 0 0 cidTargetedBuild resPassed 44
  , makeCheckEvent 11 22 33 0 0 cidStrictChecks resPassed 44
  , makeCheckEvent 11 22 33 0 0 cidAxiomAudit resPassed 44
  , makeCheckEvent 11 22 33 0 0 cidAuthorReview resPassed 55
  , makeCheckEvent 11 22 33 0 0 cidQualityReview resPassed 66 ]

def successfulPrefix : List Event :=
  [evAcceptContract, evSubmitCandidate 33 44] ++
    (successfulChecks.map evRecordCheck)

def successfulTrace : List Event := successfulPrefix ++ [evAcceptQMS]

def successfulAcceptanceRecord : AcceptanceRecord :=
  (11, 22, 33, 33, 0, 44, 55, 66)

def successfulPrefixState : State :=
  ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
   (successfulPrefix, successfulChecks, none))

def successfulFinalState : State :=
  ((phQmsAccepted, 11, 22, 33, 33, 0, 0, 44),
   (successfulTrace, successfulChecks, some successfulAcceptanceRecord))

theorem successful_trace_reaches_qms_acceptance :
    runEvents 11 22 33 successfulTrace = some successfulFinalState := by
  rfl

theorem retry_advances_attempt_and_clears_active_checks :
    advance successfulPrefixState evRetry = some
      ((phCandidateFixed, 11, 22, 33, 33, 1, 0, 44),
       (successfulPrefix ++ [evRetry], [], none)) := by
  rfl

def failedCheck : CheckEvent :=
  makeCheckEvent 11 22 33 0 0 cidStrictChecks resFailed 44

def failedCheckRetryTrace : List Event :=
  successfulPrefix ++ [evRecordCheck failedCheck, evRetry]

def failedCheckRetryState : State :=
  ((phCandidateFixed, 11, 22, 33, 33, 1, 0, 44),
   (failedCheckRetryTrace, [], none))

theorem failed_check_trace_retries_from_blocked_phase :
    runEvents 11 22 33 failedCheckRetryTrace = some failedCheckRetryState := by
  rfl

def conflictingCheck : CheckEvent :=
  makeCheckEvent 11 22 33 0 0 cidAuthorReview resPassed 57

def conflictingCheckRetryTrace : List Event :=
  successfulPrefix ++ [evRecordCheck conflictingCheck, evRetry]

def conflictingCheckRetryState : State :=
  ((phCandidateFixed, 11, 22, 33, 33, 1, 0, 44),
   (conflictingCheckRetryTrace, [], none))

theorem conflicting_result_trace_retries_with_fresh_attempt :
    runEvents 11 22 33 conflictingCheckRetryTrace =
      some conflictingCheckRetryState := by
  rfl

def revisionPrefix : List Event :=
  [evAcceptContract, evSubmitCandidate 33 44] ++
    ((successfulChecks.take 4).map evRecordCheck) ++
    [evRecordCheck (makeCheckEvent 11 22 33 0 0 cidAuthorReview resChangesRequested 55)]

def revisionPrefixState : State :=
  ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
   (revisionPrefix,
    successfulChecks.take 4 ++
      [makeCheckEvent 11 22 33 0 0 cidAuthorReview resChangesRequested 55],
    none))

theorem requested_revision_advances_attempt_and_revision :
    advance revisionPrefixState (evReviseCandidate 34 45) = some
      ((phCandidateFixed, 11, 22, 33, 34, 1, 1, 45),
       (revisionPrefix ++ [evReviseCandidate 34 45], [], none)) := by
  rfl

theorem missing_mandatory_result_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix, successfulChecks.dropLast, none))
      evAcceptQMS = none := by
  decide

theorem skipped_result_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         makeCheckEvent 11 22 33 0 0 cidStrictChecks resSkipped 44 ::
           successfulChecks.drop 1,
         none))
      evAcceptQMS = none := by
  decide

theorem failed_result_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         makeCheckEvent 11 22 33 0 0 cidAxiomAudit resFailed 44 ::
           successfulChecks.take 3 ++ successfulChecks.drop 4,
         none))
      evAcceptQMS = none := by
  decide

theorem stale_attempt_result_is_rejected :
    advance ((phCandidateFixed, 11, 22, 33, 33, 1, 0, 44),
        (successfulPrefix, successfulChecks, none))
      (evRecordCheck (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44)) = none := by
  decide

theorem stale_manifest_result_is_rejected :
    advance ((phCandidateFixed, 11, 22, 33, 34, 0, 0, 44),
        (successfulPrefix, successfulChecks, none))
      (evRecordCheck (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44)) = none := by
  decide

theorem reviewer_collision_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         (successfulChecks.take 4) ++
           [makeCheckEvent 11 22 33 0 0 cidAuthorReview resPassed 44,
            makeCheckEvent 11 22 33 0 0 cidQualityReview resPassed 44],
         none))
      evAcceptQMS = none := by
  decide

theorem conflicting_duplicate_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         successfulChecks ++
           [makeCheckEvent 11 22 33 0 0 cidLeanFile resFailed 44],
         none))
      evAcceptQMS = none := by
  decide

private def setRefManifest (e : CheckEvent) (m : Nat) : CheckEvent :=
  (e.1, (e.2.1, e.2.2.1, m, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
    e.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2))

private def setRefCommand (e : CheckEvent) (k : Nat) : CheckEvent :=
  (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
    k, e.2.2.2.2.2.2.2.2))

private def setRefArtifact (e : CheckEvent) (k : Nat) : CheckEvent :=
  (e.1, (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
    e.2.2.2.2.2.2.2.1, k))

private def setRefContract (e : CheckEvent) (k : Nat) : CheckEvent :=
  (e.1, (e.2.1, k, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
    e.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2))

theorem mismatched_reference_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         setRefManifest (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44) 99 ::
           successfulChecks.drop 1,
         none))
      evAcceptQMS = none := by
  decide

theorem mismatched_command_reference_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         setRefCommand (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44) 999 ::
           successfulChecks.drop 1,
         none))
      evAcceptQMS = none := by
  decide

theorem mismatched_artifact_reference_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         setRefArtifact (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44) 999 ::
           successfulChecks.drop 1,
         none))
      evAcceptQMS = none := by
  decide

theorem mismatched_reference_contract_blocks_acceptance :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix,
         setRefContract (makeCheckEvent 11 22 33 0 0 cidLeanFile resPassed 44) 99 ::
           successfulChecks.drop 1,
         none))
      evAcceptQMS = none := by
  decide

theorem contract_key_mismatch_result_is_rejected :
    advance successfulPrefixState
      (evRecordCheck (makeCheckEvent 11 99 33 0 0 cidLeanFile resPassed 44)) = none := by
  decide

theorem acceptance_record_binds_initial_and_current_manifests :
    stAcceptance successfulFinalState = some (11, 22, 33, 33, 0, 44, 55, 66) := by
  rfl

/-- A candidate cannot enter the workflow from a forged contract phase whose
history contains no contract-acceptance transition. -/
theorem forged_contract_phase_cannot_submit_candidate :
    advance ((phContractAccepted, 11, 22, 33, 33, 0, 0, 0), ([], [], none))
      (evSubmitCandidate 34 44) = none := by
  decide

/-- QMS cannot accept a forged candidate state, even when its check list is
complete and every check passes, unless the contract event is in its history. -/
theorem forged_candidate_without_contract_history_cannot_reach_qms :
    advance ((phCandidateFixed, 11, 22, 33, 33, 0, 0, 44),
        (successfulPrefix.filter (· != evAcceptContract), successfulChecks, none))
      evAcceptQMS = none := by
  decide

/-- The public trace executor rejects candidate submission when the contract
acceptance event has not occurred. -/
theorem submission_trace_without_contract_is_rejected :
    runEvents 11 22 33 [evSubmitCandidate 34 44] = none := by
  decide

/-- The first recorded result must be the first mandatory check; later checks
cannot be inserted ahead of earlier required checks. -/
theorem out_of_order_check_is_rejected :
    runEvents 11 22 33
      [evAcceptContract, evSubmitCandidate 33 44,
        evRecordCheck (makeCheckEvent 11 22 33 0 0 cidTargetedBuild resPassed 44)] = none := by
  decide

def parseCheckId : String → Option CheckId
  | "leanFile" => some cidLeanFile
  | "targetedBuild" => some cidTargetedBuild
  | "strictChecks" => some cidStrictChecks
  | "axiomAudit" => some cidAxiomAudit
  | "authorReview" => some cidAuthorReview
  | "qualityReview" => some cidQualityReview
  | _ => none

theorem malformed_check_name_is_rejected : parseCheckId "{" = none := by
  rfl

theorem malformed_input_moves_to_blocked :
    advance (initial 11 22 33) evMalformedInput = some
      ((phBlocked, 11, 22, 33, 33, 0, 0, 0), ([evMalformedInput], [], none)) := by
  rfl

end InfoGeometry.Meta.AgentWorkflowQMS
