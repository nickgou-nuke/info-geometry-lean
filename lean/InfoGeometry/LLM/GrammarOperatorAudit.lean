/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AmbiguousSentence
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Foundational audit of the grammar and operator semantics modules

Require named results of the intended kind in every module and collect the
transitive dependencies of all its constants, including generated declarations.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array (Name × Array Name) := #[
    (`InfoGeometry.LLM.FiniteParseForest, #[
      `InfoGeometry.LLM.FiniteParseForest.Grammar.mass_le_one,
      `InfoGeometry.LLM.FiniteParseForest.Grammar.mass_mono,
      `InfoGeometry.LLM.FiniteParseForest.splitOnly_mass,
      `InfoGeometry.LLM.AmbiguousSentence.tree_weight]),
    (`InfoGeometry.QuantumContext.GrammarAttention, #[
      `InfoGeometry.QuantumContext.GrammarAttention.ruleBorn,
      `InfoGeometry.QuantumContext.GrammarAttention.qkvReadout,
      `InfoGeometry.QuantumContext.GrammarAttention.twoParseInterference]),
    (`InfoGeometry.QuantumContext.CorpusGNS, #[
      `InfoGeometry.QuantumContext.CorpusGNS.mem_ker_iff,
      `InfoGeometry.QuantumContext.CorpusGNS.left_adjoint,
      `InfoGeometry.QuantumContext.CorpusGNS.cyclic,
      `InfoGeometry.QuantumContext.CorpusGNS.expectation]),
    (`InfoGeometry.Quantum.ContextReduction, #[
      `InfoGeometry.Quantum.ContextReduction.traceContext_kraus,
      `InfoGeometry.Quantum.ContextReduction.traceContext_amplification_posSemidef,
      `InfoGeometry.Quantum.ContextReduction.traceContext_twice,
      `InfoGeometry.Quantum.ContextReduction.binary_signed_mixed]),
    (`InfoGeometry.LLM.SemanticDensity, #[
      `InfoGeometry.LLM.SemanticDensity.trace_mass,
      `InfoGeometry.LLM.SemanticDensity.conditional,
      `InfoGeometry.LLM.SemanticDensity.refinement_positive,
      `InfoGeometry.LLM.SemanticDensity.null_antitone]),
    (`InfoGeometry.LLM.GrammarOperatorBridge, #[
      `InfoGeometry.LLM.GrammarOperatorBridge.parse_born,
      `InfoGeometry.LLM.GrammarOperatorBridge.sentence_readout,
      `InfoGeometry.LLM.GrammarOperatorBridge.event_agreement]),
    (`InfoGeometry.LLM.AmbiguousSentence, #[
      `InfoGeometry.LLM.AmbiguousSentence.born_balanced,
      `InfoGeometry.LLM.AmbiguousSentence.orthogonal_meanings,
      `InfoGeometry.LLM.AmbiguousSentence.coincident_meanings])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  let mut count : Nat := 0
  for (owner, required) in targets do
    let some i := env.header.moduleNames.findIdx? (· == owner)
      | throwError "Missing owner {owner}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty || required.isEmpty then throwError "Missing coverage of {owner}"
    for key in required do
      unless names.contains key do throwError "Missing {key} from {owner}"
      let some (.thmInfo _) := env.find? key | throwError "Expected a theorem at {key}"
    for name in names do
      if name.isInternal || name.isInternalDetail then continue
      let some info := env.find? name | throwError "Missing declaration {name}"
      if let .axiomInfo _ := info then throwError "Local assumption {name}"
      if info.isUnsafe || info.isPartial then throwError "Rejected declaration {name}"
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
        if !used.contains ax then used := used.push ax
    count := count + names.size
    logInfo m!"AUDIT_OWNER: {owner}: {names.size}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"AUDIT_DECLARATIONS: {count}"
  logInfo m!"AUDIT_AXIOMS: {used.qsort Name.lt}"
