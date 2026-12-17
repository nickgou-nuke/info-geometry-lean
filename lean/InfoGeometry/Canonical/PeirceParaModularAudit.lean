/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ParityTraceFormExchange
import InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm
import InfoGeometry.Canonical.PeirceTangentParaHermitian
import InfoGeometry.Canonical.ApolloniusAitchisonBridge
import InfoGeometry.Canonical.PeirceAitchisonAction
import InfoGeometry.Canonical.ApolloniusPeirceFrame
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.PrivateName

/-!
# Live declaration audit for Peirce, parity, Apollonius, and Aitchison bridges

The audit enumerates every kernel constant owned by the six selected import
modules, including definitions, private helpers, and generated constants.
Selection uses native module indices, not declaration-name prefixes.

Full import metadata is required. The module's complete `constNames` inventory
is checked against the live environment in both directions. Code-generator
names without kernel declarations are not theorem declarations and are counted
separately as metadata. No constant is skipped because it is private or internal.

For every selected constant, the native `Lean.collectAxioms` API collects
transitive dependencies, using imported axiom metadata or private checked
bodies as provided by Lean. Only `propext`, `Classical.choice`, and `Quot.sound`
are permitted. Introduced axioms, unsafe declarations, partial declarations,
missing modules or data, empty owner inventories, and coverage mismatches fail
the command. Inventory lines and all counts are computed from the live imports.

This checks declaration trust and coverage. Mathematical scope and source
attribution require the separate semantic review.
-/

open Lean Elab Command

namespace InfoGeometry.Canonical.PeirceParaModularAudit

private def declarationKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

run_cmd do
  let env := (← getEnv).setExporting false
  let constants := env.constants
  let owners : Array Name := #[
    `InfoGeometry.Canonical.ParityTraceFormExchange,
    `InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm,
    `InfoGeometry.Canonical.PeirceTangentParaHermitian,
    `InfoGeometry.Canonical.ApolloniusAitchisonBridge,
    `InfoGeometry.Canonical.PeirceAitchisonAction,
    `InfoGeometry.Canonical.ApolloniusPeirceFrame]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : NameSet := {}
  let mut declarationOwners : NameMap Name := {}
  let mut names : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: duplicate owner {owner}"
    seenOwners := seenOwners.insert owner
    let some index := env.getModuleIdx? owner |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: missing imported owner {owner}"
    let some imported := env.header.modules[index.toNat]? |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: missing import metadata for {owner}"
    if imported.module != owner || !imported.hasData then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: mismatched or absent kernel data for {owner}"
    if !imported.importAll then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: private import data is not available for {owner}"
    let some data := env.header.moduleData[index.toNat]? |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: missing module data for {owner}"
    if data.constNames.isEmpty then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: empty owner {owner}"
    if data.constNames.size != data.constants.size then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: inconsistent constant inventory for {owner}"
    for name in data.constNames do
      if env.getModuleIdxFor? name != some index then
        if (env.getModuleIdxFor? name).isSome then
          continue
        throwError "PEIRCE_PARA_AUDIT_FAILURE: incorrect owner metadata for {name}"
      unless (constants.find? name).isSome do
        throwError "PEIRCE_PARA_AUDIT_FAILURE: imported constant is unavailable: {name}"
      if (declarationOwners.find? name).isSome then
        throwError "PEIRCE_PARA_AUDIT_FAILURE: duplicate declaration {name}"
      declarationOwners := declarationOwners.insert name owner
      names := names.push name
    logInfo m!"PEIRCE_PARA_MODULE_DATA: {owner.toString}; kernel_constants={data.constNames.size}; extra_codegen_names={data.extraConstNames.size}"
  -- The converse check prevents an environment-owned constant from escaping
  -- the metadata inventory used for the axiom audit.
  for (name, _) in constants do
    let some index := env.getModuleIdxFor? name | continue
    let some owner := env.header.moduleNames[index.toNat]? |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: invalid module index for {name}"
    if owners.contains owner && !(declarationOwners.find? name).isSome then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: live declaration missing from inventory: {name}"
  names := names.qsort Name.lt
  let mut ownerCounts : NameMap Nat := {}
  let mut usedAxioms : Array Name := #[]
  let mut theoremCount : Nat := 0
  let mut definitionCount : Nat := 0
  let mut privateCount : Nat := 0
  for name in names do
    let some owner := declarationOwners.find? name |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: missing recorded owner for {name}"
    let some info := constants.find? name |
      throwError "PEIRCE_PARA_AUDIT_FAILURE: missing live constant {name}"
    if let .axiomInfo _ := info then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: introduced axiom {name}"
    if info.isUnsafe || info.isPartial then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: unsafe or partial declaration {name}"
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "PEIRCE_PARA_AUDIT_FAILURE: {name} depends on disallowed axiom {axiomName}"
      unless usedAxioms.contains axiomName do
        usedAxioms := usedAxioms.push axiomName
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
    if let .thmInfo _ := info then theoremCount := theoremCount + 1
    if let .defnInfo _ := info then definitionCount := definitionCount + 1
    if isPrivateName name then privateCount := privateCount + 1
    logInfo m!"PEIRCE_PARA_DECL: {owner.toString}; {name.toString}; kind={declarationKind info}; private={isPrivateName name}; axioms={axioms.qsort Name.lt}"
  for owner in owners do
    let count := (ownerCounts.find? owner).getD 0
    if count == 0 then
      throwError "PEIRCE_PARA_AUDIT_FAILURE: no declarations audited for {owner}"
    logInfo m!"PEIRCE_PARA_OWNER_COUNT: {owner.toString}; {count}"
  if names.isEmpty then
    throwError "PEIRCE_PARA_AUDIT_FAILURE: empty combined inventory"
  logInfo m!"PEIRCE_PARA_AXIOMS: {usedAxioms.qsort Name.lt}"
  logInfo m!"PEIRCE_PARA_COUNTS: declarations={names.size}; theorems_including_generated={theoremCount}; definitions_including_generated={definitionCount}; private_constants={privateCount}; other_constants={names.size - theoremCount - definitionCount}"
  logInfo m!"PEIRCE_PARA_AUDIT_SUCCESS: {owners.size} modules; {names.size} kernel constants"

end InfoGeometry.Canonical.PeirceParaModularAudit
