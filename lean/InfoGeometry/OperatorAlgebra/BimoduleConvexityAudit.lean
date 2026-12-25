/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.BimoduleConvexity
import InfoGeometry.OperatorAlgebra.CStarBimoduleConvexityNorm
import InfoGeometry.OperatorAlgebra.CStarBimoduleNorm
import InfoGeometry.OperatorAlgebra.CStarBimoduleNormRepresentation
import InfoGeometry.OperatorAlgebra.PeirceBimoduleConvexity
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.PrivateName

/-!
# Live declaration audit for the bimodule convexity development

All kernel constants owned by the five mathematical modules are enumerated
from native module metadata, including private and generated declarations.
The inventory is checked against the live environment in both directions.
For each declaration, the audit collects transitive axiom dependencies and
permits only `propext`, `Classical.choice`, and `Quot.sound`.

Missing import data, empty or inconsistent inventories, newly introduced
axioms, unsafe declarations, partial declarations, and other axioms fail the
command. This checks trust and coverage; the source contract records the
separate mathematical review and the paper's corrected hypotheses.
-/

open Lean Elab Command

namespace InfoGeometry.OperatorAlgebra.BimoduleConvexityAudit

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
    `InfoGeometry.OperatorAlgebra.BimoduleConvexity,
    `InfoGeometry.OperatorAlgebra.CStarBimoduleConvexityNorm,
    `InfoGeometry.OperatorAlgebra.CStarBimoduleNorm,
    `InfoGeometry.OperatorAlgebra.CStarBimoduleNormRepresentation,
    `InfoGeometry.OperatorAlgebra.PeirceBimoduleConvexity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : NameSet := {}
  let mut declarationOwners : NameMap Name := {}
  let mut names : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: duplicate owner {owner}"
    seenOwners := seenOwners.insert owner
    let some index := env.getModuleIdx? owner |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: missing imported owner {owner}"
    let some imported := env.header.modules[index.toNat]? |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: missing import metadata for {owner}"
    if imported.module != owner || !imported.hasData then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: mismatched or absent kernel data for {owner}"
    if !imported.importAll then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: private import data is not available for {owner}"
    let some data := env.header.moduleData[index.toNat]? |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: missing module data for {owner}"
    if data.constNames.isEmpty then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: empty owner {owner}"
    if data.constNames.size != data.constants.size then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: inconsistent constant inventory for {owner}"
    for name in data.constNames do
      if env.getModuleIdxFor? name != some index then
        throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: incorrect owner metadata for {name}"
      unless (constants.find? name).isSome do
        throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: imported constant is unavailable: {name}"
      if (declarationOwners.find? name).isSome then
        throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: duplicate declaration {name}"
      declarationOwners := declarationOwners.insert name owner
      names := names.push name
    logInfo m!"BIMODULE_CONVEXITY_MODULE_DATA: {owner.toString}; kernel_constants={data.constNames.size}; extra_codegen_names={data.extraConstNames.size}"
  -- The converse check prevents an environment-owned constant from escaping
  -- the metadata inventory used for the axiom audit.
  for (name, _) in constants do
    let some index := env.getModuleIdxFor? name | continue
    let some owner := env.header.moduleNames[index.toNat]? |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: invalid module index for {name}"
    if owners.contains owner && !(declarationOwners.find? name).isSome then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: live declaration missing from inventory: {name}"
  names := names.qsort Name.lt
  let mut ownerCounts : NameMap Nat := {}
  let mut usedAxioms : Array Name := #[]
  let mut theoremCount : Nat := 0
  let mut definitionCount : Nat := 0
  let mut privateCount : Nat := 0
  for name in names do
    let some owner := declarationOwners.find? name |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: missing recorded owner for {name}"
    let some info := constants.find? name |
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: missing live constant {name}"
    if let .axiomInfo _ := info then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: introduced axiom {name}"
    if info.isUnsafe || info.isPartial then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: unsafe or partial declaration {name}"
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: {name} depends on disallowed axiom {axiomName}"
      unless usedAxioms.contains axiomName do
        usedAxioms := usedAxioms.push axiomName
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
    if let .thmInfo _ := info then theoremCount := theoremCount + 1
    if let .defnInfo _ := info then definitionCount := definitionCount + 1
    if isPrivateName name then privateCount := privateCount + 1
    logInfo m!"BIMODULE_CONVEXITY_DECL: {owner.toString}; {name.toString}; kind={declarationKind info}; private={isPrivateName name}; axioms={axioms.qsort Name.lt}"
  for owner in owners do
    let count := (ownerCounts.find? owner).getD 0
    if count == 0 then
      throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: no declarations audited for {owner}"
    logInfo m!"BIMODULE_CONVEXITY_OWNER_COUNT: {owner.toString}; {count}"
  if names.isEmpty then
    throwError "BIMODULE_CONVEXITY_AUDIT_FAILURE: empty combined inventory"
  logInfo m!"BIMODULE_CONVEXITY_AXIOMS: {usedAxioms.qsort Name.lt}"
  logInfo m!"BIMODULE_CONVEXITY_COUNTS: declarations={names.size}; theorems_including_generated={theoremCount}; definitions_including_generated={definitionCount}; private_constants={privateCount}; other_constants={names.size - theoremCount - definitionCount}"
  logInfo m!"BIMODULE_CONVEXITY_AUDIT_SUCCESS: {owners.size} modules; {names.size} kernel constants"

end InfoGeometry.OperatorAlgebra.BimoduleConvexityAudit
