/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.NullConeScreenFisher
import InfoGeometry.Analysis.NullConeFocusing
import InfoGeometry.Canonical.ClockCompression
import InfoGeometry.Canonical.AreaGibbsModular
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`InfoGeometry.Geometry.NullConeScreenFisher, `InfoGeometry.Analysis.NullConeFocusing, `InfoGeometry.Canonical.ClockCompression, `InfoGeometry.Canonical.AreaGibbsModular]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  let constants := env.constants
  let mut seenOwners : NameSet := {}
  let mut seenDecls : NameSet := {}
  for owner in targets do
    if seenOwners.contains owner then
      throwError "Duplicate audit target module: {owner}"
    seenOwners := seenOwners.insert owner
    let some idx := env.getModuleIdx? owner |
      throwError "Audit target module is not imported: {owner}"
    let some imported := env.header.modules[idx.toNat]? |
      throwError "Missing import metadata for audit target: {owner}"
    if !imported.hasData || imported.module != owner then
      throwError "Missing or mismatched kernel data for audit target: {owner}"
    let some data := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data for audit target: {owner}"
    if data.isModule then
      throwError "This scoped enumeration requires legacy module data: {owner}"
    for name in data.constNames ++ data.extraConstNames do
      if env.getModuleIdxFor? name != some idx then continue
      let some info := constants.find? name | continue
      if seenDecls.contains name then continue
      seenDecls := seenDecls.insert name
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration in reviewed module: {name}"
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {name}"
        unless allAxioms.contains ax do
          allAxioms := allAxioms.push ax
      count := count + 1
      logInfo m!"NULL_CONE_DECL: {owner}: {name}: {axioms}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"NULL_CONE_AXIOMS: {allAxioms}"
  logInfo m!"NULL_CONE_COUNT: {count}"
