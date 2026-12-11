/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Arithmetic.RealDoubledReadoutInverse
import InfoGeometry.Arithmetic.WeightedMangoldtLogCoordinates
import InfoGeometry.OperatorAlgebra.FiniteFrameVolume
import InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Data.Json

/-!
# Module-wide trust audit for the wiki arithmetic bridges

This command walks every declaration whose imported module owner is one of
the four listed native owners, including private and generated declarations.
It rejects unsafe, partial, or axiomatic declarations and every transitive
axiom dependency except `propext`, `Classical.choice`, and `Quot.sound`.
In particular `sorryAx` is rejected by the same allowlist check.

An imported module must contribute at least one declaration.  A successful
summary is emitted only after all selected declarations have been checked.
This source file is an executable audit, not a pre-existing validation receipt.
The caller must record the actual Lean exit code and source revision.

The file is intended for a fresh `lake env lean` invocation after building the
four owner targets in the existing native package.  It imports no external GRH
proof and does not attest arithmetic or physical interpretations beyond the
types checked by Lean.
-/

open Lean Elab Command

namespace InfoGeometryTests.WikiArithmeticBridgesAudit

private def owners : Array Name := #[
  `InfoGeometry.Arithmetic.RealDoubledReadoutInverse,
  `InfoGeometry.Arithmetic.WeightedMangoldtLogCoordinates,
  `InfoGeometry.OperatorAlgebra.FiniteFrameVolume,
  `InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts]

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for owner in owners do
    unless modules.contains owner do
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: missing imported owner {owner}"
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := modules[idx.toNat]? |
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: invalid owner index for {name}"
    if owners.contains owner then names := names.push name
  names := names.qsort Name.lt
  let mut counts : NameMap Nat := {}
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.find? name |
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: missing declaration {name}"
    let some idx := env.getModuleIdxFor? name |
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: missing owner for {name}"
    let some owner := modules[idx.toNat]? |
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: invalid owner index for {name}"
    if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: unsafe, partial, or axiomatic declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: {name} depends on disallowed axiom {ax}"
    counts := counts.insert owner ((counts.find? owner).getD 0 + 1)
    if let .thmInfo _ := info then theoremCount := theoremCount + 1
    liftIO <| IO.println (Json.mkObj [
      ("record", toJson "wiki_arithmetic_axiom_audit_declaration"),
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson ((axioms.qsort Name.lt).map Name.toString))]).compress
  for owner in owners do
    if (counts.find? owner).getD 0 == 0 then
      throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: no declarations audited for {owner}"
  if theoremCount == 0 then
    throwError "WIKI_ARITHMETIC_AXIOM_AUDIT_FAILURE: no theorem declarations audited"
  liftIO <| IO.println (Json.mkObj [
    ("record", toJson "wiki_arithmetic_axiom_audit_summary"),
    ("status", toJson "PASS"),
    ("scope", toJson "four native wiki arithmetic bridge owners"),
    ("modules", toJson (owners.map Name.toString)),
    ("declarations", toJson names.size),
    ("theorems", toJson theoremCount),
    ("owner_counts", Json.mkObj (owners.toList.map fun owner =>
      (owner.toString, toJson ((counts.find? owner).getD 0)))),
    ("axiom_whitelist", toJson (allowed.map Name.toString))]).compress

end InfoGeometryTests.WikiArithmeticBridgesAudit
