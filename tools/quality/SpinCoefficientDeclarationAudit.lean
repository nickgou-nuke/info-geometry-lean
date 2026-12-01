/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.NewmanPenroseSpinBoost
import InfoGeometry.Geometry.SpinBoostWeightedConnection
import InfoGeometry.Geometry.SpinBoostWeightedConnectionConsumer
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
import InfoGeometry.OperatorAlgebra.OperatorRiccatiMatrixConsumer
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Data.Json
import Lean.PrivateName

/-!
# Declaration audit for spin-boost and operator Riccati owners

Enumerate the complete checked constant map and select declarations using
native module ownership.  There is no namespace-prefix, public-name, or
theorem-only filter: definitions, private helpers, generated declarations,
constructors and recursors are included when owned by one of the five modules.
Require a positive declaration count in every requested owner.

For each declaration, collect its transitive axiom dependencies through Lean's
native collector and inspect its checked type and value dependencies. Reject
owned axioms, unsafe or partial declarations, and any transitive axiom outside
the stated foundational whitelist. A final success record is emitted only
when no command logged an error.

This verifies the selected native declaration surface and its trust boundary.
It does not assert NP curvature equations, Petrov classification, global ODE
existence, or a full spacetime field-equation implementation.
-/

open Lean Elab Command

namespace SpinCoefficientDeclarationAudit

private def owners : Array Name := #[
  `InfoGeometry.Geometry.NewmanPenroseSpinBoost,
  `InfoGeometry.Geometry.SpinBoostWeightedConnection,
  `InfoGeometry.Geometry.SpinBoostWeightedConnectionConsumer,
  `InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative,
  `InfoGeometry.OperatorAlgebra.OperatorRiccatiMatrixConsumer
]

private def ownerOf (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]!
  | none => env.mainModule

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
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if owners.contains (ownerOf env name) then
      names := names.push name
  names := names.qsort Name.lt
  if names.isEmpty then
    throwError "No declarations found in requested spin-coefficient owner modules"
  for owner in owners do
    if !(names.any fun name => ownerOf env name == owner) then
      throwError "No declarations found in requested owner module {owner}"
  for name in names do
    let some info := env.checked.get.find? name |
      throwError "Missing checked declaration {name}"
    let axioms ← collectAxioms name
    if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
      throwError "Rejected declaration {name}: unsafe, partial, or local axiom"
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Rejected axiom {ax} in declaration {name}"
    let dependencies := info.getUsedConstantsAsSet.toArray.qsort Name.lt
    let ownedDeps := dependencies.filter fun dependency => owners.contains (ownerOf env dependency)
    liftIO <| IO.println (Json.mkObj [
      ("record", toJson "declaration"),
      ("name", toJson name.toString),
      ("module", toJson (ownerOf env name).toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson (axioms.map Name.toString)),
      ("dependencies", toJson (dependencies.map Name.toString)),
      ("owned_dependencies", toJson (ownedDeps.map Name.toString))
    ]).compress
  if (← MonadLog.hasErrors) then
    throwError "Declaration audit logged an error; refusing a success summary"
  let moduleCounts := owners.map fun owner => Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson (names.filter fun name => ownerOf env name == owner).size),
    ("private_declarations", toJson
      (names.filter fun name => ownerOf env name == owner && isPrivateName name).size)
  ]
  liftIO <| IO.println (Json.mkObj [
    ("record", toJson "summary"),
    ("declarations", toJson names.size),
    ("private_declarations", toJson (names.filter isPrivateName).size),
    ("module_counts", Json.arr moduleCounts),
    ("modules", toJson (owners.map Name.toString)),
    ("axiom_whitelist", toJson (allowed.map Name.toString)),
    ("status", toJson "PASS")
  ]).compress

end SpinCoefficientDeclarationAudit
