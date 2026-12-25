/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.RealConformalGeometry
import InfoGeometry.Clifford.RealConformalIncidence
import InfoGeometry.Clifford.RealConformalChirality
import InfoGeometry.Clifford.RealConformalWitt
import InfoGeometry.Twistor.RealConformalPlucker
import OAI.LinearAlgebra.SpectralBooks.CutSpectrum
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth
import InfoGeometry.Spectral.MatrixCutPrice
import InfoGeometry.Spectral.ConformalCutPrice
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Data.Json

/-! Audit every declaration owned by the seven canonical modules and three
explicitly reused upstream modules, including generated declarations.
Dependencies come from checked types and proof/definition values; axioms are
collected transitively. This is verification tooling, not a mathematical owner.
The audit mechanism is copied from OperatorGeometryDeclarationAudit.lean. -/

open Lean Elab Command

namespace CliffordSpectralDeclarationAudit

private def owners : Array Name := #[
  `InfoGeometry.Clifford.RealConformalGeometry,
  `InfoGeometry.Clifford.RealConformalIncidence,
  `InfoGeometry.Clifford.RealConformalChirality,
  `InfoGeometry.Clifford.RealConformalWitt,
  `InfoGeometry.Twistor.RealConformalPlucker,
  `OAI.LinearAlgebra.SpectralBooks.CutSpectrum,
  `OAI.LinearAlgebra.SpectralBooks.RawLogPrice,
  `OAI.LinearAlgebra.SpectralBooks.TriangleWidth,
  `InfoGeometry.Spectral.MatrixCutPrice,
  `InfoGeometry.Spectral.ConformalCutPrice
]

private def ownerOf (env : Environment) (moduleNames : Array Name) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => moduleNames[i.toNat]!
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
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if owners.contains (ownerOf env moduleNames name) then
      names := names.push name
  names := names.qsort Name.lt
  if names.isEmpty then
    throwError "No declarations found in requested owner modules"
  for name in names do
    let some info := env.find? name | throwError "Missing declaration {name}"
    let axioms ← collectAxioms name
    if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
      throwError "Rejected declaration {name}: unsafe, partial, or local axiom"
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Rejected axiom {ax} in declaration {name}"
    let dependencies := info.getUsedConstantsAsSet.toArray.qsort Name.lt
    let ownedDeps := dependencies.filter fun d => owners.contains (ownerOf env moduleNames d)
    liftIO <| IO.println (Json.mkObj [
      ("record", toJson "declaration"),
      ("name", toJson name.toString),
      ("module", toJson (ownerOf env moduleNames name).toString),
      ("kind", toJson (kindOf info)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson (axioms.map Name.toString)),
      ("dependencies", toJson (dependencies.map Name.toString)),
      ("owned_dependencies", toJson (ownedDeps.map Name.toString))
    ]).compress
  liftIO <| IO.println (Json.mkObj [
    ("record", toJson "summary"),
    ("declarations", toJson names.size),
    ("modules", toJson (owners.map Name.toString)),
    ("axiom_whitelist", toJson (allowed.map Name.toString)),
    ("status", toJson "PASS")
  ]).compress

end CliffordSpectralDeclarationAudit
