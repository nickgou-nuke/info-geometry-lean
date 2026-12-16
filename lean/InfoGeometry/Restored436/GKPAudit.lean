/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

import InfoGeometry.Restored436.Digit436
import InfoGeometry.Restored436.Operator436
import InfoGeometry.Restored436.GKP436
import Lean

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      if owner.toString.startsWith "InfoGeometry.Restored436.Digit436." ||
          owner.toString.startsWith "InfoGeometry.Restored436.Operator436." ||
          owner.toString.startsWith "InfoGeometry.Restored436.GKP436." then
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        let kind := match info with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .axiomInfo _ => "axiom"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
        rows := rows.push <| Json.mkObj [
          ("name", toJson name.toString), ("module", toJson owner.toString),
          ("interfaceKind", toJson kind), ("axioms", toJson (axioms.map Name.toString))]
  if rows.isEmpty then
    throwError "No owned declarations found"
  let sorted := rows.qsort fun a b => a.compress < b.compress
  logInfo m!"AXIOM_AUDIT {Json.arr sorted |>.compress}"
