/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean
import InfoGeometry.Meta.EpistemicGate
set_option autoImplicit false

/-!
# Lake executable entry point for the epistemic gate.

This is a thin CLI adapter over the compiled gate commands in
`InfoGeometry.Meta.EpistemicGate`. It intentionally contains no gate logic:
all six invariants live in that owner module, and the kernel remains the only
authority for proof truth.
-/

open Lean Meta

private def runGateMeta (env : Environment) (x : MetaM (Array String)) : IO (Array String) := do
  let ctx : Core.Context := { fileName := "<epistemic_gate>", fileMap := .ofString "" }
  let st : Core.State := { env := env }
  let (issues, _) ← (MetaM.run' (ctx := {}) (s := {}) x).toIO ctx st
  return issues

private def report (issues : Array String) : IO UInt32 := do
  if issues.isEmpty then
    IO.println "epistemic_gate: PASS"
    return 0
  for issue in issues do
    IO.eprintln issue
  IO.eprintln s!"epistemic_gate: FAIL ({issues.size} violations)"
  return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--module", modStr] =>
      initSearchPath (← findSysroot)
      let mod := modStr.toName
      let env ← importModules #[{ module := mod }] {}
      let issues ← runGateMeta env (InfoGeometry.Meta.EpistemicGate.runGateOnModule env mod)
      report issues
  | ["--all-project", umbrella] =>
      initSearchPath (← findSysroot)
      let env ← importModules #[{ module := umbrella.toName }] {}
      let qenv := env.setExporting false
      let n := qenv.header.moduleData.size
      let mut issues : Array String := #[]
      for i in [:n] do
        let modName := qenv.header.moduleNames[i]!
        if !(modName.getRoot.toString.startsWith "Lean") &&
           !(modName.getRoot.toString.startsWith "Mathlib") then
          issues := issues ++ (← runGateMeta env (InfoGeometry.Meta.EpistemicGate.runGateOnModule qenv modName))
      report issues
  | _ =>
      IO.eprintln "usage: epistemic_gate --module <Module.Path>"
      IO.eprintln "       epistemic_gate --all-project <UmbrellaModule>"
      return 2
