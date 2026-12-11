/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Lean
import Lean.Util.CollectAxioms
import Lean.Meta.Basic
import Lean.Elab.Command
set_option autoImplicit false

/-!
# Transitive axiom dependency check

`#axiom_dependency_check decl` reports whether `decl` transitively depends
only on Lean's foundational axioms. It does not inspect theorem premises,
prove those premises, authenticate a process, or authorize an edit.
-/

open Lean Meta Elab Command

namespace InfoGeometry.Meta.AgentOsSyscalls

def isPermittedAxiom (ax : Name) : Bool :=
  ax == `propext || ax == `Classical.choice || ax == `Quot.sound

def collectForbiddenAxioms (declName : Name) : MetaM (Array Name) := do
  let axioms ← collectAxioms declName
  return axioms.filter (fun ax => !isPermittedAxiom ax)

elab "#axiom_dependency_check " id:ident : command => do
  let declName ← resolveGlobalConstNoOverload id
  let forbidden ← liftTermElabM <| collectForbiddenAxioms declName
  if !forbidden.isEmpty then
    let names := String.intercalate ", " (forbidden.toList.map toString)
    throwError s!"`{declName}` transitively depends on forbidden axioms: {names}"
  else
    logInfo s!"[AxiomDependencyCheck] `{declName}` uses only permitted foundational axioms"

end InfoGeometry.Meta.AgentOsSyscalls
