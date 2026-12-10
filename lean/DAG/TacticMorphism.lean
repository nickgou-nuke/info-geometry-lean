/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.BlockExport

set_option autoImplicit false

/-!
# Tactic morphism event schema

Re-exports the canonical `DAG.TacticMorphism` schema defined in `DAG.BlockExport`
without introducing a duplicate carrier definition.
-/

namespace DAG

/-- Concrete identity/no-op transition witness in `DAG.TacticMorphism`. -/
def skipTacticMorphism : TacticMorphism :=
  { tacticSyntax := "skip", beforeState := #[], afterState := #[] }

theorem skipTacticMorphism_preserves_state :
    skipTacticMorphism.afterState = skipTacticMorphism.beforeState := rfl

end DAG
