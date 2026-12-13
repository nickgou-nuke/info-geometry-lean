/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Lake
open Lake DSL

package InfoGeometryCore

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
  @ "v4.36.0"

@[default_target]
lean_lib InfoGeometryCore where
  globs := #[.andSubmodules `InfoGeometryCore]
