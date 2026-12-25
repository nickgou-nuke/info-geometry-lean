/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Lake
open Lake DSL

package spinorial_core_validation where
  srcDir := "../../lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib InfoGeometry where
  globs := #[.submodules `InfoGeometry.Canonical.SpinorialCore]
