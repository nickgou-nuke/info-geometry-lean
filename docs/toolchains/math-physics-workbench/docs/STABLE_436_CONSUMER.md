# Stable 4.36 consumer proposal

This is a **proposed fresh Lake package**, not a migrated InfoGeometry checkout.
The dependency SHAs match the public releases recorded in the catalog. The
package has not been resolved or built here. No fabricated `lake-manifest.json`
is included. The proposed entrypoint imports Mathlib's idempotent API and proves
no new theorem; it does not exercise all installed libraries.

Create the files shown below in a new independent workspace on the development host. Install Lean
through the host's supported Elan setup, then resolve this new package's
dependencies and inspect the resulting lock. `lake update` is appropriate for
initializing this fresh package; it is **not** an instruction to update the
existing InfoGeometry repository. Check the resulting mathlib SHA with the
workbench `check-pins` command after committing the resolved metadata, and lock
all resulting packages in Git. Consult each project's current cache instructions
before fetching artifacts. A matching version string alone is not a cache key.

Build the selected imported modules and the actual pilot client. Capture axiom
footprints per declaration, apply the strict foundational allowlist, and review
the statements against their contract. PaperLib's own axiom audit allows tagged
megatheorems; its passing policy audit alone is insufficient for this project's
strict standard-axiom lane.

This consumer template is for using stable libraries locally. A contribution to
TauCeti must be tested separately against the destination's then-current base
and reviewed roadmap. The user repository stays on its native pin until its
own migration is reviewed and validated.

## Proposed files

These are documentation examples. This PR adds no executable Lean package,
changes no native dependency pins and supplies no resolved consumer manifest.

### `lean-toolchain`

```text
leanprover/lean4:v4.36.0
```

### `lakefile.toml`

```toml
# Proposed consumer workspace, not a resolved or compiler-tested Lake lock.
# All SHAs were read from the matching public v4.36.0 releases on 2026-12-08.
name = "MathPhysicsWorkbench"
defaultTargets = ["MathPhysicsWorkbench"]

[leanOptions]
autoImplicit = false
warningAsError = true

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[require]]
name = "TauCeti"
git = "https://github.com/TauCetiProject/TauCeti"
rev = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"

[[require]]
name = "FormalPapers"
git = "https://github.com/google-deepmind/formal-papers"
rev = "73c76b4ba5589d4214cc55baeacc7d3984d29c86"

[[require]]
name = "Physlib"
git = "https://github.com/leanprover-community/physlib"
rev = "7d983883c51c3b2519026b9fff4a1d9d6bc44ad2"

[[require]]
name = "cslib"
git = "https://github.com/leanprover/cslib"
rev = "22b39634cb3dc80d829683ad1f65c5680b722309"

[[require]]
name = "cslib-frontier"
git = "https://github.com/cslib-community/cslib-frontier.git"
rev = "3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c"

[[lean_lib]]
name = "MathPhysicsWorkbench"
```

### `MathPhysicsWorkbench.lean`

```lean
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent

/-!
# Consumer workspace entrypoint

This template contains no new mathematical claims. Its dependency configuration
is source-checked but has not been resolved or compiled in the preparation
environment. Add explicitly selected, reviewed owner imports during the pilot.
-/
```

Copy the repository's Apache 2.0 `LICENSE` into the new package. Resolve its
dependencies on the development host, review and commit the actual manifest,
then add and build the selected pilot imports plus a consuming example. The
entrypoint above alone does not exercise TauCeti, PaperLib, Physlib or CSLib.
