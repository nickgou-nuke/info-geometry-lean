# PG publication integration

## Source identity and review scope

The publication branch `feat/pg-livsic-pr-20261215` starts at upstream
`73513a3e99bd421f234506da4eb17d75121ac39b`. It contains only the PG and
Tomita-resolvent extension, without the independent Souriau development in
local commit `127b17b2f9279d9e0156470d5c33ff7bdb10b529`.

All six mathematical owners and the 31 existing project dependencies in their
import closure retain the source bytes accepted by the independent theorem QA.
The existing dependencies also match upstream `main`. Lean `4.34.1`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, the Lake configuration, and the
repository hooks and gate implementations are unchanged.

The original staged snapshot remains preserved in a separate branch, stash,
and the previously delivered archive. The historical records
`native-validation.json`, `qa-acceptance.json`, `qa-report.md`, `intake.md`,
`mathematical-audit.md`, and `source-map.md` retain their original base and paths.
They describe the original theorem acceptance rather than this later Git
publication layout.

## Focused import surface

The original command-only audit moved without a byte change from
`verification/pg-livsic/QAAudit.lean` to:

```lean
import InfoGeometry.OperatorAlgebra.PotapovGinzburgAudit
```

Its source SHA256 is
`74f93afe1ff266b43f969fdce2b95c05ed303337c1d7192c5fbda6a91fb773b3`.
It imports all six owners and checks the named contracts and native axiom
dependencies. Individual owner imports remain available for consumers that
do not need the aggregate audit.

The existing `InfoGeometry` library glob builds the new module. The ordinary
changed-module publication gate routes all seven new Lean files through its
canonical `lean/` build path. The mathematical dependency closure contains
37 project modules; the audit adds one canonical entry module to that surface.

`InfoGeometry.All` is unchanged from upstream. This draft therefore deliberately
provides focused imports rather than completing the root-umbrella registration
described in the Lake library's policy comment. Root-umbrella integration remains
a separate review item; importing only `InfoGeometry` or `InfoGeometry.All` does
not expose these new owners. No full-repository or umbrella compilation is
claimed.

## Fresh canonical audit

The relocated audit was compiled as its canonical module, with the same pinned
native compiler, private dependency snapshot, private outputs, and one compiler
under the task's authorized isolated-validation lock:

```text
python3 native-validation/pg/isolated_compile.py
  --modules InfoGeometry.OperatorAlgebra.PotapovGinzburgAudit
  --log native-validation/pg-publication/native-audit.log
```

The driver invoked Lean with `-j1 -M4096` and the repository's `lean/` directory
as its module root. The command exited 0 and confirmed that the source remained
unchanged. The emitted `.olean` SHA256 is
`8102d0411794e5f8487f3d0d1debad2ec9e6fe91b0c2d0731bc03647e66cbb42`.

The exact command and outcome are retained in
[publication-native-audit.json](publication-native-audit.json), with its output
in [publication-native-audit.log](publication-native-audit.log).

A source-only independent reviewer reconciled all 37 imported project modules,
230 unique owned declarations, and 14 type probes. The axiom union remains
exactly `propext`, `Classical.choice`, and `Quot.sound`. The audit log SHA256 is
`139915fd94c53c1a1a5a81decacefb22c6d32dc42f96af2dc7dcf4e6a9051083`.

## Publication gates

The ordinary installed pre-commit and pre-push hooks remain mandatory for this
branch. Their outcomes are reported in the pull request after they complete.
The historical unsuccessful commit attempts and the independent successful
staged check remain separate evidence; the canonical native audit above does
not substitute for the publication gates.
