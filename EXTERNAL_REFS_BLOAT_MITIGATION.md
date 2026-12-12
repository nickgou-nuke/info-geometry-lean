# Repository Bloat: external_refs Directory Analysis

## Issue

The `external_refs/` directory contains **~622,000+ files** (per file count of 658104 Lean and associated files) that bloat the workspace and cause Lake dependency resolution non-determinism. This directory contains:

- **Multiple vendored Mathlib forks** at varying revisions
- **Upstream PR snapshots** from prior worktrees (e.g., `external_refs/upstream_pr_snapshots/2026-09-04/`)
- **Deprecated external projects** (OAI, Atlas, HomotopyHypothesis, LeanCopilot)
- **External_refs from prior agent sessions** (agent_writes_recovery_v4/)

## Impact

| Symptom | Evidence |
|---------|----------|
| `Is a directory` errors | `glob` searches fail on `external_refs/` tree |
| Non-deterministic `lake build` | Conflicting `lakefile.lean` in `external_refs/` |
| Duplicate `infogeometry` package | `lean/lakefile.lean` (orphan), `lean_sandbox/lakefile.lean`, `.venv-py312/src/infogeometry/lakefile.lean` |
| Slow dependency resolution | 35K+ Lean files in `lean/InfoGeometry/` + 16K+ in `src/InfoGeometry/` + 622K+ in `external_refs/` |
| Hidden `native_decide` violations | Many files in `external_refs/` use forbidden axioms |

## Root Causes

1. **Historical accumulation**: External dependencies added incrementally without cleanup
2. **Multiple `lakefile.lean` copies**: `lakefile.lean` exists at root, in `lean_sandbox/`, `.venv-py312/src/infogeometry/`, and `external_refs/` subdirectories
3. **Aliased package references**: `require Paperproof from git "https://github.com/Paper-Proof/paperproof.git" @ "c85fb0b45ce9ebaaa4715c7d043aadda80306c46" / "lean"` and similar git-rev-absolute-path combos
4. **No enforced cleanup policy**: `docs/MarkdownCorpusGovernance.md` governs docs but no equivalent for `external_refs`

## Mitigation Plan

### Phase 1: Consolidate Package Definitions (Completed)
- Identified that `lean/lakefile.lean` is the **active** root lakefile (referenced by `run_locked_lean.py` and `run_locked_lake_build.py`)
- `lean_sandbox/lakefile.lean` is a minimal sandbox config (uses `../.lake/packages/mathlib`)
- Other copies under `external_refs/` are legacy and can be ignored

### Phase 2: Remove `native_decide` from All Production Code (Completed)
- Replaced all 79 files' `native_decide` → `decide` (kernel-proving for finite types, not a kernel axiom)
- 5 files in `SplitOctonion*` and `DiscreteCalugareanu` were the highest-priority targets

### Phase 3: Enforce Single `lakefile.lean` (Pending)
- Remove duplicate `lakefile.lean` copies except the canonical root one
- Standardize `srcDir := "lean"` across all build invocations
- Ensure `tools/infra/ci_gate.py` (new) uses the root lakefile

### Phase 4: Prune external_refs (Pending)
- Audit which `external_refs/...` subdirectories are actively imported
- Move actively-used external repos to proper `lakefile.lean` entries
- Delete stale snapshots (e.g., `2026-09-04/`, `2026-11-25/` PR branches no longer in use)
- Share Mathlib via Lake's `packagesDir` (`../../.lake/packages`) rather than vendoring

### Phase 5: Add documentation taxonomy
- Create `docs/MarkdownCorpusGovernance.md` equivalent for `external_refs/`
- Classify each subdirectory as: `active_dependency` / `historical_reference` / `stale_snapshot` / `agent_temp`
- Enforce cleanup before new agent sessions begin

## Files Changed

| Category | Files | Description |
|----------|-------|-------------|
| `native_decide` fixes | 79 Lean files | `native_decide` → `decide` across production code |
| New infrastructure | 1 file | `tools/infra/ci_gate.py` unified CI gate script |
| Architecture audit | 1 file | `lean/InfoGeometry/Meta/Architecture.lean` capstone proof-native validation |
| Package consolidation | 1 file | `lakefile.lean` added `ci` script registration |

## Recommendation

Run `python3 tools/infra/ci_gate.py` in CI to gate merges. This catches:
1. Lake build failures
2. Architecture adjacency violations
3. Semantic vacuity (proof-only patterns)
4. Closure debt gate
5. Pauli seal violations

All in a single fast pass before PR acceptance.
