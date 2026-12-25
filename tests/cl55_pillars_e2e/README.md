# InfoGeometry `(5, 5)` Pillars — 4-Tier Opaque-Box E2E Verification Harness

Standalone Python 3 standard-library + Lean 4 verification suite covering all 21 features (`R1.1`–`R4`) across Milestones M1–M7 and the 8 pre-existing `(5, 5)` reference owners.

## Files
- `specs.py` — Authoritative encoding of Features `#1..#21` (84 atomic `ContractSymbolSpec`s with `expected_kind` `"prop"`/`"data"`/`"any"`), M1–M7 target modules (`Orthogonal55FourComponents`, `Cl55TensorPinRealization`, `O55CartanClassification`, `O55CartanCharPoly`, `Cl55SpinorCartanAlgebra`, `O55RelativisticSubalgebras`, `Cl55KoszulSuperalgebraBridge`, `O55SubgroupsAndComplexObstruction`, `O55SymmetricSpaceAndGradings`, `Cl55PillarsAudit`), the 8 reference + 12 supporting owners with exact verified namespaces, `DIMENSION_INVARIANTS` + `DIMENSION_INVARIANT_SOURCES`, `TIER3_BRIDGES` (`B1`–`B5` with `required_ref_decls` and `lean_bridge_assertions`), `TIER4_SCENARIOS` (`S1`–`S5` with `invariant_keys`), and preserved-file baseline SHA-256 digests.
- `probes.py` — Ephemeral Lean probe generator creating temporary `.lean` probe files inside `.lake/build/cl55_e2e_*` (cleaned via `try...finally` + `atexit`), comment/char/string-aware declaration parser (handling dotted `namespace A.B`, `mutual ... end`, and top-level `:=`/`where` truncation to prevent proof-body leakage), `target_namespace`-restricted and `type_regexes`-enforced 2-step contract resolver with per-feature `regex_fallback` deduplication, fail-closed `#print axioms` union parser (`⊆ {propext, Classical.choice, Quot.sound}`), Layer 1 `Lean.Meta` kernel `Expr` checks (`isProp` + elaborated `ppExpr` numeral tokens), Layer 2 opaque-box Lean `example` assertions for Tiers 1/3/4, and wrappers for `tools/infra/run_locked_lean.py`, `tools/infra/run_locked_lake_build.py`, and `tools/infra/axiom_check.py` (invoked with no outer build lock held).
- `gates.py` — Static quality & policy gate runner composing byte-0 5-line Apache 2.0 header check, direct Python `proof_proxy_staged_gate.check_text`, `opengauss_screener.py --strict --json`, `placeholder_audit.py --strict --format json`, `detect_hollow_theorems.py --strict`, `semantic_vacuity_gate.py --fail-on error`, `FullO55MatrixLaws` import ban (`import` / `public import` / `private import` / `meta import` / `import all`), balanced-delimiter anti-surrogate / trivial-arithmetic & `True` stub detector (`omega`, `simp`, `decide`, `rfl`, `norm_num`, `True.intro`, `⟨⟩`), preserved-file verification across both `git diff HEAD` and `git diff --cached`, and `--self-test` Part C negative fixtures (including `neg_public_import_and_omega_stub` and `neg_staged_preserved_file`).
- `run_e2e.py` — Main CLI entrypoint with per-section Lean error line attribution (`section Tier1_FXX`, `section Tier3_B*`, `section Tier4_S*`), independent per-scenario `S1`–`S5` Tier 4 evaluation, and `--self-test` Parts A–E.

## CLI Usage
```bash
python3 tests/cl55_pillars_e2e/run_e2e.py \
  [--tier {1,2,3,4} | --all | --self-test] \
  [--feature N] \
  [--json] \
  [--allow-pending-impl] \
  [--skip-lean] \
  [--wait-for-build-lock | --no-wait-for-build-lock] \
  [--timeout SEC]
```

- **Default mode**: `--all` (runs Tiers 1–4).
- **Exit code**: `0` iff `FAIL == 0` and (`PENDING_IMPL == 0` or `--allow-pending-impl`).
- **`--self-test`**: Validates the harness end-to-end against:
  - **Part A**: 8 reference + 12 supporting owners (presence, static hygiene, real batched Lean probe).
  - **Part B**: `.olean` kernel replay via `axiom_check.py` on all 8 reference owners.
  - **Part C**: 8 negative fixtures (`neg_missing_header`, `neg_sorry`, `neg_native_decide`, `neg_custom_axiom`, `neg_trivial_true`, `neg_decide_scalar_surrogate`, `neg_public_import_and_omega_stub`, `neg_staged_preserved_file`) plus a real Lean `#print axioms` negative kernel probe (`sorryAx`, `Lean.ofReduceBool`, custom `axiom`).
  - **Part D**: Preserved-file baseline SHA-256 + `git diff HEAD` / `git diff --cached` verification.
  - **Part E**: Parser, namespace/type resolver, `#print axioms` union/empty-list, and noisy `axiom_check.py` JSON parsing regression checks.

## Verification Tiers
1. **Tier 1 (`--tier 1`)**: Isolated per-feature verification (`#1..#20`) via strict `target_namespace` + `type_regexes` contract resolution, `run_locked_lake_build.py`, and consolidated Lean probe with Layer 1 `Lean.Meta` `isProp`/numeral checks, Layer 2 opaque-box `example` assertions, and `#print axioms`.
2. **Tier 2 (`--tier 2`)**: Policy, header, vacuity, balanced-delimiter anti-surrogate, preserved-file (`HEAD` + `--cached`) SHA-256, and module-wide transitive `Lean.collectAxioms` audit (`#21`).
3. **Tier 3 (`--tier 3`)**: Cross-pillar integration bridges (`B1`–`B5`) importing M1–M6 modules simultaneously with the 8 reference owners and verifying `required_ref_decls`, `Lean.Meta` checks, and `lean_bridge_assertions`.
4. **Tier 4 (`--tier 4`)**: Independent per-scenario certification (`S1`–`S5`), `DIMENSION_INVARIANTS` / `DIMENSION_INVARIANT_SOURCES` Lean assertions, and `.olean` kernel replay (`axiom_check.py`) across all M1–M7 modules.

## Ephemeral Probe & Preserved-File Policy
- `tools/infra/run_locked_lean.py:_resolve_repo_source` rejects `/tmp/*.lean` paths, so Lean probes live inside `tempfile.TemporaryDirectory(prefix="cl55_e2e_", dir=".lake/build")` (gitignored and ignored by `_olean_inventory`) and are removed on exit.
- Never modifies `lean/InfoGeometry.lean`, `lean/InfoGeometry/Algebra/All.lean`, `lean/InfoGeometry/Clifford/All.lean`, `lakefile.lean`, or `lakefile.toml`. `lakefile.lean` and `lakefile.toml` are enforced strictly untouched (`git diff HEAD` and `git diff --cached` empty + baseline SHA-256), while the shared root `InfoGeometry.lean` / `All.lean` files are verified across both `git diff HEAD` and `git diff --cached` to contain zero diff lines referencing any M1–M7 pillar module, `cl55_pillars_e2e`, or `cl55_e2e`.
