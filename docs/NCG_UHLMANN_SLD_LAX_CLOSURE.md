# Noncommutative Operator Geometry Closure: SLD Positivity, Complex Uhlmann Submersion, Heisenberg–Lax Flow, and Abstract Ring Derivations

> **Authority & Scope Notice:** Lean 4 source code and kernel builds (`v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) are the sole proof authority. Live ArangoDB (`http://127.0.0.1:8530`, DB `infogeometry`) Declaration DAG and compiler `DAG.InfoTreeExtract` telemetry provide structural indexing and tactic-transition observability, never proof replacements. This module establishes finite-matrix (`Matrix n n ℂ`) and arbitrary unital associative ring (`[CommRing R] [Ring A] [Algebra R A]`) operator-geometry theorems without diagonal, scalar, or commutative surrogates; infinite-dimensional von Neumann / C\*-algebra completion and continuum Tomita–Takesaki analytic modular theory remain outside this owner file's scope.

---

## 1. Verified Lean 4 Owner Module

- **File:** [`NoncommutativeUhlmannSLDLaxClosure.lean`](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean)
- **Namespace:** `InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure`
- **Metrics:** `884` lines, SHA-256 `b67547d944c256432c041aba303ec3a854f3a739feca77e7fc6aff98ffd163a7`
- **Upstream Imports:** `Mathlib`, `Mathlib.Analysis.Normed.Algebra.MatrixExponential`, [`NoncommutativeOperatorMonotoneMetric.lean`](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeOperatorMonotoneMetric.lean)

### 1.1 Sections & Core Declarations

| Section | Focus | Core Declarations & Line Ranges |
|---|---|---|
| **§1** | General Noncommutative SLD Quantum Fisher Positivity (`Matrix n n ℂ`) & strictly noncommuting `2 × 2` witness | `noncomm_sldFisher_eq_hilbertSchmidt_sq`, `trace_conjTranspose_mul_self_re_eq_sum_normSq`, `noncomm_sldFisher_nonneg`, `noncomm_sldFisher_eq_zero_iff`, `noncomm_sldFisher_pos_of_mul_ne_zero`, `noncomm_sldFisher_pos_of_isUnit`, `ncWitnessA`, `ncWitnessL`, `ncWitnessL_hermitian`, `ncWitnessRho`, `ncWitness_noncommuting` (`ncWitnessRho * ncWitnessL ≠ ncWitnessL * ncWitnessRho`), `ncWitness_sldFisher_pos` ([L50–L215](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean#L50-L215)) |
| **§2** | Complex Uhlmann Purification Submersion `GL(n, ℂ) → Herm⁺_n` | `uhlmannProj`, `hsRealInner`, `uhlmannProj_conjTranspose`, `uhlmannProj_right_unitary_invariant`, `hsRealInner_right_skewHerm_killing`, `trace_herm_mul_skewHerm_re_eq_zero`, `hsRealInner_uhlmann_horizontal_vertical_orth`, `uhlmannPushforward_vertical_zero`, `uhlmannPushforward_horizontal_eq_sld`, `hsRealInner_horizontal_eq_sldFisher`, `uhlmannGeodesic`, `uhlmannGeodesic_zero`, `uhlmannGeodesic_poly`, `hasDerivAt_uhlmannGeodesic_entry` ([L219–L410](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean#L219-L410)) |
| **§3** | Noncommutative Heisenberg Unitary Flow, Matrix Lax / Euler–Arnold Equations, & Infinite Spectral Casimirs | `ncComm`, `ncComm_skew`, `ncComm_jacobi`, `trace_ncComm_zero`, `trace_mul_ncComm_cyclic`, `trace_pow_mul_ncComm_zero`, `hasDerivAt_matrix_pow_entry`, `noncomm_lax_trace_pow_conserved`, `noncomm_eulerArnold_energy_conserved`, `heisenbergUnitary`, `heisenbergEvolve`, `heisenbergUnitary_conjTranspose`, `heisenbergUnitary_mul_conjTranspose`, `heisenbergUnitary_conjTranspose_mul`, `hasDerivAt_heisenbergUnitary`, `hasDerivAt_heisenbergUnitary_conjTranspose`, `hasDerivAt_heisenbergEvolve`, `heisenbergEvolve_trace_pow_eq` ([L414–L713](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean#L414-L713)) |
| **§4** | Abstract Noncommutative Ring Derivations, Modular Centralizer Killing Flows, & Dirac Gauge Covariance (`[CommRing R] [Ring A] [Algebra R A]`) | `NCDerivation`, `innerDeriv`, `zeroNCDeriv`, `innerDeriv_apply`, `ncDerivBracket`, `ncDerivBracket_apply`, `ncDerivBracket_skew`, `ncDerivBracket_jacobi`, `ncDerivBracket_innerDeriv`, `modularCentralizer`, `ncGNSMetric`, `IsNCKillingDeriv`, `isNCKillingDeriv_bracket`, `innerDeriv_isNCKillingDeriv_of_mem_modularCentralizer`, `diracCovariant`, `pureGaugePotential`, `diracCovariant_pureGauge_eq_conj`, `diracLaplacian_pureGauge_covariant` ([L717–L882](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean#L717-L882)) |

---

## 2. Kernel Validation, Static Quality Gates, & `#print axioms`

- Locked single-file Lean verification (`python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean -- -DwarningAsError=true`): exited `0` (zero errors, zero warnings).
- Locked Lake build (`python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure`): exited `0` (`Build completed successfully (8926 jobs)`).
- Static quality gates:
  - `python3 tools/infra/opengauss_screener.py --strict lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean` -> exit `0` (`0 traps detected`)
  - `python3 tools/quality/placeholder_audit.py --strict lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean` -> exit `0` (`hard=0, soft=2, advisory=0`)
  - `python3 tools/quality/semantic_vacuity_gate.py --fail-on error lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean` -> exit `0` (`0 errors, 4 warnings`)
  - `python3 tools/quality/detect_hollow_theorems.py --strict lean/InfoGeometry/NCG/NoncommutativeUhlmannSLDLaxClosure.lean` -> exit `0` (clean)
  - Forbidden-token scan (`sorry|admit|native_decide|unsafe |\baxiom |\bclassical\b`) -> zero matches.
- Transient `#print axioms` audit (`20` declarations across §§1–4): `diracLaplacian_pureGauge_covariant` depends strictly on `[propext]`; the remaining `19` checked declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0` custom axioms).

---

## 3. ArangoDB Declaration DAG (`ncg_uhlmann_sld_lax_20261128`) & `InfoTreeExtract` Telemetry

- **Stream Command:** `PYTHONPATH=. bash tools/infra/python_with_arango.sh tools/infra/refresh_decl_graph.py --stream --import-root InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure --build-target InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure --namespace InfoGeometry --generation-id ncg_uhlmann_sld_lax_20261128 --build-fingerprint "$BUILD_FP" --skip-prebuild --run-mode run`
- **Build Fingerprint (`BUILD_FP`):** `70ab0348cd3b05972fd28ff6ae99b4d7928371b21ea379a70134e15df15dddb5`
- **ArangoDB Collection Metrics (`decls_g_ncg_uhlmann_sld_lax_20261128`, `edges_g_ncg_uhlmann_sld_lax_20261128`):**
  - `total_decls = 173`, `mod_decls = 82` (`53` module `theorem` declarations)
  - `total_edges = 400`, `valid_edges = 400`, `orphan_edges = 0` (`8,264` out-of-slice edges dropped by scope filter; `2` declarations in the single-module slice — `hasDerivAt_matrix_pow_entry.match_1_1` and `uhlmannPushforward_vertical_zero` — rely exclusively on out-of-slice Mathlib symbols and therefore have zero intra-slice edges)
  - AQL collision check against `decls_g_gen_20261124_235521`: **`0` `theorem` `canonicalTypeHash` collisions**; `3` `def` `canonicalValueHash` matches for `ncWitnessL` (`!![0, 1; 1, 0]` Pauli-X operator shared with `InfoGeometry.Algebra.GoldenMeanShift.A`, `InfoGeometry.OperatorAlgebra.CliffordDirac.MatrixModel.witnessA`, and `InfoGeometry.OperatorAlgebra.FiniteSampleOperatorLawNonidentifiability.sampleC`).
- **`DAG.InfoTreeExtract` Telemetry (`/tmp/ncg_uhlmann_sld_lax_infotree.jsonl`):**
  - `4,509` JSON objects (`decl = 113`, `tacticTransition = 4,396`), `isSorrySourceScan = 0`.
