# Geodesic & Hydrodynamic Closure for Khesin–Misiołek–Modin (`arXiv:2411.03265v1`)

> **Authority & Scope Notice:** Lean 4 source code and kernel builds (`v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) are the sole proof authority. Live ArangoDB (`http://127.0.0.1:8530`, DB `infogeometry`) Declaration DAG and compiler `DAG.InfoTreeExtract` telemetry provide structural indexing and tactic-transition observability, never proof replacements. This closure covers finite-dimensional probability simplices (`Fintype ι`) and finite matrices (`Matrix n n ℝ`); infinite-dimensional Fréchet/Sobolev `Diff(M)` manifolds and continuum PDEs are out of scope.

---

## 1. Verified Lean 4 Owner Module

- **File:** [`KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean`](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean)
- **Namespace:** `InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure`
- **Metrics:** `1,334` lines, SHA-256 `62d2db2f76d9c63f9b2b8b09a24baa40638f4f3d03ff7d98866c3d3d751b3784`
- **Upstream Imports:** [`KhesinMisiolekModinInfoGeometryBridge.lean`](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeometryBridge.lean), `Mathlib`, `Mathlib.Analysis.Normed.Algebra.MatrixExponential`

### 1.1 Sections & Core Declarations

| Section | Focus | Core Declarations & Line Ranges |
|---|---|---|
| **§1** | Closed-form Fisher–Rao great-circle geodesics on `StrictProbability ι` | `bhattacharyyaCoeff_lt_one_of_ne`, `fisherRaoDist_pos_of_ne`, `sin_fisherRaoDist_pos_of_ne`, `fisherRaoGeodesicAmp`, `fisherRaoGeodesicAmpVel`, `fisherRaoGeodesicDensity`, `fisherRaoGeodesicProb`, `hasDerivAt_fisherRaoGeodesicAmp`, `hasDerivAt_fisherRaoGeodesicAmpVel` (`r'' + θ² r = 0`), `fisherRaoGeodesicAmpVel_normSq_eq_dist_sq`, `fisherRaoGeodesic_quarter_fisherPair_eq_dist_sq`, `fisherRaoGeodesic_satisfies_kmm_eq_6_7` ([L54–L457](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean#L54-L457)) |
| **§2** | Amari–Chentsov `α`-geodesics (`Φ_p` pullback), `∇^{(+1)}`-geodesics, KL Pythagorean theorem, & `α`-divergence Hessian | `phiP`, `phiPInv`, `alphaGeodesicLinear`, `alphaGeodesic`, `hasDerivAt_alphaGeodesic`, `hasDerivAt_alphaGeodesicVel`, `alphaGeodesic_ode` (`ρ'' - ((1+α)/2)(ρ'²/ρ) = 0`), `alphaGeodesic_ode_mixture`, `eGeodesic`, `hasDerivAt_eGeodesic`, `hasDerivAt_eGeodesicVel`, `eGeodesic_ode`, `relativeEntropy_three_point_identity`, `relativeEntropy_pythagorean`, `alphaDivergenceRaw`, `hasDerivAt_alphaDivergenceRaw_first`, `hasDerivAt_deriv_alphaDivergenceRaw_mGeodesic`, `second_deriv_alphaDivergence_mGeodesic_eq_quarter_fisherPair` ([L458–L839](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean#L458-L839)) |
| **§3** | Discrete complex Schrödinger ↔ Madelung hydrodynamic equivalence & conserved quantities | `discreteSchrodingerEq`, `discreteSchrodinger_iff_madelung`, `discreteMadelung_total_mass_deriv_zero`, `discreteMadelung_probability_conserved`, `discreteHamiltonianEnergy`, `discreteSchrodinger_energy_deriv_zero`, `discreteSchrodinger_matrix_iff_madelung`, `discreteMadelung_matrix_probability_conserved`, `discreteSchrodinger_matrix_energy_conserved` ([L840–L1144](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean#L840-L1144)) |
| **§4** | Matrix geodesics on `SPD_n` (Bures–Wasserstein horizontal lift & Fisher–Rao `NormedSpace.exp`) | `bwGeodesicLift`, `bwGeodesicCurve`, `bwGeodesicCurve_eq_congruence`, `bwGeodesicCurve_poly`, `hasDerivAt_bwGeodesicCurve_entry`, `bw_frobenius_distance_sq_expand`, `frExpCurve`, `frExpCurveVel`, `frExpCurve_zero`, `frExpCurve_symm`, `frExpCurve_mul_inv`, `hasDerivAt_frExpCurve`, `frExpCurve_constant_fisherRao_speed` (`= Tr(H²)`) ([L1145–L1334](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean#L1145-L1334)) |

---

## 2. Kernel Validation, Static Quality Gates, & `#print axioms`

| Check | Exit | Observed Result |
|---|---|---|
| `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings |
| `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure` | `0` | `Build completed successfully (8932 jobs)` |
| `python3 tools/infra/opengauss_screener.py --strict lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean` | `0` | `0 traps detected` |
| `python3 tools/quality/placeholder_audit.py --strict lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean` | `0` | `hard=0, soft=2, advisory=0` (`eGeodesic_zero`, `alphaDivergenceRaw_eq_alphaDivergence`) |
| `python3 tools/quality/semantic_vacuity_gate.py --fail-on error lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean` | `0` | `0 errors`, `2 warnings` (`eGeodesic_zero`, `alphaDivergenceRaw_eq_alphaDivergence`) |
| `python3 tools/quality/detect_hollow_theorems.py --strict lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean` | `0` | Clean |
| `! rg -n "sorry\|admit\|native_decide\|unsafe \|\baxiom \|\bclassical\b" lean/InfoGeometry/Canonical/KhesinMisiolekModinGeodesicAndHydrodynamicClosure.lean` | `0` | Zero matches |

All `16` transient `#print axioms` checks (`fisherRaoGeodesicProb`, `fisherRaoGeodesic_quarter_fisherPair_eq_dist_sq`, `fisherRaoGeodesic_satisfies_kmm_eq_6_7`, `alphaGeodesic_ode`, `eGeodesic_ode`, `relativeEntropy_pythagorean`, `second_deriv_alphaDivergence_mGeodesic_eq_quarter_fisherPair`, `discreteSchrodinger_iff_madelung`, `discreteMadelung_matrix_probability_conserved`, `discreteSchrodinger_matrix_energy_conserved`, `hasDerivAt_bwGeodesicCurve_entry`, `bw_frobenius_distance_sq_expand`, `frExpCurve_symm`, `frExpCurve_mul_inv`, `hasDerivAt_frExpCurve`, `frExpCurve_constant_fisherRao_speed`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 3. ArangoDB Declaration DAG (`kmm_geodesic_hydro_20261128`) & `InfoTreeExtract` Telemetry

- **Stream Command:** `PYTHONPATH=. bash tools/infra/python_with_arango.sh tools/infra/refresh_decl_graph.py --stream --import-root InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure --build-target InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure --namespace InfoGeometry --generation-id kmm_geodesic_hydro_20261128 --build-fingerprint "$BUILD_FP" --skip-prebuild --run-mode run`
- **Build Fingerprint (`BUILD_FP`):** `b523991c7444c7acf5c6519e16ceffb3644d33174930ab0f6b49f94d54ecb010`
- **ArangoDB Collection Metrics (`decls_g_kmm_geodesic_hydro_20261128`, `edges_g_kmm_geodesic_hydro_20261128`):**
  - `total_decls = 324`, `mod_decls = 73` (`InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure`)
  - `total_edges = 1179`, `valid_edges = 1179`, `orphan_edges = 0` (`27,363` out-of-slice edges dropped by scope filter)
  - AQL collision check against `decls_g_gen_20261124_235521`: `57` module `theorem` declarations, **`0` `canonicalTypeHash` collisions**, **`0` `canonicalValueHash` collisions**.
- **`DAG.InfoTreeExtract` Telemetry (`/tmp/kmm_geodesic_hydro_infotree.jsonl`):**
  - `decl = 87`, `tacticTransition = 6976`, `isSorrySourceScan = 0`
