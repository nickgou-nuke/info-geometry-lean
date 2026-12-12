# Epistemic Compilation Ledger & Causal Poset: Rosetta Stone ↔ Erlangen 2.0 Constructive Pure-Mathlib Formalization

Follows [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md), [`docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`](EPISTEMIC_COMPILER_FIELD_PROTOCOL.md), and [`docs/ALCHEMICAL_QMS_SOP.md`](ALCHEMICAL_QMS_SOP.md) (`QMS-SOP-ALC-001` v4.1, Risk Class `R4`).

---

## 0. Frozen Intake, QMS Intent Envelope, & Verification Scope

### 0.1 Frozen Verbatim Intake (`ORIGINAL_REQUEST.md`)
> **Initial Request — 2026-11-28T07:14:00Z**
> Epistemic-compile the Rosetta Stone ideas (first quantization of information surprisal into the modular surprisal operator, Reeb/Beltrami flows, symplectization/crossed-product, and Tomita–Takesaki modular flow) into pure Mathlib Lean 4 code—implemented in full with genuine lemmas and theorems with constructive proofs only—for production integration into the repository's canonical Lean library, complementing the Erlangen 2.0 framework across the noncommutative operator ring, its diffeomorphisms/automorphisms, vector fields, and Helmholtz–Hodge decompositions.
>
> **Follow-ups — 2026-11-28T08:12:32Z, 08:12:53Z, 08:38:00Z, 09:20:27Z**
> - `"use the defaults proceed directly"` (multi-module repository engineering workflow).
> - `"PROCEED IMPLEMENT IN FULL WITH GENUINE LEMMAS AND THEOREMS WITH CONSTRUCTIVE PROOFS ONLY"`.
> - User Lean 4 blueprint for `InfoGeometry.OperatorAlgebra`: `IsOperatorialKillingField`, `operatorialKillingLieSubalgebra`, `lieSpan_le_operatorialKilling`, `autStateAction`, `autMetricAction`, `stateMetricAutomorphismSubgroup`, `aut_erlangen_closure_of_killing_flows` — preserving genuine noncommutative `[Ring A]` (`NonAssocDerivation.derivations R A`) alongside a commutative `Derivation R A A` bridge, generalized constructive parameter groups, and `OperatorErlangenGaloisConnection` / `adK` wiring.
> - Prior verified sibling deliverable noted by parent: `lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean` (`193/193` declarations with `0 Classical.choice`, `0 sorryAx`, `0 custom axioms`).

### 0.2 QMS Formal Intent Envelope (`QMS-SOP-ALC-001 §3.6`) & Toolchain Fingerprint (`§11.0`)

```json
{
  "concept_id": "rosetta-stone-erlangen-2-0-constructive",
  "intake_classification": "theorem-bearing",
  "classification": "constructive algebraic modular flow, Connes cocycle, surprisal derivation, operatorial Killing Lie closure, symplectization crossed product, and scale decomposition",
  "mathematical_domain": [
    "noncommutative operator ring & Erlangen 2.0 Galois connection",
    "operatorial Killing Lie subalgebras & automorphism Erlangen closure",
    "diffeomorphism/automorphism density-orbit scale decomposition",
    "first-quantized surprisal & Tomita-Takesaki algebraic modular flow",
    "Reeb/Beltrami flows & Helmholtz-Hodge splitting",
    "constructive Z-crossed product & symplectization cocycles"
  ],
  "target_status": "theorem-backed",
  "risk_level": "R4",
  "git_head": "e2aa23c786c63c8992e8936346ed5f7782e4e164",
  "lean_toolchain": "leanprover/lean4:v4.34.1",
  "lean_version": "Lean (version 4.34.1, aarch64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)",
  "lake_version": "Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)",
  "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "constructive_deliverables": [
    "lean/InfoGeometry/Modular/ConstructiveAlgebraicConnesCocycle.lean",
    "lean/InfoGeometry/Erlangen/ErlangenRosettaIntertwining.lean",
    "lean/InfoGeometry/OperatorAlgebra/OperatorialKillingErlangenClosure.lean",
    "lean/InfoGeometry/Modular/ConstructiveSymplectizationCrossedProduct.lean"
  ],
  "companion_constructive_deliverable": "lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean",
  "non_theorem_claims": [
    "continuous 1-parameter unitary groups exp(i t H) on complex Hilbert spaces and Stone's theorem",
    "operator-valued Real.log / unbounded self-adjoint modular Hamiltonians",
    "infinite-dimensional von Neumann / Type III Tomita-Takesaki modular completions and C*-algebra norm completions",
    "infinite-dimensional Fréchet/ILH manifold structure on Diff(M) and SDiff(M)",
    "Moser transitivity onto all smooth positive densities",
    "global 3D Euler/Navier-Stokes PDE existence and Chow-Rashevskii controllability"
  ]
}
```

### 0.3 Constructive Verification Scope Summary
- **Checkout & Toolchain**: Git HEAD `e2aa23c786c63c8992e8936346ed5f7782e4e164`, Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Kernel Axiom Footprint of Constructive Deliverables**: `1,489` compiled declarations across M1/M2/M2b/M3 (`324 + 354 + 260 + 551`) plus `193` declarations in `NoncommutativeOperatorErlangenWeylJaynesInstantiations` = `1,682` total declarations (`8,458` lines), audited with **0 `Classical.choice`**, **0 `sorryAx`**, **0 custom axioms**, and **0 `Lean.ofReduceBool`/`native_decide`** (exclusively `[propext, Quot.sound]` subsets).

---

## 1. Live Service Status & Discovery Provenance

All local navigation services and filesystem artifacts were probed read-only on `2026-11-28` at checkout `e2aa23c786c63c8992e8936346ed5f7782e4e164`:

| Service / Artifact | Endpoint / Location | Status | Observed Counts, Freshness & Authority Caveat |
|---|---|---|---|
| **InfoTree / Declaration DAG** | `http://127.0.0.1:8530` (`infogeometry`) | **REACHABLE, STALE / INCOMPLETE** | `decls`: `306,503`; `edges`: `2,085,736`; `decl_graph_generations`: `10` entries (latest full `InfoGeometry.All` is `gen_20261124_235521` on `2026-11-25` with `379,783` decls / `2,645,807` edges, plus partial `2026-11-28` `kmm_2411_03265_20261128*` & `kmm_bridge_20261128`); `raw_infotree_generations`: `4` bounded single-file exports; `repo_phylogeny_generation_receipts`: `3` stale receipts at `033fbf0e6fc61a8c24c825ab39ad480460804a85` (`snapshotHeadPresentInArango=False`). Only `2` of `9` reference modules (`OperatorErlangenGaloisConnection`: `4`, `LieFlowLogJacobianBridge`: `5`) and `0` of `5` new constructive modules appear in `decls`. Navigation only — never Lean proof authority. |
| **Local DAG Artifacts** | `artifacts/dag/index/meta.json` | **PRESENT, STALE** | Timestamp `2026-11-25T00:46:58.094164+00:00`, `schemaVersion=3`, `importRoot="InfoGeometry.All"`, `nodeCount=379,783`, `edgeCount=2,645,807`, `typeCount=20,973`, `morphismCount=40,977`. Predates 2026-11-27/28 formalizations. |
| **Darwin Commit Graph** | `http://127.0.0.1:8530` (`darwin_commits`) | **REACHABLE, STALE** | `13` non-system collections (`commit_nodes`: `13,682` latest `2026-10-26`; `evo_commits`: `27,665` latest `2026-10-29`; `commit_decl_edges`: `7,947,023`; `taxonomy_ranks`: `6,618`; `commits` absent/404). |
| **PDS ArangoDB** | `src/igf/config/env_aliases.py` + `:8530`/`:8532`/`:8538`/`:8540` | **NO SEPARATE `pds` DB** | No separate `pds` database is configured in `src/igf/config/env_aliases.py` or present in `_api/database/user` on any Arango instance; phylogeny metadata consists solely of the 3 stale `repo_phylogeny_generation_receipts` inside `infogeometry`. |
| **Hive Live** | `http://127.0.0.1:8540` (`hive_live`) | **REACHABLE** | `48` non-system collections (`hive_events`, `hive_goals`, `hive_proof_state_packets`, etc.; `/_api/version` without DB returns 401; `/_db/hive_live/_api/collection` returns 200). |
| **Alexandria Literature** | `:8532` (`alexandria`) & `:8538` (`alexandria_dag_brain`) | **REACHABLE** | Arango `3.12.10-1`, `10` collections each. Literature retrieval context only — never Lean proof authority. |
| **Direct Repository Fallback** | `lean/`, `src/`, `docs/`, `.lake/build/lib/lean/` | **COMPLETE & AUTHORITATIVE** | Direct source & compiled `.olean` audit across all deliverables and reference modules. |

Fallback scope: direct repository source search and compiled `.olean` scan across `lean/`, `src/`, `docs/`, and `tools/infra/axiom_index.py` (`scan_olean_batch`) provide the complete, authoritative declaration inventory for this compilation.

---

## 2. Reference Module Inventory, Disambiguations, & `All.lean` Status

### 2.1 Requested Reference Items & Related Multi-Owner Disambiguations

| Requested Item / Context | Exact Resolution in `/home/goutev/repos/info-geometry-lean` | Lines | Built `.olean`? | Axiom / Choice Status |
|---|---|---|---|---|
| `ArnoldBeltramiContact.lean` | `lean/InfoGeometry/Canonical/ArnoldBeltramiContact.lean` | 298 | Yes | Choice-dependent (`ℝ`, `ContinuousAlternatingMap`) |
| `ArnoldBeltramiVolumeCharacters.lean` | `lean/InfoGeometry/Canonical/ArnoldBeltramiVolumeCharacters.lean` | 68 | Yes | Choice-dependent (`ℝ`, `Measure`) |
| `ArnoldSDiffFlowErlangenClosure.lean` | `lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean` (`??` untracked; live §§1–17 + `ObservablePullbackErlangen`) | 3,549 | Yes | Choice-dependent (`ℝ`, `MeasureTheory`, `fderiv`, `QuotientGroup`); generic cores in §§11–13 (`genericRayNormalizer`, `genericForwardFlowSubmonoid`, `genericFlowRangeSet`) are choice-free |
| `OperatorErlangenGaloisConnection.lean` | `lean/InfoGeometry/Canonical/OperatorErlangenGaloisConnection.lean` (namespace `InfoGeometry.Canonical.OperatorErlangenFixedPoints`) | 52 | Yes | **Choice-free** (`7/7` `.olean` decls, `0 Classical.choice`) |
| `ArnoldInformationGeometry` | Single file `lean/InfoGeometry/Canonical/ArnoldInformationGeometry.lean` (not a directory) | 58 | Yes | Choice-dependent (`ℝ`, `Measure`) |
| `SmoothDiffeomorphismDensityOrbit.lean` | `lean/InfoGeometry/Canonical/SmoothDiffeomorphismDensityOrbit.lean` | 127 | Yes | Choice-dependent (`Measure`, `MulAction.orbitEquivQuotientStabilizer`) |
| `LieFlowLogJacobianBridge.lean` | **Two-owner disambiguation:** `lean/InfoGeometry/Analysis/LieFlowLogJacobianBridge.lean` (finite `Matrix (Fin n) (Fin n) ℝ` exponential flow) vs. `lean/InfoGeometry/Canonical/LieFlowLogJacobianBridge.lean` (scalar `logJacobianCocycle`) | 301 / 105 | Yes (both) | Choice-dependent (`ℝ`, `Real.log`, `Matrix`) |
| `LieFlowLogJacobianSymplectization.lean` | **ABSENT (`NOT_FOUND_IN_TREE`)** — constructively realized by M3 `InfoGeometry.Modular.ConstructiveSymplectizationCrossedProduct` | N/A | N/A | Constructive replacement (`551/551` choice-free) |
| `LieFlowDilatonSymFactorization.lean` | `lean/InfoGeometry/Canonical/LieFlowDilatonSymFactorization.lean` | 42 | Yes | Choice-dependent (`ℝ`, `Matrix`) |
| `NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean` | `lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean` (`??` untracked) | 959 | Yes | **Choice-free** (`193/193` decls, `0 Classical.choice`) |
| `ErlangenTwoZeroOperatorRing.lean` (two-owner context) | `lean/InfoGeometry/Canonical/ErlangenTwoZeroOperatorRing.lean` (557L) vs. `lean/InfoGeometry/Erlangen/ErlangenTwoZeroOperatorRing.lean` (486L, division-free laws imported by M2) | 557 / 486 | Yes (both) | `Erlangen/` Parts 1 & 4 choice-free |
| `ModularSurprisalDerivationBridge.lean` (three-owner context) | `lean/InfoGeometry/Information/ModularSurprisalDerivationBridge.lean` (318L) vs. `lean/InfoGeometry/Modular/ModularSurprisalDerivationBridge.lean` (335L) vs. `lean/InfoGeometry/Volume/ModularSurprisalDerivationBridge.lean` (109L) | 318 / 335 / 109 | Yes (all 3) | Distinct domain owners |
| `NoncommutativeOperatorErlangenGrothendieckBridge.lean` (context) | `lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenGrothendieckBridge.lean` (`A` pre-staged) | 769 | Yes | `235/239` decls choice-free; `4` Mathlib choice hits (`erlangenGaloisConnection`, `erlangenClosure_generated_flows_le`, `aut_erlangen_closure_of_killing_flows`, `lieSpan_le_operatorialKilling`) |

### 2.2 Umbrella Barrel (`All.lean`) & Repository Hygiene Status
- `lean/InfoGeometry/All.lean` (1,487 lines, ` M` dirty from concurrent unrelated imports at lines 760–762 including unbuilt `InfoGeometry.Canonical.KhesinMisiolekModinInformationGeometryBridge`), `lean/InfoGeometry/OperatorAlgebra/All.lean` (337 lines, clean), and `lean/InfoGeometry.lean` (11,239 lines, clean) were **intentionally left untouched** to preserve unrelated work (`AGENTS.md`) and avoid pulling unbuilt concurrent modules.
- `lean/InfoGeometry/Modular/All.lean` and `lean/InfoGeometry/Erlangen/All.lean` do not exist. Because `lakefile.lean` configures `lean_lib InfoGeometry` with `globs := #[.andSubmodules \`InfoGeometry]`, all four constructive deliverable modules (`ConstructiveAlgebraicConnesCocycle`, `ErlangenRosettaIntertwining`, `OperatorialKillingErlangenClosure`, `ConstructiveSymplectizationCrossedProduct`) are first-class Lake-buildable modules.
- M2b (`OperatorialKillingErlangenClosure.lean`) was unstaged cleanly via `git reset HEAD -- lean/InfoGeometry/OperatorAlgebra/OperatorialKillingErlangenClosure.lean` so all four M1–M3 deliverables sit cleanly as `??` untracked files alongside M1/M2/M3 without touching unstaged concurrent edits in `OperatorErlangenFixedPoints.lean`.

---

## 3. Seven-Domain Intertwining Map & Lean `v4.34.1` Formal Obstructions

### 3.1 Explicit Intertwining Across All Seven Domains

| # | Domain Pair | Constructive Intertwining Realized (0 `Classical.choice`) | Analytical / Choice-Dependent Boundary & Obstruction |
|---|---|---|---|
| **1** | **Noncommutative Operator Ring ↔ Erlangen 2.0 Galois Connection** | `OperatorErlangenGaloisConnection` (`fixingSubgroup`, `subgroup_le_fixingSubgroup_iff`) + `Erlangen20OperatorGeometryDatum` + `ErlangenTwoZeroOperatorRing` + `InvariantGeometry` intertwined in `ErlangenRosettaIntertwining` with `adKCentralizer`, `unitConj_galois_adK`, `derivationStabilizer_galois`, `transportErlangen20Datum`, and `transportOperatorIntertwiner`. | `OperatorErlangenFixedPoints.orbit_quotient_stabilizer_equiv` and `NoncommutativeOperatorErlangenGrothendieckBridge.erlangenGaloisConnection` (`OrderDual`) pull `Classical.choice`. |
| **2** | **Operatorial Killing Lie Subalgebras ↔ Automorphism Erlangen Closure** | `OperatorialKillingErlangenClosure` preserves genuine noncommutative `[CommRing R] [Ring A] [Algebra R A]` via `NonAssocDerivation.derivations R A`, defining `IsNCOperatorialKillingField`, `ncOperatorialKillingLieSubalgebra`, inductive `InductiveLieClosure` (`nc_constructiveLieClosure_subset_operatorialKilling`), `autStateAction`, `autMetricAction`, `stateMetricAutomorphismSubgroup`, `InductiveSubgroupClosure` (`aut_erlangen_closure_of_killing_flows` generalized to arbitrary `[Group T]` / `[AddCommGroup T]`), `stateMetric_and_fixingSubgroup_iff`, and `innerDerivationEnd_mem_ncOperatorialKilling_of_cyclic`, plus commutative `commDerivationToNonAssoc` bridge. | Mathlib `Derivation R A A` requires `[CommSemiring A]` (destroying noncommutativity), and `LieSubalgebra.lieSpan`/`≤` + `Subgroup.closure`/`le_inf_iff` pull `Classical.choice` in `v4.34.1`. |
| **3** | **Diffeomorphisms / Automorphisms ↔ Density-Orbit Scale Decomposition** | `SemidirectAutomorphismGroup` (`SemidirectGroup A := Aut(A) ⋉ Aˣ`) + `ConstructiveSymplectizationCrossedProduct` (`scaleNormalizer G K ω ≤ G × Kˣ`, `scaleChar : scaleNormalizer →* Kˣ`, `unitStabilizer_eq_ker_scaleChar`, `unitStabilizer_normal`, `fixingSubgroup_normal_of_faithful_scale`, `CosetQuotient`, `scaleFiberEquiv`, `scaledStateMetricSubgroup`) replace topological `smoothDiffeomorphismSubgroup` / `ℝ≥0ˣ` measure characters constructively over `[CommRing K]`. | `SmoothDiffeomorphismDensityOrbit`, `ArnoldBeltramiVolumeCharacters`, and `ArnoldSDiffFlowErlangenClosure` use `MeasureTheory.Measure`, `ℝ≥0`, `Multiplicative ℝ`, and `QuotientGroup` / `orbitEquivQuotientStabilizer`, pulling `Classical.choice`. Infinite-dimensional Fréchet `Diff(M)` manifold structure & Moser density transitivity remain open debt. |
| **4** | **Vector Fields & Reeb/Beltrami Flows ↔ Derivations & Peirce/Souriau Foliation** | `NoncommutativeRadonNikodymDLog` (`dlogL`, `dlogR`) + `DualExponentialCommutatorBridge` (`RingDerivation`) + `ErlangenRosettaIntertwining` (`[D', adK] = adK_surprisalGen`, `surprisalGen_stationarity_iff_central` equating `D'(K)=0` with `[D', adK]=0` modulo `Z(A)`), Peirce intertwining (`surprisalGen_peirce_intertwine_of_comm`), choice-free `Fin 3 → R` `CommDeriv3` (`curl3_grad3_zero`, `div3_curl3_zero`, `beltramiShearVec_beltrami`, `beltramiShearVec_reeb_equations` for `s^2 = 1`), and `Mat2Op`/`ParabolicOp` `3×3` `symPart3`/`antisymPart3`/`dilatonPart3` trace factorization (`parabolicTrace_dilatonPart3_symPart3`). | `ArnoldBeltramiContact`, `ArnoldBeltramiFlow`, and `LieFlowLogJacobianBridge` use `ℝ`, `ContinuousAlternatingMap`, `fderiv`, and `Real.log`. Global 3D Euler/NS PDE integration of arbitrary smooth vector fields & smooth `SDiff(M)*` coadjoint manifolds remain open debt. |
| **5** | **Helmholtz–Hodge Decompositions ↔ Modular & Erlangen Splitting** | `HodgeGeometricCalculus` + `ErlangenRosettaIntertwining` (`addHom_commutes_laplacian`, `hodgePacket_end_commutes_Δ`, `hodgePacket_groupAction_commutes_Δ`, `decompositionPacket_commutes_of_stabilizes`, `innerDerivationOf_commutes_laplacian_of_harmonic`, and noncommutative Weitzenböck `nc_helmholtz_weitzenboeck`). | `HodgeHelmholtzKreinDecomposition` norm-squared additivity (`InnerProductSpace ℝ`) and `NoncommutativeHelmholtzWeitzenboeck` `fin_cases` pull `Classical.choice`; global `L^2` spectral curl decomposition remains open debt. |
| **6** | **First-Quantized Surprisal ↔ Tomita–Takesaki Modular Flow & KMS** | `ConstructiveAlgebraicConnesCocycle` (`[AddCommGroup T]` `AlgebraicModularFlow`, `AlgebraicConnesCocycle`, `perturbedFlow`, `dualCocycle`, `chain_cocycles`, `unitaryInnerFlow`, `TomitaMirrorInvolution`, `ReflectsModularFlow`, `AlgebraicKMSTrace`, `kms_tracial_on_fixed`, `kms_centralizer_stable`, `IntMat2` `O(2,ℤ)` and `SL₂(ℤ)` witnesses) intertwined with `surprisalGen := -dlogL D u` and `kms_adK_surprisalGen_zero`. | Continuous `ℝ`/`ℂ` 1-parameter `exp(i t H)`, Stone's theorem, unbounded self-adjoint modular Hamiltonians, and infinite-dimensional von Neumann / Type III Tomita–Takesaki completions depend on `Classical.choice` and remain open debt. |
| **7** | **Symplectization / `ℤ`-Crossed-Product & Log-Jacobian / Radon–Nikodym Cocycles** | `ConstructiveSymplectizationCrossedProduct` (filling absent `LieFlowLogJacobianSymplectization.lean`) builds `SkewLaurentCrossedProduct A σ` (`BoundedSeq`, `Ring`, `StarRing`, `embedAlg` + `embedAlg_one`, `embedUnitary`, covariance, `conditionalExpectation`), `connesCocycleIso` + `connesCocycleIso_chain`, `dualScale` (`RingEquiv`) / `dualScaleStarEquiv`, `scaleDualAction` preserving `conditionalExpectation`, `logScaleCocycle`, and `surprisalGen_connesCocycle`. | Mathlib `Finsupp`, `Equiv.Perm.zpow`, and `QuotientGroup` pull `Classical.choice`; analytic `Real.log` Radon–Nikodym cocycles on measure spaces remain choice-dependent / open. |

### 3.2 Lean `v4.34.1` / Mathlib `d13f23b7` `Classical.choice` Obstructions Discovered in M1–M3

| Obstruction Trigger in Lean `v4.34.1` / Mathlib `d13f23b7` | Root Cause | Constructive Replacement in M1–M3 |
|---|---|---|
| `ℝ`, `ℂ`, `NNReal` (`ℝ≥0`), `Real.log`, `Real.exp`, `MeasureTheory.Measure` | Cauchy-real/Dedekind construction, `Real.log`, and outer-measure APIs use `Classical.choice`. | Parameterize over `[CommRing R]`, `[CommRing K]`, `[AddCommGroup T]`, `[LinearOrder T]`, `[Group G]`, `Kˣ`, and concrete `ℤ` rings (`IntMat2`, `Mat2 ℤ`, `Mat2Op ℤ`, `ParabolicOp ℤ`). |
| `ℚ` (`Init.Data.Rat.Basic`: `Rat.add`, `Rat.mul`, `Rat.instAdd`) | Lean 4 core `Rat` arithmetic reduction/normalization pulls `Classical.choice`. | `[CommRing R]` with `[Invertible (2 : R)]` / `[Invertible (3 : R)]` or division-free `2 •` / `3 •`, plus `ℤ` witnesses. |
| Mathlib `Matrix.instRing`, `Matrix.mul`, `Matrix.trace`, `Fin.sum_univ_*`, `Matrix.fromBlocks` | `Finset.sum` / `Fintype` decidability (`Finset.sum_comm'` `classical`) pulls `Classical.choice`. | Explicit 4-tuple / 9-tuple carriers (`IntMat2`, `Mat2Op`, `ParabolicOp`, `Mat2`, `ConstructiveMat2`) with direct `Ring`/`StarRing`/`Algebra` instances. |
| `Finsupp`, `Finset.sum`, `[DecidableEq A]` | `Finsupp` support finsets and `Finset.sum` require `DecidableEq` / `classical`. | M3 `BoundedSeq A` (`ℤ → A` with uniform `bound : ℕ`) quotiented by `boundedSetoid A`, with recursive `sumIntRange`. |
| `Equiv.Perm.zpow` | `Equiv.Perm` `zpow` instance pulls `Classical.choice`. | M3 `ofStarRingEquiv` via explicit `ℕ`/`ℤ` recursion (`iterStarRingEquiv`, `zpowStarRingEquiv`). |
| `QuotientGroup` (`H ⧸ N`, `quotientKerEquivOfSurjective`) & `MulAction.orbitEquivQuotientStabilizer` | Coset/orbit quotient wrappers pull `Classical.choice`. | M3 direct `Quotient (cosetSetoid H N)` (`CosetQuotient`, `cosetQuotientGroup`, `cosetEquivOfSection`, `scaleFiberEquiv`). |
| `Derivation R A A`, `LieSubalgebra R (Derivation R A A)`, `LieSubalgebra.lieSpan`/`≤` | Mathlib `Derivation R A A` requires `[CommSemiring A]`; `lieSpan`/`lieSpan_le` pull `Classical.choice`. | M2b `NonAssocDerivation.derivations R A` preserving `[Ring A]`, `ncOperatorialKillingLieSubalgebra`, inductive `InductiveLieClosure`, plus `commDerivationToNonAssoc` bridge. |
| `Subgroup.closure`/`Subgroup.closure_le` & `le_inf_iff` | Lattice/closure wrappers pull `Classical.choice`. | M2b `InductiveSubgroupClosure` (`constructiveSubgroupClosure_le`) generalizing `aut_erlangen_closure_of_killing_flows` and `aut_erlangen_closure_of_add_flows`. |
| `(⊤ : Subalgebra R A)` (`Top.top`) | `Subalgebra` `Top` instance pulls `Classical.choice`. | Explicit `fullEndSubalgebra` (`carrier := Set.univ`). |
| Generic `LinearMap.map_sub` | `map_sub` on general `LinearMap` pulls `Classical.choice` in `v4.34.1` elaboration. | `lin_map_sub_cf` via `sub_eq_add_neg` + `map_add` + `map_neg`. |
| `fin_cases` | Tactic uses `Classical.propDecidable` pulling `Classical.choice`. | Explicit `match i with \| 0 => ... \| 1 => ... \| 2 => ...` in M2 `Fin 3` Beltrami/Weitzenböck calculus. |
| `MonoidHom.range`, `Submodule.range`, `LinearMap.ker`, `LieQuotient`, `GaloisConnection` (`OrderDual`) | Mathlib range/ker/OrderDual wrappers pull `Classical.choice`. | Explicit set image `flowImageSubgroup`, `unitStabilizer_eq_ker_scaleChar`, and explicit `<->` Galois equivalences (`derivationStabilizer_galois`, `subgroup_le_fixingSubgroup_iff`). |

---

## 4. Proved Constructive Theorems

All declarations listed in this section are kernel-checked in the current checkout with **0 `Classical.choice`**, **0 `sorryAx`**, **0 custom axioms**, and zero native-decide / Boolean reflection (only `propext` and `Quot.sound`), and all concrete witnesses are non-commuting.

### 4.1 M1 — Algebraic Modular Flow, Connes Cocycle, Tomita Mirror, and KMS Trace

| Status | Tag | Owner | Proved Declarations | Constructive Scope & Kernel Axioms |
|---|---|---|---|---|
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `AlgebraicModularFlow`, `act_zero_eq_refl`, `act_comm`, `act_neg_eq_symm`, `act_sub` | Constructive `[AddCommGroup T]` modular flow of `StarRing` automorphisms; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `AlgebraicConnesCocycle`, `cocycle_zero_eq_one`, `cocycle_star_add`, `cocycle_neg_eq_symm`, `perturbedFlow`, `perturbedFlow_add`, `dualCocycle`, `perturbedFlow_dualCocycle`, `chain_cocycles`, `chain_cocycles_perturbedFlow` | Connes 1-cocycle, cocycle-perturbed modular flow, dual cocycle, and chain composition; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `conjInnerEquiv`, `conjInnerFlow`, `unitaryInnerFlow`, `unitaryInnerFlow_toRingEquiv`, `innerCocycle`, `innerCocycle_perturbedFlow` | Inner unitary flows and inner Connes 1-cocycles; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `TomitaMirrorInvolution`, `starMirror`, `ReflectsModularFlow`, `CommutesWithStar`, `reflects_symm`, `reflects_fixed_point`, `reflects_perturbedFlow` | Constructive Tomita mirror involution `J` reflecting modular flow; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `AlgebraicKMSTrace`, `flow_invariant_one`, `flow_invariant_int`, `kms_neg_one`, `kms_add_one`, `kms_commutator_defect`, `kms_tracial_on_fixed`, `kms_faithful_fixed_iff`, `kms_centralizer_stable`, `innerCocycle_kmsTrace` | Algebraic KMS trace over `ℤ`-flow, modular invariance, traciality on fixed points, and inner-cocycle stability; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveAlgebraicConnesCocycle` | `IntMat2`, `intMat2_noncomm`, `mat2Trace_mul_comm`, `mat2ModularFlow`, `mat2ModularFlow_nontrivial`, `mat2KMSTrace`, `mat2KMSTrace_nontracial`, `mat2TomitaJ`, `mat2TomitaJ_commutesWithStar`, `mat2TomitaJ_reflects`, `mat2InnerCocycle`, `mat2InnerCocycle_nontrivial`, `mat2InnerCocycle_reverses_flow`, `conjInnerFlow_nontrivial` | Noncommuting `2×2` integer witnesses for order-2 modular flow, nontracial KMS trace, Tomita reflection, central cocycle, and infinite-order shear conjugation; `[propext, Quot.sound]` |

### 4.2 M2 — First-Quantized Surprisal, Erlangen Galois Lifting, Equivariant Hodge, and Beltrami/Dilaton Calculus

| Status | Tag | Owner | Proved Declarations | Constructive Scope & Kernel Axioms |
|---|---|---|---|---|
| Proved | `[kernel_verified]` | `ErlangenRosettaIntertwining` | `surprisalGen`, `surprisalGenR`, `surprisalGen_one`, `surprisalGen_mul`, `surprisalGen_inv`, `surprisalGenR_eq_conjugate_surprisalGen`, `surprisalGen_rnUnit`, `derivation_adK_surprisalGen_apply`, `commutatorDerivation_inner_surprisalGen`, `derivation_commutes_adK_iff_central`, `surprisalGen_stationarity_iff_central`, `derivation_preserves_isRingCasimir`, `semidirectBracket_surprisal` | First-quantized surprisal generator, multiplicative logarithmic cocycle laws, commutator intertwining, and central stationarity equivalence; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ErlangenRosettaIntertwining` | `adKCentralizer`, `adKCentralizerSubring`, `fixingSubgroup_stabilizes_adKCentralizer`, `unitConjMulSemiringAction`, `unitConj_mem_fixingSubgroup_iff_adK`, `unitConj_galois_adK`, `isRingCasimir_iff_adK_zero`, `erlangenTwoZero_surprisal_jordan_lie`, `semidirectMulSemiringAction`, `semidirectConjDerivation`, `surprisalGen_semidirectConjDerivation`, `derivationStabilizer`, `derivationStabilizer_galois`, `transportErlangen20Datum`, `transportOperatorIntertwiner`, `transport_fixingSubgroup_eq` | Galois connection between centralizers, unit conjugation, semidirect actions, derivation stabilizers, and intertwiner transport; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ErlangenRosettaIntertwining` | `addHom_commutes_laplacian`, `addHom_preserves_isHarmonic`, `addHom_preserves_exact_coexact`, `mulAction_commutes_laplacian`, `innerDerivationOf_commutes_laplacian_of_harmonic`, `hodgePacket_end_commutes_Δ`, `hodgePacket_equiv_commutes_Δ`, `conjugateHodgePacket`, `hodgePacket_groupAction_commutes_Δ`, `decompositionPacket_commutes_of_stabilizes`, `decompositionPacket_commutes_Pharm_of_Pex_Pcoex`, `cyclicTrace_comm_zero`, `cyclicTrace_adK_zero`, `surprisalGen_peirce_intertwine_of_comm` | Equivariant Helmholtz–Hodge Laplacian commutation, decomposition projector commutation, cyclic trace vanishing on commutators, and Peirce chiral intertwining; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ErlangenRosettaIntertwining` | `CommDeriv3`, `grad3`, `div3`, `curl3`, `curl3_grad3_zero`, `div3_curl3_zero`, `nc_bianchi_faraday`, `nc_helmholtz_weitzenboeck`, `beltramiShearVec_div_zero`, `beltramiShearVec_beltrami`, `beltramiShearVec_helicity`, `beltramiShearVec_reeb_equations`, `contactVolume_scale_weight`, `Mat2Op`, `trace_dilatonPart_symPart`, `parabolicTrace_dilatonPart3_symPart3`, `parabolicTrace_skew_zero`, `mat2Op_noncomm`, `parabolicOp_noncomm`, `endFin2_noncomm`, `endFin3_noncomm` | Choice-free `Fin 3` Beltrami/Reeb equations (under `s^2 = 1`), noncommutative Weitzenböck identity, `2×2` and `3×3` dilaton-symmetric trace factorizations, and noncommuting integer operator witnesses; `[propext, Quot.sound]` |

### 4.3 M2b — Operatorial Killing Lie Subalgebra and Automorphism Erlangen Closure

| Status | Tag | Owner | Proved Declarations | Constructive Scope & Kernel Axioms |
|---|---|---|---|---|
| Proved | `[kernel_verified]` | `OperatorialKillingErlangenClosure` | `IsNCOperatorialKillingField`, `ncOperatorialKillingLieSubalgebra`, `mem_ncOperatorialKillingLieSubalgebra_iff`, `InductiveLieClosure`, `constructiveLieClosure`, `nc_constructiveLieClosure_subset_operatorialKilling`, `nc_lieClosure_subset_operatorialKilling`, `IsOperatorialKillingField`, `commDerivationToNonAssoc`, `commDerivationToNonAssoc_lie`, `isOperatorialKillingField_iff_nc` | Noncommutative `[Ring A]` operatorial Killing Lie subalgebra, inductive Lie closure containment, and commutative `Derivation` bridge; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `OperatorialKillingErlangenClosure` | `innerEnd`, `innerDerivationEnd`, `lie_innerDerivationEnd`, `lie_derivation_innerDerivationEnd`, `innerDerivationEnd_mem_ncOperatorialKilling_iff`, `trMetricOfState`, `innerDerivationEnd_mem_ncOperatorialKilling_of_cyclic` | Inner modular derivations as Killing derivations via cyclic state metrics; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `OperatorialKillingErlangenClosure` | `autStateAction`, `autMetricAction`, `stateMetricAutomorphismSubgroup`, `mem_stateMetricAutomorphismSubgroup_iff`, `InductiveSubgroupClosure`, `constructiveSubgroupClosure`, `aut_erlangen_closure_of_killing_flows`, `aut_erlangen_closure_of_add_flows`, `stateMetric_and_fixingSubgroup_iff`, `aut_erlangen_closure_le_fixingSubgroup`, `conjAlgEquivOfUnit`, `conjDerivation`, `conjDerivation_mem_ncOperatorialKilling`, `erlangen20KillingDatum` | State-metric automorphism stabilizer subgroup, inductive Erlangen flow closure over arbitrary `[Group T]` / `[AddCommGroup T]`, Galois wiring, and Killing datum; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `OperatorialKillingErlangenClosure` | `Mat2.tr`, `Mat2.tr_mul_comm`, `Mat2.trMetric`, `mat2E01_mul_mat2E10_ne`, `mat2K_innerDerivationEnd_mem_killing`, `mat2_lie_innerDerivationEnd_ne_zero`, `mat2FlipU_conj_mem_stateMetric`, `mat2FlipU_conj_mul_mat2ShearW_conj_ne` | Concrete noncommuting `2×2` witness for nonzero Killing brackets, nontrivial metric-preserving automorphisms, and noncommuting conjugations; `[propext, Quot.sound]` |

### 4.4 M3 — Constructive Crossed Product, Symplectization, and Scale Decomposition

| Status | Tag | Owner | Proved Declarations | Constructive Scope & Kernel Axioms |
|---|---|---|---|---|
| Proved | `[kernel_verified]` | `ConstructiveSymplectizationCrossedProduct` | `ofStarRingEquiv`, `BoundedSeq`, `SkewLaurentCrossedProduct`, `embedAlg`, `embedAlg_one`, `embedAlgRingHom`, `embedAlg_injective`, `embedUnitary`, `embedUnitary_unitary`, `conditionalExpectation`, `conditionalExpectation_unitary_conj`, `connesCocycleIso`, `connesCocycleIso_embedAlg`, `connesCocycleIso_embedUnitary`, `connesCocycleIso_chain`, `dualScale`, `dualScale_star_twist`, `dualScaleStarEquiv` | Choice-free `ℤ`-crossed product (`BoundedSeq` quotient), covariance, conditional expectation, Connes cocycle `*-isomorphism`, and dual scale automorphisms (`RingEquiv` unconditionally, `≃⋆+*` under unitary `(c : K) * star (c : K) = 1`); `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveSymplectizationCrossedProduct` | `scaleNormalizer`, `scaleChar`, `unitStabilizer`, `unitStabilizer_eq_ker_scaleChar`, `unitStabilizer_normal`, `stabilizer_eq_ker_scaleChar`, `scaleNormalizerConjEquiv`, `sympEval`, `sympEval_invariant_of_mem_scaleNormalizer`, `scaleFiberEquiv`, `unitStabilizer_le_fixingSubgroup`, `fixingSubgroup_eq_ker_scaleChar`, `fixingSubgroup_normal_of_faithful_scale`, `CosetQuotient`, `cosetQuotientGroup`, `cosetEquivOfSection`, `scaleDualAction`, `conditionalExpectation_scaleDualAction` | Constructive symplectization normalizer, `Kˣ`-valued scale character, normality of `unitStabilizer` and stabilizer subgroup `fixingSubgroup_normal_of_faithful_scale`, choice-free coset quotient fibration, and crossed-product dual scale action; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveSymplectizationCrossedProduct` | `algUnit`, `surprisalGen_algUnit_add`, `logScaleCocycle`, `logScaleCocycle_eq_zero_of_mem_unitStabilizer`, `surprisalGen_connesCocycle`, `kms_adK_surprisalGen_zero`, `scaledStateMetricSubgroup`, `scaledStateMetricChar`, `conjDerivation_mem_ncOperatorialKilling_of_scaled`, `mem_ker_scaledStateMetricChar_iff_stateMetricAutomorphism`, `parabolic_innerDerivationEnd_mem_ncOperatorialKilling`, `beltramiShearVec_contactVolume_unimodular`, `beltramiShearVec_contactVolume_preserved_of_sq_one` | Multiplicative-to-additive log-scale cocycle, Connes-cocycle surprisal identity, KMS inner-derivation annihilation, scaled state-metric character equivalence, and Beltrami contact volume preservation; `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `ConstructiveSymplectizationCrossedProduct` | `intMat2Crossed_noncomm`, `intMat2DualScaleNegOneStarEquiv`, `intMat2ConnesIso_nontrivial`, `intMat2KMSTraceCP_nontrivial_noncomm`, `mat2ShearW_mem_unitStabilizer`, `mat2FlipU_mem_scaleNormalizer`, `mat2FlipU_scaleChar_ne_one`, `mat2ScaleNormalizer_noncomm`, `parabolicK_innerDerivationEnd_mem_killing`, `parabolicCrossed_noncomm` | Noncommuting crossed-product, dual-scale, `scaleNormalizer`, and `3×3` parabolic witnesses; `[propext, Quot.sound]` |

### 4.5 Constructive Instantiations and Upstream Galois Connection

| Status | Tag | Owner | Proved Declarations | Constructive Scope & Kernel Axioms |
|---|---|---|---|---|
| Proved | `[kernel_verified]` | `NoncommutativeOperatorErlangenWeylJaynesInstantiations` | `koopmanErlangenSystem`, `mem_koopmanInvariantSubalgebra_iff`, `restrictErlangenSystem`, `gromovEquivariantAlgHom`, `gromovSemigroupProjection_projectState_invariant`, `autSubgroupErlangenSystem`, `stateMetricSubgroup_isStateInvariant`, `innerDeriv_isKilling_of_mem_stateCentralizer`, `listWeightedState`, `listWeightedFunctional_stabilized_by_all`, `innerDeriv_isKilling_listWeighted_of_forall`, `ConstructiveMat2`, `mat2Int_noncomm`, `mat2_innerDeriv_isKilling_trace`, `flowImageSubgroup`, `grothendieckForwardFlowLift_bijective_of_injective`, `grothendieckForwardFlowEquivOfRetraction`, `twoSheetRelativeChar`, `twoSheetRelativeChar_gaugeInvariant`, `twoSheetSwapAut`, `twoSheetRelativeFunctional_eq_zero_on_even`, `grothendieckLift_unique`, `grothendieckProdEquiv` | Constructive Koopman/Gromov Erlangen systems, state-centralizer Killing derivations, `ConstructiveMat2` trace witness, forward-flow Grothendieck lifts, and two-sheet relative character gauge invariance (`193/193` decls); `[propext, Quot.sound]` |
| Proved | `[kernel_verified]` | `OperatorErlangenGaloisConnection` | `fixingSubgroup`, `mem_fixingSubgroup_iff`, `subgroup_le_fixingSubgroup_iff`, `fixingSubgroup_antitone` | Constructive Galois connection for `MulSemiringAction` stabilizers (`7/7` `.olean` decls); `[propext, Quot.sound]` |

### 4.6 Precision Boundaries and Witness Mechanics

1. **Order-2 `O(2, ℤ)` Modular Flow vs. Infinite-Order `SL₂(ℤ)` Shear (`ConstructiveAlgebraicConnesCocycle`):** Because the quotient of orthogonal `2×2` integer matrices by `{±I}` has exponent 2 (`ρ^2 = -1`), `mat2ModularFlow` is a nontrivial order-2 flow (`mat2ModularFlow 1 X = mat2ModularFlow (-1) X`), and `mat2InnerCocycle.u k ∈ {1, -1}` is central (`u 1 = -1 ≠ 1`), so `perturbedFlow mat2InnerCocycle n X = mat2ModularFlow n X` identically. Infinite-order non-abelian behavior is witnessed separately via the `SL₂(ℤ)` shear `ρ_shear` in `conjInnerFlow_nontrivial`.
2. **`dualScale` Ring Automorphism vs. Unitary `dualScaleStarEquiv` (`ConstructiveSymplectizationCrossedProduct`):** `dualScale` is a `RingEquiv` for every `c : Kˣ`, satisfies `dualScale_star_twist` when `star c = c`, and promotes to `dualScaleStarEquiv` (`≃⋆+*`) under the unitary hypothesis `(c : K) * star (c : K) = 1` (witnessed by `intMat2DualScaleNegOneStarEquiv` for `c = -1`).
3. **`embedAlg` Unitality (`ConstructiveSymplectizationCrossedProduct`):** Because Mathlib star-ring homomorphisms supply `→⋆ₙ+*` (non-unital star-ring homomorphisms) and `≃⋆+*`, unitality and injectivity of `embedAlg` are proved explicitly via `embedAlg_one`, `embedAlgRingHom`, and `embedAlg_injective`.
4. **`connesCocycleIso` Orientation (`ConstructiveSymplectizationCrossedProduct`):** `connesCocycleIso` maps `u_n ↦ embedAlg (star (c.u n)) * u'_n` (and its inverse maps `u'_n ↦ embedAlg (c.u n) * u_n`), matching `perturbedFlow c t x = c.u t * σ t x * star (c.u t)`.
5. **Local Typeclass Discipline (`ConstructiveSymplectizationCrossedProduct`, `OperatorialKillingErlangenClosure`, `NoncommutativeOperatorErlangenWeylJaynesInstantiations`):** Local/private action and ring instances (`parabolicRing`, `autStateAction`, `autMetricAction`, `rangeCommGroup`, and private `Mat2 ℤ` bilinear actions) are scoped locally to prevent global typeclass diamonds.

---

## 5. Conditional & Choice-Dependent Existing-Owner Boundary

Existing repository owners and finite-dimensional `ℝ` / `MeasureTheory` / `Classical.choice` surfaces provide verified conditional or choice-dependent realizations that complement the choice-free M1–M3 core without being conflated with constructive proofs:

| Status | Tag | Owner Module | Verified Scope, Hypotheses, & Axiom Origin |
|---|---|---|---|
| Conditional | `[bucket_2_conditional]` | `ArnoldBeltramiContact` | `velocity_reeb_equations` and `momentumForm_flow_pullback` are conditional on `s^2 = 1`; `contactVolume_apply` and `scaledContactVolume_eq` hold over `ℝ` (`ContinuousAlternatingMap`, `Classical.choice`). |
| Conditional | `[bucket_2_conditional]` | `SmoothDiffeomorphismDensityOrbit` | `scale_eq_one_of_mem_measureOrbit` and `scale_mem_measureOrbit_iff` require `[IsFiniteMeasure μ]` and `μ ≠ 0`; `measureOrbitEquivQuotient` uses `MeasureTheory.Measure` and `MulAction.orbitEquivQuotientStabilizer` (`Classical.choice`). |
| Conditional | `[accepted_limited_scope]` | `ArnoldBeltramiFlow`, `ArnoldBeltramiVolume`, `ArnoldBeltramiCotangentTransport`, `ArnoldBeltramiVolumeCharacters`, `ArnoldInformationGeometry` | Concrete smooth shear on `Fin 3 → ℝ` (`s^2 = 1` for `curl_velocity` and `cotangentLift_physicalState`), periodic box `[0, 2π]^3` helicity, and `MeasureTheory.volume` preservation (`ℝ`, `Classical.choice`). |
| Conditional | `[accepted_limited_scope]` | `Analysis/LieFlowLogJacobianBridge.lean`, `Canonical/LieFlowLogJacobianBridge.lean`, `LieFlowDilatonSymFactorization` | Finite `Matrix (Fin n) (Fin n) ℝ` exponential flow log-Jacobian `t * trace A` factoring through `dilatonPart (symPart A)` (`n ≠ 0`) and scalar `logJacobianCocycle = -Real.log J` (`0 < J1, J2`); inherits `Classical.choice` from `ℝ`, `Real.log`, and `Matrix`. |
| Conditional | `[bucket_2_conditional]` | `ArnoldSDiffFlowErlangenClosure` (`3,549` lines, §§1–17 + `ObservablePullbackErlangen`) | Synthesizes `SDiff`, `diffScaleSubgroup`, `chiDil`, `rayNormalizer`, `sdiffLieSubalgebra`, `killingLieSubalgebra`, `SouriauCoadjointOrbitBridge` KKS pullback (`s^2 = 1` for contact chain), and `smoothDiffeomorphismObservableErlangenSystem`; inherits `Classical.choice` in `ℝ`/`MeasureTheory`/`fderiv`/`QuotientGroup` specializations while §§11–13 generic cores (`genericRayNormalizer`, `genericForwardFlowSubmonoid`, `genericFlowRangeSet`) are choice-free. |
| Conditional | `[accepted_limited_scope]` | `SouriauCoadjointOrbitBridge` | Abstract `[LieAlgebra R L]` / `Module.Dual R L` KKS closure (`kks_coadjoint_jacobi_closure` choice-free `[propext]`) and `souriauOnsagerSystem_reciprocity` (`Classical.choice`); disconnected from infinite-dimensional `SDiff(M)`. |
| Conditional | `[accepted_limited_scope]` | `KleinErlangenProgramGroupsAndProjectiveTransfer` | Fn. 8 finite subgroup theorems (`111–180`) are choice-free, whereas `dualityParityHom` (`257–267`) and `klein_sec2_stabilizer_adjoining_equiv` (`844–884`) use `classical` / `Classical.choose`. |
| Conditional | `[accepted_limited_scope]` | `NoncommutativeOperatorErlangenGrothendieckBridge` | `235/239` kernel declarations (`52/56` exported) are choice-free (`[propext, Quot.sound]`); `4` declarations (`erlangenGaloisConnection`, `erlangenClosure_generated_flows_le`, `aut_erlangen_closure_of_killing_flows`, `lieSpan_le_operatorialKilling`) pull `Classical.choice` via Mathlib `OrderDual`, `Subgroup.closure_le`, and `LieSubalgebra.lieSpan_le` (eliminated in M2b `OperatorialKillingErlangenClosure`). |
| Conditional | `[accepted_limited_scope]` | `HodgeHelmholtzKreinDecomposition`, `NoncommutativeHelmholtzWeitzenboeck`, `OperatorErlangenFixedPoints` | `HodgeHelmholtzKreinDecomposition` has `56/58` choice-free decls (`2` `InnerProductSpace ℝ` norm-sq lemmas use `Classical.choice`); `NoncommutativeHelmholtzWeitzenboeck` has `36/40` choice-free decls (`4` use `fin_cases`); `OperatorErlangenFixedPoints` has `15/16` choice-free decls (`orbit_quotient_stabilizer_equiv` uses `MulAction.orbitEquivQuotientStabilizer`). |
| Conditional | `[bucket_2_conditional]` | `ConstructiveSymplectizationCrossedProduct.dualScaleStarEquiv` | Constructive (`0 Classical.choice`), conditional on the explicit unitary hypothesis `(c : K) * star (c : K) = 1` (and `star c = c` in `dualScale_star_twist`). |

---

## 6. Open Closure Debt & Countermodels

Per `QMS-SOP-ALC-001 §3.5` and `skills/epistemic-compilation/SKILL.md`, all analytic, topological, infinite-dimensional, or PDE claims exceeding verified repository owners are downgraded to explicit open debt or refuted via kernel-checked countermodels:

| Status | Tag | Claim / Target Exceeding Current Owners | Exact Obstruction / Countermodel Witness |
|---|---|---|---|
| Open | `[bucket_3_open_debt]` | Continuous `ℝ`/`ℂ` 1-parameter unitary groups `exp(i t H)` on complex Hilbert spaces and Stone's theorem | Requires `Classical.choice`-dependent `ℂ`, spectral measures, and unbounded self-adjoint operator functional calculus (`AlgebraicModularFlow T A` covers discrete/algebraic `[AddCommGroup T]` automorphisms only). |
| Open | `[bucket_3_open_debt]` | Operator-valued `Real.log` / unbounded modular Hamiltonian `Δ = exp(-K)` on Type III von Neumann / C* completions | Mathlib `Real.log` uses `Classical.choice`; infinite-dimensional GNS/C*/W* norm and weak-operator completions are absent (`SkewLaurentCrossedProduct` formalizes the algebraic `ℤ`-crossed product over arbitrary `[StarRing A]`). |
| Open | `[bucket_3_open_debt]` | Infinite-dimensional tame Fréchet / ILH Lie-group or Lie-groupoid manifold on `Diff(M)` / `SDiff(M)` and `MeasureTheory` pushforward smoothness | Disclaimed in `SmoothDiffeomorphismDensityOrbit.lean:16-17` and `ArnoldSDiffFlowErlangenClosure.lean:54-55`; `smoothDiffeomorphismSubgroup E` is a subgroup of `E ≃ₜ E` without Fréchet manifold topology. |
| Open | `[bucket_3_open_debt]` | Moser density transitivity (`𝒪_{Diff}(μ) ≃ Dens_+(M)`) | Disclaimed in `SmoothDiffeomorphismDensityOrbit.lean:16, 80-81`; `measureOrbitEquivQuotient` identifies only `MulAction.orbit`. |
| Open | `[bucket_3_open_debt]` | Global 3D incompressible Euler / Navier–Stokes PDE existence, Euler–Arnold geodesic completeness, and Chow–Rashevskii controllability | Disclaimed in `ArnoldBeltramiContact.lean:24-26` and `ArnoldSDiffFlowErlangenClosure.lean:54-55`; `ArnoldBeltramiFlow` / `beltramiShearVec` cover explicit shear families only. |
| Open | `[bucket_3_open_debt]` | Smooth infinite-dimensional coadjoint orbit symplectic manifold on `SDiff(M)*` and global `L^2` Hodge spectral decomposition | Disclaimed in `ArnoldBeltramiFlow.lean:21-22`; `SouriauCoadjointOrbitBridge` models abstract finite/algebraic `[LieAlgebra R L]` duals. |
| Countermodel | `[countermodel_found]` | Klein 1893 Footnote 8: infinite multiplication-closed subsets need not form subgroups | `KleinErlangenProgramGroupsAndProjectiveTransfer.posShiftSet` (`klein_fn8_infinite_perm_countermodel`) in `Equiv.Perm ℤ`, and `ArnoldSDiffFlowErlangenClosure` `forwardFlowSubmonoid` / `strictForwardFlowSet` (`arnold_fn8_forward_flow_countermodel`) witness forward-semigroup irreversibility inside infinite groups (`SDiff`). |
| Countermodel | `[countermodel_found]` | Period-2 central cocycle perturbation vs. genuine non-abelian infinite-order shear conjugation | In `ConstructiveAlgebraicConnesCocycle`, `mat2InnerCocycle` satisfies `perturbedFlow mat2InnerCocycle n X = mat2ModularFlow n X` because `O(2,ℤ)/{±I} ≅ V₄` and `u k ∈ {±1}` is central, whereas `conjInnerFlow_nontrivial` witnesses non-abelian infinite-order shear conjugation via `ρ_shear ∈ SL₂(ℤ)`. |

---

## 7. Causal Dependency Poset & Verification Ledger

### 7.1 Typed Causal Poset (Solid Edges = Verified Lean Import Dependencies)

```mermaid
flowchart TD
  subgraph Constructive_Core ["Constructive Core (0 Classical.choice, 0 sorry, 0 custom axioms)"]
    OEGC["OperatorErlangenGaloisConnection\n(7/7 decls choice-free)"]
    E20["Erlangen20OperatorGeometryDatum\n& ErlangenTwoZeroOperatorRing"]
    NRN["NoncommutativeRadonNikodymDLog\n& DualExponentialCommutatorBridge"]
    SDA["SemidirectAutomorphismGroup\n& CommutantSemidirectProduct"]
    HGC["HodgeGeometricCalculus\n& NonAssocDerivation"]
    SMP["SouriauMetriplecticParabolicPoset"]

    M1["M1: ConstructiveAlgebraicConnesCocycle\n(324 decls, 0 choice)"]
    M2["M2: ErlangenRosettaIntertwining\n(354 decls, 0 choice)"]
    M2b["M2b: OperatorialKillingErlangenClosure\n(260 decls, 0 choice)"]
    M3["M3: ConstructiveSymplectizationCrossedProduct\n(551 decls, 0 choice)"]

    M1 --> M3
    OEGC --> M2
    E20 --> M2
    NRN --> M2
    SDA --> M2
    HGC --> M2
    SMP --> M2
    M2 --> M3

    OEGC --> M2b
    E20 --> M2b
    NRN --> M2b
    SDA --> M2b
    HGC --> M2b
    M2b --> M3

    NCOGB["NoncommutativeOperatorErlangenGrothendieckBridge\n(235/239 choice-free; 4 Mathlib choice hits)"]
    INST["NoncommutativeOperatorErlangenWeylJaynesInstantiations\n(193/193 decls choice-free)"]
    NCOGB --> INST
  end

  subgraph Choice_Analytic_Boundary ["Existing Choice-Dependent Owners (ℝ / MeasureTheory / Classical.choice)"]
    SDDO["SmoothDiffeomorphismDensityOrbit"]
    ABC["ArnoldBeltramiContact / Flow / Volume /\nCotangentTransport / VolumeCharacters / InfoGeom"]
    LFJ["Analysis & Canonical LieFlowLogJacobianBridge\n+ LieFlowDilatonSymFactorization"]
    ASD["ArnoldSDiffFlowErlangenClosure (§§1-17)"]
    SCB["SouriauCoadjointOrbitBridge"]
    SDDO --> ASD
    ABC --> ASD
    LFJ --> ASD
    SCB --> ASD
    OEGC --> ASD
  end

  subgraph Open_Debt ["Bucket 3 Open Debt"]
    ANALYTIC["Continuous exp(i t H), Stone's Theorem,\nType III Tomita-Takesaki, Diff(M) Fréchet Manifold,\nMoser Transitivity, Global 3D Euler/NS PDE"]
  end
```

### 7.2 Verification Ledger

| Check / Command | Scope | Outcome |
|---|---|---|
| `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle InfoGeometry.Erlangen.ErlangenRosettaIntertwining InfoGeometry.OperatorAlgebra.OperatorialKillingErlangenClosure InfoGeometry.Modular.ConstructiveSymplectizationCrossedProduct` | Canonical locked Lake build for M1, M2, M2b, M3 | **PASS** (exit `0`, `Build completed successfully (8971 jobs).`) |
| `python3 tools/infra/axiom_index.py` / `scan_olean_batch` (M1, M2, M2b, M3, `Instantiations`) | All `1,682` compiled `.olean` declarations | **PASS** (`1,682 / 1,682` declarations: `0 Classical.choice`, `0 sorryAx`, `0 custom axioms`, `0 Lean.ofReduceBool`) |
| `python3 tools/quality/proof_proxy_staged_gate.py --strict <M1/M2/M2b/M3 .lean>` | Strict staged-gate AST/text scan across M1, M2, M2b, M3 | **PASS** (exit `0`, `proof_proxy_staged_gate: ok` on all 4 files after M2b unstaging) |
| `e2e_suite/run_e2e.py --tier all` & `tier4_epistemic_acceptance.py --skip-git-check --json` | Full E2E Tiers 1–4 & epistemic provenance (`264` Proved-cited identifiers) | Tiers 1–3 & Tier 4 epistemic/imports/probe checks **PASS** (`0` phantoms, `0` owner mismatches, `0` false-constructive violations); `T4:repo:git_status_baseline` flags only unrelated concurrent `docs/KHESIN_*`/`SOURIAU_*` files outside M4 ownership |

