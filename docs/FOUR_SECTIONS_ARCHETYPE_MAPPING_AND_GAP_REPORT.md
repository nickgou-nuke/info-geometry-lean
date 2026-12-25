# Four-Sections Pure-Mathematics Archetype Extraction, Codebase Mapping, Epistemic Boundary, and Gap Inventory

**Repository:** `/home/goutev/repos/info-geometry-lean`  
**Checkout & Toolchain Timeline Observed:**
- Initial codebase mapping, specification, and M4 (`DirectedDomainColimitProjections.lean`) were verified on `main` (`73513a3e99bd421f234506da4eb17d75121ac39b`, `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`).
- At `2026-12-23 12:05:12 +0200` (`10:05:12 UTC`), the host checkout externally switched to `feat/v4.36.0-erlangen-modular` (`802ec83eb2`, `leanprover/lean4:v4.36.0`).
- M2 (`OzakiMatrixRadixAFEmbedding.lean`), M3 (`BostConnesGroupRingInductiveLimit.lean`), and M5 (`FiniteInformationStageColimit.lean`, which imports and rebuilt M4) compiled and passed `run_locked_lean.py`, `run_locked_lake_build.py --wait-for-build-lock`, `axiom_check.py` (`OK`), and `opengauss_screener.py` (`0` traps) on `802ec83eb2` (`v4.36.0`).  
**Milestone:** M1 (`docs/FOUR_SECTIONS_ARCHETYPE_MAPPING_AND_GAP_REPORT.md`, post-build sync after M2–M5 completion)  
**Validation Status:** All preexisting repository owners and all four new Lean 4 modules (M2–M5) were verified directly on disk. M2–M5 passed locked compilation, `axiom_check.py` (`OK`), and `opengauss_screener.py` (`0` traps) on `802ec83eb2` (`v4.36.0`); `--wfail` fails solely on upstream/Mathlib `v4.36.0` `module`-system import notices rather than errors in M2–M5.

---

## 1. Epistemic Classification Standard (Bucket 1 / Bucket 2 vs. Bucket 3)

In accordance with repository policy (`AGENTS.md`, `docs/CATEGORICAL_INFRASTRUCTURE_MAP.md`, and `SPEC.md`), every mathematical claim extracted across the four framework sections is partitioned into three strict epistemic buckets:

| Bucket | Definition | Lean 4 Acceptance Standard |
|---|---|---|
| **Bucket 1 — Closed Unconditional Pure Mathematics** | Definitions, instances, algebraic/categorical structures, and theorems proved unconditionally from Lean 4 + Mathlib foundations. | Zero `sorry`/`admit`/`native_decide`/custom axioms; axiom closure restricted to `[propext, Classical.choice, Quot.sound]`; noncommutativity preserved when present. |
| **Bucket 2 — Conditional Pure Mathematics** | Theorems proved under explicit, non-vacuous algebraic or analytic hypotheses (e.g., `1 < β`, `IsBCKMSState`, `IsGroupRingHeckeKMS`, compatible stage retractions `retract n ∘ₗ iota n = id`, positive weights, fiber-sum conservation). | Hypotheses must be genuinely instantiated by at least one nontrivial constructive witness (preventing vacuous wrappers) and must not quietly project away the target statement. |
| **Bucket 3 — Physical / Ontological Metaphors & Unproved Open Horizons** | Physical, cosmological, consciousness, GPU/hardware-throughput, or "it-from-bit" narratives, together with unproved infinite-dimensional or analytic open problems (e.g., unconditional Riemann Hypothesis, full universal $C^*$-norm KMS uniqueness on $0 < \beta < 1$). | **Explicitly excluded** from Lean theorem claims; never mislabeled as proved mathematics. Documented solely as non-formalized boundaries below. |

---

## 2. Executive Summary Across All Four Sections

| Section | Core Pure-Math Content | Preexisting Coverage | Missing Pieces Identified | New Lean 4 Target Module | Status |
|---|---|---|---|---|---|
| **1. AF Matrix Colimits & Ozaki-I/II** | Sequential injective matrix colimits $M_{d_n} \hookrightarrow M_{d_{n+1}}$, $C^*$-completion, Ozaki-I radix slicing $A = \sum_{k=0}^{s-1} 2^{-kB} A^{(k)}$, Ozaki-II CRT matrix splitting & Garner recovery | Strong UHF/Clifford colimit infrastructure (`UHFAlg`, `UHFCStar`, `ClInfOpCompletion`) and vector-level Ozaki-I + CRT matrix isomorphism (`crtMatrixEquiv`) | Matrix-level `evalRadixMatrix`, matrix bilinear expansion, matrix truncation bound, precision refinement $s \hookrightarrow s+1$, and coupling of Ozaki-I/II with injective AF block-doubling stage embeddings | M2: `lean/InfoGeometry/Canonical/OzakiMatrixRadixAFEmbedding.lean` | Implemented & verified on `802ec83eb2` (`v4.36.0`) |
| **2. Bost–Connes Group-Ring Colimit, KMS & Galois** | $\varinjlim_{n \in \mathbb{N}^\times} \mathbb{C}[\mathbb{Z}/n\mathbb{Z}] \simeq+* \mathbb{C}[\mathbb{Q}/\mathbb{Z}]$, KMS phase transitions ($\beta > 1$, $\beta = 1$, $\beta \le 1$), $\operatorname{Gal}(\mathbb{Q}^{\mathrm{ab}}/\mathbb{Q}) \cong \widehat{\mathbb{Z}}^\times$ | Analytic Euler product, `ProfiniteUnits`, `bcKMSPhaseState` on `(a, m)`, `IsBCKMSState` prime collapse, `DivisibilityIndex` + 6 fixed primorial Galois equivalences | Directed system of `AddMonoidAlgebra ℂ (ZMod m)` over `m ∣ n`, isomorphism with `ℂ[ℚ/ℤ]`, `ProfiniteUnits` action on `ℚ/ℤ` & arbitrary-conductor `galEquivZMod n`, and group-ring `IsGroupRingHeckeKMS` phase bridge | M3: `lean/InfoGeometry/Arithmetic/BostConnesGroupRingInductiveLimit.lean` | Implemented & verified on `802ec83eb2` (`v4.36.0`) |
| **3. Directed Domain Posets, Colimit & Stage Projections** | Directed poset $(I, \le)$ of finite domains $X_i$, filtered colimit $\varinjlim X_i$, universal projections $\Pi_k : \varinjlim X_m \to X_k$, nested idempotents $E_k$, stabilization | Categorical `colimit`/`limit` bridges (`DirectInductiveSystem`, `InductiveCocone`), topological colimit/limit, and finite-stage `BidirectionalRetractionSectionTower` | Global linear projections $\Pi_k : \varinjlim X_m \to X_k$, $\Pi_k \circ \kappa_k = \mathrm{id}$, $r_{jk} \circ \Pi_j = \Pi_k$, idempotent nested algebra $E_j E_k = E_{\min(j,k)}$, stabilization, and general directed-poset set-domain union equivalence | M4: `lean/InfoGeometry/Canonical/DirectedDomainColimitProjections.lean` | Implemented on `main` (`73513a3e99`, `v4.34.1`); rebuilt via M5 on `802ec83eb2` (`v4.36.0`) |
| **4. Finite-Information Quantity Stages & Filtered Colimit** | Single-stage exponential families & Fisher-Rao geometry, directed tower $(X_k, \imath_k : X_k \hookrightarrow X_{k+1})$, filtered colimit with lifted Fisher pairing, contraction & stabilization under $\Pi_k$ | Single-stage `FiniteScalarLogLaplace`, `FiniteFisherRaoSquareRoot`, single/two-step `CsiszarAlphaDivergenceAndChentsovMonotonicity`, `FinSampleSpace` Markov category | Directed tower of positive-weight information stages with injective `pushTangent`, colimit `InfoTangentColimit` & `colimitFisherPair`, projection Fisher contraction/stabilization via M4, and `StrictProbability` refinement tower with injective `scorePullback` | M5: `lean/InfoGeometry/Canonical/FiniteInformationStageColimit.lean` | Implemented & verified on `802ec83eb2` (`v4.36.0`) |

---

## 3. Section-by-Section Archetype Extraction, Codebase Mapping & Gap Inventory

### Section 1: Filtered Inductive Colimits of Finite-Dimensional Matrix Algebras (AF Algebras) and Ozaki-I/II Radix-Slice Representations

#### 3.1.1 Extracted Pure-Mathematics Archetypes & Bucket Classification
- **Archetype 1.1 — AF / UHF Matrix Inductive Colimits & $C^*$-Completion (Bucket 1):**  
  Directed systems of finite-dimensional matrix algebras $M_{d_n}(\mathbb{C})$ (such as $M_{2^n}(\mathbb{C})$) with injective unital $\star$-homomorphisms $\iota_n : M_{2^n} \hookrightarrow M_{2^{n+1}}$ ($A \mapsto \mathrm{diag}(A, A)$), inductive colimit algebra $\varinjlim M_{2^n}$, strict preservation of noncommutativity ($AB \neq BA$), $L^2$-operator norm isometry $\|\iota_n(A)\| = \|A\|$, and Cauchy/$C^*$-completion.
- **Archetype 1.2 — Ozaki Scheme I Finite-Precision Radix-Slice Matrix Representation & Truncation (Bucket 1 / Bucket 2):**  
  Representation of real matrices via integer radix slices $A = \sum_{k=0}^{s-1} 2^{-kB} A^{(k)}$ with $A^{(k)} \in M_{m,n}(\mathbb{Z})$, linearity in slice tuples, exact noncommutative matrix-product bilinear expansion
  $$A C = \sum_{p=0}^{s-1} \sum_{q=0}^{t-1} 2^{-(p+q)B} (A^{(p)} C^{(q)}),$$
  per-slice accumulator bit-width safety ($2b + r \le p_{\mathrm{acc}}$ for inner dimension $k \le 2^r$ and bounded entries $|A^{(p)}_{il}|, |C^{(q)}_{lj}| \le 2^b$, Bucket 2 under explicit entry/dimension hypotheses), and the upper-triangle tail truncation bound ($p + q \ge s$) of $s^2 k M^2 2^{-sB}$.
- **Archetype 1.3 — Ozaki Scheme II CRT Matrix-Ring Splitting & Garner Exact Recovery (Bucket 1 / Bucket 2):**  
  For pairwise coprime moduli $m, k$, the matrix Chinese Remainder ring isomorphism $M_n(\mathbb{Z}/mk\mathbb{Z}) \simeq+* M_n(\mathbb{Z}/m\mathbb{Z}) \times M_n(\mathbb{Z}/k\mathbb{Z})$ preserving noncommutative matrix multiplication, and constructive mixed-radix Garner recovery of exact integer matrix product entries $(AB)_{ij}$ when $2|(AB)_{ij}| < \prod m_r$.
- **Archetype 1.4 — Coupling Radix-Slice / CRT Representations with Injective Stage Embeddings (Bucket 1):**  
  Exact commutation of `evalRadixMatrix` and `crtMatrixEquiv` with injective precision-refinement ($s \hookrightarrow s+1$ via zero-padding) and AF block-doubling ($M_{2^n} \hookrightarrow M_{2^{n+1}}$) stage embeddings into the inductive colimit.
- **Bucket 3 Exclusions (Non-Formalized):**  
  Hardware GPU/tensor-core ISA semantics (NVIDIA Hopper/Blackwell INT8 IMMA / FP64 emulation, `__uint128_t` register scheduling, memory bandwidth/throughput), IEEE-754 hardware rounding exceptions in CUDA kernels, and physical renormalization-group interpretations of AF matrix towers.

#### 3.1.2 Preexisting Repository Mapping (`lean/InfoGeometry/`)
Every path and declaration below was verified directly in the repository source files:

1. **AF / UHF / Clifford Inductive Matrix Colimits & Completions (Already Formalized):**
   - `lean/InfoGeometry/Algebra/UHFColimitCStarCompletion.lean` (`namespace InfoGeometry.Algebra.UHFColimitCStarCompletion`):
     - `finSumTwoPow`, `UHFStage`, `uhfStep`, `uhfStepHom`, `uhfStep_injective`, `uhfStep_isometry`, `uhfStepIter`, `UHFRel`, `uhfSetoid`, `UHFAlg`, `toUHF`, `toUHF_uhfStep`, `instRingUHFAlg`, `instStarRingUHFAlg`, `instNormedRingUHFAlg`, `instCStarRingUHFAlg`, `uhf_norm_one`, `uhf_noncomm`, `UHFCStar`, `toUHFCStar`, `instNormedRingUHFCStar`, `instCompleteSpaceUHFCStar`.
   - `lean/InfoGeometry/Canonical/CuntzMatrixAlgebraicStarColimit.lean` (`namespace InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit`):
     - `rawMap`, `rawDirectedSystem`, `Carrier`, `carrierAlgebraViaModule`, `carrierStarRing`, `stageInjection`, `stageInjection_transition`.
   - `lean/InfoGeometry/Algebra/NoncommutativeCliffordColimitMassGapSynthesis.lean` (`namespace InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis`):
     - `ClTower`, `bottEmbed`, `diagEmbed`, `diagEmbedAlgHom`, `bottEmbedNonUnitalAlgHom`, `bottEmbedIter`, `ClInfRel`, `clInfSetoid`, `ClInf`, `toClInf`, `clInfSuperTrace`, `massGapOp`, `lindbladDissipator`.
   - `lean/InfoGeometry/Algebra/NoncommutativeColimitCStarCompletionAndOperatorSemigroup.lean` (`namespace InfoGeometry.Algebra.NoncommutativeColimitCStarCompletionAndOperatorSemigroup`):
     - `opSumNorm`, `ClInfOp`, `toClInfOp`, `ClInfOpCompletion`, `clInfOp_completion_nonunital_normed_ring`, `completionOpStar_isometry_and_involutive`, `clInfSuperTrace_global_lipschitz`, `tendsto_one_add_inv_smul_pow_exp`, `operator_lindblad_semigroup_convergence`, `operator_lindblad_coercive_decay`.
   - `lean/InfoGeometry/Canonical/TensorTowerColimit.lean` (root namespace):
     - `towerMap`, `towerMap_directedSystem`, `towerMap_injective`, `towerOf_injective`, `towerOf_zero_exact`, `towerLift_towerOf`, `psi_comp_iota_seq`, `IsTopologicallyProtected`, `protected_states_survive_colimit`.
   - `lean/InfoGeometry/Algebra/DirectLimitSuperClosureLemmas.lean` (`namespace InfoGeometry.Algebra.DirectLimitSuperClosureLemmas`):
     - `bondMap`, `bondMap_injective`, `bondDirectedSystem`, `DirectLimitSuperClosure`, `directLimitOf`, `directLimitOf_injective`, `CompatibleCone`, `directLimitLift`, `directLimitEndomorphism`.
   - `lean/InfoGeometry/Canonical/AFRecursiveLimitBridge.lean` (`namespace InfoGeometry.Canonical.AFRecursiveLimitBridge`):
     - `AFRecursiveLimitPacket`, `AFRecursiveLimitPacket.readback_idempotent`, `AFRecursiveLimitPacket.readback_squareZero`, `AFRecursiveLimitData`.

2. **Ozaki Scheme I & II Finite-Precision Arithmetic & CRT Matrices (Already Formalized):**
   - `lean/InfoGeometry/Canonical/OzakiISliceExactness.lean` (`namespace InfoGeometry.Canonical.OzakiISliceExactness`):
     - `ozaki1_dot_product_bound`, `ozaki1_int8_sym127_no_overflow`, `ozaki1_int8_sym128_no_overflow`, `ozaki1_largeK_2048_no_overflow`, `ozaki1_bitwidth_exact_accumulation`, `ozaki1_fp32_k64_9bit_exact`, `ozaki1_int32_k2048_7bit_exact`, `ozaki1_int32_k65536_7bit_lt_two_pow_31`, `ozaki1_slice_dot_product_exact` (scalar vector dot products `Fin K → ℤ`), `ozaki1_triangular_pair_count`, `ozaki1_triangular_count_8`, `ozaki1_triangular_count_9`, `ozaki1_triangular_truncation_error`, `gb10Moduli16`, `gb10Moduli16_exact_largeK_recovery`, `ozaki2_fewer_gemms_than_ozaki1`.
   - `lean/InfoGeometry/Canonical/OzakiBinary64DyadicBridge.lean` (`namespace InfoGeometry.Canonical.OzakiBinary64DyadicBridge`):
     - `FiniteBinary64`, `FiniteBinary64.fractionField`, `FiniteBinary64.exponentField`, `FiniteBinary64.significand`, `FiniteBinary64.scaleExponent`, `FiniteBinary64.toDyadic`, `FiniteBinary64.value_eq_dyadic`, `FiniteBinary64.significand_lt_two_pow_53`, `FiniteBinary64.toDyadic_mant_abs_lt_two_pow_53`.
   - `lean/InfoGeometry/Canonical/OzakiIICRTExactness.lean` (`namespace InfoGeometry.Canonical.OzakiIICRTExactness`):
     - `int8_dot_product_residue_congruent`, `mantissa53_dot_product_abs_le_two_pow_112`, `int32_dot_product_no_overflow`, `ozaki_ii_crt_exact_recovery`, `modEq_prod_of_forall_modEq`, `garnerReconstruct`, `symmetricCenter`, `ozaki_ii_garner_exact_recovery`, `ozaki_ii_garner_exact_recovery_of_residue_congruence`, `gb10Moduli15`, `gb10Moduli15_exact_fmd_recovery`.
   - `lean/InfoGeometry/Canonical/OzakiCRTDFTHeisenbergGaussBridge.lean` (`namespace InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge`):
     - `matrixProduct_noncomm_witness`, `crt_matrix_noncomm_witness`, `matrixProdEquiv`, `crtMatrixEquiv`, `crtMatrixEquiv_mul`, `crtIdempotentLeft`, `crtIdempotentRight`, `crtIdempotents_orthogonal`, `ozaki_matrix_entry_garner_recovery`.
   - `lean/InfoGeometry/Canonical/OzakiIIFP4FP6FP8CRTEmulation.lean` (`namespace InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation`):
     - `evalRadix` (1D integer list), `limbDotSum`, `radix_limb_dot_product_exact`, `dyadic_ozaki_ii_exact_real_dot_product`, `ozaki_ii_matrix_gemm_exact_recovery`, `int_matrix2_noncommutative`, `ozaki_ii_noncomm_matrix_gemm_witness`.
   - `lean/InfoGeometry/Canonical/OzakiFiniteArithmeticBounds.lean` (`namespace InfoGeometry.Canonical.OzakiFiniteArithmeticBounds`):
     - `unsignedDotBound`, `unsigned_dot_le_nine_bit_tile`, `signed_int8_dot_abs_le_int32`.

#### 3.1.3 Identified Gaps & New Formalization Target (M2)
- **Gaps in Preexisting Codebase:**
  1. `OzakiISliceExactness` treated only scalar vector dot products `Fin S → Fin K → ℤ`; there was no matrix-valued radix-slice evaluation `evalRadixMatrix` for $A = \sum_{k=0}^{s-1} 2^{-kB} A^{(k)} \in M_{m,n}(\mathbb{R})$, no noncommutative matrix-product bilinear expansion, and no matrix upper-triangle tail truncation bound.
  2. There was no injective precision-refinement embedding $s \hookrightarrow s+1$ (or $s \le t$) preserving `evalRadixMatrix`.
  3. `uhfStep` in `UHFColimitCStarCompletion` was hardcoded to `ℂ`; there was no polymorphic unital ring embedding `uhfStepMat (R : Type*)` over `ℤ`, `ℝ`, and `ZMod M`, and no theorem proving that `evalRadixMatrix` and `crtMatrixEquiv` commute with injective AF block-doubling stage embeddings into `DirectLimit` / `UHFAlg`.
- **Closing Module (M2 — `lean/InfoGeometry/Canonical/OzakiMatrixRadixAFEmbedding.lean`, implemented & verified on `802ec83eb2` / `v4.36.0`):**
  - Namespace: `InfoGeometry.Canonical.OzakiMatrixRadixAFEmbedding`
  - Verified declarations on disk:
    - Noncommutativity witnesses: `real_mat2_noncomm_witness`, `int_mat2_noncomm_witness`.
    - Matrix Ozaki-I algebra & bounds: `evalRadixMatrix`, `evalRadixMatrix_apply`, `evalRadixMatrix_zero`, `evalRadixMatrix_add`, `evalRadixMatrix_mul_expansion`, `evalRadixMatrixLowerMul`, `evalRadixMatrix_mul_slice_bitwidth_exact`, `evalRadixMatrix_triangular_truncation_bound`.
    - Injective precision refinement: `zeroExtendSlices`, `zeroExtendSlices_injective`, `evalRadixMatrix_zeroExtendSlices`, `zeroExtendSlicesLe`, `zeroExtendSlicesLe_injective`, `evalRadixMatrix_zeroExtendSlicesLe`.
    - Polymorphic AF block-doubling & colimit compatibility: `uhfStepMat`, `uhfStepMat_ℂ_eq_uhfStep`, `uhfStepMat_injective`, `uhfStepMat_preserves_noncomm`, `uhfStepMat_map`, `uhfStepMat_smul`, `uhfStepMat_commutes_evalRadixMatrix`, `UHFMatStage`, `castStageMat`, `uhfStepMatIter`, `uhfStepMatTransition`, `uhfStepMatTransition_injective`, `uhfStepMatTransition_succ`, `instDirectedSystemUHFMatStage`, `UHFMatDirectLimit`, `uhfMatOf`, `uhfMatOf_injective`, `uhfStepMatTransition_commutes_evalRadixMatrix`, `uhfRadixDirectLimit_compatibility`, `uhfRadixDirectLimit_zeroExtend_compatibility`, `uhfAlg_radix_compatibility`, `uhfMatDirectLimit_noncomm`.
    - CRT / AF coupling: `uhfStepZMod_crtMatrixEquiv_comm`, `uhfStepMat_garner_recovery`.

---

### Section 2: Bost–Connes Group-Ring Inductive Limits, KMS Equilibrium Phase Transitions, and Cyclotomic Galois Parameterization

#### 3.2.1 Extracted Pure-Mathematics Archetypes & Bucket Classification
- **Archetype 2.1 — Finite-Stage Group-Ring Inductive Limit $\varinjlim_{n \in \mathbb{N}^\times} \mathbb{C}[\mathbb{Z}/n\mathbb{Z}] \simeq+* \mathbb{C}[\mathbb{Q}/\mathbb{Z}]$ (Bucket 1):**  
  Divisibility-directed system on $\mathbb{N}^\times$ with injective group embeddings $\iota_{m,n} : \mathbb{Z}/m\mathbb{Z} \hookrightarrow \mathbb{Z}/n\mathbb{Z}$ ($[a]_m \mapsto [(n/m)a]_n$), injective induced ring homomorphisms $\mathbb{C}[\mathbb{Z}/m\mathbb{Z}] \hookrightarrow \mathbb{C}[\mathbb{Z}/n\mathbb{Z}]$, compatible embeddings $\mathbb{Z}/m\mathbb{Z} \hookrightarrow \mathbb{Q}/\mathbb{Z}$, and the explicit ring isomorphism $\varinjlim_{n \in \mathbb{N}^\times} \mathbb{C}[\mathbb{Z}/n\mathbb{Z}] \simeq+* \mathbb{C}[\mathbb{Q}/\mathbb{Z}]$.
- **Archetype 2.2 — Bost–Connes Hecke Semigroup & Covariance Relations (Bucket 1 / Bucket 2):**  
  Multiplicative isometries $\mu_n$ ($\mu_n^* \mu_n = 1$, $\mu_{mn} = \mu_m \mu_n$), range projections $P_n = \mu_n \mu_n^*$, and covariance averaging $\mu_n e(r) \mu_n^* = n^{-1}\sum_{k=0}^{n-1} e((r+k)/n)$ (Bucket 2 when packaged as an abstract `BostConnesHeckeSystem` with non-vacuous witnesses).
- **Archetype 2.3 — KMS Equilibrium Phase Stratification Across $\beta > 1$, $\beta = 1$, and $\beta \le 1$ (Bucket 1 / Bucket 2):**  
  - **Low-temperature regime ($\beta > 1$):** Absolute convergence of $\zeta(\beta) = \sum_{n \ge 1} n^{-\beta}$ and its Euler product, Hecke character averaging recurrence for $\mathrm{KMS}_\beta$ functionals on $\mathbb{C}[\mathbb{Q}/\mathbb{Z}]$, constructive extremal phase functionals $\varphi_{\beta,\chi}$ indexed by $\chi \in \widehat{\mathbb{Z}}^\times$, zero-temperature limit $\beta \to \infty$, and strict separation $\varphi_{\beta,\chi} \neq \varphi_{\beta,\psi}$ for $\chi \neq \psi$ (spontaneous symmetry breaking).
  - **Critical regime ($\beta = 1$):** Vanishing of primitive $p$-th root sums $\sum_{k=1}^{p-1} \varphi(e(k/p)) = p^{1-\beta} - 1 = 0$ for every $\mathrm{KMS}_1$ Hecke functional, uniqueness of Galois-invariant prime averages, and constructive realization by the symmetric state $\varphi_\infty(e(r)) = \mathbf{1}_{r \in \mathbb{Z}}$.
  - **High-temperature regime ($\beta \le 1$):** Divergence of $\sum_{n \ge 1} n^{-\beta}$ (ruling out normalizable $\beta > 1$ Gibbs-series weights).
- **Archetype 2.4 — $\operatorname{Gal}(\mathbb{Q}^{\mathrm{ab}}/\mathbb{Q}) \cong \widehat{\mathbb{Z}}^\times$ Parameterization & Cyclotomic Compatibility (Bucket 1 / Bucket 2):**  
  Profinite unit group $\widehat{\mathbb{Z}}^\times = \varprojlim (\mathbb{Z}/n\mathbb{Z})^\times$ acting by additive automorphisms on $\mathbb{Q}/\mathbb{Z}$ and ring automorphisms on $\mathbb{C}[\mathbb{Q}/\mathbb{Z}]$, intertwined with `IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ)` across all conductors $n \in \mathbb{N}^\times$ and equivariant on extremal $\mathrm{KMS}_\beta$ functionals.
- **Bucket 3 Exclusions (Non-Formalized):**  
  Full $C^*$-enveloping norm KMS uniqueness on $C^*(\mathbb{Q}/\mathbb{Z}) \rtimes \mathbb{N}^\times$ for $0 < \beta < 1$ (without restricting to algebraic/Galois-invariant Hecke KMS functionals), unconditional Riemann Hypothesis or zeta zero-location claims, and physical "prime gas", quantum-cosmological, or consciousness interpretations.

#### 3.2.2 Preexisting Repository Mapping (`lean/InfoGeometry/`)
1. **Profinite Units, KMS Phase States, & Euler-Product Classification (Already Formalized):**
   - `lean/InfoGeometry/Canonical/SouriauBostConnesTransition.lean` (`namespace InfoGeometry.Canonical.SouriauBostConnesTransition`):
     - `dirichletSeriesBC_hasSum`, `dirichletSeriesBC_sum_multiplicative`, `dirichletSeriesBC_euler_product`, `dirichletSeriesBC_finset_euler_product`, `dirichletSeriesBC_pos`, `bostConnes_liouville_commutes_modular_flow`, `bostConnes_thermal_anomaly_protection`, `bostConnes_witten_index_eq_reciprocal_zeta`.
   - `lean/InfoGeometry/Canonical/SouriauBostConnesKMSAndTraceIdeal.lean` (`namespace InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal`):
     - `ProfiniteUnits` (`component`, `compat`, `proj`, `negOne`, `negOne_ne_one`), `bcPhaseChar`, `norm_bcPhaseChar`, `bcPhaseChar_scale`, `bcPhaseChar_mul_profinite`, `bcKMSPhaseState`, `bcKMSPhaseState_summable`, `bcKMSPhaseState_zero`, `norm_bcKMSPhaseState_le_one`, `bcKMSPhaseState_scale`, `bcKMSPhaseState_galois_action`, `bcKMSPhaseState_zeroTemp_bound`, `bcKMSPhaseState_tendsto_zeroTemp`, `bcKMSPhaseState_separates_profiniteUnits`, `bcKMSPhaseState_ssb_witness`, `bcKMSPhaseState_convex_zero`, `not_summable_rpow_neg_of_le_one`, `bcHighTempSymmetricState`, `bcHighTempSymmetricState_scale`.
   - `lean/InfoGeometry/Arithmetic/BostConnesEulerProductKMSClassification.lean` (`namespace InfoGeometry.Arithmetic.BostConnesEulerProductKMSClassification`):
     - `bc_partitionSeries_eulerProduct_hasProd`, `bc_partitionSeries_eulerProduct_tprod`, `bc_partitionSeries_eulerProduct_tendsto`, `bc_partitionSeries_ne_zero`, `BostConnesHeckeSystem`, `IsBCKMSState`, `kms_range_proj_eval`, `kms_hecke_character_recurrence`, `kms_prime_primitive_avg`, `kms_prime_symmetric_unique`, `kms_prime_critical_vanishing`, `bcEulerCharacterState`, `bcEulerCharacterState_summable`, `bcEulerCharacterState_hecke_recurrence`, `bcEulerCharacterState_one_hecke_recurrence`.
2. **Divisibility Indexing, Cyclotomic Stages & Galois Action (Already Formalized):**
   - `lean/InfoGeometry/Arithmetic/ProfiniteCyclotomicUnitLimit.lean` (`namespace InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit`):
     - `DivisibilityIndex`, `divisibilityIndex_nonempty`, `cyclotomicUnitDiagram`, `cyclotomicUnitLimit`, `CyclotomicFieldStage`, `stageZeta`, `fieldTransition`, `fieldTransition_zeta`, `fieldTransition_comp_of_dvd`, `cyclotomicFieldDiagram`, `cyclotomicFieldLimit`, `Compatible`, `Carrier`, `TopologicalCarrier`, `transition_surjective`, `FiniteTopologicalKMS`, `ProfiniteHaarExtensionData`.
   - `lean/InfoGeometry/Arithmetic/PrimeCyclotomicGaloisTower.lean` (`namespace InfoGeometry.Arithmetic.PrimeCyclotomicGaloisTower`):
     - `primeStages`, `primorialConductor`, `galoisDegree`, `galEquiv0`..`galEquiv5` (6 fixed primorial conductors `2, 6, 30, 210, 2310, 30030` only).
   - `lean/InfoGeometry/Algebra/BostConnesClassFieldTheoryBridge.lean` (`namespace InfoGeometry.Algebra.BostConnesClassFieldTheory`):
     - `GaloisGroupAction`, `galois_e`, `galois_mu`, `galois_covar_right`, `galois_covar_left`, `galois_structure`, `ArithmeticIntertwining`, `arithmetic_intertwining_law`, `bost_connes_class_field_theory_synthesis`.
   - Related contextual owners: `lean/InfoGeometry/Quantum/BostConnesCrossedProduct.lean` (`crossedProductRelation`, `cyclotomicPhase`, `arithmeticShift`, `galois_crossed_product_equivariance`), `lean/InfoGeometry/Canonical/BostConnesKMS1ColimitBridge.lean` (`StagePrimeWeights`, `stageKMS1Partition`, `master_bost_connes_kms1_synthesis`), `lean/InfoGeometry/Canonical/BostConnesUHFColimitBridge.lean` (`stageEmbeddingLinear`, `bost_connes_uhf_colimit_compatibility`).

#### 3.2.3 Identified Gaps & New Formalization Target (M3)
- **Gaps in Preexisting Codebase:**
  1. No divisibility-ordered directed system of finite-stage group rings `AddMonoidAlgebra ℂ (ZMod m)` over `DivisibilityIndex` with injective additive maps `ZMod m →+ ZMod n`, and no constructive ring isomorphism $\varinjlim_{n \in \mathbb{N}^\times} \mathbb{C}[\mathbb{Z}/n\mathbb{Z}] \simeq+* \mathbb{C}[\mathbb{Q}/\mathbb{Z}]$.
  2. `PrimeCyclotomicGaloisTower` only covered 6 fixed primorial conductors (`galEquiv0..5`); there was no `ProfiniteUnits →* Multiplicative (AddAut (ℚ/ℤ))` action lifted to `RingAut (ℂ[ℚ/ℤ])` and reconciled with `IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ)` for *all* conductors `n : ℕ+`.
  3. `bcKMSPhaseState` lived only on raw `(a, m) : ℤ × ℕ+`, not lifted to a `ℂ`-linear functional on `AddMonoidAlgebra ℂ (ℚ/ℤ)` satisfying the Hecke averaging recurrence across $\beta > 1$ (with Galois equivariance and separation) and critical $\beta = 1$ collapse.
- **Closing Module (M3 — `lean/InfoGeometry/Arithmetic/BostConnesGroupRingInductiveLimit.lean`, implemented & verified on `802ec83eb2` / `v4.36.0`):**
  - Namespace: `InfoGeometry.Arithmetic.BostConnesGroupRingInductiveLimit`
  - Verified declarations on disk:
    - Divisibility embeddings: `QModZ`, `zmodEmbed`, `zmodEmbed_injective`, `zmodEmbed_self`, `zmodEmbed_comp`, `zmodToQModZ`, `zmodToQModZ_injective`, `zmodToQModZ_comp_zmodEmbed`, `qModZ_eq_zmodToQModZ_rat`.
    - Group-ring inductive limit & isomorphism: `BCGroupRingStage`, `bcGroupRingEmbed`, `bcGroupRingEmbed_injective`, `bcGroupRingDirectedSystem`, `BCGroupRingColimit`, `bcGroupRingStageIncl`, `bcGroupRingStageIncl_injective`, `bcGroupRingColimitEquivQModZ`, `bcGroupRingColimitEquivQModZ_stage_single`, `bcGroupRingColimitEquivQModZ_symm_single`.
    - Profinite Galois action & arbitrary-conductor compatibility: `profiniteUnitsActQModZ`, `profiniteUnitsActQModZ_zmodToQModZ`, `profiniteUnitsActQModZ_smul_comm`, `galOfProfinite`, `galEquivZMod_galOfProfinite`, `galOfProfinite_compat`, `galOfProfinite_zeta_pow`, `profiniteUnitsActQModZ_eq_galEquivZMod`, `profiniteUnitsGroupRingAut`, `profiniteUnitsGroupRingAut_single`, `profiniteUnitsGroupRingAut_smul`.
    - Group-ring Hecke KMS & phase stratification: `IsGroupRingHeckeKMS`, `bcKMSOnRat`, `bcKMSOnQModZ`, `bcKMSGroupRingFunctional`, `bcKMSGroupRingFunctional_isGroupRingHeckeKMS`, `bcKMSGroupRingFunctional_galois_equivariance`, `bcKMSGroupRingFunctional_separates`, `kms_groupRing_prime_primitive_avg`, `kms_groupRing_critical_collapse`, `kms_groupRing_prime_symmetric_unique`, `bcHighTempGroupRingFunctional`, `bcHighTempGroupRingFunctional_galois_invariant`, `bcHighTempGroupRingFunctional_isGroupRingHeckeKMS_one`, `bc_groupRing_le_one_not_summable`.

---

### Section 3: Directed Posets of Finite-Stage Domains, Filtered Inductive Colimits, and Colimit-to-Stage Projection Operators

#### 3.3.1 Extracted Pure-Mathematics Archetypes & Bucket Classification
- **Archetype 3.1 — Directed Poset & Filtered Inductive Colimit of Domains (Bucket 1):**  
  For a directed poset $(I, \le)$ (or sequential tower $X_0 \subset X_1 \subset \dots$) with injective transition maps $\iota_{ij} : X_i \hookrightarrow X_j$, construction of the filtered inductive colimit $\varinjlim X_i$, universal cocone factorization, and injective stage embeddings $\kappa_i : X_i \hookrightarrow \varinjlim X_k$. For monotone set families $X : I \to \mathcal{P}(\Omega)$, canonical equivalence between the colimit quotient $\Sigma i, X_i / \sim$ and $\bigcup_i X_i$.
- **Archetype 3.2 — Dual Inverse Limit of Stage Functionals (Bucket 1):**  
  Contravariant equivalence between linear functionals on the colimit and compatible inverse families on finite stages: $\operatorname{Hom}(\varinjlim A_i, R) \simeq \varprojlim \operatorname{Hom}(A_i, R)$.
- **Archetype 3.3 — Global Projection / Retraction Operators Back to Finite Stages (Bucket 1 / Bucket 2):**  
  Given compatible stage retractions $r_{ji} : X_j \to X_i$ ($i \le j$, $r_{ji} \circ \iota_{ij} = \mathrm{id}_{X_i}$), universal construction of global colimit-to-stage projections $\Pi_k : \varinjlim X_m \to X_k$ satisfying:
  1. Left-inverse local recovery: $\Pi_k \circ \kappa_k = \mathrm{id}_{X_k}$;
  2. Projective-limit compatibility: $r_{jk} \circ \Pi_j = \Pi_k$ for $k \le j$;
  3. Idempotent nested colimit projectors $E_k := \kappa_k \circ \Pi_k$: $E_k^2 = E_k$ and $E_j E_k = E_k E_j = E_{\min(j,k)}$;
  4. Finite-stage stabilization: $\forall z \in \varinjlim X_m,\ \exists k_0,\ \forall k \ge k_0,\ E_k(z) = z$.
  (Bucket 2 when formulated over an explicit `DirectedRetractTower` hypothesis, witnessed constructively on `Fin (k + 1) → ℝ`.)
- **Bucket 3 Exclusions (Non-Formalized):**  
  Metaphors identifying filtered colimits or stage projectors with physical spacetime boundaries, renormalization cutoffs as physical spacetime emergence, or observer consciousness.

#### 3.3.2 Preexisting Repository Mapping (`lean/InfoGeometry/`)
1. **Categorical & Topological Direct/Inverse Limits (Already Formalized):**
   - `lean/InfoGeometry/Canonical/FilteredDirectInverseColimit.lean` (`namespace FilteredColimit`, `FilteredColimit.InductiveCocone`, `FilteredColimit.Native`):
     - `DirectInductiveSystem`, `InductiveCocone`, `cocone_eval_comm`, `colimit_functional_trace_comm`, `dualInverseTransition`, `dual_inverse_comp`, `colimit_duality_pairing`, `moduleDiagram`, `moduleCocone`, `moduleColimit_desc_stage`, `lift_projectiveLimit_projection`.
   - `lean/InfoGeometry/Canonical/FilteredDirectInverseDualLimitBridge.lean` (`namespace FilteredColimit.DualLimitBridge`):
     - `IsDualInverseFamily`, `dualModuleDiagram`.
   - `lean/InfoGeometry/Categorical/Holonomy.lean` (`namespace InfoGeometry.Categorical.Holonomy`):
     - `colimitStateEquivCompatibleFamily`, `colimitStateEquivCompatibleFamily_apply_app`, `colimitStateEquivCompatibleFamily_symm_app`.
   - `lean/InfoGeometry/Canonical/FilteredTopologicalDirectInverseColimit.lean` (`namespace FilteredColimit.Native.Topological`):
     - `topologicalDirectColimit`, `topologicalDirectInjection`, `topologicalDirectDescend`, `topologicalDirectColimitIso`, `topologicalInverseLimit`, `topologicalInverseProjection`, `topologicalInverseLift`.
   - `lean/InfoGeometry/Canonical/CategoryTheoryConeUniqueness.lean` (`namespace InfoGeometry.Canonical.CategoryTheoryConeUniqueness`):
     - `limitCone_apex_inversePair`, `colimitCocone_apex_inversePair`, `limitCone_apex_hom_ext`, `colimitCocone_apex_hom_ext`.
   - `lean/InfoGeometry/Categorical/FilteredDirectLimitOwner.lean` (`namespace InfoGeometry.Categorical.FilteredDirectLimitOwner`):
     - `directLimit_desc_commutes`, `descendDirectLimit_unique`, `directLimitRing_desc_commutes`, `stage_observable_promotes_to_direct_limit`.
   - `lean/InfoGeometry/Canonical/UHFInductiveColimitBoundaryInverseLimit.lean` (`namespace InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit`):
     - `prefixRestriction`, `prefixDiagram`, `prefixCone`, `prefixConeIsLimit`, `prefixBoundaryLimitIso_hom_comp`, `prefixLimit_projection_surjective`.
2. **Finite-Stage Retraction-Section Tower (Already Formalized):**
   - `lean/InfoGeometry/Categorical/FourDimColimitContinuumSynthesis.lean` (`namespace InfoGeometry.Categorical.FourDimColimitContinuumSynthesis`):
     - `ConcreteProjectiveLimit`, `BidirectionalRetractionSectionTower`, `BidirectionalRetractionSectionTower.ι`, `BidirectionalRetractionSectionTower.π`, `BidirectionalRetractionSectionTower.retract`, `BidirectionalRetractionSectionTower.coarseIdempotent`, `coarseIdempotent_idem`, `coarseIdempotent_fixes_embedded`, `directLimitSuperClosure_faithful_of_retractions`, `Field4D`, `Field4DContinuum`, `field4DContinuum_faithful_and_dual_threads`, `master_fourDim_colimit_continuum_unification`.

#### 3.3.3 Identified Gaps & New Formalization Target (M4)
- **Gaps in Preexisting Codebase:**
  1. Preexisting colimit files provided contravariant dual pullback `Hom(colimit A_i, R) ≃ limit Hom(A_i, R)` or finite-stage `coarseIdempotent` (`ι m n h ∘ π m n h` between two finite stages), **not** global projection operators $\Pi_k : \varinjlim X_m \to X_k$ from the colimit back to each finite stage.
  2. No global nested projector algebra $E_k = \kappa_k \circ \Pi_k : \varinjlim X_m \to \varinjlim X_m$ proving $E_k^2 = E_k$, $E_j E_k = E_k E_j = E_{\min(j,k)}$, projective-limit compatibility $r_{jk} \circ \Pi_j = \Pi_k$, and finite-stage stabilization $\exists k_0,\ \forall k \ge k_0,\ E_k z = z$.
  3. No general directed-poset (`[Preorder I] [IsDirectedOrder I]`) set-domain colimit equivalence $\varinjlim_{i \in I} X_i \simeq \bigcup_{i \in I} X_i$ with well-typed guarded/partial restriction back to finite stages $X_k$.
- **Closing Module (M4 — `lean/InfoGeometry/Canonical/DirectedDomainColimitProjections.lean`, verified on `main` `73513a3e99` / `v4.34.1` and rebuilt via M5 on `802ec83eb2` / `v4.36.0`):**
  - Namespace: `InfoGeometry.Canonical.DirectedDomainColimitProjections`
  - Verified declarations on disk:
    - Retract tower & iterated maps: `DirectedRetractTower`, `DirectedRetractTower.iota_inj`, `towerIncl`, `towerRetract`, `towerIncl_trans`, `towerRetract_trans`, `towerRetract_towerIncl_apply`, `towerRetract_comp_towerIncl`, `towerIncl_injective`, `towerRetract_surjective`, `directedSystem`.
    - Global colimit projections & stabilization: `DomainColimit`, `stageIncl`, `colimitProj`, `colimitProj_stageIncl_of_le`, `colimitProj_stageIncl_of_le'`, `colimitProj_comp_stageIncl`, `stageIncl_injective`, `colimitProj_surjective`, `colimitProj_retract_compat`, `stageProjector`, `stageProjector_idem`, `stageProjector_nested_left`, `stageProjector_nested_right`, `stageProjector_stabilizes`.
    - Categorical compatibility: `DirectedRetractTower.toDirectInductiveSystem`, `colimitProj_induces_dualInverseFamily`, `directedRetractTower_cocone_inversePair`.
    - Concrete non-vacuous witness: `finCoordIota`, `finCoordRetract`, `finCoordTower`, `finCoordTower_nontrivial_stabilization_witness`.
    - General directed-poset set-domain union equivalence: `SetDomainColimitRel`, `setDomainSetoid`, `SetDomainColimit`, `setStageIncl`, `setStageIncl_injective`, `setDomainColimitEquivUnion`, `setUnionRestrictOption`, `setDomainColimitRestrictOption`, `setDomainColimitRestrictGuarded`, `setDomainColimitRestrictOption_mono`, `setDomainColimitRestrictOption_stabilizes`.

---

### Section 4: Finite-Information Quantity Stages with Injective Transition Morphisms & Filtered Colimit

#### 3.4.1 Extracted Pure-Mathematics Archetypes & Bucket Classification
- **Archetype 4.1 — Single-Stage Finite Information Geometry (Bucket 1):**  
  Finite exponential families (`Family`, `logPartition`, `mean`, `variance`), KL = reversed Bregman divergence, Fisher-Rao square-root amplitude geometry (`StrictProbability`, `fisherPair`, `twoSqrtAmplitude`, `euclideanPair_twoSqrtDifferential`), single/two-step Chentsov–Markov Fisher contraction (`chentsov_markov_fisher_contraction`), and Csiszár $f$-divergence data-processing inequality (`csiszarFDivergence_markov_contraction`).
- **Archetype 4.2 — Directed Tower of Finite-Information Stages with Injective Transition Morphisms $\imath_k : X_k \hookrightarrow X_{k+1}$ (Bucket 1 / Bucket 2):**  
  1. Positive-weight finite-information stages `(ι_k, w_k)` with injective morphisms $e_k : \iota_k \hookrightarrow \iota_{k+1}$ satisfying weight-preservation $w_{k+1}(e_k a) = w_k a$, injective isometric tangent pushforward `pushTangent e_k : (ι_k → ℝ) →ₗ[ℝ] (ι_{k+1} → ℝ)`, contractive pullback retraction `pullTangent e_k` (`pullTangent e_k ∘ₗ pushTangent e_k = id`), exact Fisher-Rao preservation under `pushTangent`, and Fisher-Rao contraction under `pullTangent`.
  2. Normalized `StrictProbability` refinement towers (`π_k : ι_{k+1} → ι_k` with injective section `s_k : ι_k ↪ ι_{k+1}` and fiber-sum preservation $\sum_{\pi_k(b)=a} P_{k+1}(b) = P_k(a)$), injective score pullback `scorePullback π_k` preserving expectation, variance, and Fisher score inner product, and coarse-graining `fiberSum π_k` satisfying Cauchy–Schwarz Fisher-Rao contraction.
- **Archetype 4.3 — Filtered Colimit of Finite-Information Quantity Stages & Stabilization (Bucket 1 / Bucket 2):**  
  Construction of `InfoTangentColimit` as the `Module.DirectLimit` under `pushTangent e_k` (reusing M4's `DirectedRetractTower`), lifting stage Fisher-Rao forms to a well-defined symmetric, positive-semidefinite, strictly positive (`colimitFisherPair z z > 0` for `z ≠ 0`) bilinear form `colimitFisherPair` with exact stage readback, and proving monotonic projection inequality `weightFisherPair (w k) (colimitProj k z) (colimitProj k z) ≤ colimitFisherPair z z` and finite-stage Fisher information stabilization $\exists k_0,\ \forall k \ge k_0,\ g_k(\Pi_k z, \Pi_k z) = g_\infty(z, z)$.
- **Bucket 3 Exclusions (Non-Formalized):**  
  Holographic/black-hole entropy bounds, Wheeler "it-from-bit" ontology, and unproved identifications of finite exponential families with completed zeta functions, Fredholm indices, or physical thermodynamic spacetime.

#### 3.4.2 Preexisting Repository Mapping (`lean/InfoGeometry/`)
1. **Single-Stage & Finite-Composition Information Geometry (Already Formalized):**
   - `lean/InfoGeometry/Canonical/FiniteInformationGeometryArchitecture.lean`: umbrella import file (asserts no infinite-volume/zeta identification).
   - `lean/InfoGeometry/Canonical/FiniteScalarLogLaplace.lean` (`namespace InfoGeometry.Canonical.FiniteScalarLogLaplace`):
     - `Family`, `Family.unnormalized`, `Family.partition`, `Family.logPartition`, `Family.probability`, `Family.mean`, `Family.variance`, `Family.kl`, `Family.bregman`, `Family.hasDerivAt_logPartition`, `Family.hasDerivAt_mean`, `Family.variance_eq_centered_expectation`, `Family.kl_eq_bregman_reverse`, `Family.kl_nonnegative`.
   - `lean/InfoGeometry/Canonical/FiniteFisherRaoSquareRoot.lean` (`namespace InfoGeometry.Canonical.FiniteFisherRaoSquareRoot`):
     - `StrictProbability`, `StrictProbability.Tangent`, `StrictProbability.fisherPair`, `StrictProbability.euclideanPair`, `StrictProbability.twoSqrtAmplitude`, `StrictProbability.twoSqrtDifferential`, `StrictProbability.twoSqrtAmplitude_normSq`, `StrictProbability.euclideanPair_twoSqrtDifferential`, `StrictProbability.fisherPair_self_nonnegative`, `StrictProbability.amplitude_orthogonal_differential`.
   - `lean/InfoGeometry/InformationGeometry/CsiszarAlphaDivergenceAndChentsovMonotonicity.lean` (`namespace InfoGeometry.InformationGeometry.CsiszarAlphaDivergenceAndChentsovMonotonicity`):
     - `ColNondegenerate`, `pushInterior`, `posteriorMarkovKernel`, `chentsov_fisher_deficit_eq_posterior_variance`, `chentsov_markov_fisher_contraction`, `chentsov_markov_fisher_eq_iff`, `csiszarFDivergence`, `csiszarFDivergence_markov_contraction`, `relativeEntropy_markov_contraction`, `chiSquaredInner_markov_contraction`, `amariAlphaDivergence`, `amariAlphaDivergence_markov_contraction`.
   - `lean/InfoGeometry/Categorical/MarkovCategoryAndColimitInformation.lean` (`namespace InfoGeometry.Categorical.MarkovCategoryAndColimitInformation`):
     - `FinSampleSpace`, `instCategoryFinSampleSpace`, `probDistFunctor`, `categorical_fisher_contraction_comp`, `categorical_csiszar_dpi_comp`, `canonicalDivergence_cocycle_identity`, plus `clTowerModuleFunctor` / `ClTowerModuleColimit` / `colimitNormalizedTrace` (which colimits `ClTower B n` matrices, not finite-information quantity stages).
   - `lean/InfoGeometry/Information/Basic.lean` (`namespace InfoGeometry.Information`):
     - `OpenParameterDomain`, `StatisticalFamily`, `EuclideanStatisticalFamily`, `logLikelihood_eq_neg_logDensity`, `dominated_reparam`, `rnDensity_reconstruct`.
   - `lean/InfoGeometry/Information/NativeRelativeEntropy.lean` (`namespace InfoGeometry.Information.NativeRelativeEntropy`):
     - `klDiv_pos_iff`, `klDiv_toReal_pos`, `symmetric_klDiv_eq_zero_iff`, `symmetric_klDiv_pos_iff`.
   - Supporting finite exponential/barrier owners: `lean/InfoGeometry/Canonical/FiniteCartanLogLaplace.lean` (`Family`, `cartanLine_kl_eq_bregman_reverse`), `lean/InfoGeometry/Canonical/ScalarLogBarrier.lean` (`barrier`, `directional_selfConcordance_sq`), `lean/InfoGeometry/Arithmetic/BostConnesFiniteFisherBridge.lean` (`finiteZetaPartition_eq_rpow_sum`, `finiteZetaLogPartition_secondDeriv_eq_logCharge_variance`).

#### 3.4.3 Identified Gaps & Closing Module (M5)
- **Gaps in Preexisting Codebase:**
  1. All preexisting information-geometry owners (`FiniteScalarLogLaplace`, `FiniteFisherRaoSquareRoot`, `CsiszarAlphaDivergenceAndChentsovMonotonicity`, `MarkovCategoryAndColimitInformation`) operate over a fixed carrier `ι` or finite Markov composition; none constructs a directed inductive tower of finite-information quantity stages with injective transition morphisms $\imath_k : X_k \hookrightarrow X_{k+1}$.
  2. There was no `InfoTangentColimit` filtered colimit of information-geometry tangent/quantity stages equipped with a lifted, strictly positive `colimitFisherPair`.
  3. There was no coupling to Section 3's global projection operators `colimitProj` proving monotonic Fisher-Rao contraction and finite-stage Fisher information stabilization on the colimit.
  4. There was no normalized `StrictProbability` refinement tower with injective `scorePullback` preserving expectation/variance/Fisher norm alongside coarse-graining `fiberSum` Cauchy–Schwarz contraction linked to `StrictProbability.twoSqrtDifferential`.
- **Closing Module (M5 — `lean/InfoGeometry/Canonical/FiniteInformationStageColimit.lean`, implemented & verified on `802ec83eb2` / `v4.36.0`):**
  - Namespace: `InfoGeometry.Canonical.FiniteInformationStageColimit`
  - Verified declarations on disk:
    - Positive-weight stage infrastructure: `PositiveWeightStage`, `PositiveWeightStage.ofStrictProbability`, `PositiveWeightStage.ofFamily`, `weightFisherPair`, `weightFisherPair_ofStrictProbability`, `weightFisherBilin`, `weightFisherBilin_apply`, `weightFisherPair_symm`, `weightFisherPair_self_nonneg`, `weightFisherPair_self_eq_zero_iff`, `weightFisherPair_pos_of_ne_zero`, `pushTangent`, `pullTangent`, `pushTangent_apply_eq`, `pullTangent_apply`, `pullTangent_comp_pushTangent`, `pushTangent_injective`, `sum_mul_pushTangent`, `weightFisherPair_pushTangent_eq`, `weightFisherPair_pullTangent_le`.
    - Filtered colimit & M4 projection coupling: `PositiveWeightTower`, `PositiveWeightTower.toDirectedRetractTower`, `InfoTangentColimit`, `infoStageIncl_injective`, `towerIncl_weightFisherPair`, `towerRetract_weightFisherPair_le`, `colimitFisherPair`, `colimitFisherPair_stage_stage`, `colimitFisherPair_stage`, `colimitFisherPair_symm`, `colimitFisherPair_self_nonneg`, `colimitFisherPair_pos_of_ne_zero`, `colimitInfoProj_fisher_le`, `colimitInfoProj_fisher_stabilizes`.
    - Normalized `StrictProbability` refinement & coarse-graining: `scorePullback`, `scorePullback_apply`, `scorePullback_injective`, `probExpectation`, `scoreInner`, `probVariance`, `sum_fine_mul_pullback`, `probExpectation_scorePullback`, `scoreInner_scorePullback`, `probVariance_scorePullback`, `fisherPair_scoreTangent_scorePullback`, `fiberSum`, `fiberSum_apply`, `sum_fiberSum`, `fiberSumTangent`, `fisherPair_fiberSum_le`, `euclideanPair_twoSqrtDifferential_fiberSum_le`, `condExp`, `condExp_comp_scorePullback`, `probWeightedPush`, `fiberSum_comp_probWeightedPush`, `probWeightedPush_injective`, `fisherPair_probWeightedPush_eq`, `StrictProbabilityRefinementTower`, `StrictProbabilityRefinementTower.scoreTower`, `StrictProbabilityRefinementTower.tangentTower`, `StrictProbabilityRefinementTower.scoreIncl_injective`, `StrictProbabilityRefinementTower.tangentIncl_injective`, `StrictProbabilityRefinementTower.towerIncl_fisherPair`, `StrictProbabilityRefinementTower.towerRetract_fisherPair_le`.
    - Concrete `ℕ`-indexed witnesses on `Fin (k + 1)`: `geomWeightStage`, `geomWeightTower`, `geomWeightTower_nontrivial_stabilization_witness`, `dyadicRefineProbFun`, `dyadicRefineProbFun_pos`, `dyadicRefineProbFun_sum`, `dyadicRefineProb`, `dyadicRefineProj`, `dyadicRefineProj_castSucc`, `dyadicRefineProj_fiber_compat`, `dyadicRefineTower`, `dyadicRefineTower_step_zero_witness`.

---

## 4. Verification & Acceptance Tracking

1. **Observed Checkout & Toolchain Timeline:**
   - Initial specification (`SPEC.md`), M1 baseline mapping, and M4 (`DirectedDomainColimitProjections.lean`) were verified on `main` (`73513a3e99bd421f234506da4eb17d75121ac39b`, `leanprover/lean4:v4.34.1`).
   - At `2026-12-23 12:05:12 +0200` (`10:05:12 UTC`), the host checkout externally switched to `feat/v4.36.0-erlangen-modular` (`802ec83eb2`, `leanprover/lean4:v4.36.0`).
   - M2 (`OzakiMatrixRadixAFEmbedding.lean`), M3 (`BostConnesGroupRingInductiveLimit.lean`), and M5 (`FiniteInformationStageColimit.lean`, which imports and rebuilt M4) compiled and passed `run_locked_lean.py`, `run_locked_lake_build.py --wait-for-build-lock`, `axiom_check.py` (`OK`), and `opengauss_screener.py` (`0` traps) on `802ec83eb2` (`v4.36.0`).
   - Scope note: `--wfail` fails solely on upstream/Mathlib `v4.36.0` `module`-system import notices rather than errors or warnings in M2–M5.

| Deliverable | File Path | File Presence | Build (`run_locked_lake_build.py` / `run_locked_lean.py`) | Axiom Audit (`tools/infra/axiom_check.py`) | OpenGauss Screener (`opengauss_screener.py`) |
|---|---|---|---|---|---|
| **M1** | `docs/FOUR_SECTIONS_ARCHETYPE_MAPPING_AND_GAP_REPORT.md` | Present (synced post-build) | N/A (Markdown report) | N/A | N/A |
| **M2** | `lean/InfoGeometry/Canonical/OzakiMatrixRadixAFEmbedding.lean` | On disk (verified) | Passed on `802ec83eb2` (`v4.36.0`) | `OK` (`propext`, `Classical.choice`, `Quot.sound` only) | `0` traps |
| **M3** | `lean/InfoGeometry/Arithmetic/BostConnesGroupRingInductiveLimit.lean` | On disk (verified) | Passed on `802ec83eb2` (`v4.36.0`) | `OK` (`propext`, `Classical.choice`, `Quot.sound` only) | `0` traps |
| **M4** | `lean/InfoGeometry/Canonical/DirectedDomainColimitProjections.lean` | On disk (verified) | Verified on `main` (`73513a3e99`, `v4.34.1`); rebuilt via M5 on `802ec83eb2` (`v4.36.0`) | `OK` (`propext`, `Classical.choice`, `Quot.sound` only) | `0` traps |
| **M5** | `lean/InfoGeometry/Canonical/FiniteInformationStageColimit.lean` | On disk (verified) | Passed on `802ec83eb2` (`v4.36.0`) | `OK` (`propext`, `Classical.choice`, `Quot.sound` only) | `0` traps |
