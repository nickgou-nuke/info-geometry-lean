# Unified `(P, Q, S, K_ρ)` Architecture & Souriau–Weyl Entropodynamics (Rosetta Stone)

> **Authority Rule**: Every mathematical statement in this document corresponds to kernel-checked Lean 4 declarations in `/home/goutev/repos/info-geometry-lean-v4.36.0` (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`). Lean source files remain the single source of truth.

---

## 1. Executive Summary

The InfoGeometry formalization unifies three seemingly distinct pillars of mathematical physics—**Thermodynamic Coarse-Graining**, **Spectral Reduction (Drazin / Scattering)**, and **Observable Quantum Geometry**—under a single algebraic quadruple `(P, Q, S, K_ρ)` coupled to a stratified spectral jet family (`UnifiedPQSKUmbrella` / `StratifiedPQSKUmbrella` in `lean/InfoGeometry/Synthesis/UnifiedPQSKUmbrella.lean`), together with a three-way orthogonal entropodynamic foliation and a Weyl–Berezinian conformal anomaly law (`lean/InfoGeometry/Thermodynamics/SouriauWeylEntropodynamics.lean` and `lean/InfoGeometry/Physics/CoarseGrainedSouriauWeylBridge.lean`).

At the top of the hierarchy:
- **`UnifiedPQSKUmbrella` / `StratifiedPQSKUmbrella`** and **`unified_PQSK_master_theorem`** prove that *any* non-vacuous realization of `(P, Q, S, K_ρ)` simultaneously inherits **four structural pillars**:
  1. **Kinematics & Quotient-Synthesis** (`kinematics_quotient_synthesis`)
  2. **Kubo–Mori / O'Neill Orthogonal Submersion Splitting** (`submersion_orthogonal_splitting`)
  3. **Peirce / Maurer–Cartan Curvature Obstruction** (`peirce_maurer_cartan_obstruction`)
  4. **Wall-Crossing Rank Stratification** (`wall_crossing_rank_stratification`)
- **`SouriauWeylEntropodynamics`** and **`CoarseGrainedSouriauWeylBridge`** refine the horizontal centralizer leaf of the Kubo–Mori / O'Neill submersion by introducing the Weyl-gauge-invariant observable centering `weylCenter ρ H = H - Tr(ρ * H) • 1`, splitting every density perturbation into three pairwise orthogonal entropodynamic leaves: Souriau coadjoint leaflet tangents `[A, ρ]`, iso-entropic horizontal variations `K_ρ(L_iso)`, and the entropic dilatation ray `K_ρ(L_dil)`.
- **`weyl_berezinian_conformal_anomaly`** connects central Weyl shifts `H ↦ H + c • 1` on `ℤ₂`-graded Gibbs operators `exp(-β H)` directly to `InfoGeometry.NCG.superTrace`, `InfoGeometry.NCG.berezinianBlockDiag`, `InfoGeometry.GrandUnification.SupertraceBerezinianBridge.berezinianBlockDiag_exp_eq_exp_superTrace`, and Jacobi's formula `Matrix.det_exp_eq_exp_trace_real`.

---

## 2. Rosetta Stone: The `(P, Q, S, K_ρ)` Quadruple Across Three Domains

| Algebraic Component | Domain 1: Thermodynamic Coarse-Graining | Domain 2: Spectral Reduction (Drazin / Scattering) | Domain 3: Observable Quantum Geometry |
| :--- | :--- | :--- | :--- |
| **`P`** *(Active / Horizontal Idempotent, `P² = P`)* | Centralizer / macroscopic observable projector `centralizerProjMatrix` (in `densityCentralizerONeillSplit`) or diagonal pinch / block projector `E₀₀` (`PQAlgebraicSplit.P`) | Drazin stable / active eigenprojection `T.P` (`T.D_D.stable`, `ChiralHodgeDrazinTriple.P`), or Cantor cavity projector `cantorAugP` | Grassmannian observable projector `P_S = A G⁺ Aᴴ` (`SusceptibilitySynthesisFrame.grassmannProj`, `CertifiedGramPseudoinverse.observableProjector`, `pauliONeillSplit.P`) |
| **`Q = 1 - P`** *(Complementary / Vertical Idempotent, `Q² = Q`)* | Unitary-orbit / vertical fluctuation projector `orbitVerticalProjMatrix` (`PQAlgebraicSplit.Q`), killing commutant modes and isolating `[A, ρ]` | Drazin nilpotent radical projector `T.Q` (`T.D_D.radical`, `ChiralHodgeDrazinTriple.Q`) supporting `T.N = T.D * T.Q` (`T.N ^ k = 0`), or Cantor bulk projector `cantorAugQ` | Orthogonal complement / unobservable radical projector `SusceptibilitySynthesisFrame.radicalProj`, vertical fiber of O'Neill submersion (`ONeillPeirceSplit.Q`) |
| **`S : V →ₗ[ℝ] A`** *(Synthesis / Krylov / Soldering Map)* | Feature-to-observable linear synthesis `synthesisLinear`, `solderingQuotientMap`, `adSuperOpSynthesis` (`X ↦ ad_{X_ℂ}`), `bkmPhaseSoldering` | Polynomial/Krylov cyclic module map `EquivariantSpectralJetBundleChernWeil.synthesis`, `DrazinCyclicModule.synthesis`, `chiralSynthesis`, `krylovSynthesis` | Universal quotient embedding `SynthesisQuotientGeometry.quotientInclusion : (V ⧸ S.ker) →ₗ[ℝ] E`, `kolmogorovGNSMap`, `EquivariantSpectralJetBundleChernWeil.jetRealization` |
| **`K_ρ`** *(Symmetric Positive-Definite Susceptibility Form)* | Bogoliubov–Kubo–Mori (BKM) modular bilinear form `FaithfulDensityState.bkmBilinForm`, `kuboPair`, `realBKMBilinForm`, `bkmPullbackMetric`, `hermitianBKM` | Non-degenerate metric / positive pairing on spectral jet algebras (`oneSimplexBKMForm`, `cyclicBKM`, `jetBKM`) and obstruction `no_posMetric_of_radical_ne_zero` when radical survives | Ambient Hilbert / Hilbert–Schmidt / BKM metric inducing the pullback metric `pullbackMetric = K_ρ.compl₁₂ S S` and `quotientMetric` on `V ⧸ ker S` (`hsBilinFormC`) |
| **`coarseProj : A →ₗ[ℝ] A`** *(K_ρ-Self-Adjoint Projection)* | `diagonalPinchLinear` / `CoarseGrainingMap.diagonalPinch` and `OrthogonalCoarseGraining.P`, contracting `K_ρ` and nesting `ker S ≤ ker (coarseProj ∘ S)` | Spectral truncation / block compression `X ↦ P * X * P` (`pauliCoarseProj`, `cgCoarseProj`) onto the active Drazin or centralizer sector | Horizontal lift projection of the O'Neill submersion (`HermitianONeillPeirceSplit.liftBlock`, `OrthogonalCoarseGraining`) |
| **`family : SpectralJetFamily M A`** *(Rank-Wall Family)* | Spectral degeneracy loci of Liouvillian / BKM families (`coarseGrainedONeillJetFamily`, `modularSolderingJetFamily`) | Parameterized `(W x, N x)` pairs with `N(x)^k = 0`, `degeneracy r = {x \| W(x) N(x)^r = 0}`, `stratum r = {x \| length x = r}` (`SpectralJetRankWallExample.wallFamily`, `cantorAugJetFamily`) | Equivariant classifying map into `Grassmannian ℝ A r` (`GrassmannPoint`, `ContinuousJetFrame`, `grassmannClassifyingMap`) with locally closed strata (`successor_stratum_locally_closed`) |

### Algebraic Compatibility Laws (Enforced by `UnifiedPQSKUmbrella` & `StratifiedPQSKUmbrella`)
In `lean/InfoGeometry/Synthesis/UnifiedPQSKUmbrella.lean`:
- **`PQAlgebraicSplit A`**: `P * P = P`, `Q * Q = Q`, `P + Q = 1`, `P * Q = 0`, `Q * P = 0`.
- **`UnifiedPQSKUmbrella V A`** extends `PQAlgebraicSplit A` with `S : V →ₗ[ℝ] A`, `K_rho : LinearMap.BilinForm ℝ A` (`K_symm : K_rho.IsSymm`, `K_pos : ∀ x, x ≠ 0 → 0 < K_rho x x`), and `coarseProj : A →ₗ[ℝ] A` (`coarseProj_idem`, `coarseProj_selfAdjoint`).
- **`StratifiedPQSKUmbrella M V A`** extends `UnifiedPQSKUmbrella V A` with `family : InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily M A`, `basePoint : M`, `family_coupling : family.W basePoint ∈ LinearMap.range S`, `non_trivial_split : P ≠ 0 ∧ Q ≠ 0`, and `non_trivial_radical : family.W basePoint ≠ 0 ∧ family.N basePoint ≠ 0` (eliminating vacuous `P = 1, Q = 0` or `W = 0, N = 0` models).

---

## 3. The Four Corollary Pillars & Master Umbrella Theorem

Every instance `U : StratifiedPQSKUmbrella M V A` automatically inherits all four pillars via **`InfoGeometry.Synthesis.UnifiedPQSKUmbrella.unified_PQSK_master_theorem`**:

### Pillar 1 — Kinematics & Quotient-Synthesis (`UnifiedPQSKUmbrella.kinematics_quotient_synthesis`)
1. **Quotient-Synthesis Isomorphism**: `(V ⧸ LinearMap.ker U.S) ≃ₗ[ℝ] LinearMap.range U.S` (`S.quotKerEquivRange`, matching `ModularSynthesisSoldering.solderingQuotientMap` and `SynthesisUniversalQuotient.synthesisQuotientEquiv`).
2. **Pullback Kernel Faithfulness**: For `U.pullbackMetric := U.K_rho.compl₁₂ U.S U.S`, `(U.pullbackMetric).ker = LinearMap.ker U.S` and `U.pullbackMetric v v = 0 ↔ v ∈ LinearMap.ker U.S` (via `SynthesisQuotientGeometry.pullback_ker_eq` and `SynthesisQuotientGeometry.quadratic_zero_iff`).
3. **Quotient Metric Positivity**: `0 < SynthesisQuotientGeometry.quotientMetric U.K_rho U.S q q` for all `q ≠ 0` in `V ⧸ LinearMap.ker U.S` (`SynthesisQuotientGeometry.quotientMetric_pos`).
4. **Weil Reflection Positivity Equivalence**: For any involution `T : V →ₗ[ℝ] V` (`T.comp T = LinearMap.id`),
   $$\bigl(\forall v \in V,\; 0 \le K_\rho(S v, S(T v))\bigr) \iff \bigl(\forall v \in V,\; S(T v) = S v\bigr)$$
   proved via `InfoGeometry.Canonical.weil_positivity_iff_scheme_trivial_involution` (and upgraded to global `T = LinearMap.id` under transversality by `InfoGeometry.Canonical.scheme_trivial_involution_implies_eq_id_of_transverse`).

### Pillar 2 — Kubo–Mori / O'Neill Orthogonal Submersion Splitting (`UnifiedPQSKUmbrella.submersion_orthogonal_splitting`)
1. **Peirce 4-Block Decomposition**: `∀ X : A, X = U.P * X * U.P + U.P * X * U.Q + U.Q * X * U.P + U.Q * X * U.Q`.
2. **Horizontal–Vertical Orthogonality**: With `U.vertical y := y - U.coarseProj y`, `U.K_rho (U.coarseProj x) (U.vertical y) = 0` (`OrthogonalCoarseGraining.horizontal_vertical`).
3. **Pythagorean Energy Splitting**: `U.K_rho x x = U.K_rho (U.coarseProj x) (U.coarseProj x) + U.K_rho (U.vertical x) (U.vertical x)` (`OrthogonalCoarseGraining.pythagoras`).
4. **Coarse-Graining Contraction & Nested Kernels**: `U.K_rho ((U.coarseProj.comp U.S) v) ((U.coarseProj.comp U.S) v) ≤ U.K_rho (U.S v) (U.S v)` (`OrthogonalCoarseGraining.pullback_monotonicity`) and `LinearMap.ker U.S ≤ LinearMap.ker (U.coarseProj.comp U.S)` (`CoarseGrainedOrbitFibration.nested_kernel`).

### Pillar 3 — Peirce / Maurer–Cartan Curvature Obstruction (`UnifiedPQSKUmbrella.peirce_maurer_cartan_obstruction`)
1. **Vanishing of Pure-Horizontal O'Neill `A`-Tensor**: `U.Q * ((U.P * X * U.P) * (U.P * Y * U.P) - (U.P * Y * U.P) * (U.P * X * U.P)) * U.Q = 0`.
2. **Peirce Off-Diagonality & Grassmannian Curvature Factorization**: For tangent variations satisfying `a * U.P + U.P * a = a` and `b * U.P + U.P * b = b`:
   - `U.P * a * U.P = 0`, `U.Q * a * U.Q = 0`, and `a = U.P * a * U.Q + U.Q * a * U.P`;
   - `ProjectorChernWeilBianchi.curvature U.P a b = U.P * a * U.Q * b * U.P - U.P * b * U.Q * a * U.P` (via `ProjectorChernWeilBianchi.oneill_peirce_maurer_cartan_correspondence`).
3. **Commutator Tangent Curvature Formula**:
   `ProjectorChernWeilBianchi.curvature U.P (X * U.P - U.P * X) (Y * U.P - U.P * Y) = U.P * Y * U.Q * X * U.P - U.P * X * U.Q * Y * U.P`.
4. **O'Neill–Peirce Vertical Commutator Defect Identity**:
   `U.Q * X * U.P * Y * U.Q - U.Q * Y * U.P * X * U.Q = U.Q * (X * Y - Y * X) * U.Q - ((U.Q * X * U.Q) * (U.Q * Y * U.Q) - (U.Q * Y * U.Q) * (U.Q * X * U.Q))` (matching `ONeillPeirceSplit.oneillLiftHolonomy_eq_vertical_commutator_defect` and `HermitianONeillPeirceSplit.oneill_and_grassmann_factorization`).

### Pillar 4 — Wall-Crossing Rank Stratification (`StratifiedPQSKUmbrella.wall_crossing_rank_stratification`)
For `U.family : EquivariantSpectralJetBundleChernWeil.SpectralJetFamily M A`:
1. **Ascending Degeneracy Walls**: `r ≤ s → U.family.degeneracy r ⊆ U.family.degeneracy s` and `U.family.degeneracy U.family.k = Set.univ` (`degeneracy_mono`, `degeneracy_top`).
2. **Disjoint Covering Strata**: `r ≠ s → Disjoint (U.family.stratum r) (U.family.stratum s)` and `⋃ r : ℕ, U.family.stratum r = Set.univ` (`strata_disjoint`, `stratum_cover`).
3. **Exact Nilpotency Order & Realized Rank Jump**: On each stratum `x : U.family.stratum r`, `EquivariantSpectralJetBundleChernWeil.ExactOrder (U.family.W x.val) (U.family.N x.val) r` holds and `Module.finrank ℝ (LinearMap.range (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ) (U.family.W x.val) (U.family.N x.val))) = r` (`exact_at_stratum`, `rank_at_stratum`, `cyclicRange_finrank`).

---

## 4. The Five Verified `StratifiedPQSKUmbrella` Instances

All five concrete instances are proved in `InfoGeometry.Synthesis.UnifiedPQSKUmbrella` (`lean/InfoGeometry/Synthesis/UnifiedPQSKUmbrella.lean`) using non-uniform/non-commuting data:

| Instance | Wired Verified Modules | Carrier Algebra `A` & `(P, Q)` Split | `S` & `K_ρ` | Stratified Rank Wall & Bridge Theorem |
| :--- | :--- | :--- | :--- | :--- |
| **`pauliONeillPQSKUmbrella`** | `InfoGeometry.Canonical.ONeillPeirceSubmersion`, `InfoGeometry.Canonical.HermitianBKMSynthesis` | `Matrix (Fin 2) (Fin 2) ℂ` (`ℝ`-alg); `pauliONeillSplit.P` (`E₀₀`), `pauliONeillSplit.Q` (`E₁₁`) | `synthesis (pauliJetFamily.W 1) (pauliJetFamily.N 1)`; `realBKMBilinForm nonUniformDensity2` (`![1/4, 3/4]`) | `pauliJetFamily`: rank `1` at `t = 0`, `2` for `t ≠ 0` (`pauliONeill_wall_rank`, `pauliONeillPQSK_witness_bridge`) |
| **`coarseGrainedONeillPQSKUmbrella`** | `InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge` | `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`; `densityCentralizerONeillSplit p2Spec` (`centralizerProjMatrix`, `orbitVerticalProjMatrix`) | `adSuperOpSynthesis` (`hermitianLiouvillian`); `hsBilinFormC` (`Re Tr(Xᴴ Y)`) | `coarseGrainedONeillJetFamily`: exact order `2` at `t = 0`, `3` for `t ≠ 0` (`coarseGrainedONeill_wall_length`, `coarseGrainedONeillPQSK_bridge`) |
| **`modularSolderingPQSKUmbrella`** *(via `ofDiagonalSplit`)* | `InfoGeometry.Physics.ModularSynthesisSoldering`, `InfoGeometry.Physics.SynthesisBerezinianWeilBridge` | `Matrix (Fin 2) (Fin 2) ℝ`; `P = E₀₀`, `Q = E₁₁` | `synthesisLinear modF`; `nonUniformDensity2.bkmBilinForm`; `diagonalPinchLinear (Fin 2)` | `modularSolderingJetFamily`: length `1` at `t = 0`, `2` for `t ≠ 0`; wired to `bkmPullbackMetric`, `solderingQuotientMap`, `kolmogorovGNSMap_ker_eq_synthesis_ker` (`modularSolderingPQSK_bridge`) |
| **`chiralHodgeDrazinPQSKUmbrella`** | `InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge`, `InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample`, `InfoGeometry.Physics.SpectralJetRankWallExample` | `Matrix (Fin 5) (Fin 5) ℝ`; `triple.P` (`diag(0,0,0,1,1)`), `triple.Q` (`diag(1,1,1,0,0)`) | `synthesis (wallFamily.W 1) (wallFamily.N 1)`; `nonUniformDensity5.bkmBilinForm`; `diagonalPinchLinear (Fin 5)` | `SpectralJetRankWallExample.wallFamily`: rank `1` at `t = 0`, `3` for `t ≠ 0` (`chiralHodgeDrazinPQSK_bridge`, `wall_length`, `wall_rank`, `parity_does_not_jump`) |
| **`cantorTreePQSKUmbrella n hn`** *(arbitrary depth `n > 0`)* | `InfoGeometry.Physics.DoubledCantorTreeDrazin`, `InfoGeometry.Physics.DoubledCantorJetColimitExtensions`, `InfoGeometry.Canonical.CantorFilteredJetColimit` | `Matrix (Fin (2^n) ⊕ Fin 1) (Fin (2^n) ⊕ Fin 1) ℝ`; `cantorAugP ℝ n`, `cantorAugQ ℝ n` | `synthesis ((cantorAugJetFamily n).W 1) ((cantorAugJetFamily n).N 1)`; `(cantorAugDensity n).bkmBilinForm`; `diagonalPinchLinear` | `cantorAugJetFamily n`: rank `1` at `t = 0`, `n + 1` for `t ≠ 0` (`cantorTree_wall_rank`, `cantorTreePQSK_bridge`, `cantorMatrixDiagram_unique_limit`) |

---

## 5. The Three-Way Souriau–Weyl Entropodynamic Foliation

Formalized in `lean/InfoGeometry/Thermodynamics/SouriauWeylEntropodynamics.lean` (`InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics`) and integrated with both `CoarseGrainedOrbitFibration` modules in `lean/InfoGeometry/Physics/CoarseGrainedSouriauWeylBridge.lean` (`InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge`).

### 5.1 Weyl Gauge Centering & Gibbs–Duhem Contact Condition
For any matrix state `ρ` with `Matrix.trace ρ = 1` and observable `H`:
- **Definition**: `weylCenter ρ H := H - (Matrix.trace (ρ * H)) • (1 : Matrix n n 𝕜)`.
- **Exact Weyl Gauge Invariance (`weylCenter_gauge_invariant`)**:
  `weylCenter ρ (H + c • 1) = weylCenter ρ H`.
- **Gibbs–Duhem Contact Condition (`trace_mul_weylCenter_eq_zero`)**:
  `Matrix.trace (ρ * weylCenter ρ H) = 0`.
- **Commutant Preservation (`weylCenter_commute_of_commute`)**:
  `Commute ρ H → Commute ρ (weylCenter ρ H)`.
- **BKM Compatibility (`trace_densityMatrix_eq_one`, `kuboPair_one_left`, `kuboPair_one_weylCenter_eq_zero`)**:
  For `rho : FaithfulDensityState n`, `kuboPair rho.eigenvalues 1 (weylCenter rho.densityMatrix H) = 0`.

### 5.2 Three-Way Pairwise Orthogonal Foliation
While `CoarseGrainedOrbitFibration` performs a two-way vertical/horizontal splitting into `[A, ρ]` (unitary orbit) and `K_ρ(L_tot)` (centralizer), `SouriauWeylEntropodynamics` refines the centralizer leaf via `weylCenter` into **three pairwise orthogonal leaves**:

| Leaf | Tangent Vector (Real / Complex) | Defining Constraints | Physical / Geometric Meaning |
| :--- | :--- | :--- | :--- |
| **1. Souriau Coadjoint Leaflet** | `V_orb = A * ρ - ρ * A` (real) / `(-Complex.I) • (A * ρ_ℂ - ρ_ℂ * A)` (`verticalOrbitTangent`) | Off-diagonal in eigenbasis of `ρ`; `Tr(V_orb) = 0` | Iso-spectral / iso-entropic unitary coadjoint orbit motion (`[A, ρ]`) |
| **2. Iso-Entropic Horizontal Ray** | `V_iso = K_ρ(L_iso)` (`kuboResponseOp` / `kuboResponseC` / `horizontalBKMTangent`) | `[L_iso, ρ] = 0` and `Tr(ρ * L_iso) = 0` (`L_iso = weylCenter ρ L_tot`) | Iso-entropic (`dS = 0`) modular horizontal charge fluctuations commuting with `ρ` |
| **3. Entropic Dilatation Ray** | `V_dil = K_ρ(L_dil)` (`K_ρ(c • 1) = c • ρ`) | `L_dil = c • 1`, `c = Tr(δρ)` | Normal ray to the Gibbs–Duhem / trace-normalized simplex (`c = 0` iff `Tr(δρ) = 0`) |

**Key Theorems**:
- **Metric Duality**:
  - Real: `densityMetricEntropo_response` proves `densityMetricEntropo rho X (kuboResponseOp rho L) = Matrix.trace (Xᵀ * L)` and `densityMetricEntropo_kuboResponseOp_eq_kuboPair` identifies `densityMetricEntropo rho (kuboResponseOp rho X) (kuboResponseOp rho Y) = kuboPair rho.eigenvalues X Y`.
  - Complex (sesquilinear): `densityMetricC_response` proves `densityMetricC rho X (kuboResponseC rho L) = Matrix.trace (Xᴴ * L)`.
- **Three-Way Orthogonality & Pythagoras**:
  - Real (`entropodynamic_three_way_orthogonality`): `V_orb`, `V_iso`, `V_dil` are pairwise orthogonal in `densityMetricEntropo rho`, `V_orb`, `L_iso`, `L_dil` are pairwise orthogonal in `kuboPair rho.eigenvalues`, and `g_ρ(δρ, δρ) = g_ρ(V_orb, V_orb) + g_ρ(V_iso, V_iso) + g_ρ(V_dil, V_dil)`.
  - Complex (`entropodynamic_three_way_orthogonality_complex`): pairwise orthogonality in both sesquilinear `densityMetricC rho` and `hermitianBKM rho`, plus the Pythagorean identity.
- **Constructive Existence (`entropodynamic_three_way_decomposition`)**: Every `δρ : Matrix n n ℝ` splits constructively as `δρ = [A, ρ] + K_ρ(L_iso) + K_ρ(c • 1)` with `L_iso = weylCenter rho.densityMatrix L_centralizer` and `c = Matrix.trace δρ`.

### 5.3 Coarse-Grained Orbit Fibration Integration (`CoarseGrainedSouriauWeylBridge`)
Without modifying either `Canonical/CoarseGrainedOrbitFibration.lean` or `Physics/CoarseGrainedOrbitFibration.lean`, `InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge` proves:
- **Exact Identification**: `kuboResponse_eq_kuboResponseOp`, `densityMetric_eq_densityMetricEntropo`, `horizontalBKMTangent_eq_kuboResponseC`.
- **Real Orbit-Fibration Foliation (`coarseGrained_entropodynamic_foliation`)**: Wires `orbitGenerator`, `centralizerPart`, `orbitPart`, `inverseResponse`, `kuboResponse`, and `densityMetric` to `weylCenter`, proving `c = Matrix.trace δρ` and `Matrix.trace δρ = 0 → L_dil = 0`.
- **Complex Orbit-Fibration Foliation (`complex_orbit_fibration_entropodynamic_foliation`)**: Wires `verticalOrbitTangent`, `horizontalBKMTangent`, `densityMatC`, `orbitGeneratorC`, and `bkmGradientC` to `weylCenter (densityMatC rho)` with exact orthogonality in trace pairing, `hermitianBKM`, and `densityMetricC`.
- **Diagonal Pinch & Monotonicity (`diagonalPinch_commutes_weylCenter`, `diagonalPinch_mem_weylCenteredSubspace`, `coarseGraining_preserves_isoentropic_monotone`)**: Proves `diagonalPinchLinear` commutes with `weylCenter`, preserves `{X | Matrix.trace (rho.densityMatrix * X) = 0}`, and preserves `coarseGraining_bkm_monotone` and `coarseGraining_ker_nested`.
- **Non-Trivial `2 × 2` Witness (`coarseGrained_souriau_weyl_2x2_witness`)**: For `nonUniformDensity2` (`p = ![1/4, 3/4]`) and `δρ = !![1, 1; 0, 2]`, proves `V_orb = !![0, 1; 0, 0] ≠ 0`, `V_iso = !![1/4, 0; 0, -1/4] ≠ 0`, and `V_dil = !![3/4, 0; 0, 9/4] ≠ 0` with exact pairwise orthogonality and Pythagorean sum.

---

## 6. The Weyl–Berezinian Conformal Anomaly Law

Formalized in Section 3 of `lean/InfoGeometry/Thermodynamics/SouriauWeylEntropodynamics.lean` and linked directly to the repository's Berezinian / supertrace / Jacobi infrastructure:

1. **Graded Operators & Bridges**:
   - `gradedGamma nP nM := Matrix.fromBlocks 1 0 0 (-1)` on `nP ⊕ nM`.
   - `gradedSuperTrace M := Matrix.trace (gradedGamma nP nM * M)`, matching `InfoGeometry.NCG.superTrace` (`gradedSuperTrace_eq_ncg_superTrace`).
   - `gradedBerezinianExp A D := Matrix.det (NormedSpace.exp A) / Matrix.det (NormedSpace.exp D)`, matching `InfoGeometry.NCG.berezinianBlockDiag` (`gradedBerezinianExp_eq_ncg_berezinianBlockDiag`) via `Matrix.det_exp_eq_exp_trace_real`.
   - **Lie-to-Group Identity (`gradedBerezinianExp_eq_exp_superTrace`)**:
     $$\operatorname{Ber}\bigl(\exp(\operatorname{diag}(A, D))\bigr) = \exp\bigl(\operatorname{Str}(\operatorname{diag}(A, D))\bigr),$$
     generalizing `InfoGeometry.GrandUnification.SupertraceBerezinianBridge.berezinianBlockDiag_exp_eq_exp_superTrace` to arbitrary asymmetric `nP ⊕ nM`.
   - **Dimension Identities**: `gradedSuperTrace_one_eq_trace_gamma` (`Str(1) = Tr(Γ) = |nP| - |nM|`) and `gradedSuperTrace_gamma_eq_card_add` (`Str(Γ) = |nP| + |nM|`).

2. **Conformal Anomaly & Cancellation Theorems**:
   - **Gibbs Operator Rescaling (`gibbs_weyl_shift_operator_rescale`)**:
     `NormedSpace.exp ((-β) • (H + c • 1)) = Real.exp (-β * c) • NormedSpace.exp ((-β) • H)`.
   - **Weyl–Berezinian Conformal Anomaly (`weyl_berezinian_conformal_anomaly`)**: Under `H_+ ↦ H_+ + c • 1`, `H_- ↦ H_- + c • 1`,
     $$\operatorname{Ber}\bigl(e^{-\beta(H_+ + c \mathbf{1})}, e^{-\beta(H_- + c \mathbf{1})}\bigr) = e^{-\beta c \operatorname{Str}(\mathbf{1})} \operatorname{Ber}\bigl(e^{-\beta H_+}, e^{-\beta H_-}\bigr).$$
   - **Balanced / SUSY Anomaly Cancellation (`weyl_berezinian_anomaly_vanishes_of_balanced`)**: When `|nP| = |nM|` (`nP = nM = ι`), `Str(1) = 0`, so the graded Gibbs Berezinian is strictly invariant under uniform Weyl shifts `H ↦ H + c • 1`.
   - **Chiral Weyl-Shift Anomaly (`chiral_weyl_shift_berezinian_anomaly`)**: Under axial shifts `H_+ ↦ H_+ + c • 1`, `H_- ↦ H_- - c • 1`, the anomaly factor becomes `Real.exp (-β * c * gradedSuperTrace (gradedGamma nP nM))` with `Str(Γ) = |nP| + |nM|`.
   - **Unbalanced Non-Trivial Witness (`weyl_berezinian_unbalanced_witness`)**: On `Fin 2 ⊕ Fin 1` (`β = 1`, `c = 1`) with non-diagonal `H_P = !![1, 1; 0, 2]` and `H_M = !![3]`, the anomaly factor is `Real.exp (-1) ≠ 1`.

3. **Arithmetic & Partition-Function Counterparts**:
   - `InfoGeometry.Thermodynamics.SouriauWeylPartitionDatum` (`partitionFunction_is_zeta_product`, `weyl_cancellation_holds`) in `lean/InfoGeometry/Thermodynamics/SouriauWeylPartitionBridge.lean`.
   - `InfoGeometry.Physics.SouriauWeilFaithfulnessBridge` (`bkmInnerProduct_eq_kuboPair`, `modular_kuboMori_bernoulli_todd_unification`, `primeGibbs_hermitianBKM_eq_susceptibility`) in `lean/InfoGeometry/Physics/SouriauWeilFaithfulnessBridge.lean`.

---

## 7. Complete Module & Symbol Inventory

| File Path (relative to repo root) | Lean Namespace(s) | Key Verified Declarations |
| :--- | :--- | :--- |
| `lean/InfoGeometry/Synthesis/UnifiedPQSKUmbrella.lean` | `InfoGeometry.Synthesis.UnifiedPQSKUmbrella` | `PQAlgebraicSplit`, `UnifiedPQSKUmbrella`, `StratifiedPQSKUmbrella`, `kinematics_quotient_synthesis`, `submersion_orthogonal_splitting`, `peirce_maurer_cartan_obstruction`, `wall_crossing_rank_stratification`, `unified_PQSK_master_theorem`, `pauliONeillPQSKUmbrella`, `coarseGrainedONeillPQSKUmbrella`, `ofDiagonalSplit`, `modularSolderingPQSKUmbrella`, `chiralHodgeDrazinPQSKUmbrella`, `cantorTreePQSKUmbrella` |
| `lean/InfoGeometry/Thermodynamics/SouriauWeylEntropodynamics.lean` | `InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics` | `weylCenter`, `weylCenter_gauge_invariant`, `trace_mul_weylCenter_eq_zero`, `kuboResponseOp`, `densityMetricEntropo`, `entropodynamic_three_way_orthogonality`, `entropodynamic_three_way_decomposition`, `densityMatC`, `kuboResponseC`, `densityMetricC`, `entropodynamic_three_way_orthogonality_complex`, `gradedGamma`, `gradedSuperTrace`, `gradedBerezinianExp`, `gibbs_weyl_shift_operator_rescale`, `weyl_berezinian_conformal_anomaly`, `weyl_berezinian_anomaly_vanishes_of_balanced`, `chiral_weyl_shift_berezinian_anomaly`, `weyl_berezinian_unbalanced_witness` |
| `lean/InfoGeometry/Physics/CoarseGrainedSouriauWeylBridge.lean` | `InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge` | `kuboResponse_eq_kuboResponseOp`, `densityMetric_eq_densityMetricEntropo`, `horizontalBKMTangent_eq_kuboResponseC`, `coarseGrained_entropodynamic_foliation`, `complex_orbit_fibration_entropodynamic_foliation`, `diagonalPinch_commutes_weylCenter`, `coarseGraining_preserves_isoentropic_monotone`, `coarseGrained_souriau_weyl_2x2_witness` |
| `lean/InfoGeometry/Canonical/ONeillPeirceSubmersion.lean` | `InfoGeometry.Canonical.ONeillPeirceSubmersion` | `ONeillPeirceSplit`, `oneillATensor`, `oneillLiftHolonomy_eq_vertical_commutator_defect`, `oneillBaseSectionalCurvature`, `HermitianONeillPeirceSplit`, `projTangent_peirce`, `grassmannCurvature_eq_peirce`, `oneill_and_grassmann_factorization`, `pauliONeillSplit`, `oneill_pauli_witness_norms` |
| `lean/InfoGeometry/Canonical/CoarseGrainedONeillPeirceBridge.lean` | `InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge` | `centralizerProjMatrix`, `orbitVerticalProjMatrix`, `densityCentralizerONeillSplit`, `adSuperOp`, `hermitianLiouvillian`, `skewHermitianLiouvillian`, `centralizer_orbit_oneill_duality`, `centralizer_orbit_oneill_norm_duality`, `adSuperOp_mulVec_eq_comm` |
| `lean/InfoGeometry/Canonical/CoarseGrainedOrbitFibration.lean` | `InfoGeometry.Canonical.CoarseGrainedOrbitFibration` | `OrthogonalCoarseGraining`, `nested_kernel`, `centralizerPart`, `orbitPart`, `orbitGenerator`, `kuboResponse`, `inverseResponse`, `densityMetric`, `horizontal_score_commutes`, `orbit_bkm_decomposition` |
| `lean/InfoGeometry/Physics/CoarseGrainedOrbitFibration.lean` | `InfoGeometry.Physics.CoarseGrainedOrbitFibration` | `densityMatC`, `verticalOrbitTangent`, `horizontalBKMTangent`, `orbitGeneratorC`, `bkmGradientC`, `tangent_vertical_horizontal_decomp_eq`, `CoarseGrainingMap`, `diagonalPinchLinear`, `CoarseGrainingMap.diagonalPinch`, `coarseGraining_bkm_monotone`, `coarseGraining_ker_nested` |
| `lean/InfoGeometry/Canonical/CantorFilteredJetColimit.lean` | `InfoGeometry.Canonical` | `CantorJetTower`, `cantorUniqueInfinity`, `cantorUniqueInfinity_universal` |
| `lean/InfoGeometry/Physics/DoubledCantorTreeDrazin.lean` | `InfoGeometry.Physics` | `bitWeight`, `IsCantorStep`, `cantorΓ`, `cantor_d`, `cantor_δ`, `cantorD`, `cantorD_pow_succ_zero`, `cantorD_pow_n_corner` |
| `lean/InfoGeometry/Physics/DoubledCantorJetColimitExtensions.lean` | `InfoGeometry.Physics.DoubledCantorJetColimitExtensions` | `cantorMatrixEmbed`, `cantorMatrixDiagram`, `cantorMatrixDiagram_unique_limit`, `cantorAugP`, `cantorAugQ`, `cantorAugΓ`, `cantorAugN`, `cantorAugPeirceCurvature`, `cantorAugSeed`, `cantorAugSeed_mul_pow_succ_zero`, `cantorAugSeed_mul_pow_n_ne_zero` |
| `lean/InfoGeometry/Physics/ChiralHodgeDiracDrazinBerezinianBridge.lean` | `InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge` | `squareDrazin`, `square_stable`, `ChiralHodgeDrazinTriple`, `ChiralHodgeDrazinTriple.hodgeLaplacian_drazin_split`, `ChiralHodgeDrazinTriple.projector_split`, `ChiralHodgeDrazinTriple.index_localization`, `ChiralHodgeDrazinTriple.chiral_hodge_dirac_drazin_peirce_bridge` |
| `lean/InfoGeometry/Physics/ChiralHodgeDrazinBerezinianJetExample.lean` | `InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample` | `triple`, `P`, `Q`, `N`, `W`, `A`, `B`, `triple_P`, `triple_Q`, `triple_N`, `curvature_W`, `graded_second_nonzero`, `graded_triple_pole` |
| `lean/InfoGeometry/Physics/ModularSynthesisSoldering.lean` | `InfoGeometry.Physics.ModularSynthesisSoldering` | `bkmPullbackMetric`, `solderingQuotientMap`, `bkmPhaseSoldering`, `EquivariantSynthesis`, `LieIntertwiner`, `orthogonalTransportPseudoinverse`, `observableProjector_orthogonal_transport`, `observableProjector_preserves_gram` |
| `lean/InfoGeometry/Canonical/SynthesisBerezinianWeilBridge.lean` | `InfoGeometry.Canonical` | `weil_positivity_iff_scheme_trivial_involution`, `scheme_trivial_involution_implies_eq_id_of_transverse` |
| `lean/InfoGeometry/Physics/SynthesisBerezinianWeilBridge.lean` | `InfoGeometry.Physics.SynthesisBerezinianWeilBridge` | `zeroSumSubspace`, `conditional_bkm_positivity`, `conditional_twisted_weil_zeroSum`, `IsPosDefMetric`, `no_posMetric_of_radical_ne_zero`, `gradedBerezinian`, `gradedBerezinian_blockDiag`, `chiral_bkm_gram_blockDiag_berezinian`, `chiral_berezinian_pin_bridge`, `KolmogorovPreHilbert`, `KolmogorovHilbertSpace`, `kolmogorovGNSMap`, `kolmogorovGNSMap_ker_eq_synthesis_ker` |
| `lean/InfoGeometry/Canonical/SynthesisQuotientGeometry.lean` | `InfoGeometry.Canonical.SynthesisQuotientGeometry` | `pullback`, `quadratic_zero_iff`, `pullback_ker_eq`, `quotientInclusion`, `quotientInclusion_injective`, `quotientMetric`, `quotientMetric_pos` |
| `lean/InfoGeometry/Canonical/EquivariantSpectralJetBundleChernWeil.lean` | `InfoGeometry.Canonical`, `InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil` | `InfoGeometry.Canonical.projectorCurvatureForm`, `InfoGeometry.Canonical.trace_projectorCurvatureForm_gauge_invariant`, `InfoGeometry.Canonical.projected_chern_weil_bianchi`, `InfoGeometry.Canonical.witnessJetFamily`; `synthesis`, `ExactOrder`, `exactOrder_unique`, `jetRealization`, `cyclicRange_finrank`, `SpectralJetFamily`, `degeneracy_mono`, `stratum`, `strata_disjoint`, `stratum_cover`, `rank_at_stratum` |
| `lean/InfoGeometry/Canonical/ProjectorChernWeilBianchi.lean` | `InfoGeometry.Canonical.ProjectorChernWeilBianchi` | `comm`, `curvature`, `oneillIntegrability`, `oneill_peirce_maurer_cartan_correspondence`, `chern_weil_bianchi`, `chern_weil_trace_bianchi` |
| `lean/InfoGeometry/Physics/SpectralJetRankWallExample.lean` | `InfoGeometry.Physics.SpectralJetRankWallExample` | `wallFamily`, `wall_length`, `wall_rank`, `parity_does_not_jump` |
| `lean/InfoGeometry/Physics/SynthesisUniversalQuotient.lean` | `InfoGeometry.Physics.SynthesisUniversalQuotient` | `synthesisLinear`, `synthesisQuotientEquiv`, `bkmFactor`, `bkm_gram_factor`, `ker_bkm_gram_eq_ker_synthesis`, `cyclic_scheme_synthesis_grassmannian_correspondence` |
| `lean/InfoGeometry/Canonical/SynthesisGrassmannianBundle.lean` | `InfoGeometry.Canonical` | `SusceptibilitySynthesisFrame`, `SusceptibilitySynthesisFrame.grassmannProj`, `SusceptibilitySynthesisFrame.radicalProj`, `grassmann_maurer_cartan_curvature` |
| `lean/InfoGeometry/Physics/SynthesisGrassmannianBundle.lean` | `InfoGeometry.Physics.SynthesisGrassmannianBundle` | `Grassmannian`, `CertifiedGramPseudoinverse`, `bkmWeightedFrame`, `grassmannianCurvature`, `susceptibility_chiralHodge_commutator_bridge` |
| `lean/InfoGeometry/Canonical/SynthesisProjectorCurvature.lean` | `InfoGeometry.Canonical.SynthesisProjectorCurvature` | `SynthesisCertificate`, `observableProjector`, `projectorCurvature`, `projector_curvature_peirce`, `curvature_is_compression_defect` |
| `lean/InfoGeometry/Canonical/DrazinCyclicModule.lean` | `InfoGeometry.Canonical.DrazinCyclicModule` | `synthesis`, `annihilator`, `ExactOrder`, `annihilator_eq_power`, `minimal_coefficients_injective` |
| `lean/InfoGeometry/Physics/DrazinCyclicModule.lean` | `InfoGeometry.Physics.DrazinCyclicModule` | `seed`, `chiralSynthesis`, `polyEval`, `relAnnihilator`, `cyclicQuotientEquivRange`, `minAnnihilatingOrder`, `simplicialThreeTensor` |
| `lean/InfoGeometry/Canonical/SpectralJetScheme.lean` | `InfoGeometry.Canonical.SpectralJetScheme` | `jetIdeal`, `JetAlgebra`, `jetScheme`, `shiftedJetScheme`, `synthesis_ker_eq_jetIdeal`, `jetRealization`, `cyclicRange_finrank`, `GrassmannPoint` |
| `lean/InfoGeometry/Physics/SpectralJetScheme.lean` | `InfoGeometry.Physics.SpectralJetScheme` | `JetAlgebra`, `jetGenerator`, `isLocalRing_jetAlgebra`, `krylovSynthesis`, `cyclic_scheme_synthesis_iso`, `crtComplexJetAlgEquiv`, `shiftedRadical` |
| `lean/InfoGeometry/Canonical/KuboMoriBogoliubovPositiveForm.lean` | `KuboMoriBogoliubov.FaithfulDensityState` | `bkmInnerProduct_pos`, `bkmBilinForm`, `bkmBilinForm_isSymm`, `bkmBilinForm_pos`, `bkmBilinForm_one_left` |
| `lean/InfoGeometry/Canonical/FiniteTomitaKuboMori.lean` | `InfoGeometry.Canonical.FiniteTomitaKuboMori` | `kuboAction`, `kuboPair`, `kubo_commuting`, `kubo_pair_symm`, `kubo_pair_positive`, `kubo_gibbs_covariance`, `kubo_gibbs_massieu_hessian` |
| `lean/InfoGeometry/Canonical/HermitianBKMSynthesis.lean` | `InfoGeometry.Canonical.HermitianBKMSynthesis` | `reMatrix`, `imMatrix`, `realBKM`, `hermitianBKM`, `hermitian_eq_trace`, `kuboAction`, `kuboAction_mul_right`, `orthogonal_right_support` |
| `lean/InfoGeometry/NCG/BerezinianSuperdeterminant.lean` | `InfoGeometry.NCG` | `berezinianBlockDiag`, `berezinianSchur`, `Gamma`, `superTrace`, `superTrace_blockDiag_eq` |
| `lean/InfoGeometry/GrandUnification/SupertraceBerezinianBridge.lean` | `InfoGeometry.GrandUnification.SupertraceBerezinianBridge` | `berezinianBlockDiag_exp_eq_exp_superTrace` |
| `lean/InfoGeometry/Analysis/GradedExponentialTrace.lean` | `InfoGeometry.Analysis.GradedExponentialTrace` | `exp_fromBlocks_zero_zero`, `rectangular_exponential_trace_difference` |
| `lean/InfoGeometry/Canonical/MatrixDetExpTraceJacobi.lean` | `InfoGeometry.Canonical.MatrixDetExpTraceJacobi`, `Matrix` | `Matrix.det_exp_eq_exp_trace`, `Matrix.det_exp_eq_exp_trace_real` |
| `lean/InfoGeometry/Thermodynamics/SouriauWeylPartitionBridge.lean` | `InfoGeometry.Thermodynamics` | `SouriauWeylPartitionDatum`, `SouriauWeylPartitionDatum.partitionFunction_is_zeta_product`, `SouriauWeylPartitionDatum.weyl_cancellation_holds` |
| `lean/InfoGeometry/Physics/SouriauWeilFaithfulnessBridge.lean` | `InfoGeometry.Physics.SouriauWeilFaithfulnessBridge` | `bkmInnerProduct_eq_kuboPair`, `modular_kuboMori_bernoulli_todd_unification`, `primeGibbs_hermitianBKM_eq_susceptibility` |

---

## 8. Reproducible Verification & Axiom Audit Commands

All Lean builds and elaboration audits in `/home/goutev/repos/info-geometry-lean-v4.36.0` MUST use the repository-locked wrappers (never raw `lake build` or `lake clean`):

### 1. Locked Incremental Lake Build
```bash
cd /home/goutev/repos/info-geometry-lean-v4.36.0
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics \
  InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge \
  InfoGeometry.Synthesis.UnifiedPQSKUmbrella
```

### 2. Locked File-Level Elaboration (`run_locked_lean.py`)
```bash
cd /home/goutev/repos/info-geometry-lean-v4.36.0
python3 tools/infra/run_locked_lean.py --wait-for-build-lock \
  lean/InfoGeometry/Thermodynamics/SouriauWeylEntropodynamics.lean \
  lean/InfoGeometry/Physics/CoarseGrainedSouriauWeylBridge.lean \
  lean/InfoGeometry/Synthesis/UnifiedPQSKUmbrella.lean
```

### 3. Lexical Closure & Debt Scan (`axiom_audit.py`)
```bash
cd /home/goutev/repos/info-geometry-lean-v4.36.0
python3 tools/infra/axiom_audit.py --fail-on-gaps
```

### 4. Kernel Axiom Transitivity Audit (`#print axioms` via `lake --no-build env lean --stdin`)
```bash
cd /home/goutev/repos/info-geometry-lean-v4.36.0
lake --no-build env lean --stdin <<'EOF'
import InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
import InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge
import InfoGeometry.Synthesis.UnifiedPQSKUmbrella

#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.unified_PQSK_master_theorem
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.pauliONeill_wall_rank
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.coarseGrainedONeill_wall_length
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.modularSolderingPQSK_bridge
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.chiralHodgeDrazinPQSK_bridge
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.cantorTree_wall_rank
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter_gauge_invariant
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.trace_mul_weylCenter_eq_zero
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.entropodynamic_three_way_orthogonality
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.entropodynamic_three_way_decomposition
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weyl_berezinian_conformal_anomaly
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGrained_entropodynamic_foliation
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.complex_orbit_fibration_entropodynamic_foliation
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGrained_souriau_weyl_2x2_witness
EOF
```
Every audited theorem above depends solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx` and zero custom axioms.
