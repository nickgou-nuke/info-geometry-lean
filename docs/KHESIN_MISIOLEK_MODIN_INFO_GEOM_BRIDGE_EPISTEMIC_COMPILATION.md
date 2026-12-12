# Epistemic Compilation Ledger & Causal Poset: Khesin–Misiołek–Modin (`arXiv:2411.03265v1`) Owner-Aligned Bridge

Follows [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md) and [`docs/REPO_DEEP_SEARCH_PROTOCOL.md`](REPO_DEEP_SEARCH_PROTOCOL.md).

> **Sibling & Workspace Separation Note:** This ledger certifies the refactored owner-aligned bridge [`lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean). Independently created sibling documents and Lean drafts in this workspace — including [`docs/KHESIN_MISIOLEK_MODIN_2411_03265_EPISTEMIC_COMPILATION.md`](KHESIN_MISIOLEK_MODIN_2411_03265_EPISTEMIC_COMPILATION.md), [`lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeometryBridge.lean`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeometryBridge.lean), [`lean/InfoGeometry/Canonical/KhesinMisiolekModinInformationGeometryBridge.lean`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInformationGeometryBridge.lean), and the three Quadrangle modules — were preserved untouched to avoid cross-session write races.

---

## 0. Source Provenance, Retrieval Coverage, & Deep-Search Existing Owners

### 0.1 Source Specification & Optional Retrieval Context (`retrieval_context_only`)
- **Monograph:** Boris Khesin, Gerard Misiołek, and Klas Modin, *Information geometry of diffeomorphism groups*, `arXiv:2411.03265v1 [math.DG]` (5 Nov 2024), 88 pp. (`/home/goutev/Downloads/collection_for_formalization/2411.03265v1.pdf`, `1,264,597` bytes).
  - **Observed TOC:** Ch. 1 Intro (p. 1), Ch. 2 Infinite dimensional manifolds (`2.1` Fréchet p. 5, `2.2` Tame category p. 11), Ch. 3 Diffeomorphism groups and quotients (`3.1` p. 17, `3.2` p. 18, `3.3` p. 21), Ch. 4 Riemannian structures (`4.1` Euler–Arnold p. 25, `4.2` Submersions p. 27, `4.3` Hamiltonian p. 29, `4.4` Camassa–Holm p. 32, `4.5` Optimal transport / Wasserstein p. 35), Ch. 5 Infinite dim Fisher–Rao (`5.1` $\dot{H}^1$ p. 37, `5.2` Info metric p. 38, `5.3` Square root map p. 42, `5.4` Fisher–Rao on `Dens(M)` p. 43), Ch. 6 Fisher–Rao geodesics (`6.1` Integrability p. 47, `6.2` Metric space p. 50, `6.3` Descending metrics p. 52, `6.4` Polar factorization p. 58, `6.5` Entropy / Fisher info p. 60, `6.6` Sasaki–FR & Madelung p. 62), Ch. 7 Amari–Chentsov connections (`7.1` p. 69, `7.2` Hessian p. 73, `7.3` Geometry p. 73), App. A Sobolev completions (pp. 75–78), Bibliography (p. 79).
- **Alexandria PDF DAG-Brain (`:8538/alexandria_dag_brain`, `retrieval_context_only`):** Monograph ingested as `doc_a34d7d01c2d4e584c17a` (e.g., `chunk_e3c7106280e8b418` in bibliography). Used solely for navigation/provenance; never proof authority.

### 0.2 Live ArangoDB Lean DAG (`:8530/infogeometry`) & Raw InfoTree Bounded Coverage
- **ArangoDB Lean DAG snapshot (`decls_g_gen_20261124_235521`, `379,783` declarations / `2,645,807` edges):** Navigation cluster counts observed for KMM-related themes:
  - `fisher_rao_hellinger`: `229` decls across `32` modules (`FisherRaoAitchisonKanBridge`, `MatrixSymmetricConeFisherRao`, `FiniteFisherRaoSquareRoot`, `PoincareFisherRao`, `FisherRaoMadelungIsometry`, `FiniteFisherRaoBhattacharyya`, `SouriauFisherRaoMetric`, `CartanFisherRaoIdentification`).
  - `madelung_fubini_sasaki`: `2,272` decls across `125` modules (`SouriauMetriplecticOptimalTransport`, `MadelungScaleQuantum`, `MadelungBohmFisherOctonionPotential`, `MadelungChiralEvolutionBridge`, `BuresWassersteinKMSCost`, `BohmianCuntzHolomovementPoset`, `FiniteMadelungTomitaQuantization`, `PolarizedMadelungBridge`).
  - `submersion_spd_gaussian`: `1,905` decls across `141` modules (`SouriauKillingLipschitzBridge`, `SLnInformationBundleIwasawaTriad`, `IwasawaCuntzKleinWeakBridge`, `DoubledMinkowskiManifoldYangMillsPDE`, `SimplexPrincipalBundleIwasawa`, `ComplexSL2IwasawaAndHyperbolicPolar`, `IwasawaAnalyticityLock`, `KANIwasawaSplitPeirceDiracBridge`).
  - `hunter_saxton_amari_alpha`: `1,539` decls across `80` modules (`AmariSouriauThermodynamicGauge`, `AmariParaKahlerOperatorLiftAlphaCliffordPoset`, `ChentsovMetricInvariance`, `AmariZetaSimplex`, `WillertonIsbellAmariDuality`, `DuallyFlatThermodynamics`, `ChentsovUniqueness`, `AmariParaKahlerConnectionSumDiffPoset`).
  - `diff_sdiff_hodge_logjac`: `1,077` decls across `165` modules (`RestrictedVolumeCharacter`, `HodgeHelmholtzKreinDecomposition`, `ThreeModeCARHodgeLaplacianBridge`, `GraphHodgeDiracColimit`, `HodgeDiracLaplacianBridge`, `HodgeKreinSuperLaplacian`, `SDiffCoadjointHelicityCasimir`, `BeltramiSobolevStability`).
  - `monodromy_helical_kahler`: `4,373` decls across `170` modules (`ZornNambuDeRhamDiracKahlerPoset`, `HestenesKahler`, `SplitOctonionParaKahlerNullCone`, `ParaHyperkahlerHodgeDecompositionBridge`, `ParaKahler55PositiveGrassmannianCantorBridge`, `HelicalCovering`).
- **Raw InfoTree bounded coverage (`raw_infotree_roots_*` on `:8530/infogeometry`):** Only `lean.DAG.Basic` (`17` roots, `3,172` nodes) and `lean.InfoGeometry.Exceptional.CFSGPort.MatrixInverseTranspose` (`9` roots, `566` nodes) were ingested; `0` KMM/InfoGeometry modules were present in Raw InfoTree at inspection time.

### 0.3 Existing Repository Owners Reused After Source Deep Search
Following [`docs/REPO_DEEP_SEARCH_PROTOCOL.md`](REPO_DEEP_SEARCH_PROTOCOL.md), `KhesinMisiolekModinInfoGeomBridge.lean` explicitly imports and reuses these checked-in owners rather than duplicating definitions:

| Mathematical Component | Existing Repo Owner & Declarations | How `KhesinMisiolekModinInfoGeomBridge.lean` Connects |
|---|---|---|
| Constructive operatorial Killing & `ConstructiveMat2 R` trace centralizer | [`NoncommutativeOperatorErlangenGrothendieckBridge.lean`](../lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenGrothendieckBridge.lean), [`NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean`](../lean/InfoGeometry/Canonical/NoncommutativeOperatorErlangenWeylJaynesInstantiations.lean) (`IsOperatorialKillingField`, `ConstructiveMat2`, `mat2TraceLinearMap`, `mem_stateCentralizer_mat2Trace`) | Builds `kmmMat2Metric` and `mat2FrobeniusInner` on `ConstructiveMat2 R` (`mat2_skew_innerDeriv_isOperatorialKilling` at L219) |
| Congruence-invariant Fisher–Rao metric on $\mathrm{SPD}_n$ | [`MatrixSymmetricConeFisherRao.lean`](../lean/InfoGeometry/Architecture/MatrixSymmetricConeFisherRao.lean) (`fisherRaoMetric`, `fisherRaoMetric_symm`) | Defines `kmmMatrixDescendingMetric u v := fisherRaoMetric 1 (u + uᵀ) (v + vᵀ)` (L437) and proves Prop. 6.16 `ad_ξ` skew-adjointness (`kmm_prop616_matrix_descent`, L455) |
| Finite `2 × 2` symmetric/skew Frobenius pairing | [`QuantumGeometricTensorEREPRBerry.lean`](../lean/InfoGeometry/QuantumContext/QuantumGeometricTensorEREPRBerry.lean#L39-L83) (`FiniteMatrixSymmetricSkew.frobeniusPairing`, `symmetric_skew_frobenius_pairing_zero`) | Proves `frobeniusInner_fin2_eq_owner` (L526) & `frobeniusInner_fin2_symm_skew_bridge` (L533) specializing the general `n × n` Otto / Bures–Wasserstein Frobenius submersion |
| Amari $\alpha$-connection conjugacy | [`AmariChentsovDualConnections.lean`](../lean/InfoGeometry/Modular/AmariChentsovDualConnections.lean#L41-L180) (`DualConnectionManifold`, `alphaConnection`, `alpha_connection_duality`) | Proves choice-free `[Field K]` (`char ≠ 2`) `amari_alpha_dual_connection` (L381) and `amari_alpha_dual_connection_recovers_owner` (L542) |
| Finite Bhattacharyya & Fisher–Rao distance | [`FiniteFisherRaoBhattacharyya.lean`](../lean/InfoGeometry/Physics/FiniteFisherRaoBhattacharyya.lean#L17-L120) (`PositiveDist`, `bhattacharyyaOverlap`, `fisherRaoDistance`) | Bridged directly to `SouriauHellinger.hellingerDistanceSq` (L590, L613) |
| Hellinger squared distance | [`SouriauHellingerSquareRootBridge.lean`](../lean/InfoGeometry/Canonical/SouriauHellingerSquareRootBridge.lean#L19-L61) (`SouriauHellinger.hellingerDistanceSq`) | Reused directly (duplicate local definition deleted); proved `hellingerDistanceSq_comm`, `hellingerDistanceSq_eq_two_one_sub_bhattacharyya`, `hellingerDistanceSq_eq_four_sin_sq_quarter_fisherRao` (L580–L613) |
| Projective Fubini–Study QGT & normalized state | [`QGT.lean`](../lean/InfoGeometry/QuantumGeometry/Projective/QGT.lean#L57-L75) (`NormalizedState`, `QGT`, `fubiniStudyMetric`) | Instantiates `madelungNormalizedState` (L694) & `madelungTangentOp` (L712) in `EuclideanSpace ℂ ι`; proves `qgt_fubiniStudyMetric_madelung_eq_weighted` (L768) & `c = 1/2` vs `c = 1` specializations |
| Madelung log-density second derivative identity | [`MadelungLogDensityCalculus.lean`](../lean/InfoGeometry/Algebra/MadelungLogDensityCalculus.lean#L71-L85) (`sqrt_density_curvature`) | Applied directly to prove KMM eq. `(6.7)` in `kmm_eq67_from_madelungLogDensityCalculus` (L1011) |
| Bures–Wasserstein / KMS / SLD abstract & finite matrix owners (context/related) | [`BuresWassersteinKMSCost.lean`](../lean/InfoGeometry/Thermo/BuresWassersteinKMSCost.lean), [`SouriauBuresWassersteinBridge.lean`](../lean/InfoGeometry/Canonical/SouriauBuresWassersteinBridge.lean), [`QuantumRetrodictionInformationGeometry.lean`](../lean/InfoGeometry/Physics/QuantumRetrodictionInformationGeometry.lean), [`CsiszarAlphaDivergenceAndChentsovMonotonicity.lean`](../lean/InfoGeometry/InformationGeometry/CsiszarAlphaDivergenceAndChentsovMonotonicity.lean) | Audited in deep search; Bures `n × n` Frobenius submersion lifts cleanly alongside `fisherRaoMetric` without duplicating their distance-cost or Csiszár divergence layers |

---

## 1. Epistemic Classification Ledger (Ch. 1–7 & App. A)

Epistemic labels strictly follow [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md):
`[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_2_conditional]`, `[bucket_3_open_debt]`, `[countermodel_found]`.

### 1.1 Atomic Claims Verified or Bridged in Lean

| Claim ID | Monograph Reference & Statement | Label | Lean Owner & Line | Exact Hypotheses / Scope |
|---|---|---|---|---|
| `KMM-C1` | Prop. 4.8 & Prop. 6.16 (`2×2` constructive core): `kmmMat2Metric u v := tr((u + uᵀ)(v + vᵀ))` is symmetric and `ad_ξ` (`ξᵀ = -ξ`) is skew-adjoint (`IsOperatorialKillingField`) | `[kernel_verified]` | [`kmmMat2Metric`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L132), [`kmmMat2Metric_killing_of_skew`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L189), [`mat2_skew_innerDeriv_isOperatorialKilling`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L219) | Arbitrary `[CommRing R]`; **0 `Classical.choice`** (`[propext, Quot.sound]`) |
| `KMM-C2` | Right `O(2)` Frobenius Killing invariance (`⟨X Ω, Y⟩_F + ⟨X, Y Ω⟩_F = 0`), `2 * ⟨S A, A Ω⟩_F = 0` horizontality, and Bures–Wasserstein Lyapunov descent `⟨S_U A, S_V A⟩_F = tr(S_U S_V (A Aᵀ))` | `[kernel_verified]` | [`mat2FrobeniusInner`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L232), [`mat2FrobeniusInner_right_killing_of_skew`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L237), [`mat2FrobeniusInner_horiz_vert_two_mul_eq_zero`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L260), [`mat2FrobeniusInner_horiz_eq_bures_lyapunov`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L288) | Arbitrary `[CommRing R]`; **0 `Classical.choice`** (`[propext, Quot.sound]`); factor `2` retained in horizontality to include `char R = 2` |
| `KMM-C3` | Ch. 7 Thm. 7.7 constructive Hölder conjugacy `1 / p(α) + 1 / q(α) = 1` for `p(α) = 2/(1-α)`, `q(α) = 2/(1+α)`, and eq. `(2.10)/(7.9)` Amari `α`-connection metric duality | `[kernel_verified]` | [`holderP`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L306), [`holderP_inv_add_holderQ_inv`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L342), [`amari_alpha_dual_connection`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L381) | Arbitrary `[Field K]` with `(2 : K) ≠ 0`, `1 - α ≠ 0`, `1 + α ≠ 0`; **0 `Classical.choice`** (`[propext, Quot.sound]`) |
| `KMM-C4` | General `GL(n, ℝ) → SPD_n` Prop. 6.16 (`QR` / Fisher–Rao) submersion descent: `ad_ξ` skew-adjointness for `fisherRaoMetric 1 (u + uᵀ) (v + vᵀ)` | `[kernel_verified]` | [`kmmMatrixDescendingMetric`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L437), [`kmm_prop616_matrix_descent`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L455) | Finite `[Fintype n]` real matrices `Matrix n n ℝ`; `[propext, Classical.choice, Quot.sound]` |
| `KMM-C5` | Dual submersion on `GL⁺(n, ℝ) → SPD_n`: Otto / Bures–Wasserstein flat Frobenius `⟨X, Y⟩_F = tr(Xᵀ Y)` right `O(n)` Killing invariance, `Sym(n)·A ⟂ A·𝔰𝔬(n)` horizontality (`⟨S A, A Ω⟩_F = 0`), and Lyapunov descent to `tr(S_U S_V (A Aᵀ))`, plus `Fin 2` bridge | `[kernel_verified]` | [`frobeniusInner`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L474), [`frobeniusInner_right_killing_of_skew`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L480), [`frobeniusInner_horiz_vert_eq_zero`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L491), [`frobeniusInner_horiz_eq_bures_metric`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L516), [`frobeniusInner_fin2_eq_owner`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L526), [`frobeniusInner_fin2_symm_skew_bridge`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L533) | Finite `[Fintype n]` `Matrix n n ℝ`; bridges cleanly to `FiniteMatrixSymmetricSkew.frobeniusPairing` & `symmetric_skew_frobenius_pairing_zero` |
| `KMM-C6` | `DualConnectionManifold` recovery: `amari_alpha_dual_connection` instantiates `AmariChentsovDualConnections.alphaConnection` duality over `ℝ` | `[kernel_verified]` | [`amari_alpha_dual_connection_recovers_owner`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L542) | Arbitrary `[AddCommGroup V] [Module ℝ V]` & `DualConnectionManifold V` |
| `KMM-C7` | Ch. 6 Thm. 6.8 & Cor. 6.11–6.12: `SouriauHellinger.hellingerDistanceSq P.p Q.p = 2 (1 - BC(P, Q)) = 4 sin²(dist_FR(P, Q) / 4)` | `[kernel_verified]` | [`hellingerDistanceSq_comm`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L580), [`hellingerDistanceSq_eq_two_one_sub_bhattacharyya`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L590), [`hellingerDistanceSq_eq_four_sin_sq_quarter_fisherRao`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L613) | Finite `PositiveDist D` (`0 < D` for Cor. 6.12); reuses `SouriauHellinger.hellingerDistanceSq` |
| `KMM-C8` | Ch. 6.6 Thm. 6.29 & Phase Convention Lock: `QuantumGeometry.Projective.fubiniStudyMetric` on `madelungNormalizedState c` equals `∑ ((1/4)(ρ̇_i/ρ_i)² + c² θ̇_i²) ρ_i` (`c = 1/2` gives KMM eq. `6.25` verbatim; `c = 1` gives KMM eq. `6.22` weight `1`) | `[kernel_verified]` | [`madelungNormalizedState`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L694), [`madelungTangentOp`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L712), [`qgt_fubiniStudyMetric_madelung_eq_weighted`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L768), [`qgt_fubiniStudyMetric_madelung_half_eq_sasaki`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L838), [`qgt_fubiniStudyMetric_madelung_one_eq`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L856) | Finite `[Fintype ι]`, `∀ i, 0 < ρ i`, `∑ ρ_i = 1`, `∑ ρ̇_i = 0`, Hopf gauge `∑ θ̇_i ρ_i = 0` (eq. 6.24) |
| `KMM-C9` | Second-order Madelung `ψ̈` geodesic `HasDerivAt` calculus: polar second derivative `[(r'' - r φ'²) + i(2 r' φ' + r φ'')] e^{iφ}`, automatic conservation of Hopf horizontality `d/dt ∑ r_k² φ'_k = 0`, flat-cone energy conservation `E = 0`, and unit-sphere Lagrange multiplier `E = ∑ |ψ̇_k|²` | `[kernel_verified]` | [`hasDerivAt_polarWave`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L886), [`hasDerivAt_polarWave_second`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L911), [`polarWave_second_add_E_eq`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L964), [`hasDerivAt_rho_mul_phaseDeriv`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L976), [`hopf_horizontality_deriv_eq_zero`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L992), [`flat_cone_energy_deriv_eq_zero`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1045), [`unit_sphere_second_deriv_mass`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1097), [`unit_sphere_lagrange_multiplier_eq_energy`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1122) | Pointwise `HasDerivAt` hypotheses on finite `[Fintype ι]` parameter curves `t : ℝ` |
| `KMM-C10` | KMM eq. `(6.7)` log-density acceleration `u̇ + (1/2) u² - 2 φ̇² = -2 E` via `MadelungLogDensityCalculus.sqrt_density_curvature` and coordinate form | `[kernel_verified]` | [`kmm_eq67_from_madelungLogDensityCalculus`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1011), [`kmm_eq67_logDensity_accel`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1026), [`kmm_eq67_zero_phase`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean#L1035) | Reuses `InfoGeometry.Algebra.MadelungLogDensityCalculus.sqrt_density_curvature` |

### 1.2 Finite / Algebraic Limited-Scope Claims, Countermodels / Obstructions, & Open Infinite-Dimensional Debt

| Claim ID | Monograph Reference & Issue | Label | Notes & Repo Context |
|---|---|---|---|
| `KMM-O1` | Ch. 2 & Ch. 3 (`Ex. 3.8`): Riemannian / Lie-group exponential map on infinite-dimensional $\mathrm{Diff}(S^1)$ / $\mathrm{Diff}(M)$ fails to be a local diffeomorphism onto a neighborhood of the identity | `[countermodel_found]` | Documented genuine obstruction in KMM Ch. 2/3 (`Ex. 3.8`): unlike finite Lie groups, composition is only continuous (not smooth in Fréchet/Banach topologies uniformly) and $\exp$ misses elements arbitrarily close to `id`. Reason our bridge does **not** assert a Banach-Lie group `exp` on `Diff(M)`. |
| `KMM-O2` | App. A (`Ex. A.2`): Sobolev $H^s$ diffeomorphism spaces $\mathcal{D}^s(M)$ fail to be topological groups if regularity is too low ($s \le \frac{n}{2} + 1$) and right-multiplication loses derivatives | `[countermodel_found]` | Recorded mathematical obstruction in KMM App. A explaining why ILH / tame Fréchet limits are required instead of fixed finite-regularity Sobolev Banach groups. |
| `KMM-L1` | Ch. 3 (`Stab(μ) = SDiff`, `Diff / SDiff`, 3D Beltrami shear, linear `SL(3)` Moser scaling) | `[accepted_limited_scope]` | Existing owners (`SmoothDiffeomorphismDensityOrbit.lean`, `ArnoldBeltramiFlow.lean`, `ArnoldSDiffSouriauCoadjointAndSpectralBridge.lean`) prove finite/normed-space orbit stabilizer and constant-density isotopy, not compact-manifold inhomogeneous Moser surjectivity (`Prop. 3.3–3.4`). |
| `KMM-D1` | Ch. 2 & 3.1–3.2: Tame Fréchet / Nash–Moser / ILH manifold structure on $\mathrm{Diff}(M)$ and $\mathrm{Dens}(M)$ | `[bucket_3_open_debt]` | Not formalized in Mathlib or `InfoGeometry`; explicitly outside scope of finite bridge. |
| `KMM-D2` | Ch. 4, 5, 6.1–6.5 (`Thm. 5.3, 5.5, 5.10, 6.1, 6.6`): Infinite-dimensional Euler–Arnold geodesic completeness (Camassa–Holm, Hunter–Saxton exact blowup/integration, compressible Euler) and Bauer–Bruveris–Michor uniqueness of $\dot{H}^1$ / Fisher–Rao metric among right-invariant metrics on $\mathrm{Diff}(M)$ | `[bucket_3_open_debt]` | Open infinite-dimensional PDE / global geometric analysis frontier. |
| `KMM-D3` | Ch. 6.6 & Ch. 7.1–7.3 (`Thm. 6.27, 6.34, 7.4, 7.7`): Infinite-dimensional Madelung/NLS PDE correspondence on $\mathrm{Dens}(M) \times C^\infty(M)/\mathbb{R}$ and Banach-manifold $L^p$ Finsler Chern connection on $\mathrm{Vol}^{1/p}(M)$ | `[bucket_3_open_debt]` | Only finite-space `Fintype ι` Madelung calculus and algebraic `[Field K]` Hölder conjugacy are proved here. |

---

## 2. Proved-Only Causal Dependency Poset

```mermaid
flowchart TD
  %% Existing Tracked Owners
  OEWB["NoncommutativeOperatorErlangenWeylJaynesInstantiations\n(ConstructiveMat2, mat2TraceLinearMap)"]
  OEGB["NoncommutativeOperatorErlangenGrothendieckBridge\n(IsOperatorialKillingField, NoncommDerivation.innerDeriv)"]
  MSCF["MatrixSymmetricConeFisherRao\n(fisherRaoMetric)"]
  FMSS["QuantumGeometricTensorEREPRBerry\n(FiniteMatrixSymmetricSkew.frobeniusPairing)"]
  ACDC["AmariChentsovDualConnections\n(DualConnectionManifold, alphaConnection)"]
  SHSR["SouriauHellingerSquareRootBridge\n(SouriauHellinger.hellingerDistanceSq)"]
  FFRB["FiniteFisherRaoBhattacharyya\n(PositiveDist, bhattacharyyaOverlap, fisherRaoDistance)"]
  QGT["QuantumGeometry.Projective.QGT\n(NormalizedState, fubiniStudyMetric)"]
  MLDC["MadelungLogDensityCalculus\n(sqrt_density_curvature)"]

  %% Section 1: ConstructiveCore (0 Classical.choice)
  S1_KMM["kmmMat2Metric & kmmMat2Metric_killing_of_skew\n+ mat2_skew_innerDeriv_isOperatorialKilling\n[0 Classical.choice]"]
  S1_FRB["mat2FrobeniusInner & mat2FrobeniusInner_right_killing_of_skew\n+ mat2FrobeniusInner_horiz_eq_bures_lyapunov\n[0 Classical.choice]"]
  S1_HLD["holderP / holderQ & holderP_inv_add_holderQ_inv\n[0 Classical.choice]"]
  S1_AMR["amari_alpha_dual_connection\n[0 Classical.choice]"]

  %% Section 2: General Matrix Submersions & Owner Bridges
  S2_KMM["kmmMatrixDescendingMetric\n& kmm_prop616_matrix_descent"]
  S2_FRB["frobeniusInner & frobeniusInner_right_killing_of_skew\n& frobeniusInner_horiz_vert_eq_zero\n& frobeniusInner_horiz_eq_bures_metric"]
  S2_FIN2["frobeniusInner_fin2_symm_skew_bridge"]
  S2_AMR["amari_alpha_dual_connection_recovers_owner"]

  %% Section 3: Spherical Hellinger
  S3_HEL["hellingerDistanceSq_eq_two_one_sub_bhattacharyya\n& hellingerDistanceSq_eq_four_sin_sq_quarter_fisherRao"]

  %% Section 4: QGT, LogDensity, & Second-Order Geodesics
  S4_QGT["qgt_fubiniStudyMetric_madelung_eq_weighted\n(_half_eq_sasaki c=1/2 | _one_eq c=1)"]
  S4_67["kmm_eq67_from_madelungLogDensityCalculus\n& kmm_eq67_logDensity_accel"]
  S4_GEO["hasDerivAt_polarWave_second\n& hopf_horizontality_deriv_eq_zero\n& flat_cone_energy_deriv_eq_zero\n& unit_sphere_lagrange_multiplier_eq_energy"]

  %% Open Infinite-Dimensional Debt (NOT proved)
  subgraph OPEN_DEBT["Open Infinite-Dimensional Debt & Obstructions (NOT proved)"]
    O_EX["Ex. 3.8 & Ex. A.2\n[countermodel_found]"]
    O_PDE["Fréchet Diff(M), Moser, Hunter-Saxton,\nBauer-Bruveris-Michor, L^p Chern\n[bucket_3_open_debt]"]
  end

  OEWB --> S1_KMM
  OEGB --> S1_KMM
  OEWB --> S1_FRB
  MSCF --> S2_KMM
  FMSS --> S2_FIN2
  S2_FRB --> S2_FIN2
  S1_AMR --> S2_AMR
  ACDC --> S2_AMR
  SHSR --> S3_HEL
  FFRB --> S3_HEL
  QGT --> S4_QGT
  MLDC --> S4_67
  S4_67 -. "algebraic specialization" .-> S4_GEO
```

---

## 3. Verification Ledger & Per-Section Axiom Audit (Observed After Final Edit)

Target: [`lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean`](../lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean) (`1,152` lines, SHA256 `7b669a5c3a38077db5f2131b2a760c46cdc247d3b2b7883a708acbc99f48ace7`).

| Check Command | Exit Code | Observed Output |
|---|---|---|
| `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.KhesinMisiolekModinInfoGeomBridge` | `0` | `Build completed successfully (8941 jobs)` |
| `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean -- -DwarningAsError=true` | `0` | Zero errors, zero warnings |
| `python3 tools/infra/axiom_index.py InfoGeometry.Canonical.KhesinMisiolekModinInfoGeomBridge` | `0` | `✓ 105 decls, 0✗ 0p 0u`, `Nonstandard axiom users: 0`, `Unique axioms: 3` (`propext: 82`, `Quot.sound: 74`, `Classical.choice: 48`), `Axiomless modules: 1` |
| `python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/Canonical/KhesinMisiolekModinInfoGeomBridge.lean` | `0` | `proof_proxy_staged_gate: ok` |
| `scan_olean_batch` Section 1 vs. Sections 2–4 split | `0` | **`Section 1 Classical.choice count: 0`** (all `ConstructiveCore` L86–L381 declarations depend only on `[]`, `['propext']`, or `['propext', 'Quot.sound']`); `Nonstandard/partial/unsafe/axiom count: 0`; Sections 2–4 (`Matrix n n ℝ`, `ℝ`, `ℂ`, `Fintype`, `EuclideanSpace`, `HasDerivAt`) depend only on `['propext', 'Classical.choice', 'Quot.sound']` |

> **Scope Reminder:** These checks establish kernel-level soundness for `InfoGeometry.Canonical.KhesinMisiolekModinInfoGeomBridge` and its imported owners; they do **not** establish a repository-wide build of `InfoGeometry.All` or infinite-dimensional Fréchet/Sobolev PDE theorems.
