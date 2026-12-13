# Epistemic Compilation: Cyclic Homology, Shtukas over Spec(ℤ), Split Octonions, Alpöge 2026 Claims, & Abelian Maurer–Cartan / GUE Bounds (`mathlib-v4.36.0`)

**Target checkout:** `/home/goutev/repos/info-geometry-lean-v4.36.0` (branch `mathlib-v4.36.0`, commit `73513a3e99bd421f234506da4eb17d75121ac39b`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
**Source intake:** `user_request_80_cyclic_shtuka_octonion.md` (938 lines, 4 thematic blocks + Addendum)
**Governing policies:** `AGENTS.md`, `skills/epistemic-compilation/SKILL.md`, `docs/REPO_DEEP_SEARCH_PROTOCOL.md`, `docs/CATEGORICAL_INFRASTRUCTURE_MAP.md`, `docs/SCHANUEL_MONODROMY_ZETA_EPISTEMIC_COMPILATION.md`
**Status:** Four disjoint Lean 4 modules implemented and kernel-verified under `-DwarningAsError=true` (**2,030 lines**, **24 public `def`/`structure`/`inductive`s**, **87 public `theorem`s**, zero `sorry`/`admit`/custom axioms). No existing repository owners, `lean/InfoGeometry/All.lean`, `lakefile.*`, or `/home/goutev/repos/info-geometry-lean` (`main`, `v4.34.1`) were modified.

> **Authority Hierarchy (`skills/epistemic-compilation/SKILL.md`):**
> 1. Lean source in the current checkout and its imported owners;
> 2. Kernel-checked `lake env lean` or locked Lake output;
> 3. Mathlib declarations actually available through the import graph;
> 4. Navigation evidence (AST, Arango, CAS, transcripts, net audits);
> 5. Prose, prompts, and physical interpretation.
>
> Only levels 1–3 promote a theorem claim. Every claim below carries one of the five mandatory epistemic labels: `[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_2_conditional]`, `[bucket_3_open_debt]`, or `[countermodel_found]`.

---

## 1. Deep Repository Search Map (R1) — Existing Owners & `.olean` Status

All `.olean` statuses below were verified in `/home/goutev/repos/info-geometry-lean-v4.36.0/.lake/build/lib/lean/` prior to implementation. `NO_OLEAN` or sibling-queued modules are explicitly excluded from imports across M1–M4 to preserve disjointness.

### 1.1 The 9 Verified Schanuel / Monodromy / Zeta Modules (`docs/SCHANUEL_MONODROMY_ZETA_EPISTEMIC_COMPILATION.md`)

All 9 `.olean` files exist in `/home/goutev/repos/info-geometry-lean-v4.36.0/.lake/build/lib/lean/InfoGeometry/`:

| Module | `.olean` | Key Declarations | Scope & Boundary |
|---|---|---|---|
| `InfoGeometry.Analysis.OperatorRootLimits` | `OLEAN_OK` | `tendsto_nat_mul_exp_div_sub_one`, `tendsto_sq_mul_exp_commutator`, `phase_recovered` | Complete real Banach algebras using Mathlib `NormedSpace.exp`. |
| `InfoGeometry.Analysis.BanachProductLimit` | `OLEAN_OK` | `tendsto_pow_of_tendsto_nat_mul_sub_one`, `tendsto_euler_exp`, `tendsto_lie_trotter` | `[accepted_limited_scope]`: uses Mathlib `NormedSpace.exp` API rather than constructing `exp` ab initio. |
| `InfoGeometry.Clifford.OrderedPauliIndependence` | `OLEAN_OK` | `scaled_pauli_anticomm`, `scaled_pauli_mul_eq_massJ`, `ordered_independent`, `ordered_independent_exp_pi` | `ordered_independent_exp_pi` is `[bucket_2_conditional]` on explicit hypothesis `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`. |
| `InfoGeometry.Arithmetic.PrimeParityLogit` | `OLEAN_OK` | `logistic`, `logit`, `logit_logistic`, `primeEvenMass`, `primeOddMass`, `primeOddMass_eq`, `primeOddMass_eq_logistic` | `[accepted_limited_scope]`: arithmetic Gibbs marginal for `1 < β` (`1/(1+r^β)`); not fermionic Fock QFT. |
| `InfoGeometry.Clifford.PhaseBoostPrimeParity` | `OLEAN_OK` | `exp_pi_massJ`, `exp_two_pi_massJ`, `two_boost_order_limit`, `boostState`, `prime_mass_as_boost` | Finite `2×2` real boost/parity matrix identities for `1 < β`. |
| `InfoGeometry.Algebra.ShearMonodromy` | `OLEAN_OK` | `shearM`, `figEightA`, `conjP`, `figEightA_mul_conjP`, `charpoly_shearM`, `spectral_logit` | `2×2` integer hyperbolic shear conjugacy; does not formalize 3-manifold knot complement topology. |
| `InfoGeometry.Canonical.LogitKZTransport` | `OLEAN_OK` *(excluded from M1–M4 imports due to sibling queue)* | `kz_logit_coeff_zero`, `kz_logit_coeff_one`, `mixture_bracket`, `maurerCartan_left_sub_right`, `idempotenceDefect_*` | Algebraic `[dU, U⁻¹]` and `T² - T` identities; universal NC differential module over `ℚ` is `[bucket_3_open_debt]`. |
| `InfoGeometry.Dynamics.MatrixZetaSpectralDisk` | `OLEAN_OK` | `trace_radius_counterexample`, `eval_reverse_charpoly`, `det_one_sub_smul_eq_exp_neg_tsum_trace` | `[countermodel_found]` refuting `matrix_zeta_identity_prop` on `2×2` matrices; spectral disk identity limited to `Fin 2`, `ℂ`-valued. |
| `InfoGeometry.Dynamics.MonodromyTraceExamples` | `OLEAN_OK` | `det_one_sub_smul_shearM`, `hadjiivanovMonodromy_charpoly`, `hadjiivanovMonodromy_pow_trace`, `hadjiivanovMonodromy_winding_readout` | Proves `tr(M(h)^k) = 2 * lcftPhase h ^ k` forgets nilpotent shear while off-diagonal entry recovers `k`. |

### 1.2 Block 1 Existing Owners (Cyclic / Log de Rham / Arnold / Parabolic / Bost–Connes / Bohr–Sommerfeld)

| Owner Module | `.olean` | Key Reusable Declarations | Actual Mathematical Scope & Boundary |
|---|---|---|---|
| `InfoGeometry.Canonical.BostConnesKMS` | `OLEAN_OK` | `BostConnesCuntzSystem`, `S_hom`, `S`, `bostConnesPartition_eq_riemannZeta_re`, `normalizedBostConnesWeight`, `tsum_normalizedBostConnesWeight`, `kms_evaluation_on_projections` | Projection evaluation on `1 < β`; does not construct full `C*`-algebraic `KMS_β` state for `0 < β ≤ 1`. |
| `InfoGeometry.Algebra.BostConnesAnalytic` | `OLEAN_OK` | Analytic Dirichlet / Bost–Connes partition series lemmas | Convergent region `1 < β`; no analytic continuation across critical strip. |
| `InfoGeometry.Arithmetic.BostConnesEulerProductKMSClassification` | `OLEAN_OK` | `bc_partitionSeries_eulerProduct_hasProd`, `BostConnesHeckeSystem`, `IsBCKMSState`, `kms_prime_primitive_avg`, `bcEulerCharacterState_hecke_recurrence` | Euler product & Hecke KMS recurrences for `1 < β`; universal `C*`-enveloping completion & Choquet boundary `[bucket_3_open_debt]`. |
| `InfoGeometry.Arithmetic.FiniteSmoothedMangoldt` | `OLEAN_OK` | `harmonicMangoldtSum`, `smoothedMangoldtSum`, `smoothedMangoldtSum_second_difference_pos_iff` | Integer-cutoff finite von Mangoldt sums; no centered asymptotic sign or explicit formula. |
| `InfoGeometry.Canonical.GuinandWeilExplicitFormulaBridge` | `OLEAN_OK` | `spectralEnergyDensity`, `weil_spectral_point_on_critical_line`, `primeDampingFactor`, `prime_damping_factor_pos`, `prime_damping_factor_le_one` | Norm-square positivity, `Re(1/2 + iγ) = 1/2`, and `p^(-m/2) < 1`; does not prove Weil explicit formula contour integral. |
| `InfoGeometry.Arithmetic.MertensMellinRiemannHypothesis` | `OLEAN_OK` | `mertensCutoff`, `mertensMellin`, `mertensMellin_differentiableAt_of_bound` | `[bucket_2_conditional]`: `MertensSquareRootCancellation → RiemannHypothesis`; premise unproved. |
| `InfoGeometry.Clifford.LogCftMonodromy` | `OLEAN_OK` | `upperJordan`, `jordanNilpotent` (`N² = 0`), `virasoroL0Cell`, `hadjiivanovMonodromy`, `monodromy_is_parabolic`, `hadjiivanovMonodromy_pow` | Concrete `2×2` upper-Jordan parabolic monodromy; not global `B_st` / Hyodo–Kato cohomology. |
| `InfoGeometry.Canonical.ArnoldCohenMatrixResidualTopological` | `OLEAN_OK` | `basisBivector`, `arnoldCohenMatrixResidual`, `arnoldCohenFrobeniusLoss_nonneg`, `arnoldCohenZeroLocus_isClosed` | Finite matrix residual; explicitly distinct from exterior-algebra Arnold relation or Floer homology. |
| `InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization` | `OLEAN_OK` | `bohrSommerfeldHolonomy`, `bohrSommerfeld_quantized_iff`, `SO3Vec`, `kksSphereArea`, `kks_bohrSommerfeld_halfInteger_spin` | `U(1)` action quantization `S = 2πk` and `so(3)*` KKS spin integrality. |

*(Excluded from imports: `Arithmetic/WeilPositivityFiniteKernel` has `NO_OLEAN`; `Canonical/LogitKZTransport` noted in sibling queue.)*

### 1.3 Block 2 Existing Owners (Hypercomplex / Loxodromic / Jordan–Lie / CAR–CCR / Split Octonions / $\mathfrak{g}_2'$ / Albert / KKT $\mathfrak{e}_7'$)

| Owner Module | `.olean` | Key Reusable Declarations | Actual Mathematical Scope & Boundary |
|---|---|---|---|
| `InfoGeometry.Physics.HestenesKreinOperatorCalculus` | `OLEAN_OK` | `exp_of_sq_eq_neg_one`, `exp_of_sq_eq_one`, `exp_add_of_commute` | Real operator exponentials in complete real Banach algebras (`I² = -1`, `K² = 1`, `[I, K] = 0`). |
| `InfoGeometry.Clifford.RealDiracMassExtensions` | `OLEAN_OK` | `Mat2R`, `Mat4R`, `sigmaZ`, `sigmaX`, `massJ`, `pauli_real_relations` | Real `2×2` and `4×4` Kronecker Pauli/Dirac matrices. |
| `InfoGeometry.Optics.OperatorLoxodromicModes` | `OLEAN_OK` | `modeGenerator`, `modeGenerator_mul_jointProjector` | Spectral readout for commuting involutions; does not prove the `M₂(ℝ)` impossibility theorem. |
| `InfoGeometry.Krein.LoxodromicPairingFlow` | `OLEAN_OK` | `realLoxodromicAction_pairing`, `loxodromicIsometryEquiv` | Bilinear-form isometry of commuting `(K, J)` actions on `Module.End ℝ V`. |
| `InfoGeometry.Core.JordanAssociator` | `OLEAN_OK` | `commutator`, `kantorTriple`, `jordan_associator_eq_double_commutator`, `jordan_associator_eq_zero_of_commute` | Exact `(x ∘ y) ∘ z - x ∘ (y ∘ z) = (1/4) • [y, [x, z]]` over `[Ring A] [Algebra ℝ A]`. |
| `InfoGeometry.Algebra.SupergradedJordanLieSplit` | `OLEAN_OK` | `gradedJordanProduct`, `superBracket`, `gradedProduct_decomposition`, `superBracket_superJacobi` | `ℤ/2`-graded Jordan/Lie decomposition over division rings `[NeZero 2]`. |
| `InfoGeometry.Algebra.FiniteSingleModeCAR` | `OLEAN_OK` | `ann`, `cre`, `num`, `ann_nilpotent`, `cre_nilpotent`, `ann_cre_anticommutator`, `one_mode_gibbs_trace` | Exact finite 1-mode fermionic CAR (`c² = 0`, `{c, c†} = 1`). |
| `InfoGeometry.Arithmetic.ApollonianBipolarCayleyV4Dilation` | `OLEAN_OK` | `mat2C_ccr_trace_obstruction`, `dilationGen_star_adjoint_anomaly` | `Mat2C` trace obstruction `[x,p] ≠ I • 1` (`2×2` only; does not prove general `Fin n` or Banach-algebra Wintner–Wielandt). |
| `InfoGeometry.Algebra.Zorn.AssociatorObstruction` | `OLEAN_OK` | `associatorZ`, `commutatorZ`, `associator_e11_u1_u2_eq_v3`, `not_associative_concrete_zorn` | Integer Zorn split-octonion associator witness (`E11, U1, U2 ↦ V3`). |
| `InfoGeometry.Algebra.KingdonSplitOctonion` | `OLEAN_OK` | `ZornMatrix`, `zorn_left_alternative`, `zorn_right_alternative`, `generator` | Alternative `NonAssocRing` split-octonion algebra (`ZornMatrix`). |
| `InfoGeometry.Algebra.BaezG2AlternativeDerivations` | `OLEAN_OK` | `baezSplitDerivation_apply`, `associator_product_rule` | Baez derivation `D_{x,y}(z) = [[x,y],z] - 3[x,y,z]` on `AbstractKingdon`. |
| `InfoGeometry.Algebra.Zorn.FirstQuantizedLeftRegular` | `OLEAN_OK` | `leftMul`, `leftMulDefect`, `leftMul_comp_defect_eq_associator` | Left-regular operator on `ZornVectorMatrix ℝ` and exact associator defect (`InfoGeometry.Lie.FirstQuantizedSplitOctonions` and `InfoGeometry.Algebra.ZornLeftMultiplicationDefect` are also `OLEAN_OK`). |
| `InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis` | `OLEAN_OK` | `cl44Gen`, `gamma44`, `kreinMetric88`, `g2LieSubalgebra` (`finrank = 14`), `SplitG2MatrixGroup ≤ GL₁₆(ℝ)`, `lyndonFreeLie4` | Double-real Krein `Cl(4,4)` (`256D`), Cartan `S₃` triality (`28→14`), 14D split `𝔤₂(₂)`, 294-Lyndon pigeonhole. |
| `InfoGeometry.Algebra.CliffordCl8SpinorTriality` | `OLEAN_OK` | `Clifford8Generators`, `Gamma`, `PPlus`, `PMinus` | Abstract `Cl(8,0)` chiral projectors. |
| `InfoGeometry.Exceptional.AlbertAlgebraSplitJordan` | `OLEAN_OK` | `AlbertElement` (`= H3Zorn R`), `albert_algebra_dimension` (`= 27`), `freudenthalDet`, `freudenthalAdjoint`, `master_adjoint_involution` | 27D split Albert carrier `H₃(𝕆_s)` & Freudenthal cubic norm/adjoint. |
| `InfoGeometry.Algebra.H3ZornOperatorNoncommutativity` | `OLEAN_OK` | `h3Zorn_offDiagonal_operator_products_ne`, `h3Zorn_offDiagonal_bundledDerivation_ne_zero` | Noncommuting Albert multiplication operators & nontrivial inner derivations on `H₃(𝕆_s)`. |
| `InfoGeometry.Canonical.H3ZornTKKLieAlgebra` & `InfoGeometry.Algebra.H3ZornE7RootSystem` | `OLEAN_OK` | `H3ZornTKKLie` (`finrank = 133`), `h3zornTKKDatum`, `h3zornE7Cartan` (`7D`), `e7ChevalleyBasis` (`126` roots) | 133-dimensional split exceptional Lie algebra `𝔈₇(7)` via 3-graded TKK/KKT on `H₃(𝕆_s)`. |

*(Excluded from imports: `Algebra/Zorn/ZornProduct`, `Algebra/SplitOctonionZorn`, `Algebra/H3Zorn`, `Canonical/SouriauConformalKKTContext`, `Canonical/SplitCl44TKKJordanLieBridge` have `NO_OLEAN`; `Lie/SplitOctonionDaviauPeirce13Bridge` is in the sibling active queue.)*

### 1.4 Block 3 & Block 4 Existing Owners (Bipolar Punctures / Metaplectic–Weil / Siegel–Rallis / Alpöge Audits)

| Owner Module / Doc | `.olean` | Key Reusable Declarations / Context | Actual Mathematical Scope & Boundary |
|---|---|---|---|
| `InfoGeometry.Analysis.BipolarLogDifferential` | `OLEAN_OK` | `dlog01`, `dlog01_eq_one_div_mul`, `dlog01_sub_origin_pole`, `dlog01_sub_one_pole`, `residuePair_sum_zero` | Meromorphic `d log(s/(1-s))` on `punctured01` with residues `+1, -1`. |
| `InfoGeometry.Quantum.MetaplecticWeil` | `OLEAN_OK` | `clockMatrix`, `shiftMatrix`, `chirpMatrix`, `metaplectic_covariance_clock`, `metaplectic_covariance_shift` | Finite odd-`n` discrete Weyl/metaplectic chirp covariance over `ZMod n`. |
| `InfoGeometry.Weyl.WeylDisplacement` | `OLEAN_OK` | `weylD`, `weylD_mul`, `weylD_comm`, `sylvesterD`, `sylvesterD_mul` | Discrete Heisenberg–Weyl projective cocycle multiplication & commutation phase. |
| `InfoGeometry.Automorphic.SiegelWeilKudlaRallisBridge` | `OLEAN_OK` | `RankinSelbergThetaIntegralWitness`, `standardL_eq_pairing_div_inner_bad`, `IsRationalComplex` | `[bucket_2_conditional]`: witness-gated algebraic consequences of Rallis/doubling formula. |
| `docs/ALPOGE_41_EPISTEMIC_COMPILATION_ADDENDUM.md` & `docs/ALPOGE_REMARK_AUDIT.md` | N/A (docs) | Primary net-source audit of Dec 7 `statements_only.tar.gz` (41 files, 7,424 lines, all `:= sorry`, withheld definitions) and Nov 20 `alpo.ge/remark.pdf` | Reference audit in `docs/`; confirms zero proof authority for Dec 7 archive and distinguishes local audit from external Lean 4.33.1 repo replay. |

*(Excluded from imports: `Modular/VectorOperatorModularFormsBridge` has `NO_OLEAN`.)*

### 1.5 Addendum Owners (Bost–Connes / Maurer–Cartan / Idele Scale / GUE / Weil Positivity / Selberg–Gutzwiller / Spectral Triple)

All 14 modules below were inspected in `/home/goutev/repos/info-geometry-lean-v4.36.0`: **12 are `OLEAN_OK`** (reused/imported by M4) and **2 are `NO_OLEAN`** (`InfoGeometry.Arithmetic.MaurerCartanVonMangoldtBridge` and `InfoGeometry.Topology.ConnesSpectralTriple`), which are **strictly excluded from imports**.

| Owner Module | `.olean` | Key Reusable Declarations | Actual Mathematical Scope & Boundary |
|---|---|---|---|
| `InfoGeometry.Arithmetic.BostConnesNativeZetaPartition` | `OLEAN_OK` | `partitionSeries`, `partitionSeries_eq_riemannZeta`, `realPartitionSeries_pos`, `vonMangoldt_LSeries_abscissaOfAbsConv_le_one`, `vonMangoldt_LSeries_nonneg` | Convergent region `1 < s.re`; proves `abscissaOfAbsConv ≤ 1` only (does not prove lower bound `= 1` or critical-line divergence). |
| `InfoGeometry.Arithmetic.BostConnesSystem` | `OLEAN_OK` | `MultiplicativeIndexing`, `CuntzMultiplicativeIndexing`, `primePNat`, `generator_pow`, `S_prime_power` | Positive-integer multiplicative indexing `ℕ+ →* Op` & Liouville grading; no `C*`-completion. |
| `InfoGeometry.Algebra.BostConnesGeneratorsBridge` | `OLEAN_OK` | `BostConnesStructure` (`μ_isometry : star (μ n) * μ n = 1`), `P n := μ n * star (μ n)`, `P_idem`, `P_star`, `adjoint_compression`, `coprime_factorization` | Algebraic `*`-ring relations with non-invertible isometries `μ_n^* μ_n = 1` (does not construct concrete non-unitary `P p ≠ 1` shift countermodel or GUE spectrum). |
| `InfoGeometry.Algebra.BostConnesKMSPhaseTransition` | `OLEAN_OK` | `BostConnesSystem`, `thermalKMSWeight`, `thermalKMSWeight_mul`, `projection_mode_idempotent`, `isHighTemperaturePhase`, `isLowTemperaturePhase`, `phase_stratification_disjoint` | Algebraic partition weight multiplicativity & `β_c = 1` phase interval disjointness; no Type III₁ KMS classification. |
| `InfoGeometry.Topology.BostConnesWilsonLoop` | `OLEAN_OK` | `wilsonReadout`, `curvatureReadout`, `curvatureReadout_eq_zero_of_detailed_balance` | Finite Wilson-word trace readouts over `[Ring Op]`; no analytic partition functions or constitutive physics. |
| `InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge` | `OLEAN_OK` | `actualRiemannZetaLogDerivative`, `vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative`, `vonMangoldt_has_no_dirichlet_convolution_right_inverse` | Exact Mathlib identity `L ↗Λ s = -deriv riemannZeta s / riemannZeta s` on `1 < s.re`; no continuation or `Re(s) = 1/2` divergence. |
| `InfoGeometry.Arithmetic.MaurerCartanVonMangoldtBridge` | **`NO_OLEAN` (excluded from imports)** | `logDerivationEnd` (`f.pmul ArithmeticFunction.log`), `logDerivationEnd_leibniz`, `dirichletLogLieHom`, `dirichletLogLane` | **DO NOT IMPORT (`NO_OLEAN`).** Documents that `Λ = μ * log` arises as 1D abelian Maurer–Cartan form `actionThetaL` with `actionCurvature = 0` on `ArithmeticFunction ℝ`. |
| `InfoGeometry.Arithmetic.IdeleClassZetaSymmetry` | `OLEAN_OK` | `PositiveScale` (`{x : ℝ // 0 < x}`), `PositiveScale.one/mul/inv`, `GaloisActionData` layer | Additive log coordinate on `ℝ₊×`; explicitly notes `C_ℚ = 𝔸_ℚˣ / ℚˣ` is not constructed. |
| `InfoGeometry.Spectral.MontgomeryGUEPairCorrelationBridge` | `OLEAN_OK` | `pairCorrelation sin_val u`, `pairCorrelation_le_one`, `pairCorrelation_nonneg`, `spectralFormFactor` (`min |τ| 1`) | Parameterized algebraic GUE kernel `1 - (sin_val / u)^2`; leaves `sin_val := Real.sin (π α)` instantiation and zero-spacing asymptotics open. |
| `InfoGeometry.Spectral.WeilPositivityCriterion` | `OLEAN_OK` | `PrimePowerEntry`, `primePowerTerm`, `weilArithmeticComb`, `weilArithmeticComb_nonneg_of_termwise` | Finite positive-comb sum; global arithmetic Weil positivity criterion & RH remain separate. |
| `InfoGeometry.Spectral.WeilPositivityGNSBridge` | `OLEAN_OK` | `ModalWavepacket`, `weilFunctional`, `weil_positivity`, `spectralPairing` | Finite 2-coordinate Euclidean shadow `re² + im²`; does not construct arithmetic GNS/Hilbert operator. |
| `InfoGeometry.Spectral.RiemannWeilTrace` | `OLEAN_OK` | `primeOrbitWeight` (`log p / p^(m/2)`), `primePhaseHolonomy` (`exp(i γ m log p)`), `prime_phase_holonomy_unitary`, `monochromaticSpectralMode` | Individual prime-orbit terms and unitarity; no global explicit trace identity. |
| `InfoGeometry.Physics.SelbergGutzwillerZetaBridge` | `OLEAN_OK` | `GutzwillerOrbit`, `primitivePeriod` (`log p`), `period` (`k * log p`), `gutzwillerAmplitude`, `vonMangoldtDirichletTerm` | Proves `gutzwillerAmplitude s = vonMangoldtDirichletTerm s` and critical-line modulus `log p * p^(-k/2) > 0`; semiclassical finite sums only. |
| `InfoGeometry.Topology.ConnesSpectralTriple` | **`NO_OLEAN` (excluded from imports)** | `CantorDiracOperator`, `IsSchattenClass`, `IsCompactResolvent`, `ConnesSpectralTriple`, `IsKMSState`, `KMSPhaseTransition` | **DO NOT IMPORT (`NO_OLEAN`).** Abstract spectral-triple/KMS predicate definitions without concrete operator-algebraic realization. |

---

## 2. Epistemic Classification Ledger Across All Four Source Blocks & Addendum (R2)

Every major mathematical and meta-mathematical claim in `user_request_80_cyclic_shtuka_octonion.md` is assigned its exact epistemic status and grounded in its verified Lean owner or quarantine bucket.

### 2.1 Block 1: $HC^*$ vs. THH/TC over $\mathbb{S}$, Log de Rham, Arnold, Parabolic Levi, Bohr–Sommerfeld, Dilaton/Phonon

| ID | Source Claim | Epistemic Status | Lean / Repository Grounding & Scope Notes |
|---|---|---|---|
| **B1.1** | Classical diagonal collapse $\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z} \cong \mathbb{Z}$ and vanishing Kähler differentials $\Omega^1_{\mathbb{Z}/\mathbb{Z}} = 0$. | `[kernel_verified]` | `InfoGeometry.Arithmetic.CyclicShtukaArithmeticObstruction`: `int_tensor_int_collapse`, `int_tensor_int_linear_collapse`, `int_tensor_self_diagonal`, `int_kaehler_differential_subsingleton`, `int_kaehler_differential_eq_zero`, `int_derivation_eq_zero`. |
| **B1.2** | Noncommutative inner derivation $d(f) = [D, f]$ obeys the Leibniz rule and is non-zero in `Mat2R` (`[sigmaZ, sigmaX] = 2 • massJ ≠ 0`). | `[kernel_verified]` `[accepted_limited_scope]` | `CyclicShtukaArithmeticObstruction`: `innerDeriv`, `innerDeriv_mul`, `innerDeriv_sigmaZ_sigmaX_eq`, `innerDeriv_sigmaZ_sigmaX_ne_zero`. *Scope*: associative-ring commutator derivation; infinite-dimensional Connes spectral triple $(A, \mathcal{H}, D)$ and $HC^*(\mathcal{A})$ are `[bucket_3_open_debt]`. |
| **B1.3** | Topological Hochschild/Cyclic Homology $\operatorname{THH}(\mathbb{Z}) = \mathbb{Z} \wedge_{\mathbb{S}} \mathbb{Z}$, cyclotomic Frobenius $\varphi_p$, Fargues–Fontaine curve $X_{\text{FF}}$, and Connes–Consani Scaling Site recovery of $\zeta(\rho)=0$. | `[bucket_3_open_debt]` | Exceeds Mathlib's current stable-homotopy, prismatic, and Type-III$_1$ infrastructure; not constructed in Lean. |
| **B1.4** | Log de Rham monodromy algebra $N\varphi = p\varphi N \implies N\varphi^k = p^k\varphi^k N$, nilpotent thickening $N^2 = 0 \implies (1 + tN)^k = 1 + ktN$, and concrete `Mat2R` realization (`diag(1, p)`). | `[kernel_verified]` `[accepted_limited_scope]` | `CyclicShtukaArithmeticObstruction`: `monodromy_frobenius_pow`, `nilpotent_one_add_pow`, `logFrobeniusMat`, `jordanNilpotent_mul_logFrobeniusMat`, `jordanNilpotent_mul_logFrobeniusMat_pow`. *Scope*: algebraic ring/matrix relation; Fontaine $B_{\text{st}}$ and Hyodo–Kato cohomology are `[bucket_3_open_debt]`. |
| **B1.5** | Arnold matrix residual nonnegativity & closed zero locus + Hadjiivanov rank-2 Jordan winding readout vs. trace collapse. | `[kernel_verified]` `[accepted_limited_scope]` `[countermodel_found]` | `ArnoldCohenMatrixResidualTopological` + `MonodromyTraceExamples` + `CyclicShtukaArithmeticObstruction`: `arnold_residual_vs_jordan_winding`, `hadjiivanovMonodromy_trace_blind_to_winding`. *Scope*: finite matrix Frobenius loss and $2\times 2$ Jordan cell; Arnold's Conjecture, Floer homology, and Picard–Lefschetz theory on symplectic manifolds are `[bucket_3_open_debt]`. |
| **B1.6** | Parabolic $\mathbb{R}_+^\times$ orbit lengths $\ln(p^n) = n \ln p$, prime damping $p^{-n/2} = e^{-(n\ln p)/2}$, and finite-place Bohr–Sommerfeld holonomy quantization $S_{\text{total}} \in 2\pi\mathbb{Z}$. | `[kernel_verified]` `[accepted_limited_scope]` | `CyclicShtukaArithmeticObstruction` (`prime_orbit_log_length`, `primeDampingFactor_eq_exp`, `bohrSommerfeld_finite_place_balance`, `bohrSommerfeld_finite_place_exact_balance`) reusing `BohrSommerfeldHolonomyQuantization` & `GuinandWeilExplicitFormulaBridge`. *Scope*: global Weil explicit formula contour integral, $(\operatorname{Im}\mathfrak{E})^\perp$, and Arakelov compactification are `[bucket_3_open_debt]`. |
| **B1.7** | Dilaton/phonon condensed-matter dictionary (Goldstone mode, Bragg gaps $\leftrightarrow$ zeta zeros). | `[bucket_3_open_debt]` | Physical analogy/dictionary only; no condensed-matter QFT or spectral-gap isomorphism exists in Lean. |

### 2.2 Block 2: Operator Hypercomplex Structures, Loxodromic Modes, Split Octonions $\mathbb{O}'$, Jordan–Lie–Clifford–CAR–CCR, Albert's Wall, KKT $\mathfrak{e}_7'$

| ID | Source Claim | Epistemic Status | Lean / Repository Grounding & Scope Notes |
|---|---|---|---|
| **B2.1** | $M_2(\mathbb{R})$ Loxodromic Obstruction: any `K J : Mat2R` with `K^2 = 1`, `J^2 = -1`, `K * J = J * K` forces `K = 1 ∨ K = -1` (no nontrivial real $2\times 2$ commuting boost+rotation). | `[countermodel_found]` `[kernel_verified]` | `InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT`: `mat2R_commuting_involution_complex_trivial`. Refutes naive $2\times 2$ real loxodromic completeness; complements `Optics.OperatorLoxodromicModes`. |
| **B2.2** | $M_4(\mathbb{R})$ Loxodromic Realization: commuting `K₄ = sigmaZ ⊗ₖ 1`, `J₄ = 1 ⊗ₖ massJ` with `K₄ ≠ ±1`, `[K₄, J₄] = 0`, and exact exponential factorization `exp(t(η K₄ + θ J₄)) = (cosh(tη)I + sinh(tη)K₄)(cos(tθ)I + sin(tθ)J₄)`. | `[kernel_verified]` | `HypercomplexLoxodromicOctonionKKT`: `loxK4`, `loxJ4`, `loxK4_sq`, `loxK4_ne_one`, `loxK4_ne_neg_one`, `loxJ4_sq`, `loxK4_comm_loxJ4`, `loxodromic_exp_factorization` (via `HestenesKreinOperatorCalculus`). |
| **B2.3** | Jordan–Lie associator $(A\circ B)\circ C - A\circ(B\circ C) = \frac{1}{4}[B,[A,C]]$ + explicit `Mat2R` non-associativity witness. | `[kernel_verified]` `[countermodel_found]` | `Core.JordanAssociator.jordan_associator_eq_double_commutator` + `HypercomplexLoxodromicOctonionKKT`: `jordan_associator_mat2R_witness` on `(sigmaZ, sigmaZ, sigmaX)` (`(σ_z ∘ σ_z) ∘ σ_x = σ_x ≠ 0 = σ_z ∘ (σ_z ∘ σ_x)`). Clarifies via `jordan_associator_sigmaZ_sigmaX_sigmaZ_zero` that equal outer arguments `(sigmaZ, sigmaX, sigmaZ)` vanish identically by `jordan_associator_eq_zero_of_commute`. |
| **B2.4a** | Symmetric $g \to$ bounded CAR (`c² = 0`, `{c, c†} = 1`). | `[kernel_verified]` | `InfoGeometry.Algebra.FiniteSingleModeCAR` (`ann_nilpotent`, `cre_nilpotent`, `ann_cre_anticommutator`, `one_mode_gibbs_trace`), explicitly contrasted inside `weylW_cocycle_and_car_contrast`. |
| **B2.4b** | Antisymmetric $\omega \to$ **Wintner–Wielandt Obstruction** in `Mat2C`, arbitrary finite `Fin n` (`[NeZero n]`), and general Banach algebras `[NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]`. | `[countermodel_found]` `[kernel_verified]` | `HypercomplexLoxodromicOctonionKKT`: `matrix_ccr_trace_obstruction` (generalizing `mat2C_ccr_trace_obstruction` to all `n ≥ 1`) and `banach_wintner_wielandt` (full Wielandt 1949 norm-growth proof). |
| **B2.4c** | Bounded exponentiated Weyl cocycle on Heisenberg group `(ℝ × ℝ) × Circle`: `W u * W v = Circle.exp (-(ω u v) / 2) • W (u + v)`. | `[kernel_verified]` `[accepted_limited_scope]` | `HypercomplexLoxodromicOctonionKKT`: `WeylHeisenbergElem` (`Group` instance), `weylW`, `weylW_cocycle_and_car_contrast`, `weylW_noncomm_and_invertible`. *Scope*: algebraic Heisenberg group cocycle over `Circle`; unbounded self-adjoint domain theory on $L^2(\mathbb{R})$ is `[bucket_3_open_debt]`. |
| **B2.5** | Split Octonions $\mathbb{O}'$ left-multiplication associator defect `L_{xy} - L_x L_y = [x, y, ·] ≠ 0`, alternativity, derivations $\mathfrak{g}_{2(2)} \subset \operatorname{Cl}(4,4)$ (`14D`), `27D` Albert carrier $J_3(\mathbb{O}')$, and `133D` 3-graded KKT conformal Lie algebra $\mathfrak{e}_{7(7)}$. | `[kernel_verified]` `[countermodel_found]` | `HypercomplexLoxodromicOctonionKKT`: `leftMul_associator_defect`, `zornMatrix_leftMul_alternative_and_defect`, `split_octonion_leftMul_associator_bridge` (`leftMulZornCell` non-homomorphism witness via `associator_e11_u1_u2_eq_v3`), and `split_octonion_kkt_dimension_ladder` (`14D → 27D → 133D`, Freudenthal involution, and noncommuting `jordanLmul` operators). |
| **B2.6** | Albert's 1934 Non-Embeddability Theorem ($J_3(\mathbb{O}')$ admits zero faithful special-Jordan embeddings into any associative algebra). | `[bucket_3_open_debt]` | Formalizing Glennie's degree-8 $s$-identity and evaluating it to $\neq 0$ on `H3Zorn ℝ` is not yet in the repository; non-associativity of $\mathbb{O}'$ and noncommutativity on `H₃(𝕆_s)` are `[kernel_verified]`. |

### 2.3 Block 3: Levent Alpöge's Nov–Dec 2026 Claims & Monodromy/Operator Geometry

| ID | Source Claim | Epistemic Status | Lean / Repository Grounding & Scope Notes |
|---|---|---|---|
| **B3.1** | External Nov 20, 2026 RH/GRH proof (`alpo.ge/remark.pdf` / external `Lean 4.33.1` repo) and Rallis/doubling $L$-value identity. | `[bucket_3_open_debt]` *(external proof)* / `[bucket_2_conditional]` *(witness-gated Rallis)* | Per `docs/ALPOGE_REMARK_AUDIT.md`, the external RH/GRH archive is not imported or replayed in this checkout. `MetaplecticShtukaFourOrganAudit.siegel_weil_rallis_conditional_L_value` re-exports `SiegelWeilKudlaRallisBridge.standardL_eq_pairing_div_inner_bad` conditional on `RankinSelbergThetaIntegralWitness`. |
| **B3.2a** | $a + b = c \mapsto p = a/c \in \mathbb{P}^1(\mathbb{Q})\setminus\{0,1,\infty\}$ with `logit(p) = log(a/b)` and `dlog01` + **Archimedean Blindness Theorem** (scaling leaves `abcCoord` and `dlog01` invariant while shifting `padicValNat`). | `[kernel_verified]` `[accepted_limited_scope]` | `MetaplecticShtukaFourOrganAudit`: `abcCoord`, `abcCoord_mem_punctured01`, `logit_abcCoord_eq`, `abcCoord_scale_invariant`, `dlog01_scale_invariant`, `archimedean_blind_to_padic_witness` (`(1,2,3)` vs `(5,10,15)` with `padicValNat 5 3 = 0 ≠ 1 = padicValNat 5 15`), reusing `BipolarLogDifferential` & `PrimeParityLogit`. |
| **B3.2b** | `SL(2, ℝ)` symplectic invariance `Mᵀ * massJ * M = M.det • massJ`, discrete `MetaplecticWeil` / `WeylDisplacement` covariance, and Erlangen-2 commutant intertwining. | `[kernel_verified]` `[accepted_limited_scope]` | `MetaplecticShtukaFourOrganAudit`: `mat2R_transpose_massJ_mul`, `mat2R_symplectic_of_det_one`, `commutant_intertwiner_preserves`, `mat2R_noncommuting_intertwiner_witness`, `metaplectic_weil_covariance_pair`, `discrete_weyl_sylvester_cocycle`, `monodromy_trace_vs_nilpotent_winding`. *Scope*: finite-matrix / discrete `ZMod n` models; global automorphic theta-lift chains of length $\sqrt{X}$ and GGP/Rallis $L$-value identities are `[bucket_3_open_debt]`. |
| **B3.2c** | Finite Bost lattice slope $\mu = \deg / \operatorname{rk}$ direct-sum min/max bounds. | `[kernel_verified]` `[accepted_limited_scope]` | `MetaplecticShtukaFourOrganAudit`: `bostSlope`, `bostSlope_directSum_bounds`. *Scope*: real mediant inequality for positive-rank degree pairs; Arakelov Hermitian vector bundle slope inequalities over number fields are `[bucket_3_open_debt]`. |
| **B3.3** | Dec 7, 2026 `statements_only.tar.gz` (41 Lean files, 7,424 lines, all `:= sorry`, withheld definitions). | `[bucket_3_open_debt]` | Strictly quarantined per `docs/ALPOGE_41_EPISTEMIC_COMPILATION_ADDENDUM.md`: epistemic weight zero as proof. |

### 2.4 Block 4: "Absolute Shtukas" Compilation & Four-Organ Diagnostic

| ID | Source Claim | Epistemic Status | Lean / Repository Grounding & Scope Notes |
|---|---|---|---|
| **B4.1** | Twin Obstruction of $\mathbb{Z}$ ($\mathbb{Z} \otimes_{\mathbb{Z}} \mathbb{Z} \cong \mathbb{Z}$ and $\Omega^1_{\mathbb{Z}/\mathbb{Z}} = 0$). | `[kernel_verified]` | Proved in `InfoGeometry.Arithmetic.CyclicShtukaArithmeticObstruction` (see B1.1). |
| **B4.2** | Scholze's Dec 10 structural diagnosis (Weil-incarnation of $\operatorname{Spec}(\mathbb{Z})$ + intrinsic arithmetic Kodaira–Spencer class) & Four-Organ Venn Filter ($\mathbf{B} \cap \mathbf{D} \cap \mathbf{G} \cap \mathbf{M}$) on archetypes A1–A7 and candidate carriers C1–C4. | `[kernel_verified]` `[accepted_limited_scope]` | `MetaplecticShtukaFourOrganAudit`: `Organ`, `Archetype`, `CandidateCarrier`, `OrganProfile`, `archetypeProfile`, `carrierProfile`, `archetype_lacks_verified_four_organ_closure`, `not_archetype_verified_four_organ_closure`, `four_organ_core_underdetermined`. *Scope*: finite combinatorial/Boolean organ-filter audit of the Dec 2026 literature taxonomy; does not construct any of C1–C4 globally. |
| **B4.3** | All open Diophantine conjectures (`abc` over number fields, $h \le (1+\varepsilon)(r+d)+C$, Szpiro, Roth/Subspace, Mordell/Shafarevich, Vojta/Bombieri–Lang, Zilber–Pink, Skolem decidability, ERH/Artin/Dedekind). | `[bucket_3_open_debt]` | Strictly quarantined; no Diophantine conjecture or global height bound is proved. |

### 2.5 Addendum: Abelian Maurer–Cartan, $\{\ln p\}$ Independence, Half-Plane vs. Critical-Line $\Lambda(n)$, & GUE Separation

| ID | Source Claim | Epistemic Status | Lean / Repository Grounding & Scope Notes |
|---|---|---|---|
| **A1** | Abelian Maurer–Cartan 3-form vanishing (`ω ∧ ω ∧ ω = 0` on 1D `ℝ` and `[a, b] = 0`) vs. 1D period holonomy $\int_1^p u^{-1}du = \ln p$ and rational product formula $\ln \|q\|_\infty + \sum_{p \in S} (v_p(q_{\text{den}}) - v_p(\|q_{\text{num}}\|))\ln p = 0$. | `[countermodel_found]` `[kernel_verified]` | `InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds`: `abelian_three_form_vanishes` (refutes literal 3-form WZW term on $\mathbb{R}_+^\times$), `commutator_self_trivial_abelian`, `mcPeriodIntegral`, `mcPeriodIntegral_eq_gutzwiller_primitivePeriod`, `rational_product_formula_log`. |
| **A2** | $\mathbb{Q}$-linear independence of $\{\ln p \mid p \text{ prime}\}$ from unique prime factorization (`Nat.factorization`). | `[kernel_verified]` | `AbelianMaurerCartanZetaGUEBounds`: `log_primes_linearIndependent_rat`. |
| **A3a** | Half-plane $-\zeta'(s)/\zeta(s) = L(\Lambda, s)$ on $\operatorname{Re}(s) > 1$ vs. non-summability on $\operatorname{Re}(s) \le 1$, exact abscissa `abscissaOfAbsConv ↗Λ = 1`, and unsmoothed critical-line divergence at $s = 1/2$. | `[kernel_verified]` | `AbelianMaurerCartanZetaGUEBounds`: `vonMangoldt_halfPlane_reexport` (reusing `ActualRiemannZetaVonMangoldtBridge` & `BostConnesNativeZetaPartition`), `not_LSeriesSummable_vonMangoldt_of_re_le_one`, `abscissaOfAbsConv_vonMangoldt`, `not_summable_vonMangoldt_critical_complex`, `not_summable_vonMangoldt_critical_real`. |
| **A3b** | Elementary GUE pair-correlation sine-kernel $R_2(\alpha) = 1 - (\sin(\pi\alpha)/(\pi\alpha))^2$ (`R_2(0) = 0`) satisfies $R_2(\alpha) \in [0, 1]$. | `[kernel_verified]` `[accepted_limited_scope]` | `AbelianMaurerCartanZetaGUEBounds`: `gueSineKernel`, `gueSineKernel_zero`, `gueSineKernel_mem_Icc` (instantiating `MontgomeryGUEPairCorrelationBridge.pairCorrelation`). |
| **A4a** | Bost–Connes non-invertible prime-shift isometries satisfy $\mu_p^* \mu_p = 1$ with idempotent range projection $P_p = \mu_p \mu_p^*$ and $P_p \ne 1$ for $1 < p$, separating them from unitary GUE spectral statistics. | `[countermodel_found]` `[kernel_verified]` | `AbelianMaurerCartanZetaGUEBounds`: `primeShift`, `primeShiftLeftInv`, `primeShiftLeftInv_mul_primeShift`, `P`, `P_apply`, `P_idem`, `P_ne_one`, `bostConnes_isometry_vs_unitary_separation` (reusing `BostConnesGeneratorsBridge` & `BostConnesKMSPhaseTransition`). |
| **A4b** | Full Montgomery–Odlyzko GUE conjecture for zeta-zero spacings, hyperuniformity $\psi(x) - x = O(\sqrt{x}\ln^2 x)$, and Weil positivity on a spectral triple over $\operatorname{Spec}(\mathbb{Z})$. | `[bucket_3_open_debt]` *(and `[bucket_2_conditional]` where stated conditionally on RH / pair correlation)* | Explicitly excluded from M4 kernel claims; full GUE convergence, RH-conditional hyperuniformity error terms, and global spectral-triple Weil positivity remain open. |

---

## 3. Verified New Modules & Causal Dependency DAG

### 3.1 Verified Disjoint Modules (2,030 lines; 24 `def`/`structure`/`inductive`s; 87 `theorem`s)

1. **`lean/InfoGeometry/Arithmetic/CyclicShtukaArithmeticObstruction.lean` (M1 — 273 lines; 4 `def`s, 17 `theorem`s — `[kernel_verified]`):**
   - `int_tensor_int_collapse`, `int_tensor_int_linear_collapse`, `int_tensor_self_diagonal`, `int_kaehler_differential_subsingleton`, `int_kaehler_differential_eq_zero`, `int_derivation_eq_zero`
   - `innerDeriv`, `innerDeriv_mul`, `innerDeriv_sigmaZ_sigmaX_eq`, `innerDeriv_sigmaZ_sigmaX_ne_zero`
   - `monodromy_frobenius_pow`, `nilpotent_one_add_pow`, `logFrobeniusMat`, `jordanNilpotent_mul_logFrobeniusMat`, `jordanNilpotent_mul_logFrobeniusMat_pow`
   - `prime_orbit_log_length`, `primeDampingFactor_eq_exp`, `bohrSommerfeld_finite_place_balance`, `bohrSommerfeld_finite_place_exact_balance`
   - `arnold_residual_vs_jordan_winding`, `hadjiivanovMonodromy_trace_blind_to_winding`

2. **`lean/InfoGeometry/Algebra/HypercomplexLoxodromicOctonionKKT.lean` (M2 — 717 lines; 8 `def`/`structure`s + `Group WeylHeisenbergElem`, 35 `theorem`s [19 primary + 16 `@[simp]`] — `[kernel_verified]`):**
   - `mat2R_commuting_involution_complex_trivial`, `loxK4`, `loxJ4`, `loxK4_sq`, `loxK4_ne_one`, `loxK4_ne_neg_one`, `loxJ4_sq`, `loxK4_comm_loxJ4`, `loxodromic_exp_factorization`
   - `jordan_associator_sigmaZ_sigmaX_sigmaZ_zero` (clarifying zero associator for equal outer arguments), `jordan_associator_mat2R_witness` (non-associativity witness on `(sigmaZ, sigmaZ, sigmaX)`)
   - `matrix_ccr_trace_obstruction`, `banach_wintner_wielandt`
   - `symplecticForm`, `WeylHeisenbergElem`, `weylHeisenbergEquiv`, `weylW`, `weylW_cocycle_and_car_contrast`, `weylW_noncomm_and_invertible`
   - `leftMulAdd`, `leftMul_associator_defect`, `zornMatrix_leftMul_alternative_and_defect`, `leftMulZornCell`, `split_octonion_leftMul_associator_bridge`, `split_octonion_kkt_dimension_ladder`

3. **`lean/InfoGeometry/Canonical/MetaplecticShtukaFourOrganAudit.lean` (M3 — 505 lines; 8 `inductive`/`structure`/`def`s, 17 `theorem`s — `[kernel_verified]`):**
   - `abcCoord`, `abcCoord_mem_punctured01`, `logit_abcCoord_eq`, `abcCoord_scale_invariant`, `dlog01_scale_invariant`, `archimedean_blind_to_padic_witness`
   - `mat2R_transpose_massJ_mul`, `mat2R_symplectic_of_det_one`, `commutant_intertwiner_preserves`, `mat2R_noncommuting_intertwiner_witness`, `metaplectic_weil_covariance_pair`, `discrete_weyl_sylvester_cocycle`, `monodromy_trace_vs_nilpotent_winding`, `siegel_weil_rallis_conditional_L_value`
   - `bostSlope`, `bostSlope_directSum_bounds`
   - `Organ`, `Archetype`, `CandidateCarrier`, `OrganProfile`, `archetypeProfile`, `carrierProfile`, `archetype_lacks_verified_four_organ_closure`, `not_archetype_verified_four_organ_closure`, `four_organ_core_underdetermined`

4. **`lean/InfoGeometry/Spectral/AbelianMaurerCartanZetaGUEBounds.lean` (M4 — 535 lines; 4 `def`s, 18 `theorem`s — `[kernel_verified]`):**
   - `abelian_three_form_vanishes`, `commutator_self_trivial_abelian`, `mcPeriodIntegral`, `mcPeriodIntegral_eq_gutzwiller_primitivePeriod`, `rational_product_formula_log`
   - `log_primes_linearIndependent_rat`
   - `vonMangoldt_halfPlane_reexport`, `not_LSeriesSummable_vonMangoldt_of_re_le_one`, `abscissaOfAbsConv_vonMangoldt`, `not_summable_vonMangoldt_critical_complex`, `not_summable_vonMangoldt_critical_real`
   - `gueSineKernel`, `gueSineKernel_zero`, `gueSineKernel_mem_Icc`
   - `primeShift`, `primeShiftLeftInv`, `primeShiftLeftInv_mul_primeShift`, `P`, `P_apply`, `P_idem`, `P_ne_one`, `bostConnes_isometry_vs_unitary_separation`

### 3.2 Theorem-Backed Causal Dependency DAG

Every arrow below represents a verified Lean `import` + declaration reuse inside `/home/goutev/repos/info-geometry-lean-v4.36.0`:

```text
Mathlib (Kaehler, TensorProduct) ───────────────────────────────┐
RealDiracMassExtensions ──┬─────────────────────────────────────┼──▶ CyclicShtukaArithmeticObstruction (M1)
LogCftMonodromy ──────────┼──▶ MonodromyTraceExamples ──────────┤
BostConnesKMS ──▶ PrimeParityLogit ─────────────────────────────┤
BohrSommerfeldHolonomyQuantization ─────────────────────────────┤
ArnoldCohenMatrixResidualTopological ───────────────────────────┤
GuinandWeilExplicitFormulaBridge ───────────────────────────────┘

RealDiracMassExtensions ──┬─────────────────────────────────────┐
HestenesKreinOperatorCalculus ──────────────────────────────────┤
Core.JordanAssociator ──────────────────────────────────────────┤
ApollonianBipolarCayleyV4Dilation ──────────────────────────────┼──▶ HypercomplexLoxodromicOctonionKKT (M2)
FiniteSingleModeCAR ────────────────────────────────────────────┤
Zorn.{AssociatorObstruction, FirstQuantizedLeftRegular} ────────┤
KingdonSplitOctonion / BaezG2 / Albert / H3ZornTKK / KreinCl44 ─┘

BipolarLogDifferential / PrimeParityLogit ──────────────────────┐
Quantum.MetaplecticWeil / Weyl.WeylDisplacement ────────────────┼──▶ MetaplecticShtukaFourOrganAudit (M3)
SiegelWeilKudlaRallisBridge ────────────────────────────────────┤
RealDiracMassExtensions / LogCftMonodromy / MonodromyTraceExamples

BostConnesNativeZetaPartition / BostConnesSystem ───────────────┐
BostConnesGeneratorsBridge / BostConnesKMSPhaseTransition ──────┤
BostConnesWilsonLoop / ActualRiemannZetaVonMangoldtBridge ──────┼──▶ AbelianMaurerCartanZetaGUEBounds (M4)
IdeleClassZetaSymmetry / SelbergGutzwillerZetaBridge ───────────┤
MontgomeryGUEPairCorrelationBridge / WeilPositivity* / RiemannWeilTrace
```

*(Excluded `NO_OLEAN` / sibling-queued owners — `MaurerCartanVonMangoldtBridge`, `ConnesSpectralTriple`, `LogitKZTransport`, `SplitOctonionDaviauPeirce13Bridge`, etc. — are absent from every import graph above. Conceptual analogies from prose intake are never encoded as DAG edges.)*

---

## 4. Explicit Open Debt Quarantine (`[bucket_3_open_debt]`)

In strict compliance with `AGENTS.md` and `skills/epistemic-compilation/SKILL.md`, the following items are quarantined as `[bucket_3_open_debt]` and are **not** implied by any Lean module in this compilation:

1. **Alpöge Dec 7, 2026 `statements_only.tar.gz`:** 41 Lean files (7,424 lines), every proof terminated with `:= sorry`, with core definitions withheld (audited in `docs/ALPOGE_41_EPISTEMIC_COMPILATION_ADDENDUM.md`). Zero proof authority.
2. **External Nov 20, 2026 RH/GRH Archive (`alpo.ge/remark.pdf`):** Audited at metadata level in `docs/ALPOGE_REMARK_AUDIT.md` (Lean 4.33.1), not imported or replayed in `/home/goutev/repos/info-geometry-lean-v4.36.0`.
3. **Open Diophantine Conjectures & Height Bounds:** Strong/uniform `abc` over number fields, $h \le (1+\varepsilon)(r+d)+C$, Szpiro, effective Roth/Subspace, effective Mordell/Shafarevich, Vojta/Bombieri–Lang, Zilber–Pink, Skolem decidability, ERH/Artin/Dedekind.
4. **Albert's 1934 Non-Embeddability Theorem:** Formalizing Glennie's degree-8 $s$-identity and evaluating it to $\neq 0$ on $J_3(\mathbb{O}_s)$ (`H3Zorn ℝ`) to refute special-Jordan embeddings into all associative algebras.
5. **GUE / Hyperuniformity / Spectral-Triple Frontiers (Addendum):** Full Montgomery–Odlyzko GUE pair-correlation convergence for Riemann zeta zeros, RH-conditional hyperuniformity $\psi(x) - x = O(\sqrt{x}\ln^2 x)$ (`[bucket_2_conditional]` / `[bucket_3_open_debt]`), and global Weil positivity on an actual spectral triple over $\operatorname{Spec}(\mathbb{Z})$ (strictly separated from Bost–Connes non-invertible prime-shift isometries $\mu_p^* \mu_p = 1 \ne \mu_p \mu_p^*$).
6. **Global Homotopy, Prismatic & Analytic-Operator Frontiers:** $\operatorname{THH}(\mathbb{Z}) = \mathbb{Z} \wedge_{\mathbb{S}} \mathbb{Z}$, $\operatorname{TC}(\mathbb{Z})$, Habiro condensed *Ringgestalten*, Fargues–Fontaine $X_{\text{FF}}$, Fontaine $B_{\text{st}}$ / Hyodo–Kato cohomology, Floer homology / Picard–Lefschetz on symplectic manifolds, Type-III$_1$ von Neumann factors, unbounded self-adjoint CCR domain theory on $L^2(\mathbb{R})$, global Weil explicit formula contour integral on $(\operatorname{Im}\mathfrak{E})^\perp$, Arakelov compactifications / Hermitian vector bundle slope bounds, and the dilaton/phonon physical dictionary.

---

## 5. Observed Validation Scope Across M1–M4

- **Repository isolation:** Only the 5 task-owned files in `/home/goutev/repos/info-geometry-lean-v4.36.0` (`docs/CYCLIC_SHTUKA_OCTONION_EPISTEMIC_COMPILATION.md` and the 4 `.lean` modules M1–M4) were created; `/home/goutev/repos/info-geometry-lean` (`main`, `v4.34.1`), `lean/InfoGeometry/All.lean`, `lakefile.*`, and existing/sibling files are untouched.
- **Per-module Gate 1 verification results (all passed with `0` errors, `0` warnings under `-DwarningAsError=true`, `ZERO_DEBT_MATCHES` on `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`: True`, and clean `#print axioms` subsets of `[propext, Classical.choice, Quot.sound]`):**

| Milestone | Module | Lines | Public Decls | Locked Lake Build | `-DwarningAsError=true` | Debt Scan & `#print axioms` |
|---|---|---|---|---|---|---|
| **M1** | `InfoGeometry.Arithmetic.CyclicShtukaArithmeticObstruction` | 273 | 4 `def`, 17 `theorem` | `Build completed successfully (18355 jobs)`, exit `0` | Exit `0`, `0` warnings | `ZERO_DEBT_MATCHES`; `21/21` clean |
| **M2** | `InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT` | 717 | 8 `def`/`struct`, 35 `theorem` | `18708 jobs`, exit `0` | Exit `0`, `0` warnings | Zero debt; all public decls clean |
| **M3** | `InfoGeometry.Canonical.MetaplecticShtukaFourOrganAudit` | 505 | 8 `ind`/`struct`/`def`, 17 `theorem` | `18357 jobs`, exit `0` | Exit `0`, `0` warnings | Zero debt; all public decls clean |
| **M4** | `InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds` | 535 | 4 `def`, 18 `theorem` | `18293 jobs`, exit `0` | Exit `0`, `0` warnings | Zero debt; all public decls clean |

*(M1 checks and `#print axioms` audit ran directly in the M1 session; M2, M3, and M4 source files were inspected directly on disk and their Gate 1 build/check/axiom metrics are recorded from the verified milestone runs.)*
