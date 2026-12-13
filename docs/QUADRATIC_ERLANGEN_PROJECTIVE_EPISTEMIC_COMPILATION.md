# Epistemic Compilation: Quadratic Forms, Erlangen 2, Operator Projective Geometry, Petz–KMS, and Souriau–Siegel (`mathlib-v4.36.0`)

**Target checkout:** `/home/goutev/repos/info-geometry-lean-v4.36.0` (branch `mathlib-v4.36.0`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
**Status:** Five new disjoint library modules (`M1`–`M5`) and one cross-pillar kernel audit suite (`M6`) implemented and verified (**`5,664` total Lean lines**; **`92` public `def`s, `3` `structure`s, `1` `abbrev`, `1` public `instance`, `197` public `theorem`s, `6` cross-pillar `example`s**; **`603` kernel-audited declarations** across `M1`–`M5`). Scoped locked Lake build completed with **`18,465` jobs**, exit code **`0`**, **`0` errors**, **`0` non-module warnings**; `tests/QuadraticErlangenProjectiveAudit.lean` exited **`0`** with foundational axioms strictly **`[propext, Classical.choice, Quot.sound]`** (`0` `isUnsafe`/`isPartial`); prohibited-token `rg` scan returned **`0` matches**; Gate 2 cold-start reviews and Challenger empirical differential/boundary probes passed (`PASS` / `CHALLENGE PASS`). All edits are isolated to new disjoint files: no existing owners, `lean/InfoGeometry/All.lean`, `lakefile.*`, sibling `M` files, or `/home/goutev/repos/info-geometry-lean` (`main`, `v4.34.1`) were modified.

---

## 1. Structural Synthesis: $\Omega = (\mathcal{I}_{\mathrm{inv}}, \mathcal{F}_{\mathrm{lost}}, \mathcal{T}_{\mathrm{ord}}, \mathcal{B}_{\mathrm{ext}})$

Across Pillars 1–3 and Complements 4–5, every formalized claim separates invariant shadows from what scalar/trace projections erase, the ordered noncommutative bridges preserving operator structure, and explicit external/infinite-dimensional boundaries:

| Axis | Meaning in this formalization | Concrete Lean witnesses |
|---|---|---|
| **$\mathcal{I}_{\mathrm{inv}}$ (Invariant Surface)** | Polar metric invariants, unitary trace/charpoly/entropy orbits, Petz normalization & symmetry, Souriau $G$-invariant Legendre entropy, Möbius cross-ratio traces, and Cayley Shilov/contraction spectra | `clifford_anticomm_polar`, `casimirTracePow_unitary_invariant`, `unitary_diag_orbit_entropy_invariant`, `petz_normalization_and_symmetry`, `souriau_legendre_entropy_affine_invariant`, `trace_opCrossRatio_mobius_invariant`, `cayleyShilovEquiv`, `siegel_tube_cayley_strict_contraction` |
| **$\mathcal{F}_{\mathrm{lost}}$ (Forgetting Kernel & Frame Cost)** | Exact obstructions erased by scalar/commuting reductions: `±1` spinor sign & `U(1)` phase quotienting, leaf-crossing boost purity (`> 1/2`), outer factor-swap & transpose anti-automorphism, positivity without 2-positivity (`bellChoi` → `swapMatrix4`), Fierz mixedness defect (`ρ² - ρ ≠ 0`), handed ray asymmetry (`X Y⁻¹ ≠ Y⁻¹ X`), one-sided shifts (`S* S = 1 ≠ S S*`), Kato `2π` sheet swap / `4π` monodromy, noncommutative Pappus obstruction (`2 • massJ ≠ 0`), and non-exact symplectic 2-cocycle (`[Σ] ≠ 0 ∈ H²(ℝ², ℝ)`) | `densityProj_neg`, `boostState_purity_strict_leaf_crossing`, `outer_automorphism_exists`, `mat2_transpose_not_inner`, `transpose_not_2_positive`, `fierzDefect_binary_mixture`, `handed_rays_distinct_mat2`, `unilateralShift_no_right_inverse`, `kato_two_pi_swap_four_pi_monodromy`, `pappus_mat2R_countermodel`, `abelianTwoCocycle_not_exact` |
| **$\mathcal{T}_{\mathrm{ord}}$ (Ordered Bridge & Symmetry Class)** | Noncommutative Clifford bivector Lie actions, nontrivial `Mat2R` metriplectic split, bimodule conditional expectations, crossed-product covariant representations, `exp(tH)` → bimodal Riccati & `GL₃(B)` Riccati + smooth graph-projector conjugation, Zelikin/Hua cross-ratio inner-gauge covariance, associative Desargues collinearity, `A ↔ Aᵒᵖ` duality, KMB isometric lift of Fisher–Souriau covariance, and Cayley-disk Siegel tube embedding | `bivector_vector_lie_action`, `cliffordMetriplectic_nontrivial_split`, `ConditionalExpectation.bimodule_mul`, `complexConjCovariantRep`, `exp_flow_projects_to_bimodal_riccati`, `smooth_conjugated_graphProj_idem`, `opCrossRatio_mobius_gauge_covariant`, `desargues_collinear`, `leftProjectiveIncidence_iff_op`, `gl3_exp_flow_riccati`, `kmb_centeredCharge_real_lift`, `cayley_disk_defect_identity` |
| **$\mathcal{B}_{\mathrm{ext}}$ (Scope, Hypothesis, & Open-Debt Boundary)** | Explicit finite-dimensional (`Fin 2`, `Fin 3`, `Fin n`), invertibility (`IsUnit`), and positivity hypotheses, plus unformalized infinite-dimensional Type III₁, unbounded modular, $L^2(\mathbb{R})$ Hilbert-transform, and Banach contour-integral extensions | `[accepted_limited_scope]` annotations across `M1`, `M2`, `M4`, `M5`, `[bucket_2_conditional]` hypotheses (`IsUnit`, `PosSemidef`, `ChargesSeparateDirections`), and `[bucket_3_open_debt]` (§5) |

---

## 2. Reused Repository Owners

All five library modules (`M1`–`M5`) import **only** strictly clean (`M = False`, compiled `.olean` present, zero transitive `M` dependencies) owners in `/home/goutev/repos/info-geometry-lean-v4.36.0`. No `M`-status modules (such as `KreinSpace`, `CuntzTensorQuotient`, `FiniteMatrix`, `SouriauOnsagerBKMPositivity`, `CertifiedInverseKernel`, or `GrassmannianTower`) and no vacuous `commutatorAnticommutatorSystem` wrappers were imported or used:

| Existing strictly-OK owner / verified `v4.36.0` module | Reused declarations & structures | Consumer module(s) |
|---|---|---|
| `InfoGeometry.Algebra.CliffordGA` | `clifford_square_eq_quadratic_form`, `clifford_orthogonal_vectors_anticommute`, `symPart`, `antiPart`, `hestenes_decomposition`, `expRotor`, `expRotor_add_two_pi`, `expRotor_add_two_pi_sandwich`, `clifford_product_sq_eq_neg_quadratic_product_of_orthogonal` | `M1` |
| `InfoGeometry.Clifford.RealDiracMassExtensions` | `Mat2R`, `sigmaZ`, `sigmaX`, `massJ`, `pauli_real_relations` | `M1`, `M2`, `M3`, `M4` |
| `InfoGeometry.Physics.HestenesKreinOperatorCalculus` | `exp_of_sq_eq_neg_one`, `exp_of_sq_eq_one` | `M1`, `M3` |
| `InfoGeometry.Algebra.GradedNullconeDaviauFierzBridge` | `ChiralDiracSpinor`, `fierzScalar`, `fierzPseudoscalar`, `kreinProbDensity`, `chiralAxialDensity`, `vectorGaugeAct`, `daviau_vector_su2_preserves_chiral_pairing` | `M1` |
| `InfoGeometry.Canonical.MetriplecticCore` | `commutator`, `commutator_skew`, `MetriplecticSystem`, `MetriplecticSystem.leibniz_H_H_eq_zero`, `MetriplecticSystem.leibniz_entropy_eq_metric_right` | `M1` |
| `InfoGeometry.Topology.Metriplectic` | `MetriplecticStructure`, `totalEvolution`, `energy_conservation`, `entropy_evolution` | `M1` |
| `InfoGeometry.Algebraic.JordanCliffordLieSplit` | `jordanProduct`, `lieBracket`, `jordanProduct_comm` | `M1` |
| `InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit` | `J1`, `J2`, `J3`, `casimir_hyperboloid_identity`, `poincarePoissonBracket`, `poincarePoissonBracket_skew` | `M1` |
| `InfoGeometry.Clifford.PhaseBoostPrimeParity` *(verified `v4.36.0`)* | `boostState`, `exp_boost_matrix`, `trace_exp_boost`, `boostState_00` | `M1` |
| `InfoGeometry.Clifford.OrderedPauliIndependence` *(verified `v4.36.0`)* | Imported into `M1` context (ordered Pauli noncommuting monomial baseline) | `M1` |
| `InfoGeometry.Arithmetic.PrimeParityLogit` *(verified `v4.36.0`)* | `logistic`, `two_mul_logistic_sub_one` | `M1`, `M3`, `M4` |
| `InfoGeometry.Canonical.LogitKZTransport` *(verified `v4.36.0`)* | `hasDerivAt_logistic` | `M1` (import), `M3` |
| `InfoGeometry.Algebra.IdempotentProjector` | `IsIdempotent`, `compIdempotent` | `M1`, `M2`, `M3` |
| `InfoGeometry.Algebra.GrassmannianCartanTower` | `decomposable_exterior_blade_square_zero`, `ringBladeTwo` | `M1`, `M3` |
| `InfoGeometry.Algebra.PeirceLieJordanResolution` | `cornerOp`, `cornerOp_resolution` | `M2` |
| `InfoGeometry.Algebra.AssociativeRegularCommutant` | `leftRegular`, `rightRegular`, `leftRegular_apply`, `rightRegular_apply`, `leftRegularCommutant`, `leftRegularCommutant_eq_rightRegular_range` | `M2` |
| `InfoGeometry.Algebra.QuadraticCrossedProduct` | `matrix`, `complexGlideMatrix`, `coefficientEmbedding`, `glide_mul_coefficient`, `complexCoefficientIMatrix`, `complex_glide_coefficient_noncommutative` | `M2` |
| `InfoGeometry.Canonical.OperatorErlangenFixedPoints` | `fixedPointSubsemiring`, `mem_fixedPointSubsemiring_iff` | `M2` |
| `InfoGeometry.Canonical.ErlangenOperator2` | `ErlangenOperatorDatum`, `ErlangenOperatorDatum.ErlangenOperatorGeometry`, `ErlangenOperatorDatum.erlangen_operator_geometry_closure` | `M2` |
| `InfoGeometry.Canonical.QutritGellMannFierz` | `standard_gellMann_fierz`, `QutritGellMannCasimir.standardGellMannTracelessFamily` | `M2` |
| `InfoGeometry.Analysis.OperatorRootLimits` *(verified `v4.36.0`)* | `tendsto_nat_mul_exp_div_sub_one` | `M3` |
| `InfoGeometry.Analysis.BanachProductLimit` *(verified `v4.36.0`)* | `tendsto_euler_exp` | `M3` |
| `InfoGeometry.Algebra.ShearMonodromy` *(verified `v4.36.0`)* | `shearM`, `lambdaPlus`, `lambdaMinus`, `lambdaPlus_add_lambdaMinus`, `lambdaPlus_sq`, `lambdaPlus_pos`, `lambdaMinus_eq_inv_lambdaPlus` | `M3` |
| `InfoGeometry.OperatorAlgebra.OperatorMobiusAction` | `OperatorPair`, `operatorMobiusAction`, `operatorMobiusAction_apply` | `M3` |
| `InfoGeometry.OperatorAlgebra.OperatorRiccatiRowChart` | `rowRiccatiVelocity` | `M3` |
| `InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative` | `hasDerivAt_ringInverse_curve` | `M3`, `M4` |
| `InfoGeometry.Algebra.SteinbergMoebiusProjectiveLine` | `PureNonCommutativeOperatorSpine.conePlus`, `PureNonCommutativeOperatorSpine.projChartPlus`, `PureNonCommutativeOperatorSpine.projChartPlus_idem` | `M3` |
| `InfoGeometry.Twistor.PluckerGraphChartEquiv` + `PluckerInfinityChart` | `normalizedGraphEquiv`, `kleinQ`, `Plucker6.p23` | `M3` |
| `InfoGeometry.Canonical.FiniteMatrixTomitaPolar` | `hsInner`, `hsInner_self_eq_sum_sq`, `expAdFlow`, `PositiveRealDensityFactor`, `state`, `modularOp`, `modularOp_kms_identity` | `M1`, `M4`, `M5` |
| `InfoGeometry.Canonical.KuboMoriBogoliubovMetric` | `FaithfulDensityState`, `FaithfulDensityState.bkmWeight`, `FaithfulDensityState.bkmInnerProduct`, `FaithfulDensityState.bkm_metric_pos_def`, `FaithfulDensityState.modularStripCorrelation`, `modularStripCorrelation_zero`, `modularStripCorrelation_one`, `modularStripCorrelation_reflection` | `M4`, `M5` |
| `InfoGeometry.InformationGeometry.BKMMetricModularBridge` | `BKM.bkmWeightScalar`, `BKM.bkmInnerProduct`, `BKM.bkmInnerProduct_log_density_transpose_eq`, `BKM.bkm_classical_fisher_reduction`, `diagObservable` | `M4`, `M5` |
| `InfoGeometry.Thermo.OnsagerOperatorClosure` | `OnsagerCasimirSystem`, `OnsagerCasimirSystem.ParityOnsagerSystem`, `OnsagerCasimirSystem.totalGenerator` | `M4` |
| `InfoGeometry.Algebraic.ProjectiveLineRationalDivisor` | Imported into `M4` context (rational projective-line divisor owner) | `M4` |
| `InfoGeometry.Projective.HestenesZieglerPappus` | `bracket3`, `pappus_bracket_identity` | `M4` |
| `InfoGeometry.Clifford.LogCftMonodromy` | `jordanNilpotent`, `hadjiivanovMonodromy`, `lcftPhase` | `M4` |
| `InfoGeometry.Dynamics.MatrixZetaSpectralDisk` *(verified `v4.36.0`)* | `det_one_sub_smul_fin2`, `cayley_hamilton_fin2` | `M4` |
| `InfoGeometry.Dynamics.MonodromyTraceExamples` *(verified `v4.36.0`)* | `hadjiivanovMonodromy_pow_trace` | `M4` |
| `InfoGeometry.Algebraic.CartanSouriauAffineCocycle` | `Datum`, `AffineMomentMap`, `affineAction`, `theta_cocycle` | `M5` |
| `InfoGeometry.Algebraic.CartanSouriauMassieu` | `Family`, `massieu`, `partition`, `unnormalizedWeight`, `energy`, `directionalCharge`, `chargeMean`, `chargeCovariance`, `chargeCovarianceMatrix`, `centeredCharge`, `ChargesSeparateDirections`, `chargeCovariance_symm`, `chargeCovariance_posSemidefinite`, `chargeCovariance_posDef_of_separatesDirections`, `probability`, `probability_pos`, `probability_sum_one` | `M5` |
| `InfoGeometry.Canonical.SouriauCoadjointOrbitSymplecticReduction` | `SouriauReduction.kksForm`, `SouriauReduction.CoadjointIsotropyData`, `SouriauReduction.reducedKKSForm` | `M5` |
| `InfoGeometry.Canonical.SouriauFenchelOnsagerBridge` | `operatorLegendre_entropy_affineCoAd_invariant` | `M5` |
| `InfoGeometry.Canonical.SouriauCoadjointCovariance` | `SouriauCoadjoint.SouriauThermodynamicAction`, `SouriauCoadjoint.coadjoint`, `SouriauCoadjoint.souriauEntropy`, `SouriauCoadjoint.souriau_entropy_linear_invariance` | `M5` |
| `InfoGeometry.Geometry.RealSiegelSpace` | `Cartan.RealSiegelSpace` | `M5` |
| `InfoGeometry.Geometry.SiegelSplitCliffordBridge` | `siegelMat`, `siegelGraph_im_hermitian_pos` | `M5` |

---

## 3. Claim Ledger & Proved Modules (M1–M6)

Exact file-size and declaration totals verified directly on disk (`wc -l` + declaration parse) and confirmed by `tests/QuadraticErlangenProjectiveAudit.lean`:

| Deliverable | File path | Lines | Public `def`/`structure`/`abbrev`/`instance` | Public `theorem`/`example` | Audited kernel decls |
|---|---|---|---|---|---|
| **M1 (Pillar 1)** | `lean/InfoGeometry/Clifford/CliffordQuadraticMomentumLeaves.lean` | 911 | 11 `def` | 41 `theorem` | 80 |
| **M2 (Pillar 2)** | `lean/InfoGeometry/OperatorAlgebra/OperatorErlangenFierzRecoupling.lean` | 871 | 23 `def`, 2 `structure`, 1 `instance` | 33 `theorem` | 159 |
| **M3 (Pillar 3)** | `lean/InfoGeometry/Projective/OperatorProjectiveLineRiccati.lean` | 1,137 | 13 `def`, 1 `abbrev` | 41 `theorem` | 103 |
| **M4 (Complement 4)** | `lean/InfoGeometry/Canonical/OperatorHerglotzPetzPuncturedGeometry.lean` | 1,549 | 27 `def` | 36 `theorem` | 148 |
| **M5 (Complement 5)** | `lean/InfoGeometry/Canonical/SouriauMassieuSiegelKMSLift.lean` | 968 | 18 `def`, 1 `structure` | 46 `theorem` | 113 |
| **M6 (Audit Suite)** | `tests/QuadraticErlangenProjectiveAudit.lean` | 228 | 0 | 6 `example` (+ 49 `#check`) | — |
| **Total** | **6 Lean files** | **5,664** | **92 `def`, 3 `structure`, 1 `abbrev`, 1 `instance`** | **197 `theorem`, 6 `example`** | **603** |

*(Private helpers omitted from public totals: M1 has 2 `private lemma`s, 3 `private theorem`s, 1 `local instance`; M2 has 2 `private def`s, 2 `private theorem`s; M3 has 5 `private lemma`s, 1 `private theorem`, 2 `local instance`s; M4 has 6 `private lemma`s; M5 has 2 `private theorem`s. All 603 kernel declarations—public, private, and generated structure/equation helpers—are audited by M6.)*

### 3.1 `lean/InfoGeometry/Clifford/CliffordQuadraticMomentumLeaves.lean` (911 lines; 11 `def`s, 41 `theorem`s; `80` audited decls)

- **Clifford Quotient Split:**
  - `clifford_anticomm_polar`, `wedgeBivector`, `clifford_product_metric_bivector_split`, `clifford_product_jordan_lie_split` `[kernel_verified]` — splits `ι Q u * ι Q v` in `CliffordAlgebra Q` into symmetric scalar metric `(1/2) • polar Q u v` and antisymmetric bivector `wedgeBivector Q u v`, matching `JordanCliffordLieSplit`.
  - `bivector_vector_lie_action`, `bivector_commutator_orthogonal` `[kernel_verified]` — proves `[u ∧ v, w] = polar Q v w • u - polar Q u w • v` and `[u ∧ v, v ∧ w] = (2 * Q v) • (u ∧ w)` for pairwise orthogonal generators.
  - `mat2R_sigmaZ_sigmaX_noncomm`, `clifford_two_pi_spinor_sign_flip`, `exterior_blade_vs_clifford_bivector` `[kernel_verified]` — witnesses noncommutativity `sigmaZ * sigmaX ≠ sigmaX * sigmaZ`, cancellation of `expRotor B (θ + 2π) = -expRotor B θ` under quadratic sandwiching, and the contrast `ιMulti² = 0` vs. `(ι Q u * ι Q v)² = -(Q u * Q v)`.
- **Spinor Bilinears as Equivariant Quadratic Momentum Maps:**
  - `densityProj`, `spinorBilinear`, `spinorMomentum`, `densityProj_neg`, `spinorMomentum_neg`, `densityProj_u1_invariant`, `spinorMomentum_u1_invariant`, `spinorBilinear_eq_trace_densityProj`, `densityProj_unitary_equivariant`, `spinorMomentum_unitary_equivariant`, `densityProj_hermitian`, `densityProj_idem_of_norm_one`, `densityProj_isIdempotent_of_norm_one`, `chiralSpinor_sign_flip_and_gauge_invariance` `[kernel_verified]` `[accepted_limited_scope]` — cancels `±1` spinor signs and `U(1)` phases, establishes `U(n)` coadjoint equivariance `densityProj (U *ᵥ ψ) = U * densityProj ψ * Uᴴ` and `J_a(U ψ) = Tr((Uᴴ Γ_a U) ψ ψᴴ)`, proves rank-1 Fierz idempotence at `‖ψ‖² = 1`, and connects to `ChiralDiracSpinor`. *Scope barrier:* finite `Fin n` spinor space; infinite-dimensional spinor bundles are `[bucket_3_open_debt]`.
- **Lie–Poisson Foliation into Coadjoint / Isocasimir / Isoentropic Leaves:**
  - `unitaryConj`, `unitaryConj_pow_succ`, `casimirTracePow_unitary_invariant` `[kernel_verified]` `[accepted_limited_scope]` — unitary invariance of `Tr(ρ^k)`, `det ρ`, and `charpoly ρ` on `M_n(ℂ)`.
  - `spectralVonNeumannEntropy`, `spectralVonNeumannEntropy_perm_invariant`, `spectralVonNeumannEntropy_nonneg`, `unitary_diag_orbit_entropy_invariant` `[kernel_verified]` `[accepted_limited_scope]` — permutation invariance, nonnegativity on `[0, 1]^n`, and isoentropic invariance across unitary orbits `U diag(p) Uᴴ = V diag(q) Vᴴ`. *Scope barrier:* Type II/III von Neumann entropy `Tr(ρ log ρ)` is `[bucket_3_open_debt]`.
  - `liePoissonBracket`, `liePoissonBracket_skew`, `liePoissonBracket_casimir_zero`, `liePoissonBracket_tracePow_casimir_zero`, `commutator_flow_preserves_trace_pow` `[kernel_verified]` — proves skew-symmetry and `{C_k, G}(μ) = 0` / `Tr(ρ^m [H, ρ]) = 0`.
- **Conservation vs. Leaf-Crossing Metriplectic / Clifford Split:**
  - `skew_vs_symm_generator_squares`, `exp_skew_massJ_orthogonal`, `orthogonal_flow_preserves_trace_pow`, `orthogonal_flow_preserves_trace_sq` `[kernel_verified]` — skew generator `massJ^2 = -1` produces orthogonal flows `exp(t • massJ)` preserving all `Tr(ρ^k)` and coinciding with `expAdFlow massJ (-t) ρ`.
  - `boostState_purity`, `boostState_purity_zero`, `boostState_purity_strict_leaf_crossing`, `boostState_logistic_tanh_readout` `[kernel_verified]` — symmetric boost generator `sigmaZ^2 = +1` yields purity `(exp(2t) + exp(-2t))/(exp t + exp(-t))^2`, strictly crossing from `1/2` at `t = 0` to `> 1/2` for all `t ≠ 0`.
  - `perpMassJ`, `cliffordMetric`, `cliffordMetric_symm`, `cliffordMetric_massJ_right`, `cliffordMetric_massJ_left`, `cliffordMetriplecticSystem`, `cliffordMetriplecticStructure`, `cliffordMetriplectic_nontrivial_split`, `su11_leaf_and_poincare_bridge` `[kernel_verified]` — builds a **nontrivial** (`H = massJ ≠ 0`, `S = 1 ≠ 0`, `poisson sigmaX H ≠ 0`, `metric S S = 1 ≠ 0`) `MetriplecticSystem` and `MetriplecticStructure` on `Mat2R` without `commutatorAnticommutatorSystem`.

### 3.2 `lean/InfoGeometry/OperatorAlgebra/OperatorErlangenFierzRecoupling.lean` (871 lines; 23 `def`s, 2 `structure`s, 1 `instance`, 33 `theorem`s; `159` audited decls)

- **Inner vs. Outer Automorphisms & Erlangen Invariants:**
  - `innerAlgEquiv`, `innerAlgEquiv_apply`, `innerAlgEquiv_fixes_center` `[kernel_verified]` — inner unit conjugation fixes the center of any associative `R`-algebra `A`.
  - `swapFactorEquiv`, `outer_automorphism_exists`, `mat2_transpose_antiAut`, `sigmaZ_sigmaX_noncommute`, `mat2_transpose_not_inner` `[countermodel_found]` `[kernel_verified]` — proves factor-swap on `Mat2R × Mat2R` moves central `(1, 0)` to `(0, 1)` (not inner), and matrix transpose reverses `sigmaZ * sigmaX` multiplication order (not inner).
  - `instMulSemiringActionSwap`, `swap_fixedPointSubsemiring_eq_diagonal`, `mat2ConjugationErlangenDatum`, `mat2Conjugation_erlangen_geometry` `[kernel_verified]` — instantiates `OperatorErlangenFixedPoints` (fixed subsemiring = diagonal `{(A, A)}`) and `ErlangenOperator2` closure.
- **Commutant & Two-Sided Bimodule Conditional Expectations:**
  - `subalgebraCommutant`, `subalgebraCommutant_center`, `subalgebraCommutant_univ_iff_leftRegularCommutant` `[kernel_verified]` — connects relative commutants to `AssociativeRegularCommutant.leftRegularCommutant_eq_rightRegular_range`.
  - `ConditionalExpectation` (`structure`), `ConditionalExpectation.fixes_subalgebra`, `ConditionalExpectation.left_module`, `ConditionalExpectation.right_module`, `diagSubalgebra`, `diagConditionalExpectation`, `diagConditionalExpectation_apply` `[kernel_verified]` `[accepted_limited_scope]` — proves two-sided bimodule intertwining `E(b₁ a b₂) = b₁ E(a) b₂` in general and on diagonal `M_n(ℂ)`. *Scope barrier:* infinite-dimensional normal von Neumann conditional expectations are `[bucket_3_open_debt]`.
- **Crossed-Product Covariant Representations:**
  - `CovariantRepresentation` (`structure`), `covariant_mul_commute_law`, `covariant_comp_law`, `complexConjAut`, `complexGlideUnit`, `complexConjCovariantRep`, `complexConjCovariantRep_noncommutative` `[kernel_verified]` — concrete noncommutative `ℤ/2ℤ` crossed-product covariant representation of complex conjugation inside `M₂(ℂ)` reusing `QuadraticCrossedProduct`.
- **Matrix Positivity vs. 2-Positivity Failure:**
  - `IsMatrixPositive`, `blockMap2`, `IsMatrix2Positive`, `transpose_isMatrixPositive`, `bellChoi`, `bellChoi_posSemidef`, `swapMatrix4`, `blockMap2_transpose_bellChoi` `[kernel_verified]` — `Matrix.transpose` preserves `PosSemidef` on `M_n(ℂ)`, and `(id₂ ⊗ T)(bellChoi) = swapMatrix4`.
  - `swapMatrix4_not_posSemidef`, `transpose_not_2_positive` `[countermodel_found]` `[kernel_verified]` — singlet vector `w = |0, 1⟩ - |1, 0⟩` yields `⟨w, swapMatrix4 w⟩ = -2 < 0`, refuting 2-positivity (and hence complete positivity) of transposition.
- **Fierz Rank-1 Idempotence, Fierz Defect / Linear Entropy & 4-Point Recoupling:**
  - `rankOneOp`, `fierz_rankOne_idem`, `rankOneOp_idem_of_unit`, `rankOneOp_peirce_resolution`, `fierzDefect`, `fierzDefect_eq_zero_iff`, `linearEntropy`, `fierzDefect_binary_mixture` `[kernel_verified]` — exact Fierz defect `p(p - 1)(P₁ + P₂)` and linear entropy `2p(1 - p)` (`> 0` and defect `≠ 0` for `0 < p < 1`).
  - `swapMatrix4_sq`, `pauliX`, `pauliY`, `pauliZ`, `swapMatrix4_eq_pauli_fierz_completeness`, `swapMatrix9`, `gellMann_fierz_swap_link`, `recouplingF`, `recoupling_F_involution`, `isingRecouplingF`, `isingRecouplingF_involution` `[kernel_verified]` — 2-qubit Pauli Fierz swap completeness, `SU(3)` Gell-Mann swap link via `QutritGellMannFierz.standard_gellMann_fierz`, and involutive 2×2 Ising fusion recoupling `F² = 1`.

### 3.3 `lean/InfoGeometry/Projective/OperatorProjectiveLineRiccati.lean` (1,137 lines; 13 `def`s, 1 `abbrev`, 41 `theorem`s; `103` audited decls)

- **Handed Operator Rays:**
  - `rightRay`, `leftRay`, `rightRay_mul_right_unit`, `leftRay_mul_left_unit` `[kernel_verified]` — invariance of `X Y⁻¹` under right units and `Y⁻¹ X` under left units in any `[Ring A]`.
  - `handed_rays_distinct_mat2` `[countermodel_found]` `[kernel_verified]` — explicit `Mat2R` unit witness with `rightRay X Y ≠ leftRay X Y`.
- **Operator Möbius Action & Cayley Transform:**
  - `opMobius`, `opMobius_eq_rightRay_of_action`, `opMobius_mul` `[kernel_verified]` `[bucket_2_conditional]` — fractional-linear composition `opMobius M₁ (opMobius M₂ Z) = opMobius (M₁ * M₂) Z` under explicit denominator `IsUnit` hypotheses, compatible with `OperatorMobiusAction`.
  - `cayleyTransform`, `invCayleyTransform`, `cayleyTransform_eq_opMobius`, `invCayleyTransform_eq_opMobius`, `cayley_invCayley`, `invCayley_cayley` `[kernel_verified]` `[bucket_2_conditional]` — two-sided inverse laws under `IsUnit (Δ + 1)`, `IsUnit (1 - W)`, `IsUnit (2 : A)`.
- **Linear Lie Exponential Flow & Noncommutative Bimodal Riccati:**
  - `lieFlow2`, `lieFlow2_add`, `lieFlow2_zero`, `lieFlow2_mul_neg`, `lieFlow2_neg_mul`, `hasDerivAt_lieFlow2`, `exp_flow_projects_to_bimodal_riccati` `[kernel_verified]` `[bucket_2_conditional]` — over any complete real Banach algebra `[NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]`, `exp(t • H)` projects on its right-ray chart (where `IsUnit (Y t)`) to `Ż = H 0 1 + H 0 0 * Z - Z * H 1 1 - Z * H 1 0 * Z`.
  - `riccati_logistic_specialization`, `lieFlow2_logisticGen`, `riccati_logistic_global`, `lieFlow2_euler_and_root_limit`, `opMobius_shearM_fixedPoint`, `rowRiccati_opposite_eq_bimodal`, `riccati_hyperbolic_specialization`, `riccati_hyperbolic_tanh_global` `[kernel_verified]` — exact `logistic t` and `Real.tanh t` global flows, `BanachProductLimit.tendsto_euler_exp` / `OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one` limits, `ShearMonodromy` fixed point `-lambdaPlus`, and `MulOpposite` duality with `rowRiccatiVelocity`.
- **Smooth Graph-Projector Conjugation Unifying Plücker & Fierz:**
  - `graphProj`, `graphProj_idem`, `graphProj_isIdempotent`, `graphProj_stabilizes_ray`, `hermGraphProj`, `hermGraphProj_idem`, `hermGraphProj_hermitian`, `hermGraphProj_stabilizes_ray`, `graphProj_steinberg_peirce_link`, `graphProj_plucker_link` `[kernel_verified]` — idempotence of `graphProj Z` and Hermitian Fierz `hermGraphProj Z`, unifying `PluckerGraphChartEquiv.normalizedGraphEquiv`, `IdempotentProjector`, `GrassmannianCartanTower.ringBladeTwo`, and `SteinbergMoebiusProjectiveLine.projChartPlus_idem`.
  - `conjugatedGraphProj`, `smooth_conjugated_graphProj_idem`, `smooth_conjugated_graphProj_stabilizes`, `hasDerivAt_conjugatedGraphProj` `[kernel_verified]` — `P(t) = exp(tH) P(Z₀) exp(-tH)` remains idempotent and obeys the Lax ODE `P'(t) = [H, P(t)]` for **all `t : ℝ`**, including across affine-chart denominator singularities.
- **Inner-Gauge Covariance of Zelikin/Hua Operator Cross-Ratio:**
  - `opCrossRatio`, `mobiusGaugeFactor`, `opMobius_sub_eq`, `opCrossRatio_mobius_gauge_covariant`, `trace_opCrossRatio_mobius_invariant` `[kernel_verified]` `[bucket_2_conditional]` — exact noncommutative conjugation `opCrossRatio (M·Z₁)..(M·Z₄) = W(Z₁) * opCrossRatio Z₁..Z₄ * W(Z₁)⁻¹` under unit conditions, yielding strict trace invariance on `M_n(K)`.
- **One-Sided Invertibility Asymmetry:**
  - `SeqSpace`, `unilateralShift`, `backwardShift`, `backwardShift_mul_unilateralShift` `[kernel_verified]` — `S* S = 1` on `Module.End ℝ (ℕ → ℝ)`.
  - `unilateralShift_mul_backwardShift_ne_one`, `unilateralShift_no_right_inverse`, `backwardShift_no_left_inverse` `[countermodel_found]` `[kernel_verified]` — `S S* ≠ 1`, no right inverse for `S`, and no left inverse for `S*`.

### 3.4 `lean/InfoGeometry/Canonical/OperatorHerglotzPetzPuncturedGeometry.lean` (1,549 lines; 27 `def`s, 36 `theorem`s; `148` audited decls)

- **Operator Herglotz–Nevanlinna / Cayley Equivalence & Kramers–Kronig Split:**
  - `herglotzRealPart`, `herglotzImagPart`, `herglotzRealPart_isHermitian`, `herglotzImagPart_isHermitian`, `herglotz_cartesian_split`, `herglotzImagPart_eq_zero_iff_isHermitian` `[kernel_verified]` — Cartesian Hermitian decomposition `M = Re M + i • Im M`.
  - `cayleyUpperToDisk`, `cayleyDiskToUpper`, `cayley_disk_defect_identity`, `herglotz_posDef_iff_contraction`, `cayleyShilovEquiv` `[kernel_verified]` `[accepted_limited_scope]` — exact identity `1 - Wᴴ W = 4 Rᴴ (Im M) R`, `(Im M).PosDef ↔ (1 - Wᴴ W).PosDef`, and bijection `{M | IsUnit (M + iI) ∧ M = Mᴴ} ≃ {W | Wᴴ W = 1 ∧ IsUnit (1 - W)}` for `Fin n` matrices.
  - `discreteResolvent`, `discreteResolvent_kramers_kronig_split`, `discreteResolvent_upper_half_plane` `[kernel_verified]` — exact dispersive/dissipative real/imaginary split and strict `0 < Im G(x + iη)` for nonnegative discrete spectral weights. *Open debt:* infinite-dimensional Nevanlinna integral & $L^2(\mathbb{R})$ Kramers–Kronig Hilbert transform (`[bucket_3_open_debt]`).
- **Petz Operator-Monotone Metrics, Onsager–Casimir Split & KMS Reciprocity:**
  - `petzSLD`, `petzKMB`, `petzHarmonic`, `petz_normalization_and_symmetry`, `petzKMB_pos`, `petz_monotone_ordering`, `petzSLD_modular_tanh`, `bkmWeightScalar_eq_petzKMB`, `bkmWeight_eq_petzKMB` `[kernel_verified]` — proves `f(1) = 1`, `t f(1/t) = f(t)`, `petzHarmonic ≤ petzKMB ≤ petzSLD` on `(0, ∞)`, `(1 - exp(-K))/(1 + exp(-K)) = tanh(K/2)`, and exact bridge to `BKMMetricModularBridge` and `KuboMoriBogoliubovMetric`.
  - `symPartMat`, `skewPartMat`, `symPartMat_add_skewPartMat`, `onsager_casimir_matrix_split`, `onsager_casimir_matrix_totalGenerator`, `pauliParityOnsagerSystem` `[kernel_verified]` `[accepted_limited_scope]` — `Fin n` matrix realization of `OnsagerCasimirSystem` and `ParityOnsagerSystem` with `sigmaZ` time reversal.
  - `kms_fdt_tanh_coth_reciprocity`, `kms_tomita_state_reciprocity` `[kernel_verified]` — proves `tanh(βω/2) * coth(βω/2) = 1`, `2 * logistic(βω) - 1 = tanh(βω/2)`, and finite Tomita KMS identity.
- **Punctured $\mathbb{P}^1(\mathcal{A})$: Spectral Divisors, Riesz Projections & Kato $4\pi$ Monodromy:**
  - `isSpectralPuncture01`, `isSpectralPuncture01_iff_det`, `not_spectralPuncture01_fin2_iff`, `diag_one_zero_isSpectralPuncture01` `[kernel_verified]` — spectral divisor characterization via `MatrixZetaSpectralDisk.det_one_sub_smul_fin2`.
  - `rieszTwoStateProjector`, `rieszTwoState_idempotent_orthogonal`, `rieszTwoState_of_trace_det` `[kernel_verified]` — exact algebraic orthogonal idempotent resolution via `cayley_hamilton_fin2`.
  - `katoEPMatrix`, `katoEPRoot`, `katoEP_charpoly_eq`, `katoEPRoot_sq`, `katoProjectorPlus`, `katoProjectorMinus`, `kato_two_pi_swap_four_pi_monodromy`, `katoEP_parabolic_jordan_link` `[kernel_verified]` — proves `katoEPMatrix` is `2π`-periodic while `katoEPRoot (θ + 2π) = -katoEPRoot θ` swaps `P₊ ↔ P₋` and `4π` restores both, linking to `LogCftMonodromy.jordanNilpotent` and `MonodromyTraceExamples`. *Open debt:* general Banach Cauchy Riesz contour integral (`[bucket_3_open_debt]`).
- **Punctured $\mathbb{P}^2(\mathcal{A})$: Desargues, Pappus Countermodel, $\mathcal{A} \leftrightarrow \mathcal{A}^{\text{op}}$, `Conf(A)` Ternary Softmax & $\mathrm{GL}_3(\mathcal{A})$ Riccati:**
  - `desarguesSide`, `desargues_side_intersection`, `desargues_collinear` `[kernel_verified]` — over any associative `[Ring A]` with distinct invertible scales `β₁, β₂, β₃ : Aˣ`, proves `q₁₂ + q₂₃ + q₃₁ = 0` and simultaneous left-span membership.
  - `orderedBracket3`, `pappusOrderedObstruction`, `pappusOrderedObstruction_comm_eq_zero` `[kernel_verified]` vs. `pappus_mat2R_countermodel` `[countermodel_found]` `[kernel_verified]` — commutative field vanishing via `HestenesZieglerPappus.pappus_bracket_identity` vs. explicit `Mat2R` countermodel yielding `[sigmaZ, sigmaX] = 2 • massJ ≠ 0`.
  - `opDualPoint`, `leftProjectiveIncidence`, `leftProjectiveIncidence_iff_op` `[kernel_verified]` — exact `A ↔ Aᵐᵒᵖ` projective incidence duality.
  - `ternarySoftmax`, `ternarySoftmax_mem_simplex_interior`, `gl3AffineChart`, `lieFlow3`, `hasDerivAt_lieFlow3`, `gl3_exp_flow_riccati`, `ternary_replicator_ode` `[kernel_verified]` `[bucket_2_conditional]` — ternary simplex interior, coupled noncommutative `GL₃(B)` Riccati ODE (conditional on `IsUnit (v t 2)`), and exact ternary softmax replicator ODE.

### 3.5 `lean/InfoGeometry/Canonical/SouriauMassieuSiegelKMSLift.lean` (968 lines; 18 `def`s, 1 `structure`, 46 `theorem`s; `113` audited decls)

- **Souriau Momentum Map, Affine Coadjoint 1-Cocycle & Symplectic 2-Cocycle:**
  - `souriau_moment_affine_law`, `souriau_theta_cocycle_law`, `souriau_moment_difference_linear` `[kernel_verified]` — bridges `CartanSouriauAffineCocycle.{Datum, AffineMomentMap}` (`J(g·x) = Ad*_g J(x) + θ(g)`).
  - `LieOneCocycle` (`structure`), `souriauTwoCocycle`, `souriauTwoCocycle_skew`, `souriauTwoCocycle_jacobi`, `souriauSymplecticForm`, `souriauSymplecticForm_skew`, `souriauSymplecticForm_jacobi`, `souriauSymplecticForm_eq_reducedKKS_sub` `[kernel_verified]` — proves `Σ ∈ Z²(𝔤, R)` and closedness/skewness of `kksForm μ - Σ`.
  - `abelian_bracket_eq_zero`, `abelianTwoCocycle`, `abelianOneCocycle`, `abelianTwoCocycle_eq_souriauTwoCocycle`, `abelianTwoCocycle_skew`, `abelianTwoCocycle_jacobi`, `abelianTwoCocycle_nontrivial`, `abelianTwoCocycle_not_exact` `[kernel_verified]` — exhibits a nontrivial symplectic 2-cocycle `u₀ v₁ - u₁ v₀` on `Fin 2 → ℝ` not equal to any coboundary `f ⁅X, Y⁆` (`[Σ] ≠ 0 ∈ H²(ℝ², ℝ)`).
- **Temperature Cone, Massieu Potential, Fisher–Souriau Hessian & KMB Lift:**
  - `MatrixTempCone`, `matrixTempCone_smul`, `matrixTempCone_add` `[kernel_verified]` — symmetric positive-definite matrix cone closed under `0 < c` scaling and addition.
  - `massieuNegLogZ`, `massieuNegLogZ_eq_neg_log_partition`, `partition1D`, `massieu1D`, `prob1D`, `mean1D`, `var1D`, `hasDerivAt_massieu1D`, `hasDerivAt_mean1D`, `neg_second_deriv_massieu1D_eq_var`, `var1D_nonneg`, `var1D_pos_of_nonconst`, `neg_second_deriv_massieuNegLogZ_ray_eq_covariance` `[kernel_verified]` — exact 1D and directional-ray derivatives `-d²Φ/dt² = Var_t(E) = vᵀ Cov_{t•v}(J, J) v`.
  - `fisherSouriauHessian`, `fisherSouriauHessian_posSemidef`, `fisherSouriauHessian_posDef_of_separatesDirections` `[kernel_verified]` `[bucket_2_conditional]` — positive semidefiniteness and strict `PosDef` under `ChargesSeparateDirections F`.
  - `souriau_legendre_entropy_affine_invariant`, `souriau_linear_entropy_invariant` `[kernel_verified]` `[bucket_2_conditional]` — $G$-invariance of Legendre-dual Souriau entropy along affine coadjoint orbits via `SouriauFenchelOnsagerBridge` and `SouriauCoadjointCovariance`.
  - `gibbsDensityState`, `gibbsModularEnergy`, `centeredChargeDiagObs`, `bkm_centeredCharge_eq_chargeCovariance`, `bkm_centeredCharge_re_eq_chargeCovariance_self`, `kmb_centeredCharge_real_lift`, `kmb_lift_posDef_on_matrix` `[kernel_verified]` — isometric lift of `Cov_β(J_a, J_b)` into the strictly positive-definite noncommutative KMB metric `g_KMB` on `M_n(ℝ)`.
- **Siegel Tube $\mathfrak{g} + i\Omega \hookrightarrow \mathbb{P}^1(M_n(\mathbb{C}))$ & Finite KMS $2\pi\beta$ Strip:**
  - `siegelMat_add_I_mulVec_injective`, `siegelMat_add_I_isUnit`, `siegelCayley`, `siegelTubeProj1`, `siegelTubeProj1_rightRay`, `siegel_tube_cayley_defect_eq`, `siegel_tube_cayley_strict_contraction` `[kernel_verified]` `[accepted_limited_scope]` — proves `siegelMat Ω + iI` is invertible and its Cayley image `W = (Ω - iI)(Ω + iI)⁻¹` satisfies `(1 - Wᴴ W).PosDef` via `1 - Wᴴ W = 4 Rᴴ Y R`.
  - `kmsStripCorrelation2PiBeta`, `kmsStripCorrelation2PiBeta_zero`, `kmsStripCorrelation2PiBeta_boundary`, `kmsStripCorrelation2PiBeta_reflection`, `finite_kms_2pi_beta_witness` `[accepted_limited_scope]` `[kernel_verified]` — finite-matrix `2πβ` modular KMS strip boundary witness via `FiniteMatrixTomitaPolar` and `KuboMoriBogoliubovMetric`. *Open debt:* Type III₁ trace-free `2πβ` KMS boundary and infinite-dimensional Siegel/Bergman manifolds (`[bucket_3_open_debt]`).

### 3.6 `tests/QuadraticErlangenProjectiveAudit.lean` (228 lines; 6 cross-pillar `example`s, 49 `#check`s)

- Kernel `run_cmd` axiom & safety audit over all **603** declarations owned by `M1`–`M5`: enforces `Module` presence, `0` `isUnsafe`/`isPartial` constants, `0` non-permitted axioms (only `[propext, Classical.choice, Quot.sound]`), and nonzero module declaration counts (`80`, `159`, `103`, `148`, `113`).
- Six black-box cross-pillar integration `example` theorems (`M1+M2` spinor density vs. Fierz defect; `M1+M2` leaf-crossing boost + outer swap + non-2-positivity; `M2+M3` smooth graph projector vanishing Fierz defect; `M3+M4` `sigmaX` hyperbolic Riccati vs. `petzSLD_modular_tanh`; `M3+M4+M5` Siegel right-ray Cayley contraction & `Im(siegelMat Ω).PosDef`; `M4+M5` Gibbs `bkmWeight` vs. `petzKMB` & `petz_monotone_ordering`) plus 49 public `#check` surface checks.

---

## 4. Causal DAG of Verified Dependencies

```
Strictly-OK Existing Owners & Verified v4.36.0 Modules
  ├── CliffordGA, RealDiracMassExtensions, HestenesKreinOperatorCalculus,
  │   GradedNullconeDaviauFierzBridge, MetriplecticCore, Topology.Metriplectic,
  │   JordanCliffordLieSplit, SU11MetriplecticCoadjointOrbit,
  │   PhaseBoostPrimeParity, OrderedPauliIndependence, PrimeParityLogit,
  │   LogitKZTransport, IdempotentProjector, GrassmannianCartanTower,
  │   FiniteMatrixTomitaPolar ──────────────────────────────────────────────────▶ M1 (CliffordQuadraticMomentumLeaves)
  │
  ├── AssociativeRegularCommutant, QuadraticCrossedProduct,
  │   OperatorErlangenFixedPoints, ErlangenOperator2, QutritGellMannFierz,
  │   RealDiracMassExtensions, IdempotentProjector, PeirceLieJordanResolution ─▶ M2 (OperatorErlangenFierzRecoupling)
  │
  ├── OperatorMobiusAction, OperatorRiccatiRowChart,
  │   OperatorRiccatiLogarithmicDerivative, SteinbergMoebiusProjectiveLine,
  │   PluckerGraphChartEquiv, PluckerInfinityChart, OperatorRootLimits,
  │   BanachProductLimit, ShearMonodromy, PrimeParityLogit, LogitKZTransport,
  │   RealDiracMassExtensions, HestenesKreinOperatorCalculus,
  │   IdempotentProjector, GrassmannianCartanTower ──────────────────────────────▶ M3 (OperatorProjectiveLineRiccati)
  │
  ├── FiniteMatrixTomitaPolar, KuboMoriBogoliubovMetric, BKMMetricModularBridge,
  │   OnsagerOperatorClosure, ProjectiveLineRationalDivisor,
  │   HestenesZieglerPappus, LogCftMonodromy, MatrixZetaSpectralDisk,
  │   MonodromyTraceExamples, PrimeParityLogit, RealDiracMassExtensions,
  │   OperatorRiccatiLogarithmicDerivative ─────────────────────────────────────▶ M4 (OperatorHerglotzPetzPuncturedGeometry)
  │
  └── CartanSouriauAffineCocycle, CartanSouriauMassieu,
      SouriauCoadjointOrbitSymplecticReduction, SouriauFenchelOnsagerBridge,
      SouriauCoadjointCovariance, RealSiegelSpace, SiegelSplitCliffordBridge,
      KuboMoriBogoliubovMetric, BKMMetricModularBridge, FiniteMatrixTomitaPolar ─▶ M5 (SouriauMassieuSiegelKMSLift)

M1 ──┐
M2 ──┤
M3 ──┼──▶ M6 (tests/QuadraticErlangenProjectiveAudit.lean)
M4 ──┤
M5 ──┘
```

Every arrow is an explicit Lean `import` + kernel-checked declaration usage inside `/home/goutev/repos/info-geometry-lean-v4.36.0`. Modules `M1`–`M5` have zero mutual imports; `All.lean`, `lakefile.*`, all sibling `M`-status files, and `/home/goutev/repos/info-geometry-lean` remain completely untouched.

---

## 5. Explicit Open Debt (`[bucket_3_open_debt]`) & Scope Barriers

In strict compliance with `skills/epistemic-compilation/SKILL.md`, finite-dimensional matrix and algebraic theorems are never overstated as infinite-dimensional analytic or operator-algebraic classifications. The following extensions exceed existing repository owners and remain explicit `[bucket_3_open_debt]`:

1. **Infinite-dimensional Type III₁ trace-free KMS $2\pi\beta$ boundary (`M1`, `M4`, `M5`):**
   - `FiniteMatrixTomitaPolar`, `KuboMoriBogoliubovMetric`, `spectralVonNeumannEntropy`, and `kmsStripCorrelation2PiBeta` formalize finite-dimensional `Matrix (Fin n) (Fin n)` / `Matrix n n ℝ` density states with faithful traces. Infinite-dimensional Type III₁ von Neumann factors (absence of any faithful semifinite normal trace), Araki–Woods factor classification, and analytic strip $0 \le \operatorname{Im} z \le 2\pi\beta$ boundary continuation for unbounded observables remain `[bucket_3_open_debt]`.
2. **Unbounded modular operator $\Delta_\Omega$ (`M1`, `M4`, `M5`):**
   - `modularOp`, `petzSLD_modular_tanh`, and `kms_fdt_tanh_coth_reciprocity` handle finite positive eigenvalues and scalar/finite-matrix spectra; unbounded self-adjoint Tomita–Takesaki modular operators $\Delta_\Omega$ with continuous spectrum $[0, \infty)$ and spectral-measure functional calculus remain `[bucket_3_open_debt]`.
3. **Infinite-dimensional Hilbert-space Nevanlinna representation & $L^2(\mathbb{R})$ Kramers–Kronig Hilbert transform (`M4`):**
   - `cayley_disk_defect_identity`, `herglotz_posDef_iff_contraction`, `cayleyShilovEquiv`, and `discreteResolvent_kramers_kronig_split` certify finite `Fin n` matrices and finite discrete sums `∑ w_k / (λ_k - z)`. The general Hilbert-space operator Nevanlinna–Herglotz integral representation $\int_{\mathbb{R}} (\frac{1}{t - z} - \frac{t}{1+t^2}) d\mu(t)$ and the distributional $L^2(\mathbb{R})$ principal-value Hilbert-transform Kramers–Kronig theorem remain `[bucket_3_open_debt]`.
4. **Infinite-dimensional Banach Cauchy Riesz contour integrals (`M4`):**
   - `rieszTwoStateProjector` and `rieszTwoState_idempotent_orthogonal` establish exact algebraic two-state spectral resolutions on `M₂(ℂ)`. General Banach-algebra analytic Riesz projections $\frac{1}{2\pi i}\oint_\Gamma (z - M)^{-1}\,dz$ over closed Jordan contours $\Gamma$ remain `[bucket_3_open_debt]`.
5. **Infinite-dimensional Lie-group manifolds, spinor bundles, and Bergman/Siegel Kähler potential theory (`M1`, `M2`, `M5`):**
   - `spinorMomentum`, `ConditionalExpectation`, `LieOneCocycle`, `souriau_legendre_entropy_affine_invariant`, and `siegel_tube_cayley_strict_contraction` operate on `Fin n` spaces, abstract Lie algebras/groups, and `RealSiegelSpace n`. Smooth infinite-dimensional Lie-group coadjoint manifolds, spinor vector bundles over spacetime manifolds, normal von Neumann conditional expectations, and infinite-dimensional Koszul–Kähler Bergman potential geometry remain `[bucket_3_open_debt]`.

---

## 6. Observed Verification Results

All build, axiom-audit, source-scan, and isolation checks were executed inside `/home/goutev/repos/info-geometry-lean-v4.36.0` via the repository's maintained lock wrappers:

1. **Scoped Locked Lake Build (`M1`–`M5`):**
   ```bash
   cd /home/goutev/repos/info-geometry-lean-v4.36.0 && \
   python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
     InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves \
     InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling \
     InfoGeometry.Projective.OperatorProjectiveLineRiccati \
     InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry \
     InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift
   ```
   - **Observed output:** `Build completed successfully (18465 jobs).`, exit code **`0`** (`21s`).
   - **Errors:** `0`.
   - **Non-module warnings across `M1`–`M5`:** **`0`** (filtered build output excluding `consider adding \`module\` to the start of this file`).

2. **Full Kernel Axiom, Safety, & Cross-Pillar Audit (`M6`):**
   ```bash
   cd /home/goutev/repos/info-geometry-lean-v4.36.0 && \
   python3 tools/infra/run_locked_lean.py tests/QuadraticErlangenProjectiveAudit.lean
   ```
   - **Observed output:** Exit code **`0`** (`36s`), `0` errors, `0` warnings.
   - **Per-module audited declaration counts (`AUDIT_MODULE_COUNT`):**
     - `InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves`: **`80`**
     - `InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling`: **`159`**
     - `InfoGeometry.Projective.OperatorProjectiveLineRiccati`: **`103`**
     - `InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry`: **`148`**
     - `InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift`: **`113`**
   - **`AUDIT_COUNT`:** **`603`** declarations audited; `0` `isUnsafe` / `isPartial`.
   - **`AUDIT_AXIOMS`:** **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` custom axioms).
   - **Cross-pillar checks:** All **6** cross-pillar `example` integrations and all **49** `#check` public surface assertions elaborated cleanly.

3. **Prohibited-Token Source Scan:**
   ```bash
   cd /home/goutev/repos/info-geometry-lean-v4.36.0 && \
   rg -n '\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\bpartial\b|: True\b' \
     lean/InfoGeometry/Clifford/CliffordQuadraticMomentumLeaves.lean \
     lean/InfoGeometry/OperatorAlgebra/OperatorErlangenFierzRecoupling.lean \
     lean/InfoGeometry/Projective/OperatorProjectiveLineRiccati.lean \
     lean/InfoGeometry/Canonical/OperatorHerglotzPetzPuncturedGeometry.lean \
     lean/InfoGeometry/Canonical/SouriauMassieuSiegelKMSLift.lean \
     tests/QuadraticErlangenProjectiveAudit.lean
   ```
   - **Observed output:** `rg` exit code **`1`** (**`0` matches** across all 6 files).

4. **Gate 2 Independent Cold-Start Audit & Empirical Challenger Probes:**
   - Gate 2 cold-start source reviewers (`M1`–`M2` + Audit and `M3`–`M5` + Audit) returned **`PASS`** (zero `sorry`/`admit`/vacuity/commuting-surrogate issues).
   - Gate 2 Challenger empirical differential & boundary probes returned **`CHALLENGE PASS`**.

5. **Workspace Isolation Check:**
   - `git status --short --ignore-submodules` in `/home/goutev/repos/info-geometry-lean-v4.36.0` confirms all 7 deliverables (`M1`–`M5`, `tests/QuadraticErlangenProjectiveAudit.lean`, `docs/QUADRATIC_ERLANGEN_PROJECTIVE_EPISTEMIC_COMPILATION.md`) are strictly disjoint untracked (`??`) files; `lean/InfoGeometry/All.lean`, `lakefile.*`, sibling `M` files, and `/home/goutev/repos/info-geometry-lean` were not modified.
