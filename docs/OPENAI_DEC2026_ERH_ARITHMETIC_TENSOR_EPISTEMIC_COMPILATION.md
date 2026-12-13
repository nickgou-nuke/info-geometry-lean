# Epistemic Compilation: OpenAI Dec 2026 ERH Arithmetic-Tensor Geometry & Lean 4 (`v4.36.0`) Formalization

> **Document Class**: Epistemic Compilation (`Freeze Intake` → `Solve` → `Coniunctio` → `Causal Poset` → `Coagula`)
> **Governing Protocols**: `AGENTS.md`, `docs/REPO_DEEP_SEARCH_PROTOCOL.md`, `skills/epistemic-compilation/SKILL.md`, `docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`
> **Target Repository**: `/home/goutev/repos/info-geometry-lean-v4.36.0` (branch `mathlib-v4.36.0`, commit `c206cf61efb225826dfca8e0255a61fa9a78bfd7`)
> **Scope Rule**: Only Lean declarations that compiled under the Lean `v4.36.0` kernel are marked `[kernel_verified]` (or `[accepted_limited_scope]` where bounded to finite models / half-planes). Conditional reductions parametrized by unproved hypotheses are marked `[bucket_2_conditional]`. Unformalized external manuscript theorems and analytic bridges remain `[bucket_3_open_debt]`.

---

## 1. Intake Provenance & Search Scope (`Freeze Intake`)

### 1.1 Checkout & Toolchain Grounding

Observed directly in `/home/goutev/repos/info-geometry-lean-v4.36.0`:

| Field | Observed Value | Source |
|---|---|---|
| Checkout root | `/home/goutev/repos/info-geometry-lean-v4.36.0` | `git rev-parse --show-toplevel` |
| Branch | `mathlib-v4.36.0` | `git rev-parse --abbrev-ref HEAD` |
| Commit | `c206cf61efb225826dfca8e0255a61fa9a78bfd7` | `git rev-parse HEAD` |
| Lean toolchain | `leanprover/lean4:v4.36.0` | `lean-toolchain` |
| Mathlib revision | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`inputRev: v4.36.0`) | `lake-manifest.json` |
| Library discovery | `lean_lib InfoGeometry where globs := #[.andSubmodules `InfoGeometry]` (`srcDir := "lean"`) | `lakefile.lean` |

### 1.2 Source Transcript Provenance vs. `external_refs/openai-math` Negative Finding

1. **External Source Transcript (Prose / Video Summary Input)**:
   - An external video transcript summarizing a purported **December 2026 OpenAI manuscript** claiming a proof of the Extended Riemann Hypothesis (ERH) via arithmetic tensor geometry.
   - Transcript components span: Dedekind zeta Euler product, Stepanov/Bombieri prime-divisibility log bound, Vandermonde determinant prime-multiplicity detection, `2×2` hidden-dependence matrix, generalized product formula, residue-field functional `J` vs. characteristic-zero functional `H`, pressure and activation inequality, **Lemma 3.3** (persistent prime excess), **Theorem 5.5** (upper bound), independent-digits / one-time-pad and filtered-power construction for **Theorem 5.6** (lower bound), Galois closure / Hecke / Artin `L`-functions, Appendix A short-interval estimates, and a December 12 verification status note.
   - **Epistemic standing**: Unverified external prose summary. It carries zero Lean kernel authority.

2. **Read-Only Inspection of `external_refs/openai-math` (`external-ref` surface only)**:
   - `external_refs/openai-math/README.md` documents 722 manuscripts across 372 families produced by an internal OpenAI model.
   - Scanning all manuscript date tags in `external_refs/openai-math/lean/formalization.yaml` returns **September 22 – October 2, 2026** (`September-22-2026` through `October-2-2026`), with `external_refs/openai-math/CONTENTS.md` also referencing an October 5, 2026 alternate writeup (`preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf`).
   - The closest `L`-function / zero-free items in `external_refs/openai-math` are **Family 003** ("The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s)>7/8`", dated `September-30-2026`, plus alternate `Re(s)>11/12` in `CONTENTS.md` / `README.md` and Landau–Siegel zero exclusion over `ℚ(√(-3))`), with Lean comparator targets:
     - `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` (`OAI/NumberTheory/DirichletL/Nonvanishing.lean`, `ComparatorChallenges/DirichletSevenEighths.json`)
     - `OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re` (`OAI/NumberTheory/DirichletL/Hecke/Nonvanishing.lean`, `ComparatorChallenges/HeckeSevenEighths.json`)
     - `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (`OAI/NumberTheory/DirichletL/Nonvanishing.lean`, `ComparatorChallenges/QuasiRiemannHypothesis.json`)
   - **Negative finding**: `external_refs/openai-math` contains **no December 2026 ERH manuscript**, no Lemma 3.3, no Theorem 5.5 or Theorem 5.6, and no arithmetic-tensor-geometry proof. Neither the transcript nor any repo-owned artifact promotes the December 2026 ERH claims to proved status.

### 1.3 Authority Hierarchy

Following `skills/epistemic-compilation/SKILL.md` and `docs/REPO_DEEP_SEARCH_PROTOCOL.md`, truth claims obey the strict hierarchy:

1. **Repo-owned Lean source** in `/home/goutev/repos/info-geometry-lean-v4.36.0/lean/` and its imported owners (`repo-owned`).
2. **Kernel-checked build / `.olean` artifacts** from `tools/infra/run_locked_lean.py` and `tools/infra/run_locked_lake_build.py`.
3. **Mathlib declarations** actually available through the import graph (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
4. **External references & navigation evidence** (`external_refs/openai-math` as `external-ref`, search indexes, CAS).
5. **External transcripts, prose summaries, and status anecdotes** (lowest tier; zero proof authority).

Only tiers 1–3 can establish `[kernel_verified]`, `[accepted_limited_scope]`, or `[bucket_2_conditional]`.

---

## 2. Atomic Claim Ledger (`Solve`)

**Allowed Result Labels**:
- `[kernel_verified]` — exact stated Lean declaration compiled under the Lean `v4.36.0` kernel with only permitted foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `[accepted_limited_scope]` — a smaller finite or half-plane theorem is proved and its domain boundary relative to the broader narrative is explicit.
- `[bucket_2_conditional]` — theorem is kernel-verified *as an implication* parametrized explicitly by unproved hypotheses (`h_bridge`, `h_upper`, `h_lower`, `h_excess`, etc.).
- `[bucket_3_open_debt]` — requested claim or bridge exceeds current Lean owners and remains unproved.

### 2.1 Existing `OLEAN_OK` Repo-Owned Claims Reused in This Compilation

All `.olean` files below were verified present under `.lake/build/lib/lean/` in `/home/goutev/repos/info-geometry-lean-v4.36.0`.

| ID | Claim / Mathematical Item | Owner File & Lean Symbols | Label | Exact Scope & Boundary |
|---|---|---|---|---|
| **E1a** | Dedekind zeta convergence & prime-ideal Euler product | `lean/InfoGeometry/Arithmetic/NumberFieldDedekindZetaEulerProduct.lean`: `dedekindZeta_LSeriesSummable`, `summable_absNorm_rpow`, `hasProd_eulerFactors_of_summable`, `dedekindZeta_hasProd` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves `1 < s.re → HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦ (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta F s)`. Strictly bounded to `Re(s) > 1`; asserts no analytic continuation or zero-location claim. |
| **E1b** | Dedekind zeta analytic continuation & critical-strip zeros | `NumberFieldDedekindZetaEulerProduct.lean` (absent); referenced as hypothesis `MeromorphicOn f Set.univ` in `GeneralizedRiemannHypothesisContracts.lean` | `[bucket_3_open_debt]` | Neither meromorphic continuation of `dedekindZeta F` nor zero-free/critical-line localization is proved. |
| **E2** | Hecke `L`-function Euler product & trivial-character Dedekind specialization | `lean/InfoGeometry/Arithmetic/NumberFieldHeckeLFunction.lean`: `NumberField.HeckeCharacter.eulerFactor`, `hecke_localPowerSeries_eq_mk`, `heckeLocalEulerFactor_eventually_prod_eq`, `LSeries_heckeLocalEulerFactor_bound`, `LSeriesSummable_heckeLFunction`, `LSeriesHasSum_heckeLocalEulerFactor`, `heckeEulerProduct_tendstoUniformlyOn_halfPlane`, `heckeLSeries_hasProd`, `heckeCharacter_one_isUnramifiedAt_and_localValue`, `heckeLSeries_one_eq_dedekindZeta` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves uniform half-plane convergence (`a > 1`), `HasProd` on `Re(s) > 1` when unramified local values satisfy `‖χ.localValue v‖ ≤ 1`, and `(1 : HeckeCharacter (𝓞 F) F).LSeries s = dedekindZeta F s` on `Re(s) > 1`. No meromorphic continuation or functional equation proved. |
| **E3** | Von Mangoldt half-plane identity, abscissa, & critical-line divergence | `lean/InfoGeometry/Arithmetic/ActualRiemannZetaVonMangoldtBridge.lean`: `actualRiemannZetaLogDerivative`, `actualRiemannZetaLogDerivative_eq_neg_logDeriv`, `vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative`, `actualRiemannZetaLogDerivative_eq_vonMangoldt_LSeries`, `vonMangoldt_has_no_dirichlet_convolution_right_inverse`;<br>`lean/InfoGeometry/Spectral/AbelianMaurerCartanZetaGUEBounds.lean`: `vonMangoldt_halfPlane_reexport`, `not_LSeriesSummable_vonMangoldt_of_re_le_one`, `abscissaOfAbsConv_vonMangoldt`, `not_summable_vonMangoldt_critical_complex` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves `1 < s.re → L ↗Λ s = -deriv riemannZeta s / riemannZeta s` and `LSeries.abscissaOfAbsConv ↗Λ = 1` (with failure of absolute summability for `Re(s) ≤ 1`). Does not supply explicit formulas or contour-shift zero counts. |
| **E4a** | GRH target propositions & Hecke-to-Dedekind implication | `lean/InfoGeometry/Arithmetic/GeneralizedRiemannHypothesisContracts.lean`: `DedekindZetaZerosOnLine`, `HeckeLZerosOnLine` (target `Prop`s); `heckeLZerosOnLine_implies_dedekindZetaZerosOnLine` (implication) | `[bucket_3_open_debt]` (targets)<br>`[kernel_verified]` (implication) | Both `DedekindZetaZerosOnLine` and `HeckeLZerosOnLine` quantify over `K : Type` (universe `0`), meromorphic continuations `f` agreeing with `dedekindZeta K` / `χ.LSeries` on `Re(s) > 1`, and require `s.re = 1 / 2` for critical-strip zeros. Only the implication `HeckeLZerosOnLine → DedekindZetaZerosOnLine` is proved; neither proposition is proved. |
| **E4b** | Classical RH half-plane equivalence | `lean/InfoGeometry/Arithmetic/RiemannHypothesisHalfPlaneReduction.lean`: `ZetaRightHalfPlaneNonvanishing`, `DirichletRightHalfPlaneNonvanishing` (premises); `nontrivial_zero_reflect`, `riemannHypothesis_of_rightHalfPlane`, `rightHalfPlane_of_riemannHypothesis`, `riemannHypothesis_iff_rightHalfPlane`, `zetaRightHalfPlane_of_dirichletRightHalfPlane`, `riemannHypothesis_of_dirichletRightHalfPlane` | `[bucket_3_open_debt]` (`_root_.RiemannHypothesis` & premises)<br>`[kernel_verified]` (equivalences/reductions) | Proves `_root_.RiemannHypothesis ↔ ZetaRightHalfPlaneNonvanishing` and `DirichletRightHalfPlaneNonvanishing → _root_.RiemannHypothesis`. Neither `_root_.RiemannHypothesis` nor the half-plane nonvanishing premises are proved. |
| **E5** | Rational product formula (additive log form) & `ℚ`-linear independence of `{Real.log p}` | `lean/InfoGeometry/Spectral/AbelianMaurerCartanZetaGUEBounds.lean`: `rational_product_formula_log`, `log_primes_linearIndependent_rat` | `[kernel_verified]` | Proves `Real.log |(q : ℝ)| + ∑ p ∈ S, ((v_p(q.den) - v_p(|q.num|) : ℤ) : ℝ) * Real.log (p.1 : ℝ) = 0` for `q ≠ 0` over finite prime support `S`, and `ℚ`-linear independence of `{Real.log p.1 | p ∈ S}`. Over `ℚ` only; number-field global idele product formula is not in this owner. |
| **E6** | Vandermonde determinant & collision-free separation | `lean/InfoGeometry/Canonical/VandermondeExclusionBridge.lean`: `FiniteVandermondeExclusionWitness.matrix`, `.determinant`, `.determinant_eq_pairwise_separation`, `.determinant_eq_zero_iff_collision`, `.determinant_ne_zero_iff_injective`, `.collision_forces_determinant_zero`, `.determinant_ne_zero_forbids_collision`, `.exclusion_packet` | `[kernel_verified]` | Proves `det V(W) = ∏ i, ∏ j ∈ Ioi i, (W j - W i)` and zero/injectivity equivalence over a domain. Does not by itself extract prime-power divisibility from residue collisions. |
| **E7** | Legendre–Fenchel potential thermodynamics | `lean/InfoGeometry/Potential/Thermo.lean`: `InfoGeometry.LogPotential.LegendreModel`, `fenchelGap`, `fenchelGap_def`, `fenchelGap_nonneg`, `fenchelGap_eq_zero_at_contact` | `[kernel_verified]` / `[accepted_limited_scope]` | Abstract scalar Fenchel duality package `(L, grad, φ, fenchel_ineq, contact)` over `ℝ`; structure fields supply `fenchel_ineq` and `contact` as model axioms rather than constructing them for an infinite-dimensional spectrum. |
| **E8** | Supporting elementary Euler factor & polar Landau owners | `lean/InfoGeometry/Canonical/EulerProductFactorizationNativeBridge.lean` (`euler_factor_gt_one`, `euler_product_term_mul`, `euler_factor_lower_bound`); `lean/InfoGeometry/Arithmetic/BostConnesNativeZetaPartition.lean`; `lean/InfoGeometry/Arithmetic/PrimeErrorNonvanishing/PolarLandau.lean` | `[kernel_verified]` / `[accepted_limited_scope]` | Elementary real Euler-factor positivity/bounds, abscissa bound `≤ 1`, and quadratic-twist Landau lemma; do not establish zero-free regions beyond `Re(s) > 1`. |

### 2.2 New Kernel-Verified Modules (`lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/`)

| ID | Transcript / Mathematical Item | Owner File & Lean Symbols | Label | Exact Scope & Missing Generalization |
|---|---|---|---|---|
| **N1** | Stepanov-style prime-divisibility log bound | `PrimeDivisibilityAndVandermonde.lean`: `stepanov_prime_power_prod_dvd`, `stepanov_prime_log_bound`, `stepanov_prime_log_bound_of_height`, `stepanov_uniform_multiplicity_log_bound` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves for any `Δ : ℤ` (`Δ ≠ 0`), `S : Finset Nat.Primes`, `m : Nat.Primes → ℕ` with `(p.1 : ℤ) ^ m p ∣ Δ` that `(∏ p ∈ S, (p.1 : ℤ) ^ m p) ∣ Δ`, `∑ p ∈ S, m p * log p ≤ log |Δ|`, height variant `≤ log B`, and uniform lower multiplicity `m₀ * ∑ log p ≤ log |Δ|`. General auxiliary-function / Bombieri–Stepanov tensor construction over `𝓞_K` or function fields remains `[bucket_3_open_debt]`. |
| **N2** | Vandermonde prime-multiplicity detection | `PrimeDivisibilityAndVandermonde.lean`: `vandermonde_pair_prod_dvd`, `vandermonde_mod_collision_dvd`, `fiber`, `vandermonde_residue_fiber_multiplicity_dvd` | `[kernel_verified]` / `[accepted_limited_scope]` | Reuses `FiniteVandermondeExclusionWitness.determinant` on `W : Fin n → ℤ` to prove `q ^ E.card ∣ det V(W)`, single-collision `q ∣ det V(W)`, and full residue-fiber multiplicity `(q : ℤ) ^ (∑ c : ZMod q, (fiber W q c).card.choose 2) ∣ det V(W)`. High-dimensional tensor/minor lifting in the manuscript remains `[bucket_3_open_debt]`. |
| **N3** | `2×2` hidden-dependence determinant | `PrimeDivisibilityAndVandermonde.lean`: `hiddenDependenceMatrix`, `hiddenDependenceMatrix_det`, `hiddenDependenceMatrix_zmod_det_zero`, `hiddenDependenceMatrix_int_det_ne_zero`, `hiddenDependenceMatrixParam`, `hiddenDependenceMatrixParam_det` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves `det !![1, 1; 1, 1 + p] = p` over any `[CommRing R]`, vanishing in `ZMod p`, nonvanishing in `ℤ` for `0 < p`, and `det !![u, u; v, v + p] = u * p`. Concrete `2×2` algebraic gadget only; general rank-drop / hidden-dependence rigidity in higher-rank arithmetic tensors remains `[bucket_3_open_debt]`. |
| **N4** | Rational product formula (multiplicative & `padicNorm` bridge) | `PrimeDivisibilityAndVandermonde.lean`: `rational_product_formula_mul`, `padicNorm_eq_zpow_padicValNat`, `rational_product_formula_padicNorm`, `rational_product_formula_padicNorm_units` | `[kernel_verified]` / `[accepted_limited_scope]` | Reuses `AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log` (via `Real.exp`) without re-proving it, obtaining `|q|_∞ * ∏ p ∈ S, |q|_p = 1` over `ℚ` and `ℚˣ`. Generalized global number-field place-product formula over arbitrary `[NumberField K]` remains `[bucket_3_open_debt]`. |
| **N5** | One-time-pad / independent-digits uniformity `v - b mod q` | `MaskingAndFilteredPowers.lean`: `oneTimePadSubLeftEquiv`, `oneTimePadSubRightEquiv`, `oneTimePad_sum_over_key`, `oneTimePad_sum_over_msg`, `oneTimePad_fiber_card`, `oneTimePad_subset_card`, `oneTimePad_uniform_prob`, `independentDigits_subset_card`, `independentDigits_uniform_prob` | `[kernel_verified]` / `[accepted_limited_scope]` | Exact bijection / counting uniformity on `ZMod q` and `Fin k → ZMod q` (`[NeZero q]`), proving `(filter (v - b ∈ A)).card / q^k = A.card / q^k`. Does not construct the manuscript's random/masked arithmetic-tensor ensemble or prove its asymptotic lower bound (`Theorem 5.6`), which remain `[bucket_3_open_debt]`. |
| **N6** | Filtered-power polynomial isolation (`p^2` vs. `p^2 + 2`) | `MaskingAndFilteredPowers.lean`: `filteredTwoFactorPoly`, `filteredTwoFactorPoly_coeff_x2_y`, `unfilteredTwoFactorPoly`, `unfilteredTwoFactorPoly_coeff_two`, `filteredTwoFactorPoly_eval_y_one`, `filtered_vs_unfiltered_isolation` | `[kernel_verified]` / `[accepted_limited_scope]` | Over any `[CommRing R]`, isolates coefficient `p ^ 2` at `X 0 ^ 2 * X 1` in `(1 + p x y + (x y)^2)(1 + p x + x^2)` vs. coefficient `p ^ 2 + 2` at `X ^ 2` under `y ↦ 1`, proving inequality under `[CharZero R]`. Illustrates the two-factor filtering mechanism only; full `N`-fold tensor filtration remains `[bucket_3_open_debt]`. |
| **N7** | Finite tropical/smooth pressure duality, slope activation, & Legendre bridge | `FinitePressureDuality.lean`: `tropicalPressure`, `smoothPressure`, `gibbsEntropy`, `gibbsWeight`, `gibbsWeight_nonneg`, `gibbsWeight_pos`, `gibbsWeight_sum_eq_one`, `tropical_le_smoothPressure`, `smoothPressure_le_tropical_add_log_card`, `slope_activation_inequality`, `finite_variational_pressure_inequality`, `finite_variational_pressure_eq_gibbs`, `affine_pressure_gap_contradiction`, `legendreModel_smoothPressure_fenchelGap_nonneg` | `[kernel_verified]` / `[accepted_limited_scope]` | Proves exact finite-set (`s : Finset ι`) bounds `tropicalPressure ≤ smoothPressure ≤ tropicalPressure + log (#s)`, affine slope activation, Gibbs variational inequality with equality at `gibbsWeight`, contradiction for incompatible affine slopes (`κ_upper < κ_lower`), and compatibility with `InfoGeometry.LogPotential.LegendreModel`. General asymptotic spectrum functionals `H` (char 0) and `J` (residue field) remain `[bucket_3_open_debt]`. |
| **N8** | Half-plane & finite algebraic compatibility synthesis | `ConditionalContradictionSchema.lean`: `erh_existing_owners_halfPlane_compatibility` | `[kernel_verified]` / `[accepted_limited_scope]` | Conjoins 12 proved theorems across `NumberFieldDedekindZetaEulerProduct`, `NumberFieldHeckeLFunction`, `ActualRiemannZetaVonMangoldtBridge`, `AbelianMaurerCartanZetaGUEBounds`, and the M1/M2 modules. Carries no conditional or open assumptions. |

### 2.3 Conditional Contradiction Schema (`[bucket_2_conditional]`)

| ID | Schema Claim | Owner File & Lean Symbols | Label | Explicit Unproved Hypotheses Consumed |
|---|---|---|---|---|
| **C1** | Asymptotic slope-gap contradiction | `ConditionalContradictionSchema.lean`: `erh_conditional_slope_contradiction` | `[bucket_2_conditional]` | Requires `h_upper : ∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper`, `h_lower : ∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β`, and `h_excess : κ_upper < κ_lower` to conclude `False`. |
| **C2** | Conditional Dedekind-zeta GRH | `ConditionalContradictionSchema.lean`: `erh_conditional_dedekindZeta_grh_of_contradiction` | `[bucket_2_conditional]` | Requires `h_bridge` mapping any off-line critical-strip zero of a meromorphic continuation `f` of `dedekindZeta K` (`K : Type`, `0 < s.re < 1`, `s.re ≠ 1/2`, `0 < meromorphicOrderAt f s`) to `(H, β₀, κ_upper, C_upper, κ_lower, C_lower)` satisfying `h_upper`, `h_lower`, `h_excess`; concludes `DedekindZetaZerosOnLine`. |
| **C3** | Conditional unitary Hecke GRH & specialization to Dedekind zeta | `ConditionalContradictionSchema.lean`: `erh_conditional_hecke_grh_of_contradiction`, `erh_conditional_dedekind_of_hecke_grh` | `[bucket_2_conditional]` | Requires `h_bridge` for any unitary `HeckeCharacter (𝓞 K) K` (`K : Type`, `∀ x, ‖χ x‖ = 1`); concludes `HeckeLZerosOnLine`, and derives `DedekindZetaZerosOnLine` via `heckeLZerosOnLine_implies_dedekindZetaZerosOnLine`. |
| **C4** | Conditional reduction to classical `_root_.RiemannHypothesis` | `ConditionalContradictionSchema.lean`: `erh_conditional_riemannHypothesis_of_contradiction` | `[bucket_2_conditional]` | Requires `h_bridge` mapping any right-half-plane zero `s : ℂ` (`1/2 < s.re`, `s ≠ 1`, `riemannZeta s = 0`) to `(H, β₀, κ_upper, C_upper, κ_lower, C_lower)` satisfying `h_upper`, `h_lower`, `h_excess`; proves `ZetaRightHalfPlaneNonvanishing` and concludes `_root_.RiemannHypothesis` via `riemannHypothesis_of_rightHalfPlane`. |

### 2.4 Explicit Open Debt Ledger (`[bucket_3_open_debt]`)

Every item below is present in the source transcript (or needed to close `h_bridge` in `C1`–`C4`) and has **no** proof in repo-owned Lean code or in `external_refs/openai-math`:

| ID | Open Debt Item | Transcript / Target Reference | Label | Exact Missing Mathematical / Formal Gap |
|---|---|---|---|---|
| **D1** | **OpenAI Dec 2026 ERH Manuscript (Unverified External Claim)** | Source transcript; absent from `external_refs/openai-math` (which stops at Sept–Oct 2026, Family 003 `7/8` & `11/12` Quasi-RH) | `[bucket_3_open_debt]` | Neither the December 2026 manuscript text nor any independent Lean formalization of its global ERH proof exists in the repository or `external_refs/openai-math`. |
| **D2** | **Lemma 3.3 (Persistent Prime Excess)** | Transcript Lemma 3.3 | `[bucket_3_open_debt]` | No construction showing that an off-line zero `Re(s) > 1/2` forces an asymptotic prime-excess slope separation `κ_upper < κ_lower` persistent across scales. |
| **D3** | **Theorem 5.5 (Asymptotic Upper Bound)** | Transcript Theorem 5.5 | `[bucket_3_open_debt]` | No formal proof of `H(β) ≤ κ_upper * β + C_upper` for a characteristic-zero arithmetic-tensor spectrum functional `H`, nor the general Stepanov/Vandermonde/product-formula height bound producing `κ_upper`. |
| **D4** | **Theorem 5.6 (Asymptotic Lower Bound)** | Transcript Theorem 5.6 | `[bucket_3_open_debt]` | No formal proof of `κ_lower * β + C_lower ≤ H(β)` lifting finite one-time-pad uniformity and filtered-power isolation to an asymptotic lower bound on the arithmetic-tensor rank/spectrum. |
| **D5** | **General Asymptotic Spectrum Functionals `H` and `J`** | Transcript `H` (char 0) and `J` (residue field) | `[bucket_3_open_debt]` | Only finite-set `tropicalPressure`/`smoothPressure` (`Finset ι`) and abstract `LegendreModel` exist; infinite-dimensional/asymptotic `H` (char 0), `J` (residue field), and their comparison inequality are unformalized. |
| **D6** | **Galois Closure & Artin `L`-Function Holomorphy** | Transcript Galois-closure / Hecke / Artin reduction | `[bucket_3_open_debt]` | Repo owns `HeckeLZerosOnLine → DedekindZetaZerosOnLine` via the trivial Hecke character `1`, not Artin `L`-functions, Brauer induction, or non-abelian Artin holomorphy / Galois-closure reduction. |
| **D7** | **Appendix A Short-Interval Estimates** | Transcript Appendix A | `[bucket_3_open_debt]` | No short-interval prime or prime-ideal counting error bounds (beyond `Re(s) > 1` Euler products and critical-line divergence of unsmoothed `Λ`). |
| **D8** | **December 12 Verification Status Note** | Transcript Dec 12 status remark | `[bucket_3_open_debt]` | External narrative status remark only; carries zero kernel or audit standing. |
| **D9** | **Semantic / Prose Correspondence** | Finite Lean models vs. full ERH geometry | `[bucket_3_open_debt]` | Lean proves finite `2×2` matrices, bivariate polynomials, `ZMod q` masking, and `Finset` pressures; identifying these finite models with the manuscript's infinite-dimensional arithmetic tensors requires the missing constructions D2–D6. |

---

## 3. Ground-Truth Theorem Contracts (`Coniunctio`) & Causal Poset

### 3.1 Theorem Contracts

#### Contract A — Arithmetic Primitives (`PrimeDivisibilityAndVandermonde.lean`)
- **Claim IDs**: `N1`, `N2`, `N3`, `N4` (reusing `E5`, `E6`).
- **Carriers & Typeclasses**: `Δ : ℤ`, `S : Finset Nat.Primes`, `W : Fin n → ℤ`, `q : ℕ` (`[NeZero q]`), `[CommRing R]`, `q : ℚ` / `ℚˣ`.
- **Operations & Conventions**:
  - Vandermonde matrix `FiniteVandermondeExclusionWitness.matrix W i j = W i ^ (j : ℕ)`.
  - Residue fibers `fiber W q c := Finset.univ.filter (fun i => (W i : ZMod q) = c)`.
  - `padicNorm p q = p ^ (v_p(q.den) - v_p(|q.num|))` matching Mathlib's `padicNorm.eq_zpow_of_ne_zero`.
- **Reused Owner Declarations**:
  - `InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness.determinant_eq_pairwise_separation`
  - `InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log`
- **Excluded Stronger Claims**: Does not construct Bombieri–Stepanov auxiliary polynomials for `L`-functions or global number-field product formulas over arbitrary `NumberField K`.

#### Contract B — Masking & Filtered Powers (`MaskingAndFilteredPowers.lean`)
- **Claim IDs**: `N5`, `N6`.
- **Carriers & Typeclasses**: `ZMod q` and `Fin k → ZMod q` (`[NeZero q]`); `MvPolynomial (Fin 2) R` and `Polynomial R` (`[CommRing R]`, plus `[CharZero R]` for `≠`).
- **Operations & Conventions**:
  - Masking maps `Equiv.subLeft v` (`b ↦ v - b`) and `Equiv.subRight b` (`v ↦ v - b`).
  - `MvPolynomial.X 0` represents `x`, `MvPolynomial.X 1` represents filter tag `y`; specialization `y ↦ 1` uses `MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1]`.
- **Excluded Stronger Claims**: Does not formalize probabilistic tensor ensembles over growing prime bases or asymptotic rank lower bounds (Theorem 5.6).

#### Contract C — Finite Pressure & Legendre Duality (`FinitePressureDuality.lean`)
- **Claim IDs**: `N7` (reusing `E7`).
- **Carriers & Typeclasses**: Nonempty finite index sets `s : Finset ι`, potentials `c a w : ι → ℝ`, inverse temperature `β : ℝ`, and `InfoGeometry.LogPotential.LegendreModel`.
- **Operations & Conventions**:
  - `tropicalPressure s hs c a β := s.sup' hs (fun i => c i + β * a i)`
  - `smoothPressure s c a β := Real.log (∑ i ∈ s, Real.exp (c i + β * a i))`
  - `gibbsEntropy s w := - ∑ i ∈ s, w i * Real.log (w i)`
  - `affine_pressure_gap_contradiction` requires global upper/lower affine bounds on `[β₀, ∞)` with `κ_upper < κ_lower`.
- **Reused Owner Declarations**: `InfoGeometry.LogPotential.LegendreModel.fenchelGap_nonneg`, `LegendreModel.fenchelGap_def`.
- **Excluded Stronger Claims**: Does not construct asymptotic thermodynamic limits `lim_{N → ∞} (1/N) log Z_N` or characteristic-zero/residue-field functionals `H` and `J`.

#### Contract D — Conditional Contradiction & Half-Plane Compatibility (`ConditionalContradictionSchema.lean`)
- **Claim IDs**: `C1`–`C4`, `N8` (reusing `E1a`, `E2`, `E3`, `E4a`, `E4b`, `E5`, `N1`–`N7`).
- **Carriers & Typeclasses**:
  - `DedekindZetaZerosOnLine` and `HeckeLZerosOnLine` require `K : Type` (universe `0`, matching `GeneralizedRiemannHypothesisContracts.lean`), `[Field K]`, `[NumberField K]`, `MeromorphicOn f Set.univ`.
  - `_root_.RiemannHypothesis` uses `RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing` (`(1 : ℝ) / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0`).
  - `erh_existing_owners_halfPlane_compatibility` uses universe-polymorphic `F : Type uF`, `R : Type uR`, `ι : Type uι`.
- **Excluded Stronger Claims**: `C1`–`C4` are strictly conditional (`[bucket_2_conditional]`); they do **not** prove `DedekindZetaZerosOnLine`, `HeckeLZerosOnLine`, or `_root_.RiemannHypothesis`.

### 3.2 Causal Poset (Proved DAG vs. Conditional & Open Edges)

Only solid arrows (`──▶`) denote actual Lean proof dependencies verified by the compiler; dashed arrows (`- - ▶`) denote unproved `[bucket_2_conditional]` hypotheses or `[bucket_3_open_debt]` missing implications.

```text
[PROVED UPSTREAM OWNERS (LEAN KERNEL)]
  E6: VandermondeExclusionBridge ──────────────────────────▶ N2: vandermonde_residue_fiber_multiplicity_dvd
  E5: AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log ──▶ N4: rational_product_formula_padicNorm
  Mathlib (coprimality/log) ───────────────────────────────▶ N1: stepanov_prime_log_bound
  Mathlib (Matrix.det) ────────────────────────────────────▶ N3: hiddenDependenceMatrix_det
  Mathlib (ZMod/MvPolynomial) ─────────────────────────────▶ N5, N6: oneTimePad_uniform_prob, filteredTwoFactorPoly_coeff_x2_y
  E7: Potential.Thermo.LegendreModel ──────────────────────▶ N7: finite_variational_pressure_inequality, affine_pressure_gap_contradiction, legendreModel_smoothPressure_fenchelGap_nonneg

  E1a: NumberFieldDedekindZetaEulerProduct ──┐
  E2:  NumberFieldHeckeLFunction            ──┼──▶ N8: erh_existing_owners_halfPlane_compatibility (with N1..N7, E3, E5)
  E3:  ActualRiemannZetaVonMangoldtBridge   ──┘

[CONDITIONAL SCHEMA LAYER (bucket_2_conditional)]
  N7 (affine_pressure_gap_contradiction) ──────────────────▶ C1: erh_conditional_slope_contradiction
  C1 + D2/D3/D4/D5 (h_bridge) - - - - - - - - - - - - - - ▶ C2: erh_conditional_dedekindZeta_grh_of_contradiction
  C1 + D2/D3/D4/D5 (h_bridge) - - - - - - - - - - - - - - ▶ C3: erh_conditional_hecke_grh_of_contradiction ──▶ E4a (heckeLZerosOnLine_implies_dedekindZetaZerosOnLine)
  C1 + D2/D3/D4/D5 (h_bridge) - - - - - - - - - - - - - - ▶ C4: erh_conditional_riemannHypothesis_of_contradiction ──▶ E4b (riemannHypothesis_of_rightHalfPlane)

[OPEN DEBT LAYER (bucket_3_open_debt — NO PROVED ARROWS INTO C1..C4)]
  D1 (Dec 2026 ERH Manuscript), D2 (Lemma 3.3), D3 (Thm 5.5), D4 (Thm 5.6),
  D5 (Asymptotic H & J), D6 (Galois/Artin holomorphy), D7 (Appendix A), D9 (Semantic correspondence)
```

---

## 4. Verification Record (`Coagula`)

All checks below were executed directly in `/home/goutev/repos/info-geometry-lean-v4.36.0` on the final `.lean` files under `lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/`.

### 4.1 Lean Declarations & Transitive Axiom Audit (`AxiomAudit.lean`)

- **Command**: `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/AxiomAudit.lean`
- **Result**: Exit code `0`.
- **Coverage**: **53 public declarations** audited across all 4 modules via explicit `#print axioms` statements:
  1. `PrimeDivisibilityAndVandermonde.lean` — **18 declarations**:
     `stepanov_prime_power_prod_dvd`, `stepanov_prime_log_bound`, `stepanov_prime_log_bound_of_height`, `stepanov_uniform_multiplicity_log_bound`, `vandermonde_pair_prod_dvd`, `vandermonde_mod_collision_dvd`, `fiber`, `vandermonde_residue_fiber_multiplicity_dvd`, `hiddenDependenceMatrix`, `hiddenDependenceMatrix_det`, `hiddenDependenceMatrix_zmod_det_zero`, `hiddenDependenceMatrix_int_det_ne_zero`, `hiddenDependenceMatrixParam`, `hiddenDependenceMatrixParam_det`, `rational_product_formula_mul`, `padicNorm_eq_zpow_padicValNat`, `rational_product_formula_padicNorm`, `rational_product_formula_padicNorm_units`.
  2. `MaskingAndFilteredPowers.lean` — **15 declarations**:
     `oneTimePadSubLeftEquiv`, `oneTimePadSubRightEquiv`, `oneTimePad_sum_over_key`, `oneTimePad_sum_over_msg`, `oneTimePad_fiber_card`, `oneTimePad_subset_card`, `oneTimePad_uniform_prob`, `independentDigits_subset_card`, `independentDigits_uniform_prob`, `filteredTwoFactorPoly`, `filteredTwoFactorPoly_coeff_x2_y`, `unfilteredTwoFactorPoly`, `unfilteredTwoFactorPoly_coeff_two`, `filteredTwoFactorPoly_eval_y_one`, `filtered_vs_unfiltered_isolation`.
  3. `FinitePressureDuality.lean` — **14 declarations**:
     `tropicalPressure`, `smoothPressure`, `gibbsEntropy`, `gibbsWeight`, `gibbsWeight_nonneg`, `gibbsWeight_pos`, `gibbsWeight_sum_eq_one`, `tropical_le_smoothPressure`, `smoothPressure_le_tropical_add_log_card`, `slope_activation_inequality`, `finite_variational_pressure_inequality`, `finite_variational_pressure_eq_gibbs`, `affine_pressure_gap_contradiction`, `legendreModel_smoothPressure_fenchelGap_nonneg`.
  4. `ConditionalContradictionSchema.lean` — **6 declarations**:
     `erh_conditional_slope_contradiction`, `erh_conditional_dedekindZeta_grh_of_contradiction`, `erh_conditional_hecke_grh_of_contradiction`, `erh_conditional_dedekind_of_hecke_grh`, `erh_conditional_riemannHypothesis_of_contradiction`, `erh_existing_owners_halfPlane_compatibility`.
- **Axiom Footprint**: Every one of the 53 declarations depends solely on subsets of `[propext, Classical.choice, Quot.sound]` (specifically `[propext, Quot.sound]` for pure `Matrix`/`Equiv` definitions and `[propext, Classical.choice, Quot.sound]` for the remaining declarations). Zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool`/`native_decide`.

### 4.2 Quality Gates, Brute-Force Tactic Scan, & `.olean` Artifacts

| Check | Exact Command | Observed Result |
|---|---|---|
| OpenGauss strict screener | `python3 tools/infra/opengauss_screener.py --strict lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/*.lean` | Exit `0` — `All screened files passed cleanly (0 traps detected).` |
| Semantic vacuity gate | `python3 tools/quality/semantic_vacuity_gate.py lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/*.lean` | Exit `0` — `semantic_vacuity: 0` |
| Brute-force / placeholder regex scan | `rg -n '\b(sorry\|admit\|axiom\|opaque\|unsafe\|native_decide\|simp_all\|aesop\|grind\|ring_nf)\b\|\bset_option\s+maxHeartbeats' lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/` | `0` hits |
| Wide unbounded `simp` & `decide` scan | Python comment-stripped scan across all 5 files | `wide_simp=0`, `decide=0` in all 5 files |
| Compiled `.olean` artifacts | `ls -la .lake/build/lib/lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/` | Present for all 5 modules (`PrimeDivisibilityAndVandermonde.olean`, `MaskingAndFilteredPowers.olean`, `FinitePressureDuality.olean`, `ConditionalContradictionSchema.olean`, `AxiomAudit.olean`) |

### 4.3 Disjointness & Pending Independent Final Gates

- **Disjointness invariant**:
  - New Lean directory only: `lean/InfoGeometry/Arithmetic/ERHArithmeticTensor/` (5 files).
  - New documentation file only: `docs/OPENAI_DEC2026_ERH_ARITHMETIC_TENSOR_EPISTEMIC_COMPILATION.md`.
  - Zero edits to existing Lean owners, `lean/InfoGeometry/All.lean`, `lakefile.lean`, `lake-manifest.json`, `external_refs/**`, or `/home/goutev/repos/info-geometry-lean`.
- **Independent final gates**: Locked Lake build (`run_locked_lake_build.py --wait-for-build-lock --wfail`) and independent Gate 1 / Gate 2 checks on the complete final tree including this document are run at integration acceptance; this document reports only directly observed checks above and makes no whole-repository build claim.
