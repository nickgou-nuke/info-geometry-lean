# Contract: directed Gibbs encoding, real Mellin & causal-diamond flow, Brockett & intensity–shape split

Owners:
- `InfoGeometry.Thermo.DirectedMatrixGibbsEncoding` (+ `...Audit`)
- `InfoGeometry.Analysis.RealMellinLoxodromicIntertwining` (+ `...Audit`)
- `InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape` (+ `...Audit`)

Reused owners:
- `InfoGeometry.Thermo.RealMatrixGibbs` (`partition`, `density`, `entropy`, `CFC.log`, `IsStrictlyPositive`)
- `InfoGeometry.Thermo.RealDensityRadialFlow` (`uniformDensity`, `radialDirection`, `trace_uniformDensity_mul`)

## Part A — Directed data to Gibbs geometry (`DirectedMatrixGibbsEncoding`)
Carrier: `Matrix (m ⊕ n) (m ⊕ n) ℝ` for `X : Matrix m n ℝ` and `ε > 0`.

| Claim | Declaration |
|---|---|
| Quadratic form `⟨(u, v), G_ε(X)(u, v)⟩ = ‖u + X v‖² + ε ‖v‖²` and `G_ε(X).PosDef` | `blockGramEps_quadForm`, `blockGramEps_posDef` |
| Exact trace `card m + ‖X‖_F² + ε · card n` and normalized trace-1 positive state `Φ_ε(X)` | `blockGramEps_trace`, `normalizedEncoding_trace`, `normalizedEncoding_posDef` |
| Exact left-inverse decoder `decodeEncoding (Φ_ε(X)) = X` and injectivity | `decode_normalizedEncoding`, `normalizedEncoding_injective` |
| Orthogonal equivariance under `O(m) × O(n)` | `blockGramEps_orthogonal_equivariant`, `normalizedEncoding_orthogonal_equivariant` |
| Gibbs coordinate `K_X = CFC.log (G_ε(X))` gives `RealMatrixGibbs.density K_X = Φ_ε(X)` | `exp_gibbsLogCoordinate`, `density_gibbsLogCoordinate` |
| Scalar gauge invariance `K ↦ K + c • 1` of `RealMatrixGibbs` | `density_add_scalar_one`, `entropy_add_scalar_one` |
| Directed 3-cycle `C ≠ Cᵀ`: identical `C Cᵀ = Cᵀ C = 1`, yet `Φ_ε(C) ≠ Φ_ε(Cᵀ)` | `directedThreeCycle_gram_indistinguishable`, `normalizedEncoding_separates_directedThreeCycle` |
| Four-cycle cross-ratio invariance under `D₁ C D₂` | `two_sided_diagonal_crossRatio_invariant` |

## Part B — Real Mellin intertwining, discrete scale, and causal-diamond flow (`RealMellinLoxodromicIntertwining`)

| Claim | Declaration |
|---|---|
| Log-coordinate equivalence `u = log r` for `M_ω[f]` (`dr/r`) | `mellinCos_eq_integral_exp`, `mellinSin_eq_integral_exp` |
| Dilation-rotation intertwining `M_ω[D_s f] = R_{ω s} M_ω[f]` | `mellinVec_dilation` |
| Loxodromic exponential `exp(u(α I + β J₂)) = e^{α u}(cos(β u) I + sin(β u) J₂)` | `exp_loxodromic2` |
| Discrete scale invariance `f(λ r) = λ^α f(r)` iff 1-periodic `P(v)` | `discreteScaleInvariant_iff` |
| Mantissa-exponent `r = 2^k m` (`1 ≤ m < 2`) and `ℝ_{>0}/2^ℤ ≃ AddCircle (log 2)` | `dyadic_mantissa_decomp`, `dyadicQuotientEquivAddCircle` |
| Causal-diamond coordinates `q(±R) / q(0) / lim_{R⁻}` and modular flow `q_±(s) = e^{2π s} q_±(0)` | `diamondCoord_neg_R`, `diamondCoord_zero`, `diamondCoord_tendsto_top`, `diamondCoord_diamondFlow`, `log_diamondCoord_diamondFlow` |
| Diamond preservation, group law, exact ODEs `dt/ds`, `dr/ds`, expansion-peak-contraction | `diamondFlow_mem`, `diamondFlow_zero`, `diamondFlow_add`, `hasDerivAt_diamondFlow_t`, `hasDerivAt_diamondFlow_r`, `diamondFlow_expand_peak_contract` |

## Part C — Brockett dynamics, spectral contraction, and intensity–shape split (`BrockettSpectralContractionAndIntensityShape`)

| Claim | Declaration |
|---|---|
| Structural Lax identity `⟦Ω, ρ⟧ + ⟦ρ, ⟦ρ, H⟧⟧ = ⟦Ω - ⟦ρ, H⟧, ρ⟧` and skew-symmetry | `brockettRHS_eq_comm_effectiveSkew`, `effectiveSkew_skew` |
| Conservation of all trace powers `tr(ρ(t)^k)` along Brockett flow | `trace_pow_deriv_eq_zero_along_brockett` |
| Monotone alignment `d/dt tr(ρ H) = ‖⟦ρ, H⟧‖_F²` (`[Ω, H] = 0`) and periodic rigidity `⟦ρ, H⟧ = 0` | `alignment_hasDerivAt_along_brockett`, `periodic_brockett_forces_comm_zero` |
| Spectral-contraction exponential excess-purity decay `exp(-2γt)` | `purity_excess_decay_along_contraction` |
| Count-cone square-root map `y_a = 2√μ_a`, `∑ y_a² = 4Z`, and Fisher split `dZ²/Z + Z ∑ dp_a²/p_a` | `countCone_intensity_shape_fisher_split` |
| Noncommutative resolvent `Dlog_W[V]`: integrability, `Dlog_W[W] = 1`, `Dlog_{Zρ}[ZV] = Dlog_ρ[V]`, BKM symmetry, and exact orthogonal split `g_{Zρ}(dZ ρ + Z dρ, dZ ρ + Z dρ) = dZ²/Z + Z g_ρ(dρ, dρ)` | `dlogMatrix_integrableOn`, `dlogMatrix_self`, `dlogMatrix_scale`, `bkmMetric_symm`, `bkmMetric_intensity_shape_split` |

## Open / Separate Scope
- General `Aut(M)` orbit groupoids on infinite-dimensional type `III₁` von Neumann algebras (Hislop–Longo / Marrakchi–Vaes) are not formalized here.
- Empirical fitting / data pipelines for coincidence tables or wavelet multiresolution bounds remain separate.
