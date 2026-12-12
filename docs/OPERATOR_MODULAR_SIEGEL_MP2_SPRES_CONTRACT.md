# Epistemic Contract: Operator Modular Forms, Siegel `Sp_{2g}(ℤ)`, Vector/`Mp₂(ℤ)` Forms, & `Sp_{res}(ℋ)`–Rieffel–`𝒜₂` KMS

**Status:** Pre-formalization & implementation contract (`BUCKET 1/2` vs `BUCKET 3` boundary)  
**Target Modules:**
1. [FunctionalCalculusModularForms.lean](../lean/InfoGeometry/Modular/FunctionalCalculusModularForms.lean) + [Audit](../lean/InfoGeometry/Modular/FunctionalCalculusModularFormsAudit.lean)
2. [SiegelModularFormsBridge.lean](../lean/InfoGeometry/Modular/SiegelModularFormsBridge.lean) + [Audit](../lean/InfoGeometry/Modular/SiegelModularFormsBridgeAudit.lean)
3. [VectorOperatorModularFormsBridge.lean](../lean/InfoGeometry/Modular/VectorOperatorModularFormsBridge.lean) + [Audit](../lean/InfoGeometry/Modular/VectorOperatorModularFormsBridgeAudit.lean)
4. [InfiniteSpResRieffelA2KMSBridge.lean](../lean/InfoGeometry/Modular/InfiniteSpResRieffelA2KMSBridge.lean) + [Audit](../lean/InfoGeometry/Modular/InfiniteSpResRieffelA2KMSBridgeAudit.lean)

---

## 1. Reused Repository & Mathlib Owners

| Owner Module | Reused Surface |
|---|---|
| [SiegelOperatorAutomorphyBridge.lean](../lean/InfoGeometry/Modular/SiegelOperatorAutomorphyBridge.lean) | `opIm`, `opIm_isHermitian`, `jUnitary_denom_isUnit`, `opIm_fractionalLinear_congruence`, `opIm_fractionalLinear_posDef`, `Sp2nR`, `blockA/B/C/D`, `siegelJ`, `siegelSmul`, `siegelDetRotorCocycle`, `sl2RToSp2R`, `uhpToSiegelOne` |
| [OperatorModularFormsNoncommutativeBridge.lean](../lean/InfoGeometry/Canonical/OperatorModularFormsNoncommutativeBridge.lean) | `IsJUnitaryBlock`, `modular_deriv_anomaly`, `serreDeriv_covariant` |
| [ModularFormsWikiComplementBridge.lean](../lean/InfoGeometry/Canonical/ModularFormsWikiComplementBridge.lean) | `modularForm_S_law`, `modularForm_T_law`, `slash_invariant_SL2Z_of_S_T`, `moebiusC` |
| [NoncommutativeTorusAlgebraBridge.lean](../lean/InfoGeometry/Canonical/NoncommutativeTorusAlgebraBridge.lean) | `NoncommutativeTorusSystem` |
| [ComplexMatrixTomitaDuality.lean](../lean/InfoGeometry/Modular/ComplexMatrixTomitaDuality.lean) | `PositiveComplexDensityFactor`, `complexMatrixTomitaModularData`, `complexMatrixTomitaDualityData` |
| Mathlib (`NumberTheory.ModularForms.*`, `LinearAlgebra.SymplecticGroup`, `Analysis.Matrix.*`, `Analysis.Normed.Lp.lpSpace`, `Analysis.PSeries`) | `UpperHalfPlane`, `ModularGroup.S`/`T`, `SpecialLinearGroup.SL2Z_generators`, `EisensteinSeries.E`, `jacobiTheta`, `Matrix.symplecticGroup`, `Matrix.IsHermitian.spectral_theorem`, `lp`, `summable_nat_rpow_inv`, `multipliable_one_add_of_summable` |

---

## 2. Pillar-by-Pillar `BUCKET 1/2` Proved Specifications vs `BUCKET 3` Boundaries

### Pillar 1 — Functional-Calculus Modular Forms on Uniformly Dissipative Matrices (`Im Z ≥ ε I`)

* **`BUCKET 1/2` (Proved):**
  * `IsUniformlyDissipative ε Z`: `0 < ε ∧ (opIm Z - (ε : ℂ) • 1).PosSemidef`, strictly stronger than `(opIm Z).PosDef`.
  * **Unconditional Non-Normal Lumer–Phillips Decay:** For every uniformly dissipative `Z` (not assuming normality or symmetry!) and every `t ≥ 0`, differentiating `t ↦ exp(2εt) ‖exp(itZ) v‖₂²` yields `‖exp(itZ)‖ ≤ m exp(-εt)`.
  * **Operator $q$-Series Convergence & Continuity:** For polynomially bounded `‖a n‖ ≤ C (n + 1)^r`, `opQSeries a Z := ∑' n : ℕ, a n • NormedSpace.exp (2π i n Z)` is unconditionally `Summable` and `ContinuousOn` `{Z | IsUniformlyDissipative ε Z}`.
  * **Scalar-Block `SL₂(ℝ)` Action & Equivalence:** `sl2MatrixAct γ Z := (aZ + b)(cZ + d)⁻¹` preserves `(opIm Z).PosDef`, satisfies `sl2MatrixAct_mul` and left/right quotient equality.
  * **Exact Operator Automorphy `f((aZ + b)(cZ + d)⁻¹) = (cZ + d)^k f(Z)`:**
    1. All diagonalizable dissipative `Z = P * diagonal λ * P⁻¹` with `(λ i).im > 0`, AND
    2. All non-diagonalizable $2 \times 2$ Jordan blocks `Z = !![λ, w; 0, λ]` (`λ.im > 0`), proved directly via `modular_deriv_anomaly` for `opQSeries a !![λ, w; 0, λ] = !![f λ, w f' λ; 0, f λ]`.
  * Explicit noncommuting dissipative `2 × 2` witness (`dissipativeZ1 * dissipativeZ2 ≠ dissipativeZ2 * dissipativeZ1`).
* **`BUCKET 3` (Typed Boundary):**
  * `GeneralRieszDunfordContourBoundary`: general $m \ge 3$ Riesz–Dunford Dunford-Taylor contour functional calculus and Zariski-density extension from diagonalizable matrices to arbitrary non-diagonalizable matrices.

### Pillar 2 — Full `Sp_{2g}(ℤ)` Siegel Slash Action, Theta Series, & Eisenstein Series

* **`BUCKET 1/2` (Proved):**
  * **Symplectic Group Embedding & Generators:** `Sp2nZ g := Matrix.symplecticGroup (Fin g) ℤ` injects via `sp2nZToSp2nR g` into `Sp2nR g`, acting on `SiegelUpperHalfSpace g` with explicit generators `siegelZ_S g`, `siegelZ_T S hS`, and `siegelZ_Levi U`.
  * **Full Siegel Slash Action:** `siegelSlash g k f γ τ := (det (Cτ + D)) ^ (-k) * f (γ • τ)`, satisfying exact right-action group laws (`siegelSlash_one`, `siegelSlash_mul`), `Submodule` structure `SiegelSlashInvariant g k`, graded weight-addition under multiplication, and exact $g = 1$ reduction to `UpperHalfPlane` weight-`k` slash.
  * **Analytic Siegel Theta Series $\Theta_g(\tau)$:** Spectral lower bound `posDef_quad_lower_bound` proves unconditional absolute convergence `summable_siegelTheta` for **all** `g : ℕ` and **all** `τ : SiegelUpperHalfSpace g`, exact even-translation invariance `siegelTheta_translation_even`, exact `GL_g(ℤ)` Levi invariance `siegelTheta_levi_invariant`, diagonal factorization `siegelTheta_diag_eq_prod`, and $g = 1$ identification with Mathlib `jacobiTheta` + `jacobiTheta_S_smul`.
  * **Siegel Eisenstein Series:** Siegel parabolic subgroup `siegelParabolic g` (`C = 0`), `(det D)^2 = 1`, coset-sum invariance `siegelEisenstein_slash_invariant` for even `k`, and $g = 1$ link to Mathlib `EisensteinSeries.E`.
* **`BUCKET 3` (Typed Boundaries):**
  * `SiegelBraunMaassConvergenceBoundary`: absolute convergence of $\sum_{\gamma \in P_g \backslash \mathrm{Sp}_{2g}(\mathbb{Z})} \det(C\tau + D)^{-k}$ for $g \ge 2$, $k > g + 1$.
  * `SiegelMultivariatePoissonBoundary`: $g$-dimensional multivariate Poisson summation for general non-diagonal $\tau \in \mathfrak{H}_g$ proving $\Theta_g(-\tau^{-1}) = \det(-i\tau)^{1/2} \Theta_g(\tau)$.

### Pillar 3 — Vector-Valued & Operator-Valued Modular Forms (`SL₂(ℤ)` and `Mp₂(ℤ)`)

* **`BUCKET 1/2` (Proved):**
  * **Vector & Operator Slash Actions:** `vvmfSlash`, `opModularLeftSlash`, and `opModularAdSlash` with `SL(2, ℝ)`/`SL(2, ℤ)` right group laws, submodules, graded noncommutative algebra product for `opModularAdSlash`, and `S, T`-generator reduction via `SpecialLinearGroup.SL2Z_generators`.
  * **Nonzero Noncommutative Concrete Modular Forms:** Faithful representation `sl2ZStdRep : SL(2, ℤ) →* GL₂(ℂ)`, vector-valued `periodVectorForm f z := f z • ![z, 1]`, and operator-valued `adjointOperatorForm f z := f z • !![z, -z²; 1, -z]`, instantiated on `EisensteinSeries.E 4`.
  * **Genuine Metaplectic Double Cover `Mp2Z`:** Exact `Group Mp2Z` of pairs `(mat : SL(2, ℤ), phi : ℍ → ℂ)` with `Continuous phi` and `(phi z)^2 = denom mat z`; exact `2`-to-`1` central extension kernel `{1, mp2ZNegOne}` proved via connectedness of `ℍ`; explicit `mp2Z_T` and `mp2Z_S` (`mp2Z_S^4 = mp2ZNegOne`, `mp2Z_S^8 = 1`); half-integer weight `mp2ZSlash` and `jacobiTheta` weight-`1/2` covariance.

### Pillar 4 — Infinite-Dimensional `Sp_{res}(ℋ)` Fredholm Determinants, Rieffel Morita Equivalence, & `𝒜₂` KMS Flows

* **`BUCKET 1/2` (Proved):**
  * **Infinite-Dimensional `Sp_{res}(ℋ)` vs Dual `J`-Unitarity Separation:** Abstract `inf_sesquilinear_congruence_opIm` on Hilbert spaces, plus explicit separation witness on $\ell^2(\mathbb{N}) = \mathtt{lp}\ (\text{fun}\ \_ : \mathbb{N} \Rightarrow \mathbb{C})\ 2$ using the unilateral shift (`IsInfJUnitaryBlock` holds while `IsInfDualJUnitaryBlock` fails!).
  * **Restricted Symplectic Ideal Structure & `ℓ¹(ℕ)` Fredholm Determinant:** Closure of `Sp_res` under `I_HS * I_HS ⊆ I_1`, abstract Kac–Peterson relative Fredholm determinant 2-cocycle, and unconditional `ℓ¹(ℕ)` infinite product `l1FredholmDet a := ∏' n, (1 + a n)` with `l1FredholmDet_mul` and nonvanishing criterion.
  * **Rieffel Morita Equivalence $A_\theta \sim A_{\gamma \theta}$:** Genuine `MulAction (GL (Fin 2) ℤ) IrrationalReal`, Rieffel–Elliott $K_0$ lattice scaling isomorphism `k0Lattice_gl2Z_scale` and converse, plus the genuine infinite-dimensional Rieffel Heisenberg bimodule `(U_L, V_L)` ($A_\theta$) and `(U_R, V_R)` ($A_{-1/\theta}$) on `ℝ → ℂ` with all four left–right commutation identities and noncommutativity witness.
  * **Connes–Marcolli `𝒜₂` Partition Function, Phase Transition, & KMS Flows:** Hermite normal form cardinality `= σ₁(n)`, exact `Z₂(β) = ∑' n, σ₁(n) n^{-β} = ζ(β) ζ(β - 1)` for `β > 2`, exact divergence `¬ Summable` for `β ≤ 2`, and finite-stage Gibbs state-anchored Tomita–Takesaki `KMS_β` modular automorphism flow & `J Δ_β J = Δ_β⁻¹` via `ComplexMatrixTomitaDuality`.
* **`BUCKET 3` (Typed Boundaries):**
  * `NonDiagonalTraceClassFredholmBoundary`: exterior-power determinant $\det(I + T) = \sum_k \operatorname{tr}(\Lambda^k T)$ and general Kac–Peterson central extension on arbitrary trace-class operators.
  * `RieffelCStarImprimitivityCompletionBoundary`: C*-norm completion of the Schwartz–Heisenberg bimodule to an imprimitivity $A_\theta$–$A_{-1/\theta}$-bimodule.
  * `ConnesMarcolliTypeIII1NoKMSBoundary`: inductive-limit Type-$\mathrm{III}_1$ von Neumann completion of `𝒜₂`, absence of KMS$_β$ states on $1 < \beta \le 2$, and $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \ltimes \mathrm{GL}_2(\widehat{\mathbb{Z}})$ action on zero-temperature Shimura states.
