# Epistemic Compilation: Schanuel, Monodromy, Zeta, and Modular Temperature (`mathlib-v4.36.0`)

**Target checkout:** `/home/goutev/repos/info-geometry-lean-v4.36.0` (branch `mathlib-v4.36.0`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
**Status:** Nine new Lean 4 modules implemented and kernel-verified (`7,837` Lake jobs, exit `0`, `0` errors, `0` non-module warnings, `0` `sorry`/`admit`/custom axioms, `49/49` principal public theorems audited cleanly via `#print axioms`). All edits are isolated to new files; no existing owners, `lean/InfoGeometry/All.lean`, `lakefile.*`, or `/home/goutev/repos/info-geometry-lean` (`main`, `v4.34.1`) were modified.

---

## 1. Structural Synthesis: $\Omega = (\mathcal{I}_{\mathrm{inv}}, \mathcal{F}_{\mathrm{lost}}, \mathcal{T}_{\mathrm{ord}}, \mathcal{B}_{\mathrm{ext}})$

Every claim extracted from the intake and its *Solve et Coagula* analyses sits inside an ordered quadruple separating invariant shadows from what they erase, the ordered non-commutative bridges, and the unformalized external boundary:

| Axis | Meaning in this formalization | Concrete Lean witnesses |
|---|---|---|
| **$\mathcal{I}_{\mathrm{inv}}$ (Invariant Surface)** | Reversed characteristic determinants, normalized logistic/hyperbolic coordinates, and spectral trace formulas | `eval_reverse_charpoly`, `det_one_sub_smul_fin2`, `primeOddMass_eq_logistic`, `boostState_00`, `spectral_logit`, `hadjiivanovMonodromy_charpoly` |
| **$\mathcal{F}_{\mathrm{lost}}$ (Forgetting Kernel & Frame Cost)** | Exact failure of scalar traces to bound determinants or read nilpotent winding; endpoint vs. lifted-generator splitting; $\mathbb{Q}\hookrightarrow\mathbb{R}$ collapse | `trace_radius_counterexample`, `phase_recovered` ($S_n^n = 1$ vs. $2\pi \bullet I$), `hadjiivanovMonodromy_pow_trace` ($2a^k$) vs. frame-bound `hadjiivanovMonodromy_winding_readout` ($k$), `idempotenceDefect_sigmaZ`, `idempotenceDefect_massJ` |
| **$\mathcal{T}_{\mathrm{ord}}$ (Ordered Bridge & Symmetry Class)** | Non-commutative Banach product limits, Clifford quantum-plane normal forms, probability-weighted KZ curvature, and left/right Maurer–Cartan commutator | `tendsto_pow_of_tendsto_nat_mul_sub_one`, `tendsto_lie_trotter`, `tendsto_sq_mul_exp_commutator`, `two_boost_order_limit`, `ordered_independent`, `mixture_bracket`, `maurerCartan_left_sub_right`, `prime_time`, `shear_time`, `figEightA_mul_conjP` |
| **$\mathcal{B}_{\mathrm{ext}}$ (Field, Limit, & Proof Boundary)** | Explicit external scalar hypothesis (`AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`), Mathlib differentiation/exponential substrate, and unformalized macro-theories excluded from kernel scope | `ordered_independent_exp_pi` (conditional hypothesis), plus `[bucket_3_open_debt]` items listed in §4 |

---

## 2. Reused Repository Owners

All nine new modules build directly atop existing owners in `/home/goutev/repos/info-geometry-lean-v4.36.0` without duplicating definitions:

| Existing owner | Reused mathematical structures |
|---|---|
| `lean/InfoGeometry/Physics/HestenesKreinOperatorCalculus.lean` | `exp_of_sq_eq_neg_one`, `exp_of_sq_eq_one` |
| `lean/InfoGeometry/Clifford/RealDiracMassExtensions.lean` | `Mat2R`, `sigmaZ`, `sigmaX`, `massJ`, `pauli_real_relations` |
| `lean/InfoGeometry/Analysis/BipolarLogDifferential.lean` | `dlog01`, `dlog01_eq_one_div_mul`, `BipolarCrossRatioLog.punctured01` |
| `lean/InfoGeometry/Canonical/BostConnesKMS.lean` | `bostConnesPartition`, `summable_bostConnesWeight`, `normalizedBostConnesWeight`, `tsum_normalizedBostConnesWeight` |
| `lean/InfoGeometry/Algebra/ElementaryShearRoundtrip.lean` | `roundtrip`, `coe_roundtrip` |
| `lean/InfoGeometry/Dynamics/DynamicalZetaFunction.lean` | `matrix_zeta_identity_prop` (refuted universally by `trace_radius_counterexample`) |
| `lean/InfoGeometry/Clifford/LogCftMonodromy.lean` | `lcftPhase`, `logShearBase`, `logShear`, `hadjiivanovMonodromy`, `monodromy_is_parabolic`, `hadjiivanovMonodromy_pow` |

---

## 3. Claim Ledger & Proved Modules

Totals across the 9 new Lean files: **1,505 lines**, **73 public `theorem`s**, **16 public `def`s**.

### 3.1 `lean/InfoGeometry/Analysis/OperatorRootLimits.lean` (290 lines; 6 `theorem`s)
- `norm_exp_sub_one_sub_self_le`, `norm_exp_sub_quad_le` `[kernel_verified]` — explicit Banach-algebra remainder bounds for `NormedSpace.exp`.
- `tendsto_nat_mul_exp_div_sub_one` `[kernel_verified]` — `n • (exp (n⁻¹ • a) - 1) → a` in any complete real Banach algebra `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`.
- `tendsto_nat_mul_rpow_inv_sub_one` `[kernel_verified]` — `n * (x ^ (n⁻¹) - 1) → Real.log x` for `0 < x`.
- `tendsto_sq_mul_exp_commutator` `[kernel_verified]` — `n^2 • (exp (n⁻¹ • a) * exp (n⁻¹ • b) - exp (n⁻¹ • b) * exp (n⁻¹ • a)) → a * b - b * a`.
- `phase_recovered` `[kernel_verified]` — for `I^2 = -1`, `S n = exp (((2 * Real.pi) / n) • I)` satisfies `S n ^ n = 1` (`n ≠ 0`) while `n • (S n - 1) → (2 * Real.pi) • I`.

### 3.2 `lean/InfoGeometry/Analysis/BanachProductLimit.lean` (209 lines; 3 `theorem`s)
- `tendsto_pow_of_tendsto_nat_mul_sub_one` `[kernel_verified]` `[accepted_limited_scope]` — over `[NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]`, `n • (u n - 1) → a` implies `u n ^ n → NormedSpace.exp a`. *Scope note:* uses Mathlib's `NormedSpace.exp` series/continuity API rather than constructing `exp` ab initio.
- `tendsto_euler_exp` `[kernel_verified]` — `(1 + n⁻¹ • a) ^ n → NormedSpace.exp a`.
- `tendsto_lie_trotter` `[kernel_verified]` — `(exp (n⁻¹ • a) * exp (n⁻¹ • b)) ^ n → NormedSpace.exp (a + b)`.

### 3.3 `lean/InfoGeometry/Clifford/OrderedPauliIndependence.lean` (128 lines; 5 `theorem`s, 1 `def`)
- `scaled_pauli_anticomm`, `scaled_pauli_mul_eq_massJ` `[kernel_verified]` — `(v • sigmaX) * (u • sigmaZ) = -((u • sigmaZ) * (v • sigmaX))` and `(u • sigmaZ) * (v • sigmaX) = (u * v) • massJ`.
- `row0Sum`, `row0Sum_ordered_monomial` `[kernel_verified]` — rational linear functional `M ↦ M 0 0 + M 0 1` sending `(u • sigmaZ)^m * (v • sigmaX)^n` to `u^m * v^n`.
- `ordered_independent` `[kernel_verified]` — `AlgebraicIndependent ℚ ![u, v] → LinearIndependent ℚ (fun d : Fin 2 →₀ ℕ => (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1)`.
- `ordered_independent_exp_pi` `[bucket_2_conditional]` — conditional on explicit hypothesis `h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`, which is not imported from `OAI.NumberTheory.Transcendence.Exponential.EulerPi` (not present in this checkout).

### 3.4 `lean/InfoGeometry/Arithmetic/PrimeParityLogit.lean` (203 lines; 13 `theorem`s, 4 `def`s)
- `logistic`, `logit`, `logit_logistic`, `two_mul_logistic_sub_one` `[kernel_verified]` — exact real log-odds / hyperbolic identity `2 * logistic s - 1 = Real.tanh (s / 2)`.
- `primeEvenMass`, `primeOddMass`, `primeOddMass_eq_rpow_mul_even`, `primeEvenMass_add_primeOddMass` `[kernel_verified]` — prime-shift bijection `n ↦ r * n` on `ℕ+` scaling Bost–Connes weights by `(r : ℝ) ^ (-β)`.
- `primeOddMass_eq`, `primeOddMass_eq_logistic`, `logit_primeOddMass`, `two_mul_primeOddMass_sub_one` `[kernel_verified]` — for `r.Prime` and `1 < β`, `primeOddMass r β = 1 / (1 + r ^ β) = logistic (-β * Real.log r)`. *Scope note:* purely an arithmetic Gibbs marginal for `1 < β`; does not assert fermionic Fock-space physics or QFT KMS states.

### 3.5 `lean/InfoGeometry/Clifford/PhaseBoostPrimeParity.lean` (125 lines; 7 `theorem`s, 1 `def`)
- `exp_pi_massJ`, `exp_two_pi_massJ` `[kernel_verified]` — real `M₂(ℝ)` Euler identities `exp (π • massJ) = -1` and `exp ((2 * π) • massJ) = 1`.
- `two_boost_order_limit` `[kernel_verified]` — `n^2 • (exp ((a/n) • sigmaZ) * exp ((b/n) • sigmaX) - exp ((b/n) • sigmaX) * exp ((a/n) • sigmaZ)) → (2 * a * b) • massJ`.
- `boostState`, `exp_boost_matrix`, `trace_exp_boost`, `boostState_00`, `prime_mass_as_boost` `[kernel_verified]` — `primeOddMass r β = boostState (-(β * Real.log r) / 2) 0 0` for `r.Prime`, `1 < β`.

### 3.6 `lean/InfoGeometry/Algebra/ShearMonodromy.lean` (104 lines; 14 `theorem`s, 5 `def`s)
- `shearM`, `figEightA`, `conjP`, `shearM_eq_roundtrip`, `det_conjP`, `figEightA_mul_conjP`, `charpoly_shearM` `[kernel_verified]` — integer matrix conjugacy `figEightA * conjP = conjP * shearM` with `conjP.det = 1` and `charpoly = X^2 - 3 * X + 1`.
- `lambdaPlus`, `lambdaMinus`, `lambdaPlus_mul_lambdaMinus`, `spectral_centered`, `spectral_logit` `[kernel_verified]` — `logit (lambdaPlus / 3) = 2 * Real.log lambdaPlus` and `2 * (lambdaPlus / 3) - 1 = Real.sqrt 5 / 3`. *Scope note:* starts at the 2×2 integer matrices; does not formalize the figure-eight knot 3-manifold complement or Alexander polynomial isomorphism.

### 3.7 `lean/InfoGeometry/Canonical/LogitKZTransport.lean` (217 lines; 13 `theorem`s, 5 `def`s)
- `hasDerivAt_logistic`, `kz_logit_coeff_zero`, `kz_logit_coeff_one` `[kernel_verified]` — `(1 - p) * dlog01 p = 1 / p` and `p * dlog01 p = 1 / (1 - p)` on `p ∈ punctured01`.
- `bracket`, `mixture`, `mixture_bracket`, `mixture_commute_iff`, `mixture_pauli_bracket` `[kernel_verified]` — `[H(p), H(q)] = (q - p) • [X, Y]` for `H(p) = (1 - p) • X + p • Y`, specializing to `(2 * (q - p)) • massJ` on `sigmaZ, sigmaX`.
- `maurerCartanLeft`, `maurerCartanRight`, `maurerCartan_left_sub_right` `[kernel_verified]` — exact ring identity `(d X - U⁻¹ * d U) - (d X - d U * U⁻¹) = [d U, U⁻¹]`.
- `idempotenceDefect`, `idempotenceDefect_eq_zero_iff`, `idempotenceDefect_sigmaZ`, `idempotenceDefect_massJ`, `idempotenceDefect_of_sq_eq_zero` `[kernel_verified]` — algebraic `T^2 - T` defect formulas.
- `prime_time`, `shear_time` `[kernel_verified]` — evaluates `mixture X Y (logistic s)` at the arithmetic prime time `s = -β * log r` and the shear spectral time `s = 2 * log lambdaPlus`.

### 3.8 `lean/InfoGeometry/Dynamics/MatrixZetaSpectralDisk.lean` (137 lines; 6 `theorem`s)
- `trace_radius_counterexample` `[countermodel_found]` `[kernel_verified]` — proves `¬ matrix_zeta_identity_prop !![(2 : ℂ), 0; 0, -2]` via witness `z = 1 / 2`. Preserves the original proposition in `DynamicalZetaFunction.lean`.
- `eval_reverse_charpoly` `[kernel_verified]` — `M.charpoly.reverse.eval z = (1 - z • M).det` for arbitrary finite `n` and `[CommRing R]`.
- `det_one_sub_smul_fin2`, `cayley_hamilton_fin2`, `trace_pow_eq_sum_roots` `[kernel_verified]` — 2×2 Cayley–Hamilton recurrence giving `(M ^ k).trace = l₁ ^ k + l₂ ^ k`.
- `det_one_sub_smul_eq_exp_neg_tsum_trace` `[kernel_verified]` `[accepted_limited_scope]` — proves `det (1 - z • M) = Complex.exp (- ∑' k, (z ^ (k + 1) / (k + 1)) * tr (M ^ (k + 1)))` on the 2×2 spectral disk `‖z * l₁‖ < 1`, `‖z * l₂‖ < 1` (including defective Jordan matrices). *Scope note:* dimension `Fin 2`, ℂ-valued.

### 3.9 `lean/InfoGeometry/Dynamics/MonodromyTraceExamples.lean` (92 lines; 6 `theorem`s)
- `det_one_sub_smul_shearM` `[kernel_verified]` — `det (1 - z • shearM) = 1 - 3 * z + z ^ 2`.
- `phase_at_I_half` `[kernel_verified]` — `lcftPhase (Complex.I / 2) = (Real.exp Real.pi : ℂ)`.
- `hadjiivanovMonodromy_charpoly`, `hadjiivanovMonodromy_det_one_sub`, `hadjiivanovMonodromy_pow_trace` `[kernel_verified]` — characteristic polynomial `(X - C (lcftPhase h)) ^ 2` and power traces `2 * lcftPhase h ^ k` forget the nilpotent shear.
- `hadjiivanovMonodromy_winding_readout` `[kernel_verified]` `[accepted_limited_scope]` — recovers exact winding `k` from `(hadjiivanovMonodromy h ^ k) 0 1 / (logShearBase * lcftPhase h ^ k)` inside the fixed upper-Jordan frame.

---

## 4. Causal DAG of Verified Dependencies

```
HestenesKreinOperatorCalculus ──▶ OperatorRootLimits ──▶ BanachProductLimit
                                           │
                                           ▼
RealDiracMassExtensions ─────┬──▶ PhaseBoostPrimeParity ◀── PrimeParityLogit ◀── BostConnesKMS
                             │                                     │
                             ├──▶ OrderedPauliIndependence         ▼
                             │                             LogitKZTransport ◀── ShearMonodromy ◀── ElementaryShearRoundtrip
BipolarLogDifferential ──────┴─────────────────────────────────────┘

DynamicalZetaFunction ──────────▶ MatrixZetaSpectralDisk ──▶ MonodromyTraceExamples ◀── LogCftMonodromy
```

Every arrow above is a concrete Lean `import` + theorem call inside `/home/goutev/repos/info-geometry-lean-v4.36.0`.

---

## 5. Problem-Relevance Stratification ($\Omega_{\mathrm{rel}}$) & Explicit Open Debt (`[bucket_3_open_debt]`)

In keeping with the *Solve et Coagula* relevance audit, the locally checked core separates sharply from the open frontiers it points toward:

1. **Immediate Computational Diagnostics ($\Omega_{\mathrm{rel},1}$):**
   - `MatrixZetaSpectralDisk` (`trace_radius_counterexample` + spectral-disk theorem) and `MonodromyTraceExamples` illustrate trace-bound failure and Jordan winding sensitivity; quantitative floating-point pseudospectral conditioning, high-dimensional Magnus/Trotter step complexity bounds, and general `n × n` matrix zeta series remain unformalized `[bucket_3_open_debt]`.
2. **Pure-Mathematics Research Seeds ($\Omega_{\mathrm{rel},2}$):**
   - **External Schanuel / `e, π` Premise:** `ordered_independent_exp_pi` takes `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]` as an explicit hypothesis; `OAI.NumberTheory.Transcendence.Exponential.EulerPi` is not present in this checkout.
   - **Non-Commutative Differential Discrepancy:** `maurerCartan_left_sub_right` formalizes the algebraic identity `dX - U⁻¹dU - (dX - dU U⁻¹) = [dU, U⁻¹]`, but constructing a universal non-commutative differential module over `ℚ` and arithmetic orbit bounds for non-commutative transcendence remains `[bucket_3_open_debt]`.
   - **Iterated Integrals & Knots:** The triple logistic integral for `ζ(3)`, regularized Drinfeld associators, braid representations, figure-eight knot 3-manifold topology, and the closed-torus `(1 - z)^2` Artin–Mazur factor remain external `[bucket_3_open_debt]`.
3. **Physics & Formal-Verification Boundaries ($\Omega_{\mathrm{rel},3}$):**
   - `PrimeParityLogit` and `PhaseBoostPrimeParity` establish exact finite-matrix boost/parity identities for `1 < β`; infinite-dimensional Type III₁ von Neumann factors, analytic KMS correlation functions for the Unruh effect, non-semisimple log-CFT fusion, and worldsheet orientifolds are `[bucket_3_open_debt]`.
   - Full repository `InfoGeometry.All` closure on `mathlib-v4.36.0` (including the upstream `LeanArchitect`, `external_refs/lean-coxeter`, `external_refs/Stacks`, and remaining cascade targets) is handled separately by the active Teamwork porting run.

---

## 6. Observed Verification Results

- **Scoped Locked Lake Build (`mathlib-v4.36.0`):**
  ```bash
  cd /home/goutev/repos/info-geometry-lean-v4.36.0 && \
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
    InfoGeometry.Analysis.OperatorRootLimits \
    InfoGeometry.Analysis.BanachProductLimit \
    InfoGeometry.Clifford.OrderedPauliIndependence \
    InfoGeometry.Arithmetic.PrimeParityLogit \
    InfoGeometry.Clifford.PhaseBoostPrimeParity \
    InfoGeometry.Algebra.ShearMonodromy \
    InfoGeometry.Canonical.LogitKZTransport \
    InfoGeometry.Dynamics.MatrixZetaSpectralDisk \
    InfoGeometry.Dynamics.MonodromyTraceExamples
  ```
  - Result: **`Build completed successfully (7837 jobs)`**, exit code **`0`**.
  - Errors across all 9 new files: **`0`**.
  - Non-module-system warnings across all 9 new files: **`0`** (`ZERO_NON_MODULE_WARNINGS`).
- **Debt / Placeholder Scan:**
  - Command: `rg -n '\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|: True\b'` across all 9 files -> **`ZERO_DEBT_MATCHES`**.
- **Axiom Dependency Audit (`#print axioms`):**
  - Checked 49 principal public theorems across all 9 modules via temporary `lean/InfoGeometry/_TmpAxiomAudit.lean` (`run_locked_lean.py --wait-for-build-lock`, deleted immediately afterward).
  - Result: **`49/49`** depend solely on subsets of `[propext, Classical.choice, Quot.sound]` (`maurerCartan_left_sub_right` uses `[propext]`; `ZERO_SORRY_AX`).
