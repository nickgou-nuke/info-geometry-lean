# Dual-Engine Architecture: Lean 4 Verification Oracle $\longleftrightarrow$ Julia Numerical Executor

This document formalizes the repository-wide dual-pipeline paradigm, where **Lean 4 acts as the algebraic compiler and verification oracle**, and **Julia acts as the high-performance numerical and GPU executor**.

---

## 1. Architectural Division of Labor

```
                 LEAN 4: THE ALGEBRAIC ORACLE
  ┌────────────────────────────────────────────────────────┐
  │ • Exact Algebraic Equivalence & Graded Invariants      │
  │ • Chentsov Markov Congruence & Sufficient Compression  │
  │ • Submersion Splitting & Vanishing Drift (P_V θ̇ = 0)   │
  │ • Continuous Colimits & Hodge Laplacian Commutation    │
  │ • Finite Matrix GNS Left Ideals & Tomita Duality       │
  └───────────────────────────┬────────────────────────────┘
                              │
            ┌─────────────────┴─────────────────┐
            │ Native C Shared ABI / JSON Tables │
            │ (Lake emit-c / Exporter Pipeline) │
            └─────────────────┬─────────────────┘
                              ▼
                 JULIA: THE NUMERICAL EXECUTOR
  ┌────────────────────────────────────────────────────────┐
  │ • Grassmann.jl: Bitwise blade arithmetic (UInt64, ⊻)   │
  │ • Reduced-order solvers: Invert only H_p, skip V_p     │
  │ • Automatic Differentiation: Enzyme.jl, Zygote.jl      │
  │ • High-throughput ODE flows: OrdinaryDiffEq.jl         │
  │ • Hardware Acceleration: CUDA.jl / Metal.jl SIMD       │
  └────────────────────────────────────────────────────────┘
```

---

## 2. Certified Mathematical Contracts Transferred to Julia

### Contract 1: Metric Inversion Truncation ($O(D^3) \to O(d_{\mathcal{H}}^3)$)
* **Lean 4 Source:** `InfoGeometry.Canonical.NaturalGradientSubmersionFlow` & `InfoGeometry.Epistemology.RiemannianSubmersion`
* **Certified Invariant:**
  $$P_{\mathcal{V}}(\tilde{\nabla} \mathcal{L}) = 0 \implies \dot{\theta} = P_{\mathcal{H}}(\dot{\theta}), \qquad g(\dot{\theta}, \dot{\theta}) = g(P_{\mathcal{H}} \dot{\theta}, P_{\mathcal{H}} \dot{\theta})$$
* **Julia Operational Contract:** The numerical solver in Julia omits allocating, computing, and inverting the vertical $d_{\mathcal{V}} \times d_{\mathcal{V}}$ block.
* **Payoff:** For overparameterized architectures ($d_{\mathcal{V}} \gg d_{\mathcal{H}}$), complexity drops from cubic in ambient parameter dimension $O((d_{\mathcal{H}} + d_{\mathcal{V}})^3)$ to cubic only in the invariant base $O(d_{\mathcal{H}}^3)$, with a formal Lean 4 guarantee of zero gauge drift.

### Contract 2: Bitwise Blade Arithmetic & Koszul Sign Certification
* **Lean 4 Source:** `InfoGeometry.Algebra.ChakravalaGA`
* **Certified Invariants:**
  $$\epsilon(p, q) = (-1)^{p \cdot q}, \quad \iota(v) \iota(w) + \iota(w) \iota(v) = 2 Q(v, w)$$
* **Julia Operational Contract:** Two complementary Julia layers share the isolated project environment (`tools/infra/julia_contracts/Project.toml` & `Manifest.toml` with `DirectSum v0.8.22` and `Grassmann v0.8.46`, mirrored into `sandbox/Grassmann.jl/` by the exporter):
  1. `LeanCertifiedContracts.jl` provides bitmask `BasisBlade` / `koszul_sign` / `blade_mul` checks matching `InfoGeometry.Algebra.ChakravalaGA`.
  2. `chakravala/ChakravalaGA.jl` (and `CertifiedGeometricCalculus.jl` in `sandbox/Grassmann.jl/`) adapts `Grassmann.jl` multivectors via `blade_mul` (metric-dependent geometric product), `wedge_mul` (exterior product), and explicitly scale-normalized sandwiches `normalized_versor_sandwich` (`x ⊘ r`) and `normalized_rotor_sandwich` (`r >>> x`). Degenerate signatures such as `Cl(1,0,1)` use `Grassmann.Submanifold(DirectSum.DiagonalForm(1, 0))` (since `Signature("+0")` drops `'0'`).
* **Payoff:** Machine-checked Koszul/anticommutation invariants combined with signature-aware `DirectSum.jl`/`Grassmann.jl` execution for finite-dimensional Clifford algebras (`Cl(1,2)`, `Cl(1,0,1)`, `Cl(3,3)`, `Cl(5,5)`, `Cl(n+1,1)`), while keeping Euclidean/Jordan/Krein/Frechet kernels cleanly separated.

### Contract 3: Chentsov Markov Compression (Zero Metric Distortion)
* **Lean 4 Source:** `InfoGeometry.Epistemology.ChentsovMetricInvariance`
* **Certified Invariant:**
  $$g_P(v, w) = g_{T_* P}(T_* v, T_* w) \quad \text{for congruent Markov kernel } T$$
* **Julia Operational Contract:** High-dimensional empirical data on alphabet $\mathcal{X}$ can be compressed via sufficient partition into summary space $\mathcal{Y}$.
* **Payoff:** Fisher-Rao geodesic shooting runs directly on $\mathcal{Y}$ with certified zero loss of information metric geometry.

### Contract 4: GNS Left Ideals and State-Dependent Tomita Duality
* **Lean 4 Source:** `InfoGeometry.QuantumContext.MatrixGNS` & `InfoGeometry.QuantumContext.AttentionKMSState`
* **Certified Invariants:**
  $$J_\rho \circ \Delta_\rho \circ J_\rho = \Delta_\rho^{-1}, \quad \forall X, A \in \mathcal{N}_\omega \implies X A \in \mathcal{N}_\omega, \quad \omega(B^T B) = 0 \iff B = 0 \text{ (for } \rho > 0 \text{)}$$
* **Julia Operational Contract:** KV-cache pruning in attention layers is verified to produce genuine GNS left ideals without destroying stability on anchor tokens. State-dependent Tomita conjugation $J_\rho(X) = \rho^{1/2} X^T \rho^{-1/2}$ and modular flow $\Delta_\rho(X) = \rho X \rho^{-1}$ are numerically verified to machine precision ($< 10^{-12}$).

### Contract 5: Fermionic CAR Projectors and Generalized HFB Density
* **Lean 4 Source:** `InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge`
  (`car_number_hole_idempotents`, `hfbDensity_idempotent_iff`,
  `hfbDensity_real_isHermitian`, `hfbDensity_real_block_bounds`)
* **Certified Invariants:** for a CAR pair, $N = a^\dagger a$ and $\tilde N = a a^\dagger$ satisfy
  $N^2 = N$, $\tilde N^2 = \tilde N$, $N + \tilde N = 1$, $N\tilde N = \tilde N N = 0$; and
  $$\mathcal R = \begin{pmatrix}\rho & \kappa\\ -\bar\kappa & 1-\bar\rho\end{pmatrix},\qquad
  \mathcal R^2 = \mathcal R \iff \rho-\rho^2 = -\kappa\bar\kappa \ \wedge\ \rho\kappa = \kappa\bar\rho .$$
* **Julia Operational Contract:** `NuclearGrassmann.jl` (source tracked in
  `tools/infra/julia_contracts/`, exported into `sandbox/Grassmann.jl/`):
  - Tier 1 (`CollectiveRotor`): `Cl(3,0)` chiral tripod volume via `Grassmann.jl` wedge product (`vp ∧ vn ∧ vr`) and `plane_rotor_rotate` via normalized `Grassmann.jl` rotor sandwich `(rotor >>> vector) / scalar(reverse(rotor) * rotor)`;
  - Tiers 2–3 (`ShellModelBitmask`, `HeavyGrassmannian`): bitmask creation/annihilation with Jordan–Wigner signs, Gosper-enumerated fixed-particle-number Slater bases ($M \le 64$, cost $\propto \binom{M}{A}$), strictly right-to-left two-body action, signed Parlett–Reid Pfaffians, Thouless overlaps via the Pfaffian identity, and closed-form HFB densities.
* **Scope:** Lean proves the CAR projector identities and the idempotency criterion.
  Bitmask sign conventions, the Pfaffian, the Thouless overlap and density formulas are
  cross-checked against brute-force Fock-space linear algebra in
  `test_nuclear_grassmann.jl` ($M \le 6$, real and complex $Z$); they are not formalized.

---

## 3. Tooling & Execution Harness

The pipeline is driven by:
1. **Isolated Julia Environments (Default Environments Untouched):**
   - `tools/infra/julia_contracts/Project.toml` & `Manifest.toml` (synchronized into `sandbox/Grassmann.jl/` on export)
   - `tools/infra/julia_contracts/chakravala/Project.toml` & `Manifest.toml`
2. **Contract Exporter:** `tools/infra/export_lean_julia_contracts.py`
   - Exports the machine-readable manifest `sandbox/Grassmann.jl/certified_contracts.json`.
   - Generates the certified Julia module `sandbox/Grassmann.jl/LeanCertifiedContracts.jl`.
   - Generates the cross-verification test harness `sandbox/Grassmann.jl/test_contracts.jl`.
   - Verifies that every contract's Lean module and theorem names exist in source before exporting.
   - Copies tracked Julia contract sources and the synchronized `Project.toml` / `Manifest.toml` from `tools/infra/julia_contracts/`
     (`sandbox/Grassmann.jl` is a submodule path and cannot hold parent-tracked files).
3. **Verification Suite:**
   - Export: `python3 tools/infra/export_lean_julia_contracts.py`
   - Execute via:
     - `julia --project=tools/infra/julia_contracts/chakravala tools/infra/julia_contracts/chakravala/test_chakravala.jl`
     - `julia --project=tools/infra/julia_contracts tools/infra/julia_contracts/test_nuclear_grassmann.jl`
     - `julia --project=sandbox/Grassmann.jl sandbox/Grassmann.jl/test_chakravala.jl`
     - `julia --project=sandbox/Grassmann.jl sandbox/Grassmann.jl/test_nuclear_grassmann.jl`
     - `julia --project=sandbox/Grassmann.jl sandbox/Grassmann.jl/test/runtests.jl`
     - `julia --project=sandbox/Grassmann.jl sandbox/Grassmann.jl/test_contracts.jl`
