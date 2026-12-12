# Epistemic Compilation & Theorem Contract: Chiral Symmetry Breaking, GMOR, Walecka $\sigma$-$\omega$ RMF, WZW Maslov Anomaly, Skyrmion Observables, $\mathcal{N}=2$ BPS & Seiberg–Witten S-Duality

> **Status:** `maintained theorem contract`
> **Lean Owner:** [`ChiralGmorRmfWzwBpsBridge.lean`](../lean/InfoGeometry/Nuclear/ChiralGmorRmfWzwBpsBridge.lean)
> **Axiom Audit:** [`ChiralGmorRmfWzwBpsBridgeAudit.lean`](../lean/InfoGeometry/Nuclear/ChiralGmorRmfWzwBpsBridgeAudit.lean)
> **Reused Repository Owners:**
> - [`WaleckaZornBdG.lean`](../lean/InfoGeometry/Nuclear/WaleckaZornBdG.lean) (`effectiveMass`, `bogoliubovEnergy_sq`)
> - [`WessZuminoWittenAnomalyBridge.lean`](../lean/InfoGeometry/Canonical/WessZuminoWittenAnomalyBridge.lean) (`wzwAction`, `wzw_action_add`)
> - [`PionChiralGoldstoneNative.lean`](../lean/InfoGeometry/Canonical/PionChiralGoldstoneNative.lean) (`symmetric_pair_bracket_closure`, `cartan_eigenspaces_complementary`)

---

## 1. Correction Table (Seven Mathematical, Sign & Dimensional Fixes)

| # | Speculative / Prose Claim | Exact Rigorous Statement | Disposition |
|---|---|---|---|
| **1** | Expanding $1 - e^{-\mathcal{K}} = 1 - (1 + r^2)^{-1}$ yields the Mexican-hat potential $\frac{\lambda}{4}(r^2 - v_0^2)^2$. | On $r \ge 0$, $f(r) = 1 - (1 + r^2)^{-1} = \frac{r^2}{1 + r^2}$ is **strictly increasing** with unique global minimum at $r = 0$. Spontaneous chiral symmetry breaking at $v_0 = f_\pi > 0$ requires an explicit negative quadratic mass term (e.g. from the indefinite Gram sector or explicit linear sigma potential). | **Fixed & proved** (`kahlerComplement_strictMonoOn`, `kahlerComplement_nonneg`, `kahlerComplement_eq_zero_iff`) |
| **2** | $c_\sigma = -2\hat m \langle\bar q q\rangle_0$ inside $V_{\text{chiral}} - c_\sigma\sigma$ with both $m_\pi^2 = c_\sigma / f_\pi$ and $f_\pi^2 m_\pi^2 = -2\hat m\langle\bar q q\rangle_0 = -(m_u + m_d)\langle\bar u u + \bar d d\rangle_0$. | Dimensional & algebraic consistency forces $c_\sigma = -\frac{2\hat m q_0}{f_\pi}$ ($\text{MeV}^3$), so $m_\pi^2 = \frac{c_\sigma}{f_\pi} \implies f_\pi^2 m_\pi^2 = -2\hat m q_0$. Moreover, with $\hat m = \frac{m_u + m_d}{2}$ and isospin condensate $q_0 = \frac{q_u + q_d}{2}$, $-2\hat m q_0 = -\frac{1}{2}(m_u + m_d)(q_u + q_d)$ (catching the missing factor of $f_\pi$ and $\frac{1}{2}$). | **Fixed & proved** (`gmor_exact_identity`, `gmor_isospin_factor`) |
| **3** | Inconsistent signs on $\frac{1}{2} m_\omega^2 \omega_0^2$ between $V_{\text{eff}}$ and $V_{\text{chiral}}$. | In Lorentzian signature $(+,-,-,-)$, the vector term in $\mathcal{L}_{\text{RMF}}$ is $+\frac{1}{2} m_\omega^2 \omega_0^2 - g_\omega\rho_B\omega_0$, giving the exact stationary repulsive vector mean field $V_V = g_\omega\omega_0 = +\frac{g_\omega^2}{m_\omega^2}\rho_B$. | **Fixed & proved** (`rmf_vector_potential_exact`) |
| **4** | Scalar gap solution $V_S = -\frac{g_\sigma^2}{m_\sigma^2}\rho_S + \frac{3\lambda g_\sigma f_\pi}{m_\sigma^2}\langle\delta\sigma\rangle^2$ around $V_{\text{chiral}}(f_\pi + \delta\sigma, 0)$. | Expanding $V_{\text{chiral}}(f_\pi + \delta\sigma, 0) = \frac{\lambda}{4}(2 f_\pi \delta\sigma + \delta\sigma^2)^2$ yields $\partial_{\delta\sigma} V_{\text{chiral}} = m_\sigma^2 \delta\sigma + 3\lambda f_\pi (\delta\sigma)^2 + \lambda(\delta\sigma)^3$ ($m_\sigma^2 = 2\lambda f_\pi^2$). Stationarity $\partial_{\delta\sigma}V_{\text{chiral}} = -g_\sigma\rho_S$ gives $g_\sigma\delta\sigma = -\frac{g_\sigma^2}{m_\sigma^2}\rho_S - \frac{3\lambda g_\sigma f_\pi}{m_\sigma^2}(\delta\sigma)^2 - \frac{\lambda g_\sigma}{m_\sigma^2}(\delta\sigma)^3$ (flipped quadratic sign + restored cubic term). | **Fixed & proved** (`chiralPotential_shift_deriv`, `rmf_scalar_potential_exact`) |
| **5** | Non-vanishing 5-form WZW cocycle $\operatorname{Tr}((U^{-1}dU)^5)$ directly on $\mathrm{SO}(4)/\mathrm{SO}(3) \cong S^3$. | Any alternating 5-form on a 3-dimensional tangent space ($\mathrm{SU}(2) \cong S^3$) vanishes identically ($\dim S^3 = 3 < 5$). The 5D WZW form requires embedding $\mathrm{SU}(2) \hookrightarrow \mathrm{SU}(N_f)$ with $N_f \ge 3$ ($\pi_5(\mathrm{SU}(3)) = \mathbb{Z}$), whereas $\pi_4(\mathrm{SU}(2)) = \mathbb{Z}_2$ gives the discrete Witten anomaly. | **Fixed & proved** (`alternating_fiveForm_vanishes_on_dim3`, `wzw_level_quantization_iff`) |
| **6** | Symmetrized product ansatz $U_{B=2} = \frac{1}{2}(U_1 U_2 + U_2 U_1) \in \mathrm{SU}(2)$. | Unnormalized averaging of $\mathrm{SU}(2)$ matrices does **not** preserve $\mathrm{SU}(2)$ ($\det \ne 1$ in general): for $U_1 = i\tau_1, U_2 = i\tau_2 \in \mathrm{SU}(2)$, $\frac{1}{2}(U_1 U_2 + U_2 U_1) = 0$. One must project back via polar unitary normalization (when invertible). | **Fixed & proved** (`symmetrized_product_leaves_SU2_witness`) |
| **7** | Flat-$\mathbb{R}^3$ Skyrmion saturates a linear Bogomol'nyi bound $M_B = B \cdot M_{B=1}$. | In flat $\mathbb{R}^3$, no smooth $B \neq 0$ Skyrme map can saturate the Faddeev–Bogomol'nyi bound because saturation requires an isometry with round $S^3$; actual Skyrmion energies strictly exceed the topological bound (which is saturated in BPS submodels or curved $S^3$). The abstract Cauchy–Schwarz / Bogomol'nyi identity holds sharply in inner-product form. | **Separated & proved** (`bogomolnyi_square_bound`) |

---

## 2. Mathematical Derivation of the Continuations

1. **Finite-Temperature Scalar Limit (`thermalFpi`):** Under the parameter $\theta \ge 0$, $f_\pi(\theta) = f_\pi / \cosh\theta$ is strictly decreasing for $\theta > 0$ and satisfies $\lim_{\theta \to +\infty} f_\pi(\theta) = 0$. The current theorem does not identify this scalar limit with the Bruhat horizon or derive it from a thermal Bogoliubov state.
2. **Skyrmion Rotor & Deuteron Channel:** From $M(J) = M_{\text{cl}} + \frac{J(J+1)}{2\mathcal{I}} + E_{\text{Casimir}}$, $M(3/2) - M(1/2) = \frac{3}{2\mathcal{I}}$; magnetic moments $\mu_S = \frac{M_N}{6\mathcal{I}}\langle r^2\rangle_{I=0}$ and $\mu_V = \frac{1}{3} M_N \mathcal{I}$ obey the parameter-free topological product $\mu_S\mu_V = \frac{1}{18} M_N^2 \langle r^2\rangle_{I=0}$; and for two-nucleon spin-isospin pairs, $\vec{\tau}_1\cdot\vec{\tau}_2 = 2I(I+1)-3$, $\vec{\sigma}_1\cdot\vec{\sigma}_2 = 2S(S+1)-3$ give $(\vec{\tau}_1\cdot\vec{\tau}_2)(\vec{\sigma}_1\cdot\vec{\sigma}_2) = -3$ in the deuteron channel $(I=0, S=1)$.
3. **$\mathcal{N}=2$ BPS Mass Bound:** From positivity of rotated supercharge norms, $\forall \varphi \in \mathbb{R},\; M \ge a\cos\varphi + b\sin\varphi \implies M \ge 0 \;\land\; a^2 + b^2 \le M^2$ with $a = \mu_B B, b = v_{\text{top}} Q_{\text{inst}}$.
4. **Seiberg–Witten $\mathrm{SL}(2,\mathbb{Z})$ S-Duality Invariance:** Defining $\mathcal{K}_{\text{SW}}(a, a_D) := \operatorname{Im}(\bar a a_D) = \frac{1}{2i}(\bar a a_D - a \bar a_D)$, every integer symplectic transformation $g = \begin{pmatrix} p & q \\ r & s \end{pmatrix} \in M_2(\mathbb{Z})$ with $\det g = ps - qr = 1$ satisfies
   $$\mathcal{K}_{\text{SW}}(pa + qa_D,\, ra + sa_D) = (ps - qr)\,\mathcal{K}_{\text{SW}}(a, a_D) = \mathcal{K}_{\text{SW}}(a, a_D),$$
   covering both S-duality $(a, a_D) \mapsto (a_D, -a)$ and $T$-monodromy $(a, a_D) \mapsto (a, a_D + a)$ identically.

---

## 3. Acceptance Classification

- **`BUCKET 1/2` (Kernel-proved in [`ChiralGmorRmfWzwBpsBridge.lean`](../lean/InfoGeometry/Nuclear/ChiralGmorRmfWzwBpsBridge.lean)):** All 24 exported theorems covering Fixes 1–7, exact RMF mass & vector potentials, thermal $f_\pi(\theta) \to 0$ limit, WZW $e^{2\pi i k} = 1 \iff k \in \mathbb{Z}$, alternating 5-form vanishing in dimension $3$, Skyrmion rotor splitting & $\mu_S\mu_V$ product, `SU(2)` symmetrized-product counterexample, Bogomol'nyi inner-product inequality, $\mathcal{N}=2$ BPS phase-optimized mass bound, and full $\mathrm{SL}(2,\mathbb{Z})$ invariance of $\mathcal{K}_{\text{SW}}$.
- **Explicitly Open (`BUCKET 3`):** Typed boundary structures `DaiFreedPfaffianBoundary`, `AdhmHolonomyRationalMapBoundary`, `SkyrmePdeExistenceBoundary`, `HalfSkyrmionCrystalEosBoundary`, and `SeibergWittenPeriodBoundary` (never discharged with fake proofs).
