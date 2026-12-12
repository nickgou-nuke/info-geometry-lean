# Epistemic Compilation & Theorem Contract: Para-Kähler Super-Grassmannian Exponential Chart, Bruhat Horizon Continuation, Momentum Map & Jacobi Deviation

> **Status:** `maintained theorem contract`  
> **Lean Owner:** [`ParaKahlerBruhatHorizonBridge.lean`](../lean/InfoGeometry/SuperGrassmannian/ParaKahlerBruhatHorizonBridge.lean)  
> **Axiom Audit:** [`ParaKahlerBruhatHorizonBridgeAudit.lean`](../lean/InfoGeometry/SuperGrassmannian/ParaKahlerBruhatHorizonBridgeAudit.lean)  
> **Reused Repository Owners:**
> - [`FiveGradedLieSuperalgebra.lean`](../lean/InfoGeometry/SuperGrassmannian/FiveGradedLieSuperalgebra.lean) (quintic $\mathcal{D}^5 - 5\mathcal{D}^3 + 4\mathcal{D} = 0$ & concrete 5-grading)
> - [`GradedGraphTransition.lean`](../lean/InfoGeometry/SuperGrassmannian/GradedGraphTransition.lean) (noncommutative fractional graph-chart degree preservation)
> - [`ParaKahlerMaurerCartanQGT.lean`](../lean/InfoGeometry/Canonical/ParaKahlerMaurerCartanQGT.lean) (`ParaComplexStructure`, `ParaKahlerDatum`, `paraBerryTwoForm`)
> - [`Berezinian.lean`](../lean/InfoGeometry/Canonical/Berezinian.lean) & [`SuperTraceBerezinian.lean`](../lean/InfoGeometry/Algebra/SuperTraceBerezinian.lean) (`ber`, `supertrace`)
> - [`OperatorRiccatiLogarithmicDerivative.lean`](../lean/InfoGeometry/OperatorAlgebra/OperatorRiccatiLogarithmicDerivative.lean) (`hasDerivAt_ringInverse_curve`, noncommutative matrix Riccati)
> - [`BornParaKahlerHorizonShear.lean`](../lean/InfoGeometry/Canonical/BornParaKahlerHorizonShear.lean) & [`AffinePin55Cover.lean`](../lean/InfoGeometry/Canonical/AffinePin55Cover.lean)

---

## 1. Correction Table (Six Sign & Convention Fixes Applied Before Coding)

| # | Speculative / Source Claim | Actual Rigorous Statement | Disposition |
|---|---|---|---|
| **1** | For $\mathcal{G} = \operatorname{diag}(\eta, -\eta)$ and $Z_0(X) = \binom{I}{X}$, $Z_0^\ddagger \mathcal{G} Z_0 = I + X^\ddagger \eta X$. | Exact matrix block multiplication yields $Z_0(X)^T \operatorname{diag}(\eta, -\eta) Z_0(X) = \eta - X^T \eta X$. The expression $\eta + X^T \eta X$ occurs instead for $\mathcal{G}_+ = \operatorname{diag}(\eta, +\eta)$. | **Fixed & proved** (`bruhatFrame_gram_eq`, `bruhatFrame_gram_plus_eq`) |
| **2** | Exact closed-form $\mathcal{K}$ equal to $\ln\det(\dots) - \ln\det(\dots) - \operatorname{Tr}[(I + \bar x^T\eta x)^{-1}\bar\theta^\ddagger C (I + \bar\theta^\ddagger C\theta)^{-1}\theta]$. | Exact Schur-complement Berezinian is $\ln\det(H_{00} - H_{01}H_{11}^{-1}H_{10}) - \ln\det H_{11}$; expanding $\ln\det(I - M) = -\operatorname{Tr}(M) + \mathcal{O}(M^2)$ yields the $-\operatorname{Tr}[\dots]$ term only up to higher even nilpotent corrections, and $H_{01}$ also receives cross-terms from $(x, y)$ unless diagonal block-vanishing holds. | **Fixed & proved** (exact Schur identity `schur_berezinian_eq`; expansion marked conditional) |
| **3** | Equating a 133-dimensional $\mathbb{Z}_2$-graded superalgebra $\{\mathcal{Q},\mathcal{Q}\} \to P_+$ directly with the 133 Noether charges of $\mathfrak{e}_7$, and mixing $10\times 10$ upper-left matrix blocks $x^A{}_B$ with 10-vector translations $x^A P_+^A$. | The 5-grading $\mathbf{10} \oplus \mathbf{32} \oplus (\mathfrak{so}(5,5)\oplus\mathfrak{sl}(2)\oplus\mathbb{R}) \oplus \mathbf{32} \oplus \mathbf{10}$ sums to $10+32+49+32+10 = 133$ as an **ordinary real Lie algebra** ($\mathfrak{e}_7$), whereas Grassmann-odd coordinates $\theta^{\dot s}_\alpha$ and $\operatorname{Ber}$ live in a $\mathbb{Z}_2$-graded supermodule / exterior algebra. We keep the 2-step nilpotent alternating bracket $\Phi : S \times S \to V$ explicit and separate it from $133$-dim $\mathfrak{e}_7$. | **Separated honestly** (`TwoStepNilp` / BCH section) |
| **4** | $\exp(\tau\mathcal{H})\binom{I}{X_0}$ with $\mathcal{H} = L(X_0)\begin{pmatrix}0&-\mathcal{G}_0\widetilde V_0^\ddagger\mathcal{G}_0\\\widetilde V_0&0\end{pmatrix}L(-X_0)$ gives both $\dot X(0) = V_0$ and pure $\cos(\tau\Omega)/\sin(\tau\Omega)$ evolution in split signature. | At $\tau = 0$, the fractional derivative $\dot X(0)$ of $Z(\tau) = \exp(\tau\mathcal{H})\binom{I}{X_0}$ equals the bottom-left block $V_0$ directly (rescaling by $(I + \dots)^{-1/2}$ changes the initial coordinate velocity!). Moreover, for split signature $(5,5)$, $\Omega^2$ is indefinite, producing a **three-branch trichotomy**: oscillatory (`cos/sin`), hyperbolic (`cosh/sinh`), and null/nilpotent linear shear. | **Fixed & proved** (`hasDerivAt_bruhatChart_riccati`, `homogeneous_lift_initial_velocity`, and 3-branch solutions) |
| **5** | $\cos(\tau_*\Omega) = 0$ and $\sin(\tau_*\Omega) = I$ at the horizon $\tau_* = \pi/(2\omega_{\max})$. | $\operatorname{Ber}(A(\tau_*)) = 0$ occurs whenever at least one eigenvalue vanishes ($\omega_{\max}\tau_* = \pi/2$); $\cos(\tau_*\Omega) = 0$ and $\sin(\tau_*\Omega) = I$ hold globally only in the isotropic equal-frequency case $\Omega = \omega I$. For unequal frequencies, only the fastest mode crosses the $U_0 \to U_{w_0}$ horizon first. | **Fixed & proved** (`oscMode_horizon_zero`, `oscMode_reflected_horizon_smooth`) |
| **6** | $\mathcal{R}_{w_0} = \begin{pmatrix}0 & \Gamma^{(5)}\\ \Gamma^{(5)} & 0\end{pmatrix}$ preserves $\mathcal{G} = \operatorname{diag}(\eta, -\eta)$ unconditionally. | Direct block multiplication gives $\mathcal{R}_{w_0}^T \operatorname{diag}(\eta, -\eta) \mathcal{R}_{w_0} = \operatorname{diag}(\Gamma^T(-\eta)\Gamma, \Gamma^T \eta \Gamma)$. Thus $\mathcal{R}_{w_0}$ is a $\mathcal{G}$-isometry **iff** $\Gamma^T\eta\Gamma = -\eta$ (true for the $\mathbb{R}^{5,0} \leftrightarrow \mathbb{R}^{0,5}$ signature-flipping reflection $\Gamma_{5,5}$), and is an anti-isometry ($\mathcal{G} \mapsto -\mathcal{G}$) whenever $\Gamma^T\eta\Gamma = +\eta$. | **Fixed & proved** (`horizonReflection_isometry_of_neg`, `horizonReflection_antiIsometry_of_pos`, `horizonReflection_gamma55_isometry`) |

---

## 2. Mathematical Derivation of the Continuations (Momentum Map $\mu$ & Jacobi Deviation)

### 2.1 Homogeneous Momentum Map $\mu : \mathcal{M} \to \mathfrak{g}^*$ Across $U_0 \cap U_{w_0}$

Let $\mathcal{G}$ be any symmetric/invertible ambient bilinear matrix on $\mathbb{R}^{N}$, and let $Z$ be a full-rank rectangular $N \times k$ frame such that $G_Z := Z^T \mathcal{G} Z$ is invertible with left inverse $G_Z^{-1}$ ($G_Z^{-1} (Z^T \mathcal{G} Z) = I_k$).

1. **Right-$P_0$ Gauge-Invariant $\mathcal{G}$-Orthogonal Projector:**
   $$P(Z) := Z\, G_Z^{-1}\, Z^T \mathcal{G} \in M_N(\mathbb{R}).$$
   - **Idempotence:** $P(Z)^2 = Z G_Z^{-1} (Z^T \mathcal{G} Z) G_Z^{-1} Z^T \mathcal{G} = Z G_Z^{-1} Z^T \mathcal{G} = P(Z)$.
   - **Right-$P_0$ invariance:** For any $h \in \operatorname{GL}_k(\mathbb{R})$, $G_{Zh} = h^T G_Z h \implies (G_{Zh})^{-1} = h^{-1} G_Z^{-1} (h^{-1})^T$, hence:
     $$P(Z h) = (Z h)(h^{-1} G_Z^{-1} (h^{-1})^T)(h^T Z^T)\mathcal{G} = Z G_Z^{-1} Z^T \mathcal{G} = P(Z).$$
     Thus $P$ descends cleanly from homogeneous frames $Z$ to $[Z] \in \mathcal{M} = G/P$.

2. **Noether Pairing & Chart-Flip Equivariance Across $U_0 \cap U_{w_0}$:**
   For $Y \in \mathfrak{g}$, define the momentum pairing $\mu_Y(Z) := \operatorname{Tr}(Y P(Z))$. For any invertible $\mathcal{G}$-isometry $\mathcal{R}$ ($\mathcal{R}^T \mathcal{G} \mathcal{R} = \mathcal{G}$), $(\mathcal{R} Z)^T \mathcal{G} (\mathcal{R} Z) = Z^T \mathcal{G} Z$ so $P(\mathcal{R} Z) = \mathcal{R} P(Z) \mathcal{R}^{-1}$, and trace cyclicity yields:
   $$\mu_{\mathcal{R} Y \mathcal{R}^{-1}}(\mathcal{R} Z) = \operatorname{Tr}\!\big((\mathcal{R} Y \mathcal{R}^{-1})(\mathcal{R} P(Z) \mathcal{R}^{-1})\big) = \operatorname{Tr}(Y P(Z)) = \mu_Y(Z).$$
   Applying this to $\mathcal{R} = \mathcal{R}_{w_0}(\Gamma_{5,5})$ proves exact momentum-map continuity across the $U_0 \leftrightarrow U_{w_0}$ horizon patch!

3. **Exact Conservation Along the Global Geodesic Lift $Z(\tau) = \exp(\tau\mathcal{H}) Z_0$:**
   Suppose $\mathcal{H}$ belongs to the Lie algebra of $\mathcal{G}$-infinitesimal isometries: $\mathcal{H}^T \mathcal{G} + \mathcal{G} \mathcal{H} = 0$.
   Differentiating $M(\tau) := \exp(\tau\mathcal{H})^T \mathcal{G} \exp(\tau\mathcal{H})$ gives:
   $$\frac{d}{d\tau} M(\tau) = \exp(\tau\mathcal{H})^T (\mathcal{H}^T \mathcal{G} + \mathcal{G} \mathcal{H}) \exp(\tau\mathcal{H}) = 0 \implies M(\tau) = M(0) = \mathcal{G}.$$
   Therefore $\exp(\tau\mathcal{H})$ is an exact $\mathcal{G}$-isometry for all $\tau \in \mathbb{R}$, commutes with $\mathcal{H}$ ($\exp(\tau\mathcal{H})\,\mathcal{H}\,\exp(-\tau\mathcal{H}) = \mathcal{H}$), and hence for all $\tau \in \mathbb{R}$ (including right through horizon points $\det A(\tau_*) = 0$):
   $$\mu_{\mathcal{H}}(Z(\tau)) = \operatorname{Tr}\!\big(\mathcal{H}\, \exp(\tau\mathcal{H}) P(Z_0) \exp(-\tau\mathcal{H})\big) = \operatorname{Tr}(\mathcal{H} P(Z_0)) = \mu_{\mathcal{H}}(Z_0).$$

### 2.2 Jacobi Geodesic Deviation & Split-Signature Lyapunov Trichotomy

Along each decoupled normal mode of the curved split-signature para-Kähler symmetric space, the linearized Jacobi deviation equation takes the form $\ddot J(\tau) + K J(\tau) = 0$:

1. **Compact / Physical Harmonic Sector ($K = +\omega^2$, $\omega > 0$):**
   $$J_{\mathrm{comp}}(\tau) = c_1 \cos(\omega\tau) + c_2 \sin(\omega\tau), \qquad \ddot J_{\mathrm{comp}} = -\omega^2 J_{\mathrm{comp}}.$$
   Every orbit satisfies $|J_{\mathrm{comp}}(\tau)| \le |c_1| + |c_2|$ for all $\tau \in \mathbb{R}$; hence its Lyapunov growth rate vanishes ($\lambda_L = 0$).

2. **Hyperbolic / Boost / Twin-Scrambling Sector ($K = -\kappa^2$, $\kappa > 0$):**
   $$J_{\mathrm{hyp}}(\tau) = c_1 e^{\kappa\tau} + c_2 e^{-\kappa\tau}, \qquad \ddot J_{\mathrm{hyp}} = +\kappa^2 J_{\mathrm{hyp}}.$$
   For $c_1 > 0, c_2 \ge 0$, for every $\tau > 0$:
   $$\frac{\ln J_{\mathrm{hyp}}(\tau)}{\tau} \ge \kappa + \frac{\ln c_1}{\tau},$$
   and whenever $c_2 \ge 0$, $J_{\mathrm{hyp}}(\tau) \le (c_1 + c_2) e^{\kappa\tau}$ for $\tau \ge 0$, yielding the exact positive Lyapunov exponent $\lim_{\tau\to+\infty} \frac{1}{\tau}\ln J_{\mathrm{hyp}}(\tau) = \kappa$.

3. **Null / Nilpotent Shear Sector ($K = 0$):**
   $$J_{\mathrm{null}}(\tau) = c_1 + c_2\tau, \qquad \ddot J_{\mathrm{null}} = 0.$$
   Deviation grows only linearly, yielding zero exponential Lyapunov rate.

---

## 3. Acceptance Classification (`BUCKET 1/2` vs. Conditional vs. `BUCKET 3`)

- **`BUCKET 1/2` (Kernel-proved in `ParaKahlerBruhatHorizonBridge.lean`):**
  1. 2-step nilpotent BCH group laws (`twoStep_mul_assoc`, `twoStep_inv_mul`, `twoStep_mul_inv`), left-invariant Maurer–Cartan bosonic/fermionic super-vielbein derivative (`hasDerivAt_leftTranslate_twoStep`), skew torsion 2-form (`supertorsion2Form_skew`), and non-vanishing concrete symplectic supertorsion witness (`supertorsion2Form_ne_zero_witness`).
  2. Corrected split-signature Bruhat Gram identity $\eta - X^T\eta X$ (`bruhatFrame_gram_eq`), `ambientMetricPlus` sign comparison (`bruhatFrame_gram_plus_eq`), exact $\mathcal{R}_{w_0}$ isometry/anti-isometry criterion (`horizonReflection_isometry_of_neg`, `horizonReflection_antiIsometry_of_pos`), explicit `(5,5)` involution & isometry witness (`gamma55_sq`, `gamma55_flips_eta55`, `horizonReflection_gamma55_isometry`), and Schur-complement Berezinian identity (`schur_berezinian_eq`).
  3. Noncommutative matrix Riccati equation on $X = B A^{-1}$ (`hasDerivAt_bruhatChart_riccati` reusing `OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve`), off-center linear lift conjugation & initial velocity (`homogeneous_lift_initial_velocity`), oscillatory $U_0 \leftrightarrow U_{w_0}$ smooth horizon crossing (`oscMode_horizon_zero`, `oscMode_reflected_horizon_smooth`, `oscMode_overlap_inversion`), hyperbolic no-horizon mode (`hypMode_denom_pos`, `hypMode_linear_lift`), and null mode (`nullMode_linear_lift`).
  4. Momentum map projector idempotence (`gramProjector_idem`), right-$P_0$ gauge invariance (`gramProjector_right_gauge_inv`), $\mathcal{R}_{w_0}$ chart-flip equivariance (`momentumPairing_isometry_equivariant`), continuous metric preservation (`exp_preserves_metric_of_skew`), and all-time horizon-crossing Noether conservation (`momentumPairing_conserved_along_flow`).
  5. Exact Jacobi deviation ODE solutions & Lyapunov bounds across compact (`jacobiCompact_ode`, `jacobiCompact_bound`), hyperbolic (`jacobiHyperbolic_ode`, `jacobiHyperbolic_lyapunov_lower`, `jacobiHyperbolic_lyapunov_upper`), and null (`jacobiNull_ode`) sectors.
- **Explicitly Open (`BUCKET 3`):**
  - Infinite-dimensional supermanifold ringed-space atlas with anticommuting odd Grassmann-valued coordinates $(\theta^{\dot s}_\alpha)$ (beyond the finite alternating pairing $\Phi$ and even real matrix block calculus).
  - Full interacting many-body TDHFB dynamics and closed-orbit Maslov / EBK spectrum quantization.
