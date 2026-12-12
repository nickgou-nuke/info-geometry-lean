# Epistemic Compilation & Theorem Contract: Jacobson Null-Cone Gravity, $\mathcal{N}=2$ Induced Newton Constant, Para-Kähler Monge–Ampère & Madelung–Bohm Identity

> **Status:** `maintained theorem contract`  
> **Lean Owner:** [`JacobsonMongeAmpereBridge.lean`](../lean/InfoGeometry/Canonical/JacobsonMongeAmpereBridge.lean)  
> **Axiom Audit:** [`JacobsonMongeAmpereBridgeAudit.lean`](../lean/InfoGeometry/Canonical/JacobsonMongeAmpereBridgeAudit.lean)  
> **Reused Repository Owners:**
> - [`MadelungJacobsonGravity.lean`](../lean/InfoGeometry/Physics/MadelungJacobsonGravity.lean) (`BdG_Hamiltonian`, `heat_flux_is_viscous_dissipation`)
> - [`CalabiYauRNMongeAmpere.lean`](../lean/InfoGeometry/Canonical/CalabiYauRNMongeAmpere.lean) (`RNEntropySourcesMongeAmpere`, `UnitRelativeVolumeState`)
> - [`ParaKahlerBruhatHorizonBridge.lean`](../lean/InfoGeometry/SuperGrassmannian/ParaKahlerBruhatHorizonBridge.lean) (Bruhat frame, `horizonReflection`, momentum map)

---

## 1. Correction Table (8 Gravity / Monge–Ampère / Wasserstein Fixes + Pauli Draft Rejections)

| # | Speculative / Prose Claim | Exact Rigorous Statement | Disposition |
|---|---|---|---|
| **1** | Unitary boost $\exp(-i\frac{2\pi}{\kappa} K_{\text{boost}})|0_+,\tilde 0_-\rangle = Z^{-1/2}\sum_n e^{-\pi E_n/\kappa}|n\rangle_+\otimes|\tilde n\rangle_-$. | Real-time unitary evolution preserves product states; producing the thermal TFD weights requires a two-mode **Bogoliubov squeezer** $\exp(\sum_k\theta_k(a_k^\dagger\tilde a_k^\dagger - a_k\tilde a_k))$ with $\tanh\theta_k = e^{-\pi\omega_k/\kappa}$. | **Recorded in contract** |
| **2** | $\mathcal{N}=2$ makes induced Newton constant $G_{\text{eff}}$ "automatically UV-finite" by boson–fermion cancellation. | While $n_B = n_F = 4$ cancels the quartic zero-point energy $(n_B - n_F)\Lambda^4 = 0$, the **area-law coefficient** is $n_B + \frac{1}{2}n_F = 6 > 0$ (bosons & fermions add with the same sign). Thus $G_{\text{eff}} = (8\pi f_\pi^2)^{-1}$ is finite only because the physical cutoff $\Lambda_{\text{QCD}} = 4\pi f_\pi$ is imposed. | **Fixed & proved** (`n2_quartic_cancel_and_area_pos`, `n2_induced_newton_constant`) |
| **3** | Kähler–Einstein Monge–Ampère $\operatorname{Ber}(\partial_+\partial_-\mathcal{K}) = \exp(-\Lambda\mathcal{K} - 8\pi G\mathcal{W})$ is the sourced Einstein equation $G_{M\bar N} = 8\pi G\langle T_{M\bar N}\rangle$. | $\rho = -\partial_+\partial_-\ln\operatorname{Ber}(\partial_+\partial_-\mathcal{K})$ is the **Ricci 2-form**, giving $R_{M\bar N}$ (Kähler–Einstein), whereas Einstein's $G_{M\bar N}$ subtracts $\frac{1}{2} R g_{M\bar N}$ (requiring trace-reversed source potentials and Bianchi closure). Meanwhile, Jacobson's null-cone bilinear proportionality yields $R_{\mu\nu} + \Phi g_{\mu\nu} = 8\pi G_{\text{eff}} T_{\mu\nu}$, and contracted Bianchi conservation fixes $\Phi = -\frac{1}{2}R + \Lambda_{\text{eff}}$. | **Fixed & proved** (`jacobson_null_cone_proportionality`, `jacobson_einstein_algebra_recovery`) |
| **4** | Arbitrary $\Lambda_{\text{eff}}$ in vacuum Grassmannian Monge–Ampère. | The 1D/homogeneous Kähler–Einstein potential $\mathcal{K}(u,v) = \ln(1 + u v)$ solves $(\partial_u\partial_v \mathcal{K}) = \exp(-2\mathcal{K})$ with fixed exponent $2$, transforming by a pure gauge shift across $U_0 \leftrightarrow U_{w_0}$. On $\mathbb{Z}_2$-graded balanced supermanifolds ($p_+ + q_+ = p_- + q_-$), the superdimension vanishes, yielding Ricci-flatness. | **Fixed & proved** (`hasDerivAt_paraKahler_mongeAmpere`, `paraKahler_bruhat_inversion_gauge_and_mongeAmpere`, `superdimension_ricci_flat_iff`) |
| **5** | Euclidean Brenier convexity & Riemannian Bakry–Émery displacement convexity on split signature $(5,5)$. | On split-signature $(5,5)$, the cross-Hessian $\partial_+\partial_-\mathcal{K}$ is indefinite (Kim–McCann pseudo-Riemannian transport rather than Euclidean convex Brenier transport). | **Recorded in `BUCKET 3` boundary** (`KimMcCannPseudoRiemannianTransportBoundary`) |
| **6** | Squared Bures distance equals the infimum of the quadratic displacement operator $\widehat{C}_{(5,5)}$. | $2[1 - \operatorname{Tr}\sqrt{\sqrt{\rho_0}\rho_1\sqrt{\rho_0}}]$ is the **Bures distance** (overlap cost $I - |\Psi\rangle\langle\Psi|$), distinct from quadratic oscillator-shift transport costs. | **Separated in contract** |
| **7** | Madelung HJB potential equals $+\frac{\hbar^2}{8} g^{MN}\partial_M\ln\varrho\,\partial_N\ln\varrho$. | In the Madelung transform $\Psi = R e^{i\Phi/\hbar}$ ($\varrho = R^2$), the quantum potential in HJB is the Bohm potential $-\frac{\hbar^2}{2} \frac{R''}{R} = -\frac{\hbar^2}{4}\frac{\varrho''}{\varrho} + \frac{\hbar^2}{8}\left(\frac{\varrho'}{\varrho}\right)^2$, differing from the Fisher integrand by the $\varrho''/\varrho$ second-derivative term. | **Fixed & proved** (`madelung_bohm_vs_fisher_identity`) |
| **8** | External draft `AgentEmergentGravity55` (`True`/`rfl` stubs + wrong-sign `pinReflect_reverses_chirality`). | Rejected under `AGENTS.md` / Pauli policy; replaced by genuine Lean 4 proofs inside `InfoGeometry` owners. | **Rejected & replaced** |

---

## 2. Acceptance Classification

- **`BUCKET 1/2` (Kernel-proved in [`JacobsonMongeAmpereBridge.lean`](../lean/InfoGeometry/Canonical/JacobsonMongeAmpereBridge.lean)):**
  - `jacobson_null_cone_proportionality`, `jacobson_null_cone_unique_scalar`, `jacobson_einstein_algebra_recovery`, `boost_rotation_noncommute`,
  - `n2_quartic_cancel_and_area_pos`, `n2_induced_newton_constant`,
  - `hasDerivAt_paraKahler_mongeAmpere`, `paraKahler_bruhat_inversion_gauge_and_mongeAmpere`, `superdimension_ricci_flat_iff`, `madelung_bohm_vs_fisher_identity`.
- **Explicitly Open (`BUCKET 3`):** `SeeleyDeWittHeatKernelBoundary`, `RaychaudhuriCongruencePdeBoundary`, `KimMcCannPseudoRiemannianTransportBoundary`.
