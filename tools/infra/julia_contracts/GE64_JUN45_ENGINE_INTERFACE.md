# Ge64 JUN45 Microscopic CAR Hamiltonian & Overlap-Aware Soloviev Engine Interface

**Lean Contract:** [NuclearGe64JUN45CARHamiltonian.lean](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Physics/NuclearGe64JUN45CARHamiltonian.lean)  
**Julia Implementation:** [Ge64JUN45EngineInterface.jl](file:///home/goutev/repos/info-geometry-lean/tools/infra/julia_contracts/Ge64JUN45EngineInterface.jl)  
**Test Suite:** [test_ge64_jun45_engine_interface.jl](file:///home/goutev/repos/info-geometry-lean/tools/infra/julia_contracts/test_ge64_jun45_engine_interface.jl)

## 1. Valence Model Space ($^{64}\mathrm{Ge}$, JUN45)

- **Core:** $^{56}\mathrm{Ni}$ ($Z_{\text{core}} = 28$, $N_{\text{core}} = 28$).
- **Valence particles:** $Z_{\text{val}} = 4$, $N_{\text{val}} = 4$ ($A = 64$).
- **Valence shells (proton and neutron):**
  - $1p_{3/2}$ ($n=1, \ell=1, 2j=3$, $\varepsilon = -9.82800\,\text{MeV}$, capacity $4$)
  - $0f_{5/2}$ ($n=0, \ell=3, 2j=5$, $\varepsilon = -8.70870\,\text{MeV}$, capacity $6$)
  - $1p_{1/2}$ ($n=1, \ell=1, 2j=1$, $\varepsilon = -7.83880\,\text{MeV}$, capacity $2$)
  - $0g_{9/2}$ ($n=0, \ell=4, 2j=9$, $\varepsilon = -6.26170\,\text{MeV}$, capacity $10$)
- **Total fermionic modes:** $22 + 22 = 44$.
- **Slater determinant dimensions:**
  - Unconstrained ($4p + 4n$): $\binom{22}{4}^2 = 53{,}509{,}225$.
  - $M = 0, \pi = +1$: $1{,}831{,}531$.

## 2. Hamiltonian & Interaction Conventions

- **Microscopic CAR Hamiltonian:**
  $$H = E_{\mathrm{core}} I + \sum_{ij} t_{ij} a_i^\dagger a_j + \frac{1}{4}\sum_{ijkl} V_{ijkl}\, a_i^\dagger a_j^\dagger a_l a_k.$$
- **Grade-$0$ scattering polynomial:**
  $$a_i^\dagger a_j^\dagger a_l a_k = D_{ik} D_{jl} - \delta_{kj} D_{il}, \qquad D_{ij} = a_i^\dagger a_j.$$
- **Two-body normalization:** KSHELL `.snt` entries $V^J_{\mathrm{NAS}}(ab,cd)$ are mapped to $m$-scheme $V_{pqrs}$ via `decouple_j_to_m_scheme` using $1/\sqrt{(1+\delta_{ab})(1+\delta_{cd})}$ (`_norm_ab`).
- **Mass scaling (KSHELL vs BIGSTICK):**
  - KSHELL uses `(A / A_ref) ^ p_kshell` (with `A_ref = 58`, `p_kshell = -0.3` for JUN45).
  - BIGSTICK uses `(A_ref / A) ^ p_bigstick` with `p_bigstick = -p_kshell`.
  - Always convert via `kshell_to_bigstick_scale(A, A_ref, p_kshell)` to avoid double-scaling or sign inversion.

## 3. Overlap-Aware Soloviev & Transition Interface

- Given collective configuration embedding $B : \mathbb{F}^r \to \mathcal{H}$, form overlap $G = B^\dagger B$ and projected Hamiltonian $H_{\mathrm{conf}} = B^\dagger H B$.
- Eliminate zero-overlap redundant directions ($\ker G = \ker B$) via eigendecomposition of $G$ and whitening map $X = U_r d^{-1/2}$ satisfying $X^\dagger G X = I$, solving $\widetilde H = X^\dagger H_{\mathrm{conf}} X$.
- Effective transitions $O_{\mathrm{eff}} = \Omega_f^\dagger O \Omega_i$ with induced norm metrics $G_i = \Omega_i^\dagger \Omega_i$, $G_f = \Omega_f^\dagger \Omega_f$ reproduce normalized full-space transition strengths identically.
