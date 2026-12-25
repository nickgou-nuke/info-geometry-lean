# Formal Certification and End-to-End Numerical Realization of the 5-Stage $^{134}\mathrm{Pr}$ ($Z = 59, N = 75, A = 134$) Nuclear 3D Chirality Pipeline

**Document Class:** *Computer Physics Communications* (CPC) Program Summary, Mathematical Blueprint, and Formal Verification Certificate  
**Repository:** `info-geometry-lean` (HEAD `73513a3e99bd421f234506da4eb17d75121ac39b`)  
**Formal Verification Baseline:** Lean `v4.34.1` (`leanprover/lean4:v4.34.1`), Mathlib (`lake-manifest.json` pin `v4.34.1`)  
**Numerical Simulation Baseline:** Julia `1.10.5` (`scripts/pr134_chirality/Project.toml`)  
**Observed Artifacts:** `artifacts/pr134_chirality/pr134_full_analysis_report.txt`, `artifacts/pr134_chirality/pr134_full_analysis_summary.json` (generated `2026-12-19 17:04:20`)

---

## Executive Summary

This document certifies the mathematical specification, kernel-checked Lean 4 / Mathlib formalization, and end-to-end Julia simulation of the five-stage nuclear 3D chirality pipeline for the odd–odd rare-earth benchmark nucleus $^{134}\mathrm{Pr}$ ($Z = 59$, $N = 75$, $A = 134$):

1. **Stage 1 (Microscopic Core & Triaxial PES):** $N_{\mathrm{sh}} = 12$ parity/$D_2$-blocked deformed harmonic-oscillator + self-consistent radial NL3 Walecka relativistic mean-field (RMF) / Nilsson RHB solver (`_diagonalize_nl3_coupled_sector`), Krein–Majorana real embedding $\Phi_{\mathrm{KM}} : M_{2N}(\mathbb{C}) \hookrightarrow M_{4N}(\mathbb{R})$, symmetry-adapted Cayley-retracted metriplectic cooling on $\mathrm{O}(2N)/\mathrm{U}(N)$, isospin-symmetric pairing ($G_{0,p} = G_{0,n} = 20.3\,\mathrm{MeV}$), and coupled $2 \times 2$ Dual-FAM contour Thouless–Valatin moments of inertia $(\mathcal{J}_s, \mathcal{J}_i, \mathcal{J}_l)$.
2. **Stage 2 (Pure Real-Symmetric 2-qp Triaxial PRM):** $\pi h_{11/2} \otimes \nu h_{11/2}^{-1}$ ($N_v = 144$) triaxial Particle-Rotor Model projected onto the physical $D_2$ subspace of dimension $36(2I+1)$ using the anomalous body-fixed angular-momentum commutator $[\hat{I}_1, \hat{I}_2] = -i \hat{I}_3$ and the real-symmetric Coriolis sign flip $-2\hat{I}_2 \hat{J}_2 = +2 I_{y,\mathrm{im}} J_{y,\mathrm{im}}$, wired with explicit Stage 1 BCS quasiparticle energies $E_\nu^{(\tau)}$, $(u_\mu u_\nu \pm v_\mu v_\nu)$ pairing attenuation/coherence factors, and second-order volume-conserving $Q_0$, with zero complex arithmetic.
3. **Stage 3 (SVD-Free 3D AMP+GCM Across the Kato–Bruhat Horizon):** 3D tilted-axis cranking (TAC), 3D Euler-angle angular-momentum-projected Generator Coordinate Method (AMP+GCM) via Parlett–Reid / Robledo Pfaffian overlaps (including full $K$-resolved Wigner $D^I_{KK'}$ kernels), SVD-free kept-subspace projection (Newton–Schulz matrix sign + McWeeny purification with automatic `BigFloat` near-horizon sign polish), coupled Newton–Schulz Hill–Wheeler whitening initialized inside $\operatorname{im}(\mathcal{P}_{\mathrm{kept}})$ with multi-slice 15/16-modulus Ozaki-II CRT contractions, and Schur-reordered Jordan-cluster Drazin inverse regularization removing Kato–Bruhat singularities ($\Upsilon \to 0$) with zero `svd`/`svdvals`/`opnorm(..., 2)` calls.
4. **Stage 4 (Topological Chirality & Berry Phase):** Mapping spin-projected yrast states $|\Psi_I\rangle$ to $2I$ Majorana stars on $\mathbb{CP}^1 \to S^2$ via companion + square-free GCD root deflation (handling degenerate roots such as $(z-1)^{28}$), evaluating the strictly $S_{2I}$-permutation-invariant squared pseudoscalar invariant $\chi_{\mathrm{Maj}}^{(2)}(I)$, and computing the Fubini–Study Quantum Geometric Tensor (QGT) Berry curvature $\Omega_{\beta\gamma}$ together with the genuine 1044-dimensional $^{134}\mathrm{Pr}$ $I = 14$ closed-loop Pancharatnam Berry phase encircling the planar-chiral conical intersection ($\gamma_{\mathrm{Berry}} \equiv \pi \pmod{2\pi}$) vs. a contractible loop ($\gamma_{\mathrm{Berry}} \equiv 0 \pmod{2\pi}$).
5. **Stage 5 (Chiral Transfer Couplings & Benchmark Certification):** Formalizing and verifying the 5-graded fermionic CAR single-vs-pair transfer chain identity, Fock-space $\mathbb{Z}_2$ chiplex ($\chi$, $T_{\mathrm{chp}}$) electromagnetic selection rules, odd-even spin staggering, Band 1 vs. Band 2 $B(E2)$ comparison, and quantitative alignment against Petrache et al. (*NPA* 597, 1996), Frauendorf & Meng (*NPA* 617, 1997), Starosta et al. (*PRL* 86, 2001), Tonev et al. (*PRL* 96, 052501, 2006), and NNDC ENSDF $^{134}\mathrm{Pr}$ (*Nucl. Data Sheets* 103, 1, 2004).

---

## 1. Exact Mathematical Formulation (Stages 1–5)

### 1.1 Stage 1: Microscopic Core, Krein–Majorana Packing, Cayley Metriplectic Cooling & Dual-FAM

#### 1.1.1 $D_2$/Parity-Blocked Single-Particle Basis ($N_{\mathrm{sh}} = 12$) & NL3 Mean-Field Coupling
In the Cartesian harmonic-oscillator basis $|n_x, n_y, n_z, s\rangle$ spanning $N_{\mathrm{sh}} = 12$ major shells ($N_{\mathrm{osc}} = n_x + n_y + n_z \in \{0, \dots, 11\}$), parity $\hat{P} = (-1)^{n_x + n_y + n_z}$ partitions the $\binom{14}{3} = 364$ spatial orbitals into $161$ even-parity and $203$ odd-parity orbitals per signature block, yielding $728$ spin-orbitals per species ($1456$ total spin-orbitals, with $N_{\mathrm{qp}} = 1200$ active quasiparticle modes in the $^{134}\mathrm{Pr}$ pairing/cranking window).

Radial NL3 Walecka-RMF Klein–Gordon meson fields $(-\nabla^2 + m_\phi^2)\phi = S_\phi$ ($\sigma, \omega, \rho$, Coulomb) are solved self-consistently for $^{134}\mathrm{Pr}$ alongside the nuclear-matter saturation condition at $\rho_0 = 0.148\,\mathrm{fm}^{-3}$, yielding $m^*/m_N = 0.5956$, scalar depth $S(0) = -381.17\,\mathrm{MeV}$, vector depth $V_\omega(0) = 316.52\,\mathrm{MeV}$, relativistic Dirac spin-orbit potentials $V_{\ell s,\tau} = -\frac{(\hbar c)^2}{4 M_\tau^{*2} r}\frac{d(V_\tau - S)}{dr}$, and isovector Coulomb/$\rho$ averages $(V_{\mathrm{Coul,avg}}, V_{\rho,\mathrm{avg}})$. These feed directly into `_diagonalize_nl3_coupled_sector` via the NL3-coupled spin-orbit strength $\kappa_\tau^{\mathrm{eff}} = \frac{1}{2}\big(\kappa_\tau^{\mathrm{BR}} + \kappa_{\mathrm{NL3},\tau}/0.80\big)$ and isovector shell shift.

#### 1.1.2 Complex Nambu–Gor'kov Density & Particle-Hole Duality
Over $\mathbb{C}^{2N}$, the generalized HFB/RHB density and quasiparticle Hamiltonian take the block Nambu–Gor'kov form:
$$\mathcal{R}_{\mathbb{C}} = \begin{pmatrix} \rho & \kappa \\ -\kappa^* & I_N - \rho^* \end{pmatrix}, \qquad \mathcal{H}_{\mathbb{C}} = \begin{pmatrix} h - \lambda I_N & \Delta \\ -\Delta^* & -(h - \lambda I_N)^* \end{pmatrix},$$
with $\rho^\dagger = \rho$ and $\kappa^T = -\kappa$. Under the Pauli-$X$ particle-hole operator $\tau_x = \begin{pmatrix} 0 & I_N \\ I_N & 0 \end{pmatrix}$, $\mathcal{R}_{\mathbb{C}}$ is Hermitian idempotent ($\mathcal{R}_{\mathbb{C}}^2 = \mathcal{R}_{\mathbb{C}} = \mathcal{R}_{\mathbb{C}}^\dagger$) if and only if $\rho - \rho^2 = -\kappa \kappa^*$ and $\rho \kappa = \kappa \rho^*$, and satisfies unconditional particle-hole duality:
$$\tau_x \mathcal{R}_{\mathbb{C}}^* \tau_x = I_{2N} - \mathcal{R}_{\mathbb{C}}, \qquad \tau_x \mathcal{H}_{\mathbb{C}}^* \tau_x = -\mathcal{H}_{\mathbb{C}}.$$

#### 1.1.3 Krein–Majorana Real Embedding $\Phi_{\mathrm{KM}}$
Define the Krein–Majorana realification $\Phi_{\mathrm{KM}} : M_{2N}(\mathbb{C}) \hookrightarrow M_{4N}(\mathbb{R})$ by:
$$\Phi_{\mathrm{KM}}(A + i B) := \begin{pmatrix} A & -B \\ B & A \end{pmatrix}, \qquad A, B \in M_{2N}(\mathbb{R}).$$
$\Phi_{\mathrm{KM}}$ is an injective unital $\mathbb{R}$-algebra $*$-homomorphism:
$$\Phi_{\mathrm{KM}}(X Y) = \Phi_{\mathrm{KM}}(X)\Phi_{\mathrm{KM}}(Y), \qquad \Phi_{\mathrm{KM}}(X^\dagger) = \Phi_{\mathrm{KM}}(X)^T, \qquad \Phi_{\mathrm{KM}}(I_{2N}) = I_{4N}.$$
The real complex structure $J_{\mathbb{R}} := \Phi_{\mathrm{KM}}(i I_{2N}) = \begin{pmatrix} 0 & -I_{2N} \\ I_{2N} & 0 \end{pmatrix}$ satisfies $J_{\mathbb{R}}^2 = -I_{4N}$ and $J_{\mathbb{R}}^T = -J_{\mathbb{R}}$. The real particle-hole involution $\mathcal{C}_{\mathbb{R}} := \operatorname{diag}(\tau_x, -\tau_x) \in M_{4N}(\mathbb{R})$ obeys $\mathcal{C}_{\mathbb{R}}^2 = I_{4N}$, $\mathcal{C}_{\mathbb{R}} J_{\mathbb{R}} = -J_{\mathbb{R}} \mathcal{C}_{\mathbb{R}}$, and equivariance $\Phi_{\mathrm{KM}}(\tau_x \mathcal{R}_{\mathbb{C}}^* \tau_x) = \mathcal{C}_{\mathbb{R}} \Phi_{\mathrm{KM}}(\mathcal{R}_{\mathbb{C}}) \mathcal{C}_{\mathbb{R}}$. Consequently, $\mathcal{R} := \Phi_{\mathrm{KM}}(\mathcal{R}_{\mathbb{C}})$ satisfies:
$$\mathcal{R}^T = \mathcal{R}, \qquad \mathcal{R}^2 = \mathcal{R}, \qquad \mathcal{C}_{\mathbb{R}} \mathcal{R} \mathcal{C}_{\mathbb{R}} = I_{4N} - \mathcal{R}.$$

#### 1.1.4 Skew-Generator Cayley-Retracted Metriplectic Cooling on $\mathrm{O}(2N)/\mathrm{U}(N)$
For symmetric real matrices $\mathcal{R}^T = \mathcal{R}$, $H^T = H$, $(\nabla S)^T = \nabla S$ with $[J_{\mathbb{R}}, H] = 0$ (automatic for $H = \Phi_{\mathrm{KM}}(\mathcal{H}_{\mathbb{C}})$), the dissipative double commutator $[\mathcal{R}, [\mathcal{R}, \nabla S]]$ is *symmetric*, whereas $[\mathcal{R}, \nabla S]$ and $J_{\mathbb{R}} H$ are *skew-symmetric*. Defining the skew-symmetric generator ($\Omega_m^T = -\Omega_m$):
$$\Omega_m := \eta_H (J_{\mathbb{R}} H_m) + \eta_S [\mathcal{R}_m, \nabla S(\mathcal{R}_m)], \qquad U_m := (I - \Omega_m)(I + \Omega_m)^{-1} \in \mathrm{SO}(4N),$$
with spectral step scaling `1 / max(1, opnorm(H, 1))` (SVD-free), the Cayley-retracted Grassmannian update is:
$$\mathcal{R}_{m+1} := U_m \mathcal{R}_m U_m^{-1} = (I - \Omega_m)(I + \Omega_m)^{-1} \mathcal{R}_m (I + \Omega_m)(I - \Omega_m)^{-1}.$$
It satisfies three exact structural laws:
1. **Resolvent-Dressed First-Order Tangent Law:**
   $$(I + \Omega_m)(\mathcal{R}_{m+1} - \mathcal{R}_m)(I - \Omega_m) = -2\eta_H [J_{\mathbb{R}} H_m, \mathcal{R}_m] + 2\eta_S [\mathcal{R}_m, [\mathcal{R}_m, \nabla S]].$$
2. **Onsager Entropy Production / Energy Cooling ($\nabla S = -H_m$):**
   $$\operatorname{Tr}\big(\nabla S \cdot [\mathcal{R}_m, [\mathcal{R}_m, \nabla S]]\big) = \operatorname{Tr}\big([\mathcal{R}_m, \nabla S]^T [\mathcal{R}_m, \nabla S]\big) = \|[\mathcal{R}_m, \nabla S]\|_F^2 \ge 0.$$
3. **Exact Symmetry & Manifold Preservation:** For every symmetry $\Pi$ (parity $\hat{P}$ and $D_2$ signature) commuting with $\mathcal{R}_m, H_m, \nabla S, J_{\mathbb{R}}$, we have $[\Pi, \Omega_m] = 0 \implies [\Pi, U_m] = 0 \implies [\Pi, \mathcal{R}_{m+1}] = 0$, alongside $\mathcal{R}_{m+1}^T = \mathcal{R}_{m+1}$ and $\mathcal{R}_{m+1}^2 = \mathcal{R}_{m+1}$.

#### 1.1.5 Triaxial PES & Coupled $2 \times 2$ Dual-FAM Contour Thouless–Valatin Moments of Inertia
The $(\beta_2, \gamma)$ potential-energy surface combines the liquid-drop deformation energy, Strutinsky smoothed energy, and $\pi h_{11/2} \otimes \nu h_{11/2}^{-1}$ blocked BCS quasiparticle energies (with isospin-symmetric $G_{0,p} = G_{0,n} = 20.3\,\mathrm{MeV}$) with the microscopic intermediate-axis cranking Routhian $-\frac{1}{2}\mathcal{J}_i^{\mathrm{micro}}(\beta_2, \gamma)\omega_{\mathrm{rot}}^2$ ($\hbar\omega_{\mathrm{rot}} = 0.28\,\mathrm{MeV}$).

At the triaxial minimum $(\beta_2, \gamma)$, the Dual-FAM linear-response susceptibility in the $2 \times 2$ time-odd collective basis $\big(J_\kappa, P_\kappa = \frac{i}{\hbar\omega_0}[H_0, Q_\kappa]\big)$ ($\kappa \in \{x=i, y=s, z=l\}$) is evaluated on a Cayley-mapped circular contour $\Gamma$ of radius $r_c = 0.25\,\mathrm{MeV} < 2\Delta$ via $z_k = r_c (1 - i t_k)/(1 + i t_k)$ ($t_k = \tan(\theta_k/2)$) by solving the coupled $2 \times 2$ matrix equation:
$$\mathcal{R}_\kappa(z) = \big(I_2 - \Pi_\kappa^{(0)}(z)\, K\big)^{-1} \Pi_\kappa^{(0)}(z), \qquad K = \operatorname{diag}(k_{\mathrm{NL3}}, k_P),$$
where $k_{\mathrm{NL3}} = (m_N/m^*_{\mathrm{NL3}} - 1)/\mathcal{J}_{\mathrm{rig}}$ is the Galilean-exact NL3 $\omega$-meson spatial vector-current backflow vertex and $k_P = \frac{1}{2}\frac{4\pi}{5}\frac{\hbar\omega_0}{\sum r^2}$ is the Bohr–Mottelson quadrupole restoration vertex. Integrating $\operatorname{Re}[\mathcal{R}_\kappa(z)]_{11}$ around $\Gamma$ (including $\Delta N = \pm 2$ stretching) yields $\mathcal{J}_\kappa^{\mathrm{TV}} > 0$ with the chiral hierarchy $\mathcal{J}_i > \mathcal{J}_s, \mathcal{J}_l$.

---

### 1.2 Stage 2: Pure Real-Symmetric 2-Quasiparticle Triaxial PRM

#### 1.2.1 Valence Space & $D_2$ Projection
In the $\pi h_{11/2} \otimes \nu h_{11/2}^{-1}$ valence space ($j_p = j_n = 11/2$, $N_v = 12 \times 12 = 144$), the full rotor+2-qp basis $|I M K; \Omega_p \Omega_n\rangle$ has dimension $144(2I+1)$. Projecting onto the physical $D_2$-invariant subspace defined by:
1. $R_3(\pi) = +1 \iff K - \Omega_p - \Omega_n \in 2\mathbb{Z}$, and
2. $R_1(\pi) = (-1)^{I - j_p - j_n} \mathcal{P}_{\mathrm{flip}} = +1$ (with $\mathcal{P}_{\mathrm{flip}} |I, K; \Omega_p, \Omega_n\rangle = |I, -K; -\Omega_p, -\Omega_n\rangle$),

reduces the matrix dimension exactly by a factor of $4$ to **$36(2I+1)$**.

#### 1.2.2 Anomalous Body-Fixed Commutator & Real-Symmetric Coriolis Sign Flip
In the body-fixed principal-axis frame, total angular momentum satisfies the *anomalous* commutator opposite to the intrinsic particle commutator:
$$[\hat{I}_1, \hat{I}_2] = -i \hat{I}_3, \qquad [\hat{j}_1, \hat{j}_2] = +i \hat{j}_3,$$
so $\hat{I}_\pm^{\mathrm{BF}} |I, K\rangle = \sqrt{I(I+1) - K(K \mp 1)} |I, K \mp 1\rangle$ shifts $K$ oppositely to $\hat{j}_\pm$. Defining pure real matrices $I_{y,\mathrm{im}} = \frac{1}{2}(I_+^{\mathrm{BF}} - I_-^{\mathrm{BF}})$ ($I_{y,\mathrm{im}}^T = -I_{y,\mathrm{im}}$) and $J_{y,\mathrm{im}} = \frac{1}{2}(J_+ - J_-)$ ($J_{y,\mathrm{im}}^T = -J_{y,\mathrm{im}}$) such that $\hat{I}_2 = -i I_{y,\mathrm{im}}$ and $\hat{J}_2 = -i J_{y,\mathrm{im}}$, the Coriolis and recoil couplings satisfy:
$$-2 \hat{I}_2 \hat{J}_2 = -2(-i I_{y,\mathrm{im}})(-i J_{y,\mathrm{im}}) = +2 I_{y,\mathrm{im}} J_{y,\mathrm{im}}, \qquad -\hat{I}_2^2 = +I_{y,\mathrm{im}}^2, \qquad (I_{y,\mathrm{im}} J_{y,\mathrm{im}})^T = I_{y,\mathrm{im}} J_{y,\mathrm{im}}.$$

#### 1.2.3 Explicit BCS Quasiparticle Hamiltonian & Electromagnetic Observables
Diagonalizing the single-particle triaxial deformed Hamiltonian $h_{\mathrm{sp}}(\beta_2, \gamma)$ yields eigenvalues $\epsilon_\nu$ and eigenvectors $V_{\mathrm{sp}}$, from which Stage 1 pairing gaps $(\Delta_p, \Delta_n)$ determine the BCS quasiparticle energies and $(u_\nu, v_\nu)$ amplitudes ($\lambda_p = \epsilon_1$, $\lambda_n = \epsilon_{11}$ for $Z=59, N=75$):
$$E_\nu^{(\tau)} = \sqrt{(\epsilon_\nu - \lambda_\tau)^2 + \Delta_\tau^2}, \qquad (u_\nu^{(\tau)})^2, (v_\nu^{(\tau)})^2 = \frac{1}{2}\!\left(1 \pm \frac{\epsilon_\nu - \lambda_\tau}{E_\nu^{(\tau)}}\right).$$
Valence angular-momentum and $M1$ matrix elements carry the BCS pairing attenuation factor $(u_\mu^{(\tau)} u_\nu^{(\tau)} + v_\mu^{(\tau)} v_\nu^{(\tau)})$, while the Bohr–Mottelson quadrupole-quadrupole residual $V_{pn}^{\mathrm{res}}$ carries the time-even coherence factor $(u_\mu^{(\tau)} u_\nu^{(\tau)} - v_\mu^{(\tau)} v_\nu^{(\tau)})$ (automatically encoding the negative particle-hole sign near the top of $\nu h_{11/2}$). Every term of
$$\hat{H}_{\mathrm{PRM}} = \sum_{\kappa=1}^3 \frac{\hbar^2}{2\mathcal{J}_\kappa}(\hat{I}_\kappa - \hat{j}_{p,\kappa}^{\mathrm{BCS}} - \hat{j}_{n,\kappa}^{\mathrm{BCS}})^2 + H_{\mathrm{qp}}^{(p)} + H_{\mathrm{qp}}^{(n)} + V_{pn}^{\mathrm{res,BCS}}$$
is **pure real symmetric** (`Matrix{Float64}`, zero imaginary entries) and commutes identically with $P_{D_2}$. Electromagnetic $B(E2)$ values use the second-order volume-conserving Bohr–Mottelson intrinsic quadrupole moment:
$$Q_0 = \frac{3}{\sqrt{5\pi}} Z R_0^2 \beta_2 \left(1 + \frac{2}{7}\sqrt{\frac{5}{\pi}}\,\beta_2\right).$$

---

### 1.3 Stage 3: SVD-Free 3D AMP+GCM Across the Kato–Bruhat Horizon

#### 1.3.1 3D Tilted-Axis Cranking & Robledo Pfaffian Kernels
The 3D cranked RHB Hamiltonian $\hat{H}_{\mathrm{crank}}(\boldsymbol{\omega}, \beta_2, \gamma) = \hat{H}_{\mathrm{RHB}}(\beta_2, \gamma) - \omega_x \hat{J}_x - \omega_y \hat{J}_y - \omega_z \hat{J}_z$ is solved in the $\pi h_{11/2} \oplus \nu h_{11/2}$ Nambu–Gor'kov space ($N = 24$, $48 \times 48$ complex, $96 \times 96$ real Krein–Majorana) over $M_q = 8$ generator coordinates (6 spanning 3D chiral tilting $(\theta, \phi) + (\beta_2, \gamma)$ plus 2 near-collinear configurations shifted by $\delta = 10^{-6}\,\mathrm{rad}$ probing the Kato–Bruhat horizon). Overlaps between rotated Thouless vacua $Z_q = -(U_q^\dagger)^{-1} V_q^\dagger$ are computed via Robledo's exact Pfaffian formula and $O(n^3)$ Parlett–Reid pivoting:
$$\langle \Phi(Z_1) | \hat{R}(\alpha,\beta,\gamma) | \Phi(Z_2) \rangle = (-1)^{M(M+1)/2} \operatorname{Pf}\!\begin{pmatrix} Z_2(\alpha,\beta,\gamma) & -I_M \\ I_M & -Z_1^* \end{pmatrix}.$$
Both the scalar $K=0$ 3D-AMP kernel (`compute_robledo_3d_amp_gcm_kernels`) and the full $K$-resolved Wigner $D^I_{KK'}(\alpha,\beta,\gamma)$ AMP+GCM kernels (`compute_robledo_3d_amp_gcm_k_kernels`) are implemented. For spin-resolved ($I = 9 \dots 20$) GCM spectra, `run_stage3_amp_gcm_134pr` builds an $M_{\mathrm{gcm}} = 10$ non-orthogonal Hill–Wheeler basis strictly from 3D-TAC cranked core+valence seeds (weighted by the Robledo 3D-AMP kernel, followed by low-pass Chebyshev/subspace iteration + 3 block-Krylov steps and 2 Kato–Bruhat near-singular states $\Upsilon \sim 10^{-11}$, with zero calls to Stage 2's eigensolver).

#### 1.3.2 SVD-Free Kept-Subspace Projection & Coupled Newton–Schulz Whitening
To solve the Hill–Wheeler generalized eigenproblem $H \psi = E N \psi$ without `svd`, `svdvals`, `opnorm(..., 2)`, or `LAPACK.dgesdd`:
1. **Kept-Subspace Projector $\mathcal{P}_{\mathrm{kept}}$ (`ns_kept_projector`):** Shift and scale $S_0 := (N - \epsilon_{\mathrm{abs}} I) / (\|N\|_1 + \epsilon_{\mathrm{abs}})$ using the $L_1$ operator norm upper bound (`opnorm(Ns, 1) >= ||Ns||_2`), iterate the Newton–Schulz matrix sign recurrence $S_{k+1} = \frac{1}{2} S_k (3I - S_k^2)$ (automatically upgrading to `BigFloat` sign refinement when near-horizon eigenvalues slow convergence), form $\mathcal{P}_0 = \frac{1}{2}(I + S_\infty)$, and apply McWeeny purification $\mathcal{P} \leftarrow 3\mathcal{P}^2 - 2\mathcal{P}^3$ + `BigFloat` polish, achieving $\|\mathcal{P}_{\mathrm{kept}}^2 - \mathcal{P}_{\mathrm{kept}}\|_F \le 10^{-14}$. With $D := \mathcal{P}^2 - \mathcal{P}$, each McWeeny step obeys the exact noncommutative identity $\mathcal{P}'^2 - \mathcal{P}' = D^2 (4 D - 3I)$.
2. **Coupled Newton–Schulz Whitening on $\operatorname{im}(\mathcal{P}_{\mathrm{kept}})$ (`ns_gcm_whiten`):** Setting $N_{\mathrm{kept}} := \mathcal{P}_{\mathrm{kept}} N \mathcal{P}_{\mathrm{kept}}$ and $\alpha := 1 / \|N_{\mathrm{kept}}\|_F$, initialize *strictly inside* $\operatorname{im}(\mathcal{P}_{\mathrm{kept}})$ to prevent $(3/2)^m$ nullspace divergence:
   $$Y_0 = \sqrt{\alpha}\, \mathcal{P}_{\mathrm{kept}}, \qquad Z_0 = \sqrt{\alpha}\, N_{\mathrm{kept}},$$
   $$Y_{m+1} = \frac{1}{2} Y_m (3 \mathcal{P}_{\mathrm{kept}} - Z_m Y_m), \qquad Z_{m+1} = \frac{1}{2}(3 \mathcal{P}_{\mathrm{kept}} - Z_m Y_m) Z_m.$$
   With $X_m := Z_m Y_m$ and $E_m := \mathcal{P}_{\mathrm{kept}} - X_m$, the error satisfies the exact noncommutative contraction:
   $$\mathcal{P}_{\mathrm{kept}} - X_{m+1} = E_m^2 \left(\frac{3}{4}\mathcal{P}_{\mathrm{kept}} + \frac{1}{4} E_m\right).$$
   Extended-precision coupled Newton–Schulz polish inside $\operatorname{im}(\mathcal{P}_{\mathrm{kept}})$ ensures convergence to $\|W N W - \mathcal{P}_{\mathrm{kept}}\|_F \le 10^{-15}$ (observed max `6.40e-16`), with exact orthogonal gauge invariance under $N \mapsto U N U^T$, $W \mapsto U W U^T$.

#### 1.3.3 Multi-Slice Ozaki-II CRT GEMM & Jordan-Cluster Kato–Bruhat Drazin Regularization
- **Multi-Slice Ozaki-II CRT Contraction (`ozaki2_crt_gemm`):** Matrix products in the Newton–Schulz loop use adaptive row/column mantissa slicing (`_extract_row_slices`, `_extract_col_slices`, `max_slices=6`) combined with 15/16-modulus CRT splitting ($\mathcal{M}_{16} = (256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191)$, $\mathcal{M}_{15} = \mathcal{M}_{16}[1{:}15]$) and Garner mixed-radix reconstruction centered in $(-M_{\mathrm{tot}}/2, M_{\mathrm{tot}}/2]$ with `BigFloat` slice accumulation, preserving $\le 10^{-13}$ accuracy even across extreme mixed dynamic ranges ($10^8$ vs. $10^{-8}$).
- **Jordan-Cluster Drazin Regularization (`drazin_regularize`):** Using `opnorm(..., 1)` + Schur reordering (`schur`, `ordschur`), nilpotent Jordan-cluster detection (capturing perturbed $m \times m$ nilpotent blocks whose eigenvalues split by $O(\epsilon_{\mathrm{mach}}^{1/m})$ while leaving normal small eigenvalues untouched), explicit `abs_tol = proj.eps_abs` alignment with `ns_kept_projector`, and Sylvester block-diagonalization (`sylvester`), any matrix $A$ crossing the Kato–Bruhat horizon is split as $A = A_{\mathrm{core}} + A_{\mathrm{nilp}}$ with Drazin inverse $A^D$ satisfying:
  $$A_{\mathrm{core}} A_{\mathrm{nilp}} = 0, \qquad A_{\mathrm{nilp}} A_{\mathrm{core}} = 0, \qquad A^D A_{\mathrm{nilp}} = 0, \qquad A_{\mathrm{nilp}}^{k} \approx 0, \qquad A^{k+1} A^D = A^k.$$

---

### 1.4 Stage 4: Topological Chirality, Permutation-Invariant Majorana Stars & Berry Phase

#### 1.4.1 Majorana Spin-Coherent Polynomial & Square-Free GCD Root Extraction
For a spin-$I$ yrast state $|\Psi_I\rangle$ with reduced rotor $K$-amplitudes $\{C_K\}_{K=-I}^I$, the Majorana spin-coherent polynomial is:
$$P(z) = \sum_{K=-I}^I (-1)^K \sqrt{\binom{2I}{I - K}}\, C_K z^{I + K} = a_{2I} \prod_{m=1}^{2I} (z - z_m), \qquad z_m \in \mathbb{CP}^1.$$
Roots are extracted via balanced companion eigenvalues when well-conditioned and automatic `Complex{BigFloat}` square-free GCD deflation (`_solve_monic_roots_sqf`, `_poly_gcd_bf`) with Newton polishing when multiple/degenerate roots (such as $(z-1)^{28}$) are present. Via stereographic projection $\mathbf{n}(z) = \left(\frac{2\operatorname{Re}z}{1+|z|^2}, \frac{2\operatorname{Im}z}{1+|z|^2}, \frac{1-|z|^2}{1+|z|^2}\right) \in S^2$ ($z = \infty \mapsto (0,0,-1)$), every state maps to an unordered $2I$-star constellation $\{\mathbf{n}_1, \dots, \mathbf{n}_{2I}\} \subset S^2$ obeying $\|\mathbf{n}_m\|_2^2 = 1$ and the exact Vieta coefficient-root relations.

#### 1.4.2 Permutation-Invariant Squared Pseudoscalar Invariant $\chi_{\mathrm{Maj}}^{(2)}(I)$
Because the roots $\{z_1, \dots, z_{2I}\}$ are unordered, we evaluate the strictly $S_{2I}$-permutation-invariant squared pseudoscalar measure:
$$\chi_{\mathrm{Maj}}^{(2)}(I) := \binom{2I}{3}^{-1} \sum_{1 \le i < j < k \le 2I} \big[\mathbf{n}_i \cdot (\mathbf{n}_j \times \mathbf{n}_k)\big]^2 = \frac{1}{6\binom{2I}{3}} \sum_{i,j,k=1}^{2I} \big[\mathbf{n}_i \cdot (\mathbf{n}_j \times \mathbf{n}_k)\big]^2 \ge 0.$$
For $m = 2I \ge 3$, $\chi_{\mathrm{Maj}}^{(2)}(I) = 0$ if and only if all stars are coplanar on a great circle ($\mathbf{n}_i \cdot (\mathbf{n}_j \times \mathbf{n}_k) = 0$ for all $i, j, k$). Non-planarity $\chi_{\mathrm{Maj}}^{(2)}(I) > 0$ certifies 3D aplanar chirality.

#### 1.4.3 Fubini–Study QGT & 1044-Dimensional $^{134}\mathrm{Pr}$ Conical-Intersection Berry Phase
Over the $(\beta_2, \gamma)$ deformation-cranking manifold, the gauge-invariant Quantum Geometric Tensor is:
$$\mathcal{Q}_{\mu\nu} = \langle \partial_\mu \Psi | \big(I - |\Psi\rangle\langle\Psi|\big) | \partial_\nu \Psi \rangle, \qquad g_{\mu\nu} = \operatorname{Re}\mathcal{Q}_{\mu\nu}, \qquad \Omega_{\beta\gamma} = -2\operatorname{Im}\mathcal{Q}_{\beta\gamma}.$$
In `compute_planar_barrier_berry_loop`, the closed-loop Pancharatnam Berry phase $\gamma_{\mathrm{Berry}} = -\operatorname{Im}\ln \prod_{\ell=0}^{N_{\mathrm{loop}}-1}\langle \Psi(\lambda_\ell) | \Psi(\lambda_{\ell+1})\rangle$ ($N_{\mathrm{loop}} = 32$) is computed directly on the actual **1044-dimensional $D_2$-projected $^{134}\mathrm{Pr}$ $I = 14$ 2-qp+rotor eigenstates** $|\Psi_1(\beta_2, \gamma)\rangle$:
- **Encircling loop** around the dynamically located planar-chiral conical intersection $(\beta_2^*, \gamma^*)$ yields $\mathbb{Z}_2$ holonomy $-1$ and $\gamma_{\mathrm{Berry}} = \pi \pmod{2\pi}$ (`berry_pi_err = 4.44e-16`);
- **Contractible loop** around the triaxial minimum displaced from $(\beta_2^*, \gamma^*)$ yields $\mathbb{Z}_2$ holonomy $+1$ and $\gamma_{\mathrm{Berry}} \equiv 0 \pmod{2\pi}$.

---

### 1.5 Stage 5: 5-Graded CAR Transfer Couplings & Selection Rules

In the doubled fermion CAR algebra `QuasiparticleCAR (m ⊕ m) A` with time-reversed Kramers pairs $(i,+)$ and $(i,-)$ ($P_i^\dagger := a_{i,+}^\dagger a_{i,-}^\dagger$, $P_j := a_{j,-} a_{j,+}$), two Koszul anticommutation sign flips cancel identically for all $i, j$:
$$(a_{i,+}^\dagger a_{j,+})(a_{i,-}^\dagger a_{j,-}) = P_i^\dagger P_j.$$
This transfer chain commutes with the total fermion number operator $N_{\mathrm{tot}}$, carries twistor grade $2 + (-2) = 0$ invariant under projective inversion, and obeys the $\mathbb{Z}_2$ ChP ($D_2 \times \mathcal{P}$) chiplex selection rule verified directly in the $2^{2m} = 64$-dimensional Jordan–Wigner Fock space via $\chi = \prod_{i=1}^m (I - 2 a_{i,-}^\dagger a_{i,-})$ ($\chi^2 = I$) and the number-conserving chiplex-odd operator $T_{\mathrm{chp}} = a_{1,-}^\dagger a_{1,+} + a_{1,+}^\dagger a_{1,-}$ ($\chi T_{\mathrm{chp}} = -T_{\mathrm{chp}} \chi$).

---

## 2. Microscopic / Parameter-Free Provenance

All physical constants in the $^{134}\mathrm{Pr}$ simulation are drawn directly from published nuclear-structure parametrizations with **zero ad-hoc fitted parameters to $^{134}\mathrm{Pr}$ experimental bands**:

| Parameter / Coupling | Exact Formula / Value | Source / Provenance |
|---|---|---|
| Nucleus & HO scale | $Z = 59, N = 75, A = 134$; $\hbar\omega_0 = 41 A^{-1/3} = 8.0119\,\mathrm{MeV}$ | Standard nuclear harmonic-oscillator scaling |
| Nucleon mass & length scales | $m_N = 939.0\,\mathrm{MeV}$, $\frac{\hbar^2}{2m_N} = 20.7355\,\mathrm{MeV}\cdot\mathrm{fm}^2$, $b_0 = 2.2751\,\mathrm{fm}$, $R_0 = 1.2 A^{1/3} = 6.1422\,\mathrm{fm}$ | Standard nuclear physics constants (`PR134_MICROSCOPIC_PARAMS`) |
| Relativistic Walecka-RMF **NL3** | $m_\sigma = 508.194$, $m_\omega = 782.501$, $m_\rho = 763.0\,\mathrm{MeV}$; $g_\sigma = 10.217$, $g_\omega = 12.868$, $g_\rho = 4.474$, $g_2 = -10.431\,\mathrm{fm}^{-1}$, $g_3 = -28.885$ | Lalazissis, König, Ring, *Phys. Rev. C* 55, 540 (1997) |
| Nilsson spin-orbit ($A \sim 134$) | $\kappa_p = 0.0637, \mu_p = 0.60$; $\kappa_n = 0.0637, \mu_n = 0.42$ (coupled with $\kappa_{\mathrm{NL3},\tau}/0.80$) | Bengtsson & Ragnarsson, *Nucl. Phys. A* 436, 14 (1985) + NL3 Dirac fields |
| Isospin-symmetric pairing strengths | $G_p = G_{0,p}/A$, $G_n = G_{0,n}/A$ with $G_{0,p} = G_{0,n} = 20.3\,\mathrm{MeV}$, $\pm 1.35\,\hbar\omega_0$ window | Rare-earth / $A \sim 130$ isospin-symmetric systematics |
| PRM Nilsson deformed coupling | $\kappa_\tau = \pm \frac{\sqrt{5/(4\pi)}(N_{\mathrm{osc}} + 3/2)}{2\,j_\tau(j_\tau+1)} \hbar\omega_0 \beta_2$ ($N_{\mathrm{osc}} = 5$, $\kappa_p = +0.09189\,\mathrm{MeV}$, $\kappa_n = -0.09189\,\mathrm{MeV}$) | Microscopic Bohr–Mottelson $h_{11/2}$ Nilsson potential |
| Residual $p$-$n$ quadrupole coupling | $\chi_{pn} = \frac{240}{A^{5/3} b_0^4} = 0.002553\,\mathrm{MeV}\cdot\mathrm{fm}^{-4}$ with BCS $(u_\mu u_\nu - v_\mu v_\nu)$ factors | Bohr–Mottelson self-consistent $QQ$ coupling |
| Electromagnetic moments & $g$-factors | $g_R = Z/A = 59/134 = 0.44030$, $g_s^{(p)} = 0.6 \times 5.586$, $g_s^{(n)} = 0.6 \times (-3.826)$, $g_\ell^{(p)}=1, g_\ell^{(n)}=0$, $Q_0 = \frac{3}{\sqrt{5\pi}} Z R_0^2 \beta_2 (1 + \frac{2}{7}\sqrt{\frac{5}{\pi}}\beta_2) = 3.6108\,e\mathrm{b}$ | Quenched free nucleon $g$-factors ($0.6\,g_s^{\mathrm{free}}$) & 2nd-order Bohr–Mottelson $Q_0$ |

With the strictly isospin-symmetric pairing strength $G_{0,p} = G_{0,n} = 20.3\,\mathrm{MeV}$, the blocked BCS solution naturally yields $\Delta_p = 0.9358\,\mathrm{MeV} < \Delta_n = 1.1092\,\mathrm{MeV}$ due to the neutron-rich ($N=75 > Z=59$) single-particle level density at the Fermi surface.

---

## 3. Bijective Certification Mapping Table

Every stage of the mathematical blueprint corresponds bijectively to kernel-checked Lean 4 declarations (in `lean/InfoGeometry/{Nuclear,Canonical}/`) and executable Julia modules and assertions (in `scripts/pr134_chirality/`).

| Stage & Mathematical Object | Lean 4 Module, Namespace & Exact Theorems | Axiom Footprint Status | Julia Module & Function | Automated Check & Observed Residual |
|---|---|---|---|---|
| **Stage 1A:** Complex Nambu density $\mathcal{R}_{\mathbb{C}}$ & Krein–Majorana embedding $\Phi_{\mathrm{KM}}$ ($\mathcal{R}^2 = \mathcal{R}, \mathcal{R}^T = \mathcal{R}, \mathcal{C}_{\mathbb{R}}\mathcal{R}\mathcal{C}_{\mathbb{R}} = I - \mathcal{R}$) | `lean/InfoGeometry/Nuclear/RelativisticNambuPeirceKreinRHB.lean`<br>`InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB`<br>• `nambu_density_ph_sym_and_idem`<br>• `kreinMajoranaEmbed_mul`, `kreinMajoranaEmbed_conjTranspose`, `kreinMajoranaEmbed_phConjNambu` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `krein_real_tensor_bridge.jl` (`KreinRealTensorBridge`): `krein_pack`, `krein_unpack`, `hfb_density_complex`, `krein_ph_involution_real`, `verify_krein_residuals` | `test_pr134_chirality.jl` Stage 1A + Stage 1D:<br>`idem = 1.37e-13`, `sym = 1.30e-13`, `ph = 2.00e-13` |
| **Stage 1B:** Skew-generator Cayley metriplectic cooling ($\Omega^T = -\Omega$, $U \in \mathrm{SO}(4N)$, $[\Pi, \mathcal{R}'] = 0$, $\operatorname{Tr}(\nabla S [\mathcal{R}, [\mathcal{R}, \nabla S]]) \ge 0$) | `lean/InfoGeometry/Nuclear/SymmetryAdaptedCayleyMetriplectic.lean`<br>`InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic`<br>• `cayleyGenerator_skew`<br>• `cayley_update_preserves_symmetry`<br>• `double_commutator_entropy_nonneg`<br>• `cayley_update_first_order_tangent_identity` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `ge64_hfb_grassmann.jl` (`cayley_orthogonal`, `cayley_retract`); `ge64_metriplectic_hfb.jl` (`metriplectic_skew_generator`, `metriplectic_cayley_step`, `cool_hfb_density`) | `test_pr134_chirality.jl` Stage 1B–1D:<br>`orth = 2.62e-15`, `sym = 1.30e-13`, `dE_cool = 3.0949` |
| **Stage 1C:** Dual-FAM Cayley contour resolvent & positive Thouless–Valatin inertia ($\mathcal{J}_\kappa > 0$, $\mathcal{J}_i > \mathcal{J}_s, \mathcal{J}_l$) | `lean/InfoGeometry/Nuclear/DualFAMContourCayleyBridge.lean`<br>`InfoGeometry.Nuclear.DualFAMContourCayleyBridge`<br>• `cayley_contour_resolvent_identity`<br>• `dual_fam_inertia_real_symm`<br>• `thouless_valatin_nonneg`<br>• `thouless_valatin_pos` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `dirac_walecka_selfconsistent_rhb.jl` (`DiracWaleckaSelfConsistentRHB`): `solve_nl3_radial_fields`, `build_parity_sector`, `_diagonalize_nl3_coupled_sector`, `compute_dual_fam_tvi`, `run_stage1_pr134` | `test_pr134_chirality.jl` Stage 1D:<br>$\beta_2 = 0.2000, \gamma = 27.50^\circ$, $\Delta_p = 0.9358, \Delta_n = 1.1092\,\mathrm{MeV}$, $\mathcal{J} = (6.404, 25.024, 4.203)\,\hbar^2/\mathrm{MeV}$ |
| **Stage 2:** Anomalous body-fixed commutator $[\hat{I}_1, \hat{I}_2] = -i\hat{I}_3$, real-symmetric Coriolis flip $+2 I_{y,\mathrm{im}} J_{y,\mathrm{im}}$, $D_2$ commutation ($36(2I+1)$) | `lean/InfoGeometry/Nuclear/TriaxialParticleRotorModel.lean`<br>`InfoGeometry.Nuclear.TriaxialParticleRotorModel`<br>• `coriolis_real_symmetric_sign_flip`<br>• `anomalous_body_commutator_opposite_shift`<br>• `prmHamiltonianMat_transpose`<br>• `prm_d2_projector_commutes`<br>• `prm_chiral_doublet_splitting` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `solve_triaxial_prm_2p.jl` (`TriaxialPRM2P`): `rotor_operators`, `single_j_operators`, `build_d2_projector`, `solve_triaxial_prm_134pr` | `test_pr134_chirality.jl` Stage 2:<br>`max_imag = 0.0`, `max_d2_err = 1.38e-12`, $\Delta E(13\text{--}16) \in [27.53, 84.90]\,\mathrm{keV}$ |
| **Stage 3A:** SVD-free Hill–Wheeler whitening ($\|W N W - \mathcal{P}_{\mathrm{kept}}\|_F \le 10^{-15}$), McWeeny purification, Ozaki-II CRT gauge invariance | `lean/InfoGeometry/Nuclear/DiracNumerovGcmWhitening.lean`<br>`InfoGeometry.Nuclear.DiracNumerovGcmWhitening`<br>• `svd_crt_whitening_gauge_invariance`<br>• `newton_schulz_error_contraction`<br>• `newton_schulz_whitening_bound_1e_neg15`<br>• `mcweeny_projector_purification` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `gb10_gcm_whitening_invsqrt_ozaki2.jl` (`ns_kept_projector`, `ns_gcm_whiten`, `solve_3d_tac_hfb`, `compute_robledo_3d_amp_gcm_kernels`, `compute_robledo_3d_amp_gcm_k_kernels`, `run_stage3_amp_gcm_134pr`); `ge64_hfb_grassmann.jl` (`parlett_reid_pfaffian`, `robledo_thouless_overlap`) | `test_pr134_chirality.jl` Stage 3 (incl. AST SVD/opnorm-2 audit):<br>`robledo_wh = 9.51e-17`, `max ||WNW - P_kept||_F = 6.40e-16` |
| **Stage 3B:** Multi-slice Ozaki-II 15/16-modulus Garner CRT & Jordan-cluster Kato–Bruhat Drazin splitting ($A_{\mathrm{core}} A_{\mathrm{nilp}} = 0$, $A^D A_{\mathrm{nilp}} = 0$) | `lean/InfoGeometry/Canonical/MoorePenroseDrazin.lean`<br>`InfoGeometry.Canonical.MoorePenroseDrazin`<br>• `drazinCore_mul_drazinNilp_eq_zero`<br>• `drazinNilp_mul_drazinCore_eq_zero`<br>• `drazinCore_add_drazinNilp`<br>• `drazinNilp_pow_succ_eq_zero`<br>• `drazinInverse_mul_drazinNilp_eq_zero`<br>(plus `OzakiIICRTExactness`) | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `ozaki2_drazin_pinv.jl` (`Ozaki2DrazinPinv`): `garner_reconstruct`, `ozaki2_crt_gemm`, `ozaki2_crt_gemm_complex`, `drazin_regularize` | `test_pr134_chirality.jl` Stage 3:<br>Multi-slice CRT rel err $\le 10^{-13}$, `max Drazin err = 1.45e-14` (incl. perturbed index-3 Jordan block) |
| **Stage 4:** Vieta Majorana roots, stereographic unit norm, $S_{2I}$-invariant $\chi_{\mathrm{Maj}}^{(2)}$, coplanar $\iff 0$, Berry phase $\gamma_{\mathrm{Berry}} = \pi$ | `lean/InfoGeometry/Canonical/MajoranaSpinCoherentVietaBridge.lean`<br>`InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge`<br>• `majorana_vieta_coeff_root_identity`<br>• `stereographic_unit_norm`<br>• `majorana_squared_chiral_invariant_perm_invariant`<br>• `majorana_chiral_invariant_zero_iff_coplanar`<br>• `berry_phase_barrier_pi` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `MajoranaQGTDiagnostics.jl` (`MajoranaQGTDiagnostics`): `majorana_stars_from_state`, `chi_maj_squared`, `compute_qgt_and_berry_curvature`, `pancharatnam_loop_berry_phase`, `compute_planar_barrier_berry_loop`, `run_stage4_diagnostics` | `test_pr134_chirality.jl` Stage 4:<br>`min chi_Maj2(13..16) = 0.2291`, `coplanar = 1.08e-30`, `perm_err = 2.08e-15`, `Vieta = 5.41e-12`, `|gamma - pi| = 4.44e-16` |
| **Stage 5:** 5-graded CAR single-vs-pair transfer chain, number/grade conservation, ChP $M1/E2$ selection & staggering | `lean/InfoGeometry/Nuclear/FiveGradedTransferObservables.lean`<br>`InfoGeometry.Nuclear.FiveGradedTransferObservables`<br>• `single_transfer_chain_eq_pair_transfer`<br>• `transfer_grade_zero_conservation`<br>• `chiral_bm1_be2_staggering_selection` | Built `.olean` + `Pr134ChiralityAxiomAudit.olean` present; zero `sorry`/`admit`/`axiom`/`native_decide`; audit target `{propext, Classical.choice, Quot.sound}` | `core_cluster_patch_ensdf_gb10.jl` (`CoreClusterPatchENSDFGB10`): `build_jordan_wigner_car`, `verify_five_graded_transfer_identity`, `compare_with_ensdf_benchmarks`, `run_stage5_certification` | `test_pr134_chirality.jl` Stage 5:<br>`CAR anticomm = 0.00e+00`, `chain err = 0.00e+00`, `number comm = 0.00e+00`, `chp_same = 0.00e+00` |

*Audit note:* All 8 Lean 4 modules plus `Pr134ChiralityAxiomAudit.lean` are wired into `lean/InfoGeometry/All.lean`, have built `.olean` artifacts in `.lake/build/lib/lean/InfoGeometry/`, and passed source scans with zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` keywords.

---

## 4. Quantitative $^{134}\mathrm{Pr}$ Physics & Benchmark Validation Summary

All numerical results below are extracted directly from the freshly generated E2E run artifacts `artifacts/pr134_chirality/pr134_full_analysis_report.txt` and `artifacts/pr134_chirality/pr134_full_analysis_summary.json` (generated `2026-12-19 17:04:20`, total E2E wall-clock runtime: `55.081 s`).

### 4.1 Stage 1 Microscopic Core & Coupled Dual-FAM Summary
- **NL3 nuclear-matter saturation & radial fields:** $m^*/m_N = 0.5956$, scalar potential $S(0) = -381.17\,\mathrm{MeV}$, vector potential $V_\omega(0) = 316.52\,\mathrm{MeV}$.
- **Triaxial PES minimum:** $\beta_2 = 0.2000$, $\gamma = 27.50^\circ$, $E_{\min} = 0.3581\,\mathrm{MeV}$ (within the target triaxial chiral window $\beta_2 \in [0.18, 0.22]$, $\gamma \in [25^\circ, 30^\circ]$).
- **Self-consistent blocked BCS pairing gaps ($G_{0,p} = G_{0,n} = 20.3\,\mathrm{MeV}$):** $\Delta_p = 0.9358\,\mathrm{MeV}$, $\Delta_n = 1.1092\,\mathrm{MeV}$ ($\Delta_p < \Delta_n$ matching $\sim 0.95 / 1.10\,\mathrm{MeV}$).
- **Coupled $2 \times 2$ Dual-FAM contour Thouless–Valatin moments of inertia:**
  $$\mathcal{J}_s = 6.404\,\hbar^2/\mathrm{MeV}, \qquad \mathcal{J}_i = 25.024\,\hbar^2/\mathrm{MeV}, \qquad \mathcal{J}_l = 4.203\,\hbar^2/\mathrm{MeV},$$
  satisfying the chiral rigid-triaxial/irrotational hierarchy $\mathcal{J}_i > \mathcal{J}_s, \mathcal{J}_l$.
- **Metriplectic Cayley cooling residuals:** idempotency `1.37e-13`, symmetry preservation `1.30e-13`, particle-hole duality `2.00e-13`, orthogonality `2.62e-15`, energy drop $\Delta E_{\mathrm{cool}} = 3.0949$.

### 4.2 Stage 2–4 Spin-Resolved Observables ($I = 9^+ \dots 20^+$) vs. ENSDF, Starosta (*PRL* 2001) & Tonev (*PRL* 2006)

| $I^\pi$ | $\Delta E_{\mathrm{PRM}}$ (keV) | $\Delta E_{\mathrm{GCM}}$ (keV) | $\Delta E_{\mathrm{EXP}}$ (keV) | $\frac{B(M1)}{B(E2)}_{\mathrm{PRM},1}$ | $\frac{B(M1)}{B(E2)}_{\mathrm{PRM},2}$ | $\frac{B(M1)}{B(E2)}_{\mathrm{GCM},1}$ | $\frac{B(M1)}{B(E2)}_{\mathrm{EXP},1}$ | $\frac{B(E2)_1}{B(E2)_2}_{\mathrm{PRM}}$ | $\frac{B(E2)_1}{B(E2)_2}_{\mathrm{GCM}}$ | $\chi_{\mathrm{Maj}}^{(2)}(I)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $9^+$  | 549.80 | 547.78 | ---    | 14.46 | 22.64 | 16.80 | ---  | 1.550 | 1.540 | 0.2365 |
| $10^+$ | 440.38 | 433.77 | ---    | 13.00 | 20.29 | 15.01 | ---  | 1.523 | 1.492 | 0.2468 |
| $11^+$ | 318.93 | 297.86 | 337.2  | 11.96 | 18.49 | 13.79 | 6.57 | 1.497 | 1.401 | 0.2501 |
| $12^+$ | 194.69 | 162.02 | 314.0  | 11.61 | 16.93 | 13.56 | ---  | 1.406 | 1.234 | 0.2494 |
| **$13^+$** | **84.90** | **51.69** | **221.1** | 13.13 | 16.62 | 15.48 | 4.62 | **1.199** | **1.016** | **0.2490** |
| **$14^+$** | **27.53** | **12.74** | **162.7** | 24.32 | 24.94 | 56.29 | 3.63 | **0.955** | **0.828** | **0.2450** |
| **$15^+$** | **37.41** | **33.03** | **36.5**  | 21.13 | 19.47 | 27.38 | 2.72 | **0.904** | **0.927** | **0.2381** |
| **$16^+$** | **73.12** | **72.32** | **-44.6** | 16.51 | 14.66 | 17.22 | 2.01 | **0.921** | **0.945** | **0.2291** |
| $17^+$ | 49.91  | 50.00  | -118.8 |  9.35 |  8.80 | 10.33 | 2.42 | 0.948 | 0.952 | 0.2212 |
| $18^+$ | 131.53 | 133.02 | -173.6 | 10.82 |  9.64 | 12.31 | 1.69 | 0.979 | 0.987 | 0.2125 |
| $19^+$ | 87.34  | 87.96  | ---    | 12.68 | 11.61 | 14.06 | 3.55 | 0.930 | 0.942 | 0.2042 |
| $20^+$ | 195.24 | 199.83 | -127.1 |  5.32 |  4.60 |  6.15 | 2.94 | 0.986 | 1.003 | 0.1918 |

*Units:* $B(M1)/B(E2)$ in $\mu_N^2 / (e^2\mathrm{b}^2)$. ENSDF experimental $B(M1)/B(E2)$ values are extracted in the pure-$M1$ ($\delta \approx 0$) limit via $0.697\, E_\gamma(E2)^5 / E_\gamma(M1)^3 \cdot (I_\gamma(M1)/I_\gamma(E2))$ from NNDC Adopted Gammas (*Nucl. Data Sheets* 103, 1 (2004)).

### 4.3 Physics Discussion Against Literature Benchmarks
1. **Petrache et al. (*NPA* 597, 106, 1996) & Frauendorf–Meng (*NPA* 617, 131, 1997):**
   The parameter-free Stage 1 $\to$ Stage 2/3 pipeline predicts the $\pi h_{11/2} \otimes \nu h_{11/2}^{-1}$ yrast–yrare doublet convergence into the chiral window $I = 13^+\text{--}16^+$, with $\Delta E_{\mathrm{PRM}}(I) \in [27.53, 84.90]\,\mathrm{keV}$ (minimum $27.53\,\mathrm{keV}$ at $14^+$, $37.41\,\mathrm{keV}$ at $15^+$) and genuine 3D-TAC GCM $\Delta E_{\mathrm{GCM}}(I) \in [12.74, 72.32]\,\mathrm{keV}$ (minimum $12.74\,\mathrm{keV}$ at $14^+$, $33.03\,\mathrm{keV}$ at $15^+$) — closely matching the experimental $36.5\,\mathrm{keV}$ near-degeneracy at $I = 15^+$. Throughout the chiral window, the Majorana invariant remains strongly aplanar ($\chi_{\mathrm{Maj}}^{(2)}(13\dots 16) \in [0.2291, 0.2490]$).
2. **Starosta et al. (*PRL* 86, 971, 2001) & ENSDF $^{134}\mathrm{Pr}$:**
   Experimentally, the two bands cross between $15^+$ ($\Delta E_{\mathrm{exp}} = +36.5\,\mathrm{keV}$) and $16^+$ ($\Delta E_{\mathrm{exp}} = -44.6\,\mathrm{keV}$). Because Band 1 and Band 2 in an adiabatic eigenbasis are ordered by $E_1(I) \le E_2(I)$, $\Delta E_{\mathrm{PRM/GCM}}$ remains non-negative and reaches its minimum near $14^+\text{--}15^+$ ($33\text{--}37\,\mathrm{keV}$ at $15^+$ vs. $36.5\,\mathrm{keV}$ experimental). With strictly parameter-free BCS-attenuated $M1$ operators and $0.6\,g_s^{\mathrm{free}}$ / second-order $Q_0 = 3.6108\,e\mathrm{b}$, both PRM and GCM reproduce nearly identical $B(M1)/B(E2)$ slopes in Bands 1 and 2 across the chiral window, while overpredicting the absolute $B(M1)/B(E2)$ magnitude relative to the pure-$M1$ ENSDF estimate ($13\text{--}24$ in PRM and $15\text{--}56$ in 3D-TAC GCM vs. $2.01\text{--}4.62\,\mu_N^2/e^2\mathrm{b}^2$ in ENSDF; the sharper $56.29$ spike in GCM at $14^+$ reflects enhanced $M1$ mixing across the $12.74\,\mathrm{keV}$ near-degeneracy).
3. **Tonev et al. (*PRL* 96, 052501, 2006) — Odd-Even Staggering & Band 1 vs. Band 2 $B(E2)$ Comparison:**
   - **Odd-even spin staggering:** Both $S_1(I) = [E_1(I) - E_1(I-1)]/(2I)$ and $B(M1)/B(E2)$ exhibit alternating odd-even staggering above the chiral regime ($I = 17^+\text{--}20^+$: `bm1_be2_staggering_alternates = true`), reflecting decoupling/realignment beyond the aplanar chiral window.
   - **Band 1 vs. Band 2 $B(E2)$ ratio:** Across $I = 13^+\text{--}16^+$, the computed intraband ratio transitions smoothly across unity from $1.199$ ($13^+$) and $0.955$ ($14^+$) to $0.904$ ($15^+$) and $0.921$ ($16^+$) in PRM (and $1.016 \to 0.828 \to 0.927 \to 0.945$ in GCM), with chiral-window means $B(E2)_1 / B(E2)_2 = 0.995$ (PRM) and $0.929$ (GCM). Tonev et al. (*PRL* 96, 052501) famously measured $B(E2)_1 / B(E2)_2 \approx 2$ at $14^+$–$15^+$ and attributed the discrepancy from the static-chirality $\approx 1$ prediction to triaxial shape fluctuations/chiral vibration. Our fixed-$(\beta_2,\gamma)$ PRM reproduces the static-chirality $\approx 1$ benchmark cleanly, while Stage 3 provides the SVD-free Hill–Wheeler GCM engine for dynamic shape-mixing extensions.
4. **Stage 3 & Stage 4 Numerical Accuracy Summary:**
   - Stage 3 SVD-free whitening: Robledo 3D kernel `9.51e-17` (rank `1/8`, `7` Kato–Bruhat singular modes filtered), spin-resolved `max ||W N W - P_kept||_F = 6.40e-16 <= 1e-15`, `max Drazin err = 1.45e-14`.
   - Stage 4 Majorana + Berry phase: $\chi_{\mathrm{Maj}}^{(2)}(13\dots 16) \ge 0.2291$, tilted great-circle coplanar benchmark $\chi_{\mathrm{Maj}}^{(2)} = 1.08 \times 10^{-30}$, $S_{2I}$ permutation invariance error `2.08e-15`, Vieta polynomial error `5.41e-12`, QGT metric $g = \begin{pmatrix} 0.1210 & 0.0684 \\ 0.0684 & 0.5922 \end{pmatrix}$, Berry curvature $\Omega_{\beta\gamma} = 0.35721$, 32-step $^{134}\mathrm{Pr}$ $I=14$ conical-intersection encircling loop $\gamma_{\mathrm{Berry}} = 3.141593\,\mathrm{rad}$ ($|\gamma_{\mathrm{Berry}} - \pi| = 4.44 \times 10^{-16}$), and contractible loop $\gamma_{\mathrm{Berry}} \equiv 0 \pmod{2\pi}$.

---

## 5. Reproducibility, CPC Artifact Instructions & Scope Boundaries

### 5.1 Hardware & Software Environment
- **CPU / Memory:** 20 ARM Cortex-X925 cores (`aarch64`), 121 GiB RAM.
- **GPU (Detected):** NVIDIA GB10 (compute capability `12.1`, driver `580.178.04`); the self-contained `scripts/pr134_chirality/` pipeline executes deterministically on CPU with `BLAS.set_num_threads(1)` and optional `Main.CUDA` dispatch in `ozaki2_crt_gemm` when `use_cuda=true`.
- **Lean 4:** `leanprover/lean4:v4.34.1`, Mathlib pin `v4.34.1`.
- **Julia:** `1.10.5` with `scripts/pr134_chirality/Project.toml` (Julia standard libraries only: `Dates`, `LinearAlgebra`, `Printf`, `Random`, `SparseArrays`, `Statistics`, `Test`).

### 5.2 Exact Verification & Execution Commands
Run from the repository root `/home/goutev/repos/info-geometry-lean`:

```bash
# 1. Serialized Lean 4 file elaboration & Lake build verification
for f in \
  lean/InfoGeometry/Nuclear/SymmetryAdaptedCayleyMetriplectic.lean \
  lean/InfoGeometry/Nuclear/DualFAMContourCayleyBridge.lean \
  lean/InfoGeometry/Nuclear/RelativisticNambuPeirceKreinRHB.lean \
  lean/InfoGeometry/Canonical/MoorePenroseDrazin.lean \
  lean/InfoGeometry/Nuclear/TriaxialParticleRotorModel.lean \
  lean/InfoGeometry/Nuclear/DiracNumerovGcmWhitening.lean \
  lean/InfoGeometry/Canonical/MajoranaSpinCoherentVietaBridge.lean \
  lean/InfoGeometry/Nuclear/FiveGradedTransferObservables.lean \
  lean/InfoGeometry/Nuclear/Pr134ChiralityAxiomAudit.lean; do
  python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$f"
done

python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail \
  InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic \
  InfoGeometry.Nuclear.DualFAMContourCayleyBridge \
  InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB \
  InfoGeometry.Canonical.MoorePenroseDrazin \
  InfoGeometry.Nuclear.TriaxialParticleRotorModel \
  InfoGeometry.Nuclear.DiracNumerovGcmWhitening \
  InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge \
  InfoGeometry.Nuclear.FiveGradedTransferObservables \
  InfoGeometry.Nuclear.Pr134ChiralityAxiomAudit

# 2. Julia test suite & end-to-end 134Pr pipeline
julia --project=scripts/pr134_chirality scripts/pr134_chirality/test_pr134_chirality.jl
julia --project=scripts/pr134_chirality scripts/pr134_chirality/run_pr134_end_to_end.jl
```

### 5.3 Scope Boundaries (Formal vs. Numerical)
- **What is formally proved in Lean 4:** All algebraic, symmetry-preservation, noncommutative error-contraction, Drazin core–nilpotent orthogonality, Vieta/Majorana permutation-invariance and coplanarity, $\mathbb{Z}_2$-paired Pancharatnam Berry phase $\pi$, and CAR transfer-chain identities hold at their exact declared types for arbitrary finite-dimensional matrices/rings/inner-product spaces, independent of floating-point rounding.
- **What is numerically simulated in Julia:**
  - Stage 1 uses a $D_2$/parity-blocked $N_{\mathrm{sh}} = 12$ deformed HO + radial NL3 RMF (`_diagonalize_nl3_coupled_sector`) + blocked BCS solver ($G_{0,p}=G_{0,n}=20.3\,\mathrm{MeV}$) for the $(\beta_2, \gamma)$ PES and coupled $2 \times 2$ Dual-FAM inertia, with explicit Krein–Majorana Cayley cooling verified on the active valence block ($N = 36$, $4N = 144$).
  - Stage 2 solves the full $D_2$-projected $36(2I+1)$ real-symmetric $\pi h_{11/2} \otimes \nu h_{11/2}^{-1}$ BCS-attenuated PRM across $I = 6 \dots 22$.
  - Stage 3 computes the 3D Euler-angle Robledo Pfaffian kernel over $M_q = 8$ 3D-TAC states in the $N = 24$ ($96 \times 96$ Krein–Majorana) valence space (plus provides `compute_robledo_3d_amp_gcm_k_kernels` for $K$-resolved Wigner projections) and performs spin-resolved ($I = 9 \dots 20$) SVD-free Newton–Schulz + multi-slice Ozaki-II + Jordan-cluster Drazin GCM diagonalization over an $M_{\mathrm{gcm}} = 10$ non-orthogonal basis generated strictly from 3D-TAC cranked seeds + block-Krylov vectors (distinct from Stage 2 PRM).
  - Stage 4 extracts Majorana stars from the dominant spin-projected $K$-eigenmode (with square-free GCD root deflation for degenerate roots), evaluates the QGT Berry curvature in the 2-qp 3D-TAC manifold, and computes the 32-step closed-loop Pancharatnam Berry phase directly on the 1044-dimensional $^{134}\mathrm{Pr}$ $I = 14$ eigenstates (both encircling $\gamma_{\mathrm{Berry}} = \pi$ and contractible $\gamma_{\mathrm{Berry}} = 0$).
  - Stage 5 checks the exact Jordan–Wigner CAR identities and Fock-space $\chi / T_{\mathrm{chp}}$ selection rules on $2m = 6$ modes ($2^6 = 64$ Fock dimension) and compares all computed observables against ENSDF, Starosta *PRL* 2001, and Tonev *PRL* 2006.
