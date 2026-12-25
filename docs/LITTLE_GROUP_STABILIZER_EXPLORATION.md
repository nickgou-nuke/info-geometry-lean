# Little-Group & Stabilizer Selection Across Spacetime, Internal Symmetries, `ge64-model` Nuclear Regimes, and CCWZ Invariants

- **Repository (`info-geometry-lean`)**: `/home/goutev/repos/info-geometry-lean`
- **Reference Numerical Codebase (`ge64-model`)**: `/home/goutev/ge64-model`
- **Primary Lean 4 Owner Modules Documented**:
  - `lean/InfoGeometry/Nuclear/LittleGroupWignerInternalBridge.lean` (**R1**)
  - `lean/InfoGeometry/Nuclear/LittleGroupNuclearRegimesCCWZ.lean` (**R2 & R3**)
- **Purpose**: Source-grounded exploratory map showing how choosing a little group / stabilizer subgroup $H \subset G$ selects active field multiplets, gauge/Goldstone zero-mode sectors ($G/H \to Q_{\mathrm{rad}}$), and block-diagonal solver structure across spacetime/internal symmetries (R1), `ge64-model` nuclear RHB/QRPA regimes (R2), and Callan–Coleman–Wess–Zumino (CCWZ) invariants vs. free `NL3+TMR` scalar parameters (R3).

---

## 1. Unifying Principle: How $H \subset G$ Governs Active Sectors, $G/H$ Zero Modes, and Block Structure

Across relativistic field theory, internal gauge unification, and self-consistent nuclear mean-field / QRPA dynamics, specifying a state or background configuration selects an **unbroken stabilizer subgroup** $H \subset G$ and a **broken quotient** $G/H$. That single choice partitions the model into three coupled structural layers:

1. **Active Field & Multiplet Content (Linear Action of $H$)**:
   - Unbroken generators in $\mathfrak{h} = \operatorname{Lie}(H)$ act linearly on the representation space and commute with the invariant Hamiltonian/Casimir operators, decomposing the carrier into $H$-irreducible multiplets with sharp quantum numbers.
   - *R1*: Massive $K_p = \mathrm{SU}(2)$ selects spin-$0$, spin-$\frac{1}{2}$, and spin-$1$ massive multiplets; massless $K_p = \mathrm{E}(2)$ selects helicity $\pm \frac{1}{2}$ / transverse polarizations; internal $H_{\mathrm{int}} = \mathrm{S}(\mathrm{U}(3)_c \times \mathrm{U}(2)_L)$ splits $\mathbf{16}_+ \subset \Delta_{5,5}$ into the $6$ Standard Model Weyl multiplets.
   - *R2*: Surviving mean-field stabilizer $H_{\mathrm{MF}}$ and Souriau thermal stabilizer $H_{\boldsymbol{\beta}}$ select which parity, signature ($R_z$), time-reversal ($T$), and pairing/rotational symmetries remain exact on the single-quasiparticle space.

2. **Broken Zero-Mode / Gauge / Goldstone Channels ($G / H \to Q_{\mathrm{rad}}$)**:
   - Generators in $\mathfrak{g} / \mathfrak{h}$ fail to stabilize the reference vector/mean field. Rather than disappearing, they become either gauge-redundancy shifts or zero-frequency Jordan blocks in the linear-response radical:
     - *R1 (Massless $\mathrm{E}(2)$)*: The abelian translation ideal $\mathbb{R}^2 \subset \mathfrak{e}(2)$ shifts transverse polarizations by longitudinal pure-gauge multiples of $p_{\mathrm{null}}$ (`e2_4_gauge_shift_action`), while in $\mathfrak{g}_{2(2)}$'s parabolic $\mathfrak{p}_1$ the central translations $T \in Z(\mathfrak{n}_5)$ act on $\operatorname{Im}(\mathbb{O}')$ as rank-2 square-zero index-2 Drazin nilpotents ($T^2 = 0$, $T^D = 0$).
     - *R2 (Nuclear RHB/QRPA)*: Every broken continuous generator of $E(3) \times \mathrm{U}(1)_p \times \mathrm{U}(1)_n$ ($\dim = 8$) moves out of $G / H_{\mathrm{MF}}$ into the index-2 Drazin radical $Q_{\mathrm{rad}} = I - M M^D$ with exact generator conservation `dim_H_cont cfg + dim_Qrad_modes cfg = 8` (`broken_generator_conservation`). On $\operatorname{im}(Q_{\mathrm{rad}})$, symplectic pairing extracts the inverse collective inertia or pairing susceptibility ($M_{\mathrm{CM}}^{-1}, \chi_n^{-1}, \chi_p^{-1}, \mathcal{I}_x^{-1}, \mathcal{I}_y^{-1}, \mathcal{I}_z^{-1}$).

3. **Block-Diagonal Solver Structure vs. Free $H$-Invariant Numbers (R2 & R3)**:
   - *R2*: Commutation with $H_{\boldsymbol{\beta}}$ enforces block-diagonal matrix structure—e.g., $R_z \in H_{\boldsymbol{\beta}} \iff \Omega_x = \Omega_y = 0$ forces $j_x = j_y = 0$, $V_x = V_y = 0$, and `[H_crank4, R_zMat4] = 0`, decoupling the $+i$ and $-i$ signature blocks (`P_sigPlus4 * H_crank4 * P_sigMinus4 = 0`). Breaking $R_z$ activates $(V_x, V_y, V_z)$ and couples the full $4 \times 4$ Nambu–Krein matrix.
   - *R3*: Symmetry selection determines the *allowed representations, zero-mode channels, block structure, and CCWZ invariant monomials*, while leaving the numerical values of $H$-invariant scalar parameters ($M_N, m_\sigma, m_\omega, m_\rho, g_\sigma, g_\omega, g_\rho, G_{\mathrm{pair}}, g_2, g_3, a_{\mathrm{TMR}}$) completely unconstrained.

---

## 2. R1 Map: Spacetime Wigner & Internal Stabilizers

### 2.1 Spacetime Wigner Little Groups ($K_p \subset \mathrm{SO}^+(1,3)$) and $\mathfrak{g}_{2(2)}$ Parabolic $\mathfrak{p}_1$

| Orbit / Stabilizer $H \subset G$ | Selected Representation / Field Content | Broken / Null Ideal Action | Exact Lean Declarations (`LittleGroupWignerInternalBridge.lean`) | Upstream `InfoGeometry` Owners | `ge64-model` Julia Counterparts |
|---|---|---|---|---|---|
| **Massive $\mathrm{SU}(2)$**, $P^2 = m^2 > 0$, spin $0$ ($\sigma$ meson) | 1D trivial rep: $S_i = 0$, $C_2 = 0$, $\dim = 1$ | None (compact stabilizer) | `spin0S`, `spin0Casimir`, `spin0_comm`, `spin0_casimir_eq`, `wignerSpinSectorOf .sigmaSpin0` | `WignerSouriauContractionBridge` (`wignerCharacterSum`, `wigner_character_zero`) | `SphericalNL3RHB.jl` (`msig`, `gsig` scalar $\sigma$ channel) |
| **Massive $\mathrm{SU}(2)$**, $P^2 = m^2 > 0$, spin $\frac{1}{2}$ (nucleons $p,n$) | 2D $\mathfrak{su}(2)$ on `Mat2C`: $[S_i, S_j] = i\varepsilon_{ijk}S_k$, $C_2 = \frac{3}{4}\cdot \mathbf{1}$, $\dim = 2$, $W^2 = -(m j)^2$ | None (`S_x S_y ≠ S_y S_x`) | `spinHalfSx`, `spinHalfSy`, `spinHalfSz`, `spinHalfCasimir`, `spinHalf_comm_xy/yz/zx`, `spinHalf_noncomm_xy`, `spinHalf_casimir_eq`, `massive_covariant_pauli_lubanski_casimirs`, `wignerSpinSectorOf .nucleonSpinHalf` | `FiniteSpinAlgebra` (`J_plus`, `J_minus`, `J_zero`, `Mat2C`, `comm`), `GoldstoneThoulessValatinBakamjianBridge` (`bakamjianThomas_covariant_casimirs`), `WignerSouriauContractionBridge` (`pauli_lubanski_casimir_ratio`) | `WignerLittleGroupProjection.jl` (`pauli_lubanski_covariant`, `verify_general_frame_pauli_lubanski`) |
| **Massive $\mathrm{SU}(2)$**, $P^2 = m^2 > 0$, spin $1$ ($\omega, \rho$ vector mesons) | 3D $\mathfrak{so}(3)$ on `Mat3C`: $C_2 = 2\cdot\mathbf{1}$, $\dim = 3$, $C_2 \in \{0, \frac{3}{4}, 2\}$ separated | None (`L_x L_y ≠ L_y L_x`) | `spin1Casimir`, `spin1_casimir_eq`, `massive_wigner_casimir_and_dim_separation`, `wignerSpinSectorOf .omegaRhoSpin1` | `WignerSouriauContractionBridge` (`so3Lx`, `so3Ly`, `so3Lz`, `so3_comm_xy`, `so3_noncomm_xy`), `FiniteSpinAlgebra` (`Mat3C`) | `WignerLittleGroupProjection.jl` (`contraction_so3_map`), `SphericalNL3RHB.jl` (`mome`, `mrho`, `gome`, `grho`) |
| **Massless $\mathrm{E}(2) = \mathrm{SO}(2) \ltimes \mathbb{R}^2$ in $\mathrm{SO}^+(1,3)$**, $P^2 = 0$, $p_{\mathrm{null}} = (1,0,0,1)$ | 3D $\mathfrak{e}(2) \subset \mathfrak{so}(3,1)$ on `Mat4R`, Weyl helicity $\pm \frac{1}{2}$ from `S_z`, $\mathfrak{so}(3) \to \mathfrak{e}(2)$ limit | $\mathbb{R}^2 = \operatorname{span}(T_1, T_2)$ acts as longitudinal gauge shifts $T_k \varepsilon = c\, p_{\mathrm{null}}$ (`e2_4_gauge_shift_action`) | `minkowskiEta4`, `pNull4`, `pNull4_lightlike_nonzero`, `e2_Rz4`, `e2_T14`, `e2_T24`, `IsMasslessLittleGroupGen4`, `e2_4_bracket_Rz_T1/T2/T1_T2`, `e2_4_noncomm_Rz_T1`, `finrank_e2_4_span`, `e2_4_gauge_shift_action`, `weyl_helicity_plus_minus_half`, `so3_to_e2_contraction_bridge`, `wignerSpinSectorOf .photonGluonMassless` | `FiniteSpinAlgebra` (`Mat4R`), `WignerSouriauContractionBridge` (`e2Px`, `e2Py`, `e2_comm_px_py_eq_lz`, `e2_comm_lz_px/py`, `e2_comm_px_py_tendsto_zero`) | `WignerLittleGroupProjection.jl` (`contraction_e2_map`, `verify_lie_contraction_limit`, `lorentz_boost_so13`) |
| **Massless $\mathrm{E}(2)$ in $\mathfrak{g}_{2(2)}$ parabolic $\mathfrak{p}_1$** | $\mathfrak{e}(2) = \mathfrak{so}(2) \ltimes Z(\mathfrak{n}_5) \le \mathfrak{p}_1 = \mathrm{stabLine}_{\mathrm{null}}$ ($\dim = 3$), Killing matrix $\operatorname{diag}(-2,0,0)$ | $T \in Z(\mathfrak{n}_5)$ acts on $\operatorname{Im}(\mathbb{O}')$ as rank-2 square-zero index-2 Drazin nilpotent ($T^2=0$, $T^D=0$) | `g22CompactJ`, `g22CenterT1`, `g22CenterT2`, `wignerE2_g22`, `wignerE2_g22_le_p1`, `finrank_wignerE2_g22`, `wignerE2G22_bracket_J_T1/T2/T1_T2`, `killingForm_wignerE2_g22_matrix`, `centerN5_g22`, `centerN5_g22_toImEnd_sq_zero`, `centerN5_g22_toImEnd_drazin_zero`, `centerN5_g22_toImEnd_rank_two` | `SplitOctonionCDDerivations` (`DerO'`, `octBasis`, `imOctSubmodule`), `SplitOctonionCDOrbitsAndStabilizers` (`stabLine_null`), `Drazin` (`IsDrazinInverse`), `MoorePenroseDrazin` (`drazinCore`, `drazinNilp`) | `SplitG22DerivationsCAS.jl` & `verify_g22_derivations.jl` (`verify_alpha1_parabolic_wigner_e2_and_heis3`, `K = diag(-2,0,0)`, `T^2=0`, rank `2`) |

### 2.2 Internal Stabilizer $H_{\mathrm{int}} = \mathrm{S}(\mathrm{U}(3)_c \times \mathrm{U}(2)_L)$ on $\mathrm{Cl}(5,5)_\mathbb{C} / \mathrm{Spin}(10)$

On the 32-dimensional 5-mode fermionic Fock space `Fock5 := (Fin 5 → Bool) → ℂ` with Jordan–Wigner creation/annihilation operators `aDag`, `aAnn` (`car_aDag_aDag`, `car_aAnn_aAnn`, `car_aDag_aAnn`, `fock5_noncomm_witness`), the $\mathrm{Cl}(5,5)_\mathbb{C}$ Clifford generators `gammaPlus55`, `gammaMinus55` (`cl55_fock5_clifford_relations`) preserve the isotropic $W = W_c \oplus W_w$ ($3 + 2$) splitting (`colorIdx : Fin 3 → Fin 5`, `weakIdx : Fin 2 → Fin 5`).

- **Factor Commutation**: `E_c a b := a†_a a_b` ($\mathfrak{u}(3)_c$), `E_w p q := a†_{p+3} a_{q+3}` ($\mathfrak{u}(2)_L$), and weak hypercharge `hyperchargeOp` ($Y = -\frac{1}{3} N_c + \frac{1}{2} N_w$) mutually commute: `E_c_comm_E_w`, `E_c_comm_Y`, `E_w_comm_Y`, and `[casimirSU3, E_c a b] = 0` (`casimirSU3_comm_E_c`).
- **Chiral $\mathbf{16}_+$ Projection**: `parityOp` ($\Gamma_{11} = (-1)^N$, `parityOp_sq`) and `chiralPlusProj := (1/2)(1 + parityOp)` (`chiralPlusProj_idem`) project onto `evenWords5` (`evenWords5_card = 16`).
- **Six SM Multiplets in $\mathbf{16}_+$** (`SMMultipletKind`, `smMultipletSpecOf`, `smMultipletWords`, `smMultipletWords_card`, `smMultipletWords_hypercharge_and_casimir`, `evenWords5_smMultiplet_partition`):

| `SMMultipletKind` | $(n_c, n_w)$ | $\dim$ | Hypercharge $Y$ | Color Casimir $C_2(\mathfrak{su}(3)_c)$ | Physical Role in $\mathbf{16}_+$ |
|---|---|---:|---:|---:|---|
| `.s0_singlet` | $(0, 0)$ | $1$ | $0$ | $0$ | Right-handed neutrino singlet $\nu_R$ |
| `.bab_antidown` | $(2, 0)$ | $3$ | $-\frac{2}{3}$ | $\frac{4}{3}$ | Color-triplet / antitriplet $d_R^c$ ($n_c=2$) |
| `.baa_quarkDoublet` | $(1, 1)$ | $6$ | $+\frac{1}{6}$ | $\frac{4}{3}$ | Left-handed quark doublet $Q_L$ |
| `.b45_positron` | $(0, 2)$ | $1$ | $+1$ | $0$ | Right-handed positron $e_R^c$ |
| `.va_leptonDoublet` | $(3, 1)$ | $2$ | $-\frac{1}{2}$ | $0$ | Left-handed lepton doublet $L_L$ |
| `.vc_upAntiquark` | $(2, 2)$ | $3$ | $+\frac{1}{3}$ | $\frac{4}{3}$ | Up antiquark singlet $u_R^c$ |
| **Total $\mathbf{16}_+$** | $n_c + n_w \equiv 0 \pmod 2$ | **$16$** | **$5$ anomaly traces $= 0$** | **$4$ singlets ($0$), $12$ triplets ($\frac{4}{3}$)** | `evenWords5_smMultiplet_partition`, `sm_16plus_five_anomaly_cancellations` |

- **Five SM Anomaly Cancellations (`sm_16plus_five_anomaly_cancellations`)**:
  1. Gravitational $\sum_{w \in \mathbf{16}_+} Y(w) = 0$;
  2. Cubic hypercharge $\sum_{w \in \mathbf{16}_+} Y(w)^3 = 0$;
  3. Mixed $\mathrm{SU}(3)_c^2 \times \mathrm{U}(1)_Y$: $\sum_{n_c \in \{1,2\}} Y(w) = 0$;
  4. Mixed $\mathrm{SU}(2)_L^2 \times \mathrm{U}(1)_Y$: $\sum_{n_w = 1} Y(w) = 0$;
  5. Pure $[\mathrm{SU}(3)_c]^3$: $\#\{n_c = 1\} - \#\{n_c = 2\} = 0$.
- **Upstream & `ge64-model` Links**: `Cl55SuperGrassmannianKKTSynthesis` (`cl11_cl44_cl55_carrier_factorization`, `spin55_bivector_kkt_decomposition`, `GunaydinGurseyMultiplet`), and `ge64-model` `src/Algebra/Cl55Split32PureSpinor.jl` (`cl55_w32_six_multiplets_check`) & `src/Algebra/HypercomplexKreinAndSMHypercharge.jl` (`sm_even_bitwords`, `sm_hypercharge`, `verify_sm_anomaly_cancellations`, `verify_cl55_pure_spinor_color_weak_branching`).

### 2.3 Real Split $\operatorname{Der}(\mathbb{O}') = \mathfrak{g}_{2(2)}$ Norm Orbits ($N(x) \in \{+1, -1, 0\}$)

Packaged in `g22_norm_orbit_stabilizer_trichotomy` (ambient $\dim \operatorname{Der}(\mathbb{O}') = 14$, `finrank_derO' = 14`; noncommutativity witness `derO'_noncomm_witness`):

| Norm Orbit in $\operatorname{Im}(\mathbb{O}')$ | Representative | Stabilizer Subalgebra | $\dim H$ | Orbit Codim / Splitting | Upstream & `ge64-model` Links |
|---|---|---|---:|---|---|
| $N(x) = +1 > 0$ | `octBasis 1` ($e_1$) | `stabVec_e1` ($\cong \mathfrak{su}(2,1)$) | $8$ | $14 = 6 + 8$ | `SplitOctonionCDOrbitsAndStabilizers` (`stabVec_e1`, `nonnull_evVec_rank_nullity`), `SplitG22DerivationsCAS.jl` (`ker(ev_e1) [su(2,1), N=+1]`) |
| $N(x) = -1 < 0$ | `octBasis 4` ($e_4$) | `stabVec_e4` ($\cong \mathfrak{sl}(3,\mathbb{R})$) | $8$ | $14 = 6 + 8$ | `SplitOctonionCDOrbitsAndStabilizers` (`stabVec_e4`, `nonnull_evVec_rank_nullity`), `SplitG22DerivationsCAS.jl` (`ker(ev_e4) [sl(3,R), N=-1]`) |
| $N(x) = 0$ (vector) | `octBasis 1 + octBasis 4` ($e_1 + e_4 \neq 0$) | `stabVec (octBasis 1 + octBasis 4)` | $8$ | $14 = 6 + 8$ | `finrank_stabVec_null`, `nullVecIm_nonzero_and_null`, `null_evVec_rank_nullity` |
| $N(x) = 0$ (projective line) | $[e_1 + e_4] \in \mathbb{P}(\operatorname{Im} \mathbb{O}')$ | `stabLine_null` ($= \mathfrak{p}_1 \supset \mathfrak{e}(2)$) | $9$ | $14 = 5 + 9$ | `finrank_stabLine_null`, `null_evLine_rank_nullity`, `wignerE2_g22_le_p1`, `SplitG22DerivationsCAS.jl` (`ker(evLine_{e1+e4}) [p_1]`) |

---

## 3. R2 Map: `ge64-model` 6 Nuclear Regimes, $Q_{\mathrm{rad}}$, and Souriau $\boldsymbol{\beta} / H_{\boldsymbol{\beta}}$

### 3.1 Derived Stabilizer $H_{\mathrm{MF}}$ and Broken Quotient $G/H_{\mathrm{MF}} \to Q_{\mathrm{rad}}$

In `LittleGroupNuclearRegimesCCWZ.lean`, `symmetryStatusOf : MeanFieldConfig → NuclearSymmetryStatus` **derives** symmetry invariants from continuous/discrete order parameters in `MeanFieldConfig` (`Δ_p, Δ_n, Q₂₀, Q₂₂, Ω_x, Ω_y, Ω_z, transLocalized`) via invariance predicates (`keepsU1p`, `keepsU1n`, `keepsSO3`, `keepsSO2z`, `keepsD2`, `keepsZ2Mirror`, `keepsParity`, `keepsTimeReversal`, `keepsSigRz`) rather than hardcoded by regime name. Across the $8$-dimensional ambient continuous symmetry $E(3) \times \mathrm{U}(1)_p \times \mathrm{U}(1)_n$, every configuration satisfies `broken_generator_conservation : dim_H_cont cfg + dim_Qrad_modes cfg = 8`.

| `NuclearRegime` (Representative Nuclei) | Order Parameters (`regimeConfig`) | Unbroken $H_{\mathrm{MF}}$ | $\dim H_{\mathrm{cont}}$ | $\dim Q_{\mathrm{rad}}$ ($T + P + R$) | Broken Modes in $Q_{\mathrm{rad}}$ & Active Time-Odd Fields | Souriau $H_{\boldsymbol{\beta}}$ & Solver Block Structure | Lean Theorem / `ge64-model` File |
|---|---|---|---|---|---|---|---|
| **`doublyMagicSpherical`** ($^{16}\text{O}, ^{40}\text{Ca}, ^{208}\text{Pb}$) | $\Delta_p = \Delta_n = 0$, $Q_{20} = Q_{22} = 0$, $\boldsymbol{\Omega} = 0$, localized | $\mathrm{SO}(3) \times P \times T \times \mathrm{U}(1)_p \times \mathrm{U}(1)_n$ | $5$ ($3+2+0$) | $3$ ($3+0+0$) | CM $1^-$ mode ($M_{\mathrm{CM}} = A M_N$); $\mathbf{V} = 0$ | $T, R_z \in H_{\boldsymbol{\beta}}$; spherical $(nlj)$ / $(j,\pi)$ blocks, zero pairing | `regime_doublyMagicSpherical_status`; `SphericalNL3RHB.jl` (`solve_spherical_nl3`, `DiracChannelBasis`) |
| **`semiMagicSuperfluid`** ($^{120}\text{Sn}$) | $\Delta_p = 0, \Delta_n \neq 0$, $Q_{20} = Q_{22} = 0$, $\boldsymbol{\Omega} = 0$, localized | $\mathrm{SO}(3) \times P \times T \times \mathrm{U}(1)_p$ | $4$ ($3+1+0$) | $4$ ($3+1+0$) | CM $1^-$ + neutron pairing $0^+$ mode ($\chi_n$); $\mathbf{V} = 0$ | $T, R_z \in H_{\boldsymbol{\beta}}$; spherical RHB+BCS/TMR neutron pairing block | `regime_semiMagicSuperfluid_status`; `SphericalNL3RHB.jl` (`solve_spherical_nl3_tmr`), `killing_kostant_spin_siegel_dikin_suite.jl` (`120Sn`) |
| **`axialDeformed`** ($^{68}\text{Se}, ^{72}\text{Kr}$ static) | $\Delta_p, \Delta_n \neq 0$, $Q_{20} \neq 0, Q_{22} = 0$, $\boldsymbol{\Omega} = 0$, localized | $\mathrm{SO}(2) \times \mathbb{Z}_2 \times P \times T$ | $1$ ($1+0+0$) | $7$ ($3+2+2$) | CM $1^-$ + $(p,n)$ pairing $0^+$ + 2 transverse rotational modes $(J_x, J_y)$; $\mathbf{V} = 0$ | $T, R_z \in H_{\boldsymbol{\beta}}$; axial $(\Omega, \pi)$ blocks (`:omega_pi`) | `regime_axialDeformed_status`; `CylindricalNL3RHB.jl` (`AxialSymBlock`, `build_symmetry_blocks`, `solve_cylindrical_nl3_tmr`) |
| **`triaxialStatic`** ($^{64}\text{Ge}_{\mathrm{triax30}}$) | $\Delta_p, \Delta_n \neq 0$, $Q_{20}, Q_{22} \neq 0$, $\boldsymbol{\Omega} = 0$, localized | $D_2 \times P \times T$ | $0$ ($0+0+0$) | $8$ ($3+2+3$) | CM $1^-$ + $(p,n)$ pairing $0^+$ + all 3 rotational modes $(J_x, J_y, J_z)$ with $(\mathcal{I}_x, \mathcal{I}_y, \mathcal{I}_z)$; $\mathbf{V} = 0$ | $T, R_z \in H_{\boldsymbol{\beta}}$; $D_{2h}$ parity/signature blocks (`DiracD2hBlock`, `P_s1, P_sm1`) | `regime_triaxialStatic_status`, `triaxialStatic_three_rotational_inertias`; `TriaxialNL3RHB.jl` (`DiracD2hBlock`, `compute_triaxial_ib_and_tv_moi`) |
| **`zAxisCranked`** ($^{64}\text{Ge}_z, ^{68}\text{Se}_z, ^{72}\text{Kr}_z$) | $\Delta_p, \Delta_n \neq 0$, $Q_{20}, Q_{22} \neq 0$, $\Omega_x = \Omega_y = 0, \Omega_z \neq 0$, localized | $R_z \times P$ ($T$ broken) | $0$ | $8$ ($3+2+3$) | Same $8$ broken continuous modes; longitudinal $j_z \neq 0, V_z \neq 0$ active, $j_x = j_y = 0, V_x = V_y = 0$ | $R_z \in H_{\boldsymbol{\beta}}$, $T \notin H_{\boldsymbol{\beta}}$; $+i / -i$ signature blocks strictly decouple (`P_+ H P_- = 0`) | `regime_zAxisCranked_status`, `z_cranked_signature_decouples`; `TriaxialNL3RHB.jl` (`solve_cranked_triaxial_3d_nl3_tmr`), `TimeOddBlockingPnRHB.jl` |
| **`tiltedChiralCranked`** ($^{64}\text{Ge}_{\mathrm{tilt}}, ^{134}\text{Pr}$) | $\Delta_p, \Delta_n \neq 0$, $Q_{20}, Q_{22} \neq 0$, $\Omega_x, \Omega_y, \Omega_z \neq 0$, localized | $P$ only ($T$ and $R_z$ both broken) | $0$ | $8$ ($3+2+3$) | Same $8$ broken continuous modes; full 3D time-odd $(V_x, V_y, V_z)$ active | $R_z, T \notin H_{\boldsymbol{\beta}}$; signature blocks mix (`P_+ H P_- ≠ 0`), full coupled $4\times 4$ Nambu–Krein matrix | `regime_tiltedChiralCranked_status`, `tilted_chiral_couples_signature_and_time_odd`; `TriaxialNL3RHB.jl` (`omega_vec`), `TimeOddBlockingPnRHB.jl`, `solve_triaxial_prm_2p.jl` (`134Pr` PRM) |

### 3.2 Drazin Radical $Q_{\mathrm{rad}}$ and Thouless–Valatin Inertias

In `LittleGroupNuclearRegimesCCWZ.lean` (reusing `Drazin`, `MoorePenroseDrazin`, and `GoldstoneThoulessValatinBakamjianBridge`):
- Each broken continuous mode is modeled by `qradGoldstoneMode (M_eff : ℝ) := tvGoldstoneBlock M_eff⁻¹`:
  - `cmDipoleQradMode A p` ($M_{\mathrm{CM}} = A M_N$),
  - `neutronPairingQradMode χ_n`, `protonPairingQradMode χ_p`,
  - `rotGoldstoneQradTriple I_x I_y I_z` (three independent rotational Goldstone Jordan blocks in `triaxialStatic`).
- `qradGoldstoneMode_drazin_and_inertia` proves $N^2 = 0$, `IsDrazinInverse N 0 2`, `drazinNilp N 0 = N`, `drazinCore N 0 = 0`, and symplectic inverse-inertia extraction `dotProduct (N *ᵥ q) (tvSymplectic2 *ᵥ q) = M_eff⁻¹`.
- `triaxialStatic_three_rotational_inertias` proves `broken_rot (regimeConfig .triaxialStatic) = 3`, exact index-2 nilpotency of all three `(N_x, N_y, N_z)` modes, simultaneous extraction of $M_{\mathrm{CM}}^{-1}, \chi_n^{-1}, \mathcal{I}_x^{-1}, \mathcal{I}_y^{-1}, \mathcal{I}_z^{-1}$, and `blockTVStability` core+radical embedding (`IsDrazinInverse (blockTVStability !![c] I_x⁻¹) (blockTVDrazin c_inv) 2`, `blockTVStability_extract_inertia_on_rad`), paired with Trap T16 noncommutativity witnesses `qradGoldstoneMode_noncomm_symplectic` and `blockTV_mat3_noncomm_witness`.
- In `ge64-model`: `src/Algebra/GoldstoneThoulessValatin.jl` implements `drazin_core_radical_split`, `qrpa_stability_generator`, `extract_inverse_inertia`, and `extract_thouless_valatin_tensor`; `src/Algebra/WignerLittleGroupProjection.jl` implements `oblique_index2_drazin_radical`.

### 3.3 Souriau $\boldsymbol{\beta} = (\beta, \beta\mu_p, \beta\mu_n, \beta\boldsymbol{\Omega})$ and Stabilizer $H_{\boldsymbol{\beta}}$ Block Decoupling

1. **Souriau Thermodynamics (`SouriauNuclearBeta`)**:
   - `SouriauNuclearBeta` packages $(\beta, \mu_p, \mu_n, \Omega_x, \Omega_y, \Omega_z)$ with `toVec6` and single-particle exponent `souriauNuclearExponent`.
   - `souriauNuclearBeta_thermodynamics` bridges directly to `SouriauNuclearThermodynamicsKernel`, proving normalization (`∑ souriauProb = 1`), the Legendre–Planck entropy identity `Real.log (souriauZ k) + ∑ p_i k_i = -∑ p_i log(p_i)`, entropy non-negativity, and positive semidefiniteness of the Bogoliubov–Kubo–Mori (BKM) inertia/susceptibility metric `bkmMetric_psd`.
   - In `ge64-model`: `src/Algebra/SouriauLieGroupThermodynamics.jl` implements the 6-charge / 6-control Gibbs ensemble (`NUCLEAR_CHARGE_ORDER = (:E_crank, :Jx, :Jy, :Jz, :Z, :N)`, `THERMAL_CONTROL_ORDER = (:T_MeV, :omega_x, :omega_y, :omega_z, :mu_p, :mu_n)`, `souriau_nuclear_ensemble`, `so3_coadjoint_action`, `so3_kks_form`).

2. **Uniform $4 \times 4$ `(Nambu 2) ⊗ (Signature 2)` Block Commutation**:
   - On 3-vectors, `rzActVec v := ![-v 0, -v 1, v 2]` satisfies `rz_invariance_iff : rzActVec v = v ↔ v 0 = 0 ∧ v 1 = 0`. For any $R_z$-equivariant response (`V_of_Omega_equivariant`, `rz_equivariant_response_vanishes_xy`), `rzActVec Ω = Ω` forces transverse currents/fields to vanish ($j_x = j_y = 0, V_x = V_y = 0$).
   - On `Matrix (Fin 4) (Fin 4) ℝ`, `H_crank4 p cfg V_x V_y V_z` embeds `epsEff p`, `p.G_pair * cfg.Δ_n`, longitudinal `V_z` in the signature-odd diagonal entries, and transverse `(V_x, V_y)` in the signature-mixing off-diagonal entries, with `K_nambu4 := K_metric4 * H_crank4`, `R_zMat4 = diag(1, -1, 1, -1)`, `P_sigPlus4 = diag(1, 0, 1, 0)`, `P_sigMinus4 = diag(0, 1, 0, 1)`, and signature-swapping time-reversal involution `T_rev4`.
   - **Bidirectional Commutation & Decoupling**:
     - `H_crank4_comm_Rz_iff`: `comm4 (H_crank4 p cfg V_x V_y V_z) R_zMat4 = 0 ↔ V_x = 0 ∧ V_y = 0`.
     - `H_crank4_signature_decouples_iff`: `(P_sigPlus4 * H * P_sigMinus4 = 0 ∧ P_sigMinus4 * H * P_sigPlus4 = 0) ↔ V_x = 0 ∧ V_y = 0`.
   - **Regime Consequences**:
     - `z_cranked_signature_decouples`: `rzActVec Ω = Ω` with `Ω_z ≠ 0` yields `j_x = j_y = 0, j_z ≠ 0`, `V_x = V_y = 0, V_z ≠ 0`, `[H_crank4, R_zMat4] = 0`, exact $+i/-i$ block decoupling, and broken time-reversal (`[H_crank4, T_rev4] ≠ 0`).
     - `tilted_chiral_couples_signature_and_time_odd`: `V_x ≠ 0 ∨ V_y ≠ 0` yields `[H_crank4, R_zMat4] ≠ 0`, `P_sigPlus4 * H_crank4 * P_sigMinus4 ≠ 0`, `[K_nambu4, R_zMat4] ≠ 0`, and activates all three spatial entries of `DiracWaleckaPotential.vectorSpace = ![V_x, V_y, V_z]`.
     - `crank4_noncomm_witnesses` provides explicit matrix noncommutativity witnesses (`Trap T16`).

---

## 4. R3 Boundary: CCWZ Structure vs. Free `NL3+TMR` Numbers

Contract R3 enforces a strict separation between **symmetry-determined structure** (`CCWZModelStructure`) and **empirical $H$-invariant scalar parameters** (`NL3TMRParameters`):

| What Choosing $H \subset G$ Determines (`CCWZModelStructure`) | What Choosing $H \subset G$ Leaves Free (`NL3TMRParameters`) |
|---|---|
| Active spacetime spin/helicity multiplets (`activeSpacetimeFields`: spin $0, \frac{1}{2}, 1$) and `16_+` internal charges (`activeSMMultiplets`, $Y$, $C_2$) | Bare nucleon mass $M_N$ (`939.0` MeV in `nl3TmrParams`) |
| Unbroken stabilizer `symmetryStatus` ($H_{\mathrm{MF}}$) and broken Goldstone count `dim_Qrad_modes` ($\dim H_{\mathrm{cont}} + \dim Q_{\mathrm{rad}} = 8$) | Meson masses $m_\sigma, m_\omega, m_\rho$ (`508.194, 782.501, 763.0` MeV) |
| Active Goldstone channels `goldstoneChannels` (`cmDipole1Minus`, `pairingN0Plus`, `pairingP0Plus`, `rotTransverseXY`, `rotLongitudinalZ`) | Meson–nucleon Yukawa couplings $g_\sigma, g_\omega, g_\rho$ (`10.217, 12.868, 4.474`) and nonlinear $\sigma$-self-couplings $g_2, g_3$ (`-10.431, -28.885`) |
| $H_{\boldsymbol{\beta}}$ signature block decoupling flag `H_beta_signatureDecoupled` and active time-odd mask `activeTimeOddMask` (`(false, false, true)` vs `(true, true, true)`) | Separable Tian–Ma–Ring pairing strength $G_{\mathrm{pair}}$ (`728.0` MeV$\cdot\text{fm}^3$) and range $a_{\mathrm{TMR}}$ (`0.644` fm) |
| Symmetry-allowed CCWZ invariant coupling monomials `allowedCCWZInvariants` (`scalarYukawa`, `vectorBaryon`, `isovectorRho`, `pairingBilinear`, `timeOddCoriolisZ`, `timeOddCoriolisXY`) | Positivity / phenomenological calibration (`NL3TMRParameters.Valid`, nuclear-matter saturation & finite-nuclei fits in `SphericalNL3RHB.jl`) |

This separation is locked in Lean 4 by two non-conflation theorems in `LittleGroupNuclearRegimesCCWZ.lean`:
- **`ccwz_structure_independent_of_nl3_numbers`**: For any two parameter sets `p₁ p₂ : NL3TMRParameters`, `ccwzStructureOfModel reg p₁ = ccwzStructureOfModel reg p₂` (identical `symmetryStatus`, `dim_Qrad_modes`, `H_beta_signatureDecoupled`, `activeTimeOddMask`, and `allowedCCWZInvariants`), while `effectiveMass (waleckaPotentialOfParams p ...)` genuinely varies with `p`, `waleckaHamiltonian` remains Hermitian, and `DiracWaleckaMeanFieldCarrier.walecka_no_NL3_from_G2_claimed` (`¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings`) rejects any derivation of `NL3` couplings from $G_{2(2)}$.
- **`nl3_constants_preserves_H_invariance`**: Varying `epsEff p₁ ≠ epsEff p₂` genuinely shifts the diagonal entries of `H_crank4`, yet for *every* `p : NL3TMRParameters` in `zAxisCranked` (`V_x = V_y = 0`), `[H_crank4 p (regimeConfig .zAxisCranked) 0 0 V_z, R_zMat4] = 0` and both off-diagonal signature blocks `P_+ H P_-` and `P_- H P_+` vanish identically.

---

## 5. Epistemic Hygiene & Validation Scope (`AGENTS.md` Compliance)

In accordance with `AGENTS.md`, proved finite-dimensional Lean 4 propositions are strictly distinguished from abstractly modeled RHB/QRPA phenomenology and from external Julia numerical solvers:

| Layer | What Is Established at Exact Source Scope | What Is Abstractly Modeled or Out of Scope |
|---|---|---|
| **Lean 4 R1 (`LittleGroupWignerInternalBridge.lean`)** | Finite-dimensional matrix and operator theorems on `Matrix (Fin 1/2/3) (Fin 1/2/3) ℂ`, `Mat4R`, 32D `Fock5`, and 14D `DerO'`: exact spin Casimirs $\{0, \frac{3}{4}, 2\}$, $\mathfrak{e}(2) \subset \mathfrak{so}(3,1)$ gauge-shift action, $\mathfrak{e}(2) \subset \mathfrak{p}_1 \subset \operatorname{Der}(\mathbb{O}')$ with `killingForm = diag(-2,0,0)` and rank-2 square-zero $Z(\mathfrak{n}_5)$, exact 5-mode CAR / $\mathrm{Cl}(5,5)$, $\mathrm{S}(\mathrm{U}(3)_c \times \mathrm{U}(2)_L)$ commutation, $\mathbf{16}_+$ 6-multiplet counts, 5 anomaly cancellations, $C_2(\mathfrak{su}(3)_c) \in \{0, \frac{4}{3}\}$, and $\mathfrak{g}_{2(2)}$ norm-orbit trichotomy. | Does not prove 4D spacetime QFT quantization, path-integral renormalization of anomalies, continuum gauge-bundle connections, or experimental identification of $\mathbf{16}_+$ with observed Standard Model fermion generations/masses. |
| **Lean 4 R2 & R3 (`LittleGroupNuclearRegimesCCWZ.lean`)** | Finite-dimensional real linear-algebraic and matrix theorems: predicate-derived `NuclearSymmetryStatus` and `dim_H_cont + dim_Qrad_modes = 8` for all 6 regimes; $2 \times 2$ / $3 \times 3$ index-2 Drazin Goldstone blocks and inverse inertia extraction; finite-dimensional `SouriauNuclearBeta` Gibbs/BKM thermodynamics; exact $4 \times 4$ `(Nambu 2) ⊗ (Signature 2)` bidirectional theorems `H_crank4_comm_Rz_iff`, `H_crank4_signature_decouples_iff`, `z_cranked_signature_decouples`, `tilted_chiral_couples_signature_and_time_odd`; and strict invariance of `CCWZModelStructure` under variations of `NL3TMRParameters`. | Does not formalize the infinite-dimensional 3D coordinate-space Dirac-Walecka RHB PDEs, Yukawa / Uehling / Tian–Ma–Ring integral kernels, full $4N \times 4N$ QRPA linear-response matrices, or numerical convergence / experimental binding-energy fits of `NL3+TMR`. |
| **`ge64-model` Numerical / CAS Layer (`/home/goutev/ge64-model`)** | Explicit rational/symbolic CAS checks (`SplitG22DerivationsCAS.jl`, `Cl55Split32PureSpinor.jl`, `HypercomplexKreinAndSMHypercharge.jl`), spherical/cylindrical/triaxial `NL3+TMR` RHB solvers (`SphericalNL3RHB.jl`, `CylindricalNL3RHB.jl`, `TriaxialNL3RHB.jl`), time-odd currents (`TimeOddBlockingPnRHB.jl`), Schur Drazin QRPA inertia extraction (`GoldstoneThoulessValatin.jl`), and Souriau ensemble wrappers (`SouriauLieGroupThermodynamics.jl`). | `SouriauLieGroupThermodynamics.jl` explicitly limits coadjoint-orbit cranking data to `"64Ge"` and returns `unavailable` for `"134Pr"`, while `solve_triaxial_prm_2p.jl` models $^{134}\text{Pr}$ via a body-fixed 2-quasiparticle triaxial Particle-Rotor Model rather than cranked RHB. |
| **Current Validation Status of This Document** | Produced solely by direct source inspection of `LittleGroupWignerInternalBridge.lean`, `LittleGroupNuclearRegimesCCWZ.lean`, their imported `InfoGeometry` owners, and the cited `/home/goutev/ge64-model` Julia modules. | This documentation file does not itself constitute a Lean kernel build or axiom-audit run; Lean compilation and `#print axioms` checks are tracked separately on the `.lean` library and test files. |
