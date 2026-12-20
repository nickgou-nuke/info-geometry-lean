# Punctured Celestial Spheres, de Rham Logarithmic Monodromy, DeWitt–Peirce Split, and Projective Nuclear Holography

This document translates the user's quoted prose and follow-up architectural specification into exact mathematics, maps every mathematical object to its formal Lean 4 (`mathlib v4.36.0`) and computational Julia owners, and states an explicit scope boundary separating kernel-checked finite-dimensional theorems from numerical verification and physical interpretation.

---

## 1. Contextual Semantics and Firth's Distributional Principle

The quoted prompt reads:

> *"punctured celestial spheres de rahm cohomology log monodromy ho;ography a sphere with the stars the two sheets dewtiittpierce split encode the nucleus projectively weird how the slogans obtain meaning in the proper context you dhall know the meaning of a word .slogat by its compatny it took so long to select the proper company"*

The closing remark instantiates **J. R. Firth's distributional-semantics maxim** (*"You shall know a word by the company it keeps"*, *Studies in Linguistic Analysis*, 1957): isolated theoretical slogans (*"punctured celestial spheres"*, *"de Rham cohomology"*, *"log monodromy"*, *"two sheets"*, *"DeWitt–Peirce split"*, *"encode the nucleus projectively"*) are underdetermined in isolation, and acquire exact mathematical definitions only when co-located with the repository's cross-pillar owner modules (`MajoranaSpinCoherentVietaBridge`, `ZetaLogarithmicPoleCirclePeriod`, `RelativisticNambuPeirceKreinRHB`, `FiveGradedSplit55TripotentAndSuperPoincare`, `DeWittPeirceSuperalgebra`, `IwasawaKANPositiveConeDeWitt`, `PlatonicMissingLinkBridge`, `HalmosTwoProjectionBruhatHorizon`, `BoundaryReconstruction`, `Pr134ChiralTriadMajoranaBridge`, and `MajoranaQGTDiagnostics.jl`).

---

## 2. Prose-to-Mathematics-to-Owner Ledger

| Quoted Prose Token | Exact Mathematical Object | Lean 4 Owner(s) (`info-geometry-lean-v4.36.0`) | Julia Owner(s) (`ge64-model`) |
|---|---|---|---|
| *"punctured celestial spheres"*, *"a sphere with the stars"* | Punctured Riemann sphere $\mathbb{CP}^1 \setminus \{z_1,\dots,z_{2I}\} \cong S^2 \setminus \{\mathbf{n}_1,\dots,\mathbf{n}_{2I}\}$ defined by the zero divisor $D_\psi = \sum_{m=1}^{2I} [z_m]$ of the degree-$(2I - n_\infty)$ Majorana polynomial $P_\psi(z)$ (homogenized section $P_{\mathrm{hom}}(u,v)$), with $SU(2)$ Möbius covariance and $SO(3)$-invariant distances $d_{\min}$ & multipoles $T_\ell$. | `MajoranaSpinCoherentVietaBridge` (`blochVec`, `stereoS2`, `invStereo`, `majoranaPoly`, `vietaKet`, `majoranaPoly_vietaKet`, `mobiusSU2`, `mobiusSU2_preserves_chordal_overlap`), `MajoranaConstellationMultipoles` (`multipoleT`, `tetrahedron_multipoles`, `octahedron_multipoles`), `PuncturedCelestialDeRhamPeirceHolographyBridge` (`monicMajoranaDivisor`, `puncturedCP1`, `starChordalSqDist`, `mobiusSU2_preserves_star_chordal_dist`) | `MajoranaQGTDiagnostics.jl` (`majorana_stars`, `majorana_poly_eval`, `stars_to_ket`, `constellation_multipoles`, `mobius_su2`, `wigner_D_su2`, `majorana_monic_divisor_eval`, `majorana_homogeneous_eval`), `punctured_celestial_peirce_holography_gb10.jl` |
| *"de rahm cohomology log monodromy"* | Closed, non-exact logarithmic 1-form $\omega = \frac{1}{2\pi i}\,\mathrm{d}\log P_\psi(z) = \frac{1}{2\pi i}\sum_{m} \frac{\mathrm{d}z}{z - z_m} \in H^1_{\mathrm{dR}}(\mathbb{CP}^1 \setminus \{z_1,\dots,z_{2I}\})$ with integer residues $+1$ (or $+\mu_m$) at punctures and global residue sum $0$ on $\mathbb{CP}^1$; decoupled from real $2^+_2(\gamma)$ star collision at $\gamma_c = 30^\circ$, paired with $\pi \pmod{2\pi}$ Pancharatnam–Berry / Dirac-monopole holonomy. | `ZetaLogarithmicPoleCirclePeriod` (`logarithmicPole`, `logarithmicPole_circleIntegral`), `LogDerivativeLocalFactorizationBridge` (`normalized_logDerivative_circleIntegral_eq_neg_natCast_derived`), `MajoranaSpinCoherentVietaBridge` (`chiralDoubletHam2`, `berry_pi_diabolical_encirclement_grid`), `MajoranaConstellationMultipoles` (`diracMonopoleConn`, `bruno_j1_aharonov_bohm_decomposition`, `triaxial_quartic_equatorial_threshold`), `PuncturedCelestialDeRhamPeirceHolographyBridge` (`majoranaLogOneForm`, `majoranaLogOneForm_circleIntegral_eq_enclosed_card`, `majoranaLogOneForm_nonexact_of_nonempty`, `diabolical_and_equatorial_berry_monodromy_bridge`) | `MajoranaQGTDiagnostics.jl` (`majorana_log_one_form`, `majorana_log_residue_integral`, `majorana_poly_residue_integral`, `chiral_berry_holonomy`), `punctured_celestial_peirce_holography_gb10.jl` |
| *"the two sheets"*, *"dewtiittpierce split"* | Doubled Krein–Nambu particle/hole cover $\mathcal{H} \oplus \mathcal{H}^*$, `Cl(5,5) ≃ Cl(4,4) ᵍ⊗ Cl(1,1)` chiral projectors, Bryce DeWitt body/soul split + `TripotentFrame` $P_+ + P_0 + P_- = 1$ placing mean field in `grade0` and pairing $\Delta = \langle c c \rangle$ in Peirce-odd cross-talk $P_+ A P_- \oplus P_- A P_+$, Iwasawa $KAN$ DeWitt positive-cone metric separating conformal vs. $\mathbb{H}^3$ sheets, Potapov–Ginzburg $\mathrm{PG}_P$ compactification, and Kato–Bruhat sheet touching ($\lambda_{\min}(\Upsilon) \to 0$). | `RelativisticNambuPeirceKreinRHB` (`beta4`, `tauZ4`, `pPP..pMM`, `rhbBlock4`, `doubledReal`, `K_parakahler`), `Cl44Cl11Periodicity` (`cl44TensorCl11EquivCl55`, `majoranaProj`), `FiveGradedSplit55TripotentAndSuperPoincare` (`TripotentFrame`), `DeWittPeirceSuperalgebra` (`ChiralPeirceSystem`, `body`, `soul`, `dewitt_split`), `IwasawaKANPositiveConeDeWitt` (`kanPullbackY2_poincare_dewitt`), `PlatonicMissingLinkBridge` (`pgTransform`, `pg_isometry_iff_krein_isometry`, `katoUpsilon`), `HalmosTwoProjectionBruhatHorizon` (`HalmosDecomposition`, `horizon_nonzero_not_isUnit_upsilon`), `PuncturedCelestialDeRhamPeirceHolographyBridge` (`nambu4TripotentFrame`, `rhbBlock4_even_pairing_in_crossTalk`) | `tdrhb_so2m_majorana_dualqgt_gb10.jl` (`build_hfb_valence_model`, `solve_static_so2m_hfb`), `feshbach_tripotent_unified_gb10.jl` (`MatrixTripotentFrame`, `grade0`, `gradeP2`, `gradeM2`), `krein_real_tensor_bridge.jl` (`KreinSplitQuaternionFrame`), `causal_poset_operator_engine.jl` (`potapov_ginzburg`, `kato_longo_cutting`), `punctured_celestial_peirce_holography_gb10.jl` |
| *"ho;ography"*, *"encode the nucleus projectively"* | Projective bulk-to-boundary encoding $[\psi] \in \mathbb{P}(\mathbb{C}^{2I+1}) \leftrightarrow D_\psi \subset \mathbb{CP}^1$ via $P_{\mathrm{hom}}(u,v)$ and algebraic reconstruction projector $D \circ E$; bulk 3D chirality / intermediate-axis dominance ($\langle I_1^2 \rangle > \langle I_2^2 \rangle, \langle I_3^2 \rangle$) diagnosed from boundary punctures by $\mathfrak{S}_M$- and $O(3)$-invariant 3D aplanarity $\mathcal{A} = \sum_{i,j,k} \det G_{ijk} > 0$. | `BoundaryReconstruction` (`encode_decode`, `reconstruction_idempotent`, `splitEquiv`), `Pr134ChiralTriadMajoranaBridge` (`chiralDet3`, `majoranaAplanarity`, `majoranaAplanarityNormalized`, `majoranaAplanarity_perm_invariant`, `majoranaAplanarity_orth_invariant`, `majoranaAplanarity_eq_zero_iff_planar`, `majoranaAplanarity_eq_zero_iff_all_det_zero`, `majoranaAplanarity_pos_iff_nonplanar`), `PuncturedCelestialDeRhamPeirceHolographyBridge` (`majoranaHomogPoly`, `majoranaHomogPoly_projective_scaling`, `chiralDet3_sq_eq_gram3_det`, `majoranaAplanarity_eq_sum_gram3_det`, `regularTetrahedron4_aplanarity`, `regularOctahedron6_aplanarity`) | `MajoranaQGTDiagnostics.jl` (`majorana_aplanarity`, `majorana_gram_aplanarity`, `majorana_homogeneous_eval`), `pr134_chiral_doublet_gb10.jl` (`derive_microscopic_pr134_params`, `solve_pr134_chiral_spin`), `punctured_celestial_peirce_holography_gb10.jl` |
| *"you dhall know the meaning of a word .slogat by its compatny"* | J. R. Firth's contextual-meaning principle realized as the cross-module dependency DAG linking the four archetypes without symbol duplication. | Cross-pillar bridge `InfoGeometry.Canonical.PuncturedCelestialDeRhamPeirceHolographyBridge` registered in `InfoGeometry/All.lean`. | `epistemic_compile_verify.py` (`UNIFIED_LANES`, `DUP_COUNT=0`, `punctured_celestial_peirce_holography_gb10.jl`). |

---

## 3. Archetype 1 — Punctured Celestial Sphere ($\mathbb{CP}^1 \setminus \{z_1, \dots, z_{2I}\}$)

### 3.1 Borel–Weil / Majorana Divisor Correspondence

Let $n = 2I \in \mathbb{N}$ ($I \in \frac{1}{2}\mathbb{Z}_{\ge 0}$) and consider a nonzero spin-$I$ state vector in the orthonormal Dicke basis $\{|I, m\rangle\}_{m=-I}^{I}$:
$$|\Psi_I\rangle = \sum_{k=0}^{2I} \psi_k |I, k - I\rangle \in \mathbb{C}^{2I+1} \setminus \{0\}.$$
Under the Borel–Weil realization $\mathbb{C}^{2I+1} \cong H^0(\mathbb{CP}^1, \mathcal{O}(2I))$, the projective ray $[\Psi_I] \in \mathbb{P}(\mathbb{C}^{2I+1})$ corresponds to the homogenized degree-$2I$ section
$$P_{\mathrm{hom}}(u, v) = \sum_{k=0}^{2I} (-1)^k \sqrt{\binom{2I}{k}}\,\psi_k\, u^{2I-k} v^k,$$
whose affine dehomogenization at $u = z,\, v = 1$ is the Majorana polynomial
$$P_\psi(z) = P_{\mathrm{hom}}(z, 1) = \sum_{k=0}^{2I} (-1)^k \sqrt{\binom{2I}{k}}\,\psi_k\, z^{2I-k}.$$
*(Index convention note: `MajoranaSpinCoherentVietaBridge.majoranaPoly` uses descending powers $z^{2I-k}$ indexed by `k : Fin (2I+1)`, while `MajoranaQGTDiagnostics.majorana_poly_eval` uses ascending powers $z^d$ indexed by `d = 2I - k` with coefficient `c_{d+1} = ψ_{2I - d}`; the two expressions are algebraically identical.)*

When $n_\infty \in \{0, \dots, 2I\}$ Majorana stars sit at the South Pole $z = \infty \in \mathbb{CP}^1$ ($\mathbf{n} = (0,0,-1)$), the top $n_\infty$ coefficients vanish ($\psi_0 = \cdots = \psi_{n_\infty - 1} = 0$, so the degree-$2I$ leading coefficient $a_{2I} = 0$ whenever $n_\infty > 0$). Let $a_{2I - n_\infty} \neq 0$ be the leading nonzero coefficient. Then $P_\psi(z)$ has exact degree $2I - n_\infty$ and factors uniquely as
$$P_\psi(z) = a_{2I - n_\infty} \prod_{m=1}^{2I - n_\infty} (z - z_m),$$
with finite roots $\{z_1, \dots, z_{2I - n_\infty}\} \subset \mathbb{C}$ and $n_\infty$ poles at $\infty$. Together, the $2I$ unordered stars define an effective degree-$2I$ divisor
$$D_\psi = \sum_{m=1}^{2I} [z_m] \in \mathrm{Sym}^{2I}(\mathbb{CP}^1),$$
puncturing the celestial sphere:
$$\mathbb{CP}^1 \setminus \{z_1, \dots, z_{2I}\} \cong S^2 \setminus \{\mathbf{n}_1, \dots, \mathbf{n}_{2I}\}.$$

In `MajoranaSpinCoherentVietaBridge`, the inverse Vieta construction `vietaKet n r` maps any tuple of finite roots $r : \mathrm{Fin}\,n \to \mathbb{C}$ via elementary symmetric polynomials $e_k(r)$ (`elemSym`) back to the Dicke vector $\psi_k = e_k(r) / \sqrt{\binom{n}{k}}$, satisfying `majoranaPoly n (vietaKet n r) z = ∏ i, (z - r i)` (`majoranaPoly_vietaKet`) and permutation invariance `vietaKet n (r ∘ σ) = vietaKet n r` (`vietaKet_perm`). When all stars coalesce at $\alpha \in \mathbb{C}$, `vietaKet_const` recovers the spin-coherent state `spinCoherentUnnorm n α` with $P_{|\alpha\rangle}(z) = (z - \alpha)^{2I}$.

### 3.2 Stereographic Projection and Antipodal Orthogonal Spinors

Stereographic projection from the South Pole $z = \infty \mapsto (0,0,-1)$ maps $z \in \mathbb{C}$ to the unit sphere $S^2 \subset \mathbb{R}^3$:
$$\mathbf{n}(z) = \frac{\big(2\operatorname{Re} z,\; 2\operatorname{Im} z,\; 1 - |z|^2\big)}{1 + |z|^2}, \qquad \mathbf{n}(\infty) = (0, 0, -1).$$
The spin-$I$ coherent ket $|\zeta\rangle \propto \sum_{k=0}^{2I} \sqrt{\binom{2I}{k}}\,\zeta^k |I, k - I\rangle$ has exact Bargmann–Gram inner product
$$\langle w \mid z \rangle = (1 + \bar{w} z)^{2I},$$
which vanishes for $I > 0$ if and only if $1 + \bar{w} z = 0$, i.e., $z = -1/\bar{w}$ (`spinCoherentUnnorm_inner_eq_zero_iff`, `antipodal_spinor_orthogonal`, `antipodal_ratio_orthogonal`). Consequently, the Majorana polynomial evaluates the antipodal spin-coherent overlap
$$P_\psi(z_m) = 0 \iff \langle \mathbf{n}_{\mathrm{antipodal}}(z_m) \mid \Psi_I \rangle = 0,$$
where $z \mapsto -1/\bar{z}$ is true 3D spatial parity inversion $\mathbf{n} \mapsto -\mathbf{n}$ (`stereoS2_antipodal_inversion`), strictly distinct from equatorial reflection $z \mapsto +1/\bar{z}$ which flips only $n_z$ (`stereoS2_equatorial_reflection`).

### 3.3 $SU(2)$ Möbius Covariance and $SO(3)$-Invariant Diagnostics

An element $U = \begin{pmatrix} a & b \\ -\bar{b} & \bar{a}\end{pmatrix} \in SU(2)$ ($|a|^2 + |b|^2 = 1$) acts on $\mathbb{CP}^1$ by fractional-linear Möbius transformation (`mobiusSU2`, `mobius_su2`)
$$z \longmapsto z' = \frac{az + b}{-\bar{b}z + \bar{a}},$$
and on $\mathbb{C}^{2I+1}$ by the Wigner representation $D^{(I)}(U)$ (`wigner_D_su2`), acting covariantly on the divisor $D_\psi$. Because
$$\frac{|1 + \bar{w} z|^2}{(1 + |w|^2)(1 + |z|^2)} = \frac{1 + \mathbf{n}(w)\cdot\mathbf{n}(z)}{2}$$
(`spinCoherent_chordal_overlap_eq_bloch`) is invariant under $U \in SU(2)$ (`mobiusSU2_preserves_chordal_overlap`), every pairwise spherical dot product $\mathbf{n}(w)\cdot\mathbf{n}(z)$ and chordal squared distance
$$\|\mathbf{n}(w) - \mathbf{n}(z)\|^2 = 2 - 2\,\mathbf{n}(w)\cdot\mathbf{n}(z) = 4\left(1 - \frac{|1 + \bar{w}z|^2}{(1+|w|^2)(1+|z|^2)}\right)$$
is $SU(2)$-invariant (`mobiusSU2_preserves_star_chordal_dist`). Therefore both the minimum pairwise spherical star separation
$$d_{\min} = \min_{1 \le i < j \le 2I} \|\mathbf{n}_i - \mathbf{n}_j\|$$
and the Legendre multipole invariants (`multipoleT`, `constellation_multipoles`)
$$T_\ell = \frac{1}{(2I)^2} \sum_{a,b=1}^{2I} P_\ell(\mathbf{n}_a \cdot \mathbf{n}_b), \qquad \ell = 1,2,3,4$$
are exact $SO(3)$-invariant signatures of the constellation (yielding $(T_1, T_2, T_3, T_4) = (0,1,0,1)$ for axial $K=0$, $(0, \tfrac{1}{4}, 0, \tfrac{11}{16})$ for the triaxial equatorial square, $(0, 0, \tfrac{5}{9}, \tfrac{7}{27})$ for the 2-anticoherent Platonic tetrahedron, and $(0, 0, 0, \tfrac{7}{12})$ for the 3-anticoherent Platonic octahedron).

---

## 4. Archetype 2 — de Rham Cohomology, Logarithmic Monodromy & Chiral Barrier

### 4.1 Logarithmic 1-Forms in $H^1_{\mathrm{dR}}(\mathbb{CP}^1 \setminus \{z_1, \dots, z_{2I}\})$

Away from the punctures $\{z_1, \dots, z_{2I - n_\infty}\} \subset \mathbb{C}$, each elementary logarithmic 1-form
$$\omega_m = \mathrm{d}\log(z - z_m) = \frac{\mathrm{d}z}{z - z_m}$$
is holomorphic and hence closed ($\mathrm{d}\omega_m = 0$). Summing over the finite zeros of $P_\psi(z) = a_{2I - n_\infty} \prod_{m=1}^{2I - n_\infty}(z - z_m)$ ($a_{2I - n_\infty} \neq 0$) produces the normalized logarithmic derivative 1-form (`majoranaNormalizedLogForm`):
$$\omega = \frac{1}{2\pi i}\,\mathrm{d}\log P_\psi(z) = \frac{1}{2\pi i}\,\frac{P_\psi'(z)}{P_\psi(z)}\,\mathrm{d}z = \frac{1}{2\pi i}\sum_{m=1}^{2I - n_\infty} \frac{\mathrm{d}z}{z - z_m}.$$
For any circle $C(c, R) = \{c + R e^{i\theta} : \theta \in [0, 2\pi]\}$ ($R > 0$) avoiding all finite stars ($|z_m - c| \neq R$), Cauchy's argument principle (`majoranaLogOneForm_circleIntegral_eq_enclosed_card`) evaluates the period to an exact non-negative integer:
$$\oint_{C(c, R)} \omega = \frac{1}{2\pi i}\oint_{C(c, R)} \frac{P_\psi'(z)}{P_\psi(z)}\,\mathrm{d}z = \#\{m \mid |z_m - c| < R\} \in \mathbb{Z}_{\ge 0}.$$
*(Sign convention note: `ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho m z = -(m : ℂ) / (z - rho)` carries an explicit minus sign so its normalized circle integral is `-m`, matching $\zeta$-zero vs. pole conventions; each Majorana star term `(z - stars m)⁻¹` equals `-logarithmicPole (stars m) 1 z`, so its residue is `+1`, and any local multiplicity-$\mu$ factor $(z - \rho)^\mu g(z)$ has residue `+\mu` by negating `LogDerivativeLocalFactorizationBridge.normalized_logDerivative_circleIntegral_eq_neg_natCast_derived`.)*

Because $\oint_{C(z_{m_0}, R)} \omega = +1 \neq 0$ for a small circle isolating a simple puncture $z_{m_0}$, no global holomorphic antiderivative $F : \mathbb{CP}^1 \setminus \{z_1,\dots,z_{2I}\} \to \mathbb{C}$ with $\mathrm{d}F = 2\pi i\,\omega$ can exist (`majoranaLogOneForm_nonexact_of_nonempty`). Thus $[\omega]$ is a nontrivial cohomology class in $H^1_{\mathrm{dR}}(\mathbb{CP}^1 \setminus \{z_1,\dots,z_{2I}\})$. Viewing $P_{\mathrm{hom}}$ as a meromorphic section on $\mathbb{CP}^1$ in the chart $w = 1/z$, $\mathrm{d}\log P_\psi(z)$ acquires a residue of $-(2I - n_\infty)$ at $z = \infty$ (with $n_\infty$ stars at $\infty$ already accounted for as degree deflation), giving global residue balance on $\mathbb{CP}^1$:
$$\sum_{m=1}^{2I - n_\infty} (+1) + \big(-(2I - n_\infty)\big) = 0 \qquad \Longleftrightarrow \qquad \sum_{m=1}^{2I} (+1) + (-2I) = 0.$$

### 4.2 Decoupling Single-State Star Collision from $\pi \pmod{2\pi}$ Berry Monodromy

It is critical **not** to conflate two mathematically distinct phenomena near a triaxial/planar chiral barrier:

1. **Real $2^+_2(\gamma)$ Quartic Star-Collision Threshold (Trivial $0 \pmod{2\pi}$ Phase):**
   Along the static real Bohr $2^+_2(\gamma)$ curve ($\gamma : 0^\circ \to 30^\circ \to 60^\circ$), the $D_2$-symmetric $J = 2$ polynomial takes the biquadratic form $c_2 z^4 + \sqrt{6}\, c_0 z^2 + c_2$ with $(c_0, c_2) = (\sin\gamma, -\cos\gamma / \sqrt{2})$. At the critical triaxial angle $\gamma_c = 30^\circ = \pi/6$, the quartic discriminant
   $$6 c_0^2 - 4 c_2^2 = 0 \qquad \Longleftrightarrow \qquad \frac{c_0^2}{c_2^2} = \frac{2}{3}$$
   vanishes (`triaxial_quartic_equatorial_threshold`), snapping all four Majorana stars onto the equator $|z| = 1$ (`equatorial_fraction`: $1 \to 0$ across $\gamma_c = 30^\circ$). Because the single-state ket $|\psi(\gamma)\rangle \in \mathbb{R}^5$ remains real along a non-degenerate ray, any closed loop in a single real non-degenerate sector has trivial Pancharatnam–Berry phase $0 \pmod{2\pi}$ (and the projector QGT remains smooth right through the star collision, cf. Bruno PRL 2012).

2. **Genuine $\pi \pmod{2\pi}$ Berry / Aharonov–Bohm Monodromy (Two Independent Mechanisms):**
   - **Planar-barrier 2-band diabolical crossing (`chiralDoubletHam2`):** Encircling the planar chiral barrier ($m \to 0$ in the $2 \times 2$ real-symmetric doublet Hamiltonian $H(\theta) = \bar{E} I_2 + r\begin{pmatrix}\cos\theta & \sin\theta \\ \sin\theta & -\cos\theta\end{pmatrix}$) yields yrast eigenstate $|\psi_-(\theta)\rangle = (\sin\tfrac{\theta}{2}, -\cos\tfrac{\theta}{2})^\top$, which undergoes an exact $\mathbb{Z}_2$ sign flip $|\psi_-(\theta + 2\pi)\rangle = -|\psi_-(\theta)\rangle$ while its density projector $P_-(\theta) = |\psi_-(\theta)\rangle\langle\psi_-(\theta)|$ is $2\pi$-periodic (`chiralYrastKet2_add_two_pi`, `chiralYrastProj2_add_two_pi`). For any $L$-step closed partition ($L \ge 2$, uniform $L \ge 3$), the gauge-invariant discrete Pancharatnam loop product satisfies (`berry_pi_diabolical_encirclement_grid`, `chiral_berry_holonomy`)
     $$\prod_{m=0}^{L-1} \langle \psi_m \mid \psi_{m+1} \rangle = -\prod_{m=0}^{L-1} \cos\!\left(\frac{\theta_{m+1} - \theta_m}{2}\right) < 0,$$
     giving exact Berry holonomy $\oint_\gamma \Omega = \pi \pmod{2\pi}$ ($\exp(i\oint_\gamma \Omega) = -1$), saturating the QGT Robertson–Schrödinger inequality $\det g - \tfrac{1}{4}\Omega^2 = 0$.
   - **Equatorial single-star Dirac monopole (`diracMonopoleConn`):** Under Bruno's many-body Aharonov–Bohm decomposition $A_{\mathrm{tot}} = \sum_{m=1}^{2I} A_{\mathrm{mono}}(\theta_m) + A_{\mathrm{corr}}$ (`bruno_j1_aharonov_bohm_decomposition`), each Majorana star carries Dirac-monopole azimuthal connection $A_{\mathrm{mono}}(\theta) = -\frac{1}{2}(1 - \cos\theta)$. Around the equator $\theta = \pi/2$, the single-star loop integral evaluates to
     $$\oint_{\theta=\pi/2} A_{\mathrm{mono}}(\theta)\,\mathrm{d}\phi = 2\pi\left(-\frac{1}{2}\right) = -\pi \equiv \pi \pmod{2\pi}, \qquad \exp\!\left(i\oint_{\theta=\pi/2} A_{\mathrm{mono}}\,\mathrm{d}\phi\right) = -1,$$
     matching the $SU(2)$ double-cover holonomy $(-1)^{2I}$ for half-integer spins (`diabolical_and_equatorial_berry_monodromy_bridge`).

---

## 5. Archetype 3 — The Two Sheets, DeWitt–Peirce Split, Potapov–Ginzburg & Kato–Bruhat

### 5.1 Doubled Krein–Nambu Cover, $\mathrm{Cl}(5,5)$ Bott Factorization & `TripotentFrame`

In Relativistic Hartree–Bogoliubov (RHB) theory and Krein–Nambu space $\mathcal{H} \oplus \mathcal{H}^*$, two commuting involutions (`RelativisticNambuPeirceKreinRHB`) generate four mutually orthogonal complete Peirce projectors:
$$\beta_4 = \mathrm{diag}(1, -1, 1, -1), \qquad \tau_z = \mathrm{diag}(1, 1, -1, -1), \qquad p_{++} + p_{-+} + p_{+-} + p_{--} = 1.$$
At the Clifford level (`Cl44Cl11Periodicity`), the split-signature periodicity isomorphism
$$\mathrm{Cl}(4,4) \mathbin{^{\mathrm{gr}}\otimes} \mathrm{Cl}(1,1) \simeq \mathrm{Cl}(5,5) \simeq \mathrm{Mat}_{32}(\mathbb{R})$$
supplies the Majorana–Weyl chiral Peirce projectors $P_\pm = \frac{1}{2}(1 \pm \Gamma_n)$ (`majoranaProj n (±1)`), while complex-to-real doubling `doubledReal` carries the Krein–para-Kähler split-quaternion structure $(J_{\mathrm{doubled}}^2 = -1,\; K_{\mathrm{para}}^2 = +1)$.

For any associative ring $A$ and orthogonal idempotent pair $P_+, P_- \in A$ ($P_+^2 = P_+$, $P_-^2 = P_-$, $P_+ P_- = P_- P_+ = 0$), setting $P_0 = 1 - P_+ - P_-$ defines a `TripotentFrame` with tripotent $J = P_+ - P_-$ ($J^3 = J$), inducing the 5-graded Peirce decomposition (`FiveGradedSplit55TripotentAndSuperPoincare`):
$$A = \underbrace{P_+ A P_-}_{\mathrm{grade}_{+2}} \;\oplus\; \underbrace{(P_+ A P_0 + P_0 A P_-)}_{\mathrm{grade}_{+1}} \;\oplus\; \underbrace{(P_+ A P_+ + P_0 A P_0 + P_- A P_-)}_{\mathrm{grade}_0\text{ (DeWitt bosonic body)}} \;\oplus\; \underbrace{(P_0 A P_+ + P_- A P_0)}_{\mathrm{grade}_{-1}} \;\oplus\; \underbrace{P_- A P_+}_{\mathrm{grade}_{-2}}.$$

Two complementary instantiations of this split organize the Nambu–Dirac RHB Hamiltonian $H_{\mathrm{RHB}}$ (`rhbBlock4`):

1. **Two-Sheet Nambu Particle/Hole Split (`ChiralPeirceSystem`, $P_0 = 0$):**
   Taking $P_+ = \frac{1 + \tau_z}{2} = p_{++} + p_{-+}$ (particle sheet, $E > 0$) and $P_- = \frac{1 - \tau_z}{2} = p_{+-} + p_{--}$ (hole sheet, $E < 0$) yields `ChiralPeirceSystem` (`DeWittPeirceSuperalgebra`). Every operator splits uniquely as $X = \mathrm{body}(X) + \mathrm{soul}(X)$ (`dewitt_split`), where:
   - $\mathrm{body}(H_{\mathrm{RHB}}) = P_+ H_{\mathrm{RHB}} P_+ + P_- H_{\mathrm{RHB}} P_-$ contains the **entire** single-particle mean field $(h_{\mathrm{mf}}, -h_{\mathrm{mf}}^*)$, i.e., $(M + S,\; V - \lambda,\; \mathrm{sp})$;
   - $\mathrm{soul}(H_{\mathrm{RHB}}) = P_+ H_{\mathrm{RHB}} P_- + P_- H_{\mathrm{RHB}} P_+$ (`soul_LR + soul_RL`) is index-2 nilpotent on each chiral corner (`soul_LR_sq_zero`, `soul_RL_sq_zero`) and contains the **entire** anomalous HFB pairing gap $\Delta = \langle c c \rangle$ (blocks $\Delta_{++}, \Delta_{+-}, \Delta_{-+}, \Delta_{--}$, with even-parity $0^+$ pairing satisfying $\Delta_{+-} = \Delta_{-+} = 0$ by `pairing_even_parity_offdiag_zero`), with zero leakage into the body sector.

2. **Three-Sector Dirac–Nambu `nambu4TripotentFrame` ($P_+ = p_{++}$, $P_0 = p_{-+} + p_{+-}$, $P_- = p_{--}$):**
   Selecting the extreme upper-particle projector $P_+ = p_{++}$ and lower-hole projector $P_- = p_{--}$ leaves $P_0 = p_{-+} + p_{+-}$ (`peirce4_complete`). In this 5-graded frame, $\mathrm{grade}_{\pm 2}$ isolates the parity-odd cross-sheet coupling $\Delta_{+-}$ ($\Delta_{+-}^*$), $\mathrm{grade}_{\pm 1}$ isolates the Dirac upper/lower doorway couplings ($\mathrm{sp}, \Delta_{++}, \Delta_{--}$), and $\mathrm{grade}_0$ holds the diagonal core (`M+S, V-λ` and $\Delta_{-+}$). Thus `rhbBlock4` exhibits both the 2-sheet Nambu particle/hole body–soul split and the 5-graded Dirac doorway hierarchy.

### 5.2 DeWitt Positive-Cone Metric and Potapov–Ginzburg Compactification

On the Iwasawa $KAN$ positive cone $\mathcal{P}_+ = \{V = N^\dagger A^2 N\}$ (`IwasawaKANPositiveConeDeWitt`), the compact factor $K$ drops out (`coneOf_kan_eq_an`) and the $A$-frame pullback velocity $Y = A^{-1}\dot{\mathfrak{n}}^\dagger A + 2\dot{\mathfrak{a}} + A\dot{\mathfrak{n}} A^{-1}$ for $GL(2,\mathbb{C})$ (`kanPullbackY2`) satisfies the exact DeWitt quadratic form identity (`kanPullbackY2_poincare_dewitt`, `dewittQuad2_eq_neg_two_det`):
$$(\operatorname{Tr} Y)^2 - \operatorname{Tr}(Y^2) = 2\det(Y) = 2\Big(\mathrm{d}\varphi^2 - \big(\mathrm{d}\chi^2 + e^{2\chi}|\mathrm{d}\zeta|^2\big)\Big).$$
The opposite signs cleanly separate the 1D conformal Weyl ray $\mathrm{d}\varphi^2$ ($\mathrm{Tr}\,Y = 2\,\mathrm{d}\varphi$) from the 3D hyperbolic Poincaré sheet $\mathbb{H}^3$ with metric $\mathrm{d}\chi^2 + e^{2\chi}|\mathrm{d}\zeta|^2$.

Let $P$ be a self-adjoint projector ($P^2 = P$, $P^\star = P$), $Q = 1 - P$, and $Z_P = 2P - 1$ (`cartanZ P`) the indefinite Krein metric signature. Whenever $Qg + P$ is invertible, the **Potapov–Ginzburg Möbius transform** (`PlatonicMissingLinkBridge.pgTransform`, `CausalPosetOperatorEngine.potapov_ginzburg`)
$$\mathrm{PG}_P(g) = (Pg + Q)(Qg + P)^{-1}$$
establishes an exact algebraic equivalence (`pg_isometry_iff_krein_isometry`):
$$\mathrm{PG}_P(g)^\star\,\mathrm{PG}_P(g) = 1 \quad\Longleftrightarrow\quad g^\star Z_P g = Z_P.$$
Noncompact Krein boosts $g(\phi) \in U(M, M)$ (whose operator norm grows exponentially as $\|g(\phi)\|_2 = e^{|\phi|}$) are mapped bijectively onto the unitary boundary of the compact operator unit ball ($\|U\|_2 = 1$), while $Z_P$-contractions ($g^\star Z_P g \le Z_P$) are squashed strictly inside the unit ball ($\|U\|_2 < 1$).

### 5.3 Kato–Bruhat Fermi-Surface Sheet Touching

For two projections $P, Q$ (e.g., two Bogoliubov/Fermi-surface sheets rotated by angle $\theta$), define $B = P + Q - 1$ (`sumOp`) and Kato's overlap operator (`katoUpsilon`, `TwoIdempotentModularCutting.upsilon`):
$$\Upsilon(P, Q) = PQ + (1 - Q)(1 - P) = (P + Q - 1)^2 = 1 - (P - Q)^2.$$
Given a Halmos three-part certificate `HalmosDecomposition P Q` ($P_0 + P_1 + P_2 = 1$), `P₀` spans $(\mathrm{ran}\,P \cap \ker Q) \oplus (\ker P \cap \mathrm{ran}\,Q)$ and satisfies $P_0 \Upsilon = 0$ (`horizon_mul_upsilon_eq_zero`). Whenever $P_0 \neq 0$ (equivalently $\lambda_{\min}(\Upsilon) \to 0$, e.g. $\lambda_{\min}(\Upsilon) = \cos^2(\theta/2) \to 0$ as $\theta \to \pi$), $\Upsilon$ fails to be invertible (`¬ IsUnit (katoUpsilon P Q)` by `horizon_nonzero_not_isUnit_upsilon`), marking a **Kato–Bruhat horizon crossing** where Longo's modular cutting operator $P \Upsilon^{-1} Q = P B^{-1}$ (`longo_modular_cutting_link`) becomes singular.

---

## 6. Archetype 4 — Projective & Holographic Nuclear Encoding

### 6.1 Projective Bulk-to-Boundary Correspondence

Under the homogenized Borel–Weil map (`majoranaHomogPoly`), scaling both the bulk spin-$I$ ket $\psi \mapsto c\psi$ ($c \in \mathbb{C}^\times$) and the boundary homogeneous coordinate $(u,v) \mapsto (\lambda u, \lambda v)$ ($\lambda \in \mathbb{C}^\times$) yields (`majoranaHomogPoly_projective_scaling`):
$$P_{\mathrm{hom}}(c\psi; \lambda u, \lambda v) = c\,\lambda^{2I}\, P_{\mathrm{hom}}(\psi; u, v).$$
Hence the boundary zero divisor $D_\psi \subset \mathbb{CP}^1$ depends only on the bulk projective ray $[\psi] \in \mathbb{P}(\mathbb{C}^{2I+1})$ and the boundary projective points $[u:v] \in \mathbb{CP}^1$. Abstractly, for any linear bulk-to-boundary encoder $E : \mathrm{Bulk} \to \mathrm{Boundary}$ and decoder $D : \mathrm{Boundary} \to \mathrm{Bulk}$ satisfying boundary consistency $E \circ D = \mathrm{id}$ (`BoundaryReconstruction`), the composite $D \circ E$ is an idempotent bulk projector (`reconstruction_idempotent`), giving the canonical splitting $\mathrm{Bulk} \cong \mathrm{Boundary} \times \ker E$ (`splitEquiv`) and faithful boundary-operator lift $A \mapsto D A E$ (`liftOperator_injective`). Full bulk recovery $D \circ E = \mathrm{id}$ holds if and only if $\ker E = 0$ (`full_reconstruction_iff_injective`).

### 6.2 Permutation- and $O(3)$-Invariant 3D Aplanarity and Chiral Rotor Readout

To reconstruct genuine 3D rotating nuclear chirality from the unordered boundary star constellation $\{\mathbf{n}_1, \dots, \mathbf{n}_M\} \subset S^2$ ($M = 2I$), define the **3D Majorana aplanarity** (`Pr134ChiralTriadMajoranaBridge.majoranaAplanarity`, `majoranaAplanarityNormalized`, and `MajoranaQGTDiagnostics.majorana_aplanarity`):
$$\mathcal{A}(\mathbf{n}_1,\dots,\mathbf{n}_M) := \sum_{i,j,k=1}^{M} \big[\mathbf{n}_i \cdot (\mathbf{n}_j \times \mathbf{n}_k)\big]^2 = 6 \sum_{1 \le i < j < k \le M} \big[\mathbf{n}_i \cdot (\mathbf{n}_j \times \mathbf{n}_k)\big]^2, \qquad \chi_{\mathrm{Maj}} := \frac{1}{M^3}\,\mathcal{A}(\mathbf{n}_1,\dots,\mathbf{n}_M).$$
By the Lagrange / Gram determinant identity (`chiralDet3_sq_eq_gram3_det`, lifted to the constellation sum in `majoranaAplanarity_eq_sum_gram3_det`),
$$\big[\mathbf{a} \cdot (\mathbf{b} \times \mathbf{c})\big]^2 = \det \begin{pmatrix} \mathbf{a}\cdot\mathbf{a} & \mathbf{a}\cdot\mathbf{b} & \mathbf{a}\cdot\mathbf{c} \\ \mathbf{b}\cdot\mathbf{a} & \mathbf{b}\cdot\mathbf{b} & \mathbf{b}\cdot\mathbf{c} \\ \mathbf{c}\cdot\mathbf{a} & \mathbf{c}\cdot\mathbf{b} & \mathbf{c}\cdot\mathbf{c} \end{pmatrix} = \det G(\mathbf{a}, \mathbf{b}, \mathbf{c}),$$
$\mathcal{A}$ and $\chi_{\mathrm{Maj}}$ satisfy:
1. **$\mathfrak{S}_M$ permutation invariance** (`majoranaAplanarity_perm_invariant`) — independent of star labeling;
2. **$O(3)$ / $SO(3)$ invariance and parity evenness** (`majoranaAplanarity_orth_invariant`, `majoranaAplanarity_neg`) — depends exclusively on pairwise Euclidean inner products $\mathbf{n}_a \cdot \mathbf{n}_b$;
3. **Exact coplanarity characterization** (`majoranaAplanarity_eq_zero_iff_all_det_zero`, `majoranaAplanarity_eq_zero_iff_planar`) — $\mathcal{A} = 0$ (and $\chi_{\mathrm{Maj}} = 0$) if and only if all stars lie on a single great circle (e.g., axial $K=0$ and triaxial equatorial square $\gamma = 60^\circ$), and $\mathcal{A} > 0$ whenever any triple is non-coplanar (`majoranaAplanarity_pos_iff_nonplanar`);
4. **Exact Platonic benchmarks** (`regularTetrahedron4_aplanarity`, `regularOctahedron6_aplanarity`):
   - Regular tetrahedron ($M = 4$): $\mathcal{A} = \frac{128}{9}$, $\chi_{\mathrm{Maj}} = \frac{2}{9} > 0$;
   - Regular octahedron ($M = 6$): $\mathcal{A} = 48$, $\chi_{\mathrm{Maj}} = \frac{2}{9} > 0$.

In the parameter-free $^{134}\mathrm{Pr}$ $(+\kappa, -\kappa)$ triaxial particle–hole rotor (`pr134_chiral_doublet_gb10.jl`, $I = 13, 14, 15$), dynamical **intermediate-axis dominance** ($\langle I_1^2 \rangle > \langle I_2^2 \rangle, \langle I_3^2 \rangle$) tilts the total angular-momentum vector out of all principal planes into 3D chiral geometry, which manifests on the $\mathbb{CP}^1$ boundary as strictly positive 3D Majorana aplanarity $\chi_{\mathrm{Maj}} > 0$ (`!is_planar`), whereas planar limits collapse to $\chi_{\mathrm{Maj}} = 0$.

---

## 7. Honest Scope Boundary

Following the scope-honesty contract of [`docs/GEOMETRIC_HYDRODYNAMICS.md`](GEOMETRIC_HYDRODYNAMICS.md), we distinguish three epistemic levels explicitly:

| Epistemic Layer | What Is Established | What Is **Not** Established |
|---|---|---|
| **Lean 4 Kernel (`mathlib v4.36.0`)** | Exact finite-dimensional algebraic, complex-analytic, and geometric theorems using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`): Vieta factorization & $SU(2)$ Möbius chordal invariance; closedness, integer circle periods, residue $+1$/$+\mu$, and non-exactness of `majoranaLogOneForm`; 2-band `chiralDoubletHam2` $\pi \pmod{2\pi}$ Pancharatnam holonomy, equatorial Dirac monopole flux $-\pi$, and $\gamma_c = 30^\circ$ quartic threshold; `nambu4TripotentFrame` & `ChiralPeirceSystem` body/soul decomposition of `rhbBlock4`; `2 × 2` Iwasawa $KAN$ DeWitt $\mathbb{H}^3$ metric split; Potapov–Ginzburg $\mathrm{PG}_P$ unitarity equivalence; Halmos–Kato horizon non-invertibility (`P₀ ≠ 0 → ¬ IsUnit Υ`); homogeneous projective scaling of $P_{\mathrm{hom}}$; Gram determinant identity $\det G = (\mathbf{a}\cdot(\mathbf{b}\times\mathbf{c}))^2$; and exact Platonic aplanarity values ($128/9$, $48$). | An infinite-dimensional $C^*$-algebra / Hilbert-space spectral theorem constructing `HalmosDecomposition` for arbitrary unbounded operators; a continuum de Rham sheaf cohomology library on arbitrary Riemann surfaces; a formal derivation of relativistic nuclear DFT or AdS/CFT holography from continuum quantum field theory; or a machine-checked extraction map proving every floating-point Julia routine satisfies every Lean hypothesis. |
| **Numerical Julia Suite (`ge64-model`)** | Machine-precision (`1e-12`–`1e-15`) verification across $J \in \{1/2, 1, 3/2, 2, 3\}$ and $I \in \{13, 14, 15\}$, live $^{64}\mathrm{Ge}$ $SO(2M)$ HFB and $^{134}\mathrm{Pr}$ $(+\kappa,-\kappa)$ PRM models: divisor factorization with $n_\infty > 0$ degree deflation, trapezoidal contour residues (+ loud failure on-pole), $\gamma = 0^\circ \to 30^\circ \to 60^\circ$ star-collision sweep decoupled from $\pi \pmod{2\pi}$ QGT-saturated Berry holonomy, HFB mean-field vs. pairing body/cross-talk separation, Potapov–Ginzburg compactification, $\lambda_{\min}(\Upsilon) = \cos^2(\theta/2) \to 0$ horizon crossing, and $\chi_{\mathrm{Maj}} > 0$ under intermediate-axis dominance. | Exact symbolic/real-arithmetic equality without floating-point rounding error, or exhaustive verification over all nuclear mass tables and parameter regimes beyond the tested $^{64}\mathrm{Ge}$ and $^{134}\mathrm{Pr}$ runs. |
| **Physical Interpretation** | Identifying the $2I$ Majorana punctures with celestial-sphere holography, the $P_+ \oplus P_0 \oplus P_-$ split with DeWitt body/soul supermanifolds, and the $\lambda_{\min}(\Upsilon) \to 0$ Kato–Bruhat singularity with a bulk horizon. | A physical claim of spacetime holography, quantum gravity, or experimental confirmation beyond the mathematical/numerical models cited (`MajoranaSpinCoherentVietaBridge`, `RelativisticNambuPeirceKreinRHB`, `Pr134ChiralTriadMajoranaBridge`, and `ge64-model`). |
