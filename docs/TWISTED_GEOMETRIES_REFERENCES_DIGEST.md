# Twisted Geometries: Digest and Lean 4 Formalization of the Six Cited References

**Lean 4 Owner Module:** [TwistedGeometriesSU2SpinorBridge.lean](file:///home/goutev/repos/info-geometry-lean/lean/InfoGeometry/Twistor/TwistedGeometriesSU2SpinorBridge.lean)

---

## 1. Paper-by-Paper Digest & Formalization Map

### [1] L. Freidel & S. Speziale (2010), *Twisted geometries: A geometric parametrisation of SU(2) phase space*, Phys. Rev. D 82, 084040 ([arXiv:1001.2748](https://arxiv.org/abs/1001.2748))
- **Core Content:** Parametrizes the link cotangent bundle $T^*\mathrm{SU}(2)$ away from zero area by two unit normals $N, \widetilde N \in S^2$ (lifted to Hopf sections $n, \tilde n \in \mathrm{SU}(2)$ acting on $e_3$), a positive area $j > 0$, and an extrinsic twist angle $\xi \in S^1$, via $h = n\,e^{-i\xi\sigma_3/2}\,\tilde n^\dagger$. Changing the Hopf sections $(n, \tilde n) \mapsto (n e^{-i\alpha\sigma_3/2}, \tilde n e^{-i\tilde\alpha\sigma_3/2})$ shifts $\xi \mapsto \xi - \alpha + \tilde\alpha$, preserving $h$, $N$, and $\widetilde N$.
- **Lean 4 Declarations:**
  - `pauliMat`, `IsSU2`, `su2_entries_form`, `su2_conj_pauliMat`, `su2AdjointVec_normSq`, `su2AdjointVec_dot`, `su2AdjointVec_mul`
  - `su2DiagRot`, `fsHolonomy`, `freidel_speziale_holonomy_transport`, `freidel_speziale_hopf_gauge_invariance`

### [2] C. Rovelli & S. Speziale (2010), *On the geometry of loop quantum gravity on a graph*, Phys. Rev. D 82, 044018 ([arXiv:1005.2927](https://arxiv.org/abs/1005.2927))
- **Core Content:** Interprets the semiclassical phase space on a spin-network graph $\Gamma$ as discrete **twisted geometries**: polyhedra dual to vertices are glued along faces with **unique matched area** ($\|X\| = \|\widetilde X\|$) and transport $h \widetilde X = -X$, **without requiring face-shape matching** across adjacent polyhedra. Regge calculus sits as the constrained submanifold where face shapes also match; off-shell states carry discontinuous metrics / torsion degrees of freedom parameterized by $\xi$.
- **Lean 4 Declarations:**
  - `TwistedGeometryGraph`, `twistedGeometryGraph_node_spinor_closure`
  - `regularTet`, `foldedKiteTet`, `twisted_geometry_area_match_without_shape_match` (explicit proof that identical closed face areas do not determine dihedral inner products or diagonals)

### [3] E. Bianchi, P. Donà & S. Speziale (2011), *Polyhedra in loop quantum gravity*, Phys. Rev. D 83, 044035 ([arXiv:1009.3402](https://arxiv.org/abs/1009.3402))
- **Core Content:** Develops the geometric/symplectic phase space $\mathcal{P}_F$ of closed convex polyhedra with $F$ faces parameterized by face-normal vectors $\mathbf{A}_f \in \mathbb{R}^3$ satisfying closure $\sum_{f=1}^F \mathbf{A}_f = 0$ (Kapovich–Millson bending variables and dihedral angles on $4$-valent tetrahedra).
- **Lean 4 Declarations:**
  - `tetrahedron_closure_dot_sum` ($\sum_{k=1}^3 \mathbf{A}_0 \cdot \mathbf{A}_k = -\|\mathbf{A}_0\|^2$)
  - `tetrahedron_kapovich_millson_bending` ($\|\mathbf{A}_0 + \mathbf{A}_1\|^2 = \|\mathbf{A}_2 + \mathbf{A}_3\|^2$)
  - `twisted_geometry_area_match_without_shape_match`

### [4] E. R. Livine & J. Tambornino (2012), *Spinor Representation for Loop Quantum Gravity*, J. Math. Phys. 53, 012503 ([arXiv:1105.3385](https://arxiv.org/abs/1105.3385))
- **Core Content:** Replaces Hopf sections and angle coordinates with $2$-component spinors $|z\rangle \in \mathbb{C}^2$ on each half-edge, projecting to $3$-vectors $V(z)_a = \frac{1}{2}\langle z | \sigma_a | z\rangle$ via $|z\rangle\langle z| = \frac{1}{2}\|z\|^2 I_2 + V(z)\cdot\sigma$, expressing SU(2) closure as $\sum_f |z_f\rangle\langle z_f| = (\frac{1}{2}\sum_f \|z_f\|^2) I_2$, and reconstructing the SU(2) holonomy $g(z,\tilde z) = \|z\|^{-2}(|z]\langle\tilde z| - |z\rangle[\tilde z|)$.
- **Lean 4 Declarations:**
  - `Spinor`, `spinorInner`, `spinorSymp`, `dualSpinor`, `ketBra`
  - `spinor_ketBra_completeness`, `ketBra_eq_scalar_add_pauliMat`, `spinorVec_normSq`, `spinorVec_dual`, `spinorVec_phase_invariant`, `spinorVec_su2_equivariant`, `spinor_fierz_dot_product`
  - `spinorHolonomy`, `livine_tambornino_holonomy_from_spinors`, `spinor_closure_iff_vector_closure`

### [5] L. Freidel & S. Speziale (2010), *From twistors to twisted geometries*, Phys. Rev. D 82, 084041 ([arXiv:1006.0199](https://arxiv.org/abs/1006.0199))
- **Core Content:** Lifts twisted geometries from $T^*\mathrm{SU}(2)$ to the Lorentzian cotangent bundle $T^*\mathrm{SL}(2,\mathbb{C})$ using pairs of twistors $Z = (\omega, \pi) \in \mathbb{C}^2 \times \mathbb{C}^2$ at link endpoints, defining the complex area/scale invariant $[\omega|\pi\rangle$, primary helicity $\operatorname{Re}\langle\pi|\omega\rangle$, and reconstructing the $\mathrm{SL}(2,\mathbb{C})$ holonomy $h = ([\omega|\cdot\rangle \tilde\pi - [\pi|\cdot\rangle \tilde\omega)/[\omega|\pi\rangle$ whose $\det h = 1$ condition is equivalent to area matching $[\tilde\omega|\tilde\pi\rangle = [\omega|\pi\rangle$.
- **Lean 4 Declarations:**
  - `Twistor2`, `twistorAreaScalar`, `twistorHelicity`, `spinorSymp_sl2_invariant`
  - `twistorHolonomy`, `twistorHolonomy_mulVec_omega`, `twistorHolonomy_mulVec_pi`, `twistorHolonomy_det`, `twistorHolonomy_isSL2C_iff`

### [6] S. Speziale & W. M. Wieland (2012), *The twistorial structure of loop-gravity transition amplitudes*, Phys. Rev. D 86, 124023 ([arXiv:1207.6348](https://arxiv.org/abs/1207.6348))
- **Core Content:** Imposes linear simplicity constraints $\omega = -\frac{\gamma + i}{2} J\pi$ (vanishing primary helicity $\operatorname{Re}\langle\pi|\omega\rangle = 0$ with Barbero–Immirzi area phase $[\omega|\pi\rangle = (\gamma + i)\|\pi\|^2/2$) on twistor pairs; shows that the Barbero–Immirzi parameter $\gamma$ cancels identically inside $h(Z,\widetilde Z)$, collapsing the $\mathrm{SL}(2,\mathbb{C})$ twistor holonomy to an $\mathrm{SU}(2)$ twisted-geometry holonomy.
- **Lean 4 Declarations:**
  - `SatisfiesLinearSimplicity`, `twistorHelicity_zero_of_simplicity`, `twistorAreaScalar_of_simplicity`, `twistorAreaScalar_barbero_immirzi`
  - `speziale_wieland_simplicity_reduces_to_su2`

---

## 2. Explicit Scope Boundary

- **Proved in Lean 4:** Exact $2\times 2$ matrix-group identities (`IsSU2`, `IsSL2C`, $\mathrm{SU}(2)\to\mathrm{SO}(3)$), spinor/Pauli Fierz identities, spinor/holonomy reconstructions, finite-graph closure equivalences, explicit $F=4$ shape-mismatch obstruction, and twistor $\mathrm{SL}(2,\mathbb{C})\to\mathrm{SU}(2)$ reduction under linear simplicity.
- **Outside scope (not claimed here):** Quantum spin-foam EPRL vertex amplitude asymptotics, full Hamiltonian symplectic Poisson brackets on $T^*\mathrm{SL}(2,\mathbb{C})$, and Minkowski's existence/uniqueness theorem for convex polyhedra of arbitrary face count $F > 4$.
