# Relativistic FMD proposal: frozen source transcription

Source: user message supplied on 2026-12-03 in the GitHub formalization task.
This is a transcription preserving the prose and mathematical claims; Markdown
escape sequences are not certified as a byte-identical message export.
The following is source material to audit, not a statement of accepted physics
or Lean coverage. The atomic disposition is recorded in
`RELATIVISTIC_FMD_DIRAC_CONTRACT.md`; corrections and references are in
`RELATIVISTIC_FMD_PHYSICS_AUDIT.md`. The message's closing choice prompt belongs
to the supplied source and is not a request from the implementation.

---

**Yes—this Fermionic Molecular Dynamics (FMD) and UCOM model can be upgraded to a relativistic Dirac-like formulation** by replacing the non-relativistic kinetic energy with a linearized Dirac Hamiltonian, upgrading the Gaussian wave packets to boosted 4-component Dirac spinors, and introducing a Lorentz-contracted width tensor with proper-time dilation .

**1. "Taking the Square Root": Linearizing the Kinetic Energy**

In your current model, the one-body kinetic energy is the non-relativistic operator \\(\hat{T} = \frac{\hat{\mathbf{p}}^2}{2m}\\), which yields analytical matrix elements between Gaussian packets .

- **Why a direct square root is avoided.** Replacing \\(\\^{T}\\) directly with the relativistic square-root (Salpeter) operator \\(\\hat{T}\\_{\text{rel}} = \sqrt{\hat{\mathbf{p}}^2 c^2 + m^2 c^4} - mc^2\\) is nonlocal in position space and destroys the closed-form Gaussian integrals that make FMD computationally tractable .
- **Dirac linearization.** Instead, taking the matrix square root of \\(E^2 = \mathbf{p}^2 c^2 + m^2 c^4\\) yields the first-order **Dirac single-particle Hamiltonian**:\
  \\(\\^{h}\\_{D}=c\\,\mathbfit{\alpha }\cdot \\^{\mathbf{p}}+\beta mc^{2}\\)\
  Because \\(\hat{\mathbf{p}} = -i\hbar\nabla\\) remains linear, all kinetic matrix elements \\(\langle a_k \mathbf{b}\\_k \vert{} \hat{h}\\_D \vert{} a_l \mathbf{b}\\_l \rangle\\) still evaluate analytically in closed form .

**2. Upgrading the FMD Wave Packet to 4-Component Spinors**

Currently, each single-particle state \\(\vert{}q\rangle\\) is a superposition of spherical Gaussians with complex shift \\(\mathbf{b}\\_{i}\\) (encoding mean position \\(\mathbf{r}\\_{i}\\) and momentum \\(\mathbf{p}\\_{i}\\)) coupled to a 2-component Pauli spinor \\(\vert{}\chi_i^\uparrow, \chi_i^\downarrow\rangle\\) .

- **Boosted Dirac bispinor.** Replace the 2-component spinor with a **4-component Dirac spinor** boosted to the packet's relativistic momentum \\(\mathbf{p}\\_i = \gamma_i m \mathbf{v}\\_i\\) :\
  \\(\langle \mathbf{x}|{}q\rangle =\sum \_{i}c\_{i}\exp \left\{-\frac{1}{2}(\mathbf{x}-\mathbf{b}\_{i})^{T}\mathbf{A}\_{i}^{-1}(\mathbf{x}-\mathbf{b}\_{i})\right\}\otimes \sqrt{\frac{E\_{i}+mc^{2}}{2mc^{2}}}\left(\begin{matrix}\chi \_{i}\\\ \frac{c\,\mathbfit{\sigma }\cdot \mathbf{p}\_{i}}{E\_{i}+mc^{2}}\chi \_{i}\end{matrix}\right)\otimes |{}\xi \rangle \\)
- **Automatic spin-orbit physics.** The lower two spinor components (\\(\propto \boldsymbol{\sigma}\cdot\mathbf{p}\\_i\\)) couple momentum and spin automatically, naturally generating the nuclear spin-orbit interaction that otherwise requires explicit or phenomenological spin-orbit terms in non-relativistic FMD .

**3. Incorporating Lorentz Contraction and Time Dilation**

A scalar Gaussian width \\(a\\_{i}\\) is spherically symmetric and violates special relativity when a nucleon or nucleus moves at relativistic speeds .

- **Lorentz contraction via a width tensor.** Promote the scalar width \\(a\\_{i}\\) to a **\\(3 \times 3\\) complex covariance tensor \\(\mathbf{A}\\_{i}\\)** . For a wave packet moving with velocity \\(\mathbf{v}\\_{i}\\) and Lorentz factor \\(\gamma_i = (1 - v_i^2/c^2)^{-1/2}\\), contract the width along the direction of motion \\(\\^{\mathbf{v}}\\_{i}\\):\
  \\(\mathbf{A}\_{i}=a\_{\perp }\left(\mathbf{I}-\^{\mathbf{v}}\_{i}\^{\mathbf{v}}\_{i}^{T}\right)+a\_{\parallel }\^{\mathbf{v}}\_{i}\^{\mathbf{v}}\_{i}^{T},\qquad a\_{\parallel }=\frac{a\_{\perp }}{\gamma \_{i}^{2}}\\)\
  Because the Gaussian exponent scales as \\((\Delta x)^2 / a\\), dividing \\(a\\_{\parallel }\\) by \\(\gamma \\_{i}^{2}\\) shrinks the spatial width \\(\sigma_\parallel = \sqrt{\text{Re}(a_\parallel)}\\) by \\(1/\gamma_i\\).
- **Time dilation in the equations of motion.** In time-dependent FMD, the equations of motion for the variational parameters \\(\{\mathbf{b}\\_i(t), \mathbf{A}\\_i(t), \chi_i(t)\}\\) come from the time-dependent variational principle \\(\delta \int dt \, \langle Q(t) \vert{} i\hbar \partial_t - \hat{H} \vert{} Q(t) \rangle = 0\\). Rewriting the single-particle phase and dispersion in terms of each packet's **proper time** \\(d\tau_i = dt / \gamma_i\\) slows down internal phase oscillations (\\(\propto m c^2 \tau_i / \hbar\\)) and wave-packet spreading (\\(\.{\mathbf{A}}\\_{i}\\)) by \\(1/\gamma_i\\) in the lab frame.
- **Relativistic center-of-mass projection.** Replace the non-relativistic center-of-mass kinetic subtraction \\(\\^{T}\\_{\text{cm}}\\) and Galilean momentum projection with Lorentz boosts and Poincaré-invariant mass minimization \\(M = \sqrt{E^2 - \mathbf{P}^2 c^2}/c^2\\) .

**4. Adapting UCOM and Two-Body Interactions**

Your current interaction uses the non-relativistic Argonne V18 potential transformed by central and tensor UCOM operators \\(\underset{\sim}{C} = \underset{\sim}{C}\\_\Omega \underset{\sim}{C}\\_r\\) fitted to sums of Gaussians .

- **Lorentz-covariant meson-exchange channels.** To stay compatible with Dirac spinors, replace the static potential \\(V\\_{NN}\\) with relativistic scalar (\\(\sigma \\)-like, \\(\beta_1 \beta_2\\)) and vector (\\(\omega \\)-like, \\(\gamma_1^\mu \gamma\\_{2\mu}\\)) interactions parameterized by sums of Gaussians .
- **No-sea projection.** When minimizing the energy of the antisymmetrized Slater determinant \\(\vert{}Q\rangle\\) (), restrict the single-particle basis to positive-energy Dirac spinors (the *no-sea approximation*) or apply an Exact Two-Component (X2C) Foldy-Wouthuysen decoupling so the variational search does not collapse into negative-energy Dirac-sea states.

Would you like to focus next on:

- Deriving the **explicit analytical Gaussian matrix elements** for the Dirac kinetic operator \\(\\^{h}\\_{D}\\) with the contracted width tensor \\(\mathbf{A}\\_{i}\\)
- Writing out the **time-dependent variational equations of motion** with proper-time dilation \\(d\tau = dt/\gamma\\)
- Structuring the **relativistic two-body scalar/vector interaction** to replace \\(V\\_{\text{UCOM}}\\)

Let me know which part you'd like to build out first.
