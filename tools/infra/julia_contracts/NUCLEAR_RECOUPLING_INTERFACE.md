# Nuclear Recoupling Interface: J-Scheme to m-Scheme FCI & Validation Gates

This document records the algebraic conventions used by `SU2SpinNetwork.jl` and
`NuclearRecouplingInterface.jl` when constructing a finite bitmask FCI Hamiltonian.
The implementation uses `Float64` matrix elements and is a small-system numerical
reference, not an exact-arithmetic or scalable nuclear solver.

The tests exercise four finite-model consistency gates. Passing them does not by
itself verify the implementation in Lean, establish a physical interaction, or
validate a nuclear prediction. Lean specification and implementation correspondence
remain separate proof obligations.

## 1. J-Scheme to m-Scheme Two-Body Conventions
Orbitals are grouped into spherical shells `s` with angular momentum $j_s$ (`twice_j`),
each containing $2j_s + 1$ single-particle orbitals `Orbital(s, 2j_s, 2m)`.

Normalized antisymmetrized (NAS) two-body states are:
$$|ab; J M\rangle_{\text{NAS}} = \mathcal{N}_{ab} \sum_{m_a, m_b} \langle j_a m_a; j_b m_b \mid J M \rangle \, c^\dagger_{a m_a} c^\dagger_{b m_b} |0\rangle, \qquad \mathcal{N}_{ab} = \frac{1}{\sqrt{1 + \delta_{ab}}}.$$
By fermion exchange and Clebsch–Gordan symmetry:
- Same-shell Pauli exclusion: $|aa; J M\rangle_{\text{NAS}} = 0$ for odd $J$ ($2j_a$ odd), so $V^{\text{NAS}, J}_{aa, cd} = 0$ whenever $J$ is odd.
- Shell exchange symmetry: $V^{\text{NAS}, J}_{ba, cd} = (-1)^{j_a + j_b - J + 1} V^{\text{NAS}, J}_{ab, cd}$.
- Hermiticity: $V^{\text{NAS}, J}_{cd, ab} = \overline{V^{\text{NAS}, J}_{ab, cd}}$.

Decoupling into the antisymmetrized m-scheme 4-tensor for $H = \sum_p \varepsilon_p c^\dagger_p c_p + \frac{1}{4}\sum_{pqrs} V_{pqrs} c^\dagger_p c^\dagger_q c_s c_r$:
$$V_{pqrs} = \frac{1}{\mathcal{N}_{a_p b_q}\,\mathcal{N}_{c_r d_s}} \sum_{J, M} \langle j_p m_p; j_q m_q \mid J M \rangle \langle j_r m_r; j_s m_s \mid J M \rangle \, V^{\text{NAS}, J}_{a_p b_q, c_r d_s}.$$

## 2. Pandya Particle–Hole Recoupling Transform
In unnormalized coupled convention $\bar{V}^J_{ab,cd} = (\mathcal{N}_{ab}\mathcal{N}_{cd})^{-1} V^{\text{NAS}, J}_{ab,cd}$, the particle–hole Pandya matrix element is evaluated using `SU2SpinNetwork.wigner6j`:
$$V^{\text{ph}, J'}_{ab, cd} = -\sum_J (2J + 1) \begin{Bmatrix} j_a & j_d & J \\ j_c & j_b & J' \end{Bmatrix} \bar{V}^{\text{pp}, J}_{ad, cb}.$$

## 3. Four Finite-Model Numerical Consistency Gates
The test suite checks these properties on the stated small model spaces, using
floating-point tolerances; it does not certify every possible input tensor:
1. **Hermiticity**: $H = H^\dagger$ (including rejection of selected non-Hermitian or Pauli-violating inputs; matrix residuals are checked numerically).
2. **Particle-number conservation**: $[H, \hat{N}] = 0$ on tested full Fock spaces with $M \le 8$.
3. **Angular-momentum conservation**: tested cases check $[H, \hat{J}_z] = [H, \hat{J}^2] = 0$ and expected $J(J+1)$ eigenvalues and multiplet structure.
4. **Interaction normalization**: for tested $A=2$ cases, FCI eigenvalues agree within numerical tolerance with direct diagonalization of the J-scheme NAS blocks; this is a finite regression check for normalization factors, not an exact-arithmetic theorem.

**External graph/matrix hygiene note:** A raw transfer/weight matrix from a planar-network package is not automatically a Hermitian, rotationally invariant nuclear interaction. Any proposed map into a nuclear solver needs explicit construction and tests for the required tensor symmetries; the present adapter supplies no such graph-to-interaction map.
