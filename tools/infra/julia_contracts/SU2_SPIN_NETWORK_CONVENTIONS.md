# SU(2) Spin-Network Prototype: Basis and Phase Conventions

**Scope and Non-Conflation Boundary:**
This module implements classical $\mathrm{SU}(2)$ representation theory, Clebsch–Gordan / Wigner $3j$ intertwiners, and Wigner $6j$ recoupling contractions. It is **not** a Dijkgraaf–Witten twisted quantum double (`arXiv:2509.03708v2`), **not** $\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2)$ (double cover of $\mathrm{SO}(4)$), and does **not** assert any automatic identification between topological braiding phases and nuclear spin–orbit interactions.

## 1. Exact Half-Integer Spin Representation (`twice_j`)
All angular-momentum quantum numbers are stored as integers representing twice their value:
- `tj = 2j ∈ ℤ≥0`, so $j = \text{tj}/2$.
- `tm = 2m ∈ {-tj, -tj + 2, ..., tj}`, so $m = \text{tm}/2$ and $j - m = (\text{tj} - \text{tm})/2 \in \mathbb{Z}_{\ge 0}$ is always an exact non-negative integer.

## 2. Condon–Shortley Clebsch–Gordan Convention
- All Clebsch–Gordan coefficients $\langle j_1 m_1; j_2 m_2 \mid J M \rangle$ are real (Racah closed-form formula with exact `BigInt` factorials converted via `Float64` / `BigFloat`).
- Highest-weight sign convention: $\langle j_1, j_1; j_2, J - j_1 \mid J, J \rangle > 0$.
- Spherical generators in the $|j, m\rangle$ basis (`m = j, j-1, ..., -j`):
  - $J_z |j, m\rangle = m |j, m\rangle$,
  - $J_\pm |j, m\rangle = \sqrt{j(j+1) - m(m\pm 1)}\, |j, m \pm 1\rangle$,
  - $J_x = \frac{1}{2}(J_+ + J_-)$, $J_y = \frac{1}{2i}(J_+ - J_-)$.

## 3. Wigner 3j Intertwiner & Edge Metric Phase Convention
- Wigner $3j$ symbol:
  $$\begin{pmatrix} j_1 & j_2 & j_3 \\ m_1 & m_2 & m_3 \end{pmatrix} = \frac{(-1)^{j_1 - j_2 - m_3}}{\sqrt{2j_3 + 1}} \langle j_1 m_1; j_2 m_2 \mid j_3, -m_3 \rangle.$$
  Invariance under $\mathrm{SU}(2)$: for every $U \in \mathrm{SU}(2)$,
  $$\sum_{m'_1, m'_2, m'_3} D^{(j_1)}_{m_1 m'_1}(U)\, D^{(j_2)}_{m_2 m'_2}(U)\, D^{(j_3)}_{m_3 m'_3}(U) \begin{pmatrix} j_1 & j_2 & j_3 \\ m'_1 & m'_2 & m'_3 \end{pmatrix} = \begin{pmatrix} j_1 & j_2 & j_3 \\ m_1 & m_2 & m_3 \end{pmatrix}.$$
- Bivalent edge / cap metric:
  $$g^{(j)}_{m, m'} = (-1)^{j - m} \delta_{m, -m'}, \qquad \big(g^{(j)}\big)^T = (-1)^{2j} g^{(j)}.$$
  Because $(-1)^{2j} = -1$ for half-integer $j$, directed orientations on contracted spin-network edges matter explicitly.

## 4. Tetrahedral Spin-Network Contraction (`Wigner 6j`)
With the Varshalovich orientation of the 4 trivalent vertices and 6 internal directed edges $(j_1, j_2, j_3, j_4, j_5, j_6)$:
$$\begin{Bmatrix} j_1 & j_2 & j_3 \\ j_4 & j_5 & j_6 \end{Bmatrix} = \sum_{m_1, \dots, m_6} \left(\prod_{k=1}^6 (-1)^{j_k - m_k}\right) \begin{pmatrix} j_1 & j_2 & j_3 \\ -m_1 & -m_2 & -m_3 \end{pmatrix} \begin{pmatrix} j_1 & j_5 & j_6 \\ m_1 & -m_5 & m_6 \end{pmatrix} \begin{pmatrix} j_4 & j_2 & j_6 \\ m_4 & m_2 & -m_6 \end{pmatrix} \begin{pmatrix} j_4 & j_5 & j_3 \\ -m_4 & m_5 & m_3 \end{pmatrix}.$$
Its relation to the direct 3-spin recoupling matrix $\langle ((j_1 j_2) j_{12}, j_3) J M \mid (j_1, (j_2 j_3) j_{23}) J M \rangle$ is:
$$\langle ((j_1 j_2) j_{12}, j_3) J M \mid (j_1, (j_2 j_3) j_{23}) J M \rangle = (-1)^{j_1 + j_2 + j_3 + J} \sqrt{(2j_{12} + 1)(2j_{23} + 1)} \begin{Bmatrix} j_1 & j_2 & j_{12} \\ j_3 & J & j_{23} \end{Bmatrix}.$$
