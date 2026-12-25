# Emergent Spacetime (Hessian / Amari–Chentsov / Para-Kähler / Cartan) & Poincaré Structure Mathematical Audit

**Status:** Corrected Mathematical Exposition, Error Ledger, and Multi-System Verification Map  
**Repositories:** `/home/goutev/repos/info-geometry-lean-v4.36.0` (Lean 4 `v4.36.0`) and `/home/goutev/ge64-model` (Julia `1.10.5` + 4-CAS suite)

---

## 1. Executive Summary & Provenance Boundary

This document audits and corrects the mathematical claims and Lean 4 code in the pre-audit emergent spacetime (Hessian / Amari–Chentsov / Para-Kähler / Cartan geometry) and Poincaré naming-duality (`PoincaréStructure` / `Quotient`) exposition.

### Strictly Separated Provenance

| Status | Scope | Concrete Owners / Artifacts |
|---|---|---|
| **Previously proved in repository** | $\mathrm{SPD}(n)$ dual connections $\nabla^{(\pm 1)}$ flatness, $\alpha$-curvature $R^{(\alpha)} = -\frac{1-\alpha^2}{4}[T_\cdot, T_\cdot]$, non-positive sectional curvature $K^{(0)} \le 0$ | `lean/InfoGeometry/PureMath/HessianCurvatureJordan.lean` (`spdDualConnectionManifold`, `alpha_riemann_curvature_eq`, `nabla_plus_one_flat`, `nabla_minus_one_flat`, `levi_civita_curvature_eq_shima_koszul`, `sectional_curvature_spd_nonpos`, `sectional_curvature_strict_neg_witness_mat2`); `ge64-model/src/Algebra/ErlangenLogPotentialGeometry.jl` (`erlangen_amari_chentsov_skewness`, `erlangen_t_tensor`, `erlangen_riemann_curvature`, `erlangen_sectional_curvature`) |
| **Previously proved in repository (different scope than claimed)** | Graded Killing orthogonality, 5D nilradicals `n5` vs `heis5`, involution/tripotent projectors; compact-resolvent finite-dimensionality obstruction; relational/kernel-pair Poincaré duality | `lean/InfoGeometry/PureMath/GradedKillingRadicalPairing.lean` (`graded_bilinear_eq_zero_of_add_ne_zero`, `n5_three_step_nilpotent`, `heis5_two_step_nilpotent`); `lean/InfoGeometry/Topology/CuntzCantorSpectralTriple.lean` (`no_infiniteDimensional_cuntzCantorSpectralTriple`); `lean/InfoGeometry/Algebra/PoincareDualityQuotientKernelPair.lean`; `lean/InfoGeometry/Categorical/NamingRelationKernelPair.lean` |
| **Previously existing log-determinant Ricci proxy** | `ricciFromMetricOp = -fderiv(fderiv(metricLogDet)) / 2` ($=-\beta$, minus second Koszul form) | `lean/InfoGeometry/Canonical/RicciMongeAmpere.lean` (`metricLogDet`, `ricciFromMetricOp`, `IsEinsteinKaehlerAt`) |
| **Refuted pre-audit claims** | "$T_{ijk}\neq 0 \implies R^{(0)}\neq 0$"; "real Hessian $\det(\partial^2\Phi)=\text{const} \implies \mathrm{Ric}^{(0)}=0$"; simultaneous Riemannian + $(n,n)$ Para-Kähler + $\mathrm{G}_2/\mathrm{Spin}(7)$ holonomy + $U(1)/SO(3)$ bundle; "$D^{\mathrm{IV}}_n \cong \text{parabolic }\mathrm{SO}(5,5)/P_5$"; contradictory `math : things ≃ things`; nonexistent `RicciFlatHessian.lean` citation | Refuted explicitly in Sections 2–4 below and verified by symbolic counterexamples in the Four-CAS suite |
| **Milestone 1–3 audit targets** | Dedicated Lean 4 Ricci/Monge–Ampère/signature/Cartan module, fixed `PoincaréStructure`, Julia audit module, and Four-CAS symbolic verification (`SymPy 1.14.0`, `SageMath 10.9`, `GAP 4.15.1`, `Singular 4.4.1`) | Lean: `lean/InfoGeometry/PureMath/RicciFlatHessian.lean`, `lean/InfoGeometry/Algebra/PoincareDualityQuotientKernelPair.lean`; Julia: `ge64-model/src/Algebra/EmergentSpacetimeHessianCartanAudit.jl`; CAS: `ge64-model/scripts/cas_emergent_spacetime_audit/` |

---

## 2. Complete Error Catalog (Pre-Audit Prose & Lean Snippet)

### 2.1 R1 Mathematical Errors

| ID | Pre-Audit False Claim | Exact Error / Counterexample | Corrected Mathematical Fact |
|---|---|---|---|
| **R1.1a** | "Curved, dually flat Riemannian manifold" without distinguishing connections; "$T_{ijk} \neq 0 \implies R \neq 0$" | Conflates $\nabla^{(\pm 1)}$ flatness with $\nabla^{(0)}$ curvature; moreover $R^{(0)} = 0 \iff [T_i, T_j] = 0\ \forall i,j$, not $T = 0$. Separable $\Phi_{\text{sep}}(x,y) = -\ln x - \ln y$ on $\mathbb{R}_{>0}^2$ has $T_{xxx} = -2/x^3 \neq 0$, $T_{yyy} = -2/y^3 \neq 0$, yet $R^{(0)} \equiv 0$. | On a dually flat Hessian manifold, $R^{(+1)} = R^{(-1)} = 0$, while $R^{(\alpha)}(U,V) = -\frac{1-\alpha^2}{4}[T_U, T_V]$. Nonzero skewness $T \neq 0$ is necessary but **not** sufficient for $R^{(0)} \neq 0$. |
| **R1.1b** | Index/sign ambiguity in $R^{(0)}_{ijkl} = \frac{1}{4}(T_{imr} T^r{}_{jl} - T_{ilr} T^r{}_{jm})$ | Dummy/free index typo (`m` vs `k`), and unstated convention choice between $\langle R(\partial_i,\partial_j)\partial_k,\partial_l\rangle$ and $\langle R(\partial_i,\partial_j)\partial_l,\partial_k\rangle$. | Under $R(X,Y)Z = \nabla_X\nabla_Y Z - \nabla_Y\nabla_X Z - \nabla_{[X,Y]}Z$ and $R^{(0)}_{ijkl} = \langle R^{(0)}(\partial_i,\partial_j)\partial_k,\partial_l\rangle$, $R^{(0)}_{ijkl} = +\frac{1}{4}(T_{ikr} T^r{}_{jl} - T_{ilr} T^r{}_{jk})$, with $g^{il} R^{(0)}_{ijkl} = +\mathrm{Ric}^{(0)}_{kj}$ and $K^{(0)}_{\mathrm{SPD}(n)} \le 0$ (whereas multinomial Fisher–Rao has $K^{(0)} = +1/4 > 0$). |
| **R1.2** | General dually flat Hessian manifolds are Ricci-flat, or real $\det(\partial^2\Phi)=\text{const}$ implies $\mathrm{Ric}^{(0)}=0$ | Conflates real Hessian $\mathrm{Ric}^{(0)}$, Kähler Ricci $\mathrm{Ric}^{\mathrm{K\ddot{a}hler}}$, and the second Koszul form $\beta = -\mathrm{ricciFromMetricOp}$. Convex $\Phi_{\mathrm{MA}}(x,y) = \frac{y^2}{2x} + \frac{x^3}{6}$ on $\{x>0\}$ has $\det(\partial^2\Phi_{\mathrm{MA}}) = 1$ ($\beta = 0$) yet $\mathrm{Ric}^{(0)} \succ 0$. | $\mathrm{Ric}^{(0)}_{kj} = -\frac{1}{4}(\partial_b \log|\det g|)T^b{}_{jk} + \frac{1}{4}\operatorname{Tr}(T_j T_k)$. Setting $\det(\partial^2\Phi) = \text{const}$ kills only the first term and leaves $+\frac{1}{4}\operatorname{Tr}(T_j T_k)$, which vanishes iff $\operatorname{Tr}(T_j T_k) = 0$ (e.g. nilpotent split $\Phi_{\text{split}}(x,y) = xy + \frac{x^3}{6}$). |
| **R1.3a** | Simultaneously claiming Riemannian signature, Para-Kähler split $(n,n)$ signature, and 4D Lorentzian $(1,3)$ signature on the same metric | Positive definite $(d,0)$, neutral split $(n,n)$, and Lorentzian $(1,3)$ are mutually incompatible signatures (for $d>0$ and $n>0$). | Para-Kähler $K^2 = I, K^T G K = -G$ forces $G$ and $-G$ congruent, hence neutral split $(n,n)$ by Sylvester's law of inertia ($\operatorname{Tr}(G)=0$ in adapted basis), strictly pseudo-Riemannian. |
| **R1.3b** | Claiming $\mathrm{G}_2$ or $\mathrm{Spin}(7)$ holonomy and $U(1)$ / $SO(3)$ fiber bundle over a Para-Kähler $(n,n)$ base, citing `GradedKillingRadicalPairing.lean` & `CuntzCantorSpectralTriple.lean` | $\mathrm{G}_2$ / $\mathrm{G}_{2(2)}$ live in odd dimension $7 \neq 2n$; $\mathrm{Spin}(7)$ lives in dim $8$; $U(1)$ (Kähler) and compact $SO(3)$ (Riemannian hyperkähler) do not match Para-Kähler $\mathrm{GL}(n,\mathbb{R})$ / $\mathrm{SO}_0(1,1)$ or hypersymplectic $\mathrm{SO}_0(1,2)$; neither cited Lean file proves holonomy. | Keep signatures, dimensions, and holonomy groups strictly separated, and record the actual theorems proved in `GradedKillingRadicalPairing.lean` and `CuntzCantorSpectralTriple.lean`. |
| **R1.4** | Identifying parabolic Cartan (tractor) geometry with the Lie ball (Cartan domain of Type IV, $D^{\mathrm{IV}}_n$) | $D^{\mathrm{IV}}_n = \mathrm{SO}_0(2,n)/(\mathrm{SO}(2)\times\mathrm{SO}(n))$ has maximal **compact** stabilizer, real dimension $2n$, and a Riemannian Kähler–Einstein Bergman metric; it is **not** a parabolic quotient $G/P$. | Distinguish $D^{\mathrm{IV}}_4$ ($\dim \mathfrak{so}(2,4)=15$, $\dim \mathfrak{k}=7$, $\dim_{\mathbb{R}} = 8$), its Shilov boundary conformal parabolic $\mathrm{SO}_0(2,4)/P_1$ ($\dim P_1 = 11$, $\dim = 4$), and the Witt orthogonal Grassmannian $\mathrm{SO}(5,5)/P_5$ ($\dim \mathfrak{so}(5,5)=45$, 3-grading $10+25+10$, $\dim P_5 = 35$, $\dim = 10$; whereas $\dim\mathfrak{so}(2,5)=21$). |

### 2.2 R2 Lean 4 Errors in the Pre-Audit `PoincaréStructure` / `Quotient` Snippet

1. **Wrong `Quotient` import and raw `Quot`:** `import Mathlib.CategoryTheory.Quotient` imports categorical congruence quotients rather than `Setoid` / `Quotient`; `PoetryQuotient := Quot rel` omits `Setoid`/`Equivalence`, breaking `Quotient.sound` / `Quotient.exact` / `Quotient.lift`.
2. **Missing `[Category]` instance:** `p.things : Type u` has no `[Category p.things]` instance, so `Nonempty (x ≅ y)` fails to elaborate.
3. **Vacuous `True` & disconnected `poincare_duality`:** `IsMath C x y ↔ ∃ (f : x ⟶ y) (_ : IsIso f), True` includes a vacuous `True` conjunct and fails to connect mathematical isomorphism collapse to poetic multiple naming.
4. **Contradictory bijection requirement (`math : things ≃ things`):** Requiring an `Equiv` (`math`) to satisfy `∀ x y, Nonempty (x ≅ y) → p.math x = p.math y` forces `x = y` by `Equiv.injective`, rendering the structure **uninhabited** on every category possessing two distinct isomorphic objects! Mathematics ("calling different things by the same name") is a **surjective, non-injective** naming map `nameOf : things → names` factoring through `Quotient (isoSetoid C)`.

---

## 3. Corrected Mathematical Exposition

### 3.1 Dually Flat Hessian Geometry & Amari–Chentsov $\alpha$-Curvature

Let $(M, g)$ be a smooth (possibly pseudo-Riemannian) Hessian manifold endowed locally with dual affine coordinate charts $\theta = (\theta^1, \dots, \theta^d)$ and a potential $\Phi$ whose Hessian
$$g_{ij}(\theta) = \frac{\partial^2 \Phi}{\partial \theta^i \partial \theta^j}$$
is nondegenerate ($g^{-1} = (g^{ij})$ exists). Define the totally symmetric Amari–Chentsov cubic skewness tensor
$$T_{ijk} = \frac{\partial^3 \Phi}{\partial \theta^i \partial \theta^j \partial \theta^k}, \qquad T^r{}_{jk} = g^{rs} T_{sjk}.$$
The one-parameter family of $\alpha$-connections $\nabla^{(\alpha)}$ ($\alpha \in \mathbb{R}$) has Christoffel coefficients in $\theta$-coordinates:
$$\Gamma^{(\alpha) r}{}_{jk} = \frac{1 - \alpha}{2}\, T^r{}_{jk}.$$
Specifically:
- $\alpha = +1$ ($e$-connection $\nabla^{(+1)}$): $\Gamma^{(+1) r}{}_{jk} = 0$, so $\nabla^{(+1)}$ is flat ($R^{(+1)} = 0$) in $\theta$-coordinates.
- $\alpha = -1$ ($m$-connection $\nabla^{(-1)}$): $\Gamma^{(-1) r}{}_{jk} = T^r{}_{jk}$, which vanishes in the Legendre-dual $\eta_i = \partial_i \Phi$ coordinates; hence $\nabla^{(-1)}$ is also flat ($R^{(-1)} = 0$).
- $\alpha = 0$ (Levi-Civita connection $\nabla^{(0)}$): $\Gamma^{(0) r}{}_{jk} = \frac{1}{2} T^r{}_{jk}$.

Using the curvature operator convention
$$R^{(\alpha)}(X, Y)Z = \nabla^{(\alpha)}_X \nabla^{(\alpha)}_Y Z - \nabla^{(\alpha)}_Y \nabla^{(\alpha)}_X Z - \nabla^{(\alpha)}_{[X,Y]} Z,$$
we have $\partial_i \Gamma^{(\alpha) l}{}_{jk} = -\frac{1-\alpha}{2} T^l{}_{ib} T^b{}_{jk} + \frac{1-\alpha}{2} g^{ls} \partial_i T_{sjk}$. Since $\partial_i T_{sjk} = \partial_i \partial_j \partial_k \partial_s \Phi$ is symmetric in $(i, j)$, it cancels in $\partial_i \Gamma^{(\alpha) l}{}_{jk} - \partial_j \Gamma^{(\alpha) l}{}_{ik}$, leaving
$$\left(R^{(\alpha)}(\partial_i, \partial_j)\partial_k\right)^l = \left(-\frac{1-\alpha}{2} + \frac{(1-\alpha)^2}{4}\right)\left(T^l{}_{ir} T^r{}_{jk} - T^l{}_{jr} T^r{}_{ik}\right) = -\frac{1-\alpha^2}{4}\left(T^l{}_{ir} T^r{}_{jk} - T^l{}_{jr} T^r{}_{ik}\right).$$
Writing $(T_i)^r{}_k := T^r{}_{ik}$, this is the Shima–Koszul commutator identity
$$R^{(\alpha)}(\partial_i, \partial_j) = -\frac{1 - \alpha^2}{4} [T_i, T_j] = (1 - \alpha^2) R^{(0)}(\partial_i, \partial_j).$$
Lowering the upper index with $g_{lm}$ gives the covariant $(0,4)$ tensor
$$R^{(0)}_{ijkl} := \langle R^{(0)}(\partial_i, \partial_j)\partial_k, \partial_l \rangle = -\frac{1}{4}\left(T_{ilr} T^r{}_{jk} - T_{jlr} T^r{}_{ik}\right) = +\frac{1}{4}\left(T_{ikr} T^r{}_{jl} - T_{ilr} T^r{}_{jk}\right).$$
(*Convention warning:* Texts defining $R^{\mathrm{opp}}_{ijkl} := \langle R(\partial_i,\partial_j)\partial_l, \partial_k \rangle = -R_{ijkl}$ carry an overall minus sign. Under the convention $R^{(0)}_{ijkl} = \langle R^{(0)}(\partial_i,\partial_j)\partial_k, \partial_l \rangle$ adopted here, $g^{il} R^{(0)}_{ijkl} = +\mathrm{Ric}^{(0)}_{kj}$.)

#### Why $T \neq 0$ Does Not Imply $R^{(0)} \neq 0$, and Why $K^{(0)}$ Has No Universal Sign

1. **Separable potential counterexample:** On $\mathbb{R}_{>0}^2$, $\Phi_{\text{sep}}(x,y) = -\ln x - \ln y$ gives $g = \operatorname{diag}(x^{-2}, y^{-2})$, $T_{xxx} = -2 x^{-3} \neq 0$, $T_{yyy} = -2 y^{-3} \neq 0$, and diagonal commuting operators $T_x = \operatorname{diag}(-2/x, 0)$, $T_y = \operatorname{diag}(0, -2/y)$, so $[T_x, T_y] = 0$ and $R^{(0)} \equiv 0$.
2. **Non-positive vs. positive sectional curvature:** On $\mathrm{SPD}(n)$ with $\Phi(X) = -\ln\det X$, $R^{(0)}_I(U,V)V = -\frac{1}{4}[[U,V],V]$, so
   $$g_I(R^{(0)}_I(U,V)V, U) = R^{(0)}_{UVVU} = -\frac{1}{4}\|[U,V]\|_F^2 \le 0,$$
   which is strictly negative on non-commuting pairs (e.g. $-2$ for $U=\operatorname{diag}(1,-1), V=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ at $X=I$) and zero on commuting pairs. Conversely, the multinomial simplex Fisher–Rao manifold is a dually flat Hessian manifold with constant positive sectional curvature $K^{(0)} = +1/4 > 0$.

---

### 3.2 Real Hessian Ricci Tensor vs. Monge–Ampère $\det(\partial^2\Phi)=\text{const}$ vs. Kähler Ricci

Contracting $R^{(0)}_{ijkl}$ with $g^{il}$ and applying Jacobi's trace identity $\partial_b \log|\det g| = g^{is} \partial_b g_{is} = g^{is} T_{isb} = \sum_i T^i{}_{ib}$ yields the **exact real Hessian Levi-Civita Ricci tensor**:
$$\mathrm{Ric}^{(0)}_{kj} = g^{il} R^{(0)}_{ijkl} = \frac{1}{4}\left(T^l{}_{kr} T^r{}_{jl} - T^i{}_{ir} T^r{}_{jk}\right) = -\frac{1}{4}\left(\partial_b \log|\det g|\right) T^b{}_{jk} + \frac{1}{4}\operatorname{Tr}(T_j T_k).$$

This immediately separates **three distinct tensors** that were conflated in the pre-audit text:
1. **Second Koszul form & `ricciFromMetricOp`:** $\beta_{kj} := \frac{1}{2} \partial_k \partial_j \log|\det g|$, so `InfoGeometry.Canonical.RicciMongeAmpere.ricciFromMetricOp = -β = -\frac{1}{2} D^2(\log|\det g|)`.
2. **Complex Kähler / Para-Kähler Ricci tensor:** $\mathrm{Ric}^{\mathrm{K\ddot{a}hler}}_{a\bar b} = -\partial_a\partial_{\bar b}\log|\det(\partial\bar\partial K)|$. In complex Kähler (or Para-Kähler) geometry, $\det(\partial\bar\partial K) = \text{const}$ **is** equivalent to $\mathrm{Ric}^{\mathrm{K\ddot{a}hler}} = 0$.
3. **Real Hessian Levi-Civita Ricci tensor $\mathrm{Ric}^{(0)}$:** Here $\det(\partial^2 \Phi) = \text{const}$ sets $\partial_b \log|\det g| = 0$ and $\beta = 0$, leaving
   $$\mathrm{Ric}^{(0)}_{kj} = +\frac{1}{4}\operatorname{Tr}(T_j T_k),$$
   which is **not zero** in general!

#### Concrete Contrast Witnesses

1. **Strictly Convex Monge–Ampère Counterexample ($\det g = 1$, $\mathrm{Ric}^{(0)} \succ 0$):**  
   For $\Phi_{\mathrm{MA}}(x,y) = \frac{y^2}{2x} + \frac{x^3}{6}$ on $\{x > 0\}$:
   $$g_{\mathrm{MA}}(x,y) = \begin{pmatrix} \frac{y^2}{x^3} + x & -\frac{y}{x^2} \\ -\frac{y}{x^2} & \frac{1}{x} \end{pmatrix}, \qquad \det g_{\mathrm{MA}} = 1, \qquad \beta = 0,$$
   $g_{\mathrm{MA}} \succ 0$ everywhere on $\{x>0\}$, yet
   $$\mathrm{Ric}^{(0)}_{\mathrm{MA}}(x,y) = \frac{1}{2x^6} \begin{pmatrix} x^4 + y^2 & -xy \\ -xy & x^2 \end{pmatrix} \succ 0 \qquad \left(\det \mathrm{Ric}^{(0)}_{\mathrm{MA}} = \frac{1}{4x^6} > 0\right).$$
   At $(x,y) = (1,0)$, $g_{\mathrm{MA}} = I_2$ and $\mathrm{Ric}^{(0)}_{\mathrm{MA}} = \frac{1}{2} I_2 \succ 0$.
2. **Split Nilpotent Monge–Ampère ($\det g = -1$, $T \neq 0$, $\mathrm{Ric}^{(0)} = 0$):**  
   For $\Phi_{\text{split}}(x,y) = xy + \frac{x^3}{6}$ on $\mathbb{R}^2$,
   $$g_{\text{split}} = \begin{pmatrix} x & 1 \\ 1 & 0 \end{pmatrix}, \qquad \det g_{\text{split}} = -1, \qquad T_{xxx} = 1, \qquad T_x = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \quad T_y = 0,$$
   so $T_x^2 = 0$ (nilpotent) and $\mathrm{Ric}^{(0)}_{\text{split}} \equiv 0$.
3. **$\mathrm{SPD}(2)$ Log-Barrier ($\det g \neq \text{const}$, $K^{(0)} \le 0$):**  
   For $\Phi_{\mathrm{SPD}(2)}(a,b,c) = -\ln(ac-b^2)$ on $ac-b^2 > 0$, $\det g = \frac{2}{(ac-b^2)^3} \neq \text{const}$ ($\beta \neq 0$, non-Monge–Ampère) and sectional curvature is $K^{(0)} \le 0$.

---

### 3.3 Metric Signatures, Holonomy, and Fiber-Bundle Obstructions

| Geometry | Signature | Defining Condition | Dimension / Structure Group |
|---|---|---|---|
| **Riemannian Dikin–Hessian** | $(d, 0)$ | $g = \partial^2\Phi \succ 0$ | Arbitrary $d \ge 1$; holonomy $\subseteq \mathrm{O}(d)$ |
| **Para-Kähler** | $(n, n)$ | $K^2 = +\mathrm{Id}$, $K^T G K = -G$ | Even dimension $2n$; $G$ is congruent to $-G$ by $(K^T)^{-1}$ so Sylvester's law forces $n_+ = n_- = n$ ($\operatorname{Tr}(G) = 0$ in adapted eigenbasis); holonomy $\subseteq \mathrm{GL}(n, \mathbb{R}) \hookrightarrow \mathrm{SO}(n,n)$ |
| **Hypersymplectic** | $(2k, 2k)$ | $I^2 = -\mathrm{Id}, S^2 = +\mathrm{Id}, T^2 = +\mathrm{Id}$, $IS = -SI = T$ | Dimension $4k$; holonomy $\subseteq \mathrm{Sp}(2k, \mathbb{R})$ (split twistor sphere $\mathrm{SO}_0(1,2)$, **not** compact $SO(3)$) |
| **Lorentzian Spacetime** | $(1, 3)$ or $(3, 1)$ | $\eta_{1,3} = \operatorname{diag}(1,-1,-1,-1)$ | Dimension $4$; $\operatorname{Tr}(\eta_{1,3}) = -2, \det = -1$ |
| **$\mathrm{G}_2$ / $\mathrm{G}_{2(2)}$** | $(7, 0)$ / $(4, 3)$ | Parallel 3-form $\varphi$ | Dimension **$7$** (odd: $7 \neq 2n$, **obstructed** from any Para-Kähler structure) |
| **$\mathrm{Spin}(7)$ / $\mathrm{Spin}_0(3,4)$** | $(8, 0)$ / $(4, 4)$ | Parallel Cayley 4-form $\Omega$ | Dimension **$8$** |

In particular, compact $U(1)$ phase bundles belong to complex Kähler ($J^2 = -\mathrm{Id}$) geometry and compact $SO(3)$ twistor bundles belong to Riemannian hyperkähler $4k$-manifolds; neither describes a split-signature $(n,n)$ Para-Kähler structure (whose real scaling/twistor symmetry is $\mathrm{GL}(n,\mathbb{R})$ / $\mathrm{SO}_0(1,1)$).

---

### 3.4 Cartan Domain of Type IV vs. Conformal Parabolic vs. $\mathrm{SO}(5,5)/P_5$

1. **Cartan Domain of Type IV (Lie Ball $D^{\mathrm{IV}}_n$):**  
   The bounded Hermitian symmetric space $D^{\mathrm{IV}}_n = \mathrm{SO}_0(2, n) / (\mathrm{SO}(2) \times \mathrm{SO}(n))$ has maximal **compact** stabilizer $K = \mathrm{SO}(2)\times\mathrm{SO}(n)$, Cartan decomposition $\mathfrak{so}(2,n) = \mathfrak{k} \oplus \mathfrak{p}$ under $\theta(X) = \eta_{2,n} X \eta_{2,n}$, Killing form negative-definite on $\mathfrak{k}$ and positive-definite on $\mathfrak{p}$, real dimension $2n$, and a **Riemannian** Kähler–Einstein Bergman metric. For $n = 4$:
   $$\dim \mathfrak{so}(2,4) = 15, \qquad \dim \mathfrak{k} = 1 + 6 = 7, \qquad \dim_{\mathbb{R}} D^{\mathrm{IV}}_4 = 8.$$
   It is **not** a parabolic quotient $G/P$.
2. **4D Conformal Parabolic Tractor Geometry ($\mathrm{SO}_0(2,4)/P_1$):**  
   Stabilizer of a null ray in $\mathbb{R}^{2,4}$, inducing the $|1|$-grading $\mathfrak{so}(2,4) = \mathfrak{g}_{-1} \oplus \mathfrak{g}_0 \oplus \mathfrak{g}_{+1}$ of dimensions $4 + 7 + 4 = 15$ ($\dim P_1 = 11$). Its base $\mathrm{SO}_0(2,4)/P_1 \cong (S^1 \times S^3)/\mathbb{Z}_2$ has real dimension **$4$** and is the **Shilov boundary** of $D^{\mathrm{IV}}_4$, not its $8$-dimensional interior.
3. **10D Witt Orthogonal Grassmannian ($\mathrm{SO}(5,5)/P_5$):**  
   In a Witt basis $J_{5,5} = \begin{pmatrix} 0 & I_5 \\ I_5 & 0 \end{pmatrix}$ with grading element $H_{\mathrm{witt}} = \operatorname{diag}(I_5, -I_5)$, $\mathfrak{so}(5,5)$ splits into $\mathfrak{g}_{-1} \oplus \mathfrak{g}_0 \oplus \mathfrak{g}_{+1}$ with
   $$\mathfrak{g}_0 \cong \mathfrak{gl}(5, \mathbb{R}) \ (\dim 25), \qquad \mathfrak{g}_{\pm 1} \cong \Lambda^2 \mathbb{R}^5 \ (\dim 10, \text{ abelian}), \qquad \dim \mathfrak{so}(5,5) = 10 + 25 + 10 = 45.$$
   The maximal parabolic $P_5$ ($\operatorname{Lie}(P_5) = \mathfrak{g}_0 \oplus \mathfrak{g}_{+1}$) has dimension $35$, so $\mathrm{OGr}_+(5,10) = \mathrm{SO}(5,5)/P_5$ has real dimension **$10$**. Even when $n=5$ gives $\dim_{\mathbb{R}} D^{\mathrm{IV}}_5 = 10$, the Lie algebras are non-isomorphic ($\dim \mathfrak{so}(2,5) = 21 \neq 45 = \dim \mathfrak{so}(5,5)$) and the stabilizers are incompatible (compact $K$ vs. non-compact parabolic $P_5$).

---

### 3.5 Corrected `PoincaréStructure` & Categorical Isomorphism Quotient (R2)

Replacing raw `Quot` and the contradictory bijection `math : things ≃ things` with standard `Setoid` / `Quotient` reasoning:
- Define `isoSetoid (C : Type u) [Category.{v} C] : Setoid C` by `r x y := Nonempty (x ≅ y)`, giving `MathIsoQuotient C := Quotient (isoSetoid C)`.
- `poincare_duality_iso_iff` proves `(Quotient.mk (isoSetoid C) x = Quotient.mk (isoSetoid C) y) ↔ Nonempty (x ≅ y)` directly from `Quotient.eq` without vacuous `True`.
- `PoincaréStructure` packages `nameOf : things → names` (surjective, `IsMathematical nameOf`: at least two distinct things share a name) and `denote : names → things` (`IsPoetic denote`: at least two distinct names denote the same thing), while `CategoricalPoincaréStructure` lifts `iso_invariant` `nameOf : C → names` through `MathIsoQuotient C` via `Quotient.lift` without requiring `nameOf` to be an `Equiv`.

---

## 4. Verification Inventory

### 4.1 Four-CAS Symbolic Verification (Observed)

Executed from `/home/goutev/ge64-model/scripts/cas_emergent_spacetime_audit/` via:

```bash
bash /home/goutev/ge64-model/scripts/cas_emergent_spacetime_audit/run_all_cas.sh
```

Result: **4 passed, 0 failed (exit code 0, duration 37s)**:

1. **`verify_emergent_spacetime_sympy.py` (`SymPy 1.14.0`):** `SYMPY_EMERGENT_SPACETIME_AUDIT_ALL_PASS`
   - Verified separable $\Phi_{\text{sep}} = -\ln x - \ln y$ ($T \neq 0, R^{(\alpha)} = 0$), coupled Hessian $R^{(\pm 1)} = 0$, $R^{(\alpha)} = (1-\alpha^2)R^{(0)}$, Jacobi trace identity $\partial_b\log|\det g| = \sum_i T^i{}_{ib}$, and contraction $g^{il} R^{(0)}_{ijkl} = \mathrm{Ric}^{(0)}_{kj}$.
   - Verified convex Monge–Ampère $\Phi_{\mathrm{MA}} = y^2/(2x) + x^3/6$ ($\det g = 1, \beta = 0, \mathrm{Ric}^{(0)} \succ 0$), split nilpotent $\Phi_{\text{split}} = xy + x^3/6$ ($\det g = -1, T_x^2 = 0, \mathrm{Ric}^{(0)} = 0$), and $\mathrm{SPD}(2)$ ($\det g = 2(ac-b^2)^{-3} \neq \text{const}$, $\langle R^{(0)}_I(U,V)V, U \rangle = -2 < 0$).
   - Verified signature distinctions (`(4,0)`, `(2,2)` Para-Kähler with $K^2 = I, K^T G K = -G, \operatorname{Tr}(G)=0$, `(1,3)` Lorentzian, $\mathrm{G}_2$ odd dim $7$), Cartan/Witt decompositions (`so(2,4) = 7+8 = 15`, `SO(2,4)/P1` 3-grading `4+7+4 = 15`, `so(2,5) = 21`, `so(5,5) = 10+25+10 = 45`), and finite Poincaré quotient/kernel-pair witness.
2. **`verify_emergent_spacetime_sage.py` (`SageMath 10.9`):** `SAGE_EMERGENT_SPACETIME_AUDIT_ALL_PASS`
   - Independently verified all Hessian/Ricci/sectional curvature identities over `SR` and `QQ`, exact Sylvester inertia (`(4,0,0)`, `(2,2,0)`, `(1,3,0)`), Killing form rank and signature (`(0,7,0)` on $\mathfrak{k}$ and `(8,0,0)` on $\mathfrak{p}$ for $\mathfrak{so}(2,4)$; rank $45$ with isotropic nilradicals and opposite-grade non-degeneracy for $\mathfrak{so}(5,5)$), and a 3-object categorical isomorphism-class quotient witness.
3. **`verify_emergent_spacetime_gap.g` (`GAP 4.15.1`):** `GAP_EMERGENT_SPACETIME_AUDIT_ALL_PASS`
   - Verified exact rational Hessian/Ricci contractions at witness points (`Phi_sep(1,1)`, `Phi_cpl(1,1/2)`, `Phi_MA(1,2)`, `Phi_split(2,3)`), Para-Kähler/Lorentzian signatures, matrix Lie algebras `so(2,4)` (simple, dim 15, Cartan 7+8), `so(2,5)` (dim 21), `so(5,5)` (dim 45, parabolic `P5` dim 35, abelian $\mathfrak{g}_{+1}$ dim 10), and finite Poincaré kernel-pair witness (`card 4 -> 3`, kernel size 6).
4. **`verify_emergent_spacetime_singular.sing` (`Singular 4.4.1`):** `SINGULAR_EMERGENT_SPACETIME_AUDIT_ALL_PASS`
   - Verified the general 2D polynomial contraction identity $g^{il} R^{(0)}_{ijkl} = \mathrm{Ric}^{(0)}_{kj}$ for arbitrary symmetric $g_{ij}$ and totally symmetric $T_{ijk}$, exact polynomial numerators for $\Phi_{\mathrm{MA}}$ ($\det g = 1$, $\operatorname{Tr}(T_j)=0$, $\mathrm{Ric}^{(0)} \succ 0$), $\Phi_{\text{split}}$, $\mathrm{SPD}(2)$, $\Phi_{\text{sep}}$, Gröbner normal-form proof that $K^T G K = -G \implies \operatorname{Tr}(G) = 0$, and $\mathfrak{so}(5,5)$ / $\mathfrak{so}(2,4)$ matrix bracket identities.

### 4.2 Lean 4 & Julia Owner Map

- **Lean 4 (`/home/goutev/repos/info-geometry-lean-v4.36.0`):**
  - Existing owners: `GradedKillingRadicalPairing.lean`, `CuntzCantorSpectralTriple.lean`, `HessianCurvatureJordan.lean`, `RicciMongeAmpere.lean`, `PoincareDualityQuotientKernelPair.lean`, `NamingRelationKernelPair.lean`.
  - Audit/formalization owners (Milestone 1): `RicciFlatHessian.lean` and `PoincareDualityQuotientKernelPair.lean` (`section PoincareStructureFixed`).
- **Julia (`/home/goutev/ge64-model`):**
  - Existing owner: `src/Algebra/ErlangenLogPotentialGeometry.jl` (preserved untouched for eigen-free compliance).
  - Audit/formalization owner (Milestone 2): `src/Algebra/EmergentSpacetimeHessianCartanAudit.jl` and `test/unit/emergent_spacetime_hessian_cartan_audit_tests.jl`.
