# Positional-Encoding Mathematical Derivations and Archetype Catalog

> **Scope & Epistemic Boundary**: This catalog extracts the continuous-time positional-encoding derivation and spectral archetypes from linear, translation-covariant query/key maps. Modeling choices (Section 2.1) are explicitly separated from derived mathematical implications (Sections 2.2–5). See [`docs/POSITIONAL_ENCODING_GROUP_THEORY_EPISTEMIC_COMPILATION.md`](POSITIONAL_ENCODING_GROUP_THEORY_EPISTEMIC_COMPILATION.md) for the broader epistemic claim ledger.

---

## 1. Continuous-Time Formulation & Attention Pairing

Consider continuous-time query and key vectors $q(t), k(s) \in \mathbb{R}^d$ at positions/times $t, s \in \mathbb{R}$, paired prior to softmax normalization by the Euclidean dot product $\langle u, v \rangle := u^\top v$.

Applying time-dependent linear positional modifiers $F(t), G(s) \in M_d(\mathbb{R})$ to queries and keys defines the modified vectors
$$\tilde{q}(t) := F(t)\, q(t), \qquad \tilde{k}(s) := G(s)\, k(s).$$

By transpose-adjointness of the standard dot product, the modified attention score factors through the two-time relative operator $F(t)^\top G(s)$:
$$\langle \tilde{q}(t), \tilde{k}(s) \rangle = \bigl(F(t)\, q(t)\bigr)^\top \bigl(G(s)\, k(s)\bigr) = q(t)^\top \bigl(F(t)^\top G(s)\bigr) k(s).$$

This is an exact algebraic identity holding for any linear maps $F(t), G(s) \in M_d(\mathbb{R})$ without symmetry, invertibility, or translation-invariance hypotheses.

---

## 2. Assumptions & Normalization at Zero

### 2.1 Explicit Modeling Assumptions

The one-parameter group and exponential classification theorems are **conditional** on the following structural assumptions:

1. **Per-token factorization**: Positional information enters individually via $q(t) \mapsto F(t)q(t)$ and $k(s) \mapsto G(s)k(s)$ rather than arbitrary pairwise functions of $(t, s)$.
2. **Linearity on a finite-dimensional real carrier**: For each $t \in \mathbb{R}$, $F(t), G(t) \in M_d(\mathbb{R})$ act linearly on $\mathbb{R}^d$.
3. **Translation invariance**: The paired operator $F(t)^\top G(s)$ depends only on the relative displacement $t - s$:
   $$F(t)^\top G(s) = F(t - s)^\top G(0) =: A(t - s) \qquad (\forall t, s \in \mathbb{R}),$$
   equivalently $F(t + r)^\top G(s + r) = F(t)^\top G(s)$ for all $t, s, r \in \mathbb{R}$. Under this assumption, the attention score depends strictly on $t - s$:
   $$\langle \tilde{q}(t), \tilde{k}(s) \rangle = q(t)^\top A(t - s)\, k(s).$$
4. **Normalization at zero**: At zero relative offset ($t = s$), the relative operator is the identity:
   $$A(0) = I_d.$$
5. **Regularity at zero (for Section 4)**: The relative flow $A : \mathbb{R} \to M_d(\mathbb{R})$ is differentiable at $0$ with derivative $X := A'(0) \in M_d(\mathbb{R})$ (and continuous on $\mathbb{R}$ in the `TranslationInvariantEncoding` carrier).

### 2.2 Derived Invertibility & Inverse Relations

Setting $s = t$ in translation invariance and applying $A(0) = I_d$ forces equal-time pairing to be the identity:
$$F(t)^\top G(t) = A(t - t) = A(0) = I_d \qquad (\forall t \in \mathbb{R}).$$

In finite-dimensional square matrices $M_d(\mathbb{R})$ (where one-sided inverses are two-sided inverses), this implies both $F(t)^\top$ and $G(t)$ are invertible units for every $t \in \mathbb{R}$:
$$F(t)^\top G(t) = I_d \quad \text{and} \quad G(t) F(t)^\top = I_d,$$
yielding the exact inverse identifications:
$$F(t)^\top = G(t)^{-1}, \qquad G(t) = \bigl(F(t)^\top\bigr)^{-1}, \qquad F(t) = \bigl(G(t)^{-1}\bigr)^\top.$$

*(Note: $A(0) = I_d$ is harmless as a score normalization whenever $F(0)^\top G(0)$ is invertible, because one can absorb $(F(0)^\top G(0))^{-1}$ into a time-independent reparameterization of $G$; once assumed, it locks $F(t)^\top$ and $G(t)$ as mutual inverses at every $t$.)*

---

## 3. One-Parameter Group / Semigroup Law

From translation invariance $F(t)^\top G(s) = A(t - s)$ and normalization $A(0) = I_d$, the relative operator $A : \mathbb{R} \to M_d(\mathbb{R})$ automatically satisfies the **one-parameter group law**:
$$A(s)\, A(t) = A(s + t), \qquad A(-t) = A(t)^{-1} \qquad (\forall s, t \in \mathbb{R}).$$

**Derivation**:
1. From Section 2.2, $G(t)\, F(t)^\top = I_d$. Multiplying on the right by $G(0)$ and using $F(t)^\top G(0) = A(t)$ gives
   $$G(0) = \bigl(G(t)\, F(t)^\top\bigr) G(0) = G(t) \bigl(F(t)^\top G(0)\bigr) = G(t)\, A(t).$$
2. Evaluating $A(s + t)$ via $F(s + t)^\top G(0)$ and substituting $G(0) = G(t)\, A(t)$ yields
   $$A(s + t) = F(s + t)^\top G(0) = F(s + t)^\top \bigl(G(t)\, A(t)\bigr) = \bigl(F(s + t)^\top G(t)\bigr) A(t) = A\bigl((s + t) - t\bigr)\, A(t) = A(s)\, A(t).$$
3. Setting $s = -t$ and $s \leftrightarrow -t$ gives $A(t)\, A(-t) = A(0) = I_d = A(-t)\, A(t)$, so every $A(t)$ is invertible with $A(-t) = A(t)^{-1}$, making $t \mapsto A(t)$ a group homomorphism $(\mathbb{R}, +) \to GL_d(\mathbb{R})$.

*(Remark: In the abstract `TranslationCovariantModifiers` interface where $F(t)^\top, G(t)$ are stored directly as units, the exact same group law holds in any monoid $A$ via $A(s + t) = \bigl(F(s+t)^\top G(t)\bigr)\bigl(F(t)^\top G(0)\bigr) = A(s) A(t)$.)*

---

## 4. Infinitesimal Generator & Exponential Characterization

Assume $A : \mathbb{R} \to M_d(\mathbb{R})$ satisfies $A(0) = I_d$, $A(s + t) = A(s)\, A(t)$, and is differentiable at $0$ with infinitesimal generator
$$X := A'(0) \in M_d(\mathbb{R}).$$

1. **Matrix ODE at arbitrary $s \in \mathbb{R}$**: Differentiating $u \mapsto A(s + u) = A(s)\, A(u)$ at $u = 0$ (and symmetrically $A(u + s) = A(u)\, A(s)$ at $u = 0$) shows $A$ is everywhere differentiable and solves both the right- and left-multiplication matrix ODEs:
   $$A'(s) = A(s)\, X = X\, A(s) \qquad (\forall s \in \mathbb{R}),$$
   and in particular $A(s)$ commutes with its generator: $A(s)\, X = X\, A(s)$.
2. **Uniqueness via interaction-picture derivative**: Consider $H(u) := A(u)\, \exp(-u X)$. Differentiating at any $s \in \mathbb{R}$ via the product rule gives
   $$H'(s) = A'(s)\,\exp(-s X) + A(s)\,\bigl(-X\,\exp(-s X)\bigr) = \bigl(A(s) X - A(s) X\bigr)\exp(-s X) = 0.$$
   Hence $H$ is constant: $A(s)\,\exp(-s X) = H(0) = A(0)\,I_d = I_d$. Multiplying on the right by $\exp(s X)$ yields the unique exponential representation:
   $$A(s) = \exp(s X) := \sum_{m=0}^{\infty} \frac{s^m}{m!} X^m \qquad (\forall s \in \mathbb{R}).$$
3. **Exponential attention score formula**: Substituting $A(t - s) = \exp\bigl((t - s) X\bigr)$ into Section 1 gives
   $$\langle \tilde{q}(t), \tilde{k}(s) \rangle = q(t)^\top \exp\bigl((t - s) X\bigr)\, k(s).$$

---

## 5. Basis-Invariant / Spectral Archetype Decomposition

### 5.1 Similarity Invariance and Change of Basis

For any invertible basis-change matrix $P \in GL_d(\mathbb{R})$, conjugation commutes with the matrix exponential:
$$\exp\bigl(t\, (P X P^{-1})\bigr) = P\, \exp(t X)\, P^{-1}.$$
Consequently, replacing $X$ by $P X P^{-1}$ acts on the attention pairing by a time-independent dual transformation on queries and keys:
$$q^\top \exp\bigl(t\, (P X P^{-1})\bigr) k = (P^\top q)^\top \exp(t X)\, (P^{-1} k).$$
Thus, up to a fixed change of basis $(P^\top q, P^{-1} k)$, the time dynamics $\exp(t X)$ decouples along invariant subspaces of $X$. When $X$ is diagonalizable over $\mathbb{C}$ (and in real canonical block form over $\mathbb{R}$), each invariant subspace is governed by one of two elementary spectral archetypes below.

*(Scope note: General existence of a real Jordan canonical basis for an arbitrary matrix $X \in M_d(\mathbb{R})$ is not promoted in the repo's Lean spine; instead, conjugation invariance, diagonal decoupling, and the explicit real normal-form blocks below are formalized directly.)*

### 5.2 Archetype 1 — 1D Real Scalar Eigenvalue $x \in \mathbb{R}$

On a 1D real invariant eigenspace $X v = x v$ (equivalently, the $1 \times 1$ generator $X = [x] \in M_1(\mathbb{R})$),
$$\exp(t X)\, v = e^{t x} v, \qquad \exp(t [x]) = [e^{t x}], \qquad q^\top \exp(t X)\, v = e^{t x}\, (q^\top v),$$
realized by the concrete translation-invariant encoding $F(t) = [e^{t x}]$, $G(s) = [e^{-s x}]$, $A(t) = [e^{t x}]$. Its asymptotic behavior for $t > 0$ and $t \to +\infty$ splits into a strict trichotomy:

| Regime | Algebraic Condition | Dynamics ($t > 0$) | Asymptotic Limit ($t \to +\infty$) | Attention Interpretation |
|---|---|---|---|---|
| **Exponential growth** | $x > 0$ | $e^{t x} > 1$, strictly increasing | $e^{t x} \to +\infty$ | Amplifies large positive relative offsets (unbounded blowup) |
| **Constant / time-independent** | $x = 0$ | $e^{0 \cdot t} = 1$ for all $t \in \mathbb{R}$ | $1$ | Stationary content-only mode (no positional sensitivity) |
| **Exponential decay** | $x < 0$ | $0 < e^{t x} < 1$, strictly decreasing | $e^{t x} \to 0$ | Temporal forgetting / decaying linear attention ($x = -\gamma < 0$) |

In decaying linear attention ($x = -\gamma < 0$), this scalar factor turns the causal recurrent state update $S_{n+1} = e^{-\gamma(t_{n+1}-t_n)} S_n + v_{n+1} k_{n+1}^\top$ into the pairwise exponentially decayed relative-position attention sum $\sum_{j \le n} \langle q, e^{-\gamma(t_n - t_j)} k_j \rangle v_j$.

### 5.3 Archetype 2 — 2D Complex-Conjugate Eigenvalue Pair $a \pm b i$

A complex-conjugate eigenvalue pair $\lambda = a \pm b i$ ($a, b \in \mathbb{R}$) is represented over $\mathbb{R}^2$ by the canonical $2 \times 2$ block
$$B(a, b) := \begin{pmatrix} a & -b \\ b & a \end{pmatrix} = a I_2 + b J, \qquad J := \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad J^2 = -I_2.$$

1. **Complex eigenstructure**: Extending $B(a, b)$ to $M_2(\mathbb{C})$, its exact eigenvalues are $a + b i$ and $a - b i$ (with no other eigenvalues), corresponding to the eigenvectors
   $$B(a, b) \begin{pmatrix} 1 \\ -i \end{pmatrix} = (a + b i) \begin{pmatrix} 1 \\ -i \end{pmatrix}, \qquad B(a, b) \begin{pmatrix} 1 \\ i \end{pmatrix} = (a - b i) \begin{pmatrix} 1 \\ i \end{pmatrix}.$$
2. **Commuting decomposition & factored exponential**: Because $I_2$ is central, $a I_2$ and $b J$ strictly commute ($[a I_2, b J] = 0$). Therefore the matrix exponential factors cleanly into isotropic radial scaling times a 2D planar rotation:
   $$\exp\bigl(t\, B(a, b)\bigr) = \exp(t a I_2)\, \exp(t b J) = \bigl(e^{a t} I_2\bigr)\, R(b t),$$
   where
   $$R(\theta) := \begin{pmatrix} \cos \theta & -\sin \theta \\ \sin \theta & \cos \theta \end{pmatrix}, \qquad R(\theta)^\top = R(-\theta) = R(\theta)^{-1}.$$
3. **Concrete translation-invariant realization & score**: Choosing
   $$F(t) = e^{a t} R(-b t), \qquad G(s) = e^{-a s} R(-b s)$$
   gives $F(t)^\top G(s) = e^{a(t-s)} R\bigl(b(t-s)\bigr) = \exp\bigl((t-s)\, B(a, b)\bigr)$, with relative attention score
   $$\langle F(t) q, G(s) k \rangle = e^{a(t - s)}\, \bigl\langle q, R\bigl(b(t - s)\bigr) k \bigr\rangle.$$
4. **Norm dynamics & RoPE specialization**: Because $R(\theta)$ is orthogonal ($\|R(\theta) v\|^2 = \|v\|^2$ for all $v \in \mathbb{R}^2$), the squared Euclidean norm evolves strictly through the real part $a$:
   $$\bigl\|\exp\bigl(t\, B(a, b)\bigr) v\bigr\|^2 = e^{2 a t} \|v\|^2.$$
   - **$a = 0$ (pure rotation / RoPE)**: $\| \exp(t\, B(0, b)) v \|^2 = \|v\|^2$; norm-preserving planar rotation at angular frequency $b$. Stacking $m$ independent $2 \times 2$ blocks with frequencies $b_1, \dots, b_m$ yields continuous RoPE.
   - **$a < 0$ (damped spiral)**: Exponentially decaying amplitude $e^{a t}$ combined with rotation $R(b t)$.
   - **$a > 0$ (expanding spiral)**: Exponentially growing amplitude $e^{a t}$ combined with rotation $R(b t)$.

### 5.4 Auxiliary Existing Repo Owner: Defective Jordan Blocks ($k \times k$)

Beyond the diagonalizable 1D real and 2D complex-conjugate spectral archetypes of R1, a non-diagonalizable generator contains defective Jordan blocks $J_k(\lambda) = \lambda I_k + N_k$ ($N_k^k = 0$), which the repository also formalizes as auxiliary owners. Their matrix exponential truncates to a degree-$(k - 1)$ polynomial in $t$ times $e^{\lambda t}$:
$$\exp\bigl(t\, J_k(\lambda)\bigr) = e^{\lambda t} \sum_{m=0}^{k-1} \frac{t^m}{m!} N_k^m.$$
In particular, $k = 2$, $\lambda = 0$ ($N_2^2 = 0$, $\exp(t N_2) = I_2 + t N_2$) recovers the linear relative-position **ALiBi** bias $-p(t - s)$ when paired with fixed slope/clock coordinates.

---

## 6. Lean 4 Owner & Theorem Cross-Reference Table

The table below maps each derivation step and archetype to the **upstream Lean 4 owners**, the **formalized declarations in `PositionalEncodingArchetypes.lean`**, and the **companion `#print axioms` audit and black-box acceptance checks in `PositionalEncodingArchetypesAudit.lean`**.

| Catalog Item | Upstream Lean 4 Owner(s) | Formalized Declarations & Audit (`PositionalEncodingArchetypes.lean`, `PositionalEncodingArchetypesAudit.lean`) |
|---|---|---|
| **§1 Bilinear pairing & relative operator** `⟨F(t)q, G(s)k⟩ = ⟨q, F(t)ᵀG(s)k⟩` | `PositionalEncodingRepresentation.lean`: `attentionScore`, `transformed_attentionScore_eq_relative`, `transformed_attentionScore_depends_only_on_difference` | `continuousTime_attentionScore_eq_relative` |
| **§2 Translation invariance, `A(0)=I`, & invertibility** `F(t)ᵀ = G(t)⁻¹` | `PositionalEncodingGroupTheory.lean`: `EncMatrix`, `PositionalEncoding`, `TranslationInvariantEncoding`; `PositionalEncodingRepresentation.lean`: `TranslationCovariantModifiers`, `TranslationCovariantModifiers.keyFactor_eq_inv_queryFactor`, `TranslationCovariantModifiers.keyFactor_mul_queryFactor`, `TranslationCovariantModifiers.relativeUnit_zero` | `encoding_transpose_mul_self`, `encoding_self_mul_transpose`, `encoding_isUnit_keyFactor`, `encoding_isUnit_queryTranspose`, `encoding_queryTranspose_eq_inv_keyFactor`, `encoding_keyFactor_eq_inv_queryTranspose`, `encoding_queryFactor_eq_inv_keyFactor_transpose`, `toTranslationCovariantModifiers`, `toTranslationCovariantModifiers_relativeModifier`, `toRealOneParameterFlow`, `toRealOneParameterFlow_eval` |
| **§3 One-parameter group law** `A(s)A(t) = A(s+t)`, `A(-t) = A(t)⁻¹` | `PositionalEncodingGroupTheory.lean`: `OneParameterGroup`, `translation_invariance_implies_one_parameter_group`; `PositionalEncodingRepresentation.lean`: `TranslationCovariantModifiers.relativeUnit_add`, `TranslationCovariantModifiers.factorization_eq_relativeUnit`, `TranslationCovariantModifiers.relativeHom`; `HypercomplexOneParameterFlows.lean`: `RealOneParameterFlow`, `RealOneParameterFlow.eval_zero`, `RealOneParameterFlow.eval_add` | `encoding_relative_neg_mul`, `encoding_relative_neg_eq_inv` |
| **§4 Differentiability at `0`, matrix ODE, & `A(s) = exp(sX)`** | `PositionalEncodingGroupTheory.lean`: `Generator`; `PositionalEncodingRepresentation.lean`: `hasDerivAt_eval_mul_generator`, `eval_eq_exponential_of_hasDerivAt_zero`, `eval_eq_exponential`, `relativeModifier_eq_exponential_of_hasDerivAt_zero` *(scoped to `E →L[ℝ] E`)* | `matrix_oneParamGroup_hasDerivAt_mul_generator`, `matrix_oneParamGroup_commute_generator`, `matrix_oneParamGroup_hasDerivAt_generator_mul`, `matrix_oneParamGroup_eq_exp`, `translationInvariantEncoding_eq_exp`, `translationInvariantEncoding_attentionScore_eq_exp` |
| **§5.1 Conjugation invariance & diagonal decoupling** | `PositionalEncodingClassification.lean`: `exp_smul_units_conj`, `exp_smul_units_conj_complex`, `attentionScore_conj_change_of_basis`, `exp_smul_diagonal`, `attentionScore_diagonal_exp`, `attentionScore_diagonalizable_exp`; `PositionalEncodingRepresentation.lean`: `diagonal_generator_exponential`, `diagonal_generator_attentionScore` | `exp_smul_mulVec_of_eigenvector`, `exp_smul_mulVec_of_eigenvector_complex`, `attentionScore_exp_eigenvector` |
| **§5.2 Archetype 1: 1D real scalar (`x > 0`, `x = 0`, `x < 0`)** | `PositionalEncodingRepresentation.lean`: `scalarDecayFlow`, `scalarDecayFlow_grows`, `scalarDecayFlow_neutral`, `scalarDecayFlow_decays`, `scalarDecayFlow_eq_exponential`, `exponentialDecayScore`; `PositionalEncodingClassification.lean`: `real_exp_growth_tendsto_atTop`, `real_exp_zero_const`, `real_exp_decay_tendsto_zero`, `real_exp_decay_le_one`, `decayFlow`, `linearAttentionState`, `linearAttentionReadout_eq_pairwise_sum`; `HypercomplexOneParameterFlows.lean`: `hyperbolic_eigenvalue_eq_one_or_neg_one`, `hyperbolicMat_growth`, `hyperbolicMat_decay` | `exp_smul_mat1`, `scalarEncoding1D`, `scalarEncoding1D_hasDerivAt_zero`, `scalarMode1D_growth_pos`, `scalarMode1D_growth_tendsto`, `scalarMode1D_zero_const`, `scalarMode1D_decay_lt_one`, `scalarMode1D_decay_tendsto_zero` |
| **§5.3 Archetype 2: 2D complex-conjugate pair (`a ± b i`)** | `PositionalEncodingClassification.lean`: `rotGen2`, `rotGen2_sq`, `realComplexBlock`, `rot2`, `rot2_transpose`, `rot2_mul_neg`, `rot2_neg_mul`, `realComplexBlock_eq_add`, `complexToMat2`, `complexToMat2_exp`, `exp_smul_realComplexBlock`, `exp_smul_rotGen2`, `ropeStackGenerator`, `ropeStack_relative_attentionScore`; `PositionalEncodingRepresentation.lean`: `continuousRopeLayer_relative_attentionScore`; `HypercomplexOneParameterFlows.lean`: `elliptic_eigenvalue_eq_I_or_neg_I`, `ellipticMat_rotation_pos`, `ellipticMat_rotation_neg`, `ellipticMat_rotation_norm` | `realComplexBlock_commute_parts`, `exp_smul_realScalar2`, `exp_smul_rotGen2_scaled`, `exp_smul_realComplexBlock_factored`, `realComplexBlockC`, `realComplexBlockC_mulVec_pos`, `realComplexBlockC_mulVec_neg`, `realComplexBlockC_hasEigenvalue_pos`, `realComplexBlockC_hasEigenvalue_neg`, `realComplexBlockC_eigenvalue_dichotomy`, `realComplexEncoding2D`, `realComplexEncoding2D_A_eq_exp`, `realComplexEncoding2D_attentionScore`, `rot2_dotProduct_self`, `realComplexBlock_flow_dotProduct_self`, `realComplexBlock_pure_rotation_at_zero_real_part` |
| **§5.4 Auxiliary: Defective Jordan blocks & ALiBi** | `PositionalEncodingClassification.lean`: `jordanShift`, `jordanBlock`, `exp_smul_jordanBlock`, `jordanBlock_kinematic_3x3`, `polynomialRelativePenalty_from_jordanBlock`, `alibi_recovered_from_jordanBlock_deg1`; `PositionalEncodingRepresentation.lean`: `alibiRelativeFlow`, `alibi_parabolic_bias`, `alibiAugmentedScore_eq`; `HypercomplexOneParameterFlows.lean`: `parabolicFlow_of_sq_eq_zero`, `parabolic_eigenvalue_eq_zero`, `parabolicMat_mulVec_zero`, `parabolicMat_mulVec_jordan` | *(Auxiliary existing owners; outside R1 diagonal/2D spectral scope)* |
| **Axiom & acceptance audit** | Upstream `#print axioms` checks in `PositionalEncodingArchetypesAudit.lean` (`translation_invariance_implies_one_parameter_group`, `eval_eq_exponential_of_hasDerivAt_zero`, `exp_smul_realComplexBlock`, `exp_smul_units_conj`) | `PositionalEncodingArchetypes.lean` (47 public declarations); `PositionalEncodingArchetypesAudit.lean` (`#print axioms` audit over all 47 public declarations in `PositionalEncodingArchetypes` plus 3 black-box acceptance examples) |
