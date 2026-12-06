# Breathing causal cone: mathematical contract and publication boundary

## Provenance and disposition

This work reconstructs the requested formalization against upstream
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. The request consists of the
"Breathing Causal Cone — Unified Formalization" conversation intake and the
subsequent request to compare it with physics, applied mathematics, signal
processing, and data analysis. The user then requested upstream publication.
The uploaded comparative analysis is preserved verbatim in
[the intake record](intake/breathing-causal-cone-comparative-analysis-20261206.md).
That record is input, not a certificate of any theorem it describes.

The previously reported local commits `986c1184298fc0db619517993185da9bcbf431f4`
and `4f2ed7baace722ac1054bb2b8606e29070d05439` could not be recovered from the
available object stores or upstream. This patch is a new reconstruction, not
an assertion that those commits or their old validation records were recovered.

Lean source and the accompanying verification record determine accepted scope.
The formulas below specify the theorem contracts; the physics comparisons and
the additional analytic bridges remain separate from compilation status.

## 1. Real Lorentz carrier and fixed screen

**Owner:** `InfoGeometry.Canonical.RealBreathingCone`.

**Reused owner:** `InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow`.
The existing matrices `P1`, `P0`, `P2`, `K3`, `J3`, and `eta4` are used without
changing their carrier, coordinates, or definitions.

Let

\[
V=\mathbb R^4,\qquad \eta=\operatorname{diag}(1,-1,-1,-1),
\]

\[
B(s)=L(s;2\pi,0)
=e^{2\pi s}P_1+e^{-2\pi s}P_2+P_0.
\]

The owner specializes the existing one-parameter group and proves:

\[
B(0)=I,\quad B(s+t)=B(s)B(t),\quad
B(s)B(-s)=B(-s)B(s)=I,
\]

\[
B(s)^T\eta B(s)=\eta,\quad \det B(s)=1,\quad
\frac{d}{ds}B(s)=2\pi K_3B(s),
\]

\[
B(s)(1,0,0,\pm1)=e^{\pm2\pi s}(1,0,0,\pm1),
\]

\[
\{v:\forall s,\ B(s)v=v\}
=\{v:P_0v=v\}
=\{v:v_0=v_3=0\}
=\ker K_3=\operatorname{range}P_0.
\]

The range/kernel equality uses native `LinearMap.range` and `LinearMap.ker`.
The additional rigidity statement is

\[
B(s)=I\iff s=0.
\]

Consequently this real boost has no nonzero real period. The fixed screen is
a two-dimensional spacelike vector subspace. The positive null cone is
three-dimensional, and its quotient by all positive radial dilations is a
two-dimensional celestial sphere. These are distinct carriers. The boost
acts on the projectivized cone, but generally changes a chosen radial section.
No isotropic radial dilation or periodic spherical motion is inferred from
this specialization.

## 2. Observational refinement as a native partial order

**Owner:** `InfoGeometry.Analysis.DyadicRefinement`.

For `k : ℕ`, define a real-valued quantizer using actual integer floor:

\[
\Pi_k(x)=\begin{cases}
\lfloor x2^k\rfloor/2^k,&0\leq x,\\
-\lfloor(-x)2^k\rfloor/2^k,&x<0.
\end{cases}
\]

The exact contracts are

\[
|x-\Pi_k(x)|<2^{-k},\qquad
\Pi_k(\Pi_l(x))=\Pi_{\min(k,l)}(x),
\]

\[
\Pi_k(2^m x)=2^m\Pi_{k+m}(x)\quad(k,m\in\mathbb N).
\]

Let

\[
x\sim_k y\iff\Pi_k(x)=\Pi_k(y),\qquad
R_k=\operatorname{ker}_{\mathrm{Setoid}}(\Pi_k).
\]

Then

\[
k\leq l\Longrightarrow R_l\subseteq R_k,
\qquad R_{k+1}\subsetneq R_k.
\]

The actual observational poset is Mathlib's `OrderDual (Setoid ℝ)`, and
`resolutionEmbedding` is a native `OrderEmbedding` from `ℕ` into it. This
orders partitions of real observations, rather than names assigned a rank.
The strictness witness is `2^{-(k+1)}` versus `0`.

An explicit counterexample is part of the target surface:

\[
\Pi_0\left(\frac32\frac34\right)=1
\ne0=\frac32\Pi_0\left(\frac34\right).
\]

Thus fixed-resolution equivariance under general positive dilations is false.
The coordinatewise equation `Π_k(B(s)x)=B(s)Π_k(x)` in the original intake
also cannot be inferred. No theorem about ambiguous binary expansions or an
unspecified `MSB_j` function is substituted for the partition theorem.

## 3. Faithful directed-matrix encoding

**Owner:** `InfoGeometry.Canonical.DirectedBlockEncoding`.

Let `m,n` be finite index types with decidable equality, and let
`X : Matrix m n ℝ`. Define

\[
G_\epsilon(X)=
\begin{pmatrix}I_m&X\\X^T&X^TX+\epsilon I_n\end{pmatrix},
\quad
T_X=\begin{pmatrix}I_m&X\\0&I_n\end{pmatrix},
\quad
D_\epsilon=\begin{pmatrix}I_m&0\\0&\epsilon I_n\end{pmatrix}.
\]

The factorization, decoding, determinant, and inverse contracts are

\[
G_\epsilon(X)=T_X^TD_\epsilon T_X,\quad T_X^{-1}=T_{-X},
\quad [G_\epsilon(X)]_{12}=X,
\]

\[
\epsilon>0\Longrightarrow G_\epsilon(X)\succ0,\qquad
\det G_\epsilon(X)=\epsilon^{|n|},
\]

\[
\operatorname{tr}G_\epsilon(X)
=|m|+\operatorname{tr}(X^TX)+\epsilon|n|,
\]

\[
\epsilon\ne0\Longrightarrow
G_\epsilon(X)^{-1}=
\begin{pmatrix}
I_m+\epsilon^{-1}XX^T&-\epsilon^{-1}X\\
-\epsilon^{-1}X^T&\epsilon^{-1}I_n
\end{pmatrix}.
\]

Both inverse identities are proved before identifying this expression with
Mathlib's matrix inverse. The two Gram products retain their actual orders and
dimensions; no commutativity assumption is used.

For `Nonempty m` and `ε > 0`, put

\[
\alpha_X=(\operatorname{tr}G_\epsilon(X))^{-1}>0,
\qquad \rho_X=\alpha_XG_\epsilon(X).
\]

Then `ρ_X` is positive definite with trace one. For every labeled source index
`i : m`,

\[
(\rho_X)_{ii}=\alpha_X,\quad
(\rho_X)_{12}=\alpha_XX,\quad
X=((\rho_X)_{ii})^{-1}(\rho_X)_{12}.
\]

Therefore `X ↦ ρ_X` is injective. The source index assumption is explicit and
provides a diagonal entry from which scale can be recovered. The decoder uses
the labeled blocks; an arbitrary conjugacy-orbit quotient is not part of this
claim. Fixed determinant does not assert fixed spectrum or fixed entropy.

The rectangular off-diagonal square

\[
\begin{pmatrix}0&X\\X^T&0\end{pmatrix}^2
=\operatorname{diag}(XX^T,X^TX)
\]

already belongs to `FlavorDiracGram.diracBlock_sq`; it is not duplicated here.
The faithful encoding retains `X` itself in addition to its Gram data.

## 4. Dependency order and archetype interpretation

The original eight named motifs are an intake vocabulary:

\[
\mathfrak A=\{a_{\rm stitch},a_{\rm Plucker},a_{\rm Palatini},
a_{\rm loom},a_{\rm cool},a_{\rm renorm},a_{\rm lox},a_{\rm breath}\}.
\]

No theorem in this patch asserts the proposed total order among them. An
accepted dependency edge is an actual use of a declaration in another checked
declaration's type or value. A rank can certify acyclicity; it must not create
the dependency relation.

The existing `OperatorContentNetwork.DependencyPoset` owns

\[
a\preceq_D b\iff
\operatorname{ReflTransGen}(\lambda a\ b,\ a\in\operatorname{deps}(b))\ a\ b,
\]

and its native `PartialOrder` when a rank strictly increases along every edge.
The new `OperatorContentNetwork.DependencyArchetypePoset` extends this to
arbitrary supplied dependency graphs by using native `Antisymmetrization`:

\[
a\sim_D b\iff(a\preceq_D b\land b\preceq_D a),\qquad
\mathcal A_D=\kappa/{\sim_D},\qquad
[a]\leq[b]\iff a\preceq_D b.
\]

The quotient projection is surjective, and it is injective whenever a strict
rank certificate exists. Thus cyclic dependency classes are identified
explicitly, while an acyclic ranked graph loses no keys. The generic theorem
does not manufacture a concrete graph or identify conceptual analogies.

The compilation audit supplies source-linked constant-dependency records;
its generated graph is scoped to the audited owners. These graph edges record
the chosen proofs, not unique logical necessity or a physical UV-to-IR flow.

The observational order from section 2 is a different poset. Neither order
is identified with spacetime causality. Such an identification requires a map
between specified carriers and an order-preservation theorem.

## 5. Original-intake corrections and open bridges

| Intake claim | Exact disposition |
|---|---|
| Three-projector decomposition and real `B(s)` | Existing Lorentz matrices are reused; the new owner identifies the common fixed space and rules out a nonzero real period. |
| `¼ tr P0 = ½` interpreted as equal entropy | This is normalized rank. A state, entropy functional, and a constancy theorem are additionally required. |
| `ran P0` lies in an entropy level set of a scalar function `S(ν)` | No map from the screen to `ν` is specified; the inclusion is not a typed mathematical statement until that map is supplied. |
| Winding `w_n=(2πi)⁻¹∮d log Ω=2πin` | The normalized winding is `n`; the raw logarithmic increment is `2πin`. They cannot be identified. |
| `Im(w_n/i)=2πn` when `w_n=2πin` | The left side is zero. `Im(w_n)=2πn` is the appropriate raw-increment readout. |
| The whole locus `Q=0` is the apex | It is the null cone; its apex is the origin. A winding domain and loop must be specified. |
| Complex winding forces integer steps of a real boost | Open bridge. The complex winding owner does not supply a map to the real boost parameter. |
| Split-signature `ℝ²,²` twistor incidence identifies the `ℝ¹,³` carrier | Open bridge. Different real forms require explicit constructions. |
| `N/N=1` is an RG fixed point | Valid scalar division requires `N≠0`. An RG action and its fixed points have not been defined by this normalization. |
| `B(0)=I` supplies a renormalization fixed point | It is the identity element of a flow; the proposed RG relation remains open. |
| More bits preserve earlier observations | Realized by nested quantization and strict refinement of actual fiber equivalence relations. |
| Fixed-resolution quantization commutes with the boost | Not promoted; a positive-dilation counterexample is included and the correct dyadic shifted-index law is proved. |
| The eight names form an emergent physical chain | Not promoted. The dependency poset uses actual declaration dependencies; the observation poset uses partitions. |
| `M_n` is a `ℤ`-action on a poset containing only `M0,M1,M∞` | A carrier and action law are missing. No such action is asserted. |

## 6. Relation to established theories: mathematical scope

The uploaded comparison provides the longer discussion and source URLs. The
connections below are contracts for future work, not new compiler results.

| Setting | Precise connection | Additional obligation |
|---|---|---|
| Lorentz and modular geometry | Reciprocal null eigenvalues and transverse fixed screen | A field, local observable algebra, state, and modular-action identification for a QFT claim |
| Conformal causal diamonds | `q±=(R+x±)/(R−x±)`, followed by `q±(s)=exp(2πs)q±(0)` | Domain, coordinate equivalence, conformal action, and a theorem connecting it to the desired physical model |
| Gibbs information geometry | Faithful SPD encoding, positive trace-one normalization | Connect the new encoding to the existing native matrix logarithm/exponential API |
| Brockett and Lax dynamics | Existing commutator form and spectral-moment conservation | The Lyapunov claim requires its actual hypotheses, including the Hamiltonian/rotation compatibility used by the owner |
| Quantization and multiresolution analysis | Nested quantizers and a strict partition order | A sampling model, transform, measure, and stability analysis for an application |
| Mellin analysis | Positive dilation becomes translation in logarithmic radius | Measure and amplitude factors; a signal model and null controls for observed log-periodicity |
| Poisson/compositional statistics | Separate total intensity from normalized shape | A probabilistic data-generating model; BKM geometry of an encoding does not automatically equal its original Fisher metric |

The inspected existing owners include `RealMatrixGibbs`,
`RealMatrixGibbsRadialChart`, `RealMatrixGibbsOrbit`, `RealDensityRadialFlow`,
`NoncommutativeGibbsBKMHessianBridge`,
`SouriauMetriplecticAttentionCasimirPoset`, and
`SouriauMetriplecticAttentionTrajectory`. Their imported analytic statements
are not re-certified by a source-only audit or by compiling the new finite
encoding owner.

Explicit analytic debt includes the unnormalized BKM radial/shape splitting.
Its domain assumptions are `Z > 0`, positive definite `ρ`, `tr ρ = 1`,
real scalars `a,b`, and self-adjoint tangent matrices `A,B` with
`tr A = tr B = 0`:

\[
W=Z\rho,\quad \operatorname{tr}\rho=1,\quad
g_{Z\rho}(a\rho+ZA,b\rho+ZB)=ab/Z+Zg_\rho(A,B),
\]

and its pullback along the new encoder. For nonlinear `K(X)=log Gε(X)`, the
Hessian chain rule also contains the term

\[
\operatorname{tr}\bigl(\rho_X D^2K_X[A,B]\bigr).
\]

An additive Gibbs-Hessian theorem cannot erase that term. None of these
analytic or empirical claims is placed in a Lean structure field and then
reported as a proved construction.

## 7. Verification contract

The pins remain Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

Verification uses the repository's shared build lock, exact selected source
closure, declaration enumeration, transitive axiom audit, source hashes, and
independent semantic review. The allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, custom axiom,
`native_decide`, unsafe proof shortcut, or assumed desired conclusion is
introduced.

The existing source-closure checker contained an unfinished
`subprocess.check_output` call in its baseline-source comparison. The patch
restores its closing arguments without relaxing any comparison or audit gate.
Its existing ten audit-scope regression tests pass. Root Lake and publication
gate outcomes must be recorded separately from focused theorem compilation.
