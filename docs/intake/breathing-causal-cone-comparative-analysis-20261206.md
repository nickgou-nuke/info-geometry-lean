**Your framework connects closely to several established theories. The strongest connections are geometric modular flow in quantum field theory, Gibbs information geometry, isospectral matrix dynamics, and analysis in logarithmic scale.** There is an especially precise precedent for your expanding and contracting spherical picture: modular flow inside a causal diamond combines spherical geometry, fractional linear transformations, and logarithmic coordinates in one construction. [researchgate.net](https://www.researchgate.net/profile/Roberto-Longo-2/publication/38329217_Modular_structure_of_the_local_algebras_associated_with_the_free_massless_scalar_field_theory/links/02e7e52af259824770000000/Modular-structure-of-the-local-algebras-associated-with-the-free-massless-scalar-field-theory.pdf?utm_source=chatgpt.com)

The important question is how the different mathematical objects are connected. A scale transformation, a change in a probability distribution, a rotation of a matrix state, and physical time evolution each have their own invariants. Your framework becomes more informative when these transformations have explicit maps between them.

I would place it as follows.

| Part of your framework | Closest established setting | What makes the connection precise |
|---|---|---|
| Spherical light cone and logarithmic radius | Lorentzian and conformal geometry | Projectivizing null rays; dilation becomes translation in log radius |
| \(0,1,\infty\), moving reference scale, expanding and contracting spheres | Geometric modular flow | Fractional linear coordinates on a causal diamond |
| Gibbs matrices and entropy geometry | Noncommutative information geometry | Log partition function, BKM metric, exponential coordinates |
| Commutator plus double bracket | Lax equations and Brockett flows | Spectrum conservation and a monotone alignment functional |
| Accumulating counts followed by normalization | Compositional statistics and Poisson information geometry | Separate total intensity from normalized shape |
| Logarithmic oscillations and real internal rotations | Mellin analysis and discrete scale invariance | Fourier analysis of log scale |
| Keeping significant bits and discarding detail | Quantization, wavelets, coarse-graining | Explicit approximation maps and error bounds |
| A causal poset of archetypes | Order theory, with possible further causal interpretations | Specify what the elements represent and what each order relation means |

## 1. The closest physics precedent: modular flow in a causal diamond

### The cone geometry

Your positive null cone has the familiar parametrization

\[
C^+
=
\{(t,\mathbf x):t^2-\|\mathbf x\|^2=0,\ t>0\}
\cong
\mathbb R_{>0}\times S^2.
\]

Writing

\[
(t,\mathbf x)=r(1,\mathbf n),
\qquad \|\mathbf n\|=1,
\]

separates scale \(r\) from direction \(\mathbf n\). With \(u=\log r\),

\[
D_s:(r,\mathbf n)\mapsto(e^sr,\mathbf n)
\quad\Longleftrightarrow\quad
(u,\mathbf n)\mapsto(u+s,\mathbf n).
\]

This is an exact geometric correspondence. Its physical interpretation depends on whether the null vector represents a spacetime displacement, momentum, or another encoded quantity.

### Where \(0,1,\infty\) and spherical expansion/contraction meet

Hislop and Longo established geometric modular transformations for double-cone algebras of the free massless scalar field. This is a rigorous field-theoretic precedent involving a specified field, vacuum state, and local observable algebra. Their local algebras have type III structure, which is an important additional ingredient beyond a finite matrix model. [researchgate.net](https://www.researchgate.net/profile/Roberto-Longo-2/publication/38329217_Modular_structure_of_the_local_algebras_associated_with_the_free_massless_scalar_field_theory/links/02e7e52af259824770000000/Modular-structure-of-the-local-algebras-associated-with-the-free-massless-scalar-field-theory.pdf?utm_source=chatgpt.com)

For a conformal field theory in the vacuum, consider the causal diamond

\[
D_R=\{(t,\mathbf x):|t|+r<R\},
\qquad r=\|\mathbf x\|.
\]

Use null coordinates \(x_\pm=t\pm r\), and define

\[
q_\pm=\frac{R+x_\pm}{R-x_\pm}.
\]

This sends

\[
-R\mapsto0,\qquad 0\mapsto1,\qquad R\mapsto\infty.
\]

In these coordinates, the geometric modular flow is

\[
\boxed{q_\pm(s)=e^{2\pi s}q_\pm(0).}
\]

Consequently,

\[
\eta_\pm=\log q_\pm
\quad\Longrightarrow\quad
\eta_\pm(s)=\eta_\pm(0)+2\pi s.
\]

These equations are a rewriting of the causal-diamond flow given by Casini, Huerta, and Myers. The field transformation also includes the appropriate conformal weight. [arxiv.org](https://arxiv.org/pdf/1102.0440?utm_source=chatgpt.com)

Differentiating gives

\[
\frac{dt}{ds}
=
\frac{\pi}{R}(R^2-t^2-r^2),
\qquad
\frac{dr}{ds}
=
-\frac{2\pi}{R}tr.
\]

Thus a noncentral spherical trajectory expands while \(t<0\), reaches its maximum radius at \(t=0\), and contracts while \(t>0\). The tips are approached as \(s\to\pm\infty\).

This joins several of your motifs:

\[
\boxed{
\text{causal diamond}
\longleftrightarrow
\text{projective }(0,1,\infty)
\longleftrightarrow
\text{positive dilation}
\longleftrightarrow
\text{logarithmic translation}.
}
\]

It gives **one expansion and contraction**. Repeated periodic breathing would require an additional dynamical mechanism.

There is also a distinction between the objects being evolved. Modular evolution acts on observables and preserves its defining state. A density matrix moving around a conjugacy orbit is a different dynamical assignment. Connes and Rovelli’s *thermal time hypothesis* proposes a physical interpretation of state-selected modular evolution as time; that interpretation adds a physical hypothesis to the mathematical modular construction. [arxiv.org](https://arxiv.org/pdf/gr-qc/9406019?utm_source=chatgpt.com)

### Two nearby connections

**Celestial representations.** On the massless momentum cone,

\[
p=E(1,\mathbf n),
\]

one can Mellin-transform the energy coordinate. Pasterski and Shao use this to construct conformal bases for massless wave solutions. This is a direct precedent for treating a null direction and a logarithmic scale frequency as complementary coordinates. Connecting your cone to this construction requires a momentum interpretation, the appropriate measure, and a wave equation. [arxiv.org](https://arxiv.org/pdf/1705.01027?utm_source=chatgpt.com)

**Radial quantization.** In Euclidean conformal geometry, logarithmic radius converts punctured space into a cylinder:

\[
\mathbb R^d\setminus\{0\}
\cong
\mathbb R\times S^{d-1}.
\]

The dimensional distinction matters: Euclidean four-dimensional radial quantization uses \(S^3\); null directions in Lorentzian \(3+1\) dimensions form \(S^2\). [arxiv.org](https://arxiv.org/pdf/1303.1111?utm_source=chatgpt.com)

## 2. Your matrix dynamics fit Brockett flows and geometric mechanics

Consider the matrix equation we have been working with:

\[
\dot\rho=[\Omega,\rho]+[\rho,[\rho,H]].
\]

Its double-bracket part has a direct precedent in Brockett’s work on matrix diagonalization, sorting, and optimization. These flows turn algebraic tasks into continuous dynamical systems on matrix orbits. [gwern.net](https://gwern.net/doc/math/1988-brockett.pdf?utm_source=chatgpt.com)

The structural identity is

\[
\dot\rho=[B(\rho),\rho],
\qquad
B(\rho)=\Omega-[\rho,H].
\]

When \(\rho,H\) are symmetric and \(\Omega\) is skew-symmetric, \(B(\rho)\) is skew-symmetric. On an interval where the solution exists, this gives an orthogonal similarity evolution

\[
\rho(t)=Q(t)\rho(0)Q(t)^T.
\]

The eigenvalues remain fixed. Consequently, every spectral quantity remains fixed, including

\[
\operatorname{tr}(\rho^k)
\quad\text{and}\quad
S(\rho)=-\operatorname{tr}(\rho\log\rho).
\]

This explains the relation to your “equientropic sheets”: a fixed-spectrum orbit lies inside an entropy level set. For matrices of dimension at least three, an entropy level set generally contains several different spectra, so it is larger than one orbit.

### Your periodic-rigidity result has a clear dynamical meaning

Under the hypotheses used in that result, including \([\Omega,H]=0\),

\[
L(\rho)=\operatorname{tr}(\rho H)
\]

satisfies

\[
\frac{dL}{dt}
=
\operatorname{tr}\!\left([\rho,H]^T[\rho,H]\right)
=
\|[\rho,H]\|_F^2
\ge0.
\]

If the trajectory is periodic, \(L\) must return to its initial value. Therefore

\[
[\rho,H]=0
\]

throughout the trajectory, and the double-bracket term vanishes. Periodic reversible motion can remain through

\[
\dot\rho=[\Omega,\rho].
\]

So your theorem already tells us something substantive about a proposed breather: **under these hypotheses, a periodic orbit cannot sustain a nonzero double-bracket contribution.**

The purity identity gives a second constraint. For

\[
R_a(\rho)=\frac{I}{n}+a\left(\rho-\frac{I}{n}\right),
\]

one has

\[
\operatorname{tr}(R_a(\rho)^2)
=
\frac1n+
a^2\left(\operatorname{tr}(\rho^2)-\frac1n\right).
\]

For a nonuniform symmetric state, an equal-purity transformation of this form with \(a\ge0\) forces \(a=1\). Genuine contraction toward \(I/n\) changes the spectrum and therefore needs another evolution law.

### Relation to metriplectic dynamics and GENERIC

The GENERIC framework combines reversible and irreversible dynamics as

\[
\dot x=L(x)\,dE+M(x)\,dS,
\]

with a Poisson operator \(L\), a symmetric positive semidefinite operator \(M\), and degeneracy conditions

\[
L\,dS=0,
\qquad
M\,dE=0.
\]

These imply energy conservation and nonnegative entropy production. The Poisson identity and the degeneracy conditions are essential parts of the construction. [researchgate.net](https://www.researchgate.net/publication/235565900_Dynamics_and_thermodynamics_of_complex_fluids_I_Development_of_a_general_formalism?utm_source=chatgpt.com)

Your commutator/double-bracket decomposition is closely related in form. A full GENERIC identification would specify \(E,S,L,M\) and prove those conditions. In particular, the increasing observable \(\operatorname{tr}(\rho H)\) needs an explicit thermodynamic interpretation before being called entropy.

There is also a geometric qualification concerning Souriau-style orbit language. A real symmetric orbit

\[
O(n)/C_{O(n)}(\rho)
\]

is not automatically a symplectic coadjoint orbit. For example, the orbit of a real symmetric \(2\times2\) matrix with distinct eigenvalues is one-dimensional and therefore cannot carry a symplectic form. The familiar unitary orbit of a complex Hermitian matrix has the standard coadjoint interpretation. A real formulation can recover compatible structures by adding the appropriate internal phase structure. [Springer Nature Link](https://link.springer.com/article/10.1140/epjp/s13360-020-00537-y?utm_source=chatgpt.com)

## 3. Gibbs geometry gives your framework a strong statistical foundation

For a symmetric matrix \(K\), define

\[
F(K)=\log\operatorname{tr}(e^K),
\qquad
\rho_K=\frac{e^K}{\operatorname{tr}(e^K)}.
\]

The first derivative is

\[
dF_K(A)=\operatorname{tr}(\rho_K A).
\]

The Hessian is

\[
d^2F_K(A,B)
=
\int_0^1
\operatorname{tr}
\left(
\rho_K^s\widetilde A\,
\rho_K^{1-s}\widetilde B
\right)\,ds,
\]

where

\[
\widetilde A=A-\operatorname{tr}(\rho_KA)I.
\]

This is the Bogoliubov–Kubo–Mori geometry in exponential coordinates. In density coordinates, the corresponding metric is

\[
g_\rho(X,Y)
=
\operatorname{tr}\!\left(X\,D\log_\rho[Y]\right).
\]

The covariance operator in exponential coordinates and the metric operator in density coordinates are related through the change of coordinates. [ms.mcmaster.ca](https://ms.mcmaster.ca/~grasselli/GrasselliStreater01.pdf?utm_source=chatgpt.com)

One immediate consequence of the definitions is the scalar gauge freedom

\[
\rho_{K+cI}=\rho_K.
\]

Accordingly, the Hessian on all \(K\)-coordinates has a scalar null direction. A nondegenerate parameter metric requires fixing that freedom or passing to the quotient.

Also keep the three possible generators distinct:

\[
K_{\mathrm{Gibbs}}=-\beta H_{\mathrm{physical}},
\qquad
K_{\mathrm{modular}}=-\log\rho,
\qquad
H_{\mathrm{double\ bracket}}.
\]

They can be related in a chosen model. The notation alone does not identify them.

### The intensity–shape decomposition extends to full matrices

There is a useful exact calculation here, retaining noncommutativity.

Let \(W>0\), and write

\[
W=Z\rho,
\qquad
Z=\operatorname{tr}W,
\qquad
\operatorname{tr}\rho=1.
\]

Equip the positive matrix cone with

\[
g_W(U,V)=\operatorname{tr}\!\left(U\,D\log_W[V]\right).
\]

For a tangent variation \(dW=\rho\,dZ+Z\,d\rho\), with \(\operatorname{tr}(d\rho)=0\), differentiation of the matrix logarithm gives

\[
\boxed{
g_W(dW,dW)
=
\frac{dZ^2}{Z}
+
Z\,g_\rho(d\rho,d\rho).
}
\]

The cross term vanishes because \(d\rho\) is trace zero.

This is a precise mathematical realization of **radial intensity plus normalized matrix shape**. It is an additional smooth-matrix derivation here; I am not treating it as a newly compiler-checked theorem.

### For counts, the same separation follows from a specific observation model

Suppose the allowed count bins satisfy

\[
C_a\sim\operatorname{Poisson}(\mu_a),
\qquad
\mu_a=Zp_a,
\qquad
\sum_a p_a=1.
\]

Then the likelihood separates into a Poisson distribution for the total count and a conditional multinomial distribution for its allocation.

Direct calculation gives the Fisher metric

\[
\begin{aligned}
ds^2
&=\sum_a\frac{d\mu_a^2}{\mu_a}\\
&=\frac{dZ^2}{Z}
+
Z\sum_a\frac{dp_a^2}{p_a}.
\end{aligned}
\]

The square-root coordinates

\[
y_a=2\sqrt{\mu_a}
\]

make this Euclidean:

\[
ds^2=\sum_a dy_a^2,
\qquad
\|y\|^2=4Z.
\]

This connects the count cone to the established square-root representation of Fisher geometry on probability distributions. [projects.csail.mit.edu](https://projects.csail.mit.edu/atemuri/wiki/images/f/fe/SrivastavaJermynJoshiCVPR2007.pdf?utm_source=chatgpt.com)

The statistical sphere has dimension determined by the number of bins. Its Fisher metric is positive definite; the metric induced on a Lorentzian null cone is degenerate. A shared radial/spherical parametrization therefore supplies a useful structural correspondence, while an identification with physical spacetime needs additional structure.

Aitchison’s compositional analysis supplies another direct connection: normalized proportions describe relative composition, while normalization removes total abundance. For your data, the natural retained object is therefore

\[
(N,p),
\qquad
N=\sum_a C_a,
\qquad
p_a=C_a/N,
\]

with exposure information included where relevant. [leg.ufpr.br](https://leg.ufpr.br/lib/exe/fetch.php/pessoais:abtmartins:thestatisticalanalysisofcompositionaldata.pdf?utm_source=chatgpt.com)

## 4. Logarithmic scale connects directly to signal processing

### Mellin analysis is Fourier analysis of scale

For functions on positive radius, use the dilation action

\[
(D_sf)(r)=f(e^{-s}r).
\]

After setting \(u=\log r\),

\[
g(u)=f(e^u)
\quad\Longrightarrow\quad
(D_sf)(e^u)=g(u-s).
\]

Thus multiplicative scale becomes additive translation. This is the basic representation-theoretic reason for using the Mellin transform in scale analysis. The measure and amplitude factors depend on whether the signal is treated with \(dr/r\), \(dr\), or another physical measure. [The Mellin Transform](https://www.jeanphilippeovarlez.com/publications/ewExternalFiles/the%20mellin%20.pdf?utm_source=chatgpt.com)

You can express the scale frequencies entirely with real operators:

\[
\mathbf M_\omega[f]
=
\int_0^\infty
f(r)
\begin{pmatrix}
\cos(\omega\log r)\\
\sin(\omega\log r)
\end{pmatrix}
\frac{dr}{r}.
\]

Substitution gives

\[
\boxed{
\mathbf M_\omega[D_sf]
=
R_{\omega s}\,\mathbf M_\omega[f].
}
\]

A radial dilation becomes a rotation of a two-component real coefficient. This provides a concrete signal-processing interpretation of your internal phase operator.

### Loxodromic motion and discrete scale invariance

Let

\[
J^2=-I,
\qquad
A=\alpha I+\beta J.
\]

Then

\[
e^{uA}
=
e^{\alpha u}
\bigl(\cos(\beta u)I+\sin(\beta u)J\bigr).
\]

This combines amplitude scaling with rotation as logarithmic scale changes.

The corresponding scalar phenomenon is discrete scale invariance:

\[
f(\lambda r)=\lambda^\alpha f(r).
\]

Its general form is

\[
f(r)=r^\alpha
P\!\left(\frac{\log r}{\log\lambda}\right),
\qquad
P(v+1)=P(v).
\]

This is the established mathematical source of log-periodic corrections and what are often called complex scaling exponents. Your real \(2\times2\) rotation blocks encode the same oscillatory structure. [arxiv.org](https://arxiv.org/pdf/cond-mat/9707012?utm_source=chatgpt.com)

### Your “reset the scale to one” has a precise quotient interpretation

For any \(r>0\), write

\[
r=2^k m,
\qquad
k=\lfloor\log_2r\rfloor,
\qquad
1\le m<2.
\]

The mantissa \(m\) repeatedly returns to the reference interval while \(k\) records accumulated scale.

If you deliberately identify scales differing by powers of two, then

\[
\mathbb R_{>0}/2^{\mathbb Z}
\cong
\mathbb R/(\log2)\mathbb Z
\cong S^1.
\]

**This quotient produces a genuine circular scale variable.** Its lifted logarithm accumulates integer multiples of \(\log2\). That is one rigorous way to formulate a winding remainder associated with repeated scale resets.

The choice of quotient is essential. On \(\mathbb R_{>0}\), the real logarithm is single-valued. Likewise,

\[
C^+\cong\mathbb R\times S^2
\]

is simply connected, so removing its apex does not itself generate loop monodromy.

To obtain monodromy, specify a base space and a representation

\[
\pi_1(X)\longrightarrow GL(V),
\]

or specify a connection whose holonomy is being studied. Your unipotent operators

\[
M(c)=I+cN,\qquad N^2=0
\]

satisfy an additive composition law; identifying them as monodromy requires the corresponding loops or transport law.

### Significant bits and wavelet detail describe different approximation operations

Keeping \(b\) fractional bits of a normalized value gives a quantization error below \(2^{-b}\). This controls numerical precision.

Wavelets organize information by spatial or temporal resolution through decompositions such as

\[
V_{j+1}=V_j\oplus W_j.
\]

Discarding \(W_j\)-components removes detail at specified scales, with reconstruction error determined by the discarded coefficients. Mallat’s multiresolution framework makes this relationship explicit. [di.ens.fr](https://www.di.ens.fr/~mallat/papiers/MallatTheory89.pdf?utm_source=chatgpt.com)

Both are relevant to your measurement picture. A claim of fractal behavior additionally needs a scaling law for a specified object, over a supported range of scales.

### Relation to Wilsonian renormalization

Wilsonian renormalization combines elimination or averaging of degrees of freedom with rescaling and a transformation of the effective model. Dividing by a norm supplies the rescaling part; a full renormalization operation also needs the coarse-graining map and the induced change in parameters. [Nobel Lecture](https://home.agh.edu.pl/~kozlow/fizyka/Zjawiska%20krytyczne/wilson-lecture.pdf?utm_source=chatgpt.com)

Recurrent behavior in scale is physically meaningful in some theories. Three-body effective theories exhibit limit-cycle behavior in their running interaction, and Efimov physics supplies an experimentally observed setting associated with discrete scaling. This establishes a precedent for recurrence in scale; its parameter is scale rather than ordinary laboratory time. [arxiv.org](https://arxiv.org/pdf/nucl-th/9809025?utm_source=chatgpt.com)

For data analysis, log-periodicity deserves a specific negative control. Huang and collaborators showed that logarithmic sampling combined with cumulative or smoothing operations can generate apparent log-periodic structure in finite data. A suitable test should pass simulated null data through the complete analysis pipeline. [arxiv.org](https://arxiv.org/abs/cond-mat/9911421?utm_source=chatgpt.com)

## 5. Your asymmetric matrices connect to transport and directed statistical models

This is where the framework can become directly useful for your coincidence data.

### Count normalization and trace normalization are separate operations

For an entrywise nonnegative matrix \(C\),

\[
N=\sum_{i,j}C_{ij}
\]

is the total count.

When the diagonal is removed,

\[
\operatorname{tr}C=0
\]

even if \(N>0\). Thus

\[
C/N
\]

is a normalized joint count table, while direct trace normalization of \(C\) cannot produce a density matrix.

Entrywise nonnegativity also differs from positive semidefiniteness. Indeed, a positive semidefinite matrix whose entire diagonal vanishes must be zero.

### Sinkhorn normalization has a precise statistical interpretation

Sinkhorn scaling seeks positive diagonal matrices such that

\[
S=D_1CD_2
\]

is doubly stochastic. For a square nonnegative matrix, finite positive diagonal factors exist exactly under the total-support condition: every positive entry must belong to a positive permutation diagonal. Structural zeros therefore affect existence and uniqueness. [msp.org](https://msp.org/pjm/1967/21-2/pjm-v21-n2-p14-s.pdf?utm_source=chatgpt.com)

More generally, prescribed marginals lead to the entropy-projection problem

\[
\min_{P\mathbf1=a,\;P^T\mathbf1=b}
D_{\mathrm{KL}}(P\|K).
\]

Under appropriate support conditions, the solution has the diagonal-scaling form

\[
P=\operatorname{diag}(u)\,K\,\operatorname{diag}(v).
\]

This connects your normalization to entropic transport and the static Schrödinger problem. A dynamical Schrödinger bridge additionally specifies a reference path law. [math.ucdavis.edu](https://www.math.ucdavis.edu/~saito/data/acha.read.s19/leonard_survey-schroedinger-problem-optxport.pdf?utm_source=chatgpt.com)

When differing total intensities matter, unbalanced transport supplies models that penalize marginal discrepancies instead of enforcing equal masses exactly. Those penalties encode modeling choices. [arxiv.org](https://arxiv.org/html/1607.05816v2?utm_source=chatgpt.com)

### Cross-ratios give you exact calibration invariants

For positive entries on a four-cycle,

\[
\frac{S_{ij}S_{k\ell}}{S_{i\ell}S_{kj}}
=
\frac{C_{ij}C_{k\ell}}{C_{i\ell}C_{kj}}.
\]

This follows directly because the row and column factors cancel.

Taking logarithms,

\[
\log S_{ij}
=
\log C_{ij}+a_i+b_j.
\]

Row and column rescaling adds potentials on the vertices of the bipartite support graph. Alternating sums around cycles remain invariant.

That gives a concrete link among contingency tables, calibration, graph cycles, and gauge-like transformations. With a removed diagonal, use cycles supported by positive entries; expressions dividing by a missing diagonal entry are undefined.

A doubly stochastic matrix can still encode a directed circulation. Balancing alone does not establish reversibility or a physical causal model.

### Preserve direction when mapping the data into Gibbs states

The Gram matrices

\[
CC^T,\qquad C^TC
\]

are positive semidefinite, but even the pair can lose directed information.

For example, let

\[
C=
\begin{pmatrix}
0&1&0\\
0&0&1\\
1&0&0
\end{pmatrix}.
\]

Both \(C\) and its reverse \(C^T\) satisfy

\[
CC^T=C^TC=I.
\]

The two directed cycles therefore have identical Gram pairs.

**A concrete extension to formalize** is the following injective block encoding. For a specified dimensionless matrix \(X\in\mathbb R^{m\times n}\), with \(m,n\ge1\), and \(\varepsilon>0\), define

\[
G_\varepsilon(X)=
\begin{pmatrix}
I_m&X\\
X^T&X^TX+\varepsilon I_n
\end{pmatrix}.
\]

For any vectors \(u,v\),

\[
\begin{pmatrix}u\\v\end{pmatrix}^{T}
G_\varepsilon(X)
\begin{pmatrix}u\\v\end{pmatrix}
=
\|u+Xv\|^2+\varepsilon\|v\|^2.
\]

Hence \(G_\varepsilon(X)\) is strictly positive definite. Normalize it by

\[
\Phi_\varepsilon(X)
=
\frac{G_\varepsilon(X)}
{m+\|X\|_F^2+\varepsilon n}.
\]

This is a strictly positive, trace-one real matrix.

Its labeled blocks satisfy

\[
\Phi_{11}=\alpha I_m,
\qquad
\Phi_{12}=\alpha X,
\]

so

\[
\boxed{
X=\alpha^{-1}\Phi_{12},
\qquad
\alpha=\frac{\operatorname{tr}\Phi_{11}}m.
}
\]

The complete directed matrix is recoverable. Furthermore,

\[
\Phi_\varepsilon(UXV^T)
=
\operatorname{diag}(U,V)\,
\Phi_\varepsilon(X)\,
\operatorname{diag}(U,V)^T
\]

for orthogonal \(U,V\).

Finally,

\[
K_X=\log G_\varepsilon(X)
\quad\Longrightarrow\quad
\rho_{K_X}=\Phi_\varepsilon(X).
\]

This supplies an explicit bridge

\[
\boxed{
\text{directed matrix}
\longrightarrow
\text{faithful positive matrix}
\longrightarrow
\text{Gibbs coordinates}.
}
\]

The block labels and reference unit must be retained. Passing to an unrestricted conjugacy-orbit quotient would discard some of the information again. This construction is a statistical encoding with an exact decoder; a physical quantum-state interpretation would need a separate measurement model. These identities are mathematical deductions here, not a claim of a new Lean compilation.

## 6. Your poset connects to causal-set theory only after identifying its elements

The order construction itself is standard and precise:

\[
a\preceq b
\iff
\text{there is a dependency path from }a\text{ to }b,
\]

followed by

\[
a\sim b
\iff
a\preceq b\ \text{and}\ b\preceq a.
\]

The quotient is a partial order.

Three interpretations should be kept explicit:

| Order or causal structure | Elements | Meaning of the relation |
|---|---|---|
| Proof dependency poset | Definitions and propositions | One construction depends on another |
| Physical causal set | Spacetime events | One event can causally precede another |
| Statistical causal model | Variables or mechanisms | Interventions propagate through specified structural relations |

Causal-set theory proposes a locally finite event order as a fundamental spacetime structure, with further assumptions needed to recover continuum geometry and dynamics. A proof dependency poset supplies the order-theoretic ingredient, while event interpretation, local finiteness, and geometric reconstruction remain additional requirements. [mathweb.ucsd.edu](https://mathweb.ucsd.edu/~dmeyer/research/publications/SpacetimeCausalSet/SpacetimeCausalSet.pdf?utm_source=chatgpt.com)

Likewise, causal inference from data requires assumptions connecting observations to interventions or mechanisms. Early-to-late asymmetry can constrain such a model, but observational dependence alone does not determine intervention effects. [ics.uci.edu](https://ics.uci.edu/~sternh/courses/265/pearl_survey2009.pdf?utm_source=chatgpt.com)

The useful next question is therefore: **which map sends your formal objects to events, measurements, or mechanisms, and which relations does that map preserve?**

## 7. Historically challenged and alternative theories

### Weyl’s 1918 scale geometry

Weyl’s original proposal is closely related to your moving-unit picture. In modern notation, one can write

\[
\nabla g=-2A\otimes g,
\qquad
g\mapsto e^{2\lambda}g,
\qquad
A\mapsto A-d\lambda.
\]

Transport around a loop can produce a scale change

\[
\log\frac{\ell_{\mathrm{final}}}{\ell_{\mathrm{initial}}}
=
-\oint A.
\]

This is a literal scale-holonomy model.

Einstein’s objection, printed with Weyl’s paper, concerned the physical interpretation: clock rates and spectral frequencies would depend on their histories under the proposed identification. Weyl responded that the behavior of material clocks required a dynamical analysis. The historical dispute concerns that physical identification; the mathematical notion of a scale connection remains well defined. [neo-classical-physics.info](https://neo-classical-physics.info/uploads/3/4/3/6/34363841/weyl_-_grav._and_electr.pdf?utm_source=chatgpt.com)

For your framework, the pertinent question is whether changing the scale is a change of measurement convention or a transport law that predicts a measurable change when clocks or spectra are compared.

### Nottale’s scale relativity

Nottale’s scale-relativity program treats observational resolution as part of the description and develops additional postulates about fractal geometry and scale transformations. His proposed invariant minimal scale differs from the ordinary dilation group

\[
r\mapsto e^sr,
\]

which has no positive invariant radius.

The conceptual overlap with your moving observer scale and fractal trajectories is clear. Identifying the frameworks would require adopting and testing those additional postulates. The cited work presents the proposed theory; it does not supply independent empirical validation of your construction. [people-lux.obspm.fr](https://people-lux.obspm.fr/nottale/arIJMP2.pdf?utm_source=chatgpt.com)

### Real formulations of quantum theory

Your preference for real matrices has an exact algebraic realization:

\[
\mathcal R(A+iB)=
\begin{pmatrix}
A&-B\\
B&A
\end{pmatrix},
\qquad
J=
\begin{pmatrix}
0&-I\\
I&0
\end{pmatrix},
\qquad J^2=-I.
\]

The image consists of real operators commuting with \(J\). Multiplication and adjoints are preserved. For a complex density matrix \(\rho\), the real trace-one representative is \(\mathcal R(\rho)/2\).

The physical issue lies in the permitted states and subsystem composition rules. Renou and collaborators derived different network predictions for real and complex quantum theories under their independence assumptions. [arxiv.org](https://arxiv.org/abs/2101.10873?utm_source=chatgpt.com)

A March 2026 preprint by Hoffreumon and Woods argues that imposing source independence operationally, rather than as product-state independence, restores agreement for all finite protocols they consider. This is a recent preprint claim with explicitly different assumptions. [arxiv.org](https://arxiv.org/abs/2603.19208?utm_source=chatgpt.com)

Thus the empirical content of a real formulation depends on composition, preparation, and independence assumptions. Using real operators with a compatible \(J\) is an algebraic representation choice whose consequences can be specified exactly.

## 8. What would make the combined framework scientifically distinctive?

The strongest contribution would be a **verified chain from measurements to mathematical structure to testable predictions**.

For your framework, the following distinctions lead to concrete tests:

| Proposed behavior | Mathematical prediction | What to check in data |
|---|---|---|
| Intensity changes while shape is stable | \(C_2\approx aC_1\) | Compare normalized shapes while retaining totals and exposure |
| Fixed-spectrum orbit motion | Eigenvalues and all spectral moments are constant | Compare spectra with uncertainty, not only purity |
| Contraction toward a reference state | Spectrum and excess purity change | Fit an explicit mixing law and evaluate full matrix residuals |
| Scale covariance | Dilation becomes translation in log coordinates | Test shifts with the correct Jacobian and bin integration |
| Discrete scale invariance | Repeated structure at a fixed log frequency | Check held-out data, scale range, binning, and full-pipeline null simulations |
| Row/column calibration effects | Supported cycle cross-ratios remain invariant | Compare invariants before and after calibration or balancing |
| Direction-sensitive structure | Encoding distinguishes \(C\) from \(C^T\) | Verify reconstruction and preserve source/target labels |

For example, if actual spectral contraction is intended, an additional model could be

\[
\dot\rho=[\Omega,\rho]
-\gamma\left(\rho-\frac In\right),
\qquad
\Omega^T=-\Omega,\quad\gamma\ge0.
\]

It predicts

\[
\operatorname{tr}(\rho(t)^2)-\frac1n
=
e^{-2\gamma t}
\left(
\operatorname{tr}(\rho(0)^2)-\frac1n
\right).
\]

That is a measurable prediction of this chosen mixing law. The isospectral double-bracket model predicts constant purity instead.

I would prioritize three mathematical bridges:

1. **Directed data to Gibbs geometry:** prove positivity, injectivity, the exact decoder, and equivariance for a direction-preserving encoding.
2. **Dilation to signal analysis:** prove the log-coordinate intertwining with the correct measure and amplitude factors.
3. **Modular geometry to a physical model:** specify the observable algebra, state, localization, and interpretation of the flow parameter.

The framework’s strongest established foundation is therefore a combination of **information geometry, orbit dynamics, conformal modular geometry, and scale analysis**. Its potential contribution is the precise connection between those structures: retaining the information in the measurements, proving which transformations preserve which quantities, and deriving predictions that distinguish geometric rescaling, spectral mixing, and physical evolution.