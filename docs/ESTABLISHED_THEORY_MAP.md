# Established theory map: algebra, dynamics, inference, and scale

Source review date: 2026-12-07. This note compares the inspected repository
constructions with original research and derives several interpretation
checks. It does not report completed compilation. Consult the
[validation record](CONCRETE_SPINOR_CARTAN_BRIDGES_VALIDATION.md),
[theorem contract](CONCRETE_SPINOR_CARTAN_BRIDGES_CONTRACT.md), and
[independent review](CONCRETE_SPINOR_CARTAN_BRIDGES_REVIEW.md) for acceptance
status and exact hypotheses. The statistical and truncation derivations are explanatory mathematics,
not newly verified Lean declarations.

## 1. What the local algebra establishes

The strongest comparisons start with an actual carrier and operation.
Names such as current, metric, entropy, charge, and scale do not identify
objects across carriers by themselves.

| Inspected owner | Mathematical content | Identification still required |
|---|---|---|
| [HestenesCurrentAlgebra](../lean/InfoGeometry/Canonical/HestenesCurrentAlgebra.lean) | Native Clifford sandwich currents and their Fierz identities in `HestenesCl14.Cl14`, signature `(+---)` | A spacetime-dependent field, differential equation, and measurement interpretation |
| [HestenesPeirceBridge](../lean/InfoGeometry/Canonical/HestenesPeirceBridge.lean) | Nilpotent corners and a regularity-dependent idempotent constructed from those currents | Universal chirality, spatial parity, or a conserved source interpretation |
| [EmergentSpacetimeBilinear](../lean/InfoGeometry/Physics/EmergentSpacetimeBilinear.lean) | A state readout of the grade-one Clifford anticommutator on native `V55` | A four-dimensional Lorentzian restriction and a physical state model |
| [LorentzianVectorSolderingEquivariance](../lean/InfoGeometry/Canonical/LorentzianVectorSolderingEquivariance.lean) | Equivariance of a real four-dimensional Weyl-vector range | A tangent bundle and the derivation lane required by geometric soldering |

For an even spinor \(\psi:\mathrm{ClPlus14}\), write its Hestenes currents as
\(J^2=v1\), \(K^2=-v1\), and \(JK+KJ=0\), with
\(v=a^2+b^2\). Then \(N_\pm=(J\pm K)/2\) satisfy
\(N_\pm^2=0\) and \(\{N_+,N_-\}=v1\). When \(v\ne0\),
\(P=v^{-1}N_+N_-\) is idempotent. These are native noncommutative
identities. Because \(v1\) is central, its inner derivation vanishes:
\([v1,X]=0\). Calling it a translation generator would require a different,
explicit action.

When \(v\ne0\), the same equations provide an algebraic grading. Set \(H=2P-1\).
Then \(H^2=1\), \(PN_+=N_+\), and \(N_+P=0\), while the
corresponding relations reverse for \(N_-\). Thus
\[
[H,N_+]=2N_+,\qquad [H,N_-]=-2N_-.
\]
These are weights of an inner commutator action, obtained without assigning
a spacetime coordinate or a conserved numerical charge. Conservation would
require a compatible evolution law. The calculation also distinguishes the
nilpotent corner operators from the idempotent selecting their corner.

For a real-linear functional \(\omega\), the grade-one readout has a separate scalar:
\[
g_\omega(u,w)=\tfrac12\omega(\iota u\iota w+\iota w\iota u)
=\omega(1)\,B_Q(u,w).
\]
The new criterion retains nondegeneracy of \(B_Q\) and a nontrivial vector
carrier. For the concrete split form, a nonzero spinor may have zero signed
Krein readout. Neither this scalar nor the indefinite form is automatically
a positive Fisher metric.

Precisely, under those hypotheses, \(g_\omega\) is nondegenerate if and
only if \(\omega(1)\ne0\): multiplication by a nonzero scalar preserves
the kernel, whereas a zero scalar gives the zero form on a nontrivial
space. The result does not repair degeneracy already present in an
arbitrary \(Q\). Selecting a Lorentzian subspace from a split carrier
is a further mathematical choice, requiring its own dimension, signature,
and equivariance results.

## 2. Spinor physics: the direct correspondences

[Hestenes, 1973](https://davidhestenes.net/geocalc/pdf/LocalObserDirac.pdf),
equations (1.2)–(1.3), writes
\(e_\alpha=R\gamma_\alpha\widetilde R\) and
\(J=\psi\gamma_0\widetilde\psi\). Appendix (A.10) gives the matrix
projector \(uu^\dagger=(1+\gamma_0)(1-i\gamma_2\gamma_1)/4\);
(A.11)–(A.14) relate outer-product reconstruction to vector and axial
bilinears. Equations (3.1)–(3.2) use
\(\Omega^H_\mu=2(\partial_\mu R)\widetilde R\) and
\(\partial_\mu e_\alpha=[\Omega^H_\mu,e_\alpha]/2\).
These are direct precedents; the matrix projector requires its representation
bridge to the real Clifford carrier.

[HestenesPolynomialCurrentTransport](../lean/InfoGeometry/Canonical/HestenesPolynomialCurrentTransport.lean)
uses full Clifford polynomial coefficients. Its connection is
\(\Omega=U'U^{-1}\), half Hestenes's normalization when the same rotor
and derivative are identified. With \(F=Uc_\psi U^{-1}\) and
\(J_\rho=\widehat\rho F\), it gives
\[
F'=[\Omega,F],\qquad
J_\rho'=\widehat{\rho'}F+[\Omega,J_\rho].
\]
No density inverse is needed. The
[null-rotation extension](../lean/InfoGeometry/Canonical/HestenesNullRotationPolynomial.lean)
constructs \(B=(\gamma_0+\gamma_3)\gamma_1\), \(B^2=0\), and
\(U=1+C(B)X\). Real specializations are native Spin elements; the
transported unit-spinor current has nonzero derivative coefficient
\(-2\gamma_1\). This supplies actual motion in the formal polynomial
model, without asserting a polar decomposition for every nonzero spinor.

Here \(c_\psi\) is the constant current of a fixed even spinor, and
\(\rho\) is an arbitrary scalar weight, not a derived spinor norm.
The general transport theorem assumes a polynomial unit; the Spin-group
property is an additional conclusion for the displayed null-rotation
family. No spacetime field equation follows from polynomial differentiation.

[Weyl, 1929](https://edition-open-sources.org/media/sources/10/14/sources10chap12.pdf#page=6),
original pp. 333–334, equations (1)–(4), constructs null vectors from
Hermitian spinor bilinears \(x_\alpha=\psi^\dagger S_\alpha\psi\)
and records the Pauli relations and determinant-one Lorentz correspondence.
This matches the spinor/vector mechanism, including the null restriction
of a single spinor bilinear.

The repository's opposite Weyl factors are
\((g,(g^{-1})^\dagger)\); the Hermitian-vector action is
\(X\mapsto gXg^\dagger\). They have different multiplication roles.
The four-dimensional invariant range in this construction should not be replaced by the
whole sixteen-dimensional real odd block space. Similarly, a finite graded
Jacobi theorem validates its specified bracket, without supplying a
super-Poincaré field theory or every proposed supercharge grading.

[Kibble, 1961](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/e/23826/files/2014/11/Kibble-gravity.pdf),
(6.1), constructs the metric from a vierbein; (6.10) defines torsion, and
(6.12)–(6.13) give the gravitational and spin–torsion field equations.
The Appendix, p. 221, gives the Dirac spin density as an epsilon-dual
axial bilinear. Eliminating the independent connection yields the
spin-quadratic contribution (7.1). This supplies the physical comparison
for [TorsionSpinorCurrent](../lean/InfoGeometry/Canonical/TorsionSpinorCurrent.lean)
and [DiracTripleReality](../lean/InfoGeometry/Canonical/DiracTripleReality.lean).

The comparison requires matched gamma, orientation, phase, and coupling
conventions. A real antisymmetric three-form does not by itself satisfy
the Cartan equation. An action, connection variation, and matter dynamics
are additional inputs. Likewise,
[ZornDualMaxwellDifferential](../lean/InfoGeometry/Canonical/ZornDualMaxwellDifferential.lean)
derives source continuity from stipulated Maxwell laws and derivative
commutation. An axial source with nonzero continuity residual cannot be
identified with that unchanged magnetic source.

## 3. Quantum geometry and constrained thermodynamic dynamics

[Yu et al., arXiv:1811.12840](https://arxiv.org/pdf/1811.12840), equation (1),
uses \(\chi_{\mu\nu}=\langle\partial_\mu n|(1-|n\rangle\langle n|)
|\partial_\nu n\rangle\). Its convention is
\(g=\operatorname{Re}\chi\), \(F=-2\operatorname{Im}\chi\).
The paper measures quantum geometry in specified diamond-qubit systems;
this is not evidence that arbitrary parameter-space curvature is a
spacetime electromagnetic field.

The repository's
[QuantumGeometricUncertaintyPrinciple](../lean/InfoGeometry/Quantum/QuantumGeometricUncertaintyPrinciple.lean)
allows arbitrary horizontal input vectors. Its Gram inequality is
\[
(\operatorname{Im}Q_{uv})^2\le g_{uu}g_{vv}-g_{uv}^2.
\]
Under Yu's convention this becomes \(F_{uv}^2\le4\det(g|_{u,v})\).
Interpreting the imaginary part as Berry curvature requires an actual
differentiable normalized state family and connection. Positivity of a
Gram form alone supplies neither nondegeneracy nor closed curvature.

[Grmela–Öttinger, 1997](https://doi.org/10.1103/PhysRevE.56.6620), equation
(4) and §II, combines reversible and dissipative evolution through
\(\dot x=L\,dE+M\,dS\), with \(L\,dS=0\) and \(M\,dE=0\).
Its Poisson and positive dissipative structures impose substantive
conditions on any proposed physical realization.

[GenericMetriplecticFlow](../lean/InfoGeometry/Thermo/GenericMetriplecticFlow.lean)
and [MatrixGENERICRealization](../lean/InfoGeometry/Thermo/MatrixGENERICRealization.lean)
make the pointwise requirements explicit. Skewness, symmetry, positivity,
and the two degeneracies imply
\[
dE(\dot x)=0,\qquad dS(\dot x)=dS(MdS)\ge0.
\]
If \(L\) is injective, \(LdS=0\) forces \(dS=0\). A nondegenerate
symplectic inverse therefore cannot simply be substituted while retaining
nontrivial entropy production. These rate laws still need differentiable
potentials, a state-dependent vector field, trajectories, and any required
Poisson Jacobi law to become a dynamical model.

## 4. Statistical scaling: information, noise, and temperature

Let \(N\ge1\) and let \(X_1,\ldots,X_N\) be independent observations with common regular
density \(p_\theta\), and let \(s_\theta=\nabla_\theta\log p_\theta\).
Assume the derivatives and expectations exist and differentiation passes
through normalization. Then
\(\mathbb E_\theta s_\theta=\nabla_\theta\int p_\theta=0\).
The joint score is \(S_N=\sum_i s_\theta(X_i)\), so independence gives
\[
I_N=\mathbb E[S_NS_N^T]
=\sum_i I_1+\sum_{i\ne j}\mathbb E[s_i]\mathbb E[s_j]^T
=NI_1.
\]
Correlations, selection, parameter-dependent support, or unmodeled nuisance
parameters can invalidate this calculation or change the relevant
information. For an unbiased regular scalar estimator with \(I_1>0\), Cramér–Rao gives
\(\operatorname{Var}\widehat\theta\ge1/(NI_1)\), a lower bound.
Shrinking that bound does not alone prove estimator consistency or attainment.

The tensor interpretation also needs parameter bookkeeping. For a smooth
reparameterization \(\theta=\theta(\xi)\) with Jacobian \(A\), the score
transforms as \(s_\xi=A^Ts_\theta\), hence \(I_\xi=A^TI_\theta A\).
This is the coordinate law of a covariant quadratic form; it does not
identify parameter coordinates with positions in a detector. A nonzero
direction in the kernel of \(A\) lies in the kernel of \(I_\xi\), even
when the original information matrix is nonsingular. This need not destroy
global statistical identifiability: \(\theta=\xi^3\) is injective despite
its zero derivative at the origin. The familiar inverse-information covariance formula
therefore needs both a regular statistical model and the particular
estimation theorem being invoked.

For independent Poisson windows \(K_i\sim\mathrm{Poisson}(\lambda)\),
\(\lambda>0\), the total count has mean and variance \(N\lambda\).
Consequently
\[
\mathrm{CV}(K_{\rm total})=\frac{\sqrt{N\lambda}}{N\lambda}
=\frac1{\sqrt{N\lambda}},\qquad
\operatorname{Var}\bar K=\frac\lambda N.
\]
The log-likelihood score for one window is \(K/\lambda-1\), hence
\(I_1(\lambda)=1/\lambda\). These formulas concern a count distribution
and exposure, not a physical temperature. Detector efficiency, background,
dead time, and correlations belong in the likelihood before applying them.

An instructive source boundary appears in
[QuantumRetrodictionInformationGeometry](../lean/InfoGeometry/Physics/QuantumRetrodictionInformationGeometry.lean):
`accumulatedFisherInfo V4 I0` is defined as `V4 * I0`, and
`accumulated_fisher_scaling` is definitional. Its reciprocal theorems do
not construct independent observations or prove that detector four-volume
is their exposure measure. The reciprocal expression is used for a
Cramér–Rao variance lower bound under the relevant statistical assumptions;
shrinking it does not establish a variance upper bound or attainment.
The quantity named `nuclearMultipoleAreaBound` has inverse-information
determinant scaling. For positive definite \(I_0\) and a covariance
identification \(\Sigma_N=(NI_0)^{-1}\) in two dimensions,
\(\det\Sigma_N=N^{-2}/\det I_0\), while fixed-radius covariance-ellipse area
is proportional to \(\sqrt{\det\Sigma_N}\), hence to \(N^{-1}\).

Temperature identification needs a model. For example, for
\(p_\beta(x)=Z(\beta)^{-1}e^{-\beta E(x)}\) with fixed energy function,
the score is \(-E+\langle E\rangle_\beta\), yielding
\(I_{\beta\beta}=\operatorname{Var}_\beta E\).
Only after imposing \(\beta=(k_BT)^{-1}\) does reparameterization give
\(I_{TT}=\operatorname{Var}_\beta E/(k_B^2T^4)\).
Assigning an inverse scale the name temperature supplies none of these
state-family, energy, or calibration assumptions.

## 5. Signal analysis: truncation is not an orthogonal wavelet projection

Use the requested sign-preserving truncation exactly:
\[
\Pi_k(x)=\operatorname{sign}(x)2^{-k}\lfloor |x|2^k\rfloor.
\]
It is odd and idempotent, with \(|x-\Pi_k(x)|<2^{-k}\), but nonlinear:
\(\Pi_0(0.6+0.6)=1\), whereas \(\Pi_0(0.6)+\Pi_0(0.6)=0\).
For integer scales, or natural indices for which \(k+m\) is allowed,
positivity of \(2^m\) gives the exact identity
\[
\Pi_k(2^m x)
=\operatorname{sign}(x)2^{-k}\lfloor |x|2^{k+m}\rfloor
=2^m\Pi_{k+m}(x).
\]
This reindexes resolution; it is not fixed-resolution homogeneity.

Componentwise truncation also fails to commute with arbitrary boosts.
In \(1+1\) dimensions, take
\(B=\begin{pmatrix}5/4&3/4\\3/4&5/4\end{pmatrix}\) and
\(z=(0.9,0)\). Although \(B^T\operatorname{diag}(1,-1)B
=\operatorname{diag}(1,-1)\),
\(\Pi_0(Bz)=(1,0)\ne(0,0)=B\Pi_0(z)\).
An intertwining claim therefore needs a compatible transformed quantizer,
special action, or a justified approximation bound.

There is a useful weaker estimate. Writing \(e_k(z)=\Pi_k(z)-z\),
componentwise error gives \(\|e_k(z)\|_\infty\le2^{-k}\). For a finite
matrix \(B\), subtraction and the induced operator norm yield
\[
\|\Pi_k(Bz)-B\Pi_k(z)\|_\infty
\le (1+\|B\|_\infty)2^{-k}.
\]
Thus a fixed boost admits a controlled resolution limit, even though exact
commutation fails. The estimate is not uniform over boosts of arbitrarily
large rapidity, whose matrix norms grow.

[Mallat, 1989](https://www.di.ens.fr/~mallat/papiers/MallatTheory89.pdf),
§§II–III, constructs orthogonal multiresolution analysis through nested
closed \(L^2\) subspaces and wavelet detail spaces. Its projection and
filter-bank structure supplies a different mathematical object from
amplitude rounding.

For orthogonal projections \(P_j\) onto nested spaces,
\(P_iP_j=P_{\min(i,j)}\) under the increasing-resolution convention,
and \(P_{j+1}-P_j\) projects onto an orthogonal detail space. None of
these linear-Hilbert-space properties follows from scalar truncation.
[PrimeWaveletMRA](../lean/InfoGeometry/Wavelet/PrimeWaveletMRA.lean)
explicitly supplies finite arithmetic scale data rather than an analytic
MRA. Meanwhile,
[Cl55DyadicMoritaBridge](../lean/InfoGeometry/Clifford/Cl55DyadicMoritaBridge.lean)
uses rank-one ket-bra dyads to span the full matrix algebra: those dyads
are not dyadic quantization levels.

## 6. Modular flow, horizon thermodynamics, and historical scope

[Bisognano–Wichmann, 1975](https://denebola.if.usp.br/~jbarata/leituras-recomendadas/BisognanoWichmann-01-DualityConditionHermitianScalarField_985_1_online.pdf),
(38), defines \(V(t)=e^{-itK_3}\). Theorem 2 and the discussion following
(95f), p. 998, identify \(\Delta=e^{2\pi K_3}\), so
\(\Delta^{is}=V(-2\pi s)\) in their conventions. This belongs to
vacuum wedge algebras with locality, spectral, cyclic/separating, and
operator-domain hypotheses; §VI handles the field-algebra conditions.

A finite modular operator and a finite boost representation do not identify
the same flow merely because both exist. One needs an intertwiner, an
appropriate state/algebra pair, and control of any infinite-dimensional
limit. Changing the rapidity parameter changes the generator normalization;
the displayed \(2\pi\) should not be imported without fixing that parameter.

[Jacobson, 1995](https://arxiv.org/pdf/gr-qc/9504004) derives an Einstein
equation of state using local Rindler horizons, area-proportional entropy,
local equilibrium, and \(\delta Q=T\,dS\) with Unruh temperature.
[Ryu–Takayanagi, 2006](https://arxiv.org/pdf/hep-th/0603001), (1.5), proposes
\(S_A=\operatorname{Area}(\gamma_A)/(4G_N)\) for static minimal surfaces
in its AdS/CFT setting. These provide explicit additional structures;
a finite information determinant is not automatically either horizon area.

Finally, [Weyl's 1918 paper, Einstein's addendum, and Weyl's reply](https://neo-classical-physics.info/uploads/3/4/3/6/34363841/weyl_-_grav._and_electr.pdf#page=12)
record a specific dispute. Einstein objected that history-dependent clock
standards would imply history-dependent atomic spectral frequencies.
Weyl disputed the identification of ideal geometric transport with physical
clock dynamics and called for explicit dynamics and experimental comparison.
The exchange concerns a physical identification, not a rejection of
geometric mathematics.

Our boost condition \(B^T\eta B=\eta\) preserves the quadratic form.
A Weyl rescaling \(\eta\mapsto e^{2\phi}\eta\) changes its scale while
preserving null directions. The first construction does not automatically
instantiate the second theory. A defensible physical claim must specify
which measured quantity each algebraic object represents, its evolution,
and a discriminating prediction. The present formal work supplies precise
pieces and exposes the remaining compatibility obligations.
