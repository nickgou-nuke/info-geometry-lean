# Scientific scope of the real Dirac–Gaussian formalization

This document records the interpretation audit of the user's proposed
relativistic FMD/UCOM extension. The equations described as Lean targets are
proved only when supported by the accompanying source-matched kernel receipt.
The literature observations below are not promoted to Lean results.

## The central compatibility issue

Two distinct constructions must be kept separate. The first-order free Dirac
operator has matrix elements between fixed-spinor Gaussian envelopes expressible
through Gaussian overlaps and first moments. Exact positive-energy restriction,
however, depends on momentum. For the actual free fiber Hamiltonian

\[
H(p)=c\sum_i p_i\alpha_i+mc^2\beta,
\qquad E(p)=\sqrt{c^2\sum_i p_i^2+m^2c^4},
\]

the spectral projector is `P+(p)=(I+H(p)/E(p))/2` when `E(p)>0`.
The Lean owner constructs this projector and derives its orthogonal projection
laws, rather than assuming them in a record. If `P+W=W`, its native ordered
compression theorem gives

\[
W^T H(p)W=E(p)W^TW.
\]

For orthonormal columns the compressed kinetic multiplier is therefore `E(p)`.
The square root reappears in the exact positive-energy reduction. This is
consistent with the free particle/antiparticle separation of Foldy and
Wouthuysen, [Physical Review 78, 29–36 (1950)](https://doi.org/10.1103/PhysRev.78.29).
No transformation for interacting UCOM dynamics is established here.

The companion finite theorem proves that, for `c≠0,p≠0`, a common
positive-energy eigenvector at `p` and `−p` must be zero. It is an exact
pointwise obstruction to selecting a single fixed spinor for every momentum.
It is not by itself an `L²` exclusion theorem: that would additionally require
Fourier realization and continuity/almost-everywhere reasoning.

## Gaussian closure actually implemented

The implemented family is real and unnormalized:

\[
g_{a,r}(x)=\prod_{k=1}^3 e^{-a_k(x_k-r_k)^2/2},\qquad a_k>0.
\]

All three precisions are independent. Scalar overlaps and coordinate derivative
integrals are evaluated as Lebesgue integrals. Differentiation uses native
`HasDerivAt` and `deriv`; no matrix-element table is supplied as a hypothesis.
The real spinor carrier is eight-dimensional. The selected concrete commutant
`J=quatPR 0` satisfies `J²=−I`, `Jᵀ=−J`, and commutes with the Hamiltonian
generators. Momentum is represented by `−ℏJ∂`.

The coordinate dictionary is a chosen real complex structure. Identifying its
coordinates with a particular conventional complex spinor basis would require
an explicit intertwiner. Daviau's [2001 real representation](https://fondationlouisdebroglie.org/AFLB-26j/aflb26jp149.pdf)
supplies the already implemented eight-coordinate matrices; it does not supply
a relativistic nuclear FMD model.

The current integral theorem has no oscillatory phase, complex Gaussian width,
general rotated covariance, Fourier transform, or exact projected-packet
assumption. The axial matrix owner works for an arbitrary unit direction, but
a rotation/change-of-variables theorem connecting it to the fixed-axis integral
family is a separate obligation. The differential expression is defined on
functions and evaluated on proved differentiable packets; it is not asserted
to be a bounded operator on all of `L²`.

The claim that a Salpeter kinetic energy forbids every analytical Gaussian
formula is too broad. Loss of polynomial Gaussian closure is distinct from
absence of special-function or reduced-integral formulas. For example, radial
Gaussian integration can be expressed using the integral representation of
Tricomi's `U` function in [NIST DLMF 13.4.4](https://dlmf.nist.gov/13.4.E4).
No Salpeter special-function identity is part of this Lean contribution.

## Width convention and Lorentz claims

For a real amplitude `exp(−xᵀ A⁻¹ x/2)`, normalized probability covariance is
`A/2`. For a complex symmetric width, it is
`(1/2) * [Re(A⁻¹)]⁻¹`, provided the real precision is positive definite.
In one dimension, for `a=a_R+i a_I`, `a_R>0`, the variance is

\[
\frac{a_R^2+a_I^2}{2a_R}.
\]

This scalar relation appears in Feldmeier and Schnack,
[*Fermionic Molecular Dynamics*](https://arxiv.org/abs/nucl-th/9703014),
equations (4)–(6). It contradicts using `Re(a)` alone as the physical variance.
These probability statements explain the convention; the new axial module
proves matrix inverse/positivity and directional laws, not a normalized
probability-covariance theorem.

The axial ansatz is `A=w(I−nnᵀ)+(w/γ²)nnᵀ`, for `nᵀn=1`.
The native results derive its explicit inverse and positive definiteness under
`w>0,γ>0`; its longitudinal coefficient is no larger than `w` for `γ≥1`.
No kinematic Lorentz factor or boost action is silently assumed.

An equal-time boost of an evolving packet samples position-dependent rest-frame
times, so simple spatial contraction alone does not establish exact Gaussian
closure. Naumov's [wave-packet analysis](https://arxiv.org/abs/1309.1717),
section 2.2, derives contracted widths and dilated dispersion scales within a
specified approximation. A universal replacement of all variational width
equations by individual factors `1/γ_i` needs a separately defined many-body
action, simultaneity prescription, and constraints.

## Interactions and stability remain separate model work

The baseline Neff [2008 conference slides](https://lpsc-indico.in2p3.fr/event/29/contributions/2931/attachments/2007/2586/Neff.pdf)
use complex Gaussian centers and widths with nonrelativistic kinetic matrix
elements and UCOM-transformed interactions. They do not derive this proposed
relativistic extension. The later [UCOM review by Roth, Neff, and Feldmeier](https://arxiv.org/abs/1003.3624)
discusses the transformed Hamiltonian and many-body cluster truncation.
Replacing those interactions by scalar/vector channels defines a different
model unless a matching or unitary-equivalence argument is supplied.

Free lower components alone do not supply a nuclear spin-orbit interaction.
In interacting Dirac reductions its strength depends on specified scalar and
vector fields and their spatial variation; see the relativistic mean-field
analysis of [Lalazissis et al.](https://arxiv.org/abs/nucl-th/9710013).
Neither fitted couplings nor such interaction operators are constructed here.

Free-fiber positive energy and a rest-energy lower bound do not prove
interacting continuum no-pair stability. Operator domains, potentials, and a
chosen projector need their own hypotheses. Finite-basis X2C/FW exactness is
also distinct from control of spectral pollution; see
[Lewin and Séré](https://arxiv.org/abs/0812.2153).

Finally, the existing real/complex Slater determinant owners are not silently
applied by taking exterior powers over `ℝ` of the real8 spinor carrier: that
does not automatically reconstruct the underlying real space of the complex
fermionic exterior power. This contribution is a one-body mathematical
foundation with explicit remaining obligations.
