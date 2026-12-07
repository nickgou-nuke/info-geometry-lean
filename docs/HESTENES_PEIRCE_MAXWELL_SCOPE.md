# Native currents, Peirce corners, and dual Maxwell equations

This document records the exact mathematical scope of the additions made on
2026-12-07. The theorem statements and proof candidates are in the linked Lean
owners. Source review and successful elaboration are separate evidence; the
validation record determines which final sources have actually compiled.

## 1. The native algebraic bridge

Use the existing real spacetime Clifford algebra and its even spinors:

\[
A=\mathrm{Cl}_{1,3}(\mathbb R),\qquad
\psi\in A^+,\qquad
J=\operatorname{diracCurrent}(\psi),\qquad
K=\operatorname{axialCurrent}(\psi),\qquad
v=s(\psi)^2+p(\psi)^2.
\]

The starting identities belong to
[`HestenesCurrentAlgebra`](../lean/InfoGeometry/Canonical/HestenesCurrentAlgebra.lean):

\[
J^2=v1,\qquad K^2=-v1,\qquad JK+KJ=0.
\]

[`HestenesPeirceBridge`](../lean/InfoGeometry/Canonical/HestenesPeirceBridge.lean)
defines

\[
N_+=\frac{J+K}{2},\qquad N_-=\frac{J-K}{2},\qquad
P=v^{-1}N_+N_-,\qquad S=v^{-1}KJ.
\]

The null-current identities hold without dividing by the invariant:

\[
N_+^2=N_-^2=0,\qquad
N_+N_-+N_-N_+=v1,\qquad
N_+N_--N_-N_+=KJ.
\]

For example,

\[
N_+N_-=\tfrac14(J^2-JK+KJ-K^2)=\tfrac12(v1+KJ).
\]

The regularity hypothesis \(v\ne0\) is needed for the projector and grading:

\[
P^2=P,\quad 1-P=v^{-1}N_-N_+,\quad S=2P-1,\quad S^2=1,
\quad PJ(1-P)=N_+,\quad (1-P)JP=N_-.
\]

These are the existing Peirce constructors, on their actual noncommutative
Clifford carrier:

| Existing constructor | Constructed current |
|---|---|
| `conePlus P J` | \(N_+\) |
| `coneMinus P J` | \(N_-\) |
| `genPhi P J J` | \(J\) |
| `genJ P J J` | \(K\) |
| `genV P J J` | \(v1\) |
| `genSig P J J` | \(KJ\) |
| `invS P` | \(S\) |

The two actions of the grading must be distinguished:

\[
SJ=K,\quad SK=J,\quad JS=-K,\quad KS=-J;
\qquad SJS=-J,\quad SKS=-K.
\]

Thus left multiplication exchanges the two currents; grading conjugation
negates each. This state-dependent grading is not identified with a universal
Dirac chirality operator or a spacetime parity transformation.

The invariant remains central:

\[
\forall X\in A,\quad [v1,X]=0,\qquad
\operatorname{ad}_{v1}=0.
\]

The scalar invariant \(v1\) cannot supply a nonzero inner translation
generator. Interpreting actions of the other, generally noncentral elements
as translations requires a separate representation. The construction does
not supply a continuity equation, causal propagation law, or charge flux
through a spacetime hypersurface.

## 2. A derivative with an actual variable density

[`HestenesPolynomialCurrentTransport`](../lean/InfoGeometry/Canonical/HestenesPolynomialCurrentTransport.lean)
uses \(A[t]\), a polynomial unit \(U\), a real polynomial \(\rho\), and the
native reference current \(J_0\). Put

\[
F=UJ_0U^{-1},\qquad \mathcal J=\rho F,\qquad \Omega=U'U^{-1}.
\]

The product and inverse rules give the division-free transport identity

\[
F'=[\Omega,F],\qquad
\mathcal J'=\rho'F+[\Omega,\mathcal J].
\]

Real polynomial coefficients are central; the Clifford coefficients of
\(U,F,\Omega\) are not assumed to commute. No invertibility of \(\rho\) is
required. The witness \(\rho=t,U=1,\psi=1\) has derivative \(\gamma_0\ne0\).
The constant normalized-rotor specialization agrees with the existing native
current sandwich. A general polynomial unit has not been proved to be a
Spin-valued field or to preserve vector grade, and the arbitrary density
weight has not been identified with a derived spinor norm.

The specific example in
[`HestenesNullRotationPolynomial`](../lean/InfoGeometry/Canonical/HestenesNullRotationPolynomial.lean)
adds a moving Spin frame:

\[
B=(\gamma_0+\gamma_3)\gamma_1,\quad B^2=0,\quad
U=1+C(B)X,\quad U^{-1}=1-C(B)X,\quad \Omega=C(B).
\]

For every real \(t\),
\(1+tB=\iota(-e_1+t(e_0+e_3))\gamma_1\). Both vector factors have
quadratic value \(-1\); their product belongs to Mathlib's actual
`spinGroup Q14`. This supplies Spin membership through an explicit
construction. Moreover,

\[
U'=C(B)\ne0,\qquad
\operatorname{coeff}_0\!\left((U\gamma_0U^{-1})'\right)
=[B,\gamma_0]=-2\gamma_1\ne0.
\]

The connection is constant and has zero derivative, while the frame and
current have nonzero derivatives. This example does not need density
variation to produce nonzero current transport.

## 3. What the dual Maxwell addition establishes

[`ZornDualMaxwellDifferential`](../lean/InfoGeometry/Canonical/ZornDualMaxwellDifferential.lean)
uses independent fields \(E,B\) and the existing finite differential carrier.
Its explicit hypotheses are

\[
\operatorname{div}E=\rho_e,\quad
\operatorname{div}B=\rho_m,\quad
\operatorname{curl}B-\partial_tE=j_e,\quad
\operatorname{curl}E+\partial_tB=-j_m.
\]

With commuting time and spatial derivatives, the conclusions are

\[
\partial_t\rho_e+\operatorname{div}j_e=0,\qquad
\partial_t\rho_m+\operatorname{div}j_m=0.
\]

The quarter-turn \((E,B;e,m)\mapsto(B,-E;m,-e)\) preserves the equations.
Conservation is derived from the field equations rather than stored as an
extra input field. The carrier here acts on \(\mathbb R\) itself; this addition
does not construct derivatives on smooth spacetime fields.

Electric/magnetic external-source systems are established mathematical
models; for example, Mukherjee and Bhattacharya give both continuity laws in
Eq. (3.1) and the source-pair dual rotation in Eq. (3.4) of their
[primary paper](https://arxiv.org/pdf/hep-th/9811105).

The existing single-potential readout \(B=\operatorname{curl}A\) already
implies \(\operatorname{div}B=0\). Arbitrary magnetic charge cannot be added
while retaining that global readout and the same commuting derivative laws.
The independent field inputs state the enlarged hypothesis explicitly.

Fermionic axial current and magnetic source current are different objects.
If \(j_V=j_R+j_L\), \(j_A=j_R-j_L\), and a mixing model has

\[
\partial\cdot j_R=\chi,\qquad
\partial\cdot j_L=-\chi,
\]

then \(\partial\cdot j_V=0\) and \(\partial\cdot j_A=2\chi\). Identifying
\(j_A\) with the magnetic source in the displayed Maxwell equations forces
\(\chi=0\). Nonzero exchange requires additional or modified field equations.
At the quantum level, zero fermion mass alone also does not settle axial
conservation: Fujikawa's [original anomaly calculation](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.42.1195)
exhibits the noninvariance of the fermionic measure under the chiral
transformation. No quantum anomaly cancellation is formalized here.

## 4. Correct projectors for Lorentzian duality

On a nonzero real vector space, for a real linear operator \(H\) with
\(H^2=-\mathrm{id}\), put
\(Q_\pm=(\mathrm{id}\mp H)/2\). Direct multiplication gives

\[
Q_\pm^2-Q_\pm=-\tfrac12\mathrm{id},\qquad
Q_+Q_-=\tfrac12\mathrm{id}.
\]

They are not projectors. The existing
[`AntilinearSquare`](../lean/InfoGeometry/Algebra/AntilinearSquare.lean)
contains the corresponding native algebra obstruction
`half_average_defect_of_negative_square` and `half_average_not_idempotent`.
After complexification the actual projectors are

\[
P_{\pm i}=\tfrac12(\mathrm{id}\mp iH),\qquad
HP_{\pm i}=\pm iP_{\pm i}.
\]

Here \(i\) is a separate commuting complex scalar. For Lorentzian two-forms,
Kaiser's [primary treatment](https://arxiv.org/pdf/math-ph/0401028) gives
\(*^2=-1\) in Eq. (15) and the eigensectors \(F\mp i*F\) in Eq. (23).
The factor \(1/2\) normalizes these to projections.

The repository's
[`HodgeStar4D`](../lean/InfoGeometry/Canonical/HodgeStar4D.lean)
uses \(H(F)=-i\gamma_5F\) on all complex `DiracMatrix` values. Under that
specific convention `P_SD` has Hodge eigenvalue \(-i\) and `P_ASD` has
eigenvalue \(+i\). This matrix carrier is not, merely by its name, a proved
identification with the six-real-dimensional space of spacetime two-forms.

## 5. The information-geometric boundary

[`QuantumGeometricUncertaintyPrinciple`](../lean/InfoGeometry/Quantum/QuantumGeometricUncertaintyPrinciple.lean)
proves a Gram-matrix inequality:

\[
(\operatorname{Im}Q(u,v))^2\le
\operatorname{Re}Q(u,u)\operatorname{Re}Q(v,v)
-(\operatorname{Re}Q(u,v))^2.
\]

Its input vectors are not required to arise as derivatives of a normalized
state family. Therefore the theorem alone establishes neither closed Berry
curvature, a nondegenerate Fisher metric, nor a spacetime field equation.
If a curvature convention uses \(\Omega=\pm2\operatorname{Im}Q\), its squared
bound has a factor four.

An entropy-to-field construction still needs a specified state family,
spacetime variables, constitutive map, and variational or evolution law.
For example, the assumption \(E=-\nabla S\) alone gives
\(\operatorname{curl}E=0\) for commuting derivatives. With zero magnetic
current, Faraday's law then forces \(\partial_tB=0\). An arbitrary dynamical
Maxwell field does not follow from a scalar entropy gradient alone.

These boundaries leave a concrete construction problem. They do not select
a unique constitutive law, establish physical validity, or supply an
existence theorem for the proposed field dynamics.
