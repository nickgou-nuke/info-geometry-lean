# What a spinor square remembers

The guiding question from the quadratic quotients and isocasimir leaves proposal
of 13 December 2026 is which information survives a quadratic observation.
In the real spinor plane, three measurements recover the spinor up to sign.
The invariant quadratic polynomial of those same three measurements is
identically zero. These are two different losses of information.

## One calculation through the Clifford quotient

Use the existing `ThreeDHurwitz.Qdiag3 1 1 (-1)` and the alternating area
form $ω(x,y)=x_1 y_2-x_2 y_1$. The action on the real plane is

$$
γ(a,b,c)=\begin{pmatrix}a&b+c\\b-c&-a\end{pmatrix},
\qquad γ(v)^2=(a^2+b^2-c^2)I.
$$

`SpinorNullCone.gamma_sq` supplies the proof required by
`CliffordAlgebra.lift`. Write $B_{ij}=[ι(e_i),ι(e_j)]/2$. For $ψ=(x,y)$
the momentum components in the order $B_{21},B_{02},B_{01}$ are

$$
(a,b,c)=\left(xy,\frac{y^2-x^2}{2},\frac{x^2+y^2}{2}\right).
$$

`range_readout` proves that the image is **exactly** the future null cone
$a^2+b^2=c^2$, $c\geq 0$. To lift a point with $c>b$, take
$x=\sqrt{c-b}$ and $y=a/x$. On the remaining ray take $x=0$ and
$y=\sqrt{c+b}$. The operator reconstructed by `reconstruct` is

$$
N_ψ(w)=ω(w,ψ)ψ,\qquad
N_ψ=\begin{pmatrix}a&b-c\\b+c&-a\end{pmatrix}.
$$

`readout_eq_iff` proves that equality of the three tests is equivalent to
$ψ=φ$ or $ψ=-φ$. The vertex has a single preimage. The sign result uses the
chosen tests. A smaller family of spinor bilinears may have larger fibers.

For any bilinear pairing, `dyad_sq` gives $N_ψ^2=ω(ψ,ψ)N_ψ$. A pairing with
$ω(ψ,ψ)=1$ gives an idempotent. An alternating pairing gives a square-zero
operator, whose positive power traces vanish. For finite-dimensional real
modules `trace_dyad_action` gives $\operatorname{tr}(N_ψρ(X))=2J_ψ(X)$.
These mixed traces retain the generator that power traces discard.

## Proof dependencies

The two branches meet in their use of commutators. A spinor dyad and a
positive trace-one density have different defining relations. There is no
implicit identification of their state spaces.

```mermaid
flowchart TD
  C["Clifford relation"] --> B["Bivector Lie subalgebra"]
  B --> K["Represented KKS identity"]
  M["Quadratic Lie momentum"] --> K
  M --> N["Noether and observable derivatives"]
  K --> R["Real Cl(2,1) readout"]
  D["Dyad reconstruction"] --> R
  R --> S["Future cone and sign fibers"]
  F["Finite entropy levels"] --> T["Similarity invariants"]
  T --> E["Spectral entropy derivative"]
  P["Positive symmetric mobility"] --> E
  E --> X["Strict production criterion"]
```

### Conventions and hypotheses

* `BivectorMomentum` works in the Mathlib quotient for any real quadratic
  form. Its linear span of half-commutators is closed under the Lie bracket.
  The vector action is $w\mapsto P(v,w)u-P(u,w)v$, where $P$ is the
  **unhalved** polarization. A common adjoint sign $ε^2=1$ for the gamma
  action gives infinitesimally symplectic bivectors. The plane example
  realizes $ε=-1$ and `kks_at_basis` evaluates the bracket to $1$.
* `QuadraticLieMomentum` uses $J_ψ(X)=ω(ρ(X)ψ,ψ)/2$ and
  $dH(v)=ω(X_H,v)$. A compatible pair of linear intertwiners preserving
  $ω$ gives inverse-dual covariance. The Lie homomorphism and infinitesimal
  skew-adjointness give $ω(ρ(X)ψ,ρ(Y)ψ)=J_ψ([X,Y])$ using
  `SouriauKKS.kksForm`. Rescaling by $c$ preserves covariance and produces
  the bracket defect $(c^2-c)J_ψ([X,Y])$. `double_moment_fails` tests $c=2$
  on two vectors with nonzero symplectic pairing.
* `observable_derivative` and `poisson_observables` treat differentiable
  functions of finitely many momentum components on a finite-dimensional
  normed real spinor space. `noether` proves equality of momentum at any two
  times along a supplied Hamiltonian curve with infinitesimally invariant
  Hamiltonian. Existence of a curve is a separate question.
* `dyad_tangent` in `SymplecticSpinorSquare.lean` gives
  $dN_ψ(Dψ)=[D,N_ψ]$ by polarization. In `boost_tangent`,
  $D=\operatorname{diag}(1,-1)$ has $D^2=I$ and still has this tangent
  action. The square sign alone decides neither dissipation nor symmetry.

### What distinguishes an orbit

`SpectralOrbit.charpoly_eq_iff_unitary` treats Hermitian matrices over an
`RCLike` field. Equality of characteristic polynomials is equivalent to
unitary conjugacy, including repeated eigenvalues. Hence entropy is
constant on such orbits. Its converse fails for the two density spectra

| Spectrum | Entropy | Purity |
| --- | --- | --- |
| $(1/4,1/4,1/4,1/4,0)$ | $\log 4$ | $1/4$ |
| $(1/2,1/8,1/8,1/8,1/8)$ | $\log 4$ | $5/16$ |

`equal_entropy_distinct_purities` checks positive semidefiniteness, normalization, equality
of spectral entropy and inequivalence under even general similarity.

On the full real matrix algebra, `continuous_invariant_conePlus` covers
every idempotent $P$ and every $N=PA(1-P)$ from `PeirceSpine.Basic`.
Conjugation by $tP+(1-P)$ scales $N$ by $t$ for $t\ne 0$. Continuity forces
every continuous real-valued similarity invariant to take its value at zero there.
The explicit $E_{01}$ is nonzero, square-zero, and cannot be conjugated to
zero. This proves a failure of separation at a singular orbit.

### When entropy changes

For an energy covector $h$ and an entropy covector $s$,
`EntropyTransversality.exists_mobility_iff` characterizes the velocities $v$
realizable as $Ms$ with $M$ symmetric positive semidefinite and $Mh=0$.
Exactly $h(v)=0$ and either $v=0$ or $s(v)>0$ are required.
In the strict case the proof constructs $Mα=α(v)v/s(v)$.

`SpectralEntropyRate` differentiates a supplied real path
$A(t)=U(t)\operatorname{diag}(p(t))V(t)$ with both inverse equations for
$U,V$ and differentiability of the frame and eigenvalues at the time under
consideration. Repeated eigenvalues are allowed. Assume $p_i(t)>0$ there.
With $G=U\operatorname{diag}(-\log p_i-1)V$ and $s(W)=\operatorname{tr}(GW)$,
the entropy derivative is $s(\dot A)$. The moving frame contributes
$[\dot U V,A]$, which $s$ annihilates.

For $\dot A=[H,A]+Ms$, `entropy_deriv_pos_iff` proves

$$
\frac{d}{dt}S(A(t))>0\quad\Longleftrightarrow\quad
\dot A\notin\{[K,A]\mid K\in M_n(\mathbb R)\}.
$$

This equivalence uses symmetric positive semidefinite $M$ and the **full
real similarity tangent**. Energy conservation separately uses $Mh=0$
with $h(W)=\operatorname{tr}(HW)$. For a density interpretation the path
must also be self-adjoint, positive and trace one. No preservation of
that domain, thermalization, or uniqueness of a dissipative mechanism is
asserted. An inner modular automorphism in a finite matrix model is a
conjugation. A normalized exponential family changes the state by a
different operation.

## Validation scope

The review target is the following pair of imports, with their dependencies.

```lean
import InfoGeometry.Clifford.SpinorNullCone
import InfoGeometry.Thermo.SpectralEntropyRate
```

The audit checks the seven mathematical modules, including private and
compiler-generated constants. It requires the named theorem endpoints
and accepts only `propext`, `Classical.choice` and `Quot.sound`.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Geometry.SpinorMomentumLeavesAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Geometry/SpinorMomentumLeavesAudit.lean
```

This scope leaves global Spin integration, topological obstructions, general
smooth coadjoint orbit classification and infinite-dimensional modular
dynamics open. The two direct imports avoid requiring a full umbrella build.
