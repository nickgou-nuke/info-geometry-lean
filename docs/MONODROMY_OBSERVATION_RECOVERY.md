# Which observations determine the original operators?

Start with [PrimeShearRecovery.lean](../lean/InfoGeometry/Canonical/PrimeShearRecovery.lean).
The theorem `samples_determine_letters` combines two independent inversions.
One restores the off-diagonal part of a Peirce decomposition. The other
recovers the ordered pair of letters in an affine logarithmic connection.
No independence theorem for transcendental numbers enters either inversion.

## 1. Detect loss by looking at the fibers

Let $P^2=P$, $Q=1-P$ in an associative unital ring. Put
$E(K)=PKP+QKQ$ and $O(K)=PKQ+QKP$. The diagonal map satisfies $E^2=E$.
In a two by two matrix ring, taking $P=E_{00}$ gives
$E(E_{01})=E(0)$ over every nonzero coefficient ring.

[PeirceObservation](../lean/InfoGeometry/Core/PeirceObservation.lean)
identifies the complete ambiguity. Two inputs have equal observations
exactly when their difference $d$ satisfies $Pd+dP=d$. A target $g$
factors through $E$ precisely when $g(K+d)=g(K)$ for every such $d$.
An additional measurement restores uniqueness precisely when it separates
all distinct points of each fiber. The map $E$ itself is injective exactly
when $P$ is central. Two other quantities have different meanings.

$$
E(XY)-E(X)E(Y)=-[P,X][P,Y],\qquad K=E(K)+(2P-1)[P,K].
$$

The first measures the error in multiplication. The second gives recovery
from a commutator in every characteristic. All these identities reuse
[PeirceGrading](../lean/InfoGeometry/Core/PeirceGrading.lean).

## 2. Read out the missing part through a derivation

For a ring derivation $D$, a unit $U$ and $x$ in the ring, use
$L=Dx-U^{-1}DU$ and $R=Dx-(DU)U^{-1}$. Then $L-R=[DU,U^{-1}]$.
Conjugating the full left discrepancy also moves $Dx$.
The correction is $R-ULU^{-1}=Dx-U(Dx)U^{-1}$.

[PeirceLogDiscrepancy](../lean/InfoGeometry/OperatorAlgebra/PeirceLogDiscrepancy.lean)
takes the existing inner derivation $D(Y)=KY-YK$ and reflection
$U=2P-1=U^{-1}$. The result is

$$
L-R=2(K-UKU)=4O(K).
$$

The paired measurement $(E(K),L-R)$ determines $K$ whenever multiplication
by four is injective. In characteristic two the file gives a concrete
noncommuting counterexample. In a real algebra the inverse is $E(K)+(L-R)/4$.

## 3. Recover both letters

Write $H(t)=(1-t)A+tB$. [LogitKZTransport](../lean/InfoGeometry/Canonical/LogitKZTransport.lean)
obtains $H$ by pulling the two logarithmic letters $dt/t$ and $dt/(1-t)$
back along the logistic map. Choose any prime $r$ and real $\beta>1$.

* [PrimeParityLogit](../lean/InfoGeometry/Arithmetic/PrimeParityLogit.lean)
  gives the odd-valuation mass $p=1/(1+r^\beta)$ in the normalized
  integer Gibbs distribution. The divisibility mass is $r^{-\beta}$.
  Their positive difference is $r^{-\beta}p$.
* [ShearMonodromy](../lean/InfoGeometry/Algebra/ShearMonodromy.lean)
  gives $q=(3+\sqrt5)/6$ by normalizing the larger root of $T^2-3T+1$.

Since $p<1/2<q$, the two measurements at $p$ and $q$ first recover
$H(p)$ and $H(q)$ by Section 2. Then
[LogitTransportIdentifiability](../lean/InfoGeometry/Canonical/LogitTransportIdentifiability.lean)
recovers the letters explicitly.

$$
A=\frac{qH(p)-pH(q)}{q-p},\qquad
B=\frac{(1-p)H(q)-(1-q)H(p)}{q-p}.
$$

The four observations are algebra-valued. They assume access to the
discrepancies as well as the diagonal parts. Neither two scalar probabilities
nor arbitrary samples of an unknown nonlinear path determine two operators.

For the real Pauli matrices $Z,X$ and $J=ZX$, a function $F$ with
$F(0)=Z$, $F(1)=X$ satisfies $[F(p),F(q)]=2(q-p)J$ for all real $p,q$
exactly when $F(p)=H(p)+c(p)I$ with $A=Z,B=X$. The scalar $c(p)=p(1-p)$
is an explicit ambiguity. The zero-trace condition removes all of it.
The commutator tests time ordering. This calculation concerns a coefficient
on a line and makes no assertion of nonzero differential two-form curvature.

## 4. Winding with and without a reference turn

[JordanWindingInvariant](../lean/InfoGeometry/Dynamics/JordanWindingInvariant.lean)
classifies the powers of $M=a(I-2\pi i E_{01})$, $a=\exp(-2\pi i h)$,
for complex $h$ and natural $k,l$.

$$
M^k\sim M^l\quad\Longleftrightarrow\quad
a^k=a^l\ \text{ and }\ (k=0\Longleftrightarrow l=0).
$$

A conjugacy-invariant decoder on individual matrices exists exactly when
the phase powers are injective. At $h=i/2$, the trace $2e^{\pi k}$ suffices.
At $h=0$ all positive powers are conjugate. Marking one turn restores the
integer under a simultaneous change of frame. With $B$ the transported
one-turn matrix at weight zero, $B^k-I=l(B-I)$ holds exactly for $k=l$.

[OrderedWordObservation](../lean/InfoGeometry/Algebra/OrderedWordObservation.lean)
shows why the choice of representation matters. In the free group on two
letters the basic order exchange dies under every abelian observation and
is detected by the unit shears. A second nonidentity word built from the
braid relation lies both in the commutator subgroup and the shear kernel.
Even noncommuting generators need not act faithfully.

## 5. Scope of the remaining results

| Module | Result and boundary |
|---|---|
| [MatrixZetaSpectralDisk](../lean/InfoGeometry/Dynamics/MatrixZetaSpectralDisk.lean) | Evaluating the reverse characteristic polynomial gives the determinant in every finite dimension over a commutative ring. The convergent trace identity is proved for complex matrices of size two. The existing proposed trace radius fails for the diagonal entries $2,-2$ at $z=1/2$. |
| [MonodromyTraceExamples](../lean/InfoGeometry/Dynamics/MonodromyTraceExamples.lean) | Computes the shear trace zeta, Jordan traces and a normalized winding entry. The integer matrix calculation starts after the topological identification. |
| [OperatorRootLimits](../lean/InfoGeometry/Analysis/OperatorRootLimits.lean) and [BanachProductLimit](../lean/InfoGeometry/Analysis/BanachProductLimit.lean) | Give root and product limits for Mathlib's exponential, including the order-sensitive second-order difference. The operator root result requires a chosen generator. |
| [PhaseBoostPrimeParity](../lean/InfoGeometry/Clifford/PhaseBoostPrimeParity.lean) | Relates real rotations, normalized boosts and the arithmetic marginal. The calculation does not construct a quantum field theoretic KMS state. |
| [OrderedPauliIndependence](../lean/InfoGeometry/Clifford/OrderedPauliIndependence.lean) and [ExponentialKaehlerPair](../lean/InfoGeometry/Arithmetic/ExponentialKaehlerPair.lean) | Rational independence of ordered monomials follows from an explicit scalar premise. The same family is dependent over the reals. In Kähler differentials over the rationals, the two exponential discrepancies at $1,\pi i$ are independent exactly when $D e,D\pi$ are independent. This equivalence leaves arithmetic independence as a separate question. |

For the universal algebraic derivation over the rationals, write
$\epsilon(z)=Dz-e^{-z}D(e^z)$. The theorem `discrepancy_add` proves additivity
by the Leibniz rule. The theorem `full_turn` computes
$\epsilon(z+2\pi i)-\epsilon(z)=2i\,D\pi$ without presuming that this differential
is nonzero.

The arithmetic differential and the inner ring derivation in Section 2
have different targets. No identification of their independence criteria,
full associator construction, period orbit theorem, or physical temperature
theorem is assumed in this dependency chain.

## Reproducing the checks

Use the pinned checkout with the repository's path dependencies available.
The following selects only the added Lean modules relative to the reviewed base,
builds them under the shared lock and generates the explicit public declaration
audit. The generated file belongs in the local build directory.

```bash
set -eu
base=73513a3e99bd421f234506da4eb17d75121ac39b
mapfile -t files < <(git diff --name-only --diff-filter=A "$base" HEAD -- 'lean/InfoGeometry/*.lean')
mapfile -t targets < <(printf '%s\n' "${files[@]}" | sed -E 's|^lean/||;s|\.lean$||;s|/|.|g')
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "${targets[@]}"
python3 - "${files[@]}" > .lake/ObservationAudit.lean <<'PY'
import pathlib, re, sys
declarations = []
for name in sys.argv[1:]:
    text = pathlib.Path(name).read_text()
    print("import", name[5:-5].replace("/", "."))
    ns = re.search(r"^namespace (.*)", text, re.M).group(1)
    declarations.extend(ns + "." + x for x in re.findall(
        r"^(?:theorem|def|lemma) (\w+)\b", text, re.M))
for declaration in declarations:
    print("#print axioms", declaration)
PY
python3 tools/infra/run_locked_lean.py --wait-for-build-lock --exclusive-lock .lake/ObservationAudit.lean
python3 tools/quality/semantic_vacuity_gate.py "${files[@]}" --fail-on warning
```

For individual kernel replays in the same Linux environment, use the
repository's shared lock and the same module list.

```bash
export LEAN_NUM_THREADS=1
flock /tmp/info-geometry-build.lock lake env bash -ec \
  'for m in "$@"; do leanchecker --verbose "$m"; done' _ "${targets[@]}"
```

Each replay imports the dependencies of the individual module. This procedure
checks the selected additions without a fresh replay of all Mathlib declarations.
