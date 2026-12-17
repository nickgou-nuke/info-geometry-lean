# What should survive an arithmetic return?

Research note • 13 December 2026 • Lean 4.34.1

A proposed arithmetic geometry needs ways to distinguish a point, its
first-order neighborhood, the comparison of two fibers and the size of a
section. Each test below can be posed independently of the missing global
definition. The results restrict possible models. They leave the existence
of a global theory over the integers open.

## Public evidence and its scope

[Scholze's MathOverflow answer, updated 12 December](https://mathoverflow.net/questions/518553/)
identifies the intended hypothetical object. His Diophantine lead concerns
differentials and a Kodaira–Spencer class on a Weil-type base. He explicitly
does not attest to the content of Alpöge's proposed definition. The
[December 12 manuscripts](https://github.com/openai/math/blob/main/history.md)
are separate work. Agreement on a problem being studied says little about
the constructions used to study it.

A source scan of the [December statement archive mirrored on GitHub](https://github.com/liyiliuxingyu/20261208-0721-levent-8-conjectures-lean/blob/43ab5bc07309c6e94b5a5aee426e8077fd7a1d31/original/statements_only.tar.gz)
found 41 Lean files and 41 admitted terminal theorems. Its SHA-256 is
`8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`,
also recorded by [this independent archive check](https://github.com/cole-dexter/absolute-shtuka/blob/a55ceb6c3082b3347de3942555dcc74fa01ddcb6/scripts/verify_public_archive.py).
The candidate shtuka has no file. The following are clues from actual definitions.

| Archive file | Mathematical data |
| --- | --- |
| `SharpMordellConjecture.lean`, lines 413–441 and 616–626 | Local logarithmic tensors, an infinite-place mass bound, and a conductor counting bad primes once with a discriminant term |
| `BogomolovMiyaokaYau.lean`, lines 182–187 | A determinant degree from a wedge index and logarithmic Archimedean norms |
| `BombieriLangHeights.lean`, lines 100–104 | A determinant of logarithmic derivatives |

This is a textual audit of a mirror. The files were neither compiled nor
imported here. [Waterloo's inventory and speculative reconstruction](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)
distinguish the statements from a guessed proof strategy. These data motivate
an adelically metrized log cotangent object. They supply no global Frobenius
descent maps.

## A proposed common carrier

Let U be a complement of allowed legs. The test object has an away-from-leg
bundle, local modifications and isomorphisms identifying their restrictions to
each overlap. A schematic moduli problem for those data is

$$
\mathcal B(U)\times^{h}_{\prod_v \mathcal B(U_v^\times)}
\prod_v \mathcal M_v.
$$

The fiber product remembers the identifications. It can have no points, or many
points with automorphisms. A real theorem giving this shape with leg bounds and
base changes is [Li-Huerta, Theorem D](https://arxiv.org/pdf/2602.04978#page=4)
over a global function field. [Daniels, van Hoften, Kim and Zhang, Theorem I](https://arxiv.org/pdf/2603.24921#page=3)
give an analogue for abelian-type Shimura varieties at a fixed prime. Neither
provides a simultaneous all-place comparison over the integers.

The background geometry is a separate question. See
[Scholze, Gestalten IX, pp. 85–86](https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf#page=85)
for norm rescaling and the characteristic-p period log p, and
[Bourbaki 1252, Definition 5.5 and footnote 22](https://www.bourbaki.fr/TEXTES/Exp1252-Scholze.pdf#page=29)
for the punctured Weil-space picture. The independent geometric and coefficient
directions also appear in [Rio, §9](https://www.math.uni-bonn.de/people/scholze/Rio.pdf#page=21).
The ordinary diagonal calculation over the integers concerns a particular base
change. It cannot select a unique replacement geometry.

## Lean results

The following dependency diagram distinguishes three independently proved
branches. The arrows show use of results inside a branch. Any comparison
between branches needs an explicit construction.

```mermaid
flowchart TD
  A["Ordered group arrows"] --> B["Unique frame on interval"]
  B --> C["Twisted return criterion"]
  D["Power substitution"] --> E["Conormal coefficient"]
  E --> F["Coherent transport and order defect"]
  E --> H["Integral fiber response"]
  H --> I["Uniform height obstruction"]
  J["Separating evaluations"] --> K["Tangency rigidity"]
  K --> L["Prime-square polynomial case"]
  M["Finite product derivation"] --> N["Every finite test passes"]
```

### 1. Twisted descent on an invertible overlap

In `TwistedReturn`, put $P_A(0)=1$ and $P_A(i+1)=A_iP_A(i)$ in any group.
For a fixed initial comparison $x$ and group endomorphism $σ$,

$$
B_i h_i=h_{i+1} A_i,\quad h_0=x,\quad h_n=σ(x)
\iff
P_B(n)=σ(x) P_A(n)x^{-1}
$$

where the left side means existence of the frames through vertex $n$.
The unique solution on that interval is $h_i=P_B(i)xP_A(i)^{-1}$.
This is `frame_forced` and `twisted_return_iff`. Extending across a leg can
require additional lattice bounds that this calculation does not impose.

### 2. Specializing at one loses the information in its conormal line

In `QPowerLift`, write $φ_n(q)=q^n$ on $\mathbb Z[q]$.
These commuting substitutions reduce to Frobenius at prime index. They agree
at one. The induced map on $(q-1)/(q-1)^2$ is multiplication by $n$, because

$$
(q-1)[n]_q=q^n-1,\qquad [mn]_q=[m]_q φ_m([n]_q).
$$

In `QReturnOperator`, $T_n f=a_nφ_n(f)$. Requiring pullback on the ideal
in the frame $q-1$ forces $a_n=[n]_q$. Then $T_mT_n=T_{mn}$. Nevertheless,
$(T_n^2-T_n)f$ evaluates at one to $n(n-1)f(1)$. Iteration and composition
with the correct index test different properties.

Changing all weights to $q[n]_q$ preserves every output at one. This family
fails the unit condition at index one. Resetting just that index leaves the
following order test untouched. The
commutator on 1 at $q=2$ for indices 2 and 3 becomes $-504$. This example
separates commutation of base substitutions from coherent fiber transport.

### 3. Finite tests can miss an obstruction at infinitely many primes

`CyclotomicTangency.tangent_zero` concerns a commutative ring with coordinate
$q$, separating evaluations into a characteristic-zero domain, and elements
$a_i$ vanishing at their respective points with $a_i\mid q^{n_i}-1$, $n_i>0$.
Every residue modulo $a_i$ must be represented by a polynomial in $q$.
If $a_i\mid Da_i$ holds for every $i$ for an ordinary integral derivation, then
$D=0$. Indeed $D(q^{n_i}-1)$ vanishes at point $i$, so $Dq$ vanishes there.
The residue assumption then propagates that conclusion to every section.

`PolynomialTangency` instantiates this for $\mathbb Z[q]$ and
$a_p=Φ_{p^2}(q)$ at all primes. The complex roots only witness separation.
For any finite family $S$, $D=(\prod_{p\in S}a_p)d/dq$ passes even the
stronger test that all outputs be divisible by every $a_p$ in the family.
It is nonzero at the coordinate. Both statements are proved in Lean.

### 4. The classical integral Habiro ring

This paragraph is a paper deduction using an external theorem. It answers the
completion question raised in the [public q-integer experiment](https://github.com/chrisjlui27/absolute-shtuka-lean).
Write $H=\varprojlim \mathbb Z[q]/(I_N)$ for
$I_N=\prod_{j=1}^{N}(1-q^j)$. Choose a primitive root of order $p^2$ for each
prime in an infinite subset. [Habiro, Theorem 6.3](https://arxiv.org/pdf/math/0209324#page=13)
makes those evaluations jointly injective. An element divisible by every
$Φ_{p^2}$ in the subset therefore vanishes.

For fixed $r=p^2$, choose polynomial lifts $f_N$ of a compatible system and
put $g=f_r$. For $N\ge r$, $f_N-g$ is divisible by $Φ_r$. The quotients
$(f_N-g)/Φ_r$ are Cauchy because $I_N/Φ_r$ is divisible by $I_m$ whenever
$N\ge m+r$. Indeed the interval $(m,m+r]$ contains a multiple of $r$ so that the
corresponding factor is divisible by $Φ_r$. Thus $f-g=Φ_r h$ in $H$.
All hypotheses of the algebraic rigidity result hold, so any ordinary
derivation $H\to H$ preserving those ideals is zero. No continuity of the
derivation was used. The construction of $H$ and Habiro's injectivity
theorem are external to these Lean modules.

### 5. Twisting can still leave the wrong size at one

[The public sandbox](https://github.com/chrisjlui27/absolute-shtuka-lean/blob/main/QSandbox/QInteger.lean)
isolates a nonvanishing condition and an Archimedean estimate for a particular
Wronskian. The sandbox proves `two_mul_wr_derivative_eval_one` and its companion
[NoGo.lean](https://github.com/chrisjlui27/absolute-shtuka-lean/blob/main/QSandbox/NoGo.lean)
treats ordinary derivations over the rationals. The following argument extends
the derivative calculation to observations satisfying a product rule. The
sandbox allows a wider class of additive operators.
Let $d:\mathbb Z[q]\to\mathbb Z$ be additive, with
$d(fg)=f(1)d(g)+g(1)d(f)$. This follows from a two-sided twisted product
rule after evaluating both twists at the same point, even over a larger ring.
Set $A=[a]_q$, $B=q^a[b]_q$, $c=a+b$ and $W=A(1)d(B)-B(1)d(A)$.

In `QFiberWronskian.lean`, `QPowerLift.response_identity` and `height_barrier` prove

$$
2W=abc\,d(q),\qquad
W\ne0,\quad |W|\le K ab c^ε\quad\Longrightarrow\quad c^{1-ε}\le 2K
$$

for positive $a,b$ in the implication. Integrality forces $|d(q)|\ge1$
in the nonzero case. For any real $K$ and $ε<1$, `no_uniform_response`
chooses a single coprime pair $(1,b)$ defeating every such $d$ at once.
Changing the operator for each pair still fails. Nonadditive p-derivations,
nonintegral targets and other height constructions require separate analysis.

## Reproduction and open questions

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Arithmetic.CyclotomicReturnAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Arithmetic/CyclotomicReturnAudit.lean
```

The audit checks declarations from six mathematical modules and the requested
theorem names. It permits only the standard foundational axioms. It does not
check cited papers. No global Weil base, all-place gluing theorem, comparison
of Kodaira–Spencer classes, uniform height inequality or proof of abc is claimed.
