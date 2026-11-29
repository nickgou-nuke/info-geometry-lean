# Souto Möbius audit: theorem contract and source review

## Provenance and intended scope

Source: Felipe Oliveira Souto, *A Path to the Riemann Hypothesis: Geometric
Approach via Non-Orientable Surfaces*, version 1, posted 15 December 2025,
DOI [10.20944/preprints202512.1313.v1](https://doi.org/10.20944/preprints202512.1313.v1).
The [publisher's text](https://www.preprints.org/manuscript/202512.1313) and
[PDF](https://www.preprints.org/frontend/manuscript/5a451cc48e75e17b9cbdb8ff2ae6c628/download_pub)
label it a not peer-reviewed version. The PDF has a cover followed by nine
numbered article pages. This review was requested on 29 November 2026.

The intake was the user's five-part mathematical audit and proposed
`SoutoMobiusAudit.lean`. Its central formulas were
`soutoTau z = 1 - conj z`, `trueGlideTau z = 1 + conj z`, and
`pairedZeroLogDeriv rho s = (s-rho)⁻¹ + (s-(1-conj rho))⁻¹`.
Its stated targets also included ordinary Möbius cohomology, bundle patching,
Euler-factor holomorphicity, residues/holonomy, and reality of an actual zeta
product. Those additional objects do not occur in the supplied Lean types.

This task constructs counterexamples to the paper's proposed implications.
It does not claim an off-line zero of the Riemann zeta or xi functions, a
resolution of RH, or a theorem about the proposed Dirac operator.

Base source revision: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Pinned environment: Lean `v4.34.1`; Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Intake classification and acceptance contract

| Intake claim | Exact carrier and intended formal result | Boundary |
|---|---|---|
| The claimed involution is not free | `AddCircle (2 : ℂ)`, literally `ℂ / AddSubgroup.zmultiples 2`; descend conjugation, prove both affine maps respect projection, exhibit fixed points of `1-conj`, prove `1+conj` is involutive and free | No identification of the orbit space with a surface or cohomology computation is assumed |
| Symmetry does not localize zeros | Native entire complex polynomial with roots `1/4 ± I`, `3/4 ± I`; prove functional and Schwarz symmetries and an off-line zero strictly inside the strip | Polynomial countermodel, not an actual zeta zero |
| Reflected poles satisfy the scalar identity | Complex inverse-sum identity, actual native `logDeriv` outside roots, and native punctured-limit simple-pole coefficients with nonremovability | The algebraic identity uses total inversion; analytic interpretation has domain hypotheses |
| Integer residues do not determine the real part of a pole | Actual `circleIntegral` of two explicit positive simple poles on a circle enclosing both, followed by native complex exponential | Explicit rational integrand; no global quotient holonomy or xi multiplicity theorem |
| The zeta product can be real away from the critical line | Native `riemannZeta` Schwarz symmetry, reality for real inputs, and witness `s = 1/4` inside the strip | Values at analytic poles must not be interpreted through Lean's totalized definitions |
| Möbius ordinary `H²`, `w₁²`, `c₁`, Euler characteristic | Corrected mathematical explanation by deformation retraction | Open formalization debt; the arithmetic equality `2-3+1=0` does not discharge it |
| Proposed patching and Euler factors fail | Direct source-level chart check and nonzero antiholomorphic derivative | Not included as a formal bundle/Wirtinger theorem in this change |

Generation, independent source audit, and independent acceptance are separate
roles. Acceptance requires complete proofs, exact-source compilation, a
placeholder scan, semantic review, and declaration axiom inspection permitting
only `propext`, `Classical.choice`, and `Quot.sound`.

## Reused owners and established dependencies

The source search covered coordinate symmetries, Möbius and Klein quotients,
pole reflection, regular parts, logarithmic derivatives, native zeta and
completed-zeta symmetries, contour periods, and their imports/consumers.

- `Arithmetic/ZetaCoordinateSymmetryBase.lean` owns the critical reflection
  and critical-line predicate.
- `External/Auto/KleinBottle.lean` owns the raw glide and its square. This is
  repository-owned source despite its directory name.
- `Topology/KleinBrillouinBase.lean` and `Topology/KleinBottleOrbitQuotient.lean`
  provide the existing quotient-action proof patterns, on a different carrier.
- `Analysis/SimplePoleReflection.lean`, `Analysis/TwoSheetPoleCancellation.lean`,
  and `Analysis/SimplePoleRegularPart.lean` distinguish coefficient reflection,
  one-form pullback, punctured limits, and actual removability.
- `Arithmetic/ZetaSymmetryHeuristicComplement.lean` already proves an even
  polynomial can have off-axis zeros. The new example adds both symmetries and
  nonreal roots strictly inside the strip.
- `Arithmetic/ActualRiemannXiSchwarzBridge.lean` proves the completed-zeta
  Schwarz law from its concrete Mellin definition; it is not a supplied field
  assuming that law.
- `Canonical/ZetaLogarithmicPoleCirclePeriod.lean` owns actual contour
  computations with a *negative* residue convention; the positive inverse-sum
  calculation must retain its own sign.
- Native Mathlib supplies `AddCircle`, quotient homomorphisms, `logDeriv`,
  `AnalyticAt.tendsto_mul_logDeriv_simple_zero`, circle integrals, Gamma
  conjugation, and the integer-period exponential identity.

The relevant dependency chains are quotient-compatible lift → descended
involution/freeness; polynomial → native derivative → punctured pole limit →
nonremovability; Mellin conjugation → completed zeta/Gamma conjugation → zeta
reality. Similar terminology alone supplies none of these arrows.

## Corrected mathematical audit

### 1. The two affine maps have different fixed-point behavior

Put `r(z) = 1 - conj z` and `g(z) = 1 + conj z`. In real coordinates,

\[
r(\sigma+it)=(1-\sigma)+it,\qquad
g(\sigma+it)=(1+\sigma)-it.
\]

Thus `r(it) = 1+it` does not implement the given seam. Every point `1/2+it`
is fixed by `r`. On the period-two cylinder there is a second fixed vertical
component, represented by `3/2+it`: the fixed-point equation is
`1 - 2 Re(z) ∈ 2ℤ`. These components are copies of the real line, not circles.

The lift `g` is **not** an involution on the complex plane: `g(g(z)) = z+2`.
It becomes an involution on `ℂ/2ℤ`. A fixed quotient class would give
`1 + conj z - z = 2k` for an integer `k`; real parts would imply `1 = 2k`.
This is impossible. Representative compatibility and the actual quotient
theorems are needed; a calculation on the cover alone does not construct the
descended action.

These theorems concern the base quotient. Correcting the deck map does not
establish that xi is equivariant under the glide or descends as a section;
that requires separately defined fiber data and a compatibility proof.

### 2. Ordinary Möbius topology does not give the stated degree-two classes

The paper uses an unbounded transverse coordinate `t ∈ ℝ`. Its surface is the
noncompact Möbius line bundle, without boundary. A compact truncation is a
Möbius band with boundary; these are different spaces with the same ordinary
homotopy type. The seam itself is not a boundary after gluing.

The homotopy

\[
H_u([\sigma,t])=[\sigma,(1-u)t],\qquad 0\leq u\leq1,
\]

respects `(0,t) ∼ (1,-t)` and retracts the surface onto its core circle
`{[σ,0] : 0 ≤ σ ≤ 1}`, whose endpoints are identified. This core is not the
vertical critical line.
Consequently its **ordinary** cohomology satisfies

\[
H^2(M;\mathbb Z)=H^2(M;\mathbb Z/2)=0,
\qquad w_1(M)^2=0,\qquad\chi(M)=0.
\]

An ordinary complex line bundle over this space has zero first Chern class.
A Real or dianalytic bundle requires a different definition and possibly
twisted coefficients. Ordinary, compactly supported, relative, and twisted
cohomology must not be conflated.

The user's numerical cell count `2-3+1=0` is compatible with a rectangular
decomposition of a compact Möbius band. It is not itself a formal theorem
about either surface, and it is not a finite cell decomposition of the
noncompact surface. No Euler-characteristic theorem is claimed from that
numeral equality.

The displayed curvature integral in Appendix A.2 is already inadequately
defined. An ordinary complex-valued top-degree form needs orientation data or
an appropriate twist; the proposed bundle/section has not descended; logarithms
at zeros require a current or excision argument; and truncations have boundary.
It should therefore **not** be asserted that the integral as written equals
`N(T)`. On an oriented planar domain with zero-free boundary, the argument
principle counts zeros with multiplicity. A symmetric rectangle counts both
positive and negative ordinates, so the usual positive-ordinate count `N(T)`
would occur twice. Such zero counts cannot supply the asserted constant `2`.
This does not prohibit integration of curvature *densities* on nonorientable
surfaces.

The deformation-retraction, cohomology, characteristic-class, and surface
Euler-characteristic statements in this subsection are mathematical analysis;
their native Lean surface constructions remain explicit formalization debt.

### 3. The proposed patching and Euler factor fail their own checks

The proposed local expression sends the equivalent seam representatives
`it` and `1-it` to

\[
(it,\xi(it)),\qquad(-it,-\xi(it)).
\]

For `t ≠ 0`, even the base coordinates disagree. The functional equation gives
`ξ(1-it)=ξ(it)`, without the additional minus sign. Moreover, a genuine bundle
trivialization has domain `π⁻¹(U)` and an independent fiber coordinate; the
paper's displayed maps instead resemble local section expressions. This
refutes that construction. It does not say that constant transition factors
`±1` can never define a legitimate topological line bundle.

A nonorientable surface does not inherit an ordinary complex manifold
structure from its orientable cover. A Klein-surface construction uses
dianalytic charts, including antiholomorphic transitions, with compatible
fiber data.

For `p > 1`, set `ℓ = log p`, `q = exp(ℓ(conj s-1))`, and write the proposed
Euler factor as

\[
G_p(s)=\frac{1-e^{-\ell s}}{1-q}.
\]

Where its denominator is nonzero,

\[
\frac{\partial G_p}{\partial\bar s}
=\frac{\ell(1-e^{-\ell s})q}{(1-q)^2}.
\]

At `s=1/2` this is `ℓ p^(-1/2)/(1-p^(-1/2))`, which is nonzero. This explicitly
establishes nonholomorphicity; the appearance of a conjugate alone would not
rule out cancellation in an arbitrary formula. There is also no region where
the ordinary Euler products at both `s` and `1-conj s` converge absolutely:
their respective requirements are `Re(s)>1` and `Re(s)<0`.

No bundle-patching or Wirtinger-derivative theorem is claimed as kernel-checked
by the present files.

### 4. Reflection antisymmetry is compatible with genuine off-line poles

For an arbitrary parameter `ρ`, put

\[
f_\rho(s)=\frac1{s-\rho}+\frac1{s-(1-\bar\rho)}.
\]

Then conjugation of the reflected expression gives

\[
\overline{f_\rho(1-\bar s)}
=-\frac1{s-(1-\bar\rho)}-\frac1{s-\rho},
\]

so `fρ(s) + conj(fρ(1-conj s)) = 0`. The scalar property is called
**reflection antisymmetry** here. It is not an independently established
Hermiticity theorem for a Dirac operator.

Lean totalizes inversion with `0⁻¹=0`, so the algebraic identity needs no
pole-exclusion hypotheses. The analytic theorem instead identifies the
expression with the native logarithmic derivative of

\[
P_\rho(s)=(s-\rho)(s-(1-\bar\rho))
\]

away from its roots. When the roots are distinct, native punctured limits
give coefficient `+1` at each root and rule out a continuous extension there.
Thus the reflected sum identity does not remove either individual pole.
If the roots coincide, `Pρ` has a double root and its logarithmic derivative
has coefficient `2`.

For a countermodel with both functional and Schwarz symmetry and nonreal
zeros strictly inside the strip, use

\[
Q(s)=\big((s-\tfrac14)^2+1\big)
     \big((s-\tfrac34)^2+1\big).
\]

It is entire, satisfies `Q(1-s)=Q(s)` and `Q(conj s)=conj(Q(s))`, and has the
four roots `1/4±i`, `3/4±i`. In particular the zero `1/4+i` is not fixed by
the critical reflection. This is a countermodel to the inference from those
symmetries to localization. It makes no assertion that `Q` has all the
arithmetic, growth, or zero-counting properties of xi.

For the explicit quadratic's logarithmic derivative, a positively oriented
circle enclosing both inverse contributions gives the actual contour integral

\[
\oint \frac{P_\rho'(s)}{P_\rho(s)}\,ds=4\pi i,
\qquad
\exp\left(\oint \frac{P_\rho'}{P_\rho}\,ds\right)=1.
\]

The more general textbook statement uses multiplicities and winding numbers:
`2πi Σ mρ wind(γ,ρ)`. A reflected pair of distinct zeros of common multiplicity
`m` contributes `4πim`, so a claim of `+1` at every xi zero would silently
assume simplicity. None of these integer periods depends on `Re(ρ)`. This
does not compute every possible global holonomy on the nonorientable quotient.

The paper's Lemma 2 has a separate one-form sign error. For `h(s)=1-s`, the
coefficient changes sign and the differential also changes sign:

\[
h^*\left(\frac{\xi'}{\xi}\,ds\right)
=\left(-\frac{\xi'}{\xi}\right)(-ds)
=\frac{\xi'}{\xi}\,ds.
\]

The coefficient is antisymmetric; the pulled-back one-form is invariant.
Also, the source's Theorem 6 has an outer conjugation around its second
displayed fraction that was omitted in the user's transcription. The paired
calculation above retains the conjugation explicitly.

### 5. An actual zeta product is real off the critical line

The concrete Mellin definition gives the completed-zeta Schwarz law. Gamma
conjugation transfers it to Mathlib's actual `riemannZeta`:

\[
\zeta(\bar s)=\overline{\zeta(s)}.
\]

Hence, for real `x` away from `0` and `1`,
`ζ(x)ζ(1-conj x)=ζ(x)ζ(1-x)` is a finite real number. The formal witness
`x=1/4` puts both arguments inside the critical strip and away from the pole.
This proves more than a reality identity for an unrelated polynomial.

On the critical line the paper's product is actually `ζ(s)²`, since
`1-conj s=s`. It is not the squared modulus. The product `ζ(s)ζ(conj s)`
is the squared-modulus expression. Thus even the advertised critical-line
reality premise requires a correction; xi or a Hardy phase adjustment has
different reality properties from this zeta product.

### Additional quotient mismatches

For the separately defined map `ι([s])=[1-s]`, every seam point is fixed:
`ι([it])=[1-it]=[it]`. The paper's Lemma 1 omits this fixed component. The
boundary-gluing equivalence also does not identify generic interior points
`ρ` and `1-conj ρ`; Theorem 3 uses an identification not provided by that
quotient relation. These observations are source-level analysis, not extra
Lean surface theorems in this change.

## Supporting references

The disputed formulas and theorem locations are checked against the versioned
publisher sources above. The calculations in this report are independent
mathematical checks. For the distinctions used in that analysis, see:

- Allen Hatcher, *Algebraic Topology*,
  [§3.H, local coefficients and compact supports](https://pi.math.cornell.edu/~hatcher/AT/ATch3.4.pdf).
  Compactly supported cohomology requires proper maps and proper homotopies;
  the ordinary circle retraction must not be used indiscriminately there.
- Enrico Bombieri, *The Riemann Hypothesis*, in the
  [Clay Millennium Problems account](https://www.claymath.org/wp-content/uploads/2022/02/MPPc.pdf),
  for the contour zero-counting setup. Check the author's convention for
  `N(T)` when comparing a symmetric rectangle with a positive-ordinate count.
- NIST [DLMF §25.2](https://dlmf.nist.gov/25.2), for the analytic continuation
  and the unique simple pole at `s=1`.

Lean claims are supported by the owner types and the recorded compiler/axiom
checks, not by these literature references.

## Verification status

Independent exact-source acceptance passed on 29 November 2026 in run
`run-fh9i18ar`, with the pinned Lean and Mathlib revisions stated above.
The default checker processed a closure of **26 repository modules**: all
**six selected targets compiled afresh**, and 20 dependencies reused successful
outputs only after source, recursive-import, artifact, and log provenance
checks. All six target compiler logs were empty: **zero errors and zero
compiler warnings**.

The native declaration audit inspected **97 owned declarations**, including
private and generated declarations, and checked their transitive axiom
dependencies. The only axioms were `propext`, `Classical.choice`, and
`Quot.sound`.

| Mathematical owner | Owned declarations audited |
|---|---:|
| `Topology.ComplexPeriodCylinder` | 28 |
| `Analysis.ConjugateReflectionLogDeriv` | 34 |
| `Arithmetic.SymmetricStripPolynomialCounterexample` | 25 |
| `Analysis.PairedPoleCircleIntegral` | 5 |
| `Arithmetic.RiemannZetaConjugation` | 5 |

The sixth target, `Arithmetic.SoutoMobiusAudit`, is an import-only aggregator.
The audit counts declarations attributed to each owner in the combined
environment, including generated equation lemmas; it is not a count of
source-written theorems. Unused declarations in dependency owners are not
separately enumerated.

To reproduce the scoped check, select the pinned Lean/Lake on `PATH` and
provide the pinned Mathlib checkout and its native dependency artifacts, then
run the default command without a development `--target` selection:

```sh
python3 tools/quality/check_souto_mobius.py \
  --output .lake/souto-mobius-verification
```

Independent source checks also completed:

- The staged proof gate and staged/worktree whitespace checks exited zero.
- The active-code scan found no `sorry`, `admit`, custom `axiom`, `unsafe`,
  `partial`, `native_decide`, or `True` certificate placeholders.
- The semantic-vacuity gate exited zero with six nonblocking lexical
  `trivial_surface` warnings. They concern concrete involution, parameter-swap,
  polynomial-root, and quotient-compatibility lemmas. Their short native
  proofs establish those statements; they are not empty conclusions.
- All seven legacy per-file vacuity commands exited zero. Four regex findings
  in two files were reviewed as false positives: a multiline continuity proof
  misread as empty, textual parameter-use heuristics, and a concrete real-cast
  simplification. No warning or gate was suppressed.

Source review and independent acceptance were separate from generation. The
acceptance disposition is **accepted with limited scope**, not root-package
acceptance. Its retained local record is `qa-acceptance-run-fh9i18ar.json`
(SHA-256 `691116af6dc5e48b336fc48a06e58f07cc6b215937a415a81e2b23e3f09f84b0`).

Both maintained root-workspace attempts were also run:

```sh
python3 tools/infra/run_locked_lean.py \
  lean/InfoGeometry/Arithmetic/SoutoMobiusAudit.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Arithmetic.SoutoMobiusAudit
```

Both exited `1` **before theorem compilation**, at the existing missing
`external_refs/Stacks/lakefile.toml` configuration. Dependency pins, package
configuration, hooks, and gates were not changed to avoid this failure.
The direct exact-source run does not apply root Lake target options, compile
the full `InfoGeometry.All` aggregator, or establish a successful full
root-package/push gate. Publication must retain this limitation explicitly.
