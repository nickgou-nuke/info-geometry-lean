# Wiki arithmetic gap implementation contract

## Provenance and status

- Parent repository: `nickgou-nuke/info-geometry-lean`.
- Source base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Wiki intake SHA-256: `2b1208e50cc9cf9ebe8877974ed5b2ba55ecf0a0525225211dfdf390b8242818`.
- Native dependency pin inspected: Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, with Lean `v4.34.1`.
- **Native validation passed on 2026-12-06.** The four owner targets compiled on the unchanged native pins, and a fresh Lean audit accepted all 65 owned declarations, including 55 theorem declarations and private/generated helpers.
- Only `propext`, `Classical.choice`, and `Quot.sound` occurred as transitive axiom dependencies. No selected declaration was axiomatic, unsafe, or partial.
- The 20 Python checker regression tests passed. All 145 source/configuration fingerprints matched before and after the native validation and matched this implementation checkout.

The patch closes four explicit connections found by the wiki-to-source audit.
It reuses the actual arithmetic and operator carriers already in the repository.
It does not attempt to turn every unmatched wiki word into a new mathematical definition.

## Native owners

| Owner | Implementation scope |
|---|---|
| `lean/InfoGeometry/Arithmetic/RealDoubledReadoutInverse.lean` | Constructed two-sided inverses for the existing real doubled value readout |
| `lean/InfoGeometry/Arithmetic/WeightedMangoldtLogCoordinates.lean` | Exact logarithmic-coordinate growth equivalences and constant absorption |
| `lean/InfoGeometry/OperatorAlgebra/FiniteFrameVolume.lean` | Native norm determinant of actual finite synthesis operators and its transport law |
| `lean/InfoGeometry/Arithmetic/GeneralizedRiemannHypothesisContracts.lean` | Conditional trivial-character implication from the existing Hecke contract to the Dedekind contract |

## 1. Certified real value-operator inverses

**Carrier.** Real continuous linear endomorphisms of the existing `DoubledSpace E`,
where `E` is a real normed inner-product space. The actual existing readout is
`scalarOp a b = a • 1 + b • clockAxis`.

**Construction.** Its action on the two sheets proves

\[
S(a,b)S(c,d)=S(ac-bd,ad+bc).
\]

For `a != 0 or b != 0`, the denominator `a^2+b^2` is proved nonzero, and the
implementation constructs a native Mathlib `Units` value whose inverse is

\[
S(a,b)^{-1}=S\!\left(\frac a{a^2+b^2},\frac{-b}{a^2+b^2}\right).
\]

Both inverse equations are proved. They are not fields supplied as assumptions.
For a nontrivial seed, `scalarOp_isUnit_iff` reflects exactly the nonzero
coordinate-pair condition. The actual Dirichlet and zeta value readouts receive
unit constructors and invertibility/nonvanishing equivalences. A native zeta
corollary uses Mathlib nonvanishing only in `Re(s)>1`.

**Reused owners.** `RealDoubledDirichletReadout`, `Krein.DoubledSpace`,
`scalarOp_apply`, `scalarOp_eq_zero_iff`, the actual readout zero equivalences,
and `riemannZeta_ne_zero_of_one_lt_re`.

**Boundary.** The coefficients are central real scalars and these readouts form
a commutative subalgebra inside the full endomorphism ring. The inverse formula
does not apply to arbitrary noncommuting operator coefficients. The arithmetic
boundary remains actual Mathlib L-values; this is neither a Hilbert--Pólya
operator nor a spectrum/zero identification. `Nontrivial E` is retained exactly
where faithful zero/invertibility reflection needs it.

## 2. Weighted remainder in logarithmic coordinates

**Carrier.** Arbitrary real coefficients `a : Nat -> Real`, real centering
parameters `kappa, beta`, and a fixed real sign. Define the actual profile

\[
L(t)=\frac{G_a(e^t)}{e^t}=R_a(e^t).
\]

The finite-prefix formula and the equality to the existing `centeredRemainder`
are identities. They assert no arithmetic cancellation.

**Exact growth equivalence.** `realRemainderPowerBound_iff_log` preserves the
same multiplicative constant while exchanging cutoffs `x0>=1` and `t0>=0`:

\[
\exists C\ge0,\ x_0\ge1:\ \forall x\ge x_0,\ \mathrm{sign}\,R_a(x)\le Cx^r
\quad\Longleftrightarrow\quad
\exists C\ge0,\ t_0\ge0:\ \forall t\ge t_0,\ \mathrm{sign}\,L(t)\le Ce^{rt}.
\]

The corresponding centered-smoothing statement shifts exponent `alpha` to
`alpha-1`. Integer-cutoff equivalences retain `kappa>=0`, `sign=1 or sign=-1`,
and the existing nonnegative-exponent interpolation condition where needed.

**Constant absorption.** If `r<s`, set `delta=s-r>0`. For
`t>=max(t0,C/delta)`, the explicit inequalities
`C<=delta*t<=exp(delta*t)` absorb `C` into the larger exponential rate.
Applying this with half the requested epsilon gives a unit-coefficient envelope.
Consequently, a native `RealRemainderSqrtBound` supplies

\[
\sigma>\tfrac12\quad\Longrightarrow\quad
\forall^{\mathrm{eventually}}t\to+\infty,\quad
\mathrm{sign}\,L(t)\le e^{(\sigma-1)t}.
\]

The sign remains fixed before the positive-epsilon quantifier.

**Reused owners.** `WeightedMangoldtSmoothing`, its exact normalization,
real/integer power-bound equivalences, `Real.exp_mul`, real log/exp order
identities, and `Real.add_one_le_exp`.

**Boundary.** This is a fixed-sign, one-sided growth implication. It supplies
the growth premise needed by a Landau-style argument. It does not construct
polar continuation, residue signs, integrability, twist noncancellation,
an arithmetic growth bound, or an absolute-value estimate.

## 3. Real finite-frame volume from actual synthesis

**Carrier.** A finite family `phi : iota -> E` in a real normed inner-product
space and the existing actual synthesis operator
`Sphi : EuclideanSpace Real iota ->L[Real] E`.
Define `V(phi)=Sphi.toLinearMap.normDet`.

The implementation proves

\[
\operatorname{range}S_\phi=\operatorname{span}_{\mathbb R}\{\phi_i\},\qquad
V(\phi)^2=\det\operatorname{Gram}(\phi),\qquad
V(\phi)>0\iff\phi\text{ is linearly independent}.
\]

For an actual continuous linear map `T : E ->L[Real] F`, synthesis composes
with `T`, and the exact volume multiplier is the native norm determinant of
`T` restricted to `range Sphi`. This works without finite-dimensionality or
completeness of the ambient source/codomain.

If `card iota = finrank Real E`, the full-source formula is

\[
V(T\phi)=\operatorname{normDet}(T)V(\phi),\qquad
\det\operatorname{Gram}(T\phi)
=\operatorname{normDet}(T)^2\det\operatorname{Gram}(\phi).
\]

With independent `phi` and injective `T`, logarithmic volumes add. Empty
families are permitted; degenerate families have zero volume. Lean's total
logarithm convention is stated separately from the nondegenerate geometric
interpretation.

**Reused owners.** `FiniteFrameMultipliers.synthesis`, `synthesis_apply`,
`synthesis_basis`; Mathlib `LinearMap.normDet_sq_eq_det_gram`,
`normDet_comp`, `normDet_comp_of_finrank_eq`, `normDet_ne_zero_tfae`, and
the native Gram determinant/linear-independence equivalence.

**Boundary.** No scalar or diagonal replacement of `T` is made. These are
finite Hilbert-space volume identities, not an integral-lattice construction,
an arithmetic denominator/index estimate, a general Hadamard bound, or a
discharge of the GRH A/B/C hypotheses.

## 4. Same-continuation Hecke-to-Dedekind implication

The added theorem is exactly

\[
\texttt{HeckeLZerosOnLine}\ \Longrightarrow\ \texttt{DedekindZetaZerosOnLine}.
\]

For the given number field and meromorphic function `f`, use the trivial
unit-valued Hecke character. The native theorem
`NumberField.heckeLSeries_one_eq_dedekindZeta` converts the existing equality
on `Re(s)>1`. The assumed Hecke zero-location contract then applies to the
**same function `f`**, the same meromorphicity proof, and the same positive
meromorphic order.

No existence or uniqueness of analytic continuation is manufactured. The
premise remains explicit. The result does not prove either GRH contract,
the reverse implication, Dirichlet GRH for general Hecke characters, or a
Dedekind-to-classical-RH bridge.

## Dependency and validation contract

These are source-backed mathematical connections. Their dependencies are the
existing owners and the named Mathlib theorems above. No new archetype poset
is declared by assigning ranks or by forgetting declaration identity; an
implication order on already proved propositions would not preserve proof provenance.

The dedicated native checker is intended to be invoked from the repository root:

```bash
python3 tools/quality/verify_wiki_arithmetic_bridges.py --lake PINNED_LAKE --threads 1
```

Replace `PINNED_LAKE` with the absolute path to the Lake binary matching the
unchanged native toolchain. Follow the repository's shared-lock and serialized
build requirements. Do not update dependency pins or clean caches as a repair.

The associated audit owner is `tests/WikiArithmeticBridgesAudit.lean`. Its
selected module scope is the four native owners in the table. The audit source
walks owned declarations, including private/generated ones, and is designed to
reject unsafe, partial, or axiomatic declarations and transitive axiom
dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

The dedicated checker completed with exit code 0. Its `lake --rehash build`
completed successfully (4114 Lake jobs), followed by a fresh Lean audit:

| Audit owner | Owned declarations |
|---|---:|
| `RealDoubledReadoutInverse` | 26 |
| `WeightedMangoldtLogCoordinates` | 17 |
| `FiniteFrameVolume` | 17 |
| `GeneralizedRiemannHypothesisContracts` | 5 |
| **Total** | **65** |

The 55 theorem declarations include generated/private helpers; this is not a
claim of 55 newly authored public theorem statements. Logs and source hashes
are recorded under the ignored `integrations/grh/artifacts/wiki-arithmetic/`
validation directory. `canonical-source-correspondence.json` verifies that the
build checkout and this implementation checkout contain identical checked
sources. The repository staged-source and publication gates are separate.

This successful dedicated native check covers its stated owners and the
transitive axiom dependencies of their declarations. It does not certify every tracked repository
file, the optional external GRH proof, a fresh complete dependency graph,
publication gates, or the physical interpretations of the framework.
