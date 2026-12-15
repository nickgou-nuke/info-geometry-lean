# Apollonius, Aitchison, and the Peirce tangent

**Candidate extension — native verification pending.** The three new
mathematical modules have passed independent source review. Their native Lean
elaboration and the expanded six-owner axiom audit remain queued under the
shared compiler lock. The earlier PR #532 verification applies to its original
owners at `4e881dff830f1da0474b39912a6777f3e1122063`, not to this extension.

## Intake and provenance

User request, 15 December 2026: “connect to the apolonium geometry and the
atchison geometry”, following the verified Peirce tangent development in
upstream draft PR #532. The interpreted mathematical subjects are Apollonius
distance-ratio geometry, the Apollonian boundary cross-ratio metric, and
Aitchison compositional geometry. Descartes circle packings are a separate
construction and are not identified with a statistical simplex.

Source baseline: `4e881dff830f1da0474b39912a6777f3e1122063`.
Toolchain and dependency pins are unchanged. Existing owner source and exact
Lean theorem types, rather than historical docstrings, determine reuse.

## Connection and normalization

For two positive measurements a,b, the composition p=a/(a+b) has odds a/b.
Its logit is ell=log(a/b), rapidity is eta=ell/2, and its two centered log-ratio
coordinates are (eta,-eta). With the existing CLR-Euclidean convention,

- binary Aitchison squared distance is 2(eta-eta')^2;
- binary interval Hilbert/Apollonian distance is 2|eta-eta'|;
- Aitchison perturbation adds ell and eta.

For two focal points 0 and 1 in the complex plane, the positive measurements
are the Euclidean distances ||s|| and ||1-s||. Their normalization gives
logit=log(||s||/||1-s||). The alternative squared-distance composition is
the Aitchison perturbation of this composition with itself; its rapidity is
the unsquared log-distance ratio. The factor of two is explicit.

Apollonius circles are fibers of this binary observation. Consequently its
pullback metric is degenerate along a fiber; it does not identify a plane
with the one-dimensional simplex. A section along the real interval is a
concrete way to prove the observation is onto the binary simplex.

## Owner search and missing implications

Inspected source families include Probability/AitchisonFinite,
Physics/AitchisonCLRSimplex, AitchisonRapidityApollonian,
AitchisonTraceDeterminantBridge, AitchisonCartanDuallyFlatBridge,
HilbertApollonianProjectiveBridge, PositiveMeasure, the BipolarCrossRatioLog
and BipolarApolloniusReflectionMetric owners, the two-sheet functional
calculus and relative-log owners, FiniteRelativeModularOperator, and the
actual MatrixGeometry tangent with PeirceTangentParaHermitian.

Existing sources already prove CLR/softmax inversion, perturbation
additivity, binary rapidity/distance normalization, cyclic trace geometry,
certified two-sheet inverses, and noncommutative two-sheet CFC logarithms.
The selected additions connect those owners through actual maps:

1. Normalize the existing positive-distance data into the existing binary
   simplex; prove the odds, logarithmic readout, fibers, and real section.
2. Restrict the existing regular-bimodule operator to the actual idempotent
   tangent. For r=odds(p), conjugation by rP+(1-P) scales the positive corner
   by r and the negative corner by 1/r. Derive invertibility, perturbation
   composition, commutation with K, and preservation of both existing forms.
3. Realize the existing two-dimensional cylinder metric and
   alternating form by an explicit real-linear map into the rank-one
   two-by-two Peirce tangent, identifying its compatible involution and
   transporting the actual tangent action to the explicit Lorentz boost.

These are finite algebraic/coordinate targets. No new proof-packet structure,
assumed conclusion, or scalar replacement of a noncommutative tangent is
part of the contract.

## Operator carrier and positivity boundaries

For P^2=P and Q=1-P, use the odds-normalized unit U=rP+Q, r>0.
Its inverse is certified as r^(-1)P+Q. The action is U X U^(-1), on the
existing full complex matrix tangent. The positive and negative corners
scale by r and r^(-1), so the coefficient multiplying the para generator
is log r=logit(p)=2 rapidity(p).

When P is a star projection, the positive-operator CFC logarithm is
log U=(log r)P. Thus [log U,X]=(log r)KX. This is a genuine operator
commutator, but not a construction of the analytic Tomita modular flow.

The operator pP+(1-p)Q need not have trace one for arbitrary sheet ranks.
Normalizing by a central positive scalar does not change conjugation. A
binary composition of two distinct spectral weights must not be confused
with a composition of sector probabilities when multiplicities differ.
Likewise, varying these weights with P fixed and varying P itself are
different tangent directions.

## One weighted matrix, two actions

At P0=E00, U=rP0+(1-P0) is diag(r,1). Its normalized action on a positive
column (p,1-p) is the fractional-linear transformation

```
p -> r*p / (r*p + 1-p).
```

This multiplies odds by r and is precisely perturbation by the binary
composition whose odds are r. In the complex Cayley coordinate
w=s/(1-s), the corresponding fractional-linear formula is
s -> r*s/(1-s+r*s), where its denominator is nonzero; it gives w -> r*w.
These chart identities are explanatory algebra, not a new global chart
or projective-manifold theorem in this change.

The new native tangent action is the adjoint action of this same U. The
projector remains fixed because U commutes with P. Tangent corners carry
reciprocal weights r and 1/r. Removing a common scalar from U gives
diag(exp(eta),exp(-eta)) when r=exp(2*eta), so fundamental weights are
plus/minus eta while adjoint corner weights are plus/minus 2*eta. This is
the reason the tangent boost parameter is twice binary rapidity.

## Concrete maps and theorem owners

`Canonical/ApolloniusAitchisonBridge.lean` constructs a positive measure
from the two distances, uses `PositiveMeasure.normalize`, and adapts it to
the existing `BinarySimplexPoint`. It proves its probability, odds, logit,
and rapidity readouts, an actual section through the real interval,
surjectivity, and the equivalence between a fiber and the distance-ratio
locus. The uniform fiber is the perpendicular bisector. Squared distances
are implemented through `perturb C C`, with their probability formula and
the same-fiber theorem proved explicitly.

`Canonical/PeirceAitchisonAction.lean` constructs a native complex-linear
equivalence of the existing tangent submodule. The ambient equivalence is
the existing regular-bimodule equivalence with its four inverse laws
discharged from the certified native inverse. For X=X_+ + X_-,

```
A_q(X) = r X_+ + r^(-1) X_-
       = ((r+r^(-1))/2) X + ((r-r^(-1))/2) K(X),  r=q.odds.
```

Its public theorems prove identity at the uniform state, perturbation
composition, preservation of both complex and real trace/symplectic forms,
commutation with K, and the CFC logarithmic commutator under the explicit
star-projection hypothesis. The positivity adjective applies to the
weights for arbitrary idempotents; matrix positivity requires that
star-projection hypothesis.

`Canonical/ApolloniusPeirceFrame.lean` uses P0=E00 in M2(C) and the actual
native tangent. Its real-linear injection is

```
F(xi,theta) = [[0, xi+theta], [xi-theta, 0]].
```

It proves K(F(v0,v1))=F(v1,v0), injectivity, and

```
Re Tr(F(v)F(w))     = 2(v0*w0-v1*w1),
Re Tr(K(F(v))F(w))  = 2(v1*w0-v0*w1).
```

The ordered coordinate basis therefore has alternating pairing -2, in
agreement with the existing left-K convention. The positive radial line
has self-pairing equal to the existing binary Aitchison squared distance.
That distance identity uses a fixed positive line. Perturbation is
represented on the entire neutral plane, which the boosts preserve.
The action preserves this selected real plane and becomes

```
A_q(F(v0,v1)) = F(a*v0+b*v1, b*v0+a*v1),
a=(r+r^(-1))/2, b=(r-r^(-1))/2.
```

Thus a=cosh(log r), b=sinh(log r) as an elementary interpretation of the
displayed coefficients. The theorem uses the explicit rational
expressions and certifies the actual maps. The frame is not asserted to
cover the full underlying real four-dimensional complex tangent.

![Ratio circles, centered log ratios, metrics, and the Peirce boost](apollonius-aitchison-peirce-20261215/apollonius-aitchison-peirce.svg)

The figure uses the squared-distance convention so its radial coordinate
is binary rapidity. The plotting script is included beside the SVG; it
illustrates the formulas and is not proof evidence.

## Metric distinctions and the para double

In binary rapidity coordinates the Aitchison metric is 2 d eta^2, whereas
the categorical Fisher metric is sech(eta)^2 d eta^2. In general dimension,
Aitchison uses the Euclidean norm of centered log-ratio differences; Hilbert
projective geometry uses their maximum minus minimum. These norms are
proportional in the binary case, not in general.

On the centered log-ratio hyperplane, the quadratic potential gives the
Aitchison metric and the log-sum-exp potential gives the Fisher Hessian.
The existing LegendreGraphGeometry supplies the exact neutral-double graph
formula: the neutral pairing pulls back to twice the symmetric Hessian and
the alternating form pulls back to zero. This statement does not identify
the positive Fisher/Aitchison metric with the ambient neutral trace form.

The historical ParaKahler/ApolloniusCylinder source defines both its metric
and its named paraComplexStructure as diag(1,-1). Those two matrices are
isometric, not anti-isometric. Its theorem named parakahler_compatibility
proves the separate alternating matrix and its determinant; it does not
prove omega=g(K-, -). For the stated Lorentz metric and alternating form,
the compatible involution is the coordinate swap. Any new bridge must
prove that relation explicitly rather than import the historical prose as
a theorem.

## Broader mathematical interpretation

For a bounded Euclidean domain, the Apollonian cross-ratio expression is
the supremum over boundary pairs of the absolute change in log distance
ratio. With the unsquared binary observation C_ab(x), this yields
alpha_G(x,y)=sqrt(2) sup_ab d_A(C_ab(x),C_ab(y)). This is a derivation from
the primary definition; the infinite-boundary supremum, separation
hypotheses, and continuum geometry are not claimed as new Lean theorems.

The finite-anchor version is a maximum of binary log-ratio observations.
For three or more components, Hilbert distance is the variation norm of
the CLR difference whereas Aitchison distance is its Euclidean norm.
Only the binary case makes these two norms proportional. Apollonian
circle packings instead concern tangent circles and the Descartes
curvature quadratic form; no simplex identification is inferred from
that shared name.

## Review and validation

Independent mathematical review of all three candidates passed. The
additional frame/action compatibility theorem also passed a separate
read-only review. Native elaboration and the expanded six-owner axiom
audit are queued under the maintained shared compiler lock. Exact final
commands, source hashes, axiom inventory, and publication evidence will
be recorded after those checks finish. This paragraph does not certify
compiler acceptance while verification remains pending.

## Primary sources

- Peter A. Hasto, The Apollonian metric: uniformity and quasiconvexity,
  Annales Academiae Scientiarum Fennicae Mathematica 28 (2003), definition
  (1.1): https://www.acadsci.fi/mathematica/Vol28/hasto.pdf.
- Frank Nielsen and Ke Sun, Clustering in Hilbert simplex geometry,
  Appendix A, equations (30)-(31): https://arxiv.org/html/1704.00454v7.
- Vera Pawlowsky-Glahn and Juan Jose Egozcue, Geometric approach to
  statistical analysis on the simplex (2001):
  https://doi.org/10.1007/s004770100077.
- Ronald Graham, Jeffrey Lagarias, Colin Mallows, Allan Wilks, and
  Catherine Yan, Apollonian circle packings: geometry and group theory I,
  the Apollonian group (2005):
  https://mathweb.ucsd.edu/~ronspubs/05_03_apollonian.pdf.
