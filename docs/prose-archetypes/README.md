# From Majorana prose to mathematical archetypes

## Result and scope

This development translates the supplied prose into a source-linked mathematical
claim map, four focused Lean owners, and five proof-bearing entries in the
repository's existing `TypedArchetype` registry. The word *archetype* denotes a
reusable mathematical construction: a presentation, representation, invariant,
quotient, positive form, conjugation, or obstruction. It does not assert a unique
interpretation of the prose or a recovery of unconscious mental processes.

The implementation preserves the noncommutative Clifford and matrix products.
The normalized bivector results, metric comparison, and obstruction witnesses
use real carriers; the basic product commutator is generic over a commutative
ring.
Its conclusions concern algebraic structures and specified coordinate forms;
the source's proposed cosmology, physical clock, quantum gravity, Standard Model
content, and protected topological phases remain additional model obligations.

All five new owners passed native compilation and axiom inspection. Independent
acceptance, the standard eight-module Lake build with warnings treated as errors,
and the declaration export also passed. Exact scope and receipts are recorded in
`VALIDATION.md`; this does not certify every historical repository file.

The five new source files contain 47 explicitly declared theorems, including
reusable intermediate lemmas, and 16 definitions. Five of those definitions
populate the existing archetype registry. The 104 declarations counted by the
joint development axiom audit also include private and generated declarations;
that audit count is not a count of independent mathematical results. Generated
helper counts vary between the recorded compilations; the fresh metric audit
reports 59 declarations for the same 29 explicit source declarations. See
`VALIDATION.md` for the comparison. The machine ledger
contains 28 grouped source claims, with the finer claim decomposition in the
three accompanying ledgers.

## Frozen intake and current codebase

| Item | Value |
|---|---|
| Uploaded filename | `Pasted text(20261214-142851).txt` |
| Preserved source | `intake.txt` |
| SHA-256 | `c464d7308e7438b3a5983b86defb20bed5394e3ce7d583eaaecbf0d5633e6034` |
| Bytes / lines | 297,516 / 1,749 |
| Upstream base | `73513a3e99bd421f234506da4eb17d75121ac39b` |
| Lean | `leanprover/lean4:v4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

The first 299 lines of the repeated section, 1248–1546, exactly reproduce
702–1000; 1548–1748 exactly reproduce 1002–1202. Line 1547 changes a spelling,
and the final line omits a terminal marker. These repetitions are provenance,
not extra hypotheses or independent evidence. The unique ending at 1204–1247
is retained.

The local historical graph snapshot inspected during discovery names an April
2026 commit and Lean 4.28. It was not used as current proof evidence. Owner
source, the pinned environment, and fresh declaration audits determine the
scope of this development.

## Canonical mathematical vocabulary

| Motif in the prose | Mathematical archetype | Required data and proof boundary |
|---|---|---|
| Fundamental Majoranas generate a world | Universal algebra by generators and relations | A module and quadratic form give `CliffordAlgebra Q`; physical interpretation needs a representation and dynamics. |
| Two generators yield phase | An internal plane element and its action | A square of `-1` does not make an element a central scalar. |
| Bilinears generate symmetry | Commutator action and Lie closure | Derive action and span closure; an isomorphism with a named Lie algebra is a further theorem. |
| Signature emerges | A new represented quadratic relation | Specify the signs of squares, adjoint, and pairing; these are distinct structures. |
| A state describes a point | Positive cone and a normalized slice | Positivity and trace normalization are necessary; normalization discards positive scale. |
| One information metric governs everything | A selected bilinear form from a selected contrast | Bures, SLD Fisher, BKM, and Klein forms require their own definitions and normalizations. |
| Time arises from a state | State-dependent automorphisms or a chosen curve | Modular flow, a clock parameter, and metric path length are different constructions. |
| Transport produces curvature | Connection and its commutator defect | Specify calculus, bundle/module, and projected connection before identifying curvature. |
| Pairing produces bosons or translations | Grading plus a bilinear intertwiner | Odd-times-odd is even; physical statistics or supertranslations require extra structure. |
| Symmetry yields conservation | Equivariance and a chosen evolution/action | Noether conservation requires an action, equations of motion, and boundary hypotheses. |
| Boundary means protection | A gapped family, invariant, and boundary theorem | A state-space boundary alone does not establish a topological phase. |
| Gravity follows from stress | Independent field equation or variational action | A stress tensor does not select Einstein dynamics without a gravitational model. |

The organizing order is **data → construction → compatibility law → invariant
or obstruction → additional dynamics**. This is proof dependence, not a claim
about temporal causes in nature. Separate branches meet only when a map and its
compatibility laws are supplied.

For the implemented Clifford branch, the proof order is concrete:

```mermaid
flowchart TD
  R["Polarized Clifford relations"] --> P["Product commutator identity"]
  P --> A["Normalized vector action"]
  P --> N["Noncentral phase witness"]
  A --> B["Bivector bracket formula"]
  A --> Q["Proved action registry entry"]
  B --> C["Linear span closure"]
  C --> L["Native LieSubalgebra"]
  C --> E["Proved closure registry entry"]
```

Each displayed arrow follows a used theorem or a definition packaging the proved
result. The signature, metric, and modular-boundary results are separate
branches; no physical implication between them is introduced by placing them
in one registry.

## New mathematical results

### 1. Quadratic relations give a bivector action and Lie closure

Owner: `InfoGeometry.Algebra.CliffordBivectorAction`.

For native Clifford generators write `c(u)=CliffordAlgebra.ι Q u` and
`P(u,v)=QuadraticMap.polar Q u v`. The first theorem works over any commutative
ring and preserves the full associative noncommutative product:

\[
[c(u)c(v),c(w)]=P(v,w)c(u)-P(u,w)c(v).
\]

It follows directly by inserting the two polarized Clifford relations. Over
the reals, define

\[
T(u,v)=\tfrac14[c(u),c(v)],\qquad B=\tfrac12P.
\]

Then

\[
[T(u,v),c(w)]=B(v,w)c(u)-B(u,w)c(v).
\]

The action is skew for the polar form. Its commutator on another bivector is

\[
\begin{aligned}
[T(u,v),T(w,z)]={}&B(v,w)T(u,z)-B(u,w)T(v,z)\\
 &+B(v,z)T(w,u)-B(u,z)T(w,v).
\end{aligned}
\]

Native span induction in both arguments extends this generator identity to
arbitrary finite linear combinations. The result is a constructed
`LieSubalgebra ℝ (CliffordAlgebra Q)`, not a structure field that assumes
the desired closure. No orthogonality or nondegeneracy is required for closure.

The final obstruction theorem states that for a positive orthonormal pair,
the internal phase `c(u)c(v)` does not commute with `c(u)`. The older
`CliffordGA` owner already proves its square and quarter-turn laws. The new
result explains why an internal phase cannot silently replace a central scalar
imaginary unit in every algebraic expression.

This is not yet a spin-group construction, a Lie-algebra classification,
or a super-Poincaré extension. A supertranslation bracket additionally needs
a symmetric equivariant map `Sym² S → V` and the relevant graded identities.

### 2. A positive inner product constrains the adjoint convention

Owner: `InfoGeometry.Algebra.MajoranaSignatureObstruction`.

For a real linear operator `A` symmetric for a positive inner product,
`A²=-id` implies every vector is zero. Indeed,

\[
\langle Ax,Ax\rangle=\langle A^2x,x\rangle=-\langle x,x\rangle,
\]

and both squared norms are nonnegative. On a nontrivial space the relation
is impossible. The Lean statement uses `LinearMap.IsSymmetric`, so it does
not assume completeness or boundedness for an everywhere-defined linear map.

The source's assumption that every generator is Hermitian while a timelike
generator squares to `-I` is therefore inconsistent on the ordinary positive
carrier. Skew-adjoint generators and indefinite Krein adjoints are distinct
valid choices; they require their own specified structure. The theorem does
not assert anything about unspecified domains of unbounded operators.

### 3. Preserve the source's metric by identifying its actual formula

Owner: `InfoGeometry.Geometry.BlochBallMetricComparison`.

Let `d=1-‖r‖²>0`, with independent tangent vectors `u,v`. Define native
real bilinear forms

\[
g_B(r)(u,v)=\tfrac14\left(\langle u,v\rangle+
\frac{\langle r,u\rangle\langle r,v\rangle}{d}\right),
\]

\[
g_K(r)(u,v)=\frac{\langle u,v\rangle}{d}+
\frac{\langle r,u\rangle\langle r,v\rangle}{d^2}.
\]

The code constructs these as `LinearMap.BilinForm ℝ E`, proves symmetry and
strict positivity inside the unit ball, and establishes the bundled equality

\[
g_K=\frac4d\,g_B,\qquad G_{\text{source}}=\tfrac12g_K=\frac2d\,g_B.
\]

The source's formula is thus half the Klein coordinate form. It cannot be
repaired into the Bures coordinate form by choosing one constant convention:
the ratio is 2 at the center and 8/3 at radius 1/2. This discrepancy is also
proved with a concrete one-dimensional radial restriction. The comparison
theorems themselves retain arbitrary vectors and both tangent arguments.

In dimension three, the displayed `g_B` is the standard full-rank qubit Bures
coordinate formula with SLD Fisher equal to four times Bures. These
normalizations are given by equations (24) and (77) in
[Liu et al.](https://arxiv.org/pdf/1907.08037).
The algebraic proof generalizes to every real inner product space. It does **not** derive
that identification from matrix square roots, solve an SLD equation, construct
a smooth manifold, or prove geodesic completeness. Those are explicit next
bridges, not hidden assumptions in the implemented claims.

### 4. The modular boundary remembers orientation

Owner: `InfoGeometry.Modular.KMSOrientationCounterexample`.

The existing owner `InfoGeometry.NCG.KMS.kms_condition` proves, with certified
two-sided inverse data, the full-matrix identity

\[
\operatorname{Tr}\bigl(\rho X(\rho Y\rho^{-1})\bigr)
=\operatorname{Tr}(\rho YX).
\]

The new owner reuses it and supplies

\[
\rho=\begin{pmatrix}1/3&0\\0&2/3\end{pmatrix},\quad
\rho^{-1}=\begin{pmatrix}3&0\\0&3/2\end{pmatrix},\quad
X=E_{01},\quad Y=E_{10}.
\]

Positive definiteness, trace one, both inverse laws, and noncommutativity of
the probes are proved. Reversing only the conjugation yields

\[
\operatorname{Tr}\bigl(\rho X(\rho^{-1}Y\rho)\bigr)=1/6
\ne2/3=\operatorname{Tr}(\rho YX).
\]

For the convention `σ_z(Y)=ρ^{iz}Yρ^{-iz}`, the owner boundary uses `z=-i`.
An upper-strip formulation with the source's ordering must reverse the flow
parameter. This finite counterexample fixes orientation; it does not construct
complex powers, holomorphic strip continuation, or a Type III modular theorem.
The probes are non-self-adjoint matrix units, as allowed in an algebraic KMS
identity, rather than individually self-adjoint measurement observables.

## The existing archetype layer and the new registry

`Meta/ArchetypePipeline.lean` already owns `TypedArchetype Input status`.
For `.proved`, its evidence field has type `∀ x, claim x`. Promotion preserves
the original claim and needs an actual proof. The new
`Epistemology/MajoranaProseArchetypes.lean` registers:

| Entry | Exact evidence owner |
|---|---|
| `quadraticPresentationToVectorAction` | `bivector_commutator_vector` |
| `bivectorSpanToLieClosure` | `bivectorSpan_lie_mem` |
| `quantumHyperbolicMetricComparison` | `proseForm_apply_eq_conformal_bures` |
| `signatureAdjointBoundary` | `symmetric_square_ne_neg_one` |
| `densityToCyclicBoundary` | `correct_boundary`, using the existing `kms_condition` |

These registrations are an index of mathematics, not five additional physical
discoveries. A proved implication certifies its conclusion **under its stated
hypotheses**. Registry phase numbers are display metadata and do not certify
causal edges. Actual declaration dependencies are obtained from Lean terms.

The canonical module
`InfoGeometry.Epistemology.MajoranaProseDependencyAudit` exports direct constants
in declaration types and values
to `dependency-graph.json`, keeping those two kinds of reference separate. Edges
are stored as declaration → used constant; logical prerequisites are read in
the reverse direction. This is a constant-reference graph, not a complete
elaborator InfoTree, projection-aware dependency graph, or physical causal graph.

The recorded export has 79 declaration nodes and 8,702 direct references:
2,176 from types and 6,526 from values. Imported constants and excluded internal
helpers can occur as reference targets without being owner nodes. References
also include generated matcher sharing: a triple-tuple matcher introduced by
one registry entry can be reused by an unrelated entry. Such a reference
certifies compiled term reuse, not mathematical necessity or an implication
between physical theories. The displayed mathematical dependency diagram uses
the reviewed theorem contracts and their owner evidence.

The existing `ThermodynamicGeometryArchetypePoset` already keeps its unified
spacetime target open. This work preserves that boundary. It neither replaces
the repository's graph tooling nor turns graph proximity into an equivalence.

## Further source-grounded routes

The detailed ledgers record source ranges, exact owner names, corrections, and
remaining obligations. Particularly useful existing routes are:

- `ZornLeftCAR` and `ZornLeftMajorana`: octonionic elements act through
  associative endomorphisms; left multiplication need not preserve products.
- `PauliParavectorBridge`, `PauliHestenesSpinMomentum`, and
  `BlochBallUmegakiAndQuantumSpohn`: determinant, state normalization, and purity
  identities with their specified carriers and normalization conventions.
- `PolarFrameTraceDensity.normalizedDensity_scale` and the real
  `traceNormalizedGram_scale_invariant`: full-matrix normalization loses radial
  scale. This does not forbid richer encodings: the separate
  `DirectedMatrixGibbsEncoding.normalizedEncoding_injective` uses an identity
  anchor and proves injectivity for that different map.
- `NoncommutativeGibbsBKMHessianBridge`: a noncommuting Gibbs log-partition
  Hessian under explicit self-adjointness and positive-partition hypotheses.
- `KuboMoriBogoliubovMetric`: real logarithmic-mean and modular-strip
  correlation identities, distinct from the chosen Bures coordinate form.
- `MellinWaveletConformalMapping` and `LaplaceMellinScaleShapeTransform`:
  positive scale, logarithmic coordinates, and transform compatibility.
- `PeirceCompressionCurvature`: curvature as a noncommutative projection
  defect, distinct from a continuum Einstein equation.
- `StressEnergyTensor`: the symmetric Dirac bilinear readout; continuum
  variation, conservation, and gravitational dynamics require further data.

The appropriate next task is to select a specific missing map, such as a
realified Pauli-state pullback of the SLD metric, and prove its compatibility.
Simply renaming every metaphor as a theorem would lose the substantive
distinctions that this compilation makes explicit.

## Primary references for terminology and conventions

- Jean Gallier, [Clifford Algebras, Clifford Groups, and the Pin and Spin
  Groups](https://www.cis.upenn.edu/~jean/clifford.pdf).
- Si Li, [Lectures on Geometry of Supersymmetry](https://sili-math.github.io/Supersymmetry.pdf),
  especially the extra symmetric equivariant map in the super-Poincaré construction.
- John Baez, [The Octonions: Clifford Algebras](https://math.ucr.edu/home/baez/octonions/node6.html).
- Jing Liu et al., [Quantum Fisher information matrix and multiparameter
  estimation](https://arxiv.org/abs/1907.08037), including the qubit coordinate formula.
- Sommers and Życzkowski, [Bures volume of the set of mixed quantum
  states](https://arxiv.org/abs/quant-ph/0304041).

These sources support mathematical interpretation. The declared Lean types,
checked proof terms, and validation evidence determine formal verification.
