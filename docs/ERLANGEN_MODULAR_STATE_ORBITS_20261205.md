# Erlangen modular state orbits: source alignment and finite matrix bridge

This note aligns three operator-algebra / quantum-information sources with
the finite real-matrix owners in this checkout. It distinguishes literature
theorems from Lean results and records the additional hypotheses needed for a
finite tangent-orthogonality statement.

## Source results

### Andruchow–Varela: inner orbits and their bundle model

For a von Neumann algebra (M) and a faithful normal state \(\varphi\),
Andruchow–Varela identify the unitary orbit with
\(U(M)/U(M_\varphi)\), where
\[
M_\varphi=\{a\in M:\varphi(ab)=\varphi(ba)\text{ for every }b\in M\}
\]
is the state centralizer. With the norm quotient topology, the orbit map is a
principal fibre bundle. They also compare the usual and modular quotient
topologies and show that the two coincide exactly in the finite-index case
for the canonical centralizer expectation. Their estimate is
\[
\|\varphi\circ\operatorname{Ad}(u^*)-
  \varphi\circ\operatorname{Ad}(w^*)\|
\leq 2\|u-w\|_{E_\varphi}
\leq 2\|u-w\|.
\]
These are results about the **inner** unitary orbit. The larger
\(\operatorname{Aut}(M)\)-action gives an action groupoid on faithful normal
states; it should not be described as transitive without a separate orbit
classification. [Andruchow–Varela, *Homotopy of state orbits*](https://arxiv.org/abs/math/9911124)
and [paper text](https://iam.conicet.gov.ar/wp-content/uploads/sites/222/2025/04/287.pdf).

### Marrakchi–Vaes: centralizers vary across faithful states

For a type \(\mathrm{III}_1\) factor with separable predual, faithful normal
states with trivial centralizer form a dense \(G_\delta\) subset. Trivial
centralizer is the ergodicity condition for the modular flow; it is not a
property shared by every faithful normal state. The separability hypothesis
is part of the theorem. Their use of Connes' cocycle gives covariant
comparison of modular flows for two states, not a transitive orbit theorem.
[Marrakchi–Vaes, *Ergodic states on type III\(_1\) factors*](https://arxiv.org/html/2305.14217v3).

### Naudts: exponential arcs and the Kubo–Mori metric

Naudts works with faithful normal states on a sigma-finite von Neumann
algebra in standard form and a chosen divergence. In the Araki relative
entropy case, self-adjoint algebra elements generate exponential arcs; the
initial derivatives and the metric derived from the relative entropy yield
the Kubo–Mori metric, with dual e- and m-geometries. These statements require
that operator-algebraic state-space setup. They are not consequences of a
finite real matrix radial-mixing formula alone.
[Naudts, *Exponential arcs in manifolds of quantum states* (2023)](https://doi.org/10.3389/fphy.2023.1042257).

## Current Lean carriers and exact scope

The current checkout is the source of truth. The user-mentioned checkpoint
`9e6437e5d2f802138840620ed573553d719d9395` is not present in the local Git
object database at the time this note was prepared; the work below is added
against the checked-out tree, without rewriting existing history.

The finite real matrix owners currently establish:

* `RealMatrixGibbsOrbit.expectation_unitary_stabilizer_iff`: an orthogonal
  conjugation fixes the Gibbs expectation functional exactly when the
  conjugating matrix commutes with the constructed Gibbs density. This is a
  finite-dimensional stabilizer statement, not the general von Neumann
  quotient bundle theorem.
* `RealMatrixGibbsOrbit.entropy_unitary_conjugate` and
  `RealDensityRadialFlow.purity_unitary_conjugate`: finite real-matrix Gibbs
  entropy and trace-square purity are invariant under the stated orthogonal
  conjugations.
* `RealDensityRadialFlow.radialDirection_orthogonal_commutator`: the
  displacement \(\rho-I/n\) is orthogonal, in the specified real
  Hilbert–Schmidt pairing, to a skew-generator commutator at a symmetric
  state. This is not a theorem about an arbitrary exponential-arc tangent.
* `RealStateOrbitExponentialTangents.trace_pow_unitary_conjugate`: every
  finite trace power is invariant along the orthogonal conjugacy orbit.

The centered Jordan expression
\[
J_\rho(H)=\tfrac12\big((H-\operatorname{Tr}(\rho H)I)\rho+
                           \rho(H-\operatorname{Tr}(\rho H)I)\big)
\]
is formalized as a finite matrix expression in
`RealStateOrbitExponentialTangents.centeredJordanDirection`. The proved
orthogonality theorem assumes \([H,\rho]=0\). Without that condition the
unqualified trace pairing is false: the owner gives explicit real \(2\times2\)
matrices with trace pairing \(1/2\). In particular, the anticommutator
expression is not silently identified with the derivative of a noncommuting
Gibbs exponential arc; that derivative is governed by the ordered Duhamel
map already used in `RealMatrixGibbs`.

## Formalization boundary

The current finite owners do not formalize the general
\(\operatorname{Aut}(M)\ltimes\mathscr S_{nf}(M)\) groupoid or state-space
topology. The owner `OperatorialKillingAutomorphism` now proves the algebraic
transport identity
\[
x\in C(\omega\circ\alpha^{-1})
\iff
\alpha^{-1}(x)\in C(\omega),
\]
for a unital algebra equivalence and a linear functional, and proves that the
property “the algebraic centralizer consists exactly of scalar elements” is
invariant under this pullback action. The theorem
`no_pullbackAutFunctional_orbit_of_centralizer_scalar_mismatch` makes the
contrapositive explicit: scalar and non-scalar algebraic centralizers cannot
occur in the same inverse-pullback orbit. This supplies the elementary orbit
obstruction at the linear-functional level. It does not construct faithful
normal states or identify this algebraic carrier with a von Neumann modular
centralizer. The owners also do not formalize the
Andruchow–Varela conditional-expectation norm estimate or finite-index
topology criterion, the Marrakchi–Vaes dense-\(G_\delta\) theorem, or Naudts'
Araki-relative-entropy arc and Kubo–Mori metric. Those remain separate
operator-algebraic targets. No result here identifies finite real orthogonal
orbits with all faithful normal state orbits, or identifies a radial mixture
with an Araki exponential arc.

The correct synthesis is therefore two-layered: the cited papers provide
the general state-space architecture; the Lean owners currently provide
finite real matrix orbit invariants and a commutation-guarded tangent lemma.
The finite layer is compatible with that architecture but is not its proof.

### Exhaustive tracked-source boundary check

An all-tracked-Lean content search was run across the current checkout (58,648
tracked `.lean` files, including `src/`, `proofs/`, tests, tools, and tracked
external/archive material). It found relevant modular/type-III candidates, but
their carriers stop short of Theorem A:

* `OperatorAlgebra.ModularFlowConnesCocycle` uses Mathlib's
  `VonNeumannAlgebra H` and defines predicates for normalized faithful states
  and KMS strip states. `TomitaPolarAndKMSBoundary` is an existential
  specification whose KMS and cocycle properties are hypotheses in the
  specification; it is not a theorem constructing the Marrakchi--Vaes states.
* `Canonical.TypeIIIContinuousCoreReal.RealTypeIIIModularData` stores a
  `hTypeIII` proof field, and its module states that the crossed product is
  not constructed there. This is a conditional interface.
* `Canonical.ArakiWoodsModularSpectrum.FactorType` is an inductive label and
  `connesInvariant` is defined by cases on that label; its `rfl` result is not
  a classification theorem for actual von Neumann factors.
* `Canonical.BoundedKMSErgodicFixedPointBridge.Bridge` receives the ergodic
  mean, renormalization map, modular fixedness, and centralizer-like predicate
  as fields. It does not construct an ergodic state or establish a dense
  \(G_\delta\) theorem.
* `Modular.ComplexRelativeModularRN` proves substantial relative Tomita and
  Connes-cocycle facts for finite-dimensional complex matrix algebras. Its
  own boundary leaves unbounded affiliated operators on general
  infinite-dimensional von Neumann algebras open.

The new transport and orbit-obstruction theorems therefore add an exact
algebraic consequence without closing the paper's analytic/topological gap:
they apply to a unital algebra equivalence and linear functionals, while the
dense-\(G_\delta\) theorem requires a type-\(\mathrm{III}_1\) factor,
faithful normal states, and a separable predual.
