# Concrete spinor and Cartan bridges: theorem contract

Base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Task date: 2026-12-07. Status: source integrated for draft review; final verification pending.

## Intake and intended outcome

The requested architectural synthesis prioritizes: (1) removal of native
evaluation from finite graded Jacobi; (2) a genuine three-index spin source;
(3) the exact grade-one Clifford metric; (4) Lorentzian soldering;
(5) noncentral supercharge translations; (6) current/connection transport;
(7) separation of overloaded charge and grading conventions; and (8) explicit
limits on analytic field-equation claims. The source engines to reuse are the
native graded-operator/Cartan and real Clifford/spinor owners. No interface
may be counted as inhabited merely because the desired conclusion is a field.

The existing user authorization to compile and publish upstream remains the
publication intent. Only the concrete reviewed result is eligible for that
step; a failed check must remain visible in its verification record.

## Exact mathematical contracts

### Finite graded Jacobi

Keep `ChiralBasisElement`, `ZornCell ℤ`, `nativeChiralSuperBracket`,
`gradedJacobiator`, and the existing universal theorem statement unchanged.
Replace its proof by kernel-checked reduction on the same finite carrier.
Do not infer Jacobi for the raw nonassociative Zorn commutator.

### Grade-one metric

For a real quadratic form `Q` and a real linear functional
`ω : CliffordAlgebra Q →ₗ[ℝ] ℝ`, construct the bundled bilinear form

`g(v,w) = (ω(ι(v)ι(w)) + ω(ι(w)ι(v))) / 2`

and prove `g = ω(1) • QuadraticMap.associated Q` using Mathlib's native
Clifford relation. The equivalence `g.Nondegenerate ↔ ω(1) ≠ 0` requires
both `Nontrivial V` and nondegeneracy of the associated base form.

Specialize to the existing native `Q55`, its ten-dimensional vector carrier,
and the existing real 32-spinor trace readout. Discharge base nondegeneracy
using the actual positive and negative basis coordinates. Identify `ω(1)`
with the signed Krein norm. A nonzero spinor may have zero signed norm.
No four-dimensional identification, positivity, or nondegeneracy of the
full operator-algebra form follows. A variable conformal factor on a
manifold can itself produce curvature; this algebraic theorem does not
restrict curvature to higher-grade operators.

### Spin current

Construct the actual real tensor
`S(Phi)[a,b,c] = ∑ d, epsilon[a,b,c,d] * axialCurrentSigma(Phi)[d]`.
Prove all-slot antisymmetry, repeated-slot vanishing, a nonzero witness,
and first-index sensitivity. Prove covariance for the existing actual
`SL₂(ℂ)` spinor and Lorentz representations, with three lower-index
pullbacks. For general complex two-by-two matrices retain the exact
determinant multiplier. Reuse the native triple-gamma reduction.

On the existing complex Dirac carrier, preserve the public source packet
signature while replacing the first-index-erasing formula. The raw
alternating gamma triple is Dirac anti-adjoint, so its real expectation is
zero. The source must state its phase and index-lowering convention.
Do not identify distinct gamma representations through a coordinate map
alone; an intertwining identity must be proved first.

### Soldering and supercharges

Prove the actual dimension boundary: the full odd block space of
`M₄(ℂ)` under the standard two-plus-two chiral split has real dimension
16, while the paired Pauli vector range has real dimension 4. Thus the
existing `SolderingOneForm` requiring equivalence with the entire odd
space cannot be instantiated by that vector map. Construct the exact
equivalence onto the vector range instead. Full Peirce isotropy is also
larger than the subgroup preserving that range.

The focused `LorentzianVectorSolderingEquivariance` extension constructs
the actual unit representation `D_g=diag(g,(g⁻¹)†)` and proves
`D_g W(v) D_g⁻¹ = W(lorentzDilationMat(g) v)` on the existing vector range.
The lower block is derived by adjugation, valid also for null vectors.
This provides `SL₂(ℂ)` equivariance and range invariance without changing
the whole-odd-sector interface or claiming an injective derivation lane.
The existing inverse-conjugation convention is retained explicitly in
its `frameTransport (D_g⁻¹)` theorem.

Do not assert that a single chiral rank-one bilinear surjects onto all
translations. Distinguish even conformal weight from superparity in
`SuperchargeSquareRoot`; an obstruction requiring their identification
must keep that hypothesis. Do not count an assumed anticommutator or
an unrelated split-signature model as the requested Lorentzian witness.

### Current and connection

Use the native Hestenes current and actual rotor/Cartan owners. Keep the
derivative of the reference vector unless it is proved constant. A real
linear derivation annihilates scalar `ρ : ℝ`; a variable density requires
a coefficient/field carrier on which the derivative acts. Prefer a
division-free exact product law; divide only with an explicit nonzero or
unit hypothesis. Nonzero singular spinors with null current are excluded
from a regular positive-density unit-rotor chart, not from the native
current theorem. Do not obtain polar reconstruction from unconstrained
packet fields.

## Owners, provenance, and consumers

- Existing owners: `Canonical/ThreeColorChiralLieSuperalgebra`,
  `Physics/EmergentSpacetimeBilinear`, `Canonical/TorsionSpinorGammaBridge`.
- Reused engines: native Mathlib Clifford algebra, `Cl55`,
  `LochakRodichevFierzKrein`, `DaviauBertrandSpinorLorentzLift`,
  `HestenesCurrentAlgebra`, `HestenesCurrentGeometry`,
  `CartanHestenesRotorSpinConnectionMaurerCartanSynthesis`.
- Direct consumer checks: `Canonical/ChiralPauliOperators`,
  `Canonical/WheelerItFromBit`, and the existing spinor torsion theorem.
- Both tracked Lean lanes must have matching source changes where the
  owners are duplicated. Each lane's compilation status must be stated
  separately; matching text is not an independent build.

## Validation and roles

Candidate authors work in separate directories and do not accept their
own payloads. Parent integration follows source review. An independent
mathematical reviewer checks hypotheses, signatures, representations,
and nonvacuity; a separate acceptance pass checks the exact final diff
and actual validation evidence.

Use the maintained repository build lock for every compiler invocation.
Do not change toolchain/dependency pins, erase caches, invent dependency
stubs, add axioms, admit proofs, or substitute weaker carriers. Inspect
axiom dependencies of the new central theorems after compilation.

Initial canonical build observation: the maintained locked build stops
before elaboration because `external_refs/Stacks` is absent. A narrow
exact-source check may reuse independently verified pinned dependency
checkouts through a separate Lake project and the maintained locked Lean
API. It must not be reported as a successful canonical full build.

Field-equation existence, an inhabited four-dimensional full-odd soldering
interface, and a Lorentzian noncentral supercharge square-root witness
remain open unless constructed and verified in this change.

## Integration amendments

Measured compile times exposed four broad `import Mathlib` dependencies.
Their imports are narrowed without changing their theorem statements or
proof bodies: `FiveGradedInformationLedger`, `Cl55WittPinAlgebraLemmas`,
`Cl55DyadicMoritaBridge`, and the already edited Physics readout owner.
Affected dependency artifacts must be rebuilt before accepting consumers.

The native Hestenes current imported the finite Tomita synthesis through
`HestenesHermitianMatrixBridge`. Its source dependency graph contained
1187 repository modules. Source review found that `FiniteHestenesTomitaBridge`
uses no declaration of its broad `HestenesCircularCARTransport` import.
Replacing that import with its actual dependency `HestenesKreinMatrixBridge`
reduces the current algebra's local dependency graph to 15 modules. Every
declaration, proof body, namespace, and declaration owner is preserved. An
earlier core-split candidate was superseded by this smaller import-only repair.

The new transport construction is explicitly in `Polynomial Cl14`:
`F = U * C(diracCurrent ψ) * U⁻¹`, `J = map(ρ) * F`, and
`Ω = derivative(U) * U⁻¹`. Its exact claim is
`derivative(J) = map(derivative ρ) * F + Ω*J - J*Ω`.
Here `U` is an actual polynomial unit; no unit assumption is placed on
the density. A constant normalized native rotor recovers the existing
native current covariance. The witness `ρ=X, U=1, ψ=1` has nonzero
derivative `C(gamma 0)`. Generic polynomial units are not asserted to
preserve the vector grade; the scalar weight is not identified with a
derived spinor norm.

A focused follow-up, `HestenesNullRotationPolynomial`, supplies an actual
moving native Spin example. With `B=(gamma 0+gamma 3)*gamma 1`, it constructs
the polynomial unit `U=1+C(B)*X`, inverse `1-C(B)*X`, and exact connection
`U' U⁻¹=C(B)`. Every real specialization belongs to Mathlib's native
`spinGroup Q14`: `1+tB` is explicitly the product of two included vectors
with quadratic value `-1`, and the product lies in the even subalgebra.
The transported unit-spinor current has derivative with constant
coefficient `-2 • gamma 1 ≠ 0`. This is a nonzero connection contribution
independent of density variation. It remains a formal polynomial result,
with no general polar factorization or analytic field equation asserted.

## Subsequent null-current / Peirce request

For the existing native Hestenes currents `J` and `K`, retain
`v = scalarInvariant(ψ)^2 + pseudoscalarInvariant(ψ)^2` and the proved
identities `J*J=v•1`, `K*K=−v•1`, `J*K+K*J=0`. Define
`N±=(J±K)/2`. Prove their square-zero laws, sum/difference recovery,
anticommutator `v•1`, and commutator `K*J`. Under `v≠0`, construct
`P=v⁻¹•(N+*N−)` and establish its actual Peirce corner identities,
grading involution, and commutators with `J` and `K`. Keep the central
inner-derivation obstruction: `comm (v•1) X = 0` for every `X`.

This does not establish a differential field equation. In Lorentzian
signature, duality squares to minus one on two-forms, so the proposed
real formulas `(F∓I*F)/2` are not projections. An axial fermion current
is not automatically a magnetic Maxwell source. Separate or mixed
continuity laws require the actual differential field equations and
commutation/regularity assumptions; a quantum conservation claim also
requires its anomaly assumptions. A constitutive entropy-to-field map
remains an explicit additional construction.
