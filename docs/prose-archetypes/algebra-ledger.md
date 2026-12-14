# Algebraic archetypes and claim ledger

## Provenance and review scope

- Intake: `Pasted text(20261214-142851).txt`.
- SHA-256: `c464d7308e7438b3a5983b86defb20bed5394e3ce7d583eaaecbf0d5633e6034`.
- Reviewed intake ranges: lines 1–238 and 702–849.
- Current repository: `nickgou-nuke/info-geometry-lean`, main revision `73513a3e99bd421f234506da4eb17d75121ac39b`.
- Review role: algebra source analysis, candidate generation, and independent source review of two other candidates. No compiler or build was run by this reviewer.
- Candidate: `candidates/CliffordBivectorAction.lean`; its acceptance depends on the parent's serialized Lean checks and axiom audit.

The interpretation below identifies recurring mathematical structures in the submitted text. It does not claim access to hidden psychological or model reasoning.

## 1. Canonical archetypes in the prose

| Prose motif | Canonical mathematical structure | Extra data or obligation |
|---|---|---|
| A primordial alphabet generates a world | Generators, tensor algebra, relations, quotient, universal property | Name the scalar ring, module, quadratic form, and target algebra. |
| Distinction between even and odd | A `ZMod 2` grading and compatibility of multiplication with it | A declared parity label does not itself prove grading closure. |
| Pairing fermionic directions produces bosonic transformations | Bivectors and the associative commutator; a Lie subalgebra after span closure | The carrier remains a Clifford algebra, with its precise quadratic form. |
| Internal phase, rotation, and doubling | An element or operator whose square is `-1`, and its real two-dimensional invariant plane | Such an element is usually noncentral; it is not automatically a scalar extension by `ℂ`. |
| Symmetry closes without contradiction | Representation identities, equivariant bilinear maps, graded Jacobi | A super-Poincaré extension requires a symmetric equivariant spinor pairing and translations as additional structure. |
| Periodic recurrence of algebraic types | Matrix stabilization and eightfold real Clifford periodicity | Isomorphism type includes matrix size; periodicity is not literal equality of algebras. |
| Reality and conjugation | Real scalar field, involution, Hilbert adjoint, or real/antilinear structure | These are distinct operations. Their relationships must be specified. |
| Failure of associativity | An associator and a quantified defect of a proposed representation | A nonassociative algebra may act linearly, but its left action is not generally multiplicative. |
| A higher sphere fibers over another | A genuine topological fibration and its cohomological constraints | Dimensional pattern matching cannot construct a Hopf fibration. |

## 2. Dependency order that the mathematics supports

1. Choose a real module `V` and a quadratic form `Q`.
2. Form the native Clifford quotient `CliffordAlgebra Q` and use its canonical linear map `ι`.
3. Use the universal square relation to derive the polarized anticommutator.
4. Derive the action of a vector product, then a normalized bivector, by commutators on `ι(V)`.
5. Derive the four-term bivector bracket and extend closure to their full linear span.
6. Package that closed span as a native `LieSubalgebra`; its Jacobi identity comes from the associative commutator.
7. Independently choose a spinor representation and a symmetric equivariant pairing into a translation module if a supertranslation extension is wanted.
8. Add analytic, topological, or physical structures only through further constructions and compatibility theorems.

The supplied eight-generator relation is already a choice of positive quadratic form. A Lorentzian signature is additional data, not a consequence of that positive relation alone.

## 3. Complete claim ledger for the reviewed ranges

The statuses distinguish mathematical correctness from fresh kernel validation. `Existing owner` means source-backed availability, not a claim that this reviewer ran the owner. `External theorem` means literature evidence. `Candidate` means the new source is awaiting the parent's validation.

| ID | Intake lines | Claim or implication | Disposition and exact correction |
|---|---:|---|---|
| A01 | 9–24 | Same generators, grading, and structural constants imply isomorphism. | Conditional. This is true after fixing bases/presentations and proving that no extra relations collapse the carrier, or after explicitly constructing mutually inverse structure-preserving maps. Merely satisfying some relations gives a representation/quotient map. |
| A02 | 15–24, 57–129 | Clifford generators alone derive the complete super-Poincaré algebra. | Open/model extension. The text itself introduces translations and supercharges abstractly. Their existence, representation, and pairing are additional data. |
| A03 | 35–38 | All eight Lorentzian generators are Hermitian, while the timelike generator squares to `-I`. | False for an ordinary nonzero positive Hilbert space. A symmetric operator squaring to `-id` forces every vector to vanish. An indefinite adjoint or a skew-adjoint timelike generator changes the setting. Parent candidate `MajoranaSignatureObstruction` captures this exactly over `ℝ`. |
| A04 | 37, 169, 761 | Signature `(-,+,+,+,+,+,+,+)` is called `Cl(1,7)` under the document's convention. | Inconsistent notation. Line 169 takes `p` to count positive squares. Under that convention the signature is `Cl(7,1)`. It is permissible to use the opposite convention, but it must be used consistently. |
| A05 | 44–50 | `J = +(i/4)[γ,γ]` satisfies the displayed Lorentz bracket. | Sign error. For three positive orthogonal generators, this definition gives `[J12,J23] = i J13`, while the displayed formula gives `-i J13`. The real normalized bivector candidate fixes the convention by its vector action. |
| A06 | 44–49 | The generators constructed with an external `i` are elements of the same real Clifford algebra. | Requires extra structure. Multiplication by a scalar complex `i` is not an operation of a real algebra without complexification or a specified internal action. An internal square-minus-one element is generally noncentral. |
| A07 | 57–80 | Sixteen real supercharges in eight-dimensional Lorentzian supersymmetry. | The count 16 is not itself an error: it is an admissible minimal real spinor dimension. The spinor reality condition and the representation of the full versus even Clifford algebra must be stated. A full real representation of `Cl(7,1) = M8(ℍ)` does not act on `ℝ16`; its irreducible real module has dimension 32. The even algebra can act on a 16-real-dimensional spinor module. |
| A08 | 76–82, 112–114 | The matrix `C` automatically makes `Γ C` symmetric and Lorentz equivariant. | Conditional. The symmetric pairing and its equivariance must be proved for the chosen spinor module and charge-conjugation form. They are precisely the missing mixed-Jacobi obligations. |
| A09 | 85–90, 115–123 | Commuting translations and trivial translation action make the all-odd Jacobi identity vanish. | Correct for the supertranslation extension. No independent Fierz identity is needed for this particular all-odd Jacobi check because odd-odd brackets land in the central translation part. This does not prove supersymmetry of a Lagrangian. |
| A10 | 99–125 | Listing generator closure and selected Jacobi cases proves the complete extension. | Conditional/incomplete in the prose. One needs bilinearity, homogeneous grading closure, representation laws, symmetry of the odd bracket, and equivariance. A stated closure relation is a definition, not an independent construction of its carrier. |
| A11 | 149–155 | Self-adjoint Majorana generators are identical to annihilation operators. | Terminological error. A Majorana mode is self-adjoint, while a nonzero canonical annihilation operator satisfies `a² = 0` and is not equal to its adjoint. Typically real Majorana combinations are built from creation/annihilation pairs. Entrywise realness and Hermiticity are also distinct. |
| A12 | 159–171 | Positive CAR relations construct `Cl(8,0)`. | Correct as a universal algebra construction. An arbitrary chosen family satisfying the relations yields the unique algebra map from that universal algebra. An isomorphism onto a represented algebra needs faithfulness or a separate simplicity argument. Native Mathlib owns the universal construction. |
| A13 | 173–183 | The universal eight-generator Clifford algebra has 256 ordered-monomial basis elements and a parity grading. | Correct for the universal algebra over `ℝ`. Native exterior/Clifford infrastructure and the existing `SuperGrassmannianClifford` owner provide the relevant module and grading interfaces. The quoted dimension does not automatically certify an arbitrary representation. |
| A14 | 185–187, 706–710 | Exactly three real associative division algebras exist. | Correct only with finite dimensionality (and the standard unital algebra assumptions). This is Frobenius's classification, not a definition. |
| A15 | 189–196 | A positive orthogonal generator product squares to `-I`. | Existing owner: `CliffordGA.clifford_product_sq_eq_neg_one_of_orthonormal`. The general signed-plane version is also present. |
| A16 | 189–196 | Tested strengthening: the internal unit acts as an external central scalar on the entire algebra. | The source constructs the internal unit correctly; this stronger centrality interpretation is false in general. It supplies a real complex structure on a representation, but generally fails centrality. Candidate `orthonormal_phase_not_commute` produces the explicit witness `[ιuιv,ιu] = -2ιv`. |
| A17 | 198–218 | Every real Clifford algebra is one matrix algebra over `ℝ`, `ℂ`, or `ℍ`. | Incomplete: some residues give a direct sum of two equal matrix algebras. The matrix algebra size also matters. |
| A18 | 204–213 | The first positive-square Clifford table is correct. | False for n=5,6,7. Correct values are `M2(ℍ) ⊕ M2(ℍ)`, `M4(ℍ)`, and `M8(ℂ)`. The n=8 value `M16(ℝ)` is correct. |
| A19 | 215–217 | `Cl(n+2,0) = Cl(n,0) ⊗ M2(ℝ)` with an ordinary tensor product. | False. For instance the proposed n=2 equality would identify `M2(ℍ)` with `M4(ℝ)`. The ordinary recurrence changes signature: `Cl(n+2,0) ≅ Cl(0,n) ⊗ M2(ℝ)`. A separate graded tensor formula is valid. |
| A20 | 217, 716–720 | Eight-step matrix stabilization by `M16(ℝ)`. | Correct external theorem. Existing `BottPeriodicityReconciliation.lean` does not prove this classification: its source explicitly proves only the concrete `Cl(1,1)` relations/spanning in `M2(ℝ)`. |
| A21 | 220–222 | `Cl(8,0) ≅ M16(ℝ)`. | Correct external algebraic classification statement. It does not establish a physical universe or an operator-algebra completion. |
| A22 | 224–235 | Complexifying this finite algebra gives all physical observables/processes. | The algebraic complexification is valid; the physical universality is a model assumption. A C*-algebra definition also requires its full algebra/involution/norm compatibility. The real algebra can be studied without complexifying. |
| A23 | 721 | Reducing only total dimensions 0–7 suffices for all signatures without any further reductions. | Incomplete. One also uses mixed-signature recurrences such as `Cl(p+1,q+1) ≅ Cl(p,q) ⊗ M2(ℝ)`, and must retain the residue type and total dimension. |
| A24 | 723–733 | The repeated positive-square table is correct. | False again for n=5,6,7, now with different wrong dimensions at n=5 and n=6. This is a genuine duplicate inconsistency, not a new independent result. |
| A25 | 735–745 | The negative-square table from n=0 through n=8. | Correct under the positive-count-first convention used there. |
| A26 | 747–759 | Isomorphism type depends only on `p-q mod 8`, with the displayed sizes. | False as stated. The residue determines the division-algebra/direct-sum type; `p+q` determines size. Rows 2–7 have wrong matrix exponents. The corrected table is below. |
| A27 | 761 | `Cl(3,1) ≅ M2(ℝ)`. | False by dimension already: dimensions are 16 and 4. Correctly `Cl(3,1) ≅ M4(ℝ)`. |
| A28 | 765–768 | Every complexified Clifford algebra is a single matrix algebra `M(2^(n/2),ℂ)`. | Correct for even n only. For n=2m+1 it is `M(2^m,ℂ) ⊕ M(2^m,ℂ)`. The displayed four-dimensional example is correct after fixing the preceding real classification. |
| A29 | 772–782 | Clifford classification enumerates all possible universes and fixes their physics. | Interpretation/model claim. Classification of an algebra does not classify spacetime manifolds, dynamics, quantum states, or physical universes. |
| A30 | 778 | A residue-only criterion establishes Majorana spinors by choosing real or imaginary gamma matrices. | Oversimplified. One must distinguish a representation of the full Clifford algebra from its even part/spin group, its real/complex/quaternionic commutant, chirality, and the chosen reality structure. |
| A31 | 792–795 | Octonions are alternative, nonassociative, and the final Cayley–Dickson algebra. | Alternative and nonassociative are correct; any two elements generate an associative subalgebra. They are the last *normed division* algebra in this sequence, not the last Cayley–Dickson algebra. Doubling continues and loses norm multiplicativity/division. |
| A32 | 799–804 | `Cl(0,7)` contains the octonions as an algebra subalgebra under its associative product. | False. An injective multiplicative map into any associative algebra would force associativity in the source. Octonionic left multiplication is a linear action whose compositions generate Clifford operators, not a multiplicative embedding of the octonion product. |
| A33 | 808–810 | Octonions cannot be represented by real matrices in any sense. | Too strong. Their left multiplication is faithfully represented by real linear maps/matrices as a vector-space map. What fails is preservation of the octonion product under ordinary associative matrix composition. Existing `ZornLeftCAR` proves this distinction concretely for split octonions. |
| A34 | 814–815 | Nonassociativity automatically violates CPT. | Not established. A usual CPT theorem's assumptions must be checked. Failure to apply that theorem is not a proof of CPT violation, and nonassociative coordinates can coexist with an associative operator algebra. |
| A35 | 819–824 | The complex, quaternionic, and octonionic Hopf fibrations. | Correct external topology: fibers S1, S3, S7 over bases S2, S4, S8 respectively. This needs genuine bundle/fibration constructions, not only algebraic identities. |
| A36 | 826–834 | There is a Serre fibration `S15 → S31 → S16` generalizing Hopf via sedenions. | False. It would produce a Hopf invariant one map in dimension n=16, excluded by Adams's theorem. Sedenions also have zero divisors and lack a multiplicative norm, so the division-algebra Hopf construction does not continue. |
| A37 | 836–847 | Real structures and CPT guarantee a decomposition of that sedenion fibration. | No such fibration is available to decompose. Reality structures alone do not supply a topological fibration or guarantee a physical theorem. Retain the motif as a proposed compatibility problem, with the false existence premise removed. |

## 4. Correct Clifford tables

Convention: `p` positive squares, `q` negative squares; `n = p + q`.

| n | `Cl(n,0)` | `Cl(0,n)` |
|---:|---|---|
| 0 | ℝ | ℝ |
| 1 | ℝ ⊕ ℝ | ℂ |
| 2 | M2(ℝ) | ℍ |
| 3 | M2(ℂ) | ℍ ⊕ ℍ |
| 4 | M2(ℍ) | M2(ℍ) |
| 5 | M2(ℍ) ⊕ M2(ℍ) | M4(ℂ) |
| 6 | M4(ℍ) | M8(ℝ) |
| 7 | M8(ℂ) | M8(ℝ) ⊕ M8(ℝ) |
| 8 | M16(ℝ) | M16(ℝ) |

| `p-q mod 8` | Real algebra type |
|---:|---|
| 0, 2 | `M(2^(n/2), ℝ)` |
| 1 | `M(2^((n-1)/2), ℝ) ⊕ M(2^((n-1)/2), ℝ)` |
| 3, 7 | `M(2^((n-1)/2), ℂ)` |
| 4, 6 | `M(2^((n-2)/2), ℍ)` |
| 5 | `M(2^((n-3)/2), ℍ) ⊕ M(2^((n-3)/2), ℍ)` |

These are external reference results. The proposed candidate does not formalize this classification.

## 5. Exact new theorem contract

Let `c = CliffordAlgebra.ι Q` and `P_Q(u,v) = Q(u+v)-Q(u)-Q(v)`.

Over any commutative ring:

\[
[c(u)c(v),c(w)] = P_Q(v,w)c(u)-P_Q(u,w)c(v).
\]

Over the reals define

\[
T(u,v)=\tfrac14[c(u),c(v)],\qquad B_Q=\tfrac12P_Q.
\]

Then

\[
[T(u,v),c(w)] = B_Q(v,w)c(u)-B_Q(u,w)c(v),
\]

and

\[
[T(u,v),T(w,z)]
=B_Q(v,w)T(u,z)-B_Q(u,w)T(v,z)
-B_Q(v,z)T(u,w)+B_Q(u,z)T(v,w).
\]

The source states the last two terms equivalently as
`+ B_Q(v,z) T(w,u) - B_Q(u,z) T(w,v)` and proves `T(v,u)=-T(u,v)`.

The linear span of all `T(u,v)` is therefore closed under commutators; this is constructed as a native `LieSubalgebra ℝ (CliffordAlgebra Q)`. No nondegeneracy is needed for these identities or for closure. Identification with the full orthogonal Lie algebra is a separate theorem and is not claimed.

For `Q u = Q v = 1`, `P_Q(u,v)=0`, the candidate also proves

\[
[c(u)c(v),c(u)]=-2c(v)\ne0.
\]

This gives a direct boundary on treating an internal Clifford phase as a central scalar imaginary unit.

## 6. Existing owners and source-backed reuse

| Owner | Declarations inspected | Actual scope |
|---|---|---|
| Mathlib `LinearAlgebra/CliffordAlgebra/Basic.lean` | `ι_sq_scalar`, `ι_mul_ι_add_swap`, `ι_mul_ι_comm`, `lift`, `ι_mul_ι_mul_ι` | Native universal algebra, polarized relation, representation lift, sandwich identity. |
| Mathlib `LinearAlgebra/CliffordAlgebra/Contraction.lean` | `equivExterior`, nontriviality instance | Native real Clifford nontriviality used for the phase witness. |
| `Algebra/CliffordGA.lean` | `clifford_product_sq_eq_neg_one_of_orthonormal`, `clifford_product_sq_eq_neg_quadratic_product_of_orthogonal`, quarter-turn identities, `simpleRotor`, `expRotor_add`, `expRotor_orthonormal_plane_rotation` | Signed plane squares and finite real rotor laws. Current main is larger than the earlier local snapshot; additions were inspected. |
| `Algebra/KinematicLieAlgebra.lean` | `clifford_bivector_bracket_identity`, `kinematicBivector_bracket_identity` | Three pairwise-orthogonal coordinate generators; the file explicitly disclaims full bivector-span closure. |
| `Algebra/ZornLeftCAR.lean` | `leftMultiplication_injective`, `leftMultiplication_square`, `leftMultiplication_not_multiplicative`, `cliffordRepresentation` | Split-octonionic elements act linearly; associative operator composition supplies a genuine Clifford representation, but does not preserve the underlying nonassociative product. |
| `Algebra/ZornLeftMajorana.lean` | `leftMajoranaPlus_square`, `leftMajoranaMinus_square`, mixed anticommutator, mode products | Real split-Clifford operator identities on the Zorn module. |
| `Algebra/SuperGrassmannianClifford.lean` | `cliffordExteriorEquiv`, `superGrade_isCompl`, `geometricProduct_preserves_superGrade` | Native exterior/Clifford relation and parity transport. |
| `BottPeriodicityReconciliation.lean` | `cl11_generator_relations`, `cl11_basis_spans_M2`, `bott_trifactor_capstone` | A concrete Cl(1,1) matrix model and spanning, not full eightfold classification. |
| `Algebra/SuperLieRing.lean` | Typeclass and `exists_decomposition` | Existing even/odd and Jacobi interface. Its fields do not explicitly include bracket grading closure or left real linearity; do not treat its name as an automatic complete super-Poincaré construction. |

The source searches were bounded lexical/owner/import-consumer searches. No running graph service or complete graph freshness was assumed. The root is responsible for current compilation evidence.

## 7. Exact additional data for super-Poincaré

A useful next contract is a Lie algebra `g` acting on vector spaces `V` and `S`, together with a bilinear map

\[
\beta:S\times S\to V
\]

such that

\[
\beta(s,t)=\beta(t,s),\qquad
\rho_V(X)\beta(s,t)
=\beta(\rho_S(X)s,t)+\beta(s,\rho_S(X)t).
\]

The supertranslation bracket on `V ⊕ S` is

\[
[(v,s),(w,t)]=(\beta(s,t),0).
\]

Translations are central there, so all nested odd brackets vanish. The semidirect extension by `g` has its mixed Jacobi law precisely because of the displayed equivariance. Taking `g` to be a suitable spin/orthogonal Lie algebra, proving a suitable real spinor representation, and constructing the required nonzero pairing would produce the intended super-Poincaré instance. None of these should be hidden in a claim that Clifford relations alone force supersymmetry.

## 8. Independent reviews of sibling candidates

### MajoranaSignatureObstruction

Mathematical review passed. For a real symmetric everywhere-defined linear operator, the assumption `A(Ax)=-x` gives
`-⟪x,x⟫=⟪Ax,Ax⟫`; positivity forces `x=0`. The native API names and argument forms match the inspected Mathlib source. No compiler run was performed by this reviewer.

### KMSOrientationCounterexample

Mathematical review passed. With `ρ=diag(1/3,2/3)`, `X=E12`, and `Y=E21`, inverse conjugation sends `Y` to `(1/2)Y`. Thus the proposed reversed boundary left side is `1/6`, whereas `ωρ(YX)=2/3`. The correct owner orientation gives equality. The density is positive definite with trace one and an explicitly certified two-sided inverse.

One terminology correction was suggested to the parent: the raising/lowering matrices are non-self-adjoint matrix units, so call them operator probes rather than individual observables. KMS is tested on all algebra elements, so this correction does not change the result.

## 9. Primary references inspected

1. Jean Gallier, *Clifford Algebras, Clifford Groups, and a Generalization of the Quaternions: The Pin and Spin Groups*, §§1.2, 1.6–1.7. [Author-hosted PDF](https://www.cis.upenn.edu/~jean/clifford.pdf). Correct positive/negative tables appear on PDF page 35; complex parity is discussed on pages 36–37. Web retrieval reference available to parent: `turn114046238view0`.
2. Si Li, *Lectures on Geometry of Supersymmetry*, §5.2, pages 20–21. [Author-hosted PDF](https://sili-math.github.io/Supersymmetry.pdf). Explicitly takes a symmetric equivariant spinor pairing as data and forms a semidirect extension. The notes use the opposite Clifford square convention from this report; the spinor dimension count must be read accordingly. Retrieval: `turn114046238view1`.
3. J. F. Adams, *On the Non-Existence of Elements of Hopf Invariant One*, Annals of Mathematics 72 (1960), Theorem 1.1.1. [Original paper scan](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/adams1.pdf). Retrieval: `turn114046238view2`.
4. John C. Baez, *The Octonions*, Bulletin of the American Mathematical Society 39 (2002), §2.3. [Author-hosted section](https://math.ucr.edu/home/baez/octonions/node6.html). Explains the relation between octonions and associative Clifford operator representations. Retrieval: `turn114046238view3`.

When using these web references in the user-facing report, the root must open the relevant source itself. This review's external classifications and topological obstruction are not new Lean proofs.
