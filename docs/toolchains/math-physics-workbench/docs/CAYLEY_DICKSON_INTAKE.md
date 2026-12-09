# Cayley–Dickson and chiral-action intake: audit and next pilot

**8 December 2026 — source review, exact rational counterexamples, and pending
native theorem contract.** This case study exercises the workbench's distinction
between an uploaded proof candidate, its actual carrier, a source comparison,
and a compiler receipt. The small Peirce pilot remains the first build/port
milestone. This is a subsequent integration task.

## 1. Intake and source identity

Three supplied texts contain a bounded repository search, generated mathematical
analysis, and a 992-line Lean code block. The third text calls its two gaps
closed. That status is not supported by a compiler receipt. Its source-level
mathematics contains useful results, but the proposed operation differs from
the native owner and the code needs API repairs.

The first text reports a search at abbreviated revision `9f704dd529`. This audit
does not identify that local revision with published main. The independently
checked source baseline is `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Its claimed background build is historical intake, not an observation of a
currently running compiler.

The [intake ledger](../evidence/cd-intake-ledger.json) records the exact SHA-256
digests of the three uploaded files, the source commit/blob, claim status,
and pending acceptance checks. The uploaded originals retain their provenance;
this document records the auditable mathematics rather than the generated
reasoning transcript.

## 2. Three operations that must be distinguished

Write `x = (p,q)`, `y = (r,s)`, and `C(p,q) = (p*, -q)`. All formulas below
preserve multiplication order. The operator-valued comparisons use associative
star-rings; the scalar iteration has a separate nonassociative contract.

| Carrier/operation | Product |
| --- | --- |
| Native `AlbertStep F A γ` | `(p*r + γ • (star s*q), s*p + q*star r)` |
| Native `SplitQuaternion.OpCayleyDickson A`, operation `cdMul Ω` | `(p*r + Ω*(s*star q), star p*s + r*q)` |
| Uploaded `OpCD A Ω`, sandwich operation | `(p*r + star s*Ω*q, s*p + q*star r)` |

The native qualified owner is
`InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion`, with
`OpCayleyDickson`, `cdMul`, `cdConj`, `cdEmbed`, `cdGenE`, and `cdGaloisZ2`.
`AlbertStep` belongs to the enclosing `AlbertCayleyDickson` namespace.

Source: [AlbertCayleyDickson.lean at the recorded commit](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/Canonical/AlbertCayleyDickson.lean),
Git blob `1ee205ae4ddb2963c1163b2668939c3223f8ddee`.

Plain coordinate identification already fails at the crossing relation:

\[
N_\Omega((p,0),\ell)=(0,p^*),\qquad
S_\Omega((p,0),\ell)=(0,p),\qquad \ell=(0,1).
\]

Here `N` denotes the native operator product and `S` the sandwich proposal.
Over real or rational matrices with transpose involution, `p = E12` separates
these expressions. This is a change of convention, not a renaming.

### The exact convention bridge has a condition

For `T(p,q) = (p,q*)`, direct expansion gives

\[
N_\Omega(Tx,Ty)-T(S_\Omega(x,y))
   =\bigl([\Omega,s^*]q,0\bigr).
\]

Consequently, a central twist supplies this bridge. Self-adjointness alone
does not: with `Ω = diag(1,-1)`, `q = I`, and `s = E12`, the base defect is
`-2 E21`. The ledger records this as a counterexample to unconditional transport.
The coordinate map is additive and respects the involution; its scalar-linearity
must be stated for the chosen scalar action rather than assumed over an arbitrary
complex scalar structure.

The sandwich congruence lift also cannot be copied directly onto native `cdMul`.
For `Ω = I`, `u = [[0,1],[1,0]]`, `x = (E11,0)`, and `y = ℓ`, the map
`L(p,q) = (p,u*q)` satisfies `star u * Ω * u = Ω`. Its native product-minus-map defect is
`(0,E12-E21)`. The corresponding sandwich defect is zero on this input.

## 3. What the congruence lift establishes

For the **sandwich** operation, a star-preserving ring homomorphism `φ` and an
element `u` satisfying

\[
u^*\Omega_Bu=\varphi(\Omega_A)
\]

give the component map

\[
\Lambda_{\varphi,u}(p,q)=(\varphi(p),u\varphi(q)).
\]

Expansion verifies multiplicativity and involution compatibility. If `φ` is an
equivalence and `u` a unit, the map is bijective. Composition has lateral factor
`u₁ * φ₁(u₂)`. These are algebraically reviewed candidate statements; the uploaded
Lean implementation has not been compiled. They concern the sandwich operation
until a convention transport theorem supplies another carrier.

For the **existing native owner**, the smaller starting contract is componentwise
covariance. Given `φ : A →+* B` with a separate star-preservation proof, define
`Fφ(p,q) = (φ p, φ q)` and require

\[
F_\varphi(N_\Omega(x,y))
 =N_{\varphi(\Omega)}(F_\varphi x,F_\varphi y),\qquad
F_\varphi(Cx)=C(F_\varphi x).
\]

This explicitly transports the parameter. It does not impose a new `StarRing`
instance on a native operation whose conjugation may fail anti-multiplicativity.
An equivalence can then specialize this statement, and a fixed-parameter
automorphism additionally needs `φ Ω = Ω`.

The native conjugation defect is itself an appropriate adjacent theorem:

\[
C(N_\Omega(x,y))-N_\Omega(Cy,Cx)
  =\bigl(qs^*\Omega^*-\Omega qs^*,0\bigr).
\]

Its universal vanishing is equivalent to `Ω` being self-adjoint and central:
set `q = s = 1` for self-adjointness, then `s = 1` for centrality. This is an
explicit mathematical derivation and a pending native Lean target.

## 4. Congruence, similarity, and chiral automorphisms

The existing
[SL2CTwinWeylZornAction owner](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/OperatorAlgebra/SL2CTwinWeylZornAction.lean)
uses block **congruence**, `M ↦ D M D†`. Its `act_mul` expresses composition of
group actions. The uploaded `chiralBlockAct` uses **similarity**,
`M ↦ D M D⁻¹`. These agree when the relevant unitary condition identifies
`D†` with `D⁻¹`.

For `g = diag(2,1/2)`, `det(g) = 1`, yet `g I g† = diag(4,1/4)`. Thus an
unrestricted SL₂ congruence action does not preserve the multiplicative identity
and cannot be promoted directly to a unital algebra automorphism. This real
matrix example applies inside the complex matrix carrier as well.

For the proposed sandwich product and units `g,h ∈ Aˣ`, the chiral map

\[
T_{g,h}(p,q)=(gpg^{-1},hqg^{-1})
\]

is a valid sufficient automorphism candidate under `star g * g = 1` and
`star h * Ω * h = Ω`. Those conditions also exactly characterize preservation of
the specified block metric `diag(1,Ω)` by `diag(g,h)`.

They do **not** characterize every pair producing a raw chiral automorphism.
The central pair `g = h = 2I` over rational matrices acts identically, while
`star g * g = 4I`.
This counterexample does not refute either specialized `ell_sq_iff` statement
in the upload, because those statements fix `h = 1` or `g = 1`.
Likewise the product action need not be faithful: `T(-I,-I) = id`.

A later, stronger algebraic contract can use
`k = star g * g` central and `star h * Ω * h = k * Ω`; the isometry subgroup is `k = 1`.
It requires its own Lean proof. Sheet exchange also transports the metric:
`diag(1,Ω)` becomes `diag(Ω,1)`. A block identity alone does not establish that
the exchange preserves the same admissible subgroup or physical interpretation.

## 5. Matrix representations and recursive defects

For `ΨΩ(p,q) = [[p,q],[Ω*q*,p*]]`, the proposed `(0,1)` multiplicative defect
is correctly `[p,s]`. More generally, the sandwich associator has the exact
witness

\[
\operatorname{Assoc}((p,0),(r,0),\ell)=(0,[p,r]).
\]

Noncommuting `p,r` therefore obstruct an injective multiplicative map into any
associative semigroup. With a commutative base and self-adjoint twist, `ΨΩ`
instead gives an embedding into its **constrained image** in `M₂(A)`.
It is not generally onto all matrices: over `ℚ` with trivial star, its two
diagonal entries coincide. Its involution corresponds to the displayed
two-by-two adjugate operation, not automatically conjugate transpose.
The separate left-column map records action equivariance; it is not an algebra
embedding or an inverse to `ΨΩ`.

The integer-scalar tower has meaningful algebraic witnesses. The reviewed
identities transport an involution defect to a commutator, a commutator to an
associator, and a suitable associator to the lateral coordinate of a
left-alternativity defect. The four existential statements remain plausible
even at `γ = 0`, under `(2 : A) ≠ 0`. They do not prove that each defect first
appears at that level for an arbitrary starting algebra, nor a division-algebra,
norm-positivity, causal-order, or physical-dynamics theorem.

For a nonassociative base, the sandwich conjugation calculation also needs the
relevant middle-nucleus associativity condition on the twist. Scalar integers
are sufficient; self-adjointness alone is insufficient in general.

## 6. Source-level Lean API repairs

These are source-inspection findings, not compiler diagnostics:

| Uploaded construction | Required repair |
| --- | --- |
| `A →⋆+* B` in `liftHom` and the scalar embedding | The inspected imported APIs provide `→⋆ₙ+*` and `≃⋆+*`, not this unital notation. Use a ring hom plus star preservation, or a nonunital star hom plus a preservation-of-one theorem. |
| `StarRingEquiv.coe_toRingEquiv` rewrite | It is absent from the inspected pinned `StarRingHom` API; use the actual coercion interface. |
| `CDTower.instStarRing` | The upload defines its helper under `CDTower.instNonAssocRing.instStarRing`; repair the names and recursive instance elaboration. |
| `OpCD` `StarRing` instance | Supply the direct `star_add` field required by the inspected class, then check the complete structure. |

`StarRingEquiv` can describe nonassociative carriers; nonassociativity alone
does not invalidate that choice. The issues are the actual available API,
the supplied fields, and the mathematical operation being represented.

Pinned references: native
[StarRingHom](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Star/StarRingHom.lean)
and [Star.Basic](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Star/Basic.lean);
target 4.36
[StarRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/StarRingHom.lean)
and [Star.Basic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Basic.lean).

## 7. Concrete native-owner task and acceptance

The bounded source review found adjacent derivation lifts and matrix/doubling
infrastructure. It did not establish repository-wide absence of equivalent
automorphism theorems. Recheck the exact destination and current open changes
before introducing a declaration.

In particular, reuse these existing results where their contracts match:

- [The fixed sign-flip automorphism](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/Canonical/AlbertCayleyDickson.lean#L8324-L8356)
  acts on the native operator pair; it is not a lift of every base automorphism.
- [The supplied-derivation lift](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/Synthesis/SplitSedenionDerivationAnomaly.lean#L75-L142)
  uses a raw pair and scalar twist. A derivation and an automorphism are different contracts.
- [The real split-octonion/chiral bridge](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/Lie/SplitOctonionDaviauPeirce13Bridge.lean#L2900-L3258)
  already provides a finite real linear/Krein equivalence and specified operator
  transport. It is not the general operator-valued lift proposed here.

The search inspected 52,364 available Lean paths (27,132 unique blobs) under
`lean/`, `src/`, and `proofs/`, with 4,385 paths (4,323 blobs) unavailable locally.
Targeted immutable GitHub reads supplemented the principal missing owners.
These are source-search bounds, not build-coverage measurements. The ten
compared mathematical owner blobs were unchanged between the recorded main
commit and the preceding PR head `85e7d7a7f91673c614266cd95a2f92c3e73d4234`.

| Task | Reused owner | Acceptance condition |
| --- | --- | --- |
| Componentwise parameter covariance | Native `SplitQuaternion.OpCayleyDickson`, `cdMul`, `cdConj` | Prove product and involution compatibility with `φ Ω` on the existing carrier. |
| Fixed-twist specialization and composition | The preceding map and actual Mathlib morphism APIs | State the fixed-parameter hypothesis and prove identity/composition; keep units explicit. |
| Conjugation defect and its vanishing criterion | Native product and conjugation | Prove the exact defect and self-adjoint/central characterization. |
| Optional sandwich transport | A separately specified operation and `T(p,q)=(p,q*)` | Prove the exact defect first; restrict the transport to justified hypotheses. |
| Chiral interoperability | Existing congruence action and real doubled adjoint owners | Identify carrier, metric, involution, and whether the map is a group action, similarity, or algebra morphism. |
| Scalar iteration | Existing `AlbertStep` and tower infrastructure | Reuse compatible structure and compile each witness; retain the existential scope. |

For each promoted theorem, record the exact declaration, source root, source
commit, dependency lock, compiler command/result, strict transitive axiom
footprint, and independent semantic review. Run native checks through the
maintained lock-owning wrappers. Compile an actual consumer before asserting
4.36 compatibility. No native Lean owner, dependency pin, or build route is
changed by this audit addendum.

## 8. Reproduce the finite evidence

From the workbench directory:

```bash
python3 examples/check_cd_contracts.py
```

The dependency-free script uses exact rational arithmetic and checks six
specific examples, including explicit nonzero defects. Its deterministic JSON
matches [the recorded results](../evidence/cd-contract-counterexamples.json).
The code was independently source-reviewed. These calculations are useful
counterexamples and convention checks; they are not Lean compilation, an axiom
audit, or a proof of every general statement above.

The workbench should index this intake as `source_reviewed` with separate
`countermodel_found` and `open_debt` claim records. It must not turn the
attachment's “gaps closed” wording into a `kernel_verified` graph edge.
