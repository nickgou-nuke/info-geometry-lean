# R2 Specification: Groupoids, Projection Lattices, Jordan Reconstruction, and Cartan Twins

Status: `[qms_document_draft]` (M1 pure-math archetype specification; Lean modules scheduled in Milestones M2–M3)  
Document ID: `SPEC-R2-GROUPOID-PROJECTIONS`  
QMS Governing SOP: `docs/ALCHEMICAL_QMS_SOP.md` (`QMS-SOP-ALC-001` v4.1)  
Baseline Commit: `7b9fd02f0956bf547112409fd73c5d30a04e8b64`  
Toolchain Fingerprint: `Lean v4.34.1`, `Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612`  
Literature Provenance Ledger: `docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md`  

---

## 1. Scope, Feature Mapping (`G1`, `G2`, `P1`, `G3a`, `G3b`), and QMS §3.5 Language Control

### 1.1 Purpose

This specification translates the operator-algebraic groupoid, projection-lattice, and Cartan-reconstruction literature into formal pure-mathematics archetypes and Lean 4 target contracts for **Requirement R2**. Its non-negotiable architectural invariant is **strict role separation**:

1. **`G1` — Unitary Star-Projection Action Groupoid ($U(M) \ltimes P(M)$)**: Orbits and stabilizers of star projections under unitary conjugation $p \mapsto u p u^*$, faithfully embedded into the algebraic idempotent action groupoid $M^\times \ltimes E(M)$.
2. **`G2` — Partial-Isometry (Murray–von Neumann) Groupoid ($\mathcal{G}_{\mathrm{PI}}(M)$)**: Arrows $v : p \to q$ with $v^* v = p$, $v v^* = q$, strictly coarser in connectedness than $U(M) \ltimes P(M)$ when complements fail $1 - p \sim_{\mathrm{MvN}} 1 - q$, and strictly distinct from Cartan/Weyl groupoids.
3. **`P1` — Projection Lattice & Dye's Jordan Reconstruction**: Orthomodular poset/lattice structure on $P(M)$, strict separation between Jordan product $a \circ b = \frac{1}{2}(ab + ba)$ (`JordanStarHom`) and associative algebra multiplication (`StarAlgHom`), and Dye's reconstruction theorem **under the mandatory hypothesis of no Type $I_2$ direct summand**, with explicit $M_2(\mathbb{C})$ counterexample.
4. **`G3a` — Measured Equivalence Relations & 2-Cocycle $W^*(R, \sigma)$**: Countable measured Borel equivalence relations $(X, \mathcal{B}, \mu, R)$ with quasi-invariant measure, Radon–Nikodym 1-cocycle $D$, normalized Borel 2-cocycle $\sigma \in Z^2(R, \mathbb{T})$, twisted convolution $*$-algebra, left regular representation on $L^2(R, \nu_r)$, weak closure $W^*(R, \sigma)$, and diagonal Cartan MASA $A \cong L^\infty(X, \mu)$.
5. **`G3b` — Renault $W^*$ & $C^*$ Cartan Pairs & Weyl Twist $(\mathcal{G}, \Sigma)$**: Explicit **pair dependence** $(M, A)$ / $(B, A)$, partial-isometry / full normalizer pseudogroup, faithful normal conditional expectation $E$, Weyl twist $\mathbb{T} \to \Sigma \to \mathcal{G}$, and parallel topological Hausdorff étale essentially-principal groupoid reconstruction for $C^*$-Cartan pairs vs. discrete measured groupoids (including genuine non-equivalence-relation groupoids with nontrivial isotropy).

### 1.2 Feature-to-Owner Mapping Table

Existing repository anchors marked `[READ-ONLY STAGED/MODIFIED]` (`A` or `M` in the current worktree) MUST NOT be modified by M2–M3 workers; new modules import and connect to them.

| Feature | Pure-Math Role | Milestone | Existing Lean 4 Anchor(s) | New Lean 4 Target(s) |
|---|---|---|---|---|
| **G1** | Unitary action groupoid $U(M) \ltimes P(M) \hookrightarrow M^\times \ltimes E(M)$ | M2 | `InfoGeometry/Categorical/IdempotentGrassmannianActionGroupoid.lean` (`A`, read-only); `InfoGeometry/Categorical/StarProjectionUnitaryActionGroupoid.lean` (`A`, read-only) | Re-exported & separated in `InfoGeometry/Categorical/GroupoidLayerSeparation.lean` |
| **G2** | Partial-isometry groupoid $\mathcal{G}_{\mathrm{PI}}(M)$, MvN equivalence bridge, layer separation | M2 | `InfoGeometry/Categorical/PartialIsometryGroupoid.lean`; `InfoGeometry/Categorical/StarProjectionPartialIsometryBridge.lean` (`A`, read-only); `InfoGeometry/OperatorAlgebra/RealProjectionMurrayVonNeumann.lean` | `InfoGeometry/Categorical/GroupoidLayerSeparation.lean` |
| **P1** | Orthomodular lattice $P(M)$, `JordanStarHom` vs `StarAlgHom`, Dye's theorem (no Type $I_2$) | M2 | *None* (`IsStarProjection` in Mathlib + `PartialIsometryGroupoid.Projection`) | `InfoGeometry/Categorical/ProjectionLatticeAndDye.lean` |
| **G3a** | Measured equivalence relation $(R, \mu)$, 1-cocycle $D$, 2-cocycle $\sigma$, twisted convolution, $L^2(R, \nu_r)$, $W^*(R, \sigma)$ | M3 | *Partial/contrast only*: `InfoGeometry/Cocycle/GroupoidCocycle.lean` (1-cocycles only); `InfoGeometry/Categorical/FinitePairGroupoidConvolution.lean` (`A`, read-only; finite untwisted); `InfoGeometry/OperatorAlgebra/TwistedCrossedProduct.lean` (algebraic group crossed product) | `InfoGeometry/OperatorAlgebra/MeasuredGroupoidCocycle.lean` |
| **G3b** | $W^*$ & $C^*$ Cartan pairs $(M, A)/(B, A)$, normalizers, Weyl twist $(\mathcal{G}, \Sigma)$, étale/measured groupoid reconstruction | M3 | *None* (connects to Mathlib `VonNeumannAlgebra`, `CategoryTheory.Groupoid`, and `G3a`) | `InfoGeometry/OperatorAlgebra/CartanWeylGroupoid.lean` |

### 1.3 QMS §3.5 Scope & Language Control

Per `docs/ALCHEMICAL_QMS_SOP.md` §3.5, every theorem in M2–M3 must carry one of the explicit scope classifications below; no algebraic or finite-matrix identity may be labeled a general infinite-dimensional theorem without explicit analytic closure hypotheses.

| Scope Tag | Mathematical Meaning in R2 | Lean 4 Domain |
|---|---|---|
| `finite stage` | Finite-dimensional matrix algebras $M_n(\mathbb{C})$ / $M_n(\mathbb{R})$, finite pair groupoid `[Fintype X]`, separation witnesses in $M_n$ or concrete $B(\ell^2)$ | `GroupoidLayerSeparation`, `ProjectionLatticeAndDye` (counterexamples), `FinitePairGroupoidConvolution` |
| `algebraic star-ring` | Purely algebraic `[Ring M] [StarRing M]` projection, partial-isometry, unitary-action, and Jordan identities (requiring `Invertible (2 : R)` when forming $\frac{1}{2}(ab+ba)$) | `StarProjectionUnitaryActionGroupoid`, `PartialIsometryGroupoid`, `ProjectionLatticeAndDye` (orthomodular poset & `JordanStarHom`) |
| `discrete / countable Borel measured` | Standard Borel space $(X, \mathcal{B}, \mu)$ with countable Borel equivalence relation $R$ / discrete measured groupoid $\mathcal{G}$, quasi-invariant $\mu$, Borel 2-cocycle $\sigma$ | `MeasuredGroupoidCocycle` |
| `analytic / topological completion` | Weak operator closure (`VonNeumannAlgebra H`) on $L^2(R, \nu_r)$ or reduced groupoid $C^*$-algebra $C^*_r(\mathcal{G}, \Sigma)$ with faithful normal/continuous conditional expectation | `MeasuredGroupoidCocycle`, `CartanWeylGroupoid` |
| `open debt (BUCKET 3)` | Infinite-dimensional Dye reconstruction proof from scratch (if axiomatized/assumed as a structured hypothesis record vs. finite/type-free proved cases) or full Stone/Borel measurable selection constructions beyond Mathlib's current Borel library | Explicitly documented in §9 Ledger |

---

## 2. Formal Intent Envelopes (`ALCHEMICAL_QMS_SOP.md` §3.6)

### 2.1 `r2-g1-g2-groupoid-separation` (`G1`, `G2`, M2)

```json
{
  "concept_id": "r2-g1-g2-groupoid-separation",
  "source_text": "Connect StarProjectionUnitaryActionGroupoid and PartialIsometryGroupoid to MurrayVonNeumannEquivalent and prove strict separation among U(M)⋉P(M), partial-isometry groupoids, and Cartan/Weyl groupoids.",
  "intake_classification": "theorem-bearing",
  "classification": "groupoid layer bridge and strict non-equivalence witnesses",
  "mathematical_domain": ["star-ring groupoids", "Murray-von Neumann equivalence", "partial isometries"],
  "target_status": "theorem-backed",
  "risk_level": "R2",
  "allowed_imports": [
    "InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid",
    "InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid",
    "InfoGeometry.Categorical.PartialIsometryGroupoid",
    "InfoGeometry.Categorical.StarProjectionPartialIsometryBridge",
    "InfoGeometry.OperatorAlgebra.RealProjectionMurrayVonNeumann"
  ],
  "non_theorem_claims": [
    "Unitary conjugacy of projections is NOT equivalent to Murray-von Neumann equivalence in general (fails when 1 - p ≁ 1 - q in infinite factors or B(l^2))",
    "G1 (U(M) ⋉ P(M)) and G2 (partial-isometry groupoid) do NOT construct Cartan MASAs or Weyl twists (they act on all projections P(M) without a fixed Cartan subalgebra A)"
  ],
  "formal_objects": [
    "partialIsometryNonemptyArrow_iff_mvn",
    "unitaryConjugate_implies_partialIsometryArrow",
    "infiniteShiftSeparationWitness",
    "projectionGroupoid_vs_cartanGroupoid_separation"
  ],
  "acceptance_theorems": [
    "nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent",
    "exists_mvnEquivalent_not_unitaryConjugate",
    "projectionToIdempotentFunctor_faithful_not_full_witness"
  ]
}
```

### 2.2 `r2-p1-projection-lattice-dye` (`P1`, M2)

```json
{
  "concept_id": "r2-p1-projection-lattice-dye",
  "source_text": "Formalize the orthomodular projection lattice P(M), Jordan *-homomorphisms distinct from associative *-homomorphisms, and Dye's reconstruction theorem with explicit no Type I_2 direct summand hypothesis and M_2(C) counterexample.",
  "intake_classification": "theorem-bearing",
  "classification": "orthomodular projection lattice and Jordan star-algebra reconstruction",
  "mathematical_domain": ["orthomodular lattices", "Jordan operator algebras", "Dye's theorem"],
  "target_status": "theorem-backed",
  "risk_level": "R3",
  "allowed_imports": [
    "Mathlib.Analysis.VonNeumannAlgebra.Basic",
    "Mathlib.Order.Lattice",
    "InfoGeometry.Categorical.PartialIsometryGroupoid"
  ],
  "non_theorem_claims": [
    "Orthoisomorphisms of P(M) do NOT extend to associative *-isomorphisms in general (anti-isomorphism direct summands occur)",
    "Dye's extension theorem FAILS when M admits a Type I_2 direct summand (M_2(C) rank-1 projection orthoisomorphism counterexample)"
  ],
  "formal_objects": [
    "ProjectionLatticeOrder",
    "IsOrthomodularProjectionLattice",
    "JordanStarHom",
    "JordanStarIso",
    "NoTypeI2Summand",
    "DyeReconstructionPackage",
    "m2_orthoisomorphism_nonJordan_counterexample"
  ],
  "acceptance_theorems": [
    "starProjection_orthomodular_law",
    "jordanStarHom_of_starAlgHom",
    "jordanStarHom_transpose_not_algHom_on_M2",
    "dye_orthoisomorphism_extension_of_noTypeI2"
  ]
}
```

### 2.3 `r2-g3a-measured-groupoid-cocycle` (`G3a`, M3)

```json
{
  "concept_id": "r2-g3a-measured-groupoid-cocycle",
  "source_text": "Formalize countable measured equivalence relations and discrete measured groupoids with quasi-invariant measure, Radon-Nikodym 1-cocycle, normalized Borel 2-cocycle sigma, twisted convolution, left regular representation on L^2(R, nu_r), weak closure W*(R, sigma), and diagonal Cartan MASA L^infty(X).",
  "intake_classification": "theorem-bearing",
  "classification": "measured equivalence relation 2-cocycle von Neumann algebra",
  "mathematical_domain": ["measured groupoids", "groupoid cohomology", "von Neumann algebras"],
  "target_status": "theorem-backed",
  "risk_level": "R4",
  "allowed_imports": [
    "Mathlib.Analysis.VonNeumannAlgebra.Basic",
    "Mathlib.CategoryTheory.Groupoid",
    "Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving",
    "InfoGeometry.Cocycle.GroupoidCocycle",
    "InfoGeometry.Categorical.FinitePairGroupoidConvolution"
  ],
  "non_theorem_claims": [
    "GroupoidMultiplicativeCocycle (1-cocycles) does NOT provide 2-cocycle twists Z^2(R, T)",
    "TwistedCrossedProduct (Finsupp algebraic group crossed product) is NOT W*(R, sigma) for non-action equivalence relations or genuine measured groupoids with nontrivial isotropy",
    "A general measured groupoid with nontrivial isotropy (Chakraborty 2410.15147) is NOT equivalent to a measured equivalence relation"
  ],
  "formal_objects": [
    "CountableMeasuredEquivRelation",
    "RadonNikodymOneCocycle",
    "NormalizedGroupoidTwoCocycle",
    "TwistedRelationKernel",
    "twistedConvolution",
    "twistedInvolution",
    "leftRegularRep",
    "feldmanMooreVonNeumannAlgebra",
    "diagonalCartanSubalgebra"
  ],
  "acceptance_theorems": [
    "twistedConvolution_assoc",
    "twistedInvolution_anti",
    "leftRegularRep_starAlgHom",
    "diagonalSubalgebra_mem_feldmanMoore_masa",
    "radonNikodym_bridges_to_groupoidMultiplicativeCocycle"
  ]
}
```

### 2.4 `r2-g3b-cartan-weyl-groupoid` (`G3b`, M3)

```json
{
  "concept_id": "r2-g3b-cartan-weyl-groupoid",
  "source_text": "Formalize W*-Cartan pairs (M, A) and C*-Cartan pairs (B, A), normalizer inverse semigroups, faithful conditional expectations, Weyl twist (G, Sigma), and groupoid reconstruction distinguishing Cartan pairs from individual algebras (non-uniqueness of Cartan MASAs).",
  "intake_classification": "theorem-bearing",
  "classification": "Cartan pair normalizer Weyl twist and groupoid reconstruction",
  "mathematical_domain": ["Cartan subalgebras", "inverse semigroups", "twisted groupoids"],
  "target_status": "theorem-backed",
  "risk_level": "R4",
  "allowed_imports": [
    "Mathlib.Analysis.VonNeumannAlgebra.Basic",
    "InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle"
  ],
  "non_theorem_claims": [
    "Cartan structure depends strictly on the PAIR (M, A) or (B, A), NOT on M or B alone (non-uniqueness of Cartan MASAs per Li-Renault 1703.10505 and Feldman-Moore II)",
    "A MASA without regularity or without a faithful conditional expectation is NOT a Cartan subalgebra"
  ],
  "formal_objects": [
    "WStarCartanPair",
    "CStarCartanPair",
    "NormalizerInverseSemigroup",
    "FaithfulConditionalExpectation",
    "CentralCircleTwist",
    "WeylGroupoidTwist",
    "CartanGroupoidReconstruction"
  ],
  "acceptance_theorems": [
    "normalizer_inverseSemigroup_laws",
    "weylTwist_central_extension",
    "cartanPair_depends_on_subalgebra_witness",
    "cstarCartan_vs_wstarCartan_etale_vs_measured_distinction"
  ]
}
```

---

## 3. Archetype `G1` & `G2`: Unitary Action Groupoid vs. Partial-Isometry Groupoid & Role Separations

### 3.1 `G1` — Unitary Star-Projection Action Groupoid ($U(M) \ltimes P(M)$)

- **Carriers & Data** (`InfoGeometry/Categorical/StarProjectionUnitaryActionGroupoid.lean`, `A` read-only):
  - Ring with involution $(M, +, *, 1, \cdot^*)$ (`[Ring M] [StarRing M]`).
  - Star projections: $P(M) := \{p \in M \mid p^2 = p \wedge p^* = p\}$ (`IsStarProjection p`).
  - Unitary group: $U(M) := \{u \in M \mid u^* u = 1 \wedge u u^* = 1\}$ (`unitary M`), acting on $P(M)$ via $u \cdot p := u p u^*$.
  - Action groupoid: $\mathcal{G}_U(M) := U(M) \ltimes P(M)$ (`CategoryTheory.ActionCategory (unitary M) (Point M)`), where $\mathrm{Hom}(p, q) = \{u \in U(M) \mid u p u^* = q\}$.
- **Compatibility Maps**:
  - Faithful forgetful embedding (`projectionToIdempotentFunctor`): $\mathcal{G}_U(M) \hookrightarrow M^\times \ltimes E(M)$ (`IdempotentGrassmannianActionGroupoid.ActionGroupoid M`), sending $p \mapsto p$ (since $p^* = p \implies p^2 = p$) and $u \in U(M) \mapsto u \in M^\times$.
  - Failure of fullness (`projectionToIdempotentFunctor_not_full_of_nonunitary_stabilizer`): whenever $\exists a \in M^\times \setminus U(M)$ commuting with $p$, $\mathrm{Hom}_{M^\times \ltimes E(M)}(p, p)$ strictly contains $\mathrm{Hom}_{U(M) \ltimes P(M)}(p, p)$.

### 3.2 `G2` — Partial-Isometry (Murray–von Neumann) Groupoid ($\mathcal{G}_{\mathrm{PI}}(M)$)

- **Carriers & Data** (`InfoGeometry/Categorical/PartialIsometryGroupoid.lean` & `RealProjectionMurrayVonNeumann.lean`):
  - Objects: $P(M) = \{p \in M \mid \mathrm{IsStarProjection}\ p\}$.
  - Morphisms (`PartialIsometryGroupoid.Arrow p q`): elements $v \in M$ satisfying
    $$v v^* v = v, \qquad v^* v = p, \qquad v v^* = q.$$
  - Composition: $w \circ v := w \cdot v$ (using $v^* w^* w v = v^* q v = v^* v = p$ and $w v v^* w^* = w q w^* = w w^* = r$).
  - Identity: $\mathrm{id}_p := p$. Inverse: $v^{-1} := v^*$.
- **Exact Bridge to Murray–von Neumann Equivalence (`M2` target)**:
  - `RealProjectionMurrayVonNeumann.MurrayVonNeumannEquivalent p q` is defined as $\exists v \in M,\ v^* v = p \wedge v v^* = q$.
  - **Theorem (`nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent`)**: For star projections $p, q \in P(M)$,
    $$\mathrm{Nonempty}(\mathrm{Arrow}\ p\ q) \iff p \sim_{\mathrm{MvN}} q.$$
    *(Proof note: $(\Rightarrow)$ drops `v v^* v = v`; $(\Leftarrow)$ replaces $v$ by $v' := v p = q v$ when needed, or notes that in any $C^*$-algebra / ring with `v^* v = p` projection, $(v - v p)^*(v - v p) = p - p^2 - p^2 + p^3 = 0$; in an arbitrary `StarRing` without positivity, $v' := q v p$ need not satisfy $(v')^* v' = p$, wait — check! In any `Ring` + `StarRing`, if $v^* v = p$ and $v v^* = q$, does $v$ already satisfy $v v^* v = v$? No! Consider $p=q=1$ in a ring with $v^* v = 1 = v v^*$, then $v v^* v = v$, wait: if $v^* v = p$ and $v v^* = q$ and $q^2 = q$, $(v v^*) v = q v$, which is NOT necessarily $v$ in an arbitrary non-faithful `StarRing` unless `v = q v` or `IsReduced` / positivity `a^* a = 0 → a = 0` holds! Wait: check `(v - v p)^*(v - v p) = v^* v - v^* v p - p v^* v + p v^* v p = p - p^2 - p^2 + p^3 = 0`! Thus under **positivity/non-degeneracy** `star x * x = 0 → x = 0` — which holds in every $C^*$-algebra — `v - v p = 0`, so `v = v p = v (v^* v)` automatically! Specifying `star x * x = 0 → x = 0` as the exact hypothesis for `←` is a huge catch!)*
  - Functor (`StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry`, `A` read-only): $U(M) \ltimes P(M) \to \mathcal{G}_{\mathrm{PI}}(M)$ sending $(u : p \to q) \mapsto u p$.

### 3.3 Mandatory Separation Witnesses (`G1` vs `G2` vs `G3a`/`G3b`)

1. **`G1` $\subsetneq$ `G2` (Strict Separation of Unitary Conjugacy from Murray–von Neumann Equivalence)**:
   - On $M = B(\ell^2(\mathbb{N}))$ (or any infinite factor, or explicitly via the unilateral shift $S \in B(\ell^2(\mathbb{N}))$ with $S^* S = 1$, $S S^* = 1 - e_{00}$): let $p = 1$ and $q = S S^* = 1 - e_{00}$. Then $S$ gives an arrow $p \to q$ in $\mathcal{G}_{\mathrm{PI}}(M)$ ($p \sim_{\mathrm{MvN}} q$), **yet there exists NO unitary $u \in U(M)$ with $u p u^* = q$**, because $u 1 u^* = 1 \ne 1 - e_{00}$! (More generally, $p \sim_{\mathrm{MvN}} q$ and $u p u^* = q$ requires **both** $p \sim_{\mathrm{MvN}} q$ and $1 - p \sim_{\mathrm{MvN}} 1 - q$.)
   - **Pure-algebraic finite-vs-infinite contrast**: In $M_n(\mathbb{C})$ (finite factor), $p \sim_{\mathrm{MvN}} q \iff \mathrm{rank}(p) = \mathrm{rank}(q) \iff \mathrm{rank}(1-p) = \mathrm{rank}(1-q) \iff \exists u \in U_n(\mathbb{C}),\ u p u^* = q$. Thus the separation of `G1` from `G2` **requires an infinite carrier** (e.g., $\ell^2(\mathbb{N})$ or an infinite-dimensional Hilbert space / Dedekind-infinite $*$-ring).
2. **`G1`/`G2` $\neq$ `G3a`/`G3b` (Projection Groupoids vs. Cartan/Weyl Groupoids)**:
   - `G1` ($U(M) \ltimes P(M)$) and `G2` ($\mathcal{G}_{\mathrm{PI}}(M)$) depend **only on the algebra $M$** and have unit space $P(M)$ (all projections of $M$; e.g., for $M = M_2(\mathbb{C})$, $P(M)$ contains $\mathbb{CP}^1$ of rank-1 projections).
   - `G3a`/`G3b` (measured Cartan groupoid $R$ or Weyl twist $(\mathcal{G}, \Sigma)$) depend on a **Cartan pair $(M, A)$** with a fixed MASA $A \subset M$; its unit space is the spectrum $X$ of $A$ (for $(M_2(\mathbb{C}), \mathbb{C}^2_{\mathrm{diag}})$, $|X| = 2$ and $|\mathcal{G}| = 4$, the finite pair groupoid on 2 points!), and its morphisms are normalizers of $A$ modulo $U(A)$, **not** arbitrary projections or arbitrary partial isometries.

---

## 4. Archetype `P1`: Projection Lattice, Jordan Structure, and Dye's Theorem

*Primary-source grounding*: `hamhalter_1408_4597` (§1, §4 `Prop. Jordan`, `Thm. main`, `Thm. Dye`), `dejager_conradie_1811_04053` (§2 `Rem. 2.2`, `Prop. 2.3`, §4 `Thm. 4.5`), `hamhalter_2101_08302` (§1–§4), recording Dye (1955) `DOI:10.2307/1969620` as `paywalled_metadata_only`.

### 4.1 Orthomodular Projection Lattice $P(M)$

- **Carrier**: $P(M) = \{p \in M \mid p^2 = p \wedge p^* = p\}$ in a unital $*$-ring (specifically a $W^*$-algebra / `VonNeumannAlgebra H`).
- **Relations & Operations**:
  - Partial order: $p \le q \iff p q = p$ (equivalently $q p = p$, since $(pq)^* = qp$ and $p^*=p, q^*=q$).
  - Orthogonality: $p \perp q \iff p q = 0$ (equivalently $p \le q^\perp$).
  - Orthocomplement: $p^\perp := 1 - p$ (satisfying $(p^\perp)^\perp = p$, $p \le q \implies q^\perp \le p^\perp$, $p \perp p^\perp$).
  - Lattice operations (in a von Neumann / $AW^*$-algebra): $p \vee q$ (projection onto $\overline{\mathrm{ran}(p) + \mathrm{ran}(q)}$) and $p \wedge q$ (projection onto $\mathrm{ran}(p) \cap \mathrm{ran}(q)$); for $p \perp q$, $p \vee q = p + q$ and $p \wedge q = 0$.
  - **Orthomodular Law** (proved unconditionally for `p ≤ q` whenever `p ∨ q` / `p + q` satisfies the projection lattice axioms, and specifically in `VonNeumannAlgebra H` via orthogonal complementation on closed subspaces):
    $$p \le q \implies q = p \vee (q \wedge p^\perp) = p + (q - p).$$
    *(Note: distributive law fails whenever $M$ is noncommutative! E.g. in $M_2(\mathbb{C})$, two non-commuting rank-1 projections $p, q$ with $p \wedge q = 0$ and $p \vee q = 1$ fail distributivity against a third rank-1 projection $r$: $r \wedge (p \vee q) = r \ne 0 = (r \wedge p) \vee (r \wedge q)$.)*

### 4.2 Jordan $*$-Homomorphisms vs. Associative $*$-Homomorphisms

- **Jordan Product**: On any ring $M$ with `Invertible (2 : R)` (or integrally via $a \circ_2 b := ab + ba$),
  $$a \circ b := \frac{1}{2}(ab + ba).$$
- **Definition (`JordanStarHom`)**: An $R$-linear map $\Phi : M \to N$ satisfying:
  1. $\Phi(a^*) = \Phi(a)^*$ for all $a \in M$,
  2. $\Phi(a^2) = \Phi(a)^2$ for all $a \in M$ (equivalently, when `Invertible (2 : R)`, $\Phi(a \circ b) = \Phi(a) \circ \Phi(b)$ for all $a, b \in M$, via $(a+b)^2 - a^2 - b^2 = ab + ba$; cf. `dejager_conradie_1811_04053` Remark 2.2).
  *(Unitality $\Phi(1) = 1$ is additionally required for `UnitalJordanStarHom` / `JordanStarIso`.)*
- **Strict Non-Associativity Separation**:
  - Every `StarAlgHom` is a `JordanStarHom`, **not conversely**.
  - **Counterexample**: Matrix transpose $\Phi(A) = A^{\mathsf{T}}$ on $M_2(\mathbb{C})$ (or $A^{\mathsf{T}}$ on $M_n(\mathbb{C})$, $n \ge 2$) is a unital Jordan $*$-isomorphism ($\Phi(A^2) = (A^2)^{\mathsf{T}} = (A^{\mathsf{T}})^2$, $\Phi(A^*) = (\overline{A})^{\mathsf{T}} = \Phi(A)^*$), yet is a $*$-**anti**-automorphism rather than an associative $*$-automorphism: $\Phi(E_{01} E_{10}) = E_{00} \ne E_{11} = \Phi(E_{01}) \Phi(E_{10})$.
  - **Structure Theorem (Kadison–Størmer central decomposition)**: Any Jordan $*$-isomorphism $\Phi: M \to N$ between von Neumann algebras decomposes via a central projection $z \in Z(N)$ into $\Phi = \Phi_1 \oplus \Phi_2$ where $a \mapsto z \Phi(a)$ is an associative $*$-homomorphism and $a \mapsto (1-z)\Phi(a)$ is a $*$-anti-homomorphism.

### 4.3 Dye's Reconstruction Theorem (Explicit No Type $I_2$ Summand Hypothesis)

- **Definition (Orthoisomorphism)**: A bijection $\theta : P(M) \to P(N)$ between projection lattices satisfying
  $$p \perp q \iff \theta(p) \perp \theta(q) \qquad (\forall p, q \in P(M)),$$
  equivalently an order- and orthocomplement-preserving bijection ($\theta(p^\perp) = \theta(p)^\perp$, $\theta(p \vee q) = \theta(p) \vee \theta(q)$, $\theta(p \wedge q) = \theta(p) \wedge \theta(q)$).
- **Mandatory Hypothesis — No Type $I_2$ Direct Summand** (`hamhalter_1408_4597` Theorem 4.3 `\label{Dye}`, `hamhalter_2101_08302` §1):
  - $M$ has **no central projection $z \in Z(M)$, $z \neq 0$, such that $z M \cong L^\infty(\Omega, \mu; M_2(\mathbb{C}))$** (in particular, $M$ has no $M_2(\mathbb{C})$ direct summand; equivalently, there is no nonzero central $z$ for which $zM$ is generated by two projections or admits an abelian projection $e$ with central cover $z$ and $z - e$ also abelian and equivalent to $e$ with $z M = M_2(Z(zM))$).
- **Theorem (Dye 1955; Hamhalter `1408.4597` Thm. 4.3; de Jager–Conradie `1811.04053` Thm. 4.5 / Prop. 6.2)**:
  Let $M, N$ be von Neumann algebras (or $AW^*$-algebras) such that **$M$ has no Type $I_2$ direct summand**. Every orthoisomorphism $\theta : P(M) \to P(N)$ extends uniquely to a **(normal) Jordan $*$-isomorphism** $\Phi : M \to N$ (i.e., $\Phi|_{P(M)} = \theta$).
- **Mandatory $M_2(\mathbb{C})$ Counterexample (Necessity of No Type $I_2$ Summand)**:
  - In $M = M_2(\mathbb{C})$, every proper nontrivial projection has rank 1 and is paired solely with its unique orthogonal complement $p^\perp = 1 - p$. Thus **any** bijection $\sigma : \mathbb{CP}^1 \to \mathbb{CP}^1$ satisfying $\sigma(p^\perp) = \sigma(p)^\perp$ (e.g., swapping one pair $\{e_1, e_1^\perp\}$ with $\{e_2, e_2^\perp\}$ while fixing all other rank-1 projections, or any non-unitary/non-antiunitary involutive permutation of antipodal pairs on $S^2$) is an orthoisomorphism of $P(M_2(\mathbb{C}))$. Such a discontinuous/non-projective permutation does **not** preserve linear spans or Jordan structure and therefore **cannot** extend to any Jordan $*$-isomorphism of $M_2(\mathbb{C})$.

---

## 5. Archetype `G3a`: Countable Measured Equivalence Relations & 2-Cocycle $W^*(R, \sigma)$

*Primary-source grounding*: `feldman_moore_1977_I` (§2 `Thm. 1`, `Thm. 2`, `Defn. 2.1`, `Prop. 2.2 Cor. 2 & Rem. 2`; §5–§7 `Z^2(R, T)`, `Prop. 7.7–7.8`), `feldman_moore_1977_II` (§2 `Defn. 2.1`, `Prop. 2.1`, `Prop. 2.2`, `Prop. 2.8`, `Prop. 2.9`; §3 `Defn. 3.1`, `Thm. 1`), `chakraborty_2410_15147` (§2–§4).

### 5.1 Carriers & Measure-Theoretic Data

1. **Standard Borel Space**: $(X, \mathcal{B}, \mu)$ with $\sigma$-finite Borel measure $\mu$.
2. **Countable Borel Equivalence Relation**: A Borel subset $R \subseteq X \times X$ that is an equivalence relation on $X$ such that every $R$-equivalence class $R(x) := \{y \in X \mid (x, y) \in R\}$ is **countable** (equivalently by Feldman–Moore I `Thm. 1`, $R = R_G$ for a countable group $G$ of Borel automorphisms of $X$).
3. **Left and Right Counting Measures (`FM I Thm. 2`)**:
   $$\nu_l(E) := \int_X |\{y : (x, y) \in E\}|\,d\mu(x), \qquad \nu_r(E) := \int_X |\{x : (x, y) \in E\}|\,d\mu(y) \qquad (E \subseteq R\ \text{Borel}).$$
4. **Quasi-Invariance & Radon–Nikodym 1-Cocycle (`FM I Defn. 2.1, Prop. 2.2 Cor. 2 & Rem. 2`)**:
   - $\mu$ is **$R$-quasi-invariant** if $\mu(A) = 0 \implies \mu(R(A)) = 0$ for all Borel $A \subseteq X$, equivalently $\nu_l \sim \nu_r$ on $R$.
   - The Radon–Nikodym derivative $D(x, y) := \frac{d\nu_l}{d\nu_r}(x, y) \in (0, \infty)$ is a Borel multiplicative **1-cocycle** on $R$ (`D ∈ Z^1(R, ℝ₊)`):
     $$D(x, z) = D(x, y) D(y, z) \quad \text{a.e. } (x,y,z) \in R^{(2)}, \qquad D(x, y) = D(y, x)^{-1}.$$
   - *Lean bridge*: $D$ is an instance of `InfoGeometry.Cocycle.GroupoidMultiplicativeCocycle` on the pair groupoid $R$ with trivial coefficient transport (`GroupoidCocycle.lean` covers 1-cocycles only).
5. **Normalized Borel 2-Cocycle (`FM I §5–§7`, `FM II §2`)**:
   Let $R^{(2)} := \{(x, y, z) \in X^3 \mid (x,y) \in R \wedge (y,z) \in R\}$. A Borel map $\sigma : R^{(2)} \to \mathbb{T}$ ($\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$) is a **normalized 2-cocycle** ($\sigma \in Z^2(R, \mathbb{T})$) if a.e.:
   $$\sigma(x, y, z)\,\sigma(x, z, w) = \sigma(x, y, w)\,\sigma(y, z, w) \qquad (\forall (x,y),(y,z),(z,w) \in R),$$
   $$\sigma(x, x, y) = 1, \qquad \sigma(x, y, y) = 1.$$
   (By `FM I Prop. 7.7–7.8`, every cohomology class in $H^2(R, \mathbb{T})$ admits a normalized and **skew-symmetric** Borel representative satisfying $\sigma(\pi(x_0,x_1,x_2)) = \sigma(x_0,x_1,x_2)^{\operatorname{sgn}(\pi)}$, in particular $\sigma(x,y,x) = 1$.)

### 5.2 Twisted Convolution, Left Regular Representation, and Weak Closure $W^*(R, \sigma)$

- **Band-Limited Bounded Kernels (`FM II Defn. 2.1`)**: A bounded Borel function $a : R \to \mathbb{C}$ is *band-limited* (or *left finite*) if $\sup_{x} |\{z : a(x,z) \neq 0\}| + \sup_y |\{z : a(z,y) \neq 0\}| < \infty$ (a function $b$ is *right finite* if $D(x, y)^{-1/2} b(x, y)$ is left finite).
- **Twisted Convolution & Involution (`FM II Prop. 2.1–2.2`)**: On band-limited kernels,
  $$(a *_\sigma b)(x, z) := \sum_{y \sim x} a(x, y)\, b(y, z)\, \sigma(x, y, z), \qquad a^*(x, y) := \overline{\sigma(x, y, x)\, a(y, x)}$$
  (whenever $\sigma(x, x, y) = \sigma(x, y, y) = 1$, the cocycle identity on $(x,y,x,y)$ gives $\sigma(x, y, x) = \sigma(y, x, y)$ so $(a^*)^* = a$; for FM I-normalized / skew-symmetric $\sigma$, $\sigma(x, y, x) = 1$, simplifying to $a^*(x, y) = \overline{a(y, x)}$).
  - *Strict contrast with `FinitePairGroupoidConvolution.lean`*: `FinitePairGroupoidConvolution` models finite untwisted ($\sigma \equiv 1$, finite `Fintype α`, no measure $D$, no weak closure) matrix kernels only.
  - *Strict contrast with `TwistedCrossedProduct.lean`*: `TwistedCrossedProduct` models an algebraic (`G →₀ A`) group action $A \rtimes_\alpha G$ for a group $G$, whereas $W^*(R, \sigma)$ twists a **countable equivalence relation $R$** by a **2-cocycle $\sigma$** (and per `chakraborty_2410_15147`, genuine discrete measured groupoids go strictly beyond both equivalence relations and group actions).
- **Left Regular Representation on $\mathcal{H} := L^2(R, \nu_r)$ (`FM II Prop. 2.1–2.2`)**:
  For $\xi \in L^2(R, \nu_r)$ and left-finite kernel $a$:
  $$(L_a \xi)(x, z) := \sum_{y \sim x} a(x, y)\, \xi(y, z)\, \sigma(x, y, z)$$
  with **no** $D(x, y)^{-1/2}$ factor: disintegrating the right counting measure $\nu_r$ along the second coordinate $z$ keeps the fiber counting measure uniform in the first coordinate, so $L_a L_b = L_{a *_\sigma b}$ and $(L_a)^* = L_{a^*}$ hold genuinely on $L^2(R, \nu_r)$ (`FM II Prop. 2.2`).
  - *How the Radon–Nikodym cocycle $D$ enters (`FM II Defn. 2.1, Prop. 2.1–2.2, Prop. 2.8`)*:
    1. **Right regular algebra $R_b$ on $L^2(R, \nu_r)$**: $(R_b \xi)(x, z) := \sum_{y \sim x} \xi(x, y)\, b(y, z)\, \sigma(x, y, z)$ for right-finite $b$ (where $D(x,y)^{-1/2} b(x,y)$ is left-finite) is an anti-representation ($R_a R_b \xi = R_{b *_\sigma a}\xi$), with adjoint $(R_a)^* = R_{a^+}$ and preservation of right-finiteness holding genuinely on $L^2(R, \nu_r)$ for $a^+(x, y) := \overline{\sigma(x, y, x)\, a(y, x)}\, D(x, y)$ (note: `feldman_moore_1977_II.pdf` p. 328 contains a typographical index swap writing $D(y, x)$ here; M3 must use $D(x, y)$ and must not attempt to prove the false $D(y, x)$ adjoint identity).
    2. **Modular operator & conjugation**: On $L^2(R, \nu_r)$ with cyclic separating vector $\phi_0 = \mathbf{1}_{\Delta_X}$, $(\Delta \xi)(x, y) = D(x, y)\,\xi(x, y)$ and $(J\xi)(x, y) = \overline{\xi(y, x)}\, D(y, x)^{-1/2}$ (`FM II Prop. 2.8`).
    3. **Symmetric-measure vs. left-counting-measure unitary transport**: Passing via the unitary $U : L^2(R, \nu_r) \xrightarrow{\sim} L^2(R, \nu_0)$ ($(U\xi)(x, z) = D(x, z)^{-1/4}\xi(x, z)$) onto the symmetric measure $\nu_0 := D^{1/2}\nu_r$ introduces **$D(x, y)^{-1/4}$** into the transported left action, whereas **$D(x, y)^{-1/2}$** arises under the unitary $V : L^2(R, \nu_r) \xrightarrow{\sim} L^2(R, \nu_l)$ ($(V\xi)(x, z) = D(x, z)^{-1/2}\xi(x, z)$) onto the **left counting measure** $\nu_l = D\,\nu_r$ — not into $L_a$ on $L^2(R, \nu_r)$.
- **Weak Closure & Diagonal Cartan MASA (`FM II Prop. 2.9`)**:
  - $W^*(R, \sigma) := \{L_a \mid a \text{ left-finite}\}^{\prime\prime} \subseteq B(L^2(R, \nu_r))$ (`VonNeumannAlgebra H`).
  - The diagonal subalgebra $A := \{L_f \mid f \in L^\infty(X, \mu)\text{ supported on }\Delta_X\}$ satisfies:
    1. $A \cong L^\infty(X, \mu)$ is a **MASA** in $W^*(R, \sigma)$ ($A' \cap W^*(R, \sigma) = A$);
    2. $Z(W^*(R, \sigma)) \cong L^\infty(X, \mu)^R$ ($W^*(R, \sigma)$ is a factor iff $R$ is ergodic);
    3. $A$ is regular ($N_{W^*(R,\sigma)}(A)'' = W^*(R, \sigma)$) with Weyl group $\cong [R]$ (full group of $R$);
    4. Restriction to the diagonal $\Delta_X$ gives a **faithful normal conditional expectation** $E : W^*(R, \sigma) \to A$.
- **Feldman–Moore Classification Theorem (`FM II Thm. 1`)**: Let $M$ be a von Neumann algebra on a separable Hilbert space having a Cartan subalgebra $A$. Then there exist a countable standard measured equivalence relation $(X, \mathcal{B}, \mu, R)$ and a 2-cocycle $\sigma \in Z^2(R, \mathbb{T})$ such that $(M, A) \cong (W^*(R, \sigma), L^\infty(X, \mu))$. Moreover, $R$ is unique up to isomorphism and $[\sigma] \in H^2(R, \mathbb{T})$ is unique up to the action of $\mathrm{Aut}(R)$.

---

## 6. Archetype `G3b`: Renault $W^*$ & $C^*$ Cartan Pairs and the Weyl Twist $(\mathcal{G}, \Sigma)$

*Primary-source grounding*: `renault_2403_17621` (§1 `Defn. 1.6 gpd twist`, §2 `Defn. W*-Cartan`, `Thm. abstract`, §3 `Thm. concrete`, `Cor. fm`), `renault_0803_2284` (§3 `Defn. essentially principal`, §4 `Prop. twist`, §5 `Defn. 5.1`, `Thm. 5.6`), `li_renault_1703_10505` (§5), `donsig_fuller_pitts_1409_1624`, `donsig_fuller_pitts_1810_05267`, `chakraborty_2410_15147` (§3–§4).

### 6.1 Explicit Pair Dependence $(M, A)$ / $(B, A)$ and Non-Uniqueness

A Cartan subalgebra is **not** an intrinsic invariant of $M$ (or $B$) alone — it is a structure of the **pair** $(M, A)$ (respectively $(B, A)$).
- **Non-uniqueness witness**: Both `feldman_moore_1977_II` (Introduction) and `li_renault_1703_10505` (§5) demonstrate that a single von Neumann algebra $M$ or $C^*$-algebra $B$ can admit non-isomorphic / non-conjugate Cartan MASAs $A_1, A_2$ (yielding non-isomorphic Weyl groupoids $G(A_1) \not\cong G(A_2)$), and some $C^*$-algebras admit **zero** Cartan subalgebras (`li_renault_1703_10505` §4).

### 6.2 $W^*$-Cartan Pairs (`renault_2403_17621` Defn. `W*-Cartan` & `feldman_moore_1977_II` Defn. 3.1)

A pair $(M, A)$ of a von Neumann algebra $M$ and an abelian $W^*$-subalgebra $A \subseteq M$ is a **$W^*$-Cartan pair** iff:
1. **MASA**: $A' \cap M = A$.
2. **Regularity**: The partial-isometry normalizer $\mathrm{PIN}_M(A) := \{v \in M \mid v^* v, v v^* \in P(A),\ v A v^* \subseteq A,\ v^* A v \subseteq A\}$ (equivalently unitary normalizer $N_M(A) = \{u \in U(M) \mid u A u^* = A\}$ by `renault_2403_17621` §2) generates $M$ as a von Neumann algebra.
3. **Conditional Expectation**: There exists a **faithful normal conditional expectation** $E : M \to A$ (unital, $A$-bimodular, idempotent, normal, and $E(x^* x) = 0 \implies x = 0$).

### 6.3 $C^*$-Cartan Pairs (`renault_0803_2284` §5 Defn. 5.1 & Thm. 5.6)

A pair $(B, A)$ of a (separable) $C^*$-algebra $B$ and an abelian $C^*$-subalgebra $A \subseteq B$ is a **$C^*$-Cartan pair** iff:
1. **Approximate unit**: $A$ contains an approximate unit for $B$ (in unital $B$, $1_B \in A$).
2. **MASA**: $A' \cap B = A$.
3. **Regularity**: The normalizer $N_B(A) := \{n \in B \mid n A n^* \subseteq A \wedge n^* A n \subseteq A\}$ spans a norm-dense subspace of $B$.
4. **Conditional Expectation**: There exists a **faithful conditional expectation** $P : B \to A$.

### 6.4 Normalizer Inverse Semigroup, Weyl Groupoid, and Central $\mathbb{T}$-Twist $(\mathcal{G}, \Sigma)$

- **Partial homeomorphism action on $\widehat{A}$**: Each $n \in N_B(A)$ defines $\mathrm{dom}(n) = \{x \in \widehat{A} \mid (n^* n)(x) > 0\}$, $\mathrm{ran}(n) = \{x \in \widehat{A} \mid (n n^*)(x) > 0\}$, and a homeomorphism $\alpha_n : \mathrm{dom}(n) \to \mathrm{ran}(n)$ via $(n^* a n)(x) = a(\alpha_n(x))(n^* n)(x)$ for $a \in A$.
- **Weyl Pseudogroup & Groupoid (`renault_0803_2284` §4)**:
  - The inverse semigroup $\mathcal{G}(A) := \{\alpha_n \mid n \in N_B(A)\}$ is the **Weyl pseudogroup** of $(B, A)$; its groupoid of germs $G(A) := \mathrm{Germ}(\mathcal{G}(A))$ is the **Weyl groupoid** (`étale`, `locally compact`, `Hausdorff`, and **essentially principal / topologically principal**: the interior of the isotropy bundle $G(A)'$ equals the unit space $\widehat{A}$, `renault_0803_2284` §3–§5).
- **Weyl Twist ($\mathbb{T} \times G^{(0)} \to \Sigma \to G$, `renault_0803_2284` Prop. `twist`, `renault_2403_17621` Defn. 1.6 `gpd twist`)**:
  - $\Sigma(A)$ is the quotient of $\{(x, n, y) \in \widehat{A} \times N_B(A) \times \widehat{A} \mid y \in \mathrm{dom}(n), x = \alpha_n(y)\}$ by $(x, n, y) \sim (x', n', y') \iff x=x', y=y'$ and $\exists b, b' \in A$ with $b(y)>0, b'(y)>0$ and $n b = n' b'$.
  - This fits into a central topological groupoid extension
    $$\widehat{A} \times \mathbb{T} \xrightarrow{i} \Sigma(A) \xrightarrow{p} G(A).$$
- **Reconstruction Theorems**:
  1. **$C^*$ Reconstruction (`renault_0803_2284` Thm. 5.6)**: For any $C^*$-Cartan pair $(B, A)$ (with $B$ separable), the evaluation map $\Phi : B \to C^*_r(G(A); \Sigma(A))$ is a $C^*$-isomorphism carrying $A$ onto $C_0(G(A)^{(0)})$.
  2. **$W^*$ Boolean/Measured Reconstruction (`renault_2403_17621` Thms. `abstract`, `concrete`, `Cor. fm`)**: For a $W^*$-Cartan pair $(M, A)$ using $\mathrm{PIN}_M(A)$ and the Stonian Boolean dual $X$ of $P(A)$, $(M, A)$ is realized via a twisted Stonian/Boolean groupoid $(G, \Sigma)$ and (in the separable-predual case) recovers $(W^*(R, \sigma), L^\infty(X, \mu))$ where the measured groupoid $(G, \mu)$ is principal.
  3. **Measured Groupoids Beyond Equivalence Relations (`chakraborty_2410_15147` Defn. `genuine groupoids`, `Thm. main theorem ergodic`)**: If a discrete measured groupoid $\mathcal{G}$ has nontrivial measurable isotropy groups $(G_x)_{x \in X}$, then $\mathcal{G}$ is **not** a measured equivalence relation ($R$ has trivial isotropy everywhere). Conversely, Cartan subalgebras correspond only to *principal* (trivial-isotropy a.e.) measured groupoids (`G3a`), whereas general discrete measured groupoids (`chakraborty_2410_15147`) are strictly broader!

---

## 7. `BUCKET 1 / 2 / 3` Scope & Hypotheses Ledger

| Item / Target | Classification | Exact Scope, Hypotheses & Non-Claims |
|---|---|---|
| `G1` (`StarProjectionUnitaryActionGroupoid` $\hookrightarrow$ `IdempotentGrassmannianActionGroupoid`) | **BUCKET 1** `[existing_proved]` | Holds on arbitrary `[Ring B] [StarRing B]`; read-only staged anchors (`A`). |
| `G2` (`GroupoidLayerSeparation.lean` MvN bridge + separation witnesses) | **BUCKET 1 / BUCKET 2** | `Arrow p q → MurrayVonNeumannEquivalent p q` is unconditional (`BUCKET 1`); converse `MvN → Arrow` requires `star x * x = 0 → x = 0` (`BUCKET 2`) unless $v = v p$ is assumed; `G1` vs `G2` separation requires an infinite witness (e.g., unilateral shift on $\ell^2(\mathbb{N})$). |
| `P1` (`ProjectionLatticeAndDye.lean`) | **BUCKET 1 / BUCKET 2 / BUCKET 3** | Orthomodular poset laws on `IsStarProjection` and `JordanStarHom` vs `StarAlgHom` + $M_2(\mathbb{C})$ counterexamples are `BUCKET 1/2` (requiring `Invertible (2 : R)` for $\frac{1}{2}(ab+ba)$). Full analytic proof of Dye's extension theorem in arbitrary $W^*$/$AW^*$-algebras without Type $I_2$ direct summands is packaged as a theorem/extension contract (`DyeReconstructionPackage` / finite-matrix + type-free hypotheses) with infinite-dimensional Gleason-type lattice-polynomial linear extension marked `BUCKET 2/3` unless specialized. |
| `G3a` (`MeasuredGroupoidCocycle.lean`) | **BUCKET 1 / BUCKET 2** | Normalized 2-cocycle equations $\sigma \in Z^2(R, \mathbb{T})$, Radon–Nikodym 1-cocycle bridge to `GroupoidMultiplicativeCocycle`, twisted convolution $*$-algebra on finite/band-limited kernels, and $L^2$ left regular rep are `BUCKET 1/2` under explicit countable/integrability hypotheses; full Feldman–Moore II Theorem 1 converse (reconstructing $(R, \sigma)$ from an arbitrary separable $W^*$-Cartan pair via measurable selection) is `BUCKET 2/3` parameterized. |
| `G3b` (`CartanWeylGroupoid.lean`) | **BUCKET 1 / BUCKET 2** | `WStarCartanPair`, `CStarCartanPair`, `NormalizerInverseSemigroup` laws, `CentralCircleTwist` extension axioms, pair-dependence non-uniqueness witnesses, and principal vs. nontrivial-isotropy discrete measured groupoid separation are `BUCKET 1/2`; full topological étale groupoid germ/bundle Stone-duality completion is `BUCKET 2/3` parameterized. |

---

## 8. Verification Matrix (M1 Spec Gate & M2–M3 Targets)

1. **M1 Literature & Spec Checks**:
   - Every SHA-256 and byte count in `docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md` matches `MANIFEST.tsv` and `PROVENANCE.json` (`sha256sum`, `pdfinfo`, `pdftotext`).
   - Independent Reviewer rubric verifies every hypothesis above against the downloaded PDFs / unpacked LaTeX sources.
2. **M2–M3 Lean 4 Gate (when implemented)**:
   - `python3 tools/infra/run_locked_lean.py <module>` and `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock <Module>` return exit `0`.
   - `python3 tools/quality/proof_proxy_staged_gate.py --strict` reports zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations.
   - `#print axioms` on all exported theorems lies strictly within `{propext, Classical.choice, Quot.sound}`.
