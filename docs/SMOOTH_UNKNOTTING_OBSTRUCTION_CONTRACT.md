# Smooth two-knot obstruction: formalization contract

Status: **algebraic cores formalized, including the figure-eight trace relation;
geometric theorem not formalized.**

## 1. Source and provenance

- Manuscript: *A smoothly knotted two-sphere with infinite cyclic knot group*,
  attributed to OpenAI (December 2026).  A local LaTeX copy was found at
  `/tmp/openai-knot-latex/` (`main.tex`, `K-introduction.tex`,
  `K-geometry.tex`, `K-consequences.tex`, `K-characters.tex`,
  `K-support.tex`, `K-sewing.tex`, `K-caps.tex`).
- The same sources were previously ingested into the semantic graph artifact
  `artifacts/alexandria/knot-unknotting-381/`.  Its manifest records
  `"authority": "semantic_graph_context_only_not_proof_authority"`; the graph
  is navigation context, not proof evidence.
- The user-supplied transcript is a secondary video narration of the
  manuscript.  It paraphrases several formulas and is not treated as a
  source of statements.
- The manuscript is not peer reviewed and has no independent verification in
  the supplied material.  Nothing in this contract certifies its geometric
  conclusions.

Checkout and environment at the time of writing:

- revision `392018e6e313fc7aa1daa56c988a5caab5f5ad1e`
- Lean `v4.34.1` (`lean-toolchain`)
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake-manifest.json`)

## 2. Theorem contract

The formalized content lives in two owner modules:

- `lean/InfoGeometry/Topology/SmoothUnknottingObstruction.lean`, namespace
  `InfoGeometry.Topology.SmoothUnknottingObstruction`: the quartic obstruction,
  the polynomial rigidity lemma, and the integral common-handle obstruction.
- `lean/InfoGeometry/Topology/FigureEightCharacterVariety.lean`, namespace
  `InfoGeometry.Topology.FigureEightCharacterVariety`: the figure-eight
  trace-coordinate computation, on top of the first module.

| Layer | Manuscript claim | Lean declaration | Carrier / hypotheses | Status |
|---|---|---|---|---|
| L0 | Common-handle intersection equations are inconsistent (`K-consequences.tex`, lines 252--257) | `no_integral_common_core`, `common_core_intersections_eq_zero`, `common_core_sum_diff_bounds` | `m n ε₁ ε₂ : ℤ`; signs `±1`; equations `2m+3n=ε₁`, `2m-3n=ε₂` | Proved, unconditional |
| L1a | `BW-WD=f(b,p)(B-D)`, the explicit formula for `W`, and `BW=WD`, `B≠D` imply `(p-2)(p+1-b²)=-1` (`K-characters.tex`, lines 98--111) | `anticommutator_eq`, `inv_eq_trace_smul_one_sub`, `BDB_eq`, `DBD_eq`, `DBDB_eq`, `W_eq`, `commutator_eq`, `figureEight_root_iff`, `figureEight_abelian_iff`, `figureEight_trace_relation` | `R` commutative integral domain; `B D : Matrix (Fin 2) (Fin 2) R`; `det B = det D = 1`; `tr B = tr D = b`; `tr(BD)=p`; `B≠D`; `BW=WD` | Proved from the matrix hypotheses; group presentation and representation construction not formalized |
| L1b | `(p-2)(p+1-b²)=-1` forces `p` and `b` constant (`K-characters.tex`, lines 200--203) | `figureEight_rigidity`, `natDegree_eq_zero_of_mul_eq_C`, `exists_eq_C_of_mul_eq_C`, `natDegree_eq_zero_of_sq_natDegree_eq_zero`, `figureEight_polynomial_rigidity` | `K` field, `p b : K[X]`; relation assumed in the first module and derived from matrix hypotheses in the second | Proved from the relation; the matrix derivation is L1a |
| L2 | `t_j=(u_j+u_j⁻¹)²` is transcendental over `ℂ` (`K-introduction.tex`, lines 149--164) | `sq_add_inv_ne_algebraMap`, `transcendental_sq_add_inv`, `sq_add_inv_not_complex` | `K`, `F` fields, `[Algebra K F]`, `u : F` transcendental over `K`; `[IsAlgClosed K]` for the transcendence form | Proved, conditional on the transcendence of `u`; one variable only |
| L3 | Surgery construction of `Y`, the two-knot in `S⁴`, and its exterior | — | smooth 4-manifolds, handles, surgery | Not formalized |
| L4 | Framed torus, cyclic covers, lifts, deck action | — | covering-space theory, smooth embeddings | Not formalized |
| L5 | Khovanov skein lasagna evaluation `Φ_n` and Theorem 1.3 | — | Khovanov--Rozansky homology, skein modules, localisation | Not formalized |
| L6 | Smooth-ball exclusion, exotic `S¹×S³`, exotic `ℝ⁴`, Sard argument | — | smooth 4-manifold topology | Not formalized |

No layer L3--L6 statement is assumed as an axiom.  L2's transcendence of `u`
is the manuscript's input, not a consequence of the Lean development.

## 3. Exact formalized statements

### 3.1 Quartic obstruction

```lean
theorem sq_add_inv_ne_algebraMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    {u : F} (hu : Transcendental K u) (t : K) :
    (u + u⁻¹) ^ 2 ≠ algebraMap K F t
```

The proof multiplies `(u + u⁻¹)² = t` by `u²`, obtaining the monic quartic
`u⁴ + (2 - t)u² + 1 = 0`.  The polynomial
`X⁴ + C (2 - t) * X² + 1` is nonzero (its value at zero is one), so
`transcendental_iff` is contradicted.

This proves the operative non-membership claim: the evaluation is not in the
image of the base field.  With the additional hypothesis that `K` is
algebraically closed, the stronger statement also holds:

```lean
theorem transcendental_sq_add_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] {u : F} (hu : Transcendental K u) :
    Transcendental K ((u + u⁻¹) ^ 2)
```

The proof considers the intermediate field `L = K((u + u⁻¹)²)`.  If
`(u + u⁻¹)²` were algebraic over `K`, then `L` would be algebraic over `K`,
hence `L = ⊥` because `K` is algebraically closed.  Then `(u + u⁻¹)²` would be
in the image of `algebraMap K F`, contradicting `sq_add_inv_ne_algebraMap`.
Specializing `K = ℂ` gives the manuscript's assertion for a single variable.

The manuscript states the result for algebraically independent
`u_1, …, u_n` simultaneously.  The multivariate algebraic independence of the
`u_j`, and the induced independence of the `t_j = (u_j + u_j⁻¹)²`, is **not**
formalized here; only the one-variable transcendence used for a fixed collar is
proved.

### 3.2 Figure-eight character variety

Module `lean/InfoGeometry/Topology/FigureEightCharacterVariety.lean`, namespace
`InfoGeometry.Topology.FigureEightCharacterVariety`.  For
`B D : Matrix (Fin 2) (Fin 2) R` over a commutative ring `R` with
`det B = det D = 1`, `tr B = tr D = b`, `tr(BD) = p`, the module proves

```lean
theorem anticommutator_eq ... :
    B * D + D * B = b • (B + D) - (b ^ 2 - p) • 1

theorem inv_eq_trace_smul_one_sub ... :
    B⁻¹ = b • 1 - B

theorem BDB_eq ... : B * D * B = p • B + D - b • 1
theorem DBD_eq ... : D * B * D = p • D + B - b • 1
theorem DBDB_eq ... : D * B * D * B = p • (D * B) - 1

theorem W_eq ... :
    D⁻¹ * B * D * B⁻¹ =
      (b ^ 2 - p) • (B * D) - b • (B + D) +
        (p ^ 2 - p * b ^ 2 + 2 * b ^ 2 - 1) • 1

theorem commutator_eq ... :
    B * (D⁻¹ * B * D * B⁻¹) - (D⁻¹ * B * D * B⁻¹) * D =
      (p ^ 2 - p - 1 + (2 - p) * b ^ 2) • (B - D)
```

The proofs reduce the length-three and length-four words with the
Cayley--Hamilton identity `M² = tr(M) • M - det(M) • 1` and the
anticommutator identity for determinant-one matrices.  No entrywise
expansion of the final identities is used.

Over an integral domain, `figureEight_root_iff` converts
`p² - p - 1 + (2 - p)b² = 0` into
`(p - 2)(p + 1 - b²) = -1`.  The commutation hypothesis
`B W = W D` with `W = D⁻¹ B D B⁻¹`, together with `B ≠ D`, cancels the
`(B - D)` factor and yields the trace relation
`figureEight_trace_relation`.  `figureEight_abelian_iff` shows that, under the
commutation relation, `B = D` is equivalent to `B D = D B`; hence the
hypothesis `B ≠ D` is the nonabelian case of the character variety.

Finally, `figureEight_polynomial_rigidity` instantiates `R = K[X]`, derives the
relation, and feeds it into
`InfoGeometry.Topology.SmoothUnknottingObstruction.figureEight_rigidity` to
conclude `p.natDegree = 0 ∧ b.natDegree = 0` directly from the matrix
hypotheses.

Not formalized in this layer: the group presentation itself, the construction
of a specific representation over `ℂ(u)`, irreducibility, and uniqueness up to
diagonal conjugation.  The matrix hypotheses are the algebraic shadow of that
construction.

### 3.3 Polynomial rigidity

```lean
theorem natDegree_eq_zero_of_mul_eq_C {K : Type*} [Field K] {p q : K[X]} {c : K}
    (hc : c ≠ 0) (h : p * q = C c) : p.natDegree = 0 ∧ q.natDegree = 0

theorem figureEight_rigidity {K : Type*} [Field K] {p b : K[X]}
    (h : (p - C 2) * (p + C 1 - b ^ 2) = C (-1 : K)) :
    p.natDegree = 0 ∧ b.natDegree = 0
```

The first lemma uses additivity of `natDegree` on nonzero products.  The
second instantiates it: `p - 2` is a nonzero constant, so `p` is constant;
then `b²` is a constant, and `2 * b.natDegree = 0` forces `b` constant.  This
is the polynomial-ring form of the manuscript's statement that both factors
are units in `Ω[v]`.

The relation is an explicit hypothesis of `figureEight_rigidity`.  Its
derivation from the matrix hypotheses is the content of §3.2.

### 3.4 Integral common-handle obstruction

```lean
theorem no_integral_common_core (m n : ℤ)
    (h₁ : 2 * m + 3 * n = 1 ∨ 2 * m + 3 * n = -1)
    (h₂ : 2 * m - 3 * n = 1 ∨ 2 * m - 3 * n = -1) : False

theorem common_core_intersections_eq_zero {m n ε₁ ε₂ : ℤ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hm : 2 * m + 3 * n = ε₁) (hn : 2 * m - 3 * n = ε₂) : m = 0 ∧ n = 0

theorem common_core_sum_diff_bounds {m n ε₁ ε₂ : ℤ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hm : 2 * m + 3 * n = ε₁) (hn : 2 * m - 3 * n = ε₂) :
    -2 ≤ 4 * m ∧ 4 * m ≤ 2 ∧ -2 ≤ 6 * n ∧ 6 * n ≤ 2
```

The topological interpretation (double branched cover, lifted cores
`2a + 3b` and `±(2a - 3b)`, intersection numbers `m` and `n`) is recorded in
the docstring but not encoded.  The Lean content is the integer arithmetic
that the manuscript uses to rule out the common handle.

## 4. Validation performed

All commands were run from the checkout root under the shared build lock;
compilation was serialized.

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock \
  lean/InfoGeometry/Topology/SmoothUnknottingObstruction.lean
# exit 0, no diagnostics

python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Topology.SmoothUnknottingObstruction
# Built InfoGeometry.Topology.SmoothUnknottingObstruction (1.8s)
# Build completed successfully (3092 jobs)
# exit 0

python3 tools/infra/run_locked_lean.py --wait-for-build-lock \
  lean/InfoGeometry/Topology/FigureEightCharacterVariety.lean
# exit 0, no diagnostics

python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Topology.FigureEightCharacterVariety
# Built InfoGeometry.Topology.FigureEightCharacterVariety (2.2s)
# Build completed successfully (3093 jobs)
# exit 0
```

Axiom audit (temporary `#print axioms` drivers, removed after the runs):

```text
sq_add_inv_ne_algebraMap              : [propext, Classical.choice, Quot.sound]
transcendental_sq_add_inv             : [propext, Classical.choice, Quot.sound]
sq_add_inv_not_complex                : [propext, Classical.choice, Quot.sound]
natDegree_eq_zero_of_mul_eq_C         : [propext, Classical.choice, Quot.sound]
exists_eq_C_of_mul_eq_C               : [propext, Classical.choice, Quot.sound]
natDegree_eq_zero_of_sq_natDegree_eq_zero : [propext, Classical.choice, Quot.sound]
figureEight_rigidity                  : [propext, Classical.choice, Quot.sound]
no_integral_common_core               : [propext, Quot.sound]
common_core_intersections_eq_zero     : [propext, Quot.sound]
common_core_sum_diff_bounds           : [propext, Quot.sound]

sq_eq_trace_smul_sub_det              : [propext, Classical.choice, Quot.sound]
det_add_eq                            : [propext, Classical.choice, Quot.sound]
anticommutator_eq                     : [propext, Classical.choice, Quot.sound]
inv_eq_trace_smul_one_sub             : [propext, Classical.choice, Quot.sound]
BDB_eq                                : [propext, Classical.choice, Quot.sound]
DBD_eq                                : [propext, Classical.choice, Quot.sound]
DBDB_eq                               : [propext, Classical.choice, Quot.sound]
W_eq                                  : [propext, Classical.choice, Quot.sound]
B_mul_W_eq                            : [propext, Classical.choice, Quot.sound]
W_mul_D_eq                            : [propext, Classical.choice, Quot.sound]
commutator_eq                         : [propext, Classical.choice, Quot.sound]
figureEight_root_iff                  : [propext, Classical.choice, Quot.sound]
figureEight_abelian_iff               : [propext, Classical.choice, Quot.sound]
figureEight_trace_relation            : [propext, Classical.choice, Quot.sound]
figureEight_polynomial_rigidity       : [propext, Classical.choice, Quot.sound]
```

A source scan found no `sorry`, `admit`, `native_decide`, or custom `axiom`
declarations in either owner module; the only occurrences of those words are in
module docstrings stating their absence.

`lean/InfoGeometry/All.lean` received one import line for the new module.
`InfoGeometry.All` was **not** rebuilt; only the owner module was built.  The
root `All.lean` file already contained unrelated staged and unstaged changes
before this task, so the new import was left unstaged.

## 5. Remaining debt

The following are genuine mathematical gaps, not Lean technicalities:

1. **Group presentation and representation construction.**  The matrix algebra
   of §3.2 is formalized, including the explicit `W`, the commutator identity,
   and the trace relation.  What remains is the figure-eight group presentation
   `⟨B,D | BW=WD⟩`, the construction of a specific `SL₂(ℂ)`-representation over
   `ℂ(u)`, and the irreducibility and uniqueness-up-to-diagonal-conjugation
   assertions.  Connecting a formalized group presentation to the matrix
   hypotheses of `figureEight_trace_relation` is the remaining step.
2. **Evaluation theorem.**  Formalize the existence of the field extension
   `F/ℂ`, the algebraically independent `u_j`, and the `ℂ`-linear functional
   `Φ_n` on the skein lasagna module with
   `Φ_n(P_m) = ∏ (u_j + u_j⁻¹)^{2m_j}`.  This includes the multivariate
   algebraic independence of the `u_j`; the module only proves the one-variable
   transcendence of `(u + u⁻¹)²`.  Mathlib currently has no Khovanov homology
   or skein-lasagna infrastructure.
3. **Covers and lifts.**  Formalize the cyclic covers, the triviality of the
   two torus directions in `π₁(Y)`, the `n` disjoint lifts, and the local
   ball-containment argument.
4. **Four-dimensional surgery.**  Formalize the slab construction, the
   multiplicity-two filling, the gluing, the identification of `Y`, the
   surgery producing `S⁴`, and the belt-sphere identification.  This requires
   smooth 4-manifold handle calculus not present in Mathlib.
5. **Consequences.**  Formalize the exotic `S¹ × S³`, the exotic `ℝ⁴`
   universal cover, the failure of the connected-sum decomposition, and the
   Sard projection argument.
6. **Topological input.**  Freedman's topological unknotting theorem and the
   smooth-versus-topological distinction are not formalized.

Until items 1--4 are supplied, the Lean development verifies necessary
algebraic components of the proposed obstruction, not the manuscript's main
theorem.  In particular, `sq_add_inv_ne_algebraMap` and
`transcendental_sq_add_inv` are conditional statements about an abstract
transcendental `u`; they do not construct the manuscript's `u_j` or the
evaluation `Φ_n`.
