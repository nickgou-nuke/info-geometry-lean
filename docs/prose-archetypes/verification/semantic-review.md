# Independent semantic audit: four mathematical owners and registry

**Final review completed 2026-12-14:** the final section records acceptance of all four integrated mathematical owners and the registry at exact source hashes. It supersedes the earlier provisional compilation status and wording requests preserved below. The reviewer did not run a compiler or build.


Reviewer: geometry archetypes worker. Read-only review; no compiler or build was run by this reviewer.

Comparison owner source: `/workspace/scratch/bff785b7f243/info-geometry-lean`, parent-verified upstream base `73513a3e99bd421f234506da4eb17d75121ac39b`.

## Initial decision (historical)

**Accept all four mathematical contracts for compilation.** No false theorem, wrong sign, wrong normalization, vacuous replacement, or unsupported physical implication was found in the candidate statements. Kernel validation and axiom-dependency auditing remain separate gates owned by the parent.

One nonblocking wording repair is requested: in `KMSOrientationCounterexample.lean`, call the raising/lowering matrices “matrix-algebra elements” or “matrix units,” rather than “observables,” if the latter could imply self-adjointness. Their use in KMS is entirely legitimate because the algebraic boundary relation quantifies arbitrary algebra elements.

## 1. CliffordBivectorAction

Reviewed SHA-256: `f1b52f5d156f7dd031b2b69f39cae2421fff0ba30b38f768d7cd510e817f6329`.

### Carrier and premises

- Native `CliffordAlgebra Q` over an arbitrary commutative coefficient ring for the unnormalized theorem.
- The real part uses an arbitrary real module, no positive-definiteness or nondegeneracy assumption on `Q`.
- Polar form means `Q(u+v)-Q(u)-Q(v)`, hence twice the associated symmetric bilinear form over ℝ.
- Multiplication is the actual noncommutative Clifford product; no scalar or commuting substitute appears.

### Formula checks

For `γ(u)=ι Q u`:

`[γ(u)γ(v),γ(w)] = polar(v,w)γ(u) - polar(u,w)γ(v)`

is exact: expand `γ(u){γ(v),γ(w)} - {γ(u),γ(w)}γ(v)` and cancel the two middle terms. No division by two is needed in this general result.

For `M(u,v)=¼[γ(u),γ(v)]`:

`[M(u,v),γ(w)] = ½ polar(v,w)γ(u) - ½ polar(u,w)γ(v)`.

All four signs of `bivector_bracket` agree with applying this adjoint action to the second bracket and using antisymmetry. `bivector_vector_action_skew` is exactly the infinitesimal polar-form preservation identity.

### Substantive closure

`bivectorSpan_lie_mem` uses span induction in both arguments and the generator bracket formula, then creates a native `LieSubalgebra`. This closes a real missing generality in the existing `Algebra/KinematicLieAlgebra.lean`, whose owner explicitly proves only the three-pairwise-orthogonal-generator coordinate identity. It is not a restatement of closure assumed in a structure field.

The noncentral phase witness is also correct: for `Q(u)=Q(v)=1`, `polar(u,v)=0`, one has `[γ(u)γ(v),γ(u)]=−2γ(v)`, and `γ(v)≠0` follows from `γ(v)²=1` plus native Clifford nontriviality. Thus a square-minus-one plane element cannot be silently promoted to a scalar central imaginary unit.

### Limits

It does not prove a spin-group construction, identification with the orthogonal Lie algebra, or super-Poincaré extension. The module states these boundaries accurately. A degenerate `Q` is allowed; this is sound because only closure/action are claimed, not faithful identification with `so(Q)`.

## 2. BlochBallMetricComparison

Reviewed SHA-256: `adad340cad57192ec66bb1505f7be44ef618770ff5d4e7503059bdc5df2ab312`.

### Carrier and formulas

Native real `LinearMap.BilinForm` on an arbitrary real inner-product space, retaining independent arguments `u,v` and the full rank-one term. This is not a radial or scalar replacement of a multidimensional metric.

With `d=1−‖r‖²`, the formulas are:

- `B(r)(u,v)=¼(⟨u,v⟩+⟨r,u⟩⟨r,v⟩/d)`.
- `K(r)(u,v)=⟨u,v⟩/d+⟨r,u⟩⟨r,v⟩/d²`.
- `P(r)=½K(r)`.

The proved relations `K=(4/d)B` and `P=(2/d)B` are correct. Every theorem which cancels these denominators has the explicit open-ball premise `‖r‖<1`, from which `d>0` and `d≠0` are derived. Global definitional formulas use Lean's totalized reciprocal, but no metric interpretation, positivity, cancellation, or boundary-limit claim is made at `d=0`.

### Positivity and counterexample

The Bures-form value on `(u,u)` is a positive multiple of a strictly positive inner square plus a nonnegative radial correction when `u≠0`. Klein/prose positivity follows via a positive conformal factor.

The radial values are correct: `B(r)(r,r)=‖r‖²/(4d)` and `K(r)(r,r)=‖r‖²/d²`.

The real-line counterexample to constant rescaling is nonvacuous. At `r=0`, `P(1,1)=1/2` and `B(1,1)=1/4`, forcing `c=2`. At `r=1/2`, `P(1,1)=8/9` and `B(1,1)=1/3`, forcing `c=8/3`. Thus a constant normalization cannot repair the prose's metric identification.

### Limits

The module proves algebraic comparison of coordinate forms. It explicitly does not identify them with matrix square-root Bures distance, an SLD Lyapunov solution, or hyperboloid geometry. Its three-dimensional qubit interpretation is declared separately from the all-dimensions algebraic generalization. No curvature, geodesic completeness, or physical Lorentzian emergence is claimed.

## 3. MajoranaSignatureObstruction

Reviewed SHA-256: `740164df93b011bf7922eb6f83ab5c6610a563e91420365da9e9049c92c01497`.

### Mathematical argument

For a symmetric real linear map `A` on a positive inner-product space and `A(Ax)=−x`, symmetry with arguments `(Ax,x)` yields:

`−⟨x,x⟩=⟨Ax,Ax⟩`.

Both inner squares are nonnegative, so `⟨x,x⟩=0` and `x=0`. This is a genuine derivation, not an assumed contradiction. The first theorem correctly permits the zero space; the impossibility theorem adds `Nontrivial E` and chooses a nonzero vector. This is precisely the needed nonvacuity premise.

### Limits

The statements concern native real `LinearMap.IsSymmetric` with an ordinary positive inner product. They neither prohibit skew-adjoint negative-square generators nor say that an indefinite Krein adjoint is the same operation. The theorem is not a claim about a domain-sensitive unbounded operator calculus. These boundaries are documented accurately.

## 4. KMSOrientationCounterexample

Reviewed SHA-256: `10cdc648be94890f95fc272a81c96fe4ae5549868360ef86f3e0834920909db6`.

### Owner reuse

The fresh checkout's `InfoGeometry.NCG.KMS.kms_condition` already proves

`stateOf ρ (X * innerModularShift ρ ρInv Y) = stateOf ρ (Y*X)`

over matrices over any commutative coefficient ring, from explicitly supplied left and right inverse laws. The candidate correctly reuses it with coefficient ring ℝ; no new KMS condition is assumed as a structure field and no cyclicity lemma is redundantly reproved.

### Witness calculation

`ρ=diag(1/3,2/3)`, `ρInv=diag(3,3/2)` have both inverse laws, positive definiteness, and trace one. These are actual nonzero, faithful finite matrix data.

For `X=E₀₁`, `Y=E₁₀`:

- `ρ Y ρInv = 2Y`, so the correct boundary yields `2/3`.
- `ρInv Y ρ = Y/2`, so the reversed-twist left side is `1/6`.
- `Y X = E₁₁`, whose density expectation is `2/3`.

The unequal values genuinely reject reversing the twist while leaving the operator order/state fixed. The fact that both conjugations individually preserve the state does not repair this boundary equation.

`X` and `Y` are noncommuting matrix units: `XY=E₀₀`, `YX=E₁₁`. They are not self-adjoint observables. The latter is a documentation issue only because KMS quantifies the whole algebra.

### Limits

This is the finite algebraic boundary-orientation test. It does not construct an analytic strip or continuous modular group. It is enough to detect the prose's sign convention error, but cannot by itself prove a full Tomita–Takesaki or physical thermal-time theorem. The candidate says this explicitly.

## Registry review criteria for the next stage

1. New theorem registrations should identify actual proved propositions, including the open-ball, inverse, positive-inner-product, and orthonormal-plane hypotheses.
2. A registry label or graph edge cannot add a missing Clifford-to-supercharge, Fisher-to-Lorentzian, KMS-to-physical-time, or matter-to-Einstein implication.
3. Keep coordinate-form comparison, analytic metric identification, and geometric completeness as distinct nodes/statuses.
4. If an edge merely references the same theorem from two labels, describe it as a source dependency rather than a universal logical implication.
5. Link imported owner evidence by exact declaration; a statement that a proof is “already verified” requires current validation evidence, not this review.

## Follow-up: integrated registry and KMS owner

### Registry verdict: accepted for kernel validation

Reviewed owner: `lean/InfoGeometry/Epistemology/MajoranaProseArchetypes.lean`.

SHA-256: `04dfd8cfacf83978be4fa2eab270c37bbdb0ba03ee8e392459dc1430eb32e8ea`.

The existing `InfoGeometry.MetaCompiler.TypedArchetype` type and its registration command were read alongside the new registry. At status `.proved`, the evidence field is actually `∀ x, claim x`; the new entries supply owner theorem terms with no additional hypotheses hidden in unrelated data.

| Entry | Exact mathematical payload | Review |
|---|---|---|
| `quadraticPresentationToVectorAction` | The normalized Clifford bivector commutator on a generator, uniformly in `Q,u,v,w` | Correct `polar/2` coefficients; actual Clifford carrier. |
| `bivectorSpanToLieClosure` | If both operands lie in the defined linear span, so does their native commutator | Both membership hypotheses retained; genuine closure, not a law assumed in a structure. |
| `quantumHyperbolicMetricComparison` | On `‖r‖<1`, the prose coordinate form equals `2/(1−‖r‖²)` times the Bures coordinate form, for arbitrary tangent arguments | Exact open-ball premise and factor retained. The module excludes matrix-distance/geometric interpretations. |
| `signatureAdjointBoundary` | In a nontrivial positive real inner-product space, `A.IsSymmetric → A*A≠−1` | Nontriviality is an explicit declaration hypothesis; no zero-space contradiction. |
| `densityToCyclicBoundary` | The existing cyclic boundary identity on arbitrary real 2×2 matrix operands for the concrete certified density | Exact density/inverse and owner theorem reused. No analytic strip claimed. |

Each input carrier is inhabited. The metric domain contains `r=0`; symmetric operators include the zero map; span-membership hypotheses have actual witnesses and the owner proves closure for arbitrary valid inputs. These are not empty-domain “proved” archetypes. The generic Clifford carrier may have degenerate geometric instances, but no nondegenerate identification is claimed.

`phase` is explicitly described as presentation metadata. The module adds no edge asserting Clifford-to-supercharge, Fisher-to-Lorentzian, KMS-to-physical-time, or matter-to-Einstein implication. Registered declaration names are resolved by the existing command; the short `name` fields are display metadata and do not alter the evidence type.

**Audit boundary:** the existing `#register_archetype` command rejects `sorryAx` for `.proved` entries but only logs a warning for other unapproved axioms. Therefore successful registration is not by itself the complete repository axiom-acceptance gate. The parent's separate current transitive axiom audit is still needed. This is a reporting distinction, not a requested change to the inherited pipeline.

### Integrated KMS owner verdict: accepted

Reviewed owner: `lean/InfoGeometry/Modular/KMSOrientationCounterexample.lean`.

SHA-256: `3a4b0daa61ed5ae49841674d95076f1b5686ea809dc08ca6fc083d5dd8fadb04`.

The earlier wording issue is resolved: the two matrices are now explicitly described as non-self-adjoint matrix-unit probes. The added `probes_do_not_commute` theorem is correct: evaluating `raising*lowering=lowering*raising` at entry `(0,0)` would give `1=0`. This is a useful exact witness that the chosen matrix inputs retain noncommutativity.

All previous normalization, positivity, inverse-certificate, boundary-value, and scope conclusions are unchanged. No build was run by this reviewer during the follow-up.


## Final integrated semantic and source-attribution review — 2026-12-14

### Final decision

**Accept all four integrated mathematical owners and all five registry entries.** The current proof repairs preserve the previously reviewed statements, coefficients, signs, carriers, hypotheses, and evidence owners. No substantive mathematical error, vacuous replacement, hidden physical implication, or source-attribution defect remains in the reviewed new implementation and revised claim summaries.

This decision is an independent semantic review, accompanied by read-only examination of the parent's development verification evidence. The reviewer has not run any compiler, test suite, or build. Only this review artifact was updated.

### Exact integrated source snapshot

Repository base: `73513a3e99bd421f234506da4eb17d75121ac39b`.

| Integrated owner | SHA-256 |
|---|---|
| `InfoGeometry.Algebra.CliffordBivectorAction` | `94cd47c8835eaf50a1a248b222a58e27b29378ae98e210b75adec2a37f142b3c` |
| `InfoGeometry.Algebra.MajoranaSignatureObstruction` | `740164df93b011bf7922eb6f83ab5c6610a563e91420365da9e9049c92c01497` |
| `InfoGeometry.Geometry.BlochBallMetricComparison` | `e02c15edce38949d6d837ad5f242ffd0e7fa4da3c69a5e380e412272e8f2c63d` |
| `InfoGeometry.Modular.KMSOrientationCounterexample` | `6b914ad16f4480bcae055a47b65b67268d4c9d28becf70b8097c85c7aeadbeac` |
| `InfoGeometry.Epistemology.MajoranaProseArchetypes` | `04dfd8cfacf83978be4fa2eab270c37bbdb0ba03ee8e392459dc1430eb32e8ea` |

The five hashes above were independently recomputed from the current integrated files and match the development verification report's recorded source hashes.

### Accepted mathematical scope

1. **Clifford action and closure.** `product_commutator_vector` is generic over a commutative ring; it retains the actual native associative Clifford product. The real normalization is exactly `T(u,v)=¼[ιu,ιv]`, with coefficients `polar/2`. The four-term bracket formula and skew-polar action have the correct signs. Native span induction in both arguments establishes closure before a `LieSubalgebra` is packaged. `Q` may be degenerate, because no faithful identification with an orthogonal Lie algebra is asserted. The phase obstruction uses explicit positive-orthonormal hypotheses and a nonzero generator proved from its square, not an empty or contradictory carrier. The final explicit `Ring.lie_def`/module proof and local `Invertible (2 : ℝ)` instance do not change this contract.

2. **Positive-inner-product obstruction.** Symmetry plus `A²=-id` forces every vector to vanish by positivity. The nonexistence conclusion adds `Nontrivial E`. The carrier is an ordinary real inner-product space and an everywhere-defined linear map; completeness and boundedness are unnecessary. This is not a theorem about an indefinite adjoint or unspecified domains of unbounded operators. The integrated file is unchanged from the initially accepted candidate.

3. **Metric comparison.** Native real bilinear forms retain arbitrary independent tangent vectors and the full rank-one term. On `‖r‖<1`, `K=(4/(1-‖r‖²))B` and the prose form is `(2/(1-‖r‖²))B`. The strict positivity and denominator certificates are sound. The concrete real-line restriction rules out every constant rescaling. No matrix-distance pullback, SLD solution, curvature, or geodesic-completeness theorem is smuggled into this algebraic result. The final `omit` syntax and tactic reductions change elaboration only.

4. **Finite KMS orientation.** The density is an actual positive-definite trace-one real 2×2 matrix with certified two-sided inverse. The existing cyclic matrix theorem is reused. The matrix-unit probes are non-self-adjoint and explicitly noncommuting. The reverse-twist value is exactly `1/6`, while the ordered boundary is `2/3`. Importing the real star-order instance and unfolding matrix-vector products does not change those claims. The sign conclusion is relative to the stated `σ_z=Ad ρ^(iz)` and operator ordering; it is not an analytic strip theorem.

5. **Registry.** All five `.proved` entries retain exactly their owner theorem contracts. Open-ball, symmetry, nontriviality, span-membership, and concrete-density assumptions are preserved where needed. Input carriers are inhabited, and relevant premise domains are nonempty. The registry neither adds a physical law nor converts phase metadata into a logical or causal edge. The integrated file is unchanged from the previously accepted registry snapshot.

### Development verification evidence inspected

Read-only evidence: `/workspace/scratch/bff785b7f243/verification/dev/report.json`, `environment.json`, the eight module logs, `axioms.log`, and the generated `src/CliffordDiracAudit.lean`.

- Report status is `passed`, on Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The five selected owners and their three repository dependencies each have return code 0 and zero warnings. Their logs are empty. Some unchanged dependency/owner artifacts are explicitly marked reused; the report records source and dependency fingerprints rather than claiming every artifact was rebuilt in its last invocation.
- The generated audit selects declarations by their actual owning module and includes private/generated declarations. It rejects unsafe or partial declarations and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`.
- The log records **104 audited declarations**: 17 Clifford action, 3 symmetry obstruction, 45 metric comparison, 20 KMS witness, and 19 registry declarations. These counts include generated declarations and must not be reported as 104 independent mathematical theorems.
- The observed transitive axiom union is exactly `[propext, Classical.choice, Quot.sound]`. In particular, registration's weaker warning behavior is not being mistaken for the complete acceptance gate; the separate strict audit was actually run by the parent.

This evidence supports the exact selected source closure. It does not certify every historical repository owner cited as a future route. Later independent QA and final validation-document packaging remain owned by the parent.

### Revised documentation and machine mapping

The revised README and `claims.json` were read after the requested corrections. The machine summaries now distinguish literal source assertions, tested strengthenings, required model data, and new exact mathematical results. In particular:

- A04 preserves the valid internal complex structure and separately labels full-algebra centrality as a false strengthening.
- A07 no longer attributes Type III to the source or requires it for modular theory.
- A08 includes the source's flow-sign convention at line 302 and treats the inverse twist as its derived finite test.
- A09 names the actual holonomy/contour identification, and A11 scopes the existing owner to the Gibbs log-partition/BKM result.
- A14 acknowledges that the source explicitly introduces Einstein equations; their selection is additional dynamics.
- A18 preserves the source's positivity restrictions and distinguishes homogeneous normalization from a richer encoding.
- A21 states the fixed-spatial-coordinate arc-length claim accurately; the zero-spatial ray is a genuine degeneracy, and inverse Laplace inversion reconstructs a function of its supplied time parameter.
- A22 separates the defective whole-algebra linear representation definition from the separate SUSY axiom; A23 retains the extra mass-shell identification.
- A25 treats the covering/Möbius data as proposed assumptions, and A27 acknowledges the source's correct unitary invariance statement before recording the missing vacuum-selection dynamics.

All 14 listed `owner_declarations` match their actual source namespaces and declaration names. The two added homogeneous-normalization owners are exactly:

- `InfoGeometry.Canonical.PolarFrameTraceDensity.normalizedDensity_scale`: full complex matrices, strict positivity, nonempty index, and positive real scaling.
- `InfoGeometry.Krein.traceNormalizedGram_scale_invariant`: full real Gram matrices and nonzero real scaling.

The README's identity-anchor qualification is supported by `InfoGeometry.Thermo.DirectedMatrixGibbsEncoding.normalizedEncoding_injective`. Its map normalizes the distinct block encoding `[[I,X],[Xᵀ,XᵀX+εI]]`; with `ε>0` and a nonempty first block, a decoder proves injectivity. This does not contradict loss of radial scale under homogeneous normalization. These existing-owner source inspections are not represented as part of the five-file new verification closure.

The source copy, its 297,516-byte/1,749-line metadata, SHA-256, exact duplicated blocks, one spelling change, and omitted final marker had already passed the independent provenance check and remain unchanged. The README now correctly distinguishes the generic commutative-ring theorem from the real normalized results.

At this review snapshot, the machine validation-status fields and `VALIDATION.md` are still awaiting the parent's final QA packaging. That is a reporting step explicitly assigned to the parent, not an outstanding mathematical defect. No further source or theorem changes are requested by this reviewer.
