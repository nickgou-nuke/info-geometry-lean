# Fenchel, BKM and Zorn compatibility audit

Date: 2026-12-07. Source baseline: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

## Scope and conclusion

This audit addresses the supplied particle/hole, operator-Zorn, Gibbs/BKM and
para-Kähler attachment. Its three broad advertised gaps are mostly covered by
existing source owners. Four new lemmas address two more precise
missing statements: the actual mixed Fréchet derivative of the existing Fenchel
gap, and the failure of one specific chiral linear equivalence to preserve the
original Witt quadratic form. The existing Legendre involution theorem is also
corrected to establish the actual primal–dual exchange involution.

No noncommutative operation, dependency pin, or source lane was replaced. The
involution theorem retains its name and parameters but replaces the
hypothesis restatement with an actual involution conclusion; exact-symbol
search found no tracked source callers. These are
compatibility results on existing carriers, not a new physical theory or an
identification of all the attachment's structures.

## Search and dependency record

Discovery used repository-wide exact-symbol and alternate-form searches,
followed by inspection of owner definitions, proofs, imports and consumers.
The materialized tracked Lean sources were additionally scanned by the ten
keyword families below. Lexical matches include comments and are discovery
evidence; they are not proofs of mathematical equivalence or completeness.
Gitlink contents that are not materialized were not searched.

The lexical inventory read all **58,105 tracked Lean files** available in this
checkout, with zero missing tracked file paths. This includes 28,585 files in
`lean/`, 27,088 in `src/`, 1,076 in `proofs/`, and the tracked Lean files in
other active, external-reference, verification and archival directories.
The 33 Gitlink roots are a separate inventory: their unmaterialized contents
are not included in this count.

A filesystem enumeration including ignored paths initially found no
additional Lean source owner beyond the temporary declaration audit generated
for this task. After native validation, that input was preserved outside the
repository. A follow-up enumeration found no additional untracked Lean owner.
Twelve tracked symbolic-link paths are included in the tracked-path inventory;
the path count is not a count of distinct source contents.

| Lexical topic | Matching files (overlapping, both source lanes included) |
|---|---:|
| Peirce / particle-hole / BdG | 5,119 |
| Operator-Zorn channels | 253 |
| Constant connection / curvature actions | 32 |
| Associator alternation / Bianchi / current | 13 |
| Gibbs / Duhamel / logarithmic partition | 77 |
| Centered BKM / Hessian / scalar gauge | 51 |
| Relative entropy / Bregman | 738 |
| Fenchel / Legendre | 667 |
| Neutral / para geometry | 539 |
| Witt / Zorn signature and sections | 155 |

The new theorem names were separately checked for collisions. These counts
describe the search, not build coverage. The complete lexical match inventory,
including the exact regular expressions and matched line numbers, is stored in
[the keyword inventory](FENCHEL_ZORN_BKM_KEYWORD_INVENTORY_2026_12_07.json).

| Keywords from the attachment | Existing owner and declarations | Scope established by the source |
|---|---|---|
| Peirce, particle/hole, off-diagonal transition | `OperatorAlgebra/PeirceSpine/Tetraktys.lean`, `archetype_A3_nilpotent_cones_and_tetraktys_table` | Associative Peirce off-diagonal corners square to zero. A physical particle/hole identification needs a specified representation. |
| Zorn, ordered contraction, self-cross, commutator | `Canonical/ThreeColorOperatorCrossCommutator.lean`: `sigmaPlus_sq`, `operatorCross_self_eq_commutators`, `sigmaPlus_matrixWitness_sq_ne_zero`; `Canonical/OperatorZornOrderedChannels.lean`: `orderedCross_reconstruction` | Actual noncommutative coefficient-ring multiplication, including examples of nonzero upper-channel squares. |
| Connection, magnetic curvature | `Canonical/OperatorZornConnectionCurvatureBridge.lean`: `constantConnection_curvature_hodge_component_commutators`, `chiralOperatorZorn_square_eq_metric_add_curvature` | Constructed constant connection on `Unit`, with three tangent labels. Arbitrary covariant derivatives or Berry bundles require further data and domain analysis. |
| Associator, Bianchi, dual current | `Canonical/OperatorZornFourPotentialGauge.lean`: `curvatureAction_eq`, `rightJacobiator_eq`, `bianchi_eq`; `Canonical/OperatorZornMaxwellDivergence.lean`: `IsMaxwellZornSolution` | Exact algebraic curvature and Bianchi residuals retain background coefficient curvature and the full six-term associator alternation. |
| Gibbs, Duhamel, log-partition | `Canonical/NoncommutativeGibbsExpectationCyclicDerivative.lean`: `hasFDerivAt_logTracedExponential`; `Canonical/NoncommutativeGibbsTwoPointFrechetBridge.lean`: `hasFDerivAt_twoPointNumerator` | Genuine derivatives of the noncommutative exponential, inserted trace and logarithmic partition, with the stated log-domain conditions. |
| BKM, Hessian, positivity | `Canonical/NoncommutativeGibbsBKMHessianBridge.lean`: `secondFDeriv_logPartition_apply_eq_centeredBKM`, `secondFDeriv_logPartition_nonneg_selfAdjoint` | Centered BKM formula for the derivative of the gradient along an affine line; diagonal nonnegativity. |
| Gauge, identifiable parameters, quotient | `Canonical/GibbsHessianScalarGaugeBridge.lean`: `secondFDeriv_logPartition_self_eq_zero_iff`, `parameter_hessian_self_pos`; `Canonical/BKMScalarGaugeQuotient.lean`: `quotientBKMForm_pos` | Scalar-identity directions are exactly the null directions. Positivity is strict after quotienting or imposing identifiability modulo scalars. |
| Quantum entropy, KL, Bregman | `Canonical/MatrixGibbsEntropy.lean`: `log_normalizedGibbsDensity`, `matrixEntropy_normalizedGibbsDensity`, `relativeLogTrace_eq_energy_sub_entropy`; `Canonical/MatrixGeneralizedGibbs.lean`: `relativeLogTrace_chargePencil`; `Canonical/MatrixRelativeEntropy.lean`: `relativeLogTrace_nonneg` | Actual matrix logarithm, trace and relative entropy. The matrix Gibbs owners use the thermal exponent convention `exp (-K)`. |
| Fenchel, dual coordinates, Legendre graph | `Geometry/LegendreDuality.lean`: `fenchelGap`; `Geometry/LegendreGraphGeometry.lean`: `hasFDerivAt_potentialGraph`, `potentialHessian_symmetric`, `neutralForm_graph_pairing` | Existing continuous-dual gap and actual derivative graph; the neutral form pulls back to twice a symmetric Hessian. |
| Para-complex, neutral metric, Zorn signatures | `Clifford/NeutralPhaseSpaceCore.lean`: `canonicalNeutralBilin_para_anti_isometry`; `Canonical/ZornCl44PrimalDual.lean`: `zornNeutralIsometry`; `Lie/SplitOctonionChiralMinkowskiFixedSectionBridge.lean`: `wittNorm_symmSection`, `wittNorm_antiSection`, `circularPeircePolar_symmSection_antiSection` | Neutral evaluation geometry, a genuine scalar quadratic isometry, and separate orthogonal Lorentzian swap eigenspaces. |

All owner paths in this table are relative to `lean/InfoGeometry/`. Their
presence and inspected proof bodies are source-audit findings; the validation
record below states which sources were freshly compiled in this task.

The exact symbols `generalizedWittCarrierEquiv` and `wittChiralDuality` had no
applications outside their two source-lane owners in the searched sources.
The module is imported by the aggregate `InfoGeometry.lean` and
`InfoGeometry/AllExhaustive.lean`. No downstream assertion of quadratic
compatibility needed repair. Existing linear equivalences remain unchanged.
The Fenchel addition is inserted into each lane independently: the `lean`
owner's additional projective/Möbius material is preserved.

## Exact new calculus statements

For a real normed vector space `Θ`, use its existing continuous dual
`Θ →L[ℝ] ℝ` and the existing definition

\[
K(\theta,\eta)=\psi(\theta)+\psi^*(\eta)-\eta(\theta).
\]

`hasFDerivAt_fenchelGap_primal` proves, from
`hψ : HasFDerivAt ψ dψ θ`,

\[
D_\theta K(\theta,\eta)=d\psi_\theta-\eta.
\]

`hasFDerivAt_fderiv_fenchelGap_primal` differentiates the actual native
`fderiv` expression in the dual variable and proves

\[
D_\eta\bigl(D_\theta K(\theta,\eta)\bigr)
=-\operatorname{id}_{\Theta^*}.
\]

Evaluation on a primal direction `u` and dual direction `δη` therefore gives
`-δη u`. There is no regularity or conjugacy hypothesis on `ψStar`: its value
is constant during the first differentiation and disappears before the
second. Finite dimension, convexity and twice differentiability of `ψ` are
also unnecessary for these two statements.

These lemmas do not assert joint twice differentiability. When both potentials
have the needed second derivatives, the full Hessian has pure terms too:

\[
D^2 K[(u,\alpha),(v,\beta)]
=D^2\psi[u,v]+D^2\psi^*[\alpha,\beta]-\alpha(v)-\beta(u).
\]

The mixed block is independent of the statistical state. The separate
canonical neutral form satisfies the already-existing graph formula

\[
g_N((u,Hu),(v,Hv))=2H(u,v).
\]

Thus the statistical Hessian enters by a justified Legendre-graph pullback.
It is not the mixed block of the Fenchel gap. Along a regular Legendre graph,
the full gap Hessian restricts to zero on graph tangents; this observation is
an explanatory consequence of Legendre duality, not an additional theorem
claimed by this patch.

## Corrected Legendre involution contract

The previous conclusion of `legendre_involution_of_inverse_maps` was the
conjunction of its two inverse-map hypotheses. It did not express an
involution. Both source lanes now prove that the induced exchange

\[
E(\theta,\eta)=(\operatorname{gradStar}(\eta),\operatorname{grad}(\theta))
\quad\text{satisfies}\quad E(E(\theta,\eta))=(\theta,\eta).
\]

The theorem keeps the same name, maps and inverse hypotheses, and proves
`Function.Involutive E` using the two component inverse identities. No
gradient, convexity or Legendre-conjugacy property is silently inferred from
the variable names. Exact-symbol search found only the two declarations and
historical module-containment records, with no tracked source callers to
propagate. This is a mathematical contract correction discovered by review,
not an automated vacuity-gate failure.

## Exact new quadratic-form obstruction

The existing map

\[
F=\texttt{generalizedWittCarrierEquiv}:
\mathrm{Coord}\simeq_\mathbb R V_+\times V_+^*
\]

uses the fixed and anti-fixed eigenspaces of sheet exchange. The new
`generalizedWittCarrierEquiv_apply_fixed` computes its restriction:

\[
F(X)=(X,0)\qquad(X\in V_+).
\]

The new `generalizedWittCarrierEquiv_not_preserves_wittNorm` proves that this
map does not preserve the source Witt norm as the existing unscaled native
neutral quadratic form. Its explicit counterexample is

\[
e=\operatorname{symmSection}(1,0,0,0),\qquad
q_{\rm Witt}(e)=1,\qquad q_N(F(e))=0.
\]

This does not contradict the existing scalar Zorn-to-neutral quadratic
isometries. Those use isotropic Witt coordinate halves, not the Lorentzian
swap eigenspaces. The original owner already declared only a linear
equivalence; its documentation now makes the compatibility boundary explicit.

## Correct mathematical dependency chain

The reusable chains have distinct carriers:

1. Finite-dimensional self-adjoint noncommuting observables give a faithful
   normalized Gibbs family with positive partition function; genuine
   exponential and trace differentiation give centered BKM second variations; the scalar
   gauge quotient gives strict positivity. For a sufficiently regular,
   identifiable parameter family, the existing Legendre graph construction
   relates that Hessian to a pullback of a neutral form.
2. The Fenchel gap on a space and its continuous dual gives the constant
   negative mixed evaluation pairing. Its actual mixed derivative is now
   explicit in native Mathlib calculus.
3. The real scalar Zorn norm gives a neutral quadratic space via existing
   quadratic isometries. Sheet exchange separately gives orthogonal
   Lorentzian sections. The new obstruction prevents treating the existing
   swap-decomposition linear map as one of those quadratic isometries.
4. Operator-Zorn multiplication gives ordered coefficient contractions and
   self-cross commutators. Specified coefficient derivations and potentials
   give curvature and a Bianchi residual. The residual retains both
   background commutators and associator alternation.

No additional implication from the fourth chain to BKM, physical spacetime,
entropy production or a conserved axial current is asserted. Bibliographic
or terminology overlap does not supply a connecting map.

## Corrections to the supplied physical interpretation

- An associative off-diagonal Peirce corner has square zero. A general
  operator-Zorn upper channel can have nonzero square, so the two cannot be
  identified with their products preserved. The Zorn array has its specified
  nonassociative product, not ordinary block-matrix multiplication.
- A commutator vector is curvature only after specifying the connection and
  its coefficient action. A general nonholonomic connection also requires
  the subtraction of the derivative in the vector-field bracket direction.
- BKM is semidefinite in redundant Gibbs parameters. Four named observables
  do not alone establish a four-dimensional positive-definite metric.
- For the displayed convention `exp(H)`, the usual Bregman parameter order
  reverses the relative-entropy state order:
  `Dψ(θ₁ ∥ θ₂) = D(ρθ₂ ∥ ρθ₁)`.
- A compatible para involution is an anti-isometry, and its eigenplanes are
  isotropic. Nondegenerate Lorentzian swap eigenplanes describe a different
  splitting. Signature matching alone does not identify a specified map.
- The scalar Zorn signature does not automatically apply to operator-valued
  coefficients; a real symmetric form and its compatibility must be supplied
  by an actual construction.
- A nonzero associator does not imply nonzero full associator alternation.
  Restricting to an associative core removes associators but does not
  automatically remove background coefficient curvature. Calling the
  remaining defect an entropic or axial current requires further physical
  structure and appropriate conservation/covariance results.

## Primary-source alignment

Grasselli and Streater, *On the Uniqueness of the Chentsov Metric in Quantum
Information Geometry*, prove uniqueness up to scale under monotonicity **and**
duality of the exponential and mixture connections for faithful finite
states. This qualifies the attachment's uniqueness language:
<https://ms.mcmaster.ca/~grasselli/GrasselliStreater01.pdf>.

Wong and Yang, *Pseudo-Riemannian geometry encodes information geometry in
optimal transport*, Information Geometry 5 (2022), 131–159, relates statistical
geometry to split ambient geometry and graph pullbacks. It supports keeping
the ambient neutral form distinct from the positive statistical metric:
<https://doi.org/10.1007/s41884-021-00053-7>.

These sources provide mathematical context. Native proofs and the validation
record determine the scope of the implemented Lean claims.

## Validation record

### Selected native proofs: passed

Validation used Lean **4.34.1**, compiler commit
`5045d0056413266e57c625dcd7c365b10e377c52`, and the repository's exact native
Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612`. The maintained
`verification/legendre-incidence/check.py` entry point supplied native Lake
package-location overrides for the nine existing, clean, exact-pin package
directories. The source and dependency revisions were preserved.

| Check | Observed result and scope |
|---|---|
| Local `InfoGeometryCore.Basic` dependency | The actual tracked source was compiled with the pinned compiler and warnings treated as errors. Its source, artifact and compilation-receipt hashes were bound to subsequent checks. |
| Canonical owner build | `InfoGeometry.Geometry.LegendreDuality` and `InfoGeometry.Lie.SplitOctonionWittChiralDualityBridge` passed the maintained selected Lake build. The final stable run completed all 9,004 scheduled jobs, with ordinary reuse of unchanged artifacts; this is not a claim that every job was freshly compiled. |
| Compiled declaration audit | All **122 owned declarations** were audited: 64 in `LegendreDuality`, 58 in `SplitOctonionWittChiralDualityBridge`. The native audit rejected unsafe/partial declarations and disallowed axiom dependencies. |
| Five changed results | Explicit native axiom inspection passed for both new derivative theorems, both new Zorn theorems and the corrected involution theorem. Their axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`. |
| Actual `src` owners | Both actual mirrored files elaborated with `-j1 -DwarningAsError=true` against the verified canonical import artifacts. This checks those source files, not an independent build of the whole `src` import closure. |
| Scoped proof-proxy gates | Both the staged gate and the fixed-baseline diff gate returned 0 for the four changed Lean files. |
| Scoped semantic-vacuity gate | Returned 0 with no error-level findings. Four warnings identify the unchanged `Coord` and `Four` type abbreviations in the two Zorn lanes. |
| Whitespace and provenance | The staged whitespace check passed. Before/after checks kept the selected source bytes, index entries, runtime identities, dependency pins, Core import and audited export artifacts stable. |

The final source hashes are recorded in the keyword inventory. Initial
development failures and the successful native run whose outer receipt
detected a source change during the lock wait were retained as separate
records. The final stable receipt supersedes neither their contents nor
their failure status. A deprecated Mathlib spelling discovered during
compilation was corrected to `_root_.sub_apply` in both source lanes before
the successful final validation.

The Core artifact is an explicit, genuinely compiled dependency of this
focused environment. The focused package does not register Core as a Lake
library, so supplemental source/artifact hashes are necessary for that
import. This is not root-package build evidence. Replayed warnings in
unchanged imported modules also remain visible in the selected build log.

### Full publication gate: failed

The unchanged full gate was invoked explicitly:

```bash
PATH="/workspace/scratch/02ef46b52a97/toolchain/lean-4.34.1-linux/bin:$PATH" \
env -u LEAN_PATH -u LEAN_SRC_PATH \
bash scripts/quality/post_build_gate.sh --full
```

It returned **1**. The observed blockers were:

1. The root `InfoGeometry.All` build failed while loading the configured
   Stacks dependency because `external_refs/Stacks/lakefile.toml` is absent.
2. The native GRH compatibility stage began fetching its independent pinned
   dependency environment and failed during cache hydration with
   `No space left on device`. The external GRH lane was not established by
   this failed attempt.
3. Disk exhaustion truncated the full-run output and the final receipt
   write. The original truncated files were retained. A separate postmortem
   records only the complete fields that survived, including the gate's
   return code 1 and unchanged source/control hashes.

The newly created partial GRH package tree was moved to temporary storage
under the shared lock. A before/after manifest verified **28,188 entries**,
including matching file contents, symlink targets and permission modes.
This preserved approximately 1.62 GB of generated data and recovered working
capacity. The existing verified dependency tree, selected compiled artifacts,
toolchain, source files, manifests and gate implementations were preserved.
The relocation does not establish a successful GRH build.

### Supplemental repository-wide static checks

After storage recovery, the six static commands from the full gate were run
sequentially under the shared lock. Their source and control hashes remained
unchanged. These results supplement the failed full run; they do not turn it
into a successful root or GRH build.

The unchanged scope, axiom and vacuity scripts use newline-delimited Git
filenames in some discovery paths. Under Git's normal quoted display, six
tracked UTF-8 filenames were missed. The supplemental processes therefore
used the supported, process-only Git setting `core.quotepath=false`. Its
displayed filename set was checked against `git ls-files -z`: all **58,105**
tracked Lean paths matched and existed. Repository Git configuration was not
changed.

The six affected paths are these three owners and their `src/` mirrors:

- `lean/InfoGeometry/Canonical/ZornVectorMatrixMöbiusAction.lean`
- `lean/InfoGeometry/Clifford/Cl11ProjectiveMöbiusBridge.lean`
- `lean/InfoGeometry/OperatorAlgebra/WittenMöbiusBraidBridge.lean`

The original full-run scope count of 58,099 remains in its log. The current
supplemental run covers all 58,105; the scripts' general filename-decoding
defect remains an infrastructure development frontier.

| Unchanged command | Observed result |
|---|---|
| `repo_lean_scope_audit.py --fail-on authoritative` | Exit 0; 58,105 tracked Lean paths. It retained 878 debt findings in 91 forensic/fixture files and reported zero findings in its `lake_package` classification. |
| `repo_lean_quarantine_audit.py` | Exit 0 under its configured policy; 83 quarantined files, with 796 retained debt findings in 76 files. This invocation does not use `--fail-on-findings`. |
| `axiom_audit.py --fail-on-gaps` | Exit 0; 29,675 files in its maintained scope, zero open `sorry`/`axiom`/`admit` gaps. This is a static source check. |
| `semantic_vacuity_gate.py --tracked . --fail-on error --fail-prefix lean/` | Exit 0; 58,105 selected and successfully scanned files, complete read coverage. There were no error-level findings under `lean/`. The report retains 75,050 heuristic warnings overall and 862 error-level findings outside that failure prefix; 36,924 warnings are under `lean/`. |
| `semantic_content_audit.py --file-prefix lean --gate` | Exit 0; 28,585 selected files under `lean/`, zero current findings and zero blocking findings. Twenty-two manifest-only quarantined modules remain reported. |
| `audit_theory.sh` | The report was generated and the outer command returned 0. It records suppressed nonzero results from its orphan, quarantine-boundary and mathless-proof subchecks, as qualified below. |

These are configured gate outcomes. The vacuity report explicitly describes
its authority as lexical heuristics, not a semantic or kernel proof. Retained
forensic debt, quarantine contents and review warnings are not being
reclassified as verified mathematics.

The original theory report identifies this task's generated
`TempFenchelZornDeclarationAudit.lean` as an orphan, separately from the ten
inherited quarantine imports. It also lists **11,883 heuristic mathless-proof
candidates**. Such candidates are not established mathematical defects:
proofs using `rfl`, `simp` or other short native terms can be fully valid.
Both proof-gap subreports record zero gaps. The supplemental report process
had no Lake on its `PATH`; it supplies no compiler/runtime verification.
The explicit native validation above supplies that evidence.

After the native checks, the generated declaration-audit input was moved out
of `lean/` with its exact source hash preserved. The original theory report
was retained. A fresh `bash scripts/quality/orphaned-check.sh` invocation
then returned 1 for `lean/NoncommutativeGaugeAndBraidedHolonomy.lean`. That
tracked file and the orphan checker are byte-identical to the stated base.
Thus the task-generated orphan is removed, while the recheck reveals an
inherited source-policy finding. This is not a compiler diagnosis of the
module's mathematics, and the module was preserved for a separate ownership
audit.

### Inherited quarantine-import boundary findings

The theory report identifies ten forbidden quarantined imports in
`lean/InfoGeometry.lean`:

| Imported module | Existing manifest classification, summarized |
|---|---|
| `InfoGeometry.Canonical.CuntzCanonicalKMSFunctional` | Missing legacy algebra infrastructure/coefficient projection. |
| `InfoGeometry.Canonical.SplitG2HodgeWedgeCharacterization` | Missing native metric-star basis-action theorems. |
| `InfoGeometry.Exploration.Symphony.Basic` | Exploratory lane outside the authoritative coverage spine. |
| `InfoGeometry.Canonical.CalabiYauGrandDualityBridge` | Depends on a quarantined Calabi–Yau owner. |
| `InfoGeometry.Canonical.OperatorObservationPrequantumBridge` | Depends on a quarantined prequantum quotient surface. |
| `InfoGeometry.Canonical.StandardSplitQuaternionCalibrationBridge` | Depends on the quarantined split-G₂ Hodge owner. |
| `InfoGeometry.Quantum.DoubleCopyBridge` | Manifest records a quotient-witness-dependent charge identity. |
| `InfoGeometry.Canonical.CheegerMullerAnalyticTorsionBridge` | Depends on a quarantined Souriau–Berry monodromy owner. |
| `InfoGeometry.Canonical.ExpectationBilinearCommutantCorrespondence` | Depends on the quarantined prequantum-observation bridge. |
| `InfoGeometry.Canonical.ChiralTorsionBridge` | Umbrella over quarantined chiral-torsion modules. |

The root umbrella, `scripts/quality/quarantine_manifest.txt`,
`scripts/enforce_quarantine_imports.sh` and `scripts/quality/audit_theory.sh`
are byte-identical to the stated base. Each import and corresponding manifest
entry was already present there. These are inherited source-policy findings;
the manifest's reasons are not fresh compiler diagnoses or proofs that the
referenced mathematics is false. No import or mathematical carrier was
removed to suppress them.

The selected Fenchel/Zorn proof boundary is verified. Full publication
readiness remains open: restore the exact missing dependencies, provide
sufficient capacity for the independent compatibility environments, and
resolve the inherited orphan/quarantine boundaries through owner-level
mathematical audits before claiming a clean whole-repository baseline.
