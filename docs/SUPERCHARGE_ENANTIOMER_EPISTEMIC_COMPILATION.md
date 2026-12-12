# Supercharge–Enantiomer Text: Epistemic Compilation

Status: source-grounded audit of the supplied proposal; not a Lean theorem packet.
Scope: the stated operator identities, the proposed 12-node cover graph, and the nearest current repository owners. No Lean source was changed during the initial audit; the later finite-dimensional bridge addition is recorded below. A targeted build of `InfoGeometry.IndexTheory.GradedFredholmWittenBridge` and its dependency cone passed; this does not verify the full proposal.

## Executive disposition

The supplied text is a mixture of (i) valid conditional finite-dimensional operator algebra, (ii) an internally consistent 12-node abstract poset with two direct contradictions in its prose, and (iii) analytic, topological, gauge-theoretic, Morse, and physical claims that do not follow from the listed algebra. The current repository does not contain one formalization of this synthesis. The nearest `SolveEtCoagula` owner is a different five-node Peirce graph in an arbitrary ring, not this 12-node poset or a Hilbert-space spectral theory.

The 12-node graph reconstructed from the 19 listed covers is acyclic, has width 4, is ungraded and non-lattice, and has `A9 ∨ A10 = A11`. Its maximal lower bounds for `{A9,A10}` are `{A3,A4,A5}`, so `A9 ∧ A10` does not exist. The claim that `A9 ∧ A10 = A3` is false. The opening identification of `A1` as top conflicts with the later node table and edges, where `A11` is the unique top.

The operator identities below are not repository-verified theorems for the proposed setup. They are consequences of explicit assumptions stated here. Crucially, the spectral projections `ΠR, ΠL` are not odd operators; only their difference `U` is odd. Thus the claim that both projections are erased as odd observables is incorrect.

## 1. Minimal operator contract

For the algebraic calculations, take a finite-dimensional Hilbert space (or a bounded-operator setting where all equations are defined), an orthogonal grading projection `P0`, and set

`Γ = P0 - P1`, `P1 = I - P0`, `Γ² = I`, `Γ* = Γ`.

Assume `Q = P1 Q P0` and let `Q† = P0 Q† P1`. Define

`H = Q†Q + QQ†`, `Q1 = Q + Q†`.

Then corner multiplication gives `Q² = (Q†)² = 0`, `Q1² = H`, and `[Q†,Q] = Q†Q - QQ† = HΓ`. The last sign uses exactly `Γ=P0-P1` and `[A,B]=AB-BA`. Also `H` is positive and commutes with `Γ`. These identities should be presented as conditional algebraic consequences, not as evidence of a physical model.

The even-part map `E0(X)=P0XP0+P1XP1` satisfies `E0(Q)=E0(Q†)=0`. For the unilateral tilt, `(P0+Q)²=P0+Q`; with `Q†` restored,

`(P0+Q+Q†)²-(P0+Q+Q†)=H`.

These are valid provided the corner, adjoint, nilpotence, and Hamiltonian assumptions above hold. `P0+Q` is generally an oblique, non-self-adjoint idempotent.

## 2. Spectral and superselection corrections

On the support of `H`, where functional calculus defines `H^(-1/2)`, set `U=H^(-1/2)Q1`. Then `U*=U`, `U²=I` on that support, and `ΓUΓ=-U`. Consequently `ΠR=(I+U)/2` and `ΠL=(I-U)/2` are orthogonal projections, exchanged by grading:

`ΓΠRΓ=ΠL`, not `ΓΠRΓ=-ΠR`.

The projections are not odd. In fact `E0(ΠR)=E0(ΠL)=I/2` on the positive support, while `E0(ΠR-ΠL)=E0(U)=0`. Under the assumed even-observable rule, the two projections cannot be distinguished by applying `E0` alone, but it is wrong to classify each projection as an odd operator annihilated by that map.

If `H` has a kernel, the inverse square root is not defined there. A pseudoinverse gives `U²` equal to the support projection, not the identity on the whole Hilbert space. In infinite dimensions, a positive operator can have spectrum accumulating at zero off its kernel; then `H^(-1/2)` is generally unbounded and its domain must be specified. The finite-dimensional or spectral-gap assumption cannot be omitted from an unqualified unitary-reflection claim.

In finite dimensions, `Hψ=0` implies `Qψ=Q†ψ=0` by positivity. In infinite dimensions, `H` is still strictly positive in quadratic form on nonzero vectors in `((ker H)⊥)`, but its spectrum there may accumulate at zero, so there need not be a uniform lower bound `H ≥ ε I` for any `ε > 0`; in that case `H^(-1/2)` is unbounded. The decomposition into harmonic vectors and images likewise needs analytic hypotheses; for Hilbert complexes, closed-range conditions distinguish ordinary from reduced cohomology.

## 3. Witten index, observables, and interpretations

The expression `Tr_(ker H) Γ` is a finite-dimensional graded zero-mode count when `Γ` preserves `ker H`. It is not invariant under arbitrary continuous changes of `Q`. In finite dimensions, it is invariant along deformations that keep the graded spaces fixed and preserve the odd square-zero/adjoint-pair structure (or, explicitly, the equal-rank condition that makes the index the fixed difference of graded dimensions). The repository's `FiniteSuperchargeIndex` owner states equal rank as a hypothesis for that dimension-difference conclusion. In infinite dimensions, an index-invariance theorem additionally needs a Fredholm complex/operator, a continuous Fredholm deformation preserving the relevant domains and grading, and a stated index. A thermal supertrace requires its own trace-class hypotheses.

The two elements `H` and `HΓ` are even, but they do not in general generate the full even observable algebra: degeneracies allow additional even operators within each parity sector. Nor does an even-observable postulate follow from the operator algebra itself; it is a separate superselection assumption.

Claims about Morse critical points, instanton tunneling, gauging, spin-statistics anomalies, BRST realization, or physical localized enantiomers require additional geometric, analytic, and physical structures. They are not consequences of the displayed finite-dimensional identities.

## 4. Independent reconstruction of the proposed poset

Let the relation be generated by exactly the listed edges:

- `A0→A1,A2`
- `A1→A3,A4,A5`; `A2→A4,A5,A6`
- `A3→A7,A9`; `A4→A8,A10`; `A5→A7,A8`; `A6→A7`
- `A7→A10`; `A8→A9`
- `A9→A11`; `A10→A11`

Finite enumeration of this graph confirms:

- 19 edges; none is transitively redundant; no directed cycle.
- Width 4, attained by `{A3,A4,A5,A6}`. A four-chain partition is `{A0<A1<A3<A9<A11}`, `{A2<A4<A8}`, `{A5<A7<A10}`, `{A6}`.
- The displayed rank labels are not a grading: `A3→A9` is a cover while the labels differ by 2. The unequal saturated chain lengths `A1<A3<A9` and `A1<A4<A8<A9}` also witness failure of the Jordan–Dedekind condition.
- Minimal upper bounds of `{A4,A5}` are `{A8,A10}`; they are incomparable, so no join exists.
- Maximal lower bounds of `{A9,A10}` are `{A3,A4,A5}`; these are incomparable, so no meet exists. `A3` alone is not the meet.
- `A9` and `A10` have the unique minimal common upper bound `A11`, hence `A9∨A10=A11`. Every node is below `A11`, so it is the unique top.

Strict increase of the supplied labels along every edge is a valid acyclicity certificate, but does not make those labels a graded rank function. The poset is a combinatorial object; calling it causal does not give it physical causal semantics.

## 5. Repository owner map and boundary

The relevant current owners support narrower claims:

- `lean/InfoGeometry/OperatorAlgebra/SolveEtCoagulaPeirceAporiaPoset.lean:61–118` proves complement/cut identities from an idempotent in a ring. Lines `1034–1089` define exactly five nodes, five covers, a rank-increasing relation, and acyclicity. This is not the proposed 12-node graph.
- `lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean:47–67, 72–116, 190–218` defines the Peirce corners and proves same-corner products vanish and even/odd multiplication/projection identities under an idempotent. It assumes only a ring; there is no adjoint or Hilbert-space spectrum.
- `lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Supercharge.lean:80–100` proves parity identities for the Peirce generators. Its `N₊,N₋` are ring corners, not the user’s specified `Q,Q†,H` spectral package.
- `lean/InfoGeometry/OperatorAlgebra/PeirceSpine/DefectParity.lean:34–65, 128–152` proves Peirce components of idempotency defects. These are not the proposed supersymmetric Hamiltonian identities.
- `lean/InfoGeometry/Quantum/ChiralSuperchargeWittenIndex.lean:46–97` defines chiral charges/Hamiltonian and proves an algebraic anticommutator reduction and vacuum-energy identities; it does not prove arbitrary-deformation Witten-index invariance or the proposed Hodge/spectral claims.
- `lean/InfoGeometry/Canonical/FiniteSuperchargeIndex.lean:21–58, 83–98` defines a finite square-zero supercharge pair and a kernel-dimension index; its dimension-difference result explicitly assumes equal ranks. It does not assert invariance under arbitrary deformations.
- `lean/InfoGeometry/Quantum/SUSYHilbertWittenIndex.lean:213–222, 328–339, 452–545, 558–566, 613–719` contains a bounded-operator SUSY system with odd self-adjoint charges, positive-energy Bose–Fermi equivalences, and a modeled discrete spectral sum. The spectral hypotheses (`finiteDim_level`, density, and energy labeling) are fields of `DiscreteSUSYSpectrum`; `thermalSupertrace` is defined as a `tsum` of graded eigenspace dimensions, not as an operator trace `Tr(Γ e^{-βH})`. Its β-independence theorem is consequently a conditional cancellation theorem for that supplied spectral model, not an operator-theoretic trace-class theorem or an arbitrary-deformation invariance result. This file is currently modified in the worktree/index, so these are source observations only; no fresh compile was run.
- `lean/InfoGeometry/IndexTheory/GradedFredholmWittenBridge.lean:61–69, 86–141, 343–349` proves a kernel-dimension identity for `D†D` and `DD†`, and in finite dimensions derives the dimension-difference formula. Despite the structure/theorem names, the carrier requires finite-dimensional kernels but does not state closed range or Fredholmness; `fredholmIndex` is defined as the kernel-dimension difference. Treat the arbitrary-Hilbert-space result as this algebraic kernel identity, not by itself as a full analytic Fredholm-index theorem. Its `toSUSYQuantumSystem` Witten-index equality is likewise a kernel-count bridge under the supplied carrier, not a deformation-invariance theorem.
- `lean/InfoGeometry/IndexTheory/SUSYQuantumSystemFredholmBridge.lean` constructs the existing `GradedFredholmComplex` from any finite-dimensional `SUSYQuantumSystem` and selected supercharge; it proves `D₊ = Q_i^B` by reduction and `D₋ = (Q_i^B)† = Q_i^F` using the existing adjoint theorem. Native linear equivalences identify the zero-energy bosonic/fermionic eigenspaces with the kernels of the restricted charges. It also implements `SUSYQuantumSystem.ofDirectedCharge`: for bounded `q = p₁ q p₀` under a self-adjoint orthogonal two-corner split, the grading is `p₀-p₁`, the self-adjoint charge is `q+q†`, and the Hamiltonian is `{q†,q}`, whose positivity follows from the existing SUSY owner. The resulting `N=1` system satisfies its grading and superalgebra laws; readbacks prove `Q²=H`, positivity of `H`, and `[q†,q]=HK` with the stated convention. In finite dimensions its Witten index reaches the existing complex kernel index. These are bounded algebraic results, not analytic Fredholmness or deformation invariance. The module is imported by `lean/InfoGeometry.lean`.


## 6. Claim disposition

| Claim family | Disposition |
|---|---|
| Idempotent cut and Peirce decomposition | Proved in current ring-theoretic owners under idempotence; not the full supercharge model. |
| `E₀(q)=0`, source tilt idempotence, Hermitian tilt defect equals `H` | Proved conditionally in `lean/InfoGeometry/Canonical/ChiralParitySuperalgebra.lean` (`evenPart_directed_charge_eq_zero`, `source_tilt_idempotent`, `hermitian_tilt_defect`) from the explicit orthogonal split and directed-corner hypotheses; these do not assert that `H` is nonzero. |
| `[q†,q]=HK`, `Q₁²=H` | Proved conditionally by `directed_commutator_eq_hamiltonian_mul_parity` and the bounded SUSY construction in `SUSYQuantumSystemFredholmBridge`; conventions are `K=p₀-p₁`, `[q†,q]=q†q-qq†`, and `Q₁=q+q†`. |
| Positive-support reflection and reconstruction | Conditional on support/gap/domain assumptions; projections are parity-exchanged, not odd. |
| Hodge splitting and Witten-index invariance | Require additional finite-dimensional or Fredholm/closed-range hypotheses; arbitrary-continuity claim is unsupported. |
| Thermal supertrace in `SUSYHilbertWittenIndex` | A conditional eigenspace-dimension `tsum` cancellation is present; identification with an operator heat trace and trace-class justification are absent from this owner. |
| `GradedFredholmWittenBridge` arbitrary-Hilbert-space index language | The checked statements reduce to kernel-dimension equalities; the structure does not encode closed range/Fredholmness. Do not promote the name `fredholmIndex` to analytic Fredholm closure. |
| Bounded directed-charge-to-SUSY realization | Closed conditionally in `SUSYQuantumSystemFredholmBridge.ofDirectedCharge`: under explicit orthogonal-split and directed-corner hypotheses it constructs the existing `SUSYQuantumSystem` using `K=p₀-p₁`, `Q=q+q†`, and `H={q†,q}`, with positivity inherited from the existing SUSY nonnegativity theorem. |
| Finite-dimensional SUSY-to-2-term-complex realization | Closed in `SUSYQuantumSystemFredholmBridge`: zero modes identify with restricted-charge kernels, and the Witten index equals both the Fredholm kernel index and the grading-dimension difference. This is not a deformation-family theorem. |
| Finite-dimensional graded trace cancellation | The bridge proves `Tr(K H T)=0` when bounded `T` commutes with `K` and a chosen supercharge, then specializes this to the actual bounded operator `exp(-βH)`. This is the vanishing derivative term, not yet the identity `Tr(K exp(-βH)) = Tr(K)` or an identification with the modeled spectral sum. |
| 12-node combinatorics | The listed relation has the invariants above; the claimed `A9∧A10=A3` and the `A1=top` statement are contradictions. |
| Morse, instanton, gauge/anomaly, BRST, physical enantiomer synthesis | Open interpretation/bridge debt; not consequences of the given algebra or current inspected owners. |

## 7. Recommended formalization boundary

Do not add a parallel Hilbert-space carrier: the repo already has `SUSYQuantumSystem`, its positive-energy pairing, and the `D₊,D₋=D₊†` construction. `SUSYQuantumSystemFredholmBridge` now connects an explicit directed bounded charge to that owner, then to the finite-dimensional two-term kernel-index comparison. The exact 12-node relation is formalized in `lean/InfoGeometry/Epistemology/SuperchargeEnantiomerPoset.lean`: its ancestor table is proved equal to reflexive-transitive reachability of the 19 listed covers; the resulting finite order has the stated bottom/top, is not a lattice, and its displayed height gap certifies ungradedness. The module is imported by `lean/InfoGeometry.lean`; its targeted build passes, while the aggregate check is still unverified. The checked source proves the exact width is four using the explicit four-chain partition and a four-element antichain, and now identifies the two minimal common upper bounds of `{A4,A5}` and the three maximal common lower bounds of `{A9,A10}`. Other distinct targets are analytic Fredholmness (including closed range), operator heat-trace/trace-class identification, deformation-family invariance beyond the fixed finite-dimensional grading formula, and positive-support functional calculus. Keep Morse/instanton, gauging, and physical claims as explicit open debt.

## 8. Verification record

- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.IndexTheory.GradedFredholmWittenBridge` — passed; the wrapper reported 3291 jobs and warnings in imported/target files. This is a targeted build only, not a full-repository build or proof of the larger proposal.
- `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/IndexTheory/SUSYQuantumSystemFredholmBridge.lean` — passed; owner hashes were unchanged before/after.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.IndexTheory.SUSYQuantumSystemFredholmBridge` — passed; target built at 3292/3292 jobs, with pre-existing warnings in dependencies.
- After adding the directed-charge adapter and importing this module into `lean/InfoGeometry.lean`, `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/IndexTheory/SUSYQuantumSystemFredholmBridge.lean` — passed.
- The updated targeted build `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.IndexTheory.SUSYQuantumSystemFredholmBridge` — passed at 3294/3294 jobs; only the previously recorded dependency warnings appeared.
- `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry.lean` — initially reported a missing `.olean` for `InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge`. I repaired the finite projector-kernel argument in that untracked source; exact-path elaboration passed, and its targeted Lake build passed at 9452/9452 jobs. This repairs that dependency but does not establish the whole aggregate.
- The latest exact aggregate check, after the SUSY heat-supertrace target passed, stops at missing `OAI.GroupTheory.BooneHigman.TwistedSimplicity.olean` under `external_refs/homotopy-hypothesis-lean4/.lake/build/lib/lean`. Its source is available in the separately configured `external_refs/openai-math/lean` tree, and `lake build OAI.GroupTheory.BooneHigman.TwistedSimplicity` passed at 8925 jobs; however, the aggregate resolver still requests the distinct HomotopyHypothesis build path. No full aggregate build is claimed.
- Targeted builds of the next missing imported modules, `InfoGeometry.Topology.ParafermionIdentityRealization` and `InfoGeometry.Canonical.Cl55MasterParityOddnessBridge`, passed (the latter at 9417/9417 jobs). A subsequent exact aggregate check did not finish within 600 seconds while other Lake builds were active; no aggregate green claim is made.
- A full `lake build InfoGeometry` was previously attempted and timed out after 600 seconds while processing the large aggregate; no full-aggregate green claim is made.
- Added only the `InfoGeometry.Epistemology.SuperchargeEnantiomerPoset` import to `lean/InfoGeometry.lean`; `git diff --check` passes. The module itself has a passing exact-path check and targeted build as recorded below.
- `#print axioms` for `ofDirectedCharge`, its `K/H/Q` readbacks, `Q_sq`, the adjoint commutator, `H_IsPositive`, and the finite-dimensional Witten/Fredholm bridge — only `[propext, Classical.choice, Quot.sound]`.
- Added `wittenIndex_eq_trace_grading` to `SUSYQuantumSystemFredholmBridge`: in finite dimensions, the zero-mode Witten index equals the ordinary trace of the grading involution, by composing the existing dimension-difference and grading-trace theorems. Exact-path Lean check and targeted build passed; this remains a fixed finite-dimensional trace identity, not an operator heat-trace or trace-class theorem.
- Added `thermalSupertrace_eq_trace_grading`: for finite-dimensional `ℋ` and a supplied `DiscreteSUSYSpectrum`, the spectral-dimension thermal supertrace equals the ordinary grading trace. Exact-path Lean elaboration passed; the updated targeted Lake build (including the subsequent finite-dimensional cancellation lemma) passed at 3294/3294 jobs with an unchanged source hash. This does not identify the model `tsum` with `Tr(K * exp(-βH))`.
- Independent read-only review accepted both finite-dimensional trace readbacks: the spectrum theorem correctly retains `[NeZero n]`, while the grading-trace result is only asserted for finite-dimensional `ℋ`; no heat-operator trace identification is claimed.
- Added `trace_grading_hamiltonian_mul_commuting_end_eq_zero`: for finite-dimensional `ℋ`, `Tr(K H T)=0` if `T` commutes with `K` and a selected `Qᵢ`. Exact-path Lean elaboration and the targeted locked Lake build both passed; the target completed at 3294/3294 jobs with source SHA-256 `3e463becaacddf489fa6853fd92aed65c14b702976084c5eb38dad11240d6b4c` unchanged across the build. This supplies a bounded algebraic cancellation rung, not a heat-operator construction.
- Independent read-only audit accepted the cancellation proof: the `Qᵢ` anticommutation signs and `T` commutation hypotheses suffice for the cyclic-trace argument and `H=Qᵢ²` factorization; no heat-operator claim is made.
- Added `trace_grading_hamiltonian_mul_heat_exp_eq_zero`: uses `K H = H K`, `Qᵢ H = H Qᵢ`, and Mathlib's native `Commute.exp_right` to specialize the cancellation lemma to `T=exp(-βH)`. This is the derivative-cancellation term, not by itself the heat-supertrace equality.
- Added `operatorHeatSupertrace_hasDerivAt_zero`, `operatorHeatSupertrace_const`, and `operatorHeatSupertrace_eq_wittenIndex`: differentiates the actual bounded-operator trace, applies the cancellation result over all real β, proves constancy by `is_const_of_deriv_eq_zero`, then evaluates at β=0 and uses the finite-dimensional grading-trace identity. Exact-path Lean check passed; the targeted locked Lake build passed at 3307/3307 jobs. A fresh `#print axioms` check reports only `[propext, Classical.choice, Quot.sound]` for all three declarations; source SHA-256 `f071daa01c577a458ebf62d7d8772fc4eeb7bd8c335aa27196c3d14fc7824716`. This proves the bounded finite-dimensional operator heat supertrace equals the fixed zero-mode Witten index. It does not identify the separate spectral-dimension `thermalSupertrace` `tsum` with the operator trace, and it establishes no infinite-dimensional trace-class or Fredholm theorem.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.ChiralParitySuperalgebra` — passed; the owner source SHA-256 was unchanged across the build. Its `evenPart_directed_charge_eq_zero`, `source_tilt_idempotent`, `hermitian_tilt_defect`, and `directed_commutator_eq_hamiltonian_mul_parity` report only `[propext]` under `#print axioms`.
- `python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Epistemology/SuperchargeEnantiomerPoset.lean` — passed; exact-path elaboration of the new 12-node order module.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Epistemology.SuperchargeEnantiomerPoset` — passed at 730/730 jobs; source SHA-256 was unchanged across the build.
- A scratch `#print axioms` check for reachability, exact width, and the two no-lattice-pair results — only `[propext, Classical.choice, Quot.sound]`.
- Independent review accepted the graph and width proof; the width review checked source SHA-256 `aee626c6465154d9941f900514c8e15c76c8131f724168e46b0c882a518c6c8c` before the later minimal/maximal-bound readbacks were added. Those later readbacks pass the current target build and axiom checks but have not yet received independent review.
- Python hygiene check of the untracked document — passed: no trailing whitespace, NUL bytes, or malformed table rows; final newline present.
- Independent QA accepted the earlier bridge/document state before the directed-charge adapter was added; it did not review the newly added adapter.
