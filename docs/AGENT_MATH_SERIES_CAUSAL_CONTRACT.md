# Agent Math Series: canonical claims and causal development

Status: source-derived intake and a limited Lean implementation.

The upstream catalog calls this a twelve-repository series. The names below
are subject areas, not twelve premises in one theorem. The Python examples
provide computational interfaces and demonstrations; they do not, by
themselves, prove the corresponding mathematical laws. Lean formalization is
therefore organized by explicit carriers and maps, with unrelated branches
remaining incomparable until a structure-preserving map is proved.

## Canonical claim ledger

| Source | Exact mathematical carrier to formalize | Existing repository surface / status |
|---|---|---|
| [agent-category-theory](https://github.com/Kubo-cmd/agent-category-theory) | A category has objects, hom sets, identities and associative composition; functors and natural transformations obey their laws. A monad is an endofunctor with unit and multiplication satisfying the monad laws. | `SelfReference.AgentCategory` defines deterministic agents as objects and state/input/output maps preserving one-step transitions as morphisms. `SelfReference.AgentTraceCategory` separately defines states as objects and successful input traces as morphisms. `InfoGeometry.Categorical.AgentTraceMarkovBridge.traceMarkovFunctor` sends a finite agent's trace category to the existing finite Markov category, mapping a trace to the deterministic channel that executes it from every state; `traceKernel_append` proves composition preservation. Its `traceDistributionFunctor` composes that with the existing probability-distribution functor, and `pushforward_traceKernel_append` proves sequential probability transport. Over the same finite-state carrier, `colNondegenerate_traceKernel_iff_surjective` and `colNondegenerate_traceKernel_of_step_surjective` characterize column-non-degeneracy via state surjectivity, `traceKernel_fisher_contraction` / `traceKernel_fisher_contraction_append` prove Fisher metric monotonicity, `traceKernel_csiszar_dpi` / `traceKernel_csiszar_dpi_append` prove Csiszár `f`-divergence data processing along surjective traces and concatenation, and `colNondegenerate_traceKernel_equivariant` transports non-degeneracy under equivariant group actions (smooth manifold / continuous-state Fisher bridges remain open). `BirkhoffMarkovKernelBridge.actionKernelFunctor` sends any monoid action on a finite type to its deterministic-kernel functor into `FinStoch`; it captures action channels, while general stochastic arrows need not be reversible. `SelfReference.AgentMemoryWriter` formalizes the upstream append-only memory computation with Mathlib's `Writer` over `FreeMonoid`; the native `LawfulMonad` instance supplies its monad laws, and `remember_order` proves the order of sequentially recorded entries. `SelfReference.AgentCategoryPythonPort` maps the pinned Python `MaybeMonad` operations to `Option`, proving bind identity/associativity, map agreement, and the `is_just`/`is_nothing` branch laws without caller-supplied premises. The correspondence uses `None` as absence; Python `None` payloads are not distinguished from absence by this model. The script's endpoint-only `NaturalTransformation` validation is formally exhibited as insufficient for categorical naturality: `endpoint_validator_accepts_nonnatural_component` proves an unconditional S₃ one-object-category witness where identity-functor endpoints pass but the naturality square fails. The raw component is not asserted to be a `NatTrans`. Python runtime refinement is not claimed. |
| [agent-lie-groups](https://github.com/Kubo-cmd/agent-lie-groups) | A Lie group is a group object in smooth manifolds; a smooth action is a homomorphism into smooth self-maps. For an agent symmetry, the action must commute with each transition. | `InfoGeometry.Lie.AgentLieGroupsSO2` formalizes the exact SO(2) angle matrix, proves it belongs to `Matrix.specialOrthogonalGroup`, proves `rotation_add`, and constructs `rotationHom`. The new `rotation_two_pi` and `rotationHom_period_two_pi` theorems prove the exact (2\pi)-periodicity; `rotationHom_not_injective` proves the angle parameterization has nontrivial kernel. `SelfReference.AgentSymmetryTopology` separately proves finite action/equivariance and induced reachability-topology homeomorphisms. |
| [agent-representation-theory](https://github.com/Kubo-cmd/agent-representation-theory) | A representation is a homomorphism from a group to invertible linear maps (or, equivalently, a compatible group action on a module). For arbitrary state types, the valid generalization is a permutation representation `G →* Equiv.Perm State`. | `SelfReference.AgentRepresentation.statePermutationRepresentation` packages Mathlib's `MulAction.toPermHom`; its trace endpoint compatibility follows from the one-step equivariance theorem. `cyclicRegularMatrix` is the pinned Python entrypoint's cyclic regular representation over exact `ℚ` zero/one matrices: rows are outputs, columns are inputs, and `M_g[i,j]=1` iff `i=g+j` in `ZMod (n+1)`. Owned theorems prove identity, multiplication in the stated order, and trace `n+1` at the identity and `0` elsewhere. `symmetricNaturalMatrixRepresentation` is the pinned source's deterministic natural permutation matrix, represented by Mathlib's `permMatrixHom` so that row `σ j`, column `j` is `1`; its entry, multiplication, and fixed-point trace laws are proved, with an exact S₃ transposition trace fixture. The Lean family is stated for arbitrary finite `Fin n`; the Python implementation's enumeration is bounded to `2 ≤ n ≤ 8`, and no runtime refinement, irreducible decomposition, or synthetic observation/hash representation is claimed. |
| [agent-knot-theory](https://github.com/Kubo-cmd/agent-knot-theory) | Knot/link types are equivalence classes under ambient isotopy; braid generators satisfy the braid relations, and invariants must be invariant under the relevant equivalence. | `InfoGeometry.Categorical.AgentKnotTheory.PythonPort` formalizes the pinned script's adjacent `sigma` generator words as Artin braids and proves writhe equals exponent sum for those generated words. The new `pythonRawLinkingNumber` matches the source's crossing-pair filter and integer `sum(signs) // 2`; its explicit single-crossing examples give `+1 // 2 = 0` and `-1 // 2 = -1`, exposing asymmetric raw-data behavior. This function is not promoted to a topological linking invariant or a closed-link construction. `pythonSimplifyGenerators` models the source's adjacent inverse-pair deletion and proves that a singleton generator is dropped by the Python loop boundary; this is source behavior, not a valid general braid-group simplifier. `PythonBraidState.isTrivial` formalizes the source's empty-crossing-list predicate; `python_isTrivial_rejects_identity_word` proves that it rejects a positive generator followed by its inverse although the Artin braid evaluates to the identity. This is a finite source-behavior counterexample, not a topological triviality test. Geometric crossing number, closure component handling, and other knot/link predicates remain unported. |
| [agent-tqft](https://github.com/Kubo-cmd/agent-tqft) | A TQFT is a symmetric monoidal functor from a specified cobordism category; the pinned Python source instead exposes finite manifold/cobordism records and guarded data operations. | `InfoGeometry.Categorical.AgentTQFT.PythonPort` formalizes record union/composition outcomes, reverse/tensor data, and nonnegative array-dimension arithmetic. It proves the source `agent_loop` call fails its endpoint guard and that reversing twice appends `**`. It now also proves the general column-vector matrix-composition order (`second * first`) and an unconditional rational 2×2 witness where that differs from the Python `check_functoriality` product (`first @ second`). This is an operand-order audit, not a claim that every runtime check fails: NumPy map generation, name-keyed caches, Python hashing, and approximate `allclose` are excluded; nonsquare compatible maps can additionally make the reversed NumPy product shape-invalid. The record carriers preserve source fields and structural equality, not Python mutation or formatted `ValueError` messages. The owner does not claim a categorical cobordism composition, TQFT functor, or topological invariant. Existing `AtiyahTQFTCobordismBridge` and `TQFTCobordismKasparovIndex` are separate mathematical owners and do not supply this Python runtime's missing laws. |
| [agent-operad-theory](https://github.com/Kubo-cmd/agent-operad-theory) | An operad consists of arity-indexed operations, symmetric-group actions, a unit, and associative equivariant substitution. | The root and isolated `src/` owners (`lean/InfoGeometry/Categorical/AgentOperad.lean` and `src/InfoGeometry/Categorical/AgentOperad.lean`) preserve their respective shared-context clone syntax and provide `SlotTree` grafting on dependent-sum input slots. Both also have the bundled finite-set operad and concrete endomorphism instance, plus a `Fin n` frontend with unary unit, permutation action, finite-sum cardinality, numbering equivalence, and associativity/equivariance laws. `finSigmaSlotsEquiv` is now defined computably via Mathlib's `finSigmaFinEquiv` (with `noncomputable` removed from `finSigmaSlotsEquiv`, `finArityGraftSlotsEquiv`, and `finArityGraftNumbered`, and computable readout lemmas `finSigmaSlotsEquiv_apply` and `finSigmaSlotsEquiv_one`), and `finArityGraftNumbered_equivariant` proves equivariance for the induced total-arity equivalence; the pinned Mathlib source tree (`.lake/packages/mathlib/Mathlib`) has no generic Operad interface to adapt to; the existing finite-set symmetric operad is the operative abstraction. Related operadic homology owners are separate. |
| [agent-homotopy-type-theory](https://github.com/Kubo-cmd/agent-homotopy-type-theory) | Identity types are Lean equality types; higher identity structure requires iterated identity types. Univalence is an additional axiom/principle, not Boolean path comparison. | `InfoGeometry.Categorical.AgentHomotopyTypeTheory.PythonPort` formalizes three exact finite data behaviors of the pinned script: direct `can_reach` lookup returns false for 0→2 even though stored entries 0→1 and 1→2 are present; the “equivalence” routine accepts a chain and fork with equal point/path counts although they are not directed-graph isomorphic; and its path-induction routine returns true after base checks even when the supplied property fails on a stored non-reflexive edge. These are implementation counterexamples, not results about Lean identity types, HoTT univalence, or path induction. Existing directed-path and agent-trace owners remain distinct mathematical constructions. The owner proves no higher-inductive construction and no Python runtime refinement. |
| [agent-topos-theory](https://github.com/Kubo-cmd/agent-topos-theory) | A topos requires finite limits, exponentials, and a subobject classifier; its truth values form a Heyting algebra. | Topos-related owners exist under `InfoGeometry.Categorical.InfinityTopos` and `Omega.Topos`. `InfoGeometry.Categorical.AgentToposPythonPort` separates the exact-rational `[0,1]` classifier after clipping from unrestricted rational belief storage with default `1/2`; it proves overwrite/lookup laws, the endpoint characterization of the script's excluded-middle check, and that `max (1-x) y` fails Heyting residuation. Its finite object cardinality formulas and dictionary-backed partial maps model the source records. `pythonPullback_singleton_projection_mismatch` computes that the simplified pullback projection returns `none` where the singleton identity map returns `some 0`; this is an implementation-output comparison. A categorical pullback universal property remains a separate theorem. The source-to-owner mapping is pinned to commit `cb75862c94c653341902f367fe0abce3ddf8089a`. |
| [agent-sheaf-theory](https://github.com/Kubo-cmd/agent-sheaf-theory) | A sheaf is a contravariant functor on opens satisfying restriction identity/composition and local existence/uniqueness gluing. | Sheaf and sheafification owners exist under `Omega.Topos` and `proofs/`. `SelfReference.AgentTaskSheaf.taskProofPresheaf` specializes Mathlib's dependent-function sheaf to the existing `taskFunctor` fibers `PLift (Task s)` over the reachability topology, under explicit one-step preservation. Its section theorem identifies nonempty local sections on an open exactly with pointwise task proofs there; its reachable-cone theorem identifies local inhabitation at the least open neighborhood of `s` exactly with `Task s`. Its global-section theorem characterizes a global proof. The actual Mathlib sheaf condition gives unique local-to-global gluing. The new `taskProofPresheaf_symmetry_sections_equiv` identifies section types over an open and its symmetry preimage; `taskProofPresheaf_symmetry_sections_restrict` states compatibility with restriction, with nonemptiness transport as a corollary. The symmetry-presheaf additions and their axiom audit pass the locked Lake build on 2026-12-04; see the Lean axiom report for their foundational dependencies. A count returned by a heuristic is not sheaf cohomology without a defined cochain complex and proof. |
| [agent-information-geometry](https://github.com/Kubo-cmd/agent-information-geometry) | For a regular statistical family, the Fisher metric is the score covariance / expected information; KL divergence and its Hessian require stated regularity and coordinates. | `InfoGeometry.Probability.GaussianDualFlatPythagorean` proves the centered real multivariate Gaussian KL three-point identity and identifies its cross term with Fisher–Rao orthogonality on positive-definite covariance matrices. `InfoGeometry.Categorical.AgentInformationGeometry.PythonPort` proves the exact-rational equal-unit-variance formula and its triangle-inequality failure at means `0,1,2`; it also formalizes the source's finite rational covariance-weighted mean update, its matrix-row contraction, and its fixed-gradient composition law. Gaussian fitting, SciPy/NumPy success conditions, and floating-point runtime refinement remain separate implementation claims. |
| [agent-memory-topology](https://github.com/Kubo-cmd/agent-memory-topology) | Its README describes a finite embedding point cloud, Vietoris–Rips proximity complexes as scale increases, and a separate provenance graph of bitemporal relations. The Lean target must keep those carriers distinct. | `SelfReference.AgentMemoryTopology` formalizes bitemporal transition records, including a fixed-query visible-trace predicate whose soundness theorem recovers an actual execution trace. At fixed world and knowledge times, these traces form a category; forgetting timestamps/provenance defines a functor to the ordinary execution-trace category, and composition with the invariant-proof functor gives the corresponding Curry–Howard task functor. The owner also formalizes execution-reachability and fixed-query bitemporal topologies, bounded-horizon singular-homology persistence, and a separate finite metric-memory Vietoris–Rips filtration with simplicial-homology persistence from its face-poset nerve. For the finite point cloud, `memoryRipsDiameter` bounds every pairwise distance; above that bound, `memoryRipsComplex_faces_of_diameter_le` identifies faces with all nonempty vertex subsets, while `memoryRipsFacesOfCardinality_ncard_of_diameter_le` proves that the `n`-simplex layer has exactly `Nat.choose vertices.card (n + 1)` faces; `memoryRipsFacePosetOrderIso_of_diameter_le` proves the tail face posets are order-isomorphic via the identity on subsets. `memoryRipsFaces_insert_vertex` decomposes the enlarged face set as the union of the old faces and the inserted vertex star; `memoryRipsComplex_mono_vertices` and `memoryRipsFiltration_vertex_inclusion` give the corresponding natural map of the full scale-indexed complex filtration, so vertex insertion commutes with scale growth; `memoryRipsFiltration_vertex_inclusion_comp` proves coherence for two nested insertions. `memoryRipsFacePosetDiagram_vertex_inclusion_comp` also proves staged-update coherence at the face-poset level. The face-poset inclusion and its nerve induce a natural transformation of the full integer homology persistence modules, and `memoryRipsFaceNerveHomology_vertex_inclusion_comp` proves that these homology updates compose coherently. For two encodings on the same vertex set with pointwise displacement at most `ε`, `memoryRipsComplex_mono_encode_perturbation` gives the Rips inclusion at scale `r` into the other complex at `r + 2ε`; `memoryRipsFiltration_perturbation` lifts these maps naturally to scale-shifted filtrations in both directions, and `memoryRipsComplex_perturbation_roundTrip` proves their round-trip maps equal the ordinary inclusion at the combined `4ε` shift. The complex and homology persistence modules satisfy the interleaving round-trip law; a bottleneck/Wasserstein stability theorem and an incremental barcode algorithm remain open. The separate `AgentMemoryBottleneck` owner proves mathematical diagonal-augmented matching properties; it does not match the upstream Python `compare`, which filters finite coordinates, sorts persistence lifetimes, pads the shorter list with zeroes, and averages absolute deviations. `SelfReference.AgentMemoryPythonPort` formalizes selected deterministic data semantics but not the NumPy/Ripser computation or Python-runtime refinement. For a nonempty point cloud, `memoryRipsFacePoset_terminal_of_diameter_le` proves the full vertex set is terminal in the preorder category whose nerve defines this simplicial model; related owners prove connectedness, `H₀` identification, geometric realization equivalences and diameter-tail contractibility. The finite metric landmark selector and scale-shifted compression theorems are formalized separately below. No embedding is inferred from execution traces. |
| [agent-wasserstein-geometry](https://github.com/Kubo-cmd/agent-wasserstein-geometry) | (W_p) is the infimum of transport cost over couplings of probability measures, with moment and metric hypotheses. | Optimal-transport owners exist under `InfoGeometry.OptimalTransport` and related physics modules. `InfoGeometry.Categorical.AgentWassersteinGeometry.PythonPort` formalizes the pinned Python routine's fixed-shape rational default-weight branch: it returns uniform input weights in the field named `barycenter`, while `positions` is the coordinatewise arithmetic mean of the stacked, common-truncated samples. Its two-state example at positions 0 and 4 returns weights (1/2,1/2) and position 2, proving an output-field mismatch with no caller-supplied hypotheses. The owner now also models the explicit `_validate_weights` path over exact rational lists, including source-ordered length, negative-entry, and nonpositive-total errors; its unconditional outcome theorem proves every successful normalized list sums exactly to one, with concrete nonuniform and rejection fixtures. Rationals exclude NaN/infinity, so the Python finiteness check and binary floating-point runtime are outside this model. These are deterministic data semantics, not a Wasserstein barycenter/minimizer theorem, general OT result, or NumPy runtime-refinement theorem. A numerical transport plan is evidence for an instance, not the general Kantorovich theorem. |

The Wasserstein entrypoint's `geodesic` and `displacement_interpolation`
methods compute an optimal plan but then discard it and use coordinatewise
affine interpolation. `pythonLinearInterpolation` and its zero/one endpoint
theorems formalize that exact finite rational formula; `pythonGeodesicState`
indexes the ideal rational `linspace` path and proves its initial and final
states. These are not optimal-transport geodesic or McCann-interpolation
theorems, and NumPy `linspace` floating-point equality/runtime behavior is not
modeled. The Lean carrier specializes to equal row/column shapes; the
displacement method's target-row truncation and unequal-shape behavior are not
included. The methods' input validation and transport-plan feasibility remain
separate implementation stages.

The trace-category owner now has an explicit representation-theoretic bridge:
`traceStateEndomorphismRepresentation` maps the monoid of input lists to the
opposite monoid of state endomorphisms. The opposite is required by the actual
execution order and Mathlib's convention `f * g = f ∘ g`; the accompanying
`traceStateEndomorphism_append` proves the order law directly from
`runInputs_append`. This representation makes no invertibility or faithfulness
claim. `traceStateEndomorphismRepresentation_eq_iff` identifies its kernel
exactly: two traces have equal represented endomorphisms iff they produce the
same final state from every initial state. Its locked Lean check is queued, so
the new declarations are still pending kernel verification.

For the finite Rips branch, the owner now also proves that an `ε`-uniform
perturbation of the encoding induces scale-shifted maps of the face-poset
diagrams, and that these pass through the nerve and simplicial homology to
maps of integer-coefficient persistence modules. Both the face-poset and
homology-level round trips equal the ordinary filtration map after the total
`4ε` shift, giving the interleaving law for each barycentric nerve homology
module. `PersistenceInterleaving` now packages the two natural transformations
and both round-trip laws, and
`memoryRipsFaceNerveHomology_perturbationInterleaving` constructs this object
from an `ε`-close pair of encodings. The barcode decomposition and
bottleneck-distance stability theorem remain open. The companion owner
`SelfReference.AgentPersistenceShift` proves that scale shifts compose by
addition and that a persistence interleaving can be reversed by exchanging
its two natural transformations and round-trip laws; `#print axioms` reports
only `{propext, Classical.choice, Quot.sound}` for this construction. The
symmetry is a construction of the existing `Type`-valued record, not a
proposition about bottleneck distance or a barcode stability result.

Finite landmark selection and compression now have explicit algorithmic
contracts in `SelfReference.AgentMemoryCompression`: the metric-threshold
greedy selector is an `ε`-cover and strictly `ε`-separated, and every omitted
cloud vertex fails single-point extension of that separated set. The reusable
theorem `IsMemoryLandmarkSeparated.cover_iff_singlePointMaximal` proves that,
for any separated subset of the cloud, this single-point maximality is
equivalent to being an `ε`-cover. This is maximality, not maximum-cardinality
optimality. Its scale-shifted
face-poset and homology maps satisfy the proved retraction laws.
`memoryRipsFacePosetMap_representative_comp_faces` states that successive
representative maps and the direct composite induce the same face on every
source simplex, with the successive displacement radii summed by the triangle
inequality. The causal
poset records the selector and its maximality as vertices 80 and 81, with
dependencies from the Rips filtration, face nerve, and homology persistence;
`rips_greedy_landmark_dependencies` proves those edges are acyclic.

For a nonempty finite point cloud, the tail restriction of the face-nerve
homology persistence functor is naturally isomorphic to the constant functor
at the homology of `Δ[0]`:
`memoryRipsFaceNerveHomologyDiameterTail_iso_constant`. Its components are the
homology maps induced by the unique terminal projections, and naturality uses
uniqueness of maps into `Δ[0]`. This stabilizes the explicit face-poset nerve
model. The causal graph records this as vertex 73, downstream of the
face-nerve filtration and its homology persistence module. Vertex 74
(`ripsFaceNerveGeometricRealization`) records the geometric realization bridge
defined in `SelfReference.AgentMemoryRipsRealization`
(`simplicialComplexGeometricSpace_equiv_onFinsupp`,
`simplicialComplexGeometricSpace_homeomorph_onFinsupp`,
`memoryRipsFaceNerve_homeomorph_geometric`,
`memoryRipsFaceNerveFiltration_toTop_natIso_geometric`,
`memoryRipsFaceNerveToTopHomology_natIso_geometric`,
`memoryRipsGeometricRealization_contractible_of_diameter_le`,
`memoryRipsFaceNerve_toTop_contractible_of_diameter_le`), with incoming edges
from `pointCloudRipsFiltration` and `ripsFaceNerveFiltration` certified by
`rips_faceNerve_geometric_realization_dependencies`. The causal-poset source
uses `Fin 82` and records vertex 79 for the equivalence of task-sheaf section
types under symmetry (following vertex 78 for symmetry homeomorphisms) and vertex 75 for the intrinsically typed
beta-reduction/executable-trace correspondence (`AgentTypedLambdaReduction`) and
vertex 76 for the trace-state endomorphism representation
(`traceStateEndomorphismRepresentation`); each has a declared incoming edge
from the trace-category interface, and neither depends on the separate untyped
beta agent. Vertex 77 is the sheaf of local Curry--Howard task proofs over the
reachability topology, with incoming edges from the topology and invariant-proof
functor. Vertex 78 is the group-equivariant homeomorphism action on that
reachability topology, with incoming edges from the topology, group action,
and primitive-step equivariance. Those earlier focused builds documented
vertices 74 through 79. The current source adds vertices 80 and 81 for greedy
metric landmark selection and its single-point maximality theorem. A fresh
`SelfReference` locked Lake build passed on 2026-12-05 (9,631 jobs), including
the causal-poset and both topology/representation audit modules. The fresh
`#print axioms` output for `rips_greedy_landmark_dependencies` reports only
`propext`; the selector and maximality results report only subsets of
`{propext, Classical.choice, Quot.sound}`. Earlier job counts remain historical
and do not certify the newer vertices.

The bitemporal owner also proves conditional query transport: a visible
transition or finite visible trace remains visible at later world and
knowledge times when every record is still before its validity and retraction
endpoints. This is not unconditional monotonicity; expired or retracted
records may cease to be visible. A one-time `retractBitemporalAgentStep`
update is defined only for a record whose retraction endpoint is empty. Its
Lean theorems preserve the input and world-validity interval, retain
visibility for earlier knowledge times, and rule out visibility at or after
the retraction time. This is discrete interval semantics, not an implementation
of timezone conversion or mutable database transactions. A bulk operation on
a ledger whose records are all live sets each endpoint to the chosen time;
the resulting ledger preserves every fixed-ledger path for queries strictly
before that time, and has only reflexive reachability at or after it. Thus its
induced query topology is discrete after retraction.

There is an important carrier distinction in the reachability layer:
`BitemporalReachable` existentially quantifies over all interval records, so
each ordinary input trace can be lifted using records whose intervals start
at zero and have no upper endpoint. The new
`bitemporalReachable_iff_traceReachable` theorem therefore identifies
query-indexed existential reachability with ordinary execution reachability,
and `bitemporalReachabilityTopology_isOpen_iff` proves their topologies have
the same opens. The complementary `BitemporalLedgerReachable` relation now
requires every witness record to belong to an explicit ledger; its
reflexivity, transitivity, forgetful soundness, and conditional persistence
when all ledger records remain live are proved, and
`bitemporalLedgerReachabilityTopology` is continuous under forgetting to
ordinary reachability. Fixed-ledger paths are also homs in a category whose
objects retain the query and ledger; inclusion into the unrestricted visible
trace category is faithful because it retains each record list, and the
Curry–Howard task functor restricts along that inclusion. A query-advance
functor transports ledger arrows when each ledger record remains valid and
unretracted at the later world/knowledge times.
For fixed query times, `bitemporalLedgerReachable_mono_of_ledger_subset`
proves that every path survives inclusion of the available ledger;
`bitemporalLedgerOpen_mono_of_ledger_subset` proves that open sets for the
larger-ledger topology are open for the smaller-ledger topology; and
`continuous_id_of_ledger_subset` packages this as continuity from the old
ledger space to its extension. This is static ledger inclusion. The owner also
defines `bitemporalLedgerStreamPrefix`, proves prefix inclusion and resulting
reachability/continuity maps, and packages those maps as a `TopCat` diagram.
Applying Mathlib singular homology yields an integer-coefficient homology
persistence module. This append-only value stream still does not distinguish
duplicate records by stable IDs or apply retraction events. Separately, the
owner now defines `IdentifiedBitemporalAgentStep` and an append/retract event
carrier; replay preserves ledger length under retraction, increments it under
append, preserves the stable-ID sequence under retraction, appends the new ID
under append, preserves unique IDs across retractions, and preserves unique IDs
on append when the new ID is fresh. The finite event-prefix theorem therefore
preserves ID uniqueness when every append is fresh at its replay point.
Replaying the same retraction is idempotent. Separately, the bulk-retraction
topology has a proved continuity map from the original topology to the
retracted topology for historical queries, and the reverse identity map at or
after retraction when the new topology is discrete. The event-indexed theorem
`continuous_id_of_bitemporalLedgerEvent` proves the one-step arrow law:
append gives continuity from the old topology to the updated topology, while
retraction gives continuity in reverse. `BitemporalLedgerEventVertex` and
`BitemporalLedgerEventEdge` form an event-indexed quiver whose arrows retain
the event equation and induced direction. The quiver map assigns each prefix
its fixed-query topology and each edge the continuous identity map.
`bitemporalLedgerEventTopologyDiagram` extends this map to Mathlib's path
category, so any composable mixed-direction path is mapped to the corresponding
composite in `TopCat`. Composing with Mathlib singular homology gives
`bitemporalLedgerEventHomologyDiagram`, a functor to abelian groups with
integer coefficients. Additionally, `SelfReference.AgentMemoryTopology` now
provides deterministic finite-log replay `replayBitemporalLedgerEvents`
(`replayBitemporalLedgerEvents_nil`, `replayBitemporalLedgerEvents_append`,
`bitemporalLedgerEventPrefix_eq_replay_ofFn`, `BitemporalLedgerLogFresh`,
`replayBitemporalLedgerEvents_preserves_unique_ids`), record- and ledger-level
historical query preservation strictly before retraction time `t`
(`retractIdentifiedBitemporalStep_visible_before`,
`bitemporalTraceAt_retractIdentified_preserves_before`,
`bitemporalLedgerReachable_retractIdentified_preserves_before`,
`continuous_id_of_retractIdentifiedBitemporalLedger_before`,
`bitemporalLedgerReachabilityTopology_retractIdentified_eq_before`),
ID-targeted exclusion and discrete collapse at or after `t`
(`retractIdentifiedBitemporalStep_not_visible_at_or_after`,
`retractIdentifiedBitemporalStep_visible_iff_of_ne`,
`bitemporalTraceAt_retractIdentified_excludes_id_at_or_after`,
`bitemporalLedgerReachable_retracted_all_iff_eq_of_events`,
`bitemporalLedgerReachability_collapse_discrete_of_events`), and the
mixed-direction `Paths (BitemporalEventStep A events)` zigzag functors into
`TopCat` and singular homology (`bitemporalEventZigzagTopologyDiagram`,
`bitemporalEventZigzagHomologyDiagram`) together with unconditional
pre-retraction arrow isomorphisms (`bitemporalEventZigzag_retract_isIso_before`,
`bitemporalEventZigzag_retract_homology_isIso_before`). The current 82-vertex
causal-poset owner preserves nodes `0..79` and adds vertex `80` for greedy
metric landmark selection and vertex `81` for its maximality consequence.
An earlier poset version used vertex 72 for the encoding-perturbation
interleaving; the current version preserves vertices 0 through 79.
Its direct dependency edges from the metric filtration, face-poset nerve, and
homology persistence node are kernel-checked in
`rips_homology_perturbation_interleaving_dependencies`.
The generic trace-preimage transfer lemma now lifts the record-level fact
that retraction preserves inputs and only removes visibility to whole traces.
For an identified ledger, it proves that every path in the post-retraction
record projection is also a path in the original projection. Consequently,
the identity map from the post-retraction topology to the original topology
is continuous at every fixed world/knowledge query; the result does not assume
that the query lies after the retraction timestamp. This is a one-event topology map; arbitrary event-stream paths are represented
by the path-category diagrams above. No barcode decomposition, interval
classification, or upstream Python implementation compatibility theorem is claimed.
The locked Lake build of `SelfReference.AgentMathCausalPoset`,
`SelfReference.AgentRepresentationAudit`, and
`SelfReference.AgentSeriesBoundaryAudit` succeeds (9,606 jobs, exit 0), and
`opengauss_screener.py` passes with 0 traps on those files. All newly wired
R1, R2, and M6 poset `#print axioms` entries depend only on subsets of the
permitted foundational trio `{propext, Classical.choice, Quot.sound}`
(`replayBitemporalLedgerEvents` uses no axioms;
`rips_faceNerve_contractible_dependencies`,
`bitemporal_event_replay_collapse_dependencies`, and
`bitemporal_event_homology_zigzag_dependencies` use `[propext]`).
Earlier unscoped staged proof gate checks failed on pre-existing
worktree/index mismatches in unrelated imported sources, so no repository-wide
gate pass is claimed.
These are snapshot transformations: the earlier ledger must be retained for
historical queries. End-to-end event streams still require choosing and proving
freshness at each append. ID-specific semantic theorems relating these maps to a separately specified
persistent module, barcode or interval decomposition, and compatibility theorems
against the upstream Python implementation remain open.
The agent causal
poset now gives separate vertices to fixed-ledger reachability, its topology,
conditional persistence, its trace category, and the inclusion/task functors;
the query-advance functor is included as a downstream node, and the strict
rank proof certifies the added dependency edges are acyclic. The current
poset also has a retraction-semantics node depending on the bitemporal record
carrier and ledger-reachability layer. It covers the record-level visibility
laws, historical path preservation, and bulk-ledger topology collapse theorem.
The earlier version of `SelfReference.AgentRepresentationAudit` passed a
locked Lake build and a fresh `#print axioms` check on 2026-12-04; its audited
declarations depended only on Mathlib's permitted foundational axioms. The
latest closed-star refinement is also represented as a new node in the
65-vertex finite causal poset, with separate nodes for the vertex link
complex and the star/link decomposition. The updated
`SelfReference.AgentRepresentationAudit`
passed its locked imported-module build and fresh `#print axioms` check on
2026-12-04. The new star, coface-to-star, closed-star/link, and poset dependency
results report only `propext`, `Classical.choice`, and `Quot.sound`.

For the Rips face-poset nerve, a nonempty vertex set and a scale at least its
diameter give a connected simplicial set whose full face `memoryRipsFacePosetTop`
is terminal (`memoryRipsFacePoset_terminal_of_diameter_le`). Mathlib's
degree-zero homology augmentation identifies its `H₀` with the coefficient
group, and `SelfReference.AgentMemoryRipsHomotopy` now proves the explicit
simplicial contraction homotopy to `Δ[0]`
(`memoryRipsFaceNerve_contractionHomotopy_of_diameter_le`,
`memoryRipsFaceNerve_retraction_section_of_diameter_le`), the degreewise
homology isomorphism with `Δ[0]`
(`memoryRipsFaceNerve_homology_iso_point_of_diameter_le`), and vanishing of all
higher simplicial homology groups `0 < k`
(`memoryRipsFaceNerve_higher_homology_isZero_of_diameter_le`,
`memoryRipsFaceNerve_higher_homology_subsingleton_of_diameter_le`,
`memoryRipsFaceNerve_higher_homology_eq_zero_of_diameter_le`). `SelfReference.AgentMemoryRipsRealization` supplies the canonical geometric
realization carrier (identified with `Geometry.SimplicialComplex.onFinsupp`),
the homeomorphism from the face-poset nerve realization
(`memoryRipsFaceNerve_homeomorph_geometric`), the natural isomorphism on the
scale-indexed topological filtrations and their singular homology
(`memoryRipsFaceNerveFiltration_toTop_natIso_geometric`,
`memoryRipsFaceNerveToTopHomology_natIso_geometric`), and diameter-tail
contractibility (`memoryRipsGeometricRealization_contractible_of_diameter_le`,
`memoryRipsFaceNerve_toTop_contractible_of_diameter_le`); these declarations
and `rips_faceNerve_geometric_realization_dependencies` passed the locked Lake
build, direct locked Lean checks, and `#print axioms` audit on 2026-12-04. A
comparison between `SSet.homology` and singular homology of the realization
(`singularHomology |·|`), barcode decomposition, bottleneck/Wasserstein
stability, and general point-cloud embedding algorithms remain open. The
finite metric landmark selector and scale-shifted compression maps above do
not solve those general problems.

## Causal order

The twelve topics do not form one linear dependency chain. Their valid
cross-domain dependencies are conditional:

```text
agent transition
  ├─ trace concatenation ─ trace category ─ invariant-proof functor
  ├─ state/input maps + one-step compatibility ─ trace compatibility ─ functor between trace categories
  └─ action + one-step equivariance ─ trace equivariance ─ symmetry endofunctor
trace category + finite state carrier ─ fixed-input execution channels ─ finite Markov functor ─ probability pushforward
group action on states ─ permutation representation `G →* Equiv.Perm State`
agent transition system ─ full state/input/output-preserving morphisms ─ category of agents
memory entries ─ free-monoid writer ─ ordered log accumulation under bind
bitemporal transition records + trace execution + reachability ─ visible-recorded-trace soundness ─ bitemporal trace category ─ Curry–Howard task functor
typed lambda terms ─ intrinsic beta-step relation ─ proof-carrying agent inputs ─ executable-trace iff beta-star reachability

category theory ─┬─ representation (group action into automorphisms)
                 ├─ sheaf (opens and restriction functor + gluing)
                 ├─ operad (symmetric monoidal carrier + substitution laws)
                 └─ TQFT (cobordism category + symmetric monoidal functor)

typed operation terms ─ variable renaming + shared-context substitution ─ clone laws
SlotTree ─ distinct child slots + dependent-sum grafting + unit/associativity [direct kernel check passes]
finite slot operations ─ grafting + slot-bijection equivariance [direct kernel check passes]
finite-slot endomorphism operad ─ equivalence action + dependent-sum composition + unit/associativity/equivariance [root audit build and src lane build pass]
natural-number `Fin n` frontend ─ dependent-sum composition + chosen finite-sum numbering + induced total-arity equivariance

filtration ─ chain-complex functor ─ homology ─ persistence module
point-cloud Rips filtration ─ vertex-insertion natural transformation
probability measures + cost ─ couplings ─ Wasserstein infimum
regular statistical family ─ score covariance ─ Fisher/BKM geometry
braid relations + equivalence invariance ─ knot/link invariant
```

The agent-execution branches and the state-permutation representation are
currently given a single explicit dependency relation in Lean by
[`AgentMathCausalPoset.lean`](../lean/SelfReference/AgentMathCausalPoset.lean).
Its order is the reflexive-transitive closure of declared direct dependencies;
a rank proof establishes antisymmetry. The poset also records the dependency
from the trace category to its one-step generation theorem. Its latest
extension records the finite Markov-kernel carrier, the trace-to-channel
functor, the action conjugacy law for trace channels, and its pushforward to
probability distributions. The checked owner proves the soundness dependency
from bitemporal trace visibility to finite execution reachability. The current
poset also records the visible-trace category, its Curry–Howard task functor,
the fixed-query bitemporal reachability topology, and the continuous forgetful
map to ordinary execution reachability. The updated poset and representation
axiom audit passed a locked Lake build on 2026-12-04. The independent topology
owner check also passed; its pre-existing style and reducibility warnings are
not treated as proof errors.
The other lines are separate source-level
developments, not additional vertices or edges in this agent-specific Lean
poset. Several are proved in their own owners, as the table below records. In
particular, category-theoretic vocabulary alone does not provide the maps
needed to connect TQFT, sheaves, memory, or information geometry to an agent
transition system.

The current source extends the agent-specific poset to 82 vertices. Vertex 75
records typed beta-reachability as executable proof-carrying traces, and vertex
76 records the chronological representation of input traces by state
endomorphisms. Both have declared incoming edges from the trace-category
interface; no edge from the separate untyped beta agent is asserted. The
focused locked Lake build including the causal-poset and representation audits
passed on 2026-12-04; these results do not claim normalization or full
intuitionistic logic.
Vertex 77 connects the existing proof-valued invariant functor to Mathlib's
presheaf of local sections over the reachability topology. It proves sheaf
gluing and characterizes local/global section existence without asserting that
an arbitrary task proposition is inhabited. Vertex 78 records equivariant
homeomorphisms of reachability space; vertex 79 records the induced open-site
automorphism and natural isomorphism of local task-proof presheaves. Vertices
80 and 81 record the finite metric greedy landmark selector and the theorem
that no omitted cloud point can be added while preserving strict separation.
The fresh 9,631-job `SelfReference` build, including the sheaf, causal-poset,
compression, and representation audits, passed on 2026-12-05.

The current poset also records the vertex-insertion natural transformation as
a downstream operation of the Rips filtration. Its source theorem proves a
scale-natural inclusion of simplicial complexes when the vertex set grows;
homology-barcode update algorithms and persistence-diagram stability remain
open.

The Rips insertion carrier was audited against Mathlib's convention that a
pre-abstract simplicial complex is a downward-closed set of nonempty faces.
The former `memoryRipsVertexStar` named only faces containing `v`; that is the
coface portion of the insertion update, not a simplicial complex. It is now
named `memoryRipsVertexCofaces`, while `memoryRipsVertexStar` is the actual
closed-star `PreAbstractSimplicialComplex`, with a proof of downward closure.
The coface set embeds into that closed star, and
`memoryRipsVertexStar_faces_eq_cofaces_union_link` decomposes the closed star
into its cofaces and the nonempty faces of the link. The fresh-vertex
link itself is now also a Mathlib `PreAbstractSimplicialComplex`, with
`memoryRipsVertexLinkComplex_faces` identifying its carrier with the
nonempty part of the link set. `memoryRipsVertexCofaces_disjoint_linkComplex`
proves that the two pieces are disjoint, and
`memoryRipsVertexStar_ncard_eq_cofaces_add_linkComplex` proves their exact
finite face-count sum for finite vertex types. Since the full link includes
the empty face, `memoryRipsVertexLinkComplex_ncard_eq_link_sub_one` and
`memoryRipsVertexStar_ncard_eq_two_mul_link_sub_one` sharpen this to the
classical finite cone count `|star(v)| = 2 * |link(v)| - 1`. The insertion result is
recorded in the causal DAG as vertex insertion → link complex → closed-star
decomposition. The fresh-vertex erase/adjoin equivalence and face-count update
statements use the coface carrier. The owner file passes the locked direct command
`python3 tools/infra/run_locked_lean.py lean/SelfReference/AgentMemoryTopology.lean`;
its output includes pre-existing warnings elsewhere in the owner. The
imported audit build and new axiom entries passed for the preceding
closed-star causal-poset node. The expanded link-complex refinement and DAG
also pass the locked `SelfReference.AgentRepresentationAudit` build and fresh
`#print axioms` check on 2026-12-04; the new declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The disjointness, finite-count,
and cone-count lemmas have now passed the same locked imported build and axiom
audit. These face-count and carrier decomposition results do not yet give
Betti-number or barcode updates.

The next scale-compatible refinement proves that the full link face sets,
their nonempty `PreAbstractSimplicialComplex` carriers, and the closed stars
are monotone in the Rips cutoff (`memoryRipsVertexLink_mono`,
`memoryRipsVertexLinkComplex_mono`, and `memoryRipsVertexStar_mono`). It also
proves link and closed-star inclusion under old-vertex growth, then combines
both orders in `memoryRipsVertexLinkComplex_mono_vertices_scale` and
`memoryRipsVertexStar_mono_vertices_scale`. This gives filtration-level
compatibility for both pieces of the insertion decomposition across scale and
vertex-set changes. It does not induce a barcode formula
by itself; that still requires a homology-level statement and a
persistence-diagram carrier. The owner file check passes with pre-existing
warnings. The locked `SelfReference.AgentRepresentationAudit` build and fresh
axiom audit pass for the latest joint-monotonicity additions; all eight scale
and vertex monotonicity lemmas depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The scoped staged proof gate reports
inconsistent active-index snapshots in unrelated imported Lean files that
have staged/worktree changes, so that gate does not pass and is not represented
as a clean closure.

At scales covering the full finite cloud, the insertion formula now has a
closed f-vector specialization. `memoryRipsDiameter_mono_vertices` transports
the cutoff bound to a subcloud;
`memoryRipsVertexLink_cardinality_ncard_of_insert_diameter_le` identifies the
link's `n`-vertex layer with all `n`-subsets of the old cloud; and
`memoryRipsFacesOfCardinality_ncard_insert_vertex_of_diameter_le` combines
these with the coface--link decomposition to recover Pascal's recurrence for
the enlarged cloud's `n`-simplex count. The companion
`memoryRipsFacesOfCardinality_ncard_insert_vertex_update_of_diameter_le`
states the incremental form directly: the new `n`-simplex count equals the old
count plus `Nat.choose vertices.card n`. This is a face-count theorem at the
complete-simplex tail, not a homology update algorithm or a
barcode theorem. The current direct owner check, locked
`SelfReference.AgentRepresentationAudit` build, and fresh axiom print complete
successfully; these four new declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

## Modular-forms intake: keep the carriers distinct

The modular-forms overview intersects several existing but separately owned
developments. `InfoGeometry.Modular.SiegelOperatorAutomorphyBridge` uses the
finite-dimensional carrier `SiegelUpperHalfSpace g` of symmetric complex
`g × g` matrices with positive-definite imaginary part, the action of
`Sp(2g, ℝ)`, and the matrix cocycle `C * τ + D`; it proves denominator
invertibility, the fractional-linear action, the imaginary-part congruence,
and the integer-weight determinant cocycle. This does not construct an
operator upper half-plane for arbitrary `C*`-algebras, a Fredholm determinant,
or an infinite-dimensional modular form.

`Canonical.OperatorModularFormsNoncommutativeBridge` has concrete
finite-dimensional carrier `Matrix (Fin n) (Fin n) ℂ`. It proves the Hermitian
imaginary-part congruence for a specified `J`-unitary block action with an
invertible denominator, separates that from the holomorphic transpose
identity for the real symplectic action, and provides counterexamples for
adjoint/transpose and left/right quotient conflations. It also proves an
operator Cayley positivity identity, the modular derivative anomaly and Serre
correction, the Connes--Moscovici commutator on a sequence-space model,
low-order Rankin--Cohen jet identities including associativity through order
two, and an algebraic punctured slash cocycle. These are finite-matrix and
algebraic results; they do not establish modular forms for arbitrary operator
algebras, Zhu trace invariance, or analytic noncommutative-torus curvature.

The repository's `FilteredGNSTomitaModularForm` names a positive sesquilinear
form on the closed domain of a Tomita operator and proves its preservation by
filtered GNS transitions. The name “modular form” here is operator-form
terminology; it is not an arithmetic automorphic form. Likewise,
`Canonical.BostConnesModularFlow` packages the scaling law on chosen arithmetic
generators, while its KMS/Bost–Connes owners concern a one-parameter operator
flow. The scaling interface alone does not establish that the supplied maps
form a one-parameter automorphism group on the whole operator algebra or arise
from a Tomita modular operator. These do not identify Tomita time with the
arithmetic `SL₂(ℤ)` action.

`Dynamics.VertexOperatorAlgebra` supplies Cuntz-algebra creation and
annihilation identities, but it does not define a VOA module trace or prove
Zhu modular invariance. The finite-dimensional Siegel owner, the operator
matrix/algebraic bridge, and Mathlib's classical modular-form APIs provide
separate starting points; no proved map currently connects those objects to
VOA trace functions or noncommutative-torus curvature. An honest next bridge
would need explicit source and target carriers, an actual
action/intertwining map, and compatibility theorems. The overview's generic
`SL₂(ℤ)` action on a fixed irrational noncommutative torus,
operator-valued determinant/automorphy factor on arbitrary `B(H)`, and global
identification of arithmetic modular forms with Tomita modular theory remain
open or require correction before formalization.

There are further hypotheses to preserve in any operator-domain extension:
the positivity congruence belongs to a specified finite-dimensional
symplectic action with an invertible denominator; it is not a theorem for
arbitrary block matrices over an arbitrary noncommutative algebra. The
fractional-linear formula and a two-sided operator-valued transformation law
also require an explicitly chosen representation/cocycle. These are separate
contracts from scalar determinant-weight Siegel forms.

The clone substitution result remains distinct from the grafting layer: its
replacement trees all read from the same external variable context. The
grafting layer uses general slot types and dependent sums. Its numbered
frontend (`AgentOperad.lean` in both `lean/` and `src/`) now uses Mathlib's
computable `finSigmaFinEquiv` for `finSigmaSlotsEquiv` (with `noncomputable`
removed from `finSigmaSlotsEquiv`, `finArityGraftSlotsEquiv`, and
`finArityGraftNumbered`, plus `finSigmaSlotsEquiv_apply` /
`finSigmaSlotsEquiv_one`) and proves equivariance for the induced total-arity
equivalence (`finArityGraftNumbered_equivariant`).
The pinned Mathlib checkout contains no separate generic `Operad` interface,
so this finite-set symmetric operad is the operative repository abstraction;
an interoperability theorem has no target interface in the current dependency.

## Split-octonion intake: reuse map and convention boundary

The circular-basis and Clifford claims in the new intake already have native
owners and must be composed through their declared coordinate maps:

| Claim | Current owner and exact scope |
|---|---|
| Levi-Civita products between the two circular halves | `InfoGeometry.Lie.SplitOctonionQuaternionCircularBasis` owns the circular coordinates and product formulas; `InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable` states the Levi-Civita formulas and explicit basis-generation witnesses in both directions. The positive-half product has coefficient `+εᵢⱼₖ`; the negative-half formula has coefficient `-εᵢⱼₖ` for this repository's `rootMinus` convention. |
| Full primal–dual Zorn product | `InfoGeometry.Algebra.primalZorn_mul_dualZorn` retains the upper-right `s • x` term, and `InfoGeometry.Algebra.zornNorm_primal_add_dual` gives the split norm. The scalar-only product formula is valid only after the relevant time/vector term vanishes. |
| Clifford action from split-octonion left multiplication | `InfoGeometry.Lie.SplitOctonionCliffordAction` proves the imaginary left-multiplication square law and constructs the induced algebra homomorphism into endomorphisms of the full eight-dimensional carrier. Its module documentation explicitly distinguishes this representation from an associative embedding of the octonions. |
| Real `Cl(4,4)` representation on a 16-dimensional carrier | `InfoGeometry.Canonical.ZornWittBorn.cl44ToZorn` and `cl44Representation` use the existing split quadratic form and Dirac spinor carrier. This is separate from the eight-dimensional imaginary Clifford action above. |
| Infinitesimal triality | `InfoGeometry.Canonical.ZornInfinitesimalTriality.bivector_triality_apply` proves the related-triple identity for the canonical real Zorn product, with the established `(spinPlus, vector, spinMinus)` order. It derives this from the native Dirac Clifford square and an endomorphism commutator; it does not assume associativity of Zorn multiplication. |
| Concrete triality-fixed derivations | `InfoGeometry.Canonical.ZornTrialityMatrixDerivations` transports selected rotation and boost combinations to native trace-zero matrix derivations and proves their two spin actions agree with the vector action. This supplies explicit nonzero examples, not a classification of the full fixed Lie algebra as `G₂(₂)`. |
| Circular polarization generation | `InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable` proves the Levi-Civita product formula and explicit basis recovery in both directions. Under this owner's `rootMinus` convention, positive-half products recover negative basis vectors with coefficient `+1`; negative-half products recover positive basis vectors with coefficient `-1`. These are basis-level generation witnesses, not by themselves a bundled surjectivity theorem for arbitrary linear combinations. |

The external draft uses another Zorn sign convention for its lower vector
block. Its ladder signs therefore cannot be copied into the native circular
owners without transporting the basis and proving the coordinate conversion.
The bounded search covered the named owners and related consumers in
`lean/InfoGeometry/{Lie,Algebra,Canonical}`. The repository already proves a
universal infinitesimal related-triple identity, a real 16-dimensional
Clifford-algebra transport, and selected triality-fixed derivations. It does
not thereby prove that the Clifford representation is faithful, identify the
entire fixed Lie algebra with `G₂(₂)`, or establish the full split-octonion
triality classification. Those stronger claims need separate contracts and
proofs against the existing carriers.

## Freudenthal contact group and spacetime boundary

The Freudenthal contact lane already has a group-level owner in
[`FreudenthalHeisenbergGroup.lean`](../lean/InfoGeometry/Exceptional/FreudenthalHeisenbergGroup.lean).
For its real charge module, `HeisenbergGroupElement` uses the full alternating
symplectic form as the central cocycle, so its group commutator is `2 * Ω`;
`BCHHeisenbergGroupElement` uses `(1 / 2) * Ω`, giving commutator `Ω`, and
the central-coordinate doubling map is proved to be a group isomorphism.
`commutator_to_positive_contact` identifies that central commutator with the
bracket in the existing positive five-graded contact carrier. This proves an
internal scalar contact translation, not a spacetime vector translation.

[`BiadditiveCentralExtension.lean`](../lean/InfoGeometry/Algebra/BiadditiveCentralExtension.lean)
now packages the arbitrary biadditive cocycle construction over additive
groups: it proves associativity, the corrected inverse, and the commutator
formula `C(x,y) - C(y,x)` without division by two. Its `darbouxCocycle` and
`darboux_commutator_eq` specialize this to a split base `P × Q` with cocycle
`β(p,q')`, whose commutator is exactly `β(p,q') - β(p',q)` over additive
groups. Root and `src/` direct Lean checks pass for this owner. The
`FreudenthalDarbouxCoordinates.lean` owner proves that the native charge
carrier is additively equivalent to the primal/dual split
`(ℝ × J) × (ℝ × J)` and that the existing symplectic form is exactly the
antisymmetrization of the scalar-plus-trace pairing; its root and `src/`
direct Lean checks pass. A separate specialization defines the half-form
cocycle and states a multiplicative equivalence with
`BCHHeisenbergGroupElement`, together with the exact commutator formula. This
new bridge is not promoted as proved yet: its fresh imported-module build and
axiom audit still require the shared Lake lock. The existing
[`CliffordMinkowskiDiracAlgebra.lean`](../lean/InfoGeometry/Canonical/CliffordMinkowskiDiracAlgebra.lean)
owner now proves that each explicitly defined `chargeConjugation * gamma μ`
matrix is symmetric in its fixed 4×4 Dirac-Pauli basis, and defines the
associated unconjugated Dirac bilinear with a proof that it is symmetric in
its spinor arguments. Separately, `DaviauBertrandSpinorLorentzLift.lean`
proves covariance of the four-component currents `electricCurrentJ` and
`axialCurrentSigma` on its eight-real-dimensional carrier under its specified
Lorentz-dilation lift. These are complementary results on different carriers:
the 4×4 `Cγ` bilinear is not yet shown covariant under that lift, and neither
owner constructs the full super-Poincaré Lie superalgebra from the bilinear.
The `D=4 → D=3` central-charge/NUT identification also remains open. In
particular, do not identify
the one-dimensional Freudenthal degree-`+2` center with the four-dimensional
Poincaré momentum carrier without an explicit equivariant map and its bracket
compatibility proof.

The separate [`Quantum/SuperPoincare.lean`](../lean/InfoGeometry/Quantum/SuperPoincare.lean)
defines `IsBPS_ShortMultiplet J ξ` by the pair of assumptions `J = 0` and
`ξ = J`; its rapidity theorem derives `ξ = 0` by substitution. It is not a
construction of the spacetime super-Poincaré algebra or an independent BPS
classification theorem.

The symmetry branch now also records the product action law: one-step
equivariance for `g` and `h` proves equivariance for `h * g`, while
`mapInputs_mul` verifies pointwise composition on input traces and
`runInputs_equivariant_mul` lifts the product law to the executed final state.
`symmetryFunctor_mul` and `symmetryFunctor_one` prove the corresponding
endofunctor equalities, explicitly reconciling the categorical endpoint
transports for dependent trace-hom types. The agent poset contains explicit
nodes and dependencies for these results. The multiplication convention is
that `h * g` acts by first applying `g`, then `h`.

At the agent-category level, complete transition equivariance gives an
isomorphism whose state, input, and output maps all come from the action.
`actionAgentMorphism_runExecution_map` specializes the general morphism law
to show that terminal states and emitted output logs transform pointwise.
The agent-specific poset records this execution theorem as depending on both
the action isomorphism and the trace category.

## Representation levels already present in the repository

The newer “elements, arrows, rays, and flows” synthesis is best read as a
sequence of distinct carriers, with only source-backed arrows shown below:

| Level | Canonical object and operation | Existing owner and exact boundary |
|---|---|---|
| Elements and reversible arrows | For a group action `G ↷ X`, the category of elements has objects `X` and arrows labelled by acting group elements; group inverses make it a groupoid. | Mathlib `CategoryTheory.ActionCategory` is already specialized in [`IdempotentGrassmannianActionGroupoid.lean`](../lean/InfoGeometry/Categorical/IdempotentGrassmannianActionGroupoid.lean) and [`StarProjectionUnitaryActionGroupoid.lean`](../lean/InfoGeometry/Categorical/StarProjectionUnitaryActionGroupoid.lean). The former proves arrows correspond to unit conjugacies and isotropy to the idempotent centralizer; the latter does the unitary/star-projection version. [`CoadjointActionGroupoid.lean`](../lean/InfoGeometry/Algebraic/CoadjointActionGroupoid.lean) supplies action functors/equivalences for linear coadjoint actions. These are existing specializations, not a new universal “agent groupoid.” |
| Directed transitions and path classes | A directed graph gives composable paths; quotienting by presented directed rewrites gives path classes/categories. Paths need not be invertible. | [`ChiralDirectedGraphHomotopy.lean`](../lean/InfoGeometry/Topology/ChiralDirectedGraphHomotopy.lean) defines paths, directed homotopy relations, and a quotient path category; [`DirectedPathMonoidTransport.lean`](../lean/InfoGeometry/Topology/DirectedPathMonoidTransport.lean) proves ordered monoid products compose and descend when the generating rewrites preserve them. This is the closest formal carrier for irreversible agent execution and causal flow. |
| Homogeneous points, rays, and charts | A transitive `G`-action identifies an orbit with `G / Stab(x)`; projective coordinates are local charts with transformation laws, not global homogeneous coordinates. | [`HomogeneousSpaces.lean`](../lean/InfoGeometry/Core/HomogeneousSpaces.lean) proves quotient homogeneity and the quotient-basepoint stabilizer statement. [`MobiusAffineChartCovariance.lean`](../lean/InfoGeometry/Projective/MobiusAffineChartCovariance.lean) proves affine chart covariance with its gauge factor. The orbit quotient and chart theorem are separate levels; no global chart equivalence is asserted. |
| Finite stochastic transport | A nonnegative matrix with row and column sums one is doubly stochastic; such a matrix is a convex combination of permutation matrices and fixes the constant-one row profile. | [`BirkhoffVonNeumann.lean`](../lean/InfoGeometry/Routing/BirkhoffVonNeumann.lean) proves `ones_vecMul_eq_one_of_doublyStochastic` and, for positive `n`, normalized-uniform probability invariance. [`BirkhoffMarkovKernelBridge.lean`](../lean/InfoGeometry/Categorical/BirkhoffMarkovKernelBridge.lean) identifies a doubly stochastic matrix as a row-stochastic endomorphism in the existing finite Markov category and proves its categorical pushforward fixes uniform mass. It identifies each permutation kernel matrix with Mathlib's permutation matrix, proves that group-action arrows on `Fin n` land in the Birkhoff polytope and preserve uniform mass, and proves `doublyStochastic_eq_convex_sum_detKernel`: every finite doubly stochastic matrix is a convex combination of deterministic permutation-kernel matrices. Together these give the finite categorical chain from reversible permutation arrows to all bistochastic transport by convex mixing. [`AgentTraceMarkovBridge.lean`](../lean/InfoGeometry/Categorical/AgentTraceMarkovBridge.lean) sends a finite agent's trace to its deterministic Markov channel, proves that an equivariant input action transforms this channel by conjugation with the state-action permutation, characterizes column-non-degeneracy via state surjectivity (`colNondegenerate_traceKernel_iff_surjective`), proves Fisher metric monotonicity and Csiszár `f`-divergence DPI along surjective traces and concatenation (`traceKernel_fisher_contraction`, `traceKernel_fisher_contraction_append`, `traceKernel_csiszar_dpi`, `traceKernel_csiszar_dpi_append`), and transports non-degeneracy under equivariant actions (`colNondegenerate_traceKernel_equivariant`). This is a finite discrete bridge; smooth manifold / continuous-state Fisher bridges and smooth volume-preserving flows remain open. [`AttentionPolarizedSinkhornBridge.lean`](../lean/InfoGeometry/Canonical/AttentionPolarizedSinkhornBridge.lean) reuses the invariant after proving column balance; its Gibbs router is row stochastic without that extra condition. [`SinkhornFoundation.lean`](../lean/InfoGeometry/Canonical/SinkhornFoundation.lean) similarly invokes Mathlib's Birkhoff decomposition under explicit column balance. Its `SinkhornCertificate` carries positive scalings and a doubly-stochastic result; it is not a general convergence theorem for Sinkhorn iteration. [`BirkhoffPolytope.lean`](../lean/InfoGeometry/Optimization/BirkhoffPolytope.lean) separately defines the polytope and a tangent-cone sum-preservation result. |
| Smooth orbit and distributional dual data | Smooth diffeomorphisms act on smooth vector fields and their algebraic duals; coadjoint orbits identify with group quotients by stabilizers. | [`ArnoldSDiffFlowErlangenClosure.lean`](../lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenClosure.lean) defines smooth vector-field Lie algebras, volume-preserving subalgebras, actions on `Module.Dual`, and orbit/quotient equivalences. Here “distribution” means the represented vector-field family or an element of the algebraic dual in the stated carrier; it does not automatically mean a Schwartz distribution or a completed topological dual. |
| Reversible–dissipative evolution | A metriplectic system combines a skew reversible map and a symmetric positive semidefinite dissipative map with Casimir conditions; its instantaneous vector field conserves energy and has nonnegative entropy rate. | [`GenericMetriplecticFlow.lean`](../lean/InfoGeometry/Thermo/GenericMetriplecticFlow.lean) proves these consequences for its explicit linear carrier; it does not prove existence of integrated ODE trajectories. [`AttentionMetriplecticFlowBridge.lean`](../lean/InfoGeometry/Canonical/AttentionMetriplecticFlowBridge.lean) instantiates dissipative data from the finite attention Fisher Hessian. Neither owner identifies this finite-dimensional system with smooth `SDiff` coadjoint evolution. |

Thus the canonical abstract picture is “objects/elements, arrows, composition,
then representations and invariants,” with geometric realizations supplied by
actions, orbit quotients, and charts. The reversible action groupoid and the
directed path category express different arrow laws. Birkhoff permutation
decomposition is a convex linear statement, not a group-action equivalence;
continuous `SDiff` orbits and finite bistochastic matrices also remain distinct.
The exact missing bridge for identifying the latter flows is a concrete
discretization or representation map together with composition/action
compatibility and a theorem preserving the relevant orbit or evolution law.
Until such a map is built and proved, those nodes are parallel branches in the
causal poset rather than edges in one chain.

## Zorn phase-space packing and operator representations

The requested position/covector packing and most of its operator consequences
were already implemented in the canonical owners; no duplicate API was added.
The native coordinate equivalence is
[`CanonicalZornWittRegularBridge.lean`](../lean/InfoGeometry/Lie/CanonicalZornWittRegularBridge.lean):
`wittZornEquiv` maps `(x, p)` to diagonal coordinates `(x 0, p 0)` and spatial
coordinates `(x 1..3, p 1..3)`, and `zornNormFun_wittZornEquiv` identifies the
reduced norm with `wittPairing`. The same file proves primal and dual
quadratic operator laws, their mixed anticommutator, the transverse square
law, a noncommutativity witness, and kernel/determinant incidence criteria in
its explicit eight-coordinate basis.

The circularly polarized split-octonion basis also has the requested
one-half-to-the-other generation theorem. In
[`SplitOctonionCircularMultiplicationTable.lean`](../lean/InfoGeometry/Lie/SplitOctonionCircularMultiplicationTable.lean),
`cartesianZorn_rootPlus_mul_rootPlus_leviCivita` writes each same-half product
as the Levi–Civita sum of negative-root basis vectors, and
`cartesianZorn_rootMinus_basis_generated_from_rootPlus` gives the three
cyclic unit-coefficient witnesses. The converse owner theorem
`cartesianZorn_rootPlus_basis_generated_from_rootMinus` has the minus sign
required by this file's convention
`rootMinus i = (ellAxis i - quaternionAxis i) / 2`. These statements are about
the Cartesian circular-root carrier and its specified `cartesianZornLinearEquiv`;
they do not identify every other `u±` convention in the repository. The
general Levi–Civita formulas and both directions are kernel-checked by the
root owner; the isolated `src/` owner now carries the same three cyclic
witnesses in both directions. Direct locked Lean checks pass for both files, and the canonical `InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable`
Lake owner-target build passes. The source-lane addition preserves its existing
declarations and multiplication convention and is covered by the `--source-lane`
Lake build (`InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable`). The scoped staged proof gate for the `src/` file reports an
imported-file index/worktree mismatch in
`lean/InfoGeometry/Clifford/Cl55WittPinAlgebraLemmas.lean`.

The associativity boundary is handled in two existing owners. The canonical
left-regular map and associator defect live in
[`Zorn/FirstQuantizedLeftRegular.lean`](../lean/InfoGeometry/Algebra/Zorn/FirstQuantizedLeftRegular.lean).
The seven-dimensional imaginary split-octonion left action already induces a
native Mathlib Clifford algebra homomorphism in
[`SplitOctonionCliffordAction.lean`](../lean/InfoGeometry/Lie/SplitOctonionCliffordAction.lean),
with domain `CliffordAlgebra leftCliffordQuadratic` (the source identifies its
quadratic form as the negative split-octonion determinant) and target
endomorphisms of the eight-dimensional split-octonion carrier. This is a
Clifford representation; the owner does not prove its kernel is zero. A
faithful embedding into `M₈(ℝ)` is impossible by dimension: the 7-generator
Clifford algebra has dimension 128 whereas `M₈(ℝ)` has dimension 64.
`SplitOctonionClifford33Soldering.lean`
proves Clifford relations for its specified six-dimensional `(3,3)` carrier;
`ZornLeftCAR.lean` and `ZornCliffordRepresentation.lean` provide further
models with different domains and carriers.

The repository also has explicit triality owners, including
[`SplitOctonionTriality.lean`](../lean/InfoGeometry/Algebra/SplitOctonionTriality.lean)
and [`CanonicalZornIntegralTrialityEquivariance.lean`](../lean/InfoGeometry/Canonical/CanonicalZornIntegralTrialityEquivariance.lean).
The new bridge [`SplitOctonionCliffordTrialityBridge.lean`](../lean/InfoGeometry/Canonical/SplitOctonionCliffordTrialityBridge.lean)
(with [`SplitOctonionCliffordTrialityBridgeAudit.lean`](../lean/InfoGeometry/Canonical/SplitOctonionCliffordTrialityBridgeAudit.lean))
constructs the internal order-3 Zorn-axis cycle `canonicalAxisCycle : CanonicalZorn ≃ₗ[ℝ] CanonicalZorn`
(preserving `zMul`, `realZornTrace`, and `canonicalDet`, and intertwining
`integralAxisCycle` via `coreToCanonicalReal ∘ integralToCoreZorn`), restricts it
to `imaginaryAxisCycle : Imaginary ≃ₗ[ℝ] Imaginary` and the Clifford algebra
automorphism `leftCliffordAxisCycle`, proves covariance of
`splitOctonionLeftCliffordRepresentation`
(`splitOctonionLeftCliffordRepresentation_axis_covariant`), relates 8D
`ZornMatrix ℝ` Dirac gamma action `diracGammaLinear (R := ℝ)` on 16D
`DiracSpinor16` to 7D `Imaginary` left-Clifford action
`splitOctonionLeftCliffordRepresentation` on 8D `CanonicalZorn` via
`diracGammaLinear_imaginary_eq_leftMul` and
`imaginaryLeftMul_eq_leftRegularRepresentation`, proves covariance of
`bivectorTrialityTriple` (`bivectorTrialityTriple_axis_covariant`), and proves
`splitOctonionTriality_diagonal_integralAxisCycle` relating `integralAxisCycle`
to `SplitOctonionTriality.diagonal` and `SplitOctonionTriality.cycle`.
Internal axis triality remains strictly distinguished from outer Cartan
`(8v, 8s, 8c)` triality, and the 7D/8D and 8D/16D Clifford carriers remain
distinct; full `G₂(₂)` classification and a Cartan outer-triality-to-Clifford
isomorphism remain open. Also, the arbitrary full phase-pair element's left
multiplication is not established as an idempotent merely from a unit time
coordinate: the Witt owner proves quadratic operator laws on its separately
named primal and dual sectors. A full-element projector claim needs its own
multiplication theorem.

Curry–Howard must be kept distinct from both semantic categories above. In
Lean, propositions are types and proofs are terms; a proof of `P → Q` is a
function from proofs of `P` to proofs of `Q`. The compiled declaration/import
graph is a syntactic dependency graph, not itself the Curry–Howard category.
`AgentCategory` is a semantic category whose objects are transition systems;
`AgentTraceCategory` is another semantic category whose objects are states and
whose arrows are executable input traces. The compiled DAG, these categories,
and the proof-term interpretation are related concepts, not interchangeable
carriers.

## Lean theorem contract implemented

Let `A` be the repository's deterministic transition system
`Agent` (`State`, `Input`, `Output`, `step`). Let a monoid `G` act on `State`
and `Input`, and assume the one-step equivariance law

```lean
(A.step (g • s) (g • i)).1 = g • (A.step s i).1
```

Then `runInputs_equivariant` proves the corresponding law for every finite
trace. `symmetryFunctor` consequently maps each state by the action and each
trace by pointwise action, preserving identities and concatenation. This is a
genuine algebraic symmetry of the execution category. It does not assert
smoothness, linearity, a physical interpretation, or that a particular
external agent implementation satisfies the equivariance hypothesis.

More generally, for agents `A` and `B`, state and input maps satisfying
`(B.step (stateMap s) (inputMap i)).1 = stateMap (A.step s i).1` induce
`runInputs_map` and the functor `traceMapFunctor` between their trace
categories. Since these categories remember only states and input traces, this
homomorphism law intentionally makes no claim about output preservation. A
separate output-compatible morphism would be needed to preserve full execution
logs.

The trace-category owner now defines `traceHomOfInputs` recursively as the
ordered composite of the one-step arrows `inputStepHom`; its theorem
`traceHomOfInputs_inputs` verifies that the composite records exactly the
original input list. This makes the agent execution category explicitly
generated by its primitive transitions. It is the agent-side path-generation
law; a functor to the separate `ChiralPathQuotientCategory` would still require
an explicit graph map and compatibility with that category's directed
two-cell relations.

For finite state spaces, `traceMarkovFunctor` sends each trace arrow to its
deterministic Markov channel, and `traceKernel_append` preserves ordered
execution as kernel composition. Under a group action and one-step state
equivariance, `traceKernel_map_eq_state_conjugate` states that applying the
action to every input conjugates the trace channel by the state permutation;
`pushforward_traceKernel_map_eq_state_conjugate` gives the corresponding law
on probability distributions. Additionally, `colNondegenerate_traceKernel_iff_surjective`
and `colNondegenerate_traceKernel_of_step_surjective` characterize column-non-degeneracy
via state surjectivity, `traceKernel_fisher_contraction` /
`traceKernel_fisher_contraction_append` establish Fisher metric monotonicity,
`traceKernel_csiszar_dpi` / `traceKernel_csiszar_dpi_append` establish Csiszár
`f`-divergence DPI along surjective traces and concatenation, and
`colNondegenerate_traceKernel_equivariant` preserves column-non-degeneracy under
equivariant actions. These conditional results connect the execution-category
and finite-Markov carriers without identifying arbitrary stochastic channels
with reversible group actions; smooth manifold / continuous-state Fisher
bridges remain open.

The relevant Lean dependency path is:

1. `Agent.step` supplies the primitive transition.
2. `runInputs_append` proves compatibility with sequential trace composition.
3. The trace `Category` instance uses that compatibility law.
4. `runInputs_equivariant` lifts one-step equivariance to all traces.
5. `symmetryFunctor` uses the category and trace-equivariance theorem to prove
   the functor laws.
6. `runInputs_map` lifts a one-step state/input compatibility law across
   traces; `traceMapFunctor` uses it to transport trace morphisms between
   agents.
7. `AgentMorphism` strengthens that compatibility to the complete step pair,
   including output preservation. The `Category Agent` instance proves that
   identity maps and composition preserve the step law; `runInputs_map` and
   `runExecution_map` show how these morphisms act on finite executions.
8. The upstream `MemoryMonad` is an append-only writer computation. The
   `FreeMonoid Entry` log carrier identifies ordered lists with the free
   monoid; Mathlib's `Writer` supplies `LawfulMonad`, and `remember_order`
   proves the order of sequentially recorded entries. This does not identify a
   writer log with an arbitrary `Persistent A` memory store.

For a group acting on an arbitrary state type, `AgentRepresentation` uses
Mathlib's `MulAction.toPermHom` to obtain `G →* Equiv.Perm A.State`. Its
`statePermutationRepresentation_injective_iff_faithful` theorem proves that
this homomorphism is injective exactly when the state action is faithful. This
is the set-level permutation representation; a finite-dimensional complex
linear representation requires an additional module structure and linearity
proof, which the generic `Agent` interface does not supply.

The independent Curry–Howard path is `task_preserved_by_trace` followed by
`taskFunctor`: a predicate preserved at each transition yields a functor to
types of proofs. Pointwise implication gives `taskNaturalTransformation`.
`SelfReference.AgentTaskSheaf` further specializes Mathlib's
`TopCat.Presheaf.presheafToTypes` to the existing `taskFunctor`: the fiber at
each state is its `PLift` proof object, local sections glue by the Mathlib
sheaf theorem, and a section over an open set exists exactly when the task
holds at every state of that set. For transition-preserved tasks, the least
open neighborhood (the forward-reachable cone) has a section exactly when
the task holds at its initial state. The global-sections theorem is therefore
equivalent to pointwise inhabitance of the task, not a claim that arbitrary
tasks have proofs. The causal graph records dependencies on both the
reachability topology and the proof-valued invariant functor. The locked Lake
build of the sheaf audit, causal-poset owner, and representation audit passed
(9,610 jobs). The sheaf gluing theorem has the Mathlib axiom footprint
`[propext, Classical.choice, Quot.sound]`; the other section and symmetry laws
use subsets of that allowed foundational set. Symmetry of local sections is
compatible with restriction to smaller opens, and the component maps are
packaged as a natural isomorphism of presheaves over the induced automorphism
of the open-set category. This identifies the proof-presheaf action without
identifying arbitrary proof-valued invariants with group symmetries.

`SelfReference.AgentLambdaReduction` adds a concrete proof-carrying instance:
its states are a dedicated wrapper around repository de Bruijn lambda terms
(keeping the execution-category and beta-preorder categories separate), each input
contains the endpoints and a witness of one `BetaStep`, and a matching input
advances the state while a mismatched input is a total identity transition. A
proved one-step beta-star law yields a functor from its execution category to the
beta-reduction preorder; conversely, induction on `BetaStar` constructs an
executable input trace for every beta-reachable pair. The resulting equivalence is
between beta-star reachability and existence of an executable input trace. For each root term, the product functor
carries both the `BetaStar root` Curry–Howard proof type and the concrete
lambda-term semantics. The state-forgetting map is also proved continuous from the
agent's finite-trace reachability topology to the beta-reduction Alexandrov
topology. The agent-specific causal poset records the dependencies from the
trace category, beta relation, and reachability topologies to these
constructions. This is a new concrete layer over the existing generic
Curry–Howard foundation, not a claim that arbitrary agent states have lambda
encodings. The proof component is a Lean proof of reachability, not a typing
judgment for the untyped lambda calculus; normalization is not asserted.

## Compiler-backed metacoding control boundary

`Agent.Protocol` and `Agent.ProofStateExport` expose declaration validation over
the current Lean document snapshot. The validator obtains the transitive axiom
footprint through Lean's `collectAxioms`, reports that footprint to the external
harness, rejects `sorryAx` / `admitAx`, rejects axioms outside the repository's
approved foundational set (`propext`, `Classical.choice`, `Quot.sound`), and
rejects declarations marked `unsafe` or `partial`. The Python proof-runtime
summary preserves these fields for the outer workflow. The root `lean/` and
isolated `src/` agent bridge targets both passed their focused locked Lake builds
on 2026-12-04. This makes declaration trust status inspectable and enforceable
at the bridge boundary; it does not prove that a specification captures user
intent, nor does it verify filesystem mutations or external tool effects.

## Source provenance and limits

The upstream repository trees were inspected from `main` on 2026-12-02. These
commit identifiers pin the source snapshot used for the intake; a future
`main` may differ.

| Repository | Inspected commit |
|---|---|
| [agent-category-theory](https://github.com/Kubo-cmd/agent-category-theory) | `292ca0c0510386206a29050b3cb44df378dd3741` |
| [agent-lie-groups](https://github.com/Kubo-cmd/agent-lie-groups) | `d19f6d7ec224bdeaece413558bf1a80587f73850` |
| [agent-knot-theory](https://github.com/Kubo-cmd/agent-knot-theory) | `19c3e3a71a99f808b252e5952cc54321a5e0ed33` |
| [agent-tqft](https://github.com/Kubo-cmd/agent-tqft) | `1874f53b9ab8eaabb2a9aa6535d6bde1560d614a` |
| [agent-operad-theory](https://github.com/Kubo-cmd/agent-operad-theory) | `c6810f2367ee38f99bd270cd72b25b6262eb9aa3` |
| [agent-homotopy-type-theory](https://github.com/Kubo-cmd/agent-homotopy-type-theory) | `13cca418e12267668193480ed2865747e9d6f2e5` |
| [agent-topos-theory](https://github.com/Kubo-cmd/agent-topos-theory) | `cb75862c94c653341902f367fe0abce3ddf8089a` |
| [agent-sheaf-theory](https://github.com/Kubo-cmd/agent-sheaf-theory) | `53caed4000b7917f0a17f6d836a64ed2e2d40780` |
| [agent-representation-theory](https://github.com/Kubo-cmd/agent-representation-theory) | `b30f8292ecf7e4b1a00eb4a0e4e5501e751c6305` |
| [agent-information-geometry](https://github.com/Kubo-cmd/agent-information-geometry) | `82100d922ac1f7567e0b7f798c7447f75d951b4d` |
| [agent-memory-topology](https://github.com/Kubo-cmd/agent-memory-topology) | `0f6ffef0aadc20855f08ce16b6fe70d18446a368` |
| [agent-wasserstein-geometry](https://github.com/Kubo-cmd/agent-wasserstein-geometry) | `54bea45d389e0f1b6c6bc8a9b4c9a2c44970acf4` |

Each pinned repository's Python implementation entrypoint is its root-level
module below. These identify the sources to audit; the Lean mappings above
cover selected deterministic semantics, not full runtime refinement.

| Repository | Pinned Python source |
|---|---|
| `agent-category-theory` | [`agent_category_theory.py`](https://github.com/Kubo-cmd/agent-category-theory/blob/292ca0c0510386206a29050b3cb44df378dd3741/agent_category_theory.py) |
| `agent-lie-groups` | [`agent_lie_groups.py`](https://github.com/Kubo-cmd/agent-lie-groups/blob/d19f6d7ec224bdeaece413558bf1a80587f73850/agent_lie_groups.py) |
| `agent-knot-theory` | [`agent_knot_theory.py`](https://github.com/Kubo-cmd/agent-knot-theory/blob/19c3e3a71a99f808b252e5952cc54321a5e0ed33/agent_knot_theory.py) |
| `agent-tqft` | [`agent_tqft.py`](https://github.com/Kubo-cmd/agent-tqft/blob/1874f53b9ab8eaabb2a9aa6535d6bde1560d614a/agent_tqft.py) |
| `agent-operad-theory` | [`agent_operad_theory.py`](https://github.com/Kubo-cmd/agent-operad-theory/blob/c6810f2367ee38f99bd270cd72b25b6262eb9aa3/agent_operad_theory.py) |
| `agent-homotopy-type-theory` | [`agent_homotopy_type_theory.py`](https://github.com/Kubo-cmd/agent-homotopy-type-theory/blob/13cca418e12267668193480ed2865747e9d6f2e5/agent_homotopy_type_theory.py) |
| `agent-topos-theory` | [`agent_topos_theory.py`](https://github.com/Kubo-cmd/agent-topos-theory/blob/cb75862c94c653341902f367fe0abce3ddf8089a/agent_topos_theory.py) |
| `agent-sheaf-theory` | [`agent_sheaf_theory.py`](https://github.com/Kubo-cmd/agent-sheaf-theory/blob/53caed4000b7917f0a17f6d836a64ed2e2d40780/agent_sheaf_theory.py) |
| `agent-representation-theory` | [`agent_representation_theory.py`](https://github.com/Kubo-cmd/agent-representation-theory/blob/b30f8292ecf7e4b1a00eb4a0e4e5501e751c6305/agent_representation_theory.py) |
| `agent-information-geometry` | [`agent_information_geometry.py`](https://github.com/Kubo-cmd/agent-information-geometry/blob/82100d922ac1f7567e0b7f798c7447f75d951b4d/agent_information_geometry.py) |
| `agent-wasserstein-geometry` | [`agent_wasserstein_geometry.py`](https://github.com/Kubo-cmd/agent-wasserstein-geometry/blob/54bea45d389e0f1b6c6bc8a9b4c9a2c44970acf4/agent_wasserstein_geometry.py) |
| `agent-memory-topology` | [`agent_memory_topology.py`](https://github.com/Kubo-cmd/agent-memory-topology/blob/0f6ffef0aadc20855f08ce16b6fe70d18446a368/agent_memory_topology.py) |

This contract normalizes their advertised subjects to standard carriers; it
does not certify every Python implementation, numerical output, or README
claim. The Lean source and owner checks determine what has been proved in this
checkout.

For `agent-memory-topology`, the pinned Python `compare` method's docstring
calls its result a bottleneck distance, but its implementation computes the
mean absolute difference of sorted finite persistence lifetimes after
zero-padding. `SelfReference.AgentMemoryPythonPort` now defines that
deterministic arithmetic core over exact rationals; the current definitions do
not establish equivalence to NumPy floating-point behavior, Ripser output, or
the surrounding Python runtime. The Python `compress` method's deterministic
index-selection core is now modeled by `pythonCompressIndices` over supplied
exact-rational feature and H0-birth lists. Its total outcome theorem
constructively covers invalid ratios, empty input, full-retention bypass,
recognized strategies, and unknown-strategy errors; source-derived count and
hybrid-remainder positivity are proved rather than supplied as validity-record
fields. `AgentMemoryCompression` remains a separate metric-threshold landmark
selector with Rips-scale consequences. At pinned commit
`0f6ffef0aadc20855f08ce16b6fe70d18446a368`, the modes are `topological` (sum
feature persistence for each listed index, stable descending score order),
`diversity` (sort H0 diagram row indices by birth and take a fixed stride),
and `hybrid` (merge both selected index sets, sort, then truncate). The Lean
selection operations consume already-decoded analyzer outputs.
`pythonCompressRows` derives the count from the actual row list and routes the
selected indices through `pythonGatherRows`; an invalid analyzer index yields
an explicit `indexOutOfBounds` error, and successful gathering preserves the
selected-list length. `pythonCompressRows_outcome` proves the complete modeled
result classification at the returned-row boundary. Embedding validation,
Python binary-float conversion, NumPy ordering on equal births, Ripser output,
and runtime refinement remain outside this model. The diversity mode returns
diagram row indices, which the outer method then uses to index the embedding
array; this is source behavior, not a proven cluster-representative
interpretation. `SelfReference.AgentMemoryRepresentatives` now models the
pinned `_find_representative_indices` branches over a supplied finite exact-
rational distance matrix: H0's upper-triangular candidate scan and stable
deduplication, H1's closed birth/death interval count, H2's strict outside-birth
count with the exact-rational `3n < 10c` threshold, higher-dimensional first-
three fallback. Fixtures prove candidate and fallback behavior for H0/H1/H2
and higher dimensions. The separate empty-cloud theorem models the public
analyzer's validation guard before it calls this private helper; it does not
claim that the helper itself rejects empty input. Matrix construction from
Python analyzer outputs and equivalence to binary-float threshold
rounding remain open; the Lean input parameters are data, not caller-supplied
proof hypotheses or runtime-refinement certificates.
