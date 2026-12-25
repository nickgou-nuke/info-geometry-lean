# Chat mathematics: archetypes, source map, and theorem dependencies

This record treats domain vocabulary as names for mathematical archetypes.
It maps user-visible conversation material and accessible source artifacts to
the actual carriers, definitions, theorem statements, and numerical procedures
found in Lean and Julia. An edge in the dependency graph is included only when
an imported declaration or theorem application supports it. Lexical no-hits
remain bounded search results, not universal nonexistence claims.

## Provenance and extraction boundary

- The adjacent workbench contains
  `/home/goutev/math-physics-workbench/extracted_sources/unified_geometric_physics_20261222/MANIFEST.json`.
  Its manifest lists seven source items and reports `all_sha256_verified: true`:
  six supplied Drive items (five PDFs and `ThoulessValatinAudit_Lean4.zip`) plus
  an inline `PhysRevD.107.L051501.pdf` source. The archived IDs, byte counts,
  hashes, and extracted paths are recorded in that manifest.
- The AI Studio item is locally represented by
  `raw/Unified_Geometric_Physics_Framework.json` (SHA-256
  `169203b1fd9d9c23aa2fc8be6e134bdbd30047e17ed01018dcbc0c69643d0f8b`). Its
  visible derivatives are `text/chat_questions.md` (77 user chunks) and
  `text/chat_answers.md` (77 model-answer chunks, explicitly excluding
  `isThought` chunks). This map uses those visible-role files only. It does not
  inspect or reproduce hidden chain-of-thought content.
- The manifest reports 3,987 formula occurrences across all source items;
  3,520 are attributed to the Studio JSON. The generated formula index mixes
  source categories, so its total is provenance/count evidence only and is not
  used here as a curated mathematical archetype list.
- The Studio code-block index reports 53 fenced blocks: 15 Lean, 10 Julia,
  eight LaTeX, 17 plain-text, and one each Bash, C++, and Markdown. The index
  records chunk, role, length, and extracted symbol names. A code block in a
  visible response is treated as a proposal until matched to a current owner
  and checked under the repository toolchain; block counts are not proof
  counts.
- The local Landauer text extraction contains page headers and pagination but
  not enough article text for a page-level mathematical audit. Claims below
  therefore do not use it as theorem evidence.

## Visible-chat archetype normalization

The export contains 77 visible user chunks and 77 visible answer chunks. The
following index groups repeated names and paraphrases by their mathematical
input/output types. Chunk ranges refer to the visible `CHUNK` identifiers in
`text/chat_questions.md`; the visible response/code proposals are read from
`text/chat_answers.md` and normalized into the same archetype rows. These IDs
are navigation aids, not theorem dependencies.
Hidden `isThought` content is outside this extraction and is not reconstructed.

| Visible chunk family | Mathematical archetype represented by the vocabulary | Source areas inspected |
|---|---|---|
| `000–018` | Group actions on algebraic carriers; orbit/stabilizer data; graded algebras; bilinear forms; convex potentials, gradients, Hessians, and Legendre maps; functorial transport. | `SuperGrassmannian/TripotentFrameHomogeneousOrbit.lean`, `Synthesis/Erlangen2FunctorOntology.lean`, `Synthesis/CayleyBergmanSouriauLegendre.lean`, `Categorical/ErlangenNOperatorFrechetBridge.lean`. |
| `021–030` | Associative-ring generalized inverse; finite-index Fitting decomposition; nilpotent restriction; alternating bilinear pairing and linear response. | `Canonical/Drazin.lean`, `Algebraic/GoldstoneThoulessValatinDrazin.lean`, `Algebraic/ThoulessValatinStaticSoftMode.lean`. |
| `033–054` | Homogeneous polynomial/root data; projective null configurations; finite covering and deck actions; endomorphisms with square-zero part; finite exponential of a nilpotent map. | `Canonical/MajoranaSpinCoherentVietaBridge.lean`, `Twistor/ProjectiveNullConfigurationDeckMonodromy.lean`, `Algebraic/GoldstoneThoulessValatinDrazin.lean`. |
| `057–069` | Bounded integer reconstruction; finite matrix recurrences; positive-cone log-determinant Hessians; local norm balls/ellipsoids defined by the Hessian. | `Canonical/OzakiIICRTExactness.lean`, `Algebraic/OzakiHyperpowerDrazin.lean`, `Analysis/LogDetSelfConcordantBarrier.lean`, `Canonical/OperatorLogDetDikinGeometry.lean`. |
| `072–098` | Finite matrix representations, involutions, bilinear current maps, equivariance identities, nonlinear fixed-point algorithms, and polynomial invariants of finite-dimensional data. | `Physics/DiracLorentzGaugeClosure.lean`, `Nuclear/DiracWaleckaMeanFieldCarrier.lean`, `Nuclear/NuclearChirality.lean`; Julia `ge64-model/src/NL3RHB/TriaxialNL3RHB.jl` and finite response owners. |
| `101–116` | Lattice and finite-group actions; residue arithmetic; symbolic/Markov operators; scaling actions and graded modules. These are separate objects until an explicit representation or intertwiner is supplied. | `Combinatorics/LeechLattice.lean`, `Adelic/NarainTamagawa.lean`, `Cantor/` and `Canonical/Cantor*` owners; workbench `SpectralCantorSynthesis` and `NuclearTDualityArchetypes`. |
| `119–140` | Noncommutative multiplication; commutators and associators; derivations; graded brackets; differential forms and structure equations. A nonzero associator is not itself a higher-grade component without a stated grading map. | `Algebra/FreudenthalKantorTripleSystem.lean`, `Algebra/FiveGradedSplit55TripotentAndSuperPoincare.lean`, `Categorical/ErlangenNOperatorFrechetBridge.lean`, `OperatorAlgebra/MaurerCartanTower.lean`. |
| `143–169` | Bilinear uncertainty inequalities; unitary actions versus additive/unipotent endomorphism flows; fixed-point subalgebras; stabilizer equations; finite Pauli–Lubanski components and partition-function derivatives. | `Quantum/QuantumGeometricUncertaintyPrinciple.lean`, `Quantum/CramerRaoUncertainty.lean`, `Canonical/CuntzAlgebraNilpotentChains.lean`, `Algebraic/CartanSouriauMassieuDirectionalCalculus.lean`, `Canonical/OperatorPauliLubanskiWignerCapstone.lean`, `Synthesis/Erlangen2FunctorOntology.lean`. |
| `172–202` | Structure coefficients and adjoint maps; trace/log-determinant potentials; Hessian/covariance identities; finite cocycles; involution and quotient actions; matrix positivity and finite update rules. | `Algebraic/CartanSouriauMassieuDirectionalCalculus.lean`, `Thermo/RealPhaseSouriauMetriplectic.lean`, `Canonical/KleinBottleOrientifold.lean`, `Canonical/SouriauBostConnesSplitColimitBridge.lean`, `Optimization/NesterovSelfConcordantNewtonBridge.lean`. |
| `205–223` | Imported mathematical source material: cone optimization/barriers, generalized inverse/response, entropy computation, finite-dimensional cone geometry, and collective-response formulas. Attachments provide provenance and candidate statements; each imported statement still needs a Lean owner and hypotheses. | The manifest-verified PDFs/archive under the adjacent extracted-source directory; repository owners are listed in the tables below. |

The extracted conversation also contains phrases such as “infinity twistor,”
“celestial sphere,” “Majorana horizon,” “nuclear gravitomagnetism,” and
“thermal clock.” For this map those names refer only to the concrete types
actually found: projective configurations, polynomial roots, finite linear
maps, bilinear forms, group actions, and numerical flows. A word-level match
does not identify those types with one another.

## Current source-search ledger

Checkout: `/home/goutev/repos/info-geometry-lean-v4.36.0`, HEAD
`802ec83eb2e0ca573b22ed47f622dd28b295293d`; `lean-toolchain` says
`leanprover/lean4:v4.36.0`. The census searched `.lean`, `.jl`, and `.py`
source extensions in the current checkout with `rg --hidden`, excluding `.git`,
`.lake`, `node_modules`, `external_refs`, `external_ref`, `external`,
`artifacts`, `reports`, `paper_node`, `quarantine`, `archive`, `build`, `cache`,
and `.runtime` paths. Ripgrep's normal ignore rules remain in effect. The named
Julia repositories are reported separately below.

The count command shape was:

```sh
rg -l --hidden --glob '*.lean' --glob '*.jl' --glob '*.py' \
  --glob '!**/.git/**' --glob '!**/.lake/**' --glob '!**/node_modules/**' \
  --glob '!external_refs/**' --glob '!external_ref/**' --glob '!external/**' \
  --glob '!**/artifacts/**' --glob '!**/reports/**' \
  --glob '!**/paper_node/**' --glob '!**/quarantine/**' --glob '!**/archive/**' \
  --glob '!**/build/**' --glob '!**/cache/**' --glob '!**/.runtime/**' \
  'PATTERN' . | wc -l
```

The full-checkout lexical searches returned these counts of matching files for
the displayed regular expressions (counts overlap and are search-navigation
evidence, not theorem counts):

| Search expression | Matching source files |
|---|---:|
| `IsDrazinInverse|Index2Drazin|DrazinSchurSylvester|hyperpowerIter` | 407 |
| `SymplecticIndex2Drazin|goldstone_partner_extraction|thoulessValatin` | 13 |
| `native_logDet_selfConcordance|dikinEllipsoid|self.?concordant` | 120 |
| `Cl55|Clsplit 5|cl55MatrixEquiv|Tripotent5Frame|tripotent frame` | 1,265 |
| `DiracLorentzGaugeClosure|DiracPauliGamma|kreinAdjoint|current conservation` | 328 |
| `MajoranaSpinCoherent|majoranaStar|majorana_stars|rhb_pair_pseudospin` | 12 |
| `Arnold|Kohno|Gaudin|Richardson|KZ|Yang.?Yang` | 489 |
| `Conf n|dlogCoefficient|InfinitesimalBraidResidues|gaudinHamiltonian_commute` | source-specific follow-up below |
| `build_nambu_embedding_from_triaxial_rhb|build_souriau_system_from_triaxial_rhb|compute_triaxial_ib_and_tv_moi` | 0 |

The final expression was searched over repo source extensions `.lean`, `.jl`,
and `.py`, excluding external mirrors and generated/build paths. Julia names
were then searched separately in `/home/goutev/ge64-model/src`,
`/home/goutev/ge64-model/test`, and the workbench `julia/Nuclei` source and test
trees. Exact owner declarations and call-site results are recorded in the
archetype table below. A zero lexical hit applies to that spelling and those
searched roots only.

Exact follow-up searches were also run over `lean/InfoGeometry` and `tests/`:
`rg -n -w 'Tripotent5Frame' lean/InfoGeometry tests`, and
`rg -n 'build_nambu_embedding_from_triaxial_rhb|build_souriau_system_from_triaxial_rhb|compute_triaxial_ib_and_tv_moi' lean tests`.
The first returned no exact-name match in those roots; the second returned no
match for those Julia API spellings in Lean source/tests. The similarly scoped
Julia source search is recorded separately below.

The codebase has a local `artifacts/dag/index` directory, but the current
preflight found the declaration/type/edge manifests and raw InfoTree indexes
needed by the AST/AQL workflow unavailable. No graph refresh was run. The
workbench causal-poset source is a separate manual runtime structure; its owner
names and claims are strings, and no edge is treated here as a Lean theorem
dependency unless an owner import or theorem application establishes it.

## Additional source-observed archetypes

These entries record the concrete carriers and declaration shapes found by
reading owner files after the lexical search. They are not classifications
based on filenames alone.

| Source area | Source-observed definition or theorem shape | Direct source evidence |
|---|---|---|
| Canonical Drazin | `IsDrazinInverse a b k` is an associative-ring predicate: `a*b=b*a`, `b*a*b=b`, and `a^(k+1)*b=a^k`; the owner proves uniqueness, projector identities, complementary nilpotency, and Fitting data. | `lean/InfoGeometry/Canonical/Drazin.lean`; `Algebraic/GoldstoneThoulessValatinDrazin.lean` imports this owner and stores its predicate as a field. |
| Index-two symplectic split | `Index2Drazin` carries supplied `M`, `MD` and canonical index-two Drazin proof. `SymplecticIndex2Drazin` adds a bilinear alternating nondegenerate form and the Hamiltonian identity. Its consequences include `Nrad_sq_eq_zero`, `ω_Pcore_Qrad`, `goldstone_thouless_valatin_same_operator`, and `thoulessValatin_contaminated`. | `lean/InfoGeometry/Algebraic/GoldstoneThoulessValatinDrazin.lean`; acceptance and challenger consumers under `tests/`. |
| Static response bridge | A finite real symmetric matrix `S`, exact equation `S *ᵥ x = b`, and PSD hypotheses support response, reciprocity, residual, and energy-minimum theorems. `static_solution_to_drazin_chain` takes explicit `J,H,v,z` equations and identifies `M` and `ω` through hypotheses. | `lean/InfoGeometry/Algebraic/ThoulessValatinStaticSoftMode.lean`; called by `lean/InfoGeometry/Nuclear/ATDHFAdiabaticNeumannBridge.lean`. |
| Finite Schur/Sylvester algebra | A block `transition A B C = [[A,B],[0,C]]`, explicit inverse on `A`, a Sylvester equation, and square-zero `C` feed finite matrix Drazin/projector theorems. | `lean/InfoGeometry/Algebraic/DrazinSchurSylvester.lean`. |
| Iterative Drazin identities | `hyperpowerIter` has exact finite residual-power and core/radical invariance lemmas. The Lean statements are finite algebraic identities; this owner does not quantify over an analytic limit. | `lean/InfoGeometry/Algebraic/OzakiHyperpowerDrazin.lean`; `lean/InfoGeometry/Synthesis/GoldstoneSchulzOzakiDikinBridge.lean`. |
| Ozaki/CRT arithmetic | The exactness declarations have explicit integer/modulus/range or bounded accumulator hypotheses. These are source-level recovery propositions; they do not by themselves identify an arbitrary IEEE floating-point or CUDA execution with exact arithmetic. | `lean/InfoGeometry/Canonical/OzakiIICRTExactness.lean`, `lean/InfoGeometry/Singular/OzakiCrtDotProductExact.lean`, and `lean/InfoGeometry/Canonical/OzakiIIFP4FP6FP8CRTEmulation.lean`. |
| Log-det barrier | The real SPD and complex positive-matrix owners prove derivative, Hessian, third-derivative, self-concordance, and Dikin-containment statements under their declared positivity and Hessian-norm assumptions. The Goldstone synthesis bridge applies the native containment/self-concordance results to its Drazin-core response direction. | `lean/InfoGeometry/Analysis/LogDetSelfConcordantBarrier.lean`, `Canonical/OperatorLogDetDikinGeometry.lean`, `Analysis/PositiveMatrixDikin.lean`, `Synthesis/GoldstoneSchulzOzakiDikinBridge.lean`. |
| Dirac/Krein and finite Lorentz/gauge | `DiracLorentzGaugeClosure` uses concrete finite complex Dirac matrices and finite nucleon-charge matrices. Its declarations include Krein adjoint/Clifford laws, a sample rational rotor, Lorentz-matrix covariance, and finite current/gauge covariance. The owner is not itself a continuum field equation. | `lean/InfoGeometry/Physics/DiracLorentzGaugeClosure.lean`; import list names the Clifford, Fock, Pauli–Lubanski, local-gauge, and Cayley-domain owners. |
| Finite momentum/spin invariants | The Pauli–Lubanski owners prove finite matrix identities for the massive rest branch and a specified null direction, including spin-half commutators, a quadratic Casimir, and helicity-component equations. | `lean/InfoGeometry/Canonical/OperatorPauliLubanskiMassiveWigner.lean`, `lean/InfoGeometry/Canonical/OperatorPauliLubanskiWignerCapstone.lean`; Julia's `SuperPoincareObservables.jl` computes finite input-output observables, a separate declaration from its BT operator routines. |
| Split Clifford carrier | `cl55MatrixEquiv` is a real algebra equivalence from the repository's `Clsplit 5` to `Matrix (Fin 32) (Fin 32) ℝ`; finite generator relations are stated in that carrier. | `lean/InfoGeometry/Clifford/Cl44Cl11Periodicity.lean`. |
| Five-grading and Nambu embedding | The concrete name in the owner is `TripotentFrame`; its ring-level idempotents induce five grades. `nambuToThreeSector` embeds finite Nambu matrices in the middle block and proves grade-zero preservation. The Nambu carrier equations are fields/inputs; this is not an RHB solver invocation. | `lean/InfoGeometry/Algebra/FiveGradedSplit55TripotentAndSuperPoincare.lean`, `SuperGrassmannian/TripotentFrameHomogeneousOrbit.lean`, `Synthesis/NambuKreinGrade0ParaKahlerBridge.lean`. |
| RHB/Siegel finite bridge | The synthesis owner consumes finite `RHBNambuDatum`/Siegel data and proves its named Sp₂, Siegel, para-Kähler, and Souriau identities under declared Hermiticity/positivity assumptions. | `lean/InfoGeometry/Synthesis/RHBToParaKahlerSp2SiegelBridge.lean`, `lean/InfoGeometry/Nuclear/RHBSp2SiegelIntertwiner.lean`. |
| Dual-FAM identities | The named owner uses pair-valued dual numbers (`ε²=0`) for scalar NL3 polynomial first variations, an arbitrary-ring commutator linearization, and resolvent/Cayley identities under explicit inverse/unitarity premises. | `lean/InfoGeometry/Nuclear/DualFAMContourCayleyBridge.lean`; the owner scope note specifies the finite algebraic layer. |
| Dirac–Walecka mean field | `DiracWaleckaPotential` carries bare mass, Lorentz-scalar potential, and vector-potential components; the owner defines a finite Dirac Hamiltonian, its adjoint law, and `toHadronicMeanFieldDatum`. A separate Nambu/Krein owner defines matrix carrier relations. | `lean/InfoGeometry/Nuclear/DiracWaleckaMeanFieldCarrier.lean`, `lean/InfoGeometry/Synthesis/NambuKreinGrade0ParaKahlerBridge.lean`. |
| Majorana polynomial and chiral examples | The Lean owner proves polynomial/Vieta reconstruction for supplied finite roots and spin coefficients; a separate fixed-J bridge defines finite constellation data. The equator owner treats a finite BCS pair and an explicit two-dimensional operator. Nuclear chirality theorems take a `ChiralQRPASystem` and its secular-equation assumptions as data. | `lean/InfoGeometry/Canonical/MajoranaSpinCoherentVietaBridge.lean`, `lean/InfoGeometry/Nuclear/FixedJMajoranaConstellationBridge.lean`, `Physics/MajoranaEquatorZitterbewegungDrazinBridge.lean`, `Nuclear/NuclearChirality.lean`, `Topology/ChiralVolumeHopfHelicityBridge.lean`. |
| Configuration forms, braid residues, and commuting Hamiltonians | `Conf n K` is an injective finite configuration; `dlogCoefficient` and `dlogForm` are reciprocal-difference coefficients evaluated on tangent data. `InfinitesimalBraidResidues` supplies symmetric residues and disjoint/shared-index commutator equations. The owners prove finite Arnold cancellation, total finite curvature cancellation, and pairwise commutation of the Gaudin family. | `Canonical/IndexedArnoldKZComplex.lean`, `Canonical/ArnoldKZFlatnessBridge.lean`, `Canonical/MajoranaGaudinArnoldBridge.lean`, `Canonical/IndexedArnoldKohnoExterior.lean`. In the latter, the exterior factors are genuine Mathlib exterior-algebra elements; connection-square identification, exterior differentiation, integration, and monodromy are separate contracts. |
| Polynomial coefficient/root operations | `majoranaCouplingMax` is polynomial multiplication; degree and root multiset laws follow from `Polynomial.natDegree_mul` and `Polynomial.roots_mul`. `cayleyFirstTransvectant` is a Wronskian-type polynomial operation with antisymmetry and product rule. Richardson root-factor logarithmic derivatives reduce stationarity to an explicit residual under noncollision hypotheses. | `Canonical/MajoranaGaudinArnoldBridge.lean`; the spin-coherent/Vieta owner separately handles coefficient/root reconstruction. |
| Scalar root equation to finite operator eigenpair | The synthesis owner defines a rank-one perturbation of a diagonal matrix, constructs the root vector, proves it is an eigenvector iff the finite residual vanishes, proves the converse eigenspace statement away from poles, and reindexes the one-pair contact operator into that matrix. | `Synthesis/KZGaudinRichardsonMajoranaBridge.lean`; this is an exact finite operator theorem, distinct from a multi-root numerical Newton solve. |
| Operator-valued Fréchet forms | A finite operator family induces the commutator form `X ↦ Xaᵢ-aᵢX`; the owner proves additivity, scalar linearity, naturality along the existing functor, and equality with a CE form and Fréchet derivative in the normed-algebra context. | `Categorical/ErlangenNOperatorFrechetBridge.lean`, importing `OperatorFrechetDerivationJet`, `OperatorDerivationForms`, and `DerivationDifferentialForms`. The scope is the named commutator family; it does not make arbitrary pointwise families linear. |
| Noncommutative fractional-linear actions | `Sp2 A` is defined over an associative `Ring` with `StarRing`; multiplication/inverse, a Möbius action with chosen denominator unit, automorphy cocycle, polarized difference, and finite Weil relations have explicit declarations. The para-Kähler bridge is a separate finite matrix instance. | `lean/InfoGeometry/Algebraic/OperatorModularForms.lean`, `lean/InfoGeometry/Synthesis/OperatorModularParaKahlerBridge.lean`; no exact `Sp2`/`automorphy` API spelling was found in the inspected Julia package roots. |
| Maurer–Cartan / connection curvature | Source owners define finite or Fréchet-valued forms/connections and prove the exact curvature, differential, or structure-equation statements encoded by their types. | `OperatorAlgebra/MaurerCartanTower.lean`, `OperatorAlgebra/BanachFrechetMaurerCartan.lean`, `Canonical/MaurerCartanCurvature.lean`, `Canonical/ArnoldKohnoParaKahlerConnection.lean`; edges to Arnold/KZ are only the finite quadratic curvature cancellation theorem, not a general analytic connection identification. |
| Projective incidence and configuration coverings | Finite Plücker/Klein incidence maps and null-configuration covering/deck actions are distinct constructions; where a covering representation is present, its composition/permutation laws are proved for that covering. | `Twistor/PluckerInfinityGeometry.lean`, `Twistor/TwoTwistorPluckerKlein.lean`, `Twistor/ProjectiveNullConfigurationDeckMonodromy.lean`, `Twistor/ProjectiveNullFundamentalGroupRegularMonodromy.lean`. |
| Discrete lattice and symbolic operators | Lattice elements, finite permutations, residue maps, Markov matrices, and Cantor-cylinder states are represented by their own finite or discrete carriers and transition/equivariance lemmas. | `Combinatorics/LeechLattice.lean`, `Adelic/NarainTamagawa.lean`, `Cantor/MarkovMatrixSymmetry.lean`, `Canonical/CantorKMSCylinderState.lean`; workbench `SpectralCantorSynthesis` and `NuclearTDualityArchetypes`. |
| Partition functions and log-generating maps | Finite partition sums and directional derivatives yield energy expectations and covariance/Hessian identities under the stated finite-index assumptions. | `Algebraic/CartanSouriauMassieuDirectionalCalculus.lean`, `Thermo/RealPhaseSouriauMetriplectic.lean`, `Thermo/AmariSouriauBridge.lean`. |
| Finite quotient/involution actions | Involutions, finite deck groups, orbit representatives, and induced quotient actions are algebraic data; a quotient identification requires its own descent theorem. | `Canonical/KleinBottleOrientifold.lean`, `Twistor/ProjectiveNullConfigurationDeckMonodromy.lean`, `Topology/GlideKleinPlabicHodgeBridge.lean`. |
| Workbench archetype posets | `CausalArchetypes` manually declares 29 enum entries and parent lists; runtime tests check finite relation/Hasse/topological properties. A separate JSON deliverable has 20 A-nodes. `lean_owners`, claims, and rationales are strings in these artifacts. | `/home/goutev/math-physics-workbench/julia/CausalArchetypes/src/CausalPoset.jl`, its `test/runtests.jl`, and `deliverables/UnifiedGeometricPhysics_CausalPoset.json`. |

The exact-name search for `Tripotent5Frame` was included in the source query
above. The source owner and consumers inspected here instead use the spelling
`TripotentFrame`. This is a lexical observation with the recorded search scope;
it does not collapse distinct carrier definitions.

## Julia consumer and execution evidence

Search scope for the adjacent `ge64-model` checkout was all `*.jl` files under
`src/` and `test/` (144 files in the agent inventory); workbench evidence was
searched separately. Relevant source shapes:

| Source owner | Source-observed calculation/call | Evidence boundary |
|---|---|---|
| `ge64-model/src/NL3RHB/TriaxialNL3RHB.jl` | `solve_cranked_triaxial_3d_nl3_tmr` performs the finite-dimensional nonlinear matrix iteration; `compute_triaxial_ib_and_tv_moi` computes a finite-cranking response from a solver result. | These are executable maps on finite arrays and iteration state. The call signatures do not make them instances of the abstract Lean Drazin theorem. |
| `ge64-model/src/Algebra/GoldstoneThoulessValatin.jl`, `ge64-model/src/Algebra/DrazinSchurQRPA.jl` | Matrix inputs feed ordered Schur/Sylvester decompositions, linear response solves, residuals, and bilinear-form contractions. Numerical classification uses a tolerance. | These are floating-point algorithms with explicit residual outputs; their mathematical contract is the finite-precision algorithm and its diagnostics. |
| `ge64-model/src/Algebra/OzakiIterativeDrazin.jl` | `ozaki_matmul` has CPU and conditionally registered CUDA backends; iterative matrix recurrences return numerical residual/convergence data. | Record backend selected and residuals as run data; source presence alone does not identify which backend executed. |
| `ge64-model/src/Algebra/SouriauNuclearThermodynamics.jl` | A builder maps triaxial RHB output to a finite Nambu/Souriau object; the same module has a separately documented 8×8 fixture builder. | These are distinct call paths in one module; the fixture is not used as evidence for the RHB builder's output. |
| `ge64-model/src/Algebra/CoordinateFreeMetriplecticSouriau.jl` | `build_nambu_embedding_from_triaxial_rhb` consumes solver outputs; integration tests call it on static/cranked outputs. The triaxial Souriau builder is also called in unit/integration consumers. | These call sites establish those finite computations execute on the supplied solver-result type. They do not by themselves prove a Lean-level carrier equivalence or a shared serialized input. |
| `ge64-model/src/Algebra/SuperPoincareObservables.jl` | The observable extractor takes mass, momentum, and angular momentum inputs and computes kinematic Pauli–Lubanski/Casimir quantities; separate Bakamjian–Thomas operator routines are defined. | The observable formulas and operator routines are separate source declarations. The former alone is not the latter's representation proof. |
| `ge64-model/src/Algebra/NuclearCelestialAtlas.jl` | `majorana_stars_from_spin_state(J,cK)` takes a supplied spin-state coefficient vector and extracts polynomial roots; `rhb_pair_pseudospin_constellation` consumes static BCS pair occupations/amplitudes. | The source distinguishes per-pair pseudospins from a projected collective spin-J state. The bounded call-site search found only its definition for `rhb_pair_pseudospin_constellation`. |
| `ge64-model/src/Algebra/KZGaudinRichardsonMajorana.jl` | Constructs three tensor-product spin-1/2 generators on an 8-dimensional complex vector space; forms pairwise operator products, tests infinitesimal braid commutators, builds commuting rational Hamiltonian families, and solves a finite nonlinear root system by damped Newton with analytical Jacobian. Also computes a finite polynomial-root/barycenter counterexample. | `test/unit/kz_gaudin_richardson_majorana_tests.jl` checks the 3-spin commutator residuals, commuting-family residuals, Newton residual/Jacobian consistency, and the finite counterexample numerically. |
| `ge64-model/src/Metriplectic/ClosedLoopMetriplecticEngine.jl`, `ParaKahlerDikinFlow.jl` | Finite matrix routines evaluate an interior metric and cubic directional value used by damped flows. | Bounded inspection of these source/test paths did not find an explicit check of the full self-concordance inequality. The Lean log-det owners remain the proof evidence for their stated inequalities. |
| `ge64-model/src/Algebra/NuclearCelestialAtlas.jl` call sites | `majorana_stars_from_spin_state` is a supplied-coefficient polynomial-root routine; the per-pair pseudospin routine is a separate operation. | Bounded `src/` and `test/` call-site search found only the pseudospin routine's definition, not a caller; this does not establish any collective state projection. |
| `tools/infra/julia_contracts/PositiveDefiniteHilbertMetric.jl` | Computes the projective Hilbert distance for finite real SPD matrices from the spectrum of `B⁻¹/² A B⁻¹/²`, matching Lean's `normalizedSymmMat B A` formula. Cholesky checks input positive-definiteness; symmetric spectral decomposition computes the inverse square root. | The focused test checks a noncommuting 2×2 SPD pair, symmetry, independent positive rescaling, a triangle instance, and invalid inputs. It checks the numerical formula, not a proof certificate for floating-point eigenvalues. |
| ge64 test fixtures and RHB integration | `test/unit/ozaki_iterative_drazin_tests.jl` constructs an engineered `64Ge`-labeled A/B matrix from formula-defined inertias; `test/integration/rhb_qrpa_goldstone_drazin_tests.jl` uses spherical RHB as input to a charge-changing 1+ PNQRPA calculation. | These are distinct test inputs. The integration test's recorded Drazin audit reports zero radical dimension for that evaluated RHB case. |
| Workbench `math-physics-workbench/julia/Nuclei/src/DualFAMResponse.jl` | `_solve_rotational_dual_fam` takes a `Cartesian3DRHBResult`, computes a rotational response, forms induced current/density/pairing variations, updates odd vector fields, and returns through `compute_dual_fam_inertia`. `math-physics-workbench/julia/Nuclei/src/Collective5DCH.jl` calls that entry point. | This is a separate package path. Its source/test tree has direct FAM calls; the bounded ge64 source/test call-site search did not show this workbench method wired into ge64. |

The Julia query expressions and searched roots included
`FAM|finite.?amplitude|QRPA|qrpa|Thouless.Valatin|thouless.valatin`,
Drazin/Schur API names, Ozaki/GPU/CRT names, and Majorana extractor call sites.
Within that scope, `compute_triaxial_ib_and_tv_moi` has a direct integration-test
call; the Drazin split is separately called by its QRPA/unit tests. The searched
RHB source does not call `drazin_core_radical_split` by that API spelling. The
Nambu and Souriau builders do have direct test/integration call sites listed
above. This is a call-graph observation for these paths, not a statement about
other implementations or generated code.
No tests or builds were run for this source census. Separately, the new
`InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode` owner was checked with
`python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode`
in this task sequence (exit 0, target build completed). This is a narrow target
build, not a whole-checkout build. The current focused Julia run was
`julia --project=. test/unit/kz_gaudin_richardson_majorana_tests.jl` from
`/home/goutev/ge64-model` (26/26 passed); no full Julia package test was run.

## Mathematical archetype dependency order

An edge means a displayed theorem application or owner dependency, with its
premises retained. Shared vocabulary alone creates no edge.

```text
injective configuration + field operations
  ├─> reciprocal-difference coefficients + partial-fraction identity
  │   └─> Arnold relation in an exterior algebra
  │       + symmetric/shared/disjoint Lie-residue identities
  │       └─> finite quadratic curvature cancellation
  │           └─> commuting Gaudin Hamiltonians
  └─> finite root-factor products + noncollision hypotheses
      └─> logarithmic derivative = Richardson residual
          └─> stationary-root iff residual-zero

associative ring + Drazin commutation/reflexivity/power equation
  └─> idempotent core/radical maps + Fitting decomposition
      └─> index-two nilpotency and invariant subspaces
          + alternating form + Hamiltonian identity
          └─> symplectic core/radical orthogonality
              + exact Goldstone/response chains and bilinear readouts

finite symmetric matrix + exact compatible source/response
  ├─> response uniqueness, reciprocity, and quadratic-energy identities
  └─> PSD assumption -> energy lower bound and attained minimum

ordered finite block matrix + invertible block + Sylvester equation
  └─> exact finite algebraic Drazin/projector identities

bounded integer limbs + pairwise coprime moduli + reconstruction bounds
  └─> CRT/Ozaki exact recovery statements
      (separate from finite Newton/hyperpower residual identities)

positive matrix cone + log determinant
  └─> first/second/third derivative formulas
      └─> self-concordance inequality
          └─> local Dikin ellipsoid containment

associative algebra + tripotent/projector equations
  └─> five grading and grade bracket rules
      └─> finite middle-block linear map and grade-zero preservation

Clifford generators + quadratic relations
  └─> split Clifford matrix equivalence and finite involution laws
      └─> explicit finite Krein/Cayley identities

polynomial coefficients + supplied roots
  └─> Vieta reconstruction, root permutation, and product/root laws
      └─> finite constellation representation

associative operator algebra + commutator derivations
  └─> operator-valued one-form family
      ├─> naturality under the declared algebra functor
      └─> CE/Fréchet derivative equality under normed hypotheses

finite dual-number algebra + polynomial map
  └─> first variation and commutator linearization
      └─> conditional resolvent/Cayley identities

convex potential + gradient/Hessian hypotheses
  └─> Legendre/metric identities
      └─> finite Souriau/para-Kähler bridge maps under declared positivity

group action + subgroup/stabilizer data
  -> orbit map and homogeneous-space action laws
  -> tangent/graded maps only where an explicit derivative or grade map is defined

Lie bracket + specified representation
  -> commutator/structure-coefficient identities
  -> Maurer-Cartan or Chevalley-Eilenberg equations under the declared differential

finite probability weights + partition sum
  -> directional log-partition derivatives
  -> expectation and covariance identities

finite group action + configuration covering
  -> deck action on each fibre
  -> permutation/monodromy composition laws for that covering

integer lattice or finite state set + transition operator
  -> discrete permutation/Markov evolution
  -> stationary or invariant-vector equations under explicit hypotheses
```

This graph is a source-dependency map rather than a proposed single theorem.
Each chain has separate carriers, and no arrow is inferred across carriers
without a declared map and compatibility theorem.

## Archetype-to-owner register

| Mathematical archetype | Lean owner and actual theorem shape | Julia counterpart |
|---|---|---|
| Symmetric linear response | `Algebraic/ThoulessValatinStaticSoftMode.lean`: finite real symmetric matrices, exact compatible source and solution; uniqueness modulo kernel, reciprocity, residual/energy identities, PSD lower bound and attained minimum. | `ge64-model/src/NL3RHB/TriaxialNL3RHB.jl` has a finite-cranking response routine; the separate workbench `Nuclei/src/DualFAMResponse.jl` has a dual-FAM response. These are numerical implementations with distinct inputs, not yet a shared Lean/Julia theorem instance. |
| Drazin/Fitting split | `Canonical/Drazin.lean`: associative-ring commutation, reflexivity and power-index law; uniqueness and core/radical projectors. `Algebraic/GoldstoneThoulessValatinDrazin.lean`: index-two Fitting decomposition, square-zero radical, invariant ranges/kernels, symplectic orthogonality and chain pairings. | `ge64-model/src/Algebra/GoldstoneThoulessValatin.jl` and `ge64-model/src/Algebra/DrazinSchurQRPA.jl`: thresholded Schur/Sylvester algorithms and numeric residuals. |
| Finite block Sylvester algebra | `Algebraic/DrazinSchurSylvester.lean`: exact block-matrix equations from invertible and nilpotent diagonal blocks plus a Sylvester relation. | Ordered Schur decomposition, Sylvester solve, assembled projectors/inverse. |
| Finite iterative matrix identities | `Algebraic/OzakiHyperpowerDrazin.lean`: finite recurrence and residual-power identities; no analytic limit premise is hidden in these finite statements. | `ge64-model/src/Algebra/OzakiIterativeDrazin.jl`: finite hyperpower/Newton-type iterations and measured residuals. |
| CRT exact reconstruction | `Canonical/OzakiIICRTExactness.lean`, `Singular/OzakiCrtDotProductExact.lean`, `Canonical/OzakiIIFP4FP6FP8CRTEmulation.lean`: finite modular arithmetic, bounds and reconstruction hypotheses. | `ozaki_matmul` and conditional backend registration in `ge64-model`. |
| Positive-cone differential geometry | `Analysis/LogDetSelfConcordantBarrier.lean`, `Canonical/OperatorLogDetDikinGeometry.lean`, `Analysis/PositiveMatrixDikin.lean`: derivative/Hessian/third derivative, self-concordance and local ellipsoid containment for the declared positive-matrix carriers. | Matrix log-determinant and local quadratic-form evaluations. |
| Projective cone metric and scaling equations | `Projective/GeneralHilbertConeMetric.lean` proves the general proper-cone order-gauge laws. `Erlangen/ThompsonSymmetricConeMetric.lean` constructs the real symmetric PSD proper cone, identifies its interior with positive-definite matrices, proves upper/lower gauge formulas via the spectrum of `B⁻¹/² A B⁻¹/²`, and gives `koufany_symmetric_cone_metrics` for Hilbert, Birkhoff–Hilbert, and Thompson metrics. Separately, finite scaling results characterize doubly-stochastic constraints. | `tools/infra/julia_contracts/PositiveDefiniteHilbertMetric.jl` evaluates the same normalized-matrix spectral formula. The matched mathematical formula is established on both sides; no exact runtime certificate ties an individual floating-point eigenvalue result to Lean's real-valued theorem. The external Julia search below found no implementation for arbitrary proper cones. |
| Commutator and infinitesimal-braid algebra | `Canonical/IndexedArnoldKZComplex.lean`: injective configurations, reciprocal-difference coefficients, exterior Arnold identity and indexed residue relations. `Canonical/MajoranaGaudinArnoldBridge.lean`: Gaudin Hamiltonians commute under those residue relations; finite-coupling root-factor stationarity is equivalent to zero residual under noncollision premises. | `ge64-model/src/Algebra/KZGaudinRichardsonMajorana.jl`: explicit tensor-product spin matrices, numerical commutator residuals, commuting rational families, analytical Jacobian and damped Newton solver. |
| Polynomial coefficient/root algebra | `Canonical/MajoranaSpinCoherentVietaBridge.lean`: coefficient-to-polynomial and Vieta/root reconstruction; `Canonical/MajoranaGaudinArnoldBridge.lean`: multiplication degree/root laws and Wronskian identities. | `ge64-model/src/Algebra/NuclearCelestialAtlas.jl`: numerical polynomial-root extraction from supplied coefficients. |
| Associative algebra gradings | `Algebra/FiveGradedSplit55TripotentAndSuperPoincare.lean`: tripotent/projector equations and five-grade bracket rules. `SuperGrassmannian/TripotentFrameHomogeneousOrbit.lean`: conjugation action, grade transport and homogeneous-orbit theorem. | Finite block-matrix operations in Julia carrier modules. |
| Clifford matrix representation | `Clifford/Cl44Cl11Periodicity.lean`: real algebra equivalence `Clsplit 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. Related owners prove generator and involution identities in their concrete matrix carriers. | Sage/Julia exact finite-matrix scripts where present. |
| Operator-valued Fréchet forms | `Categorical/ErlangenNOperatorFrechetBridge.lean`: a specified commutator family is additive/scalar-linear, natural under the declared functor, and agrees with a CE form and Fréchet derivative under normed-algebra assumptions. | Finite operator/derivation calculations in the workbench and Julia modules. |
| Maurer–Cartan equations | `OperatorAlgebra/MaurerCartanTower.lean`, `OperatorAlgebra/BanachFrechetMaurerCartan.lean`, and `Canonical/MaurerCartanCurvature.lean`: form/connection carriers and their declared differential, curvature, or structure-equation identities. | Discrete matrix/ODE procedures only where an explicit simulation owner exists. |
| Legendre and para-Kähler maps | Souriau, Massieu, Cayley, and para-Kähler labels resolve to finite convex-potential, gradient/Hessian, matrix-domain, and structure-compatibility declarations in their owner modules. | Finite numerical gradients/Hessians and matrix transforms. |
| Matrix commutator derivations / dual numbers | `Nuclear/DualFAMContourCayleyBridge.lean`: square-zero dual-number first variation, polynomial linearization, commutator identity, and conditional inverse/Cayley statements. | Julia dual-number response routines in the separate workbench package. |

The module names above are source paths; the theorem claim is the declaration's
Lean type together with its hypotheses. For example, `gaudinHamiltonian_commute`
is conditional on `InfinitesimalBraidResidues`, and the Fréchet naturality
result applies to the named commutator family, not arbitrary functions.

## Mathematical dependency poset

The relation below uses a directed edge only where a source theorem, imported
owner, or implemented algorithm provides the corresponding dependency. It does
not identify separate carriers merely because their names resemble one another.

```text
configuration injectivity
  -> nonzero pairwise differences
  -> reciprocal-difference partial fractions
  -> Arnold identity in exterior algebra
  + symmetric/shared/disjoint commutator laws
  -> finite quadratic curvature cancellation
  -> pairwise commuting Gaudin family

finite-coupling root factors + noncollision conditions
  -> logarithmic derivative formula
  -> stationary point iff Richardson residual is zero
  + rank-one diagonal matrix identity
  -> nonzero eigenpair iff residual vanishes
  -> exact singleton-basis reindexing of the finite pair matrix
  -> numerical residual/Jacobian/Newton procedure (approximate computation)

associative ring + Drazin commutation/reflexivity/power law
  -> core and radical idempotents
  -> Fitting decomposition and invariant components
  -> square-zero index-two radical
  + alternating form and Hamiltonian compatibility
  -> symplectic orthogonality and chain pairings

symmetric matrix + exact compatible linear response
  -> uniqueness/reciprocity/residual/energy identities
  + positive semidefinite quadratic form
  -> lower bound and attained minimum

finite block decomposition + inverse block + Sylvester equation
  -> exact block Drazin/projector identities
bounded residues + coprime moduli + CRT reconstruction
  -> exact finite dot-product recovery
finite recurrence
  -> exact finite residual-power identities

positive matrix cone + log determinant
  -> derivative and Hessian
  -> third-derivative inequality / self-concordance
  -> local Dikin ellipsoid containment

proper cone + order gauges
  -> projective Hilbert order distance
  -> scale invariance and triangle inequality on interior points

finite positive kernel + scaling potentials
  -> row/column marginals and total-mass identity
  -> coupled scaling iff doubly-stochastic constraints

tripotent and projector relations in an associative algebra
  -> five-grade decomposition and bracket rules
  -> middle-block map and grade-zero preservation

Clifford generators + quadratic relations
  -> finite matrix algebra representation
  -> induced adjoint, involution and Cayley identities

polynomial coefficients + supplied roots
  -> Vieta reconstruction and permutation invariance
  -> multiplication/root multiset law
  -> numerical root extraction (with numerical error kept explicit)

commutator derivation
  -> operator one-form family
  -> functorial naturality
  + normed Fréchet structure
  -> CE / derivative identification

associative *-ring + four block entries + defining Sp2 equations
  -> group operations and inverse
  -> fractional-linear action with an explicit denominator unit
  -> automorphy cocycle and polarized difference identity

finite abelian group + perfect character pairing
  -> finite Fourier / Weil operators
  -> the stated S/T composition relations

dual-number extension
  -> exact first-variation identity
  -> conditional resolvent/Cayley identities
```

## Julia simulations as numerical realizations

The Julia layer implements finite algorithms corresponding to the mathematical
operations above. It is useful to keep the algorithm itself explicit:

| Operation | Concrete implementation | Observable output |
|---|---|---|
| 8-dimensional tensor-product operator algebra | `ge64-model/src/Algebra/KZGaudinRichardsonMajorana.jl` | Pairwise commutator norms and commuting-family residuals. |
| Nonlinear equation solve | `richardson_residual`, `richardson_jacobian`, `solve_richardson_bethe` | Iterates, residual norm, convergence flag, and energy value; Lean characterizes exact one-root zeros and the finite matrix eigenpair. |
| Ordered Schur/Sylvester split | `ge64-model/src/Algebra/GoldstoneThoulessValatin.jl` | Core/radical matrices, numerical ranks, and algebraic residual diagnostics. |
| SPD-cone projective distance | `tools/infra/julia_contracts/PositiveDefiniteHilbertMetric.jl` | Eigenvalue ratio of `B⁻¹/² A B⁻¹/²`, evaluated by symmetric spectral decomposition. |
| CRT-backed matrix products / iterative inverse | `ge64-model/src/Algebra/OzakiIterativeDrazin.jl` | Selected backend, iteration values and residual diagnostics. |
| Polynomial roots | `ge64-model/src/Algebra/NuclearCelestialAtlas.jl` | Root array from a supplied coefficient array. |
| Euler–Arnold / metriplectic finite-dimensional flow | `ge64-model/src/Algebra/ArnoldSDiff.jl` and `ge64-model/src/Algebra/ArnoldSDiffNuclearDroplet.jl` | Explicit vector-field evaluation and finite-step output. |
| Log-det local geometry | Matrix routines in the source tree | Determinant/log values and Hessian quadratic forms. |

The Julia numerical tests for the KZ/Gaudin/Richardson module are in
`ge64-model/test/unit/kz_gaudin_richardson_majorana_tests.jl`. They use an explicit
three-factor `ℂ² ⊗ ℂ² ⊗ ℂ²` tensor product, evaluate commutator and commuting-family
residuals to floating tolerance, compare the analytical Jacobian with finite
differences, and check one finite polynomial/barycenter example.
The added SPD-cone projective metric test was run from the repository root as
`julia --startup-file=no tools/infra/julia_contracts/test_positive_definite_hilbert_metric.jl`
(10/10 assertions passed). This validates that concrete Julia routine only; it
does not establish a Lean/Julia representation theorem.

## Workbench causal-poset representation

`CausalArchetypes/src/CausalPoset.jl` stores 29 manually enumerated
archetype labels and parent lists; its tests check finite preorder/Hasse and
topological properties of that data. The separate JSON deliverable carries 20
nodes. Those parent lists are useful index structures; a mathematical theorem
edge is supported only when it matches a source import or theorem application.

The broader workbench Julia source census found five packages under
`julia/`. Their source entry points expose these mathematical operation
families:

| Workbench package | Operation families seen in source exports | Corresponding Lean/source areas |
|---|---|---|
| `KreinGrassmannClifford` | Finite Clifford/Grassmann/Hodge operations, split-form transformations, pure-spinor and doubled-space matrix maps, iterative matrix inverse routines. | Split Clifford matrix equivalences; Krein/Cayley owners; finite Drazin and CRT owners. |
| `NuclearTDualityArchetypes` | Split bilinear forms and adjoints, matrix Cayley transforms, involutions, finite spectral operators, partition/gap functions, finite Hodge and Klein bottle maps. | Clifford/Krein, finite duality, Hodge, and matrix-domain declarations. |
| `SpectralCantorSynthesis` | Fitting decomposition and Schulz iterations, CRT/Ozaki GEMM, finite Cuntz/CAR relations, a graded frame construction. | Canonical Drazin, Ozaki arithmetic, Cuntz/CAR, and five-grading owners. |
| `Nuclei` | Finite mesh and matrix constructions, special-function quadrature, basis and interaction arrays, nonlinear fixed-point solvers, and response vectors. | Finite matrix/operator owners and the Julia response algorithms; cross-language equality needs an explicit serialization/certificate. |
| `CausalArchetypes` | A finite manually encoded poset plus implementations of Peirce decompositions, matrix actions, finite flows, and numerical routines. | The graph structure is data; theorem edges must be traced to Lean declarations individually. |

These rows are package-level navigation summaries drawn from module exports and
source definitions, not proof claims. Julia source expresses executable
algorithms; Lean source expresses propositions and proofs. A translation edge
requires either a shared exact finite input or a proved bridge between their
representations.

## Bounded search and remaining theorem contracts

The search scope and file counts are recorded above. The source-level
follow-up found these precise interfaces:

1. The concrete three-spin Julia residue operators have numerical IBR checks.
   The Lean chain proves abstract Gaudin commutativity from an indexed residue
   structure. A separate synthesis owner proves an exact rank-one one-pair
   operator/root-equation equivalence and singleton-basis map from
   `PairContactOperator`. The remaining direct cross-carrier target is to
   construct the indexed residue structure from the concrete three-factor
   tensor matrices and prove its commutator fields.
2. The polynomial/root owners give exact coefficient/root laws. A numeric root
   output can be related to them by a certified enclosure or exact polynomial
   evaluation contract.
3. Lean has finite CRT, Drazin and recurrence identities. A floating-point
   execution can be connected by a finite range/rounding certificate; analytic
   convergence is a separate proposition.
4. Existing Fréchet form theorems already identify the specified commutator
   family with the CE and derivative constructions. General form families
   need the corresponding linearity hypotheses.
5. A bounded `Sp2|automorphy|mobius|weil` search in the inspected Julia
   `KreinGrassmannClifford` and `NuclearTDualityArchetypes` roots returned no
   hits; a numerical implementation of those exact declared maps is an open
   cross-language task.
6. A bounded case-insensitive search for `hilbert.?metric`,
   `birkhoff.?contract`, `thompson.?metric`, `upperGauge`, and
   `projective.?distance` under `/home/goutev/ge64-model/src`,
   `/home/goutev/ge64-model/test`, and
   `/home/goutev/math-physics-workbench/julia` returned no hits. This records
   the gap in those searched roots; the SPD-cone routine in this checkout is
   outside those roots, and no arbitrary-proper-cone Julia implementation was
   found. It is not a whole-system absence claim.
7. The local graph index manifests were unavailable in the observed checkout
   state; no graph refresh was run. The independent workbench poset is not
   treated as proof evidence.
8. Every negative result in this record is scoped to its exact query, path,
   and file extensions. No universal absence claim follows from a lexical
   search.
9. The visible transcript's proposed identifications from structure constants
   to one log-determinant potential, from an associator to a graded component,
   and from a finite nilpotent map to a spacetime/twistor invariant require
   explicit carrier maps and compatibility equations. The source map does not
   infer those edges from terminology alone.

This inventory organizes the actual definitions, theorem contracts,
algorithms, and source dependencies. Domain-specific historical labels are
kept as identifiers for these mathematical objects, not used as additional
premises.

## Crosswalk for the modular / lattice / finite-stage sequence

The repeated “Erlangen 2.0” discussion reduces to the following distinct
carriers. “Established” means the named Lean owner contains the stated
proposition; it does not validate the physical or ontological interpretation
attached to it in the prose.

| Conversation archetype | Current owner and exact formal content | Remaining bridge / scope boundary |
|---|---|---|
| Operator modular action and log potential | `Algebraic/OperatorModularForms.lean` defines `Sp2` over a possibly noncommutative `StarRing`, Möbius maps with a supplied denominator unit, automorphy composition, and bimodule covariance. `PureMath/OperatorSiegelLogCocycle.lean` proves positive-imaginary-part congruence, a finite-matrix trace-log/determinant cocycle, and bimodule transformation laws. | These are algebraic and finite-matrix claims with explicit unit/positivity hypotheses. They do not define operator-valued modular forms on an arbitrary derivation ring or identify the potential with a torus-Laplacian determinant in general. |
| Ramanujan / quasi-modular derivations | `PureMath/OperatorQuasiModularDerivations.lean` realizes the three generators on `MvPolynomial (Fin 3) K`, proves the commutator `sl₂` relations in characteristic zero, and treats square-zero perturbations with additional inverse/remainder hypotheses. `PureMath/RankinCohenHopfAlgebra.lean` defines formal Rankin–Cohen brackets, a formal power-series star product, associativity, and an `H₁` presentation/representation. | The Lean carrier is a polynomial algebra with a formal derivation. It does not prove the analytic identity `E₂ = D log Δ`, modular transformation laws for analytic functions, or a five-grading from adjoining spinor sectors. |
| Cantor streams and bitword hopping | `PureMath/CantorBitwordLattice.lean` defines the one-way deinterleaving and two-way split equivalences; a normalized arithmetic carry identity; lane-zero addition/forward and backward torus hopping; and contiguous-lane SWAR addition. This task adds `dilated_lane_add`, reducing arbitrary offset-lane addition to the proved lane-zero identity after source alignment. | These identities use unbounded `ℕ` bit arithmetic. Fixed-width `UInt64` truncation, Julia/CUDA execution, axis alignment code, and timing require separate implementation-level evidence. The carry equation alone does not prove a nontrivial group-cohomology extension. |
| Narain / Golay / Leech | `PureMath/NarainBitwordLattice.lean` proves Witt-form and integer skew-shear identities. `PureMath/GolayLeechNarain.lean` defines the bordered Golay generator and proves self-orthogonality, double-even generator rows, Construction-A/B divisibility facts, Lucas nullity, null-shear square-zero, and Gram-form sheet-swap/shear identities. `Synthesis/LeechGolayNarainBridge.lean` also develops Golay self-duality/minimum distance and the real null-shear kernel/range quotient dimension. | The real vector-space quotient calculation is not by itself an isometry of the integral quotient lattice with the Leech lattice. Likewise, a Witt doubling theorem from a self-dual Leech lattice requires an explicit lattice dual/basis construction, beyond the formal bilinear identities. |
| CRT / Ozaki arithmetic | `Canonical/OzakiISliceExactness.lean` and `Canonical/OzakiIICRTExactness.lean` formalize finite slice/reconstruction statements with their range hypotheses. `PureMath/OzakiNarainLeechCRT.lean` gives finite CRT uniqueness, reduction of square-zero matrices and Narain identities. `PureMath/OrthogonalGrassmannianNarainCRT.lean` defines real/integer/modular split-orthogonal carriers, reduction homomorphisms, action compatibility, nilpotent descent, and bounded CRT uniqueness. | Reduction is a homomorphism, not generally an injection. Signed exact reconstruction needs a product-modulus bound. These declarations do not certify a particular Tensor Core kernel or imply continuous/discrete moduli-space equivalence. |
| Clifford reflections, rotors, and Cayley maps | `Clifford/RealQuadraticReflectionCartanDieudonne.lean`, `Clifford/Cl55WittCartanDieudonneFull.lean`, and `PureMath/TripotentCliffordKrein.lean` cover reflection/PIN lifting at their stated quadratic-space carriers. `Clifford/DiracCl13KreinCayleyCPT.lean` contains a rational Cayley-Hestenes rotor under inverse and metric hypotheses. | A finite or rational rotor identity does not show that the arithmetic Narain group generates the full real Lie group, nor that every point of a continuous Grassmannian is obtained from finite lattice reflections. That proposed identification remains open. |
| Super-Grassmannian / pure-spinor compatibility | `SuperGrassmannian/TripotentFrameHomogeneousOrbit.lean` and `Twistor/ThoulessPureSpinorBruhatLift.lean` supply finite-dimensional orbit/pure-spinor constructions. `PureMath/OrthogonalGrassmannianNarainCRT.lean` gives isotropic involutions/projectors for a split form; `Synthesis/PureSpinorNarainCRTCompatibility.lean` proves a common integral skew parameter satisfies the stated real pure-spinor equations and integer Narain shear law. | The compatibility theorem shares a parameter; it is not a bijection or equivalence between the pure-spinor variety, the full orthogonal Grassmannian, and a lattice. |
| Filtered stages, Cantor boundary, and Bost–Connes | `Canonical/UHFInductiveColimitBoundary.lean` identifies finite-cylinder observables with functions depending on a finite prefix and proves this range is proper in all boundary functions. `Canonical/UHFInductiveColimitBoundaryTopology.lean` and `Canonical/UHFInductiveColimitBoundaryInverseLimit.lean` provide the product-topology/density and inverse-limit constructions. `Canonical/BostConnesColimitKMSBridge.lean` formulates a separate completed-algebra/GNS/KMS bridge with explicit data and conditional Bost–Connes scaling hypotheses. | A finite-stage algebraic direct limit, a topological inverse limit, a norm completion, a Bost–Connes KMS system, and Penrose conformal infinity are different constructions. No theorem here identifies the latter two with the Cantor-boundary colimit or with a nuclear phase transition. |
| Finite information and physical cutoffs | `Canonical/BekensteinBound.lean` contains finite-dimensional barrier/entropy inequalities; `Canonical/BekensteinHawkingEntropyAreaBridge.lean` states an entropy-area bound. The finite-prefix theorem above is a precise mathematical model of finite observation depth. | A regulator or cutoff does not negate the mathematical existence of `ℝ`. A generic real need not be algorithmically describable, but the Bekenstein bound concerns physical entropy under its hypotheses; it does not prove that a coordinate stores an infinite physical bit string or that real numbers are physically impossible. |
| Julia / CUDA execution | `ge64-model/src/Algebra/OzakiIterativeDrazin.jl` and the current checkout’s `backend/cuda/OzakiInt8Gemm.cu` are executable algorithm sources; their dispatch, bounds, and residuals must be checked for the concrete run. | Source presence is not evidence of an executed GPU path, an end-to-end exact Narain/Leech computation, a certified nuclear residual, or an allocation/throughput claim. No such benchmark is established by the Lean theorems above. |
| v-2RDM P/Q/G positivity and SDP bounds | `OperatorAlgebra/Variational2RDMLowerBound.lean` defines finite-mode P, Q, antisymmetrized Q, and particle-hole G matrices, CAR contraction identities, generic SDP bracketing/trace-duality bounds, and Slater-specific P/Q/G PSD theorems. It uses real scalar matrix data and explicit finite-index hypotheses. This task adds `carGGramMatrix` in the explicit `⟨(a_p†a_q)†(a_r†a_s)⟩` convention and proves it is the pair-swap reindexing of the existing valid reverse-index `carGMatrix`; its PSD follows by that permutation. It also proves a four-permutation identity when both the coefficient tensor and fermionic monomial are antisymmetric in each index pair. | The source owner does not provide a complete interacting v-2RDM SDP, a Hamiltonian/energy-tensor evaluation, or integration with a log-det barrier. The four-term lemma is conditional on the stated antisymmetries; no repository pairing-tensor prototype was found in the bounded owner search, so the specific `V2` example still needs its exact index and summation convention supplied. The log-det/Dikin owners prove cone/barrier facts separately; a feasible-set/constraint-map bridge is open. |
| Soloviev QPM / multi-phonon hierarchy | `Physics/SolovievPhononCorrections.lean` proves ordered-pair CAR phonon commutators and normalization identities; `Physics/SolovievTwoModePhonon.lean` instantiates a four-state two-mode CAR model and grades pair creation/annihilation; `Physics/SolovievQuasiparticlePhononEigenproblem.lean` and `Nuclear/SolovievQuasiparticlePhononEigenproblem.lean` prove finite two-level eigenproblem/secular-determinant facts. `Nuclear/NuclearPhononRPAAlgebra.lean` states the finite-matrix CCR obstruction. | These are pair-level CAR results and a 2×2 projected eigenproblem, not Soloviev's full angular-momentum-coupled multi-phonon secular equation or an untruncated 2-/3-phonon calculation. The supplied Julia prototype is not a source file in the checked-out repository. Its diagonal zero-frequency example is semisimple (index 1), not an index-2 Jordan block; a Drazin core projector removes that zero eigenspace only for the specified matrix and does not alone prove zero coupling/leakage in a constructed multi-phonon space. Rounding `W` to integers and dividing a CRT-reconstructed product by `scale²` gives the exact product of the quantized entries, not exact FP64 GEMM; signed centered CRT recovery also needs a modulus bound. No Tensor Core run or large-space benchmark is established here. |

The new offset-lane theorem in `PureMath/CantorBitwordLattice.lean` has the
explicit statement
`(dilateLane d b r x + laneCompMaskAt d b r + dilateLane d b r y) &&& laneMaskAt d b r = dilateLane d b r (x + y)`.
It is proved from `dilated_add` and `and_add_two_pow_mul`; the hypotheses are
`1 ≤ d` and `r < d`. The Lean source check establishes this proposition over
natural numbers only. It does not discharge the finite-word or cross-language
contracts listed in the table.

The v-2RDM entry is likewise a source-level owner mapping, not a claim that
all ensemble-representability or interacting-SDP constraints are present. In
the current owner, `carGMatrix` uses the standard reverse-index ordering
`⟨a_p† a_q a_s† a_r⟩`; `carGGramMatrix` spells out the operator Gram ordering
`⟨a_q† a_p a_r† a_s⟩` and is exactly that matrix under simultaneous pair-label
swap, using the declared antisymmetry of `D2`. Therefore the malformed
same-direction ordering `⟨a_p† a_q a_r† a_s⟩` is not introduced. For a full
ordered four-index interaction sum, the factor-four normalization theorem
requires antisymmetry of both coefficient and operator tensors in the two
index pairs; it does not infer the interaction tensor or fill missing
permutations in an external implementation.

The QPM claims are mapped to the existing CAR and two-level eigenproblem
owners rather than promoted as an end-to-end pipeline. In particular, a matrix
`diag(0, ω₂, …)` with nonzero `ωᵢ` is not square-zero: its zero mode is
semisimple, while an index-2 nilpotent Jordan block has a nonzero nilpotent
part whose square vanishes. The Drazin projector can remove the former from a
specified one-phonon coefficient space, but propagation of that projection
through phonon coupling tensors requires a compatibility theorem. The CRT
description in the proposal likewise needs integer inputs plus explicit
centered-reconstruction bounds before it supports an exactness claim.
