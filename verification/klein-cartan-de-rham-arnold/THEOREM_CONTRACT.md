# Klein–Cartan–De Rham–Arnold Bridge Contract

## Intake and scope

The source is the user-provided proposed Lean module and accompanying prose in
the active conversation. The Lean artifacts under review are:

- `lean/InfoGeometry/OperatorAlgebra/KleinCartanDeRhamArnoldBridge.lean`
- `lean/InfoGeometry/OperatorAlgebra/QuantumKleinBottleOrbifoldBridge.lean`
- `lean/InfoGeometry/Canonical/QuantumTorusKleinBottleF21.lean`

The theorem-bearing scope is finite algebra over the carriers and typeclasses
in those declarations. Statements about analytic Berry bundles, the topology
of a Klein bottle, a full `SL(2, ℤ)` action, string theory, physical
orientifolds, `sdiff(T²)` limits, or classification of geometric spaces are
interpretations or separate open work unless an owner constructs and proves
the required maps and structures.

## Claim ledger

| Claim | Exact source-level scope | Required hypotheses / status |
|---|---|---|
| Krein isotropy | `klein_isotropy_of_zero_eq_chiralKrein` characterizes the stated block-matrix equations for a unit-valued `2 × 2` matrix over a `Ring` with `StarRing`, self-adjoint unit metric, and the displayed hypotheses. | Conditional algebraic theorem. It does not construct a homogeneous-space quotient. |
| Grassmann projector | `grassmannProjector_idem_krein_equivariant` proves idempotence, Krein self-adjointness, and the stated equivariance under its explicit invertibility and congruence witnesses. | Conditional algebraic theorem. It is not a noncommutative exterior-power or Plücker construction. |
| DGA identities and Berry edge | `GradedDGA` assumes a ring endomorphism involution and an additive square-zero graded derivation. Its Maurer–Cartan, Bianchi, gauge covariance, projector parallelism, curvature, and matrix lift are algebraic consequences. | Conditional on the structure fields; no differential forms, topology, or analytic connection are constructed. |
| Weyl mode identities | `weylMode_mul_and_sdiff_bracket` and `weylSymMode_mul_and_sine_bracket` are identities for unit generators satisfying the stated central Weyl relation. | Conditional algebraic theorem; no irrational torus completion or classical limit is included. |
| Lax power / trace | `ad_pow_eq_sum_telescoping` identifies the finite sum with a commutator; `arnold_euler_casimir_conservation` applies an explicitly cyclic additive map. | Conditional algebraic theorem; no Euler PDE or time evolution is defined. |
| Klein and metaplectic relations | The bridge proves matrix-unit relations and the displayed generator-pair relation/defect formulas, including the F21 and F22 conditional statements. | These are relation checks on named generators, not a presentation quotient, fundamental-group representation, or full modular-group action. |

## Carriers, conventions, and dependencies

- Block matrices are `Matrix (Fin 2) (Fin 2) A`; multiplication is ordinary
  matrix multiplication over the possibly noncommutative associative ring.
- Weyl generators are units `g h ζ q : Aˣ`; centrality is supplied as an
  explicit hypothesis. Exponents in the mode identities are integers.
- DGA products are associative ring products. The grading and differential
  laws are fields of `GradedDGA`, not topological or analytic structures.
- The Berry theorem depends on the projector idempotence result plus evenness
  under the DGA grading; the master theorem then packages these dependencies
  with the separate Cartan and Weyl identities.
- The finite Klein matrix relation is `glideUnit u * transUnit b *
  (glideUnit u)⁻¹`; word-injectivity is stated for the normal-word map and
  does not itself prove a group-presentation normal-form theorem.

## Verification target and remaining debt

Required evidence is a successful locked standalone Lean check for each added
owner, followed by a locked Lake build for the imported owner modules, plus
placeholder and axiom-dependency review. Static scans are not kernel evidence.
At contract creation, the focused Lake build had failed in the pre-existing
`InfoGeometry.Canonical.AlbertCayleyDickson` dependency before reaching the
bridge, while standalone and second-owner checks were queued. Therefore the
bridge theorems are **not yet classified as kernel verified**. Record actual
commands and terminal results here after the queue completes; do not infer
whole-repository success from a narrow owner check.

A subsequent `InfoGeometry.OperatorAlgebra.All` build also failed in unrelated
owners including `InfoGeometry.OperatorAlgebra.PeirceSpine.Homogenized` and
`InfoGeometry.Canonical.AlbertCayleyDickson`. That broad failure is not a
diagnostic for either bridge. The queued bridge checks remain the verification
target.

The first standalone check of `QuantumTorusKleinBottleF21.lean` exposed missing
imports for the `Ring` binder and `noncomm_ring` tactic; the resulting later
messages were cascades. Explicit imports, explicit unit coercions, and a
shadowing correction were added. The repeat locked standalone check completed
successfully. A standalone Albert owner check reported the known open transport
goals. Those local proofs were restored to explicit componentwise rewrites. A
locked standalone Albert check completed with exit 0 and warnings.

## Latest focused owner result

A locked Lake build of `InfoGeometry.Canonical.OpCDCayleyDicksonCocycle` was run
after repairs with
`python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.OpCDCayleyDicksonCocycle`.
It completed successfully (3098 jobs), with warnings. The repairs include the
`OpCD` additive-group scalar laws, the star-aporia calculation, and the
congruence-cocycle product, inverse, composition, Galois, and Albert-step
equivalence proofs. This confirms only that owner and its dependency build.

The subsequent locked Lake build of
`InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge` exited 1 before
reaching that owner. Its required dependency
`InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge` failed with
multiple elaboration goals (including matrix-coordinate expansion and the
Koszul/Clifford transport section); downstream bridge diagnostics are therefore
not available from that build. The current source excerpt for the latter owner
contains no literal `sorry`/`admit`/`axiom` match, but its compilation failure
remains the blocking evidence. `QuantumKleinBottleOrbifoldBridge` imports the
Klein–Cartan bridge and is consequently not yet validated. No whole-repository
build or declaration-axiom audit has been completed.
