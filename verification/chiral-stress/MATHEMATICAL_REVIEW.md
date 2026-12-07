# Independent mathematical and source review

## Final A-A disposition — 2026-12-07

**PASS within the declared algebraic scope.** The independent reviewer
`physics_reference_check` inspected the three owner files, their relevant
imported definitions and proofs, the audit companion, theorem contract, and
README. The reviewer did not author the owner declarations, change the owners,
or run Lean, builds, tests, or axiom-output verification. This document records
mathematical and source review only; it is not compiler or integration acceptance.

The source baseline is
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. Final reviewed file hashes:

| File | SHA-256 |
|---|---|
| `lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean` | `88c8ac72b913f6ca16939c5e59c0008175b1f7d520410df4cc18e5aa02350c42` |
| `lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean` | `0a92a829ca6156e49a9caf65a703e0ce96cddbfcdbf35362c06c4d003c22511e` |
| `lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean` | `37f79c15ef3cf354f81b32e5d209558cc54d1801b3cc47216692b4bfac79e531` |
| `verification/chiral-stress/Audit.lean` | `940e19ebe000ede30b94ee48320f910c984387a5bd0a4e1bb7b3c6d228b398d9` |
| `verification/chiral-stress/THEOREM_CONTRACT.md` | `ca2393e60778d0780c40498f7a17a751dfa380edfa17a8f1ba230c14ba8bdbeb` |
| `verification/chiral-stress/README.md` | `63efcaae3269b3d480adbacb1538818de393828e817e97168819e077411a3714` |

## Findings

- The ordered quadratic stress identity follows from the displayed linearity
  and Leibniz hypotheses. Its gradient specialization retains both
  `∇ad_[e_i,e_j] μ` and `[F_ij,μ]`. The conservation hypotheses are sufficient
  conditions, not claims of necessity. Component divergence is explicitly
  distinguished from a spacetime tensor divergence with index connections.
- The optional choice `Γ=dμ` correctly gives
  `F(x,y)=[D_x μ,D_y μ]` by the existing CE identity `d₁ d₀=0`. Its adjoint
  action on the potential is `D_x μ+[D_x μ,μ]`.
- The optional choice `Γ_x=t(x)•μ` has commuting connection values without
  assuming that `μ` is central. Its curvature has the correct bracket sign:
  `t(y)•D_x μ-t(x)•D_y μ-t([x,y])•μ`. The spatial/unit-temporal specialization
  correctly retains the hypothesis `t([x,u])=0`. The documentation now states
  that the clock is `R`-valued and its values are constant under the derivations;
  varying coefficient functions would require additional derivative terms.
- The Pauli bridge uses the actual fundamental connection on the regular
  module. Its split `(+,+,-)` square preserves `L_F`, all direction brackets,
  and the noncentral mass-gradient identity
  `[L_m,∇fund_x]=-L_(∇ad_x m)`. The opposite offdiagonal blocks in the doubled
  square have the correct signs. Central curvature remains visible.
- Cyclicity removes a bare commutator but gives the nontrivial weighted identity
  `τ({u,[F,μ]})=τ([μ,u]F)+τ([μ,u]F)`. The stated commuting condition is sufficient
  for vanishing. The real `2×2` matrices in the audit mathematically give
  `[F,μ]=2u`, the weighted product `4I`, and trace `8`.
- The audit companion lists all 39 public owner declarations and the matrix
  witness. Printed axiom dependencies and successful elaboration are separate
  execution results; this review does not certify them.

No missing algebraic hypothesis or incorrect multiplication order/sign was
found. The operators remain noncommutative, inverse use is through certified
units, and no new proof hole, custom axiom, or vacuous target was observed in
the reviewed source.

## Scope and remaining acceptance

The potential-to-connection maps are explicit choices relative to the supplied
derivative action and trivialization. They are not unique or gauge-natural
reconstructions, and neither is identified with a Maurer–Cartan frame connection.
The proofs do not establish an emergent metric, Poisson or constitutive law,
physical Hilbert stress tensor, four-dimensional Lorentz spinor bundle,
unbounded-operator domain, or quantum ABJ/gravitational/conformal anomaly.

Compiler, axiom-output, dependency, and integration-gate results belong in the
independent verification record. Any subsequent proof repair changes the source
hash and requires review of that exact revised source before this disposition
is carried forward.

## Proof-script repair closure — 2026-12-07

**A-A PASS carried forward to the exact revised sources below.** The same
independent reviewer inspected the unstaged owner diff against the preceding
staged review version. No builds or tests were run for this review.

| Revised owner | SHA-256 |
|---|---|
| `lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean` | `ea7bc9a82b4b388f6b82f0b190c6f51dcf4f249f8cea9e6306b0c11784224db5` |
| `lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean` | `1a98d18fcacb290114661855bc8835815ffb7d0f6c94225a8b93ff4e1643b18a` |
| `lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean` (unchanged) | `37f79c15ef3cf354f81b32e5d209558cc54d1801b3cc47216692b4bfac79e531` |

The Dirac edits consistently rename a local binder from `∇` to `nabla`;
its definition, occurrences, and mathematical statement are unchanged.
Stress edits make the scalar identity simplification explicit, obtain
pointwise zero curvature by evaluating the existing equality, unfold unit
transport at zero, update the conditional simplification lemma, and remove
a redundant trailing tactic. These changes do not alter conclusions or add
assumptions. `covariantGradient_curl` is appropriately generalized by omitting
unused `Fintype I` and `DecidableEq I` instances: that identity evaluates two
components and does not use a finite sum or decidable equality.

No new mathematical defect or change to the recorded interpretation limits
was found. This closure concerns source semantics only; whether the revised
scripts elaborate and satisfy axiom or integration gates remains for the
separate verification record.

## Explicit noncommutation witness closure — 2026-12-07

**A-A PASS carried forward.** The independent reviewer inspected the exact
audit-companion and documentation diff adding
`realMatrix_potential_weight_noncommute`. For its specified real matrices,
the `(0,1)` entry of `mu * weight` is `1`, whereas that of `weight * mu`
is `-1`. Applying the proposed matrix equality to this entry therefore
gives the contradiction used by the proof. This is a genuine noncommutative
finite witness for the same potential and weight appearing in the trace-`8`
example. It introduces no extra hypothesis, owner change, or change to a gate.

| Revised artifact | SHA-256 |
|---|---|
| `verification/chiral-stress/Audit.lean` | `4665f82102f1d44750827f3dcd0de9a621da00e2c366f4e1031f5388cdd267ee` |
| `verification/chiral-stress/README.md` | `edbecef73405fded492e05ee40b4ea10fb841b633868eee9f07958869f5a49a1` |
| `verification/chiral-stress/THEOREM_CONTRACT.md` | `da1dfd31093de28dda44108add8288298d388c777d4ed5fc8483dafdad80d293` |

The audit now lists all **39 public owner declarations plus two witnesses**,
for **41** axiom-print requests. The README and contract correctly describe
the additional witness. All three owner hashes remain those recorded in the
proof-script repair closure above. The earlier finite-model and physical
interpretation limits remain unchanged.

No builds, tests, or axiom-output verification were run by this reviewer.
This closure approves the added proposition and source semantics; execution
results and remaining gate outcomes belong to the separate verification record.

## Existential witness presentation closure — 2026-12-07

**A-A PASS carried forward** to `verification/chiral-stress/Audit.lean` at
SHA-256 `5ceb451b806c4433a9b3edbbc37bac8c28c20a90da86bd4fc6749c8bdf821652`.
The reviewer inspected the exact diff. The noncommutation declaration now
states the closed existential proposition that the real `2×2` matrix ring
contains a noncommuting pair. Its proof explicitly supplies the same diagonal
potential and offdiagonal weight, then uses the unchanged `(0,1)` entry
contradiction.

This changes the exported statement from the particular pair's inequality
to an existential conclusion; the particular pair is exhibited in the proof,
not named in the proposition. That precise scope is sufficient for the
declared noncommutative-carrier witness, and the separate trace-`8` theorem
still states its exact matrices. No owner statement or gate implementation
is changed. The audit count remains 39 public owner declarations plus two
witnesses, totaling 41 axiom-print requests.

This was source/mathematical review only. No builds, tests, or axiom-output
verification were run, and the existing physical interpretation limits remain.
