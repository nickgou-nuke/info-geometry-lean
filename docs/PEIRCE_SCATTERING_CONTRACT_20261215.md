# Peirce scattering: theorem contract and source audit

## Provenance and intended scope

Intake: user-supplied circuit / Odessa–Moscow operator theory / Siegel-domain
chronology in the conversation of 2026-12-15. The intake proposes
`S=(Z-1)(Z+1)^{-1}`, `W* J W <= J`,
`PG_P(W)=(PW+Q)(QW+P)^{-1}`, and
`Theta(z)=1+2i C*(z-T)^{-1} C J`, and interprets these as a single historical
line leading to operator Siegel geometry and modular theory. These are source
claims for audit, not pre-existing proof certificates.

The task preserves the noncommutative algebra and certifies every inverse.
Historical attribution, circuit realization, analytic factorization,
arithmetic automorphic forms, and Tomita–Takesaki theory require separate
evidence or constructions.

## Existing owners inspected

- `OperatorAlgebra.PeirceSpine.Basic`: `invS P = P-(1-P)` and the existing
  arbitrary-ring Peirce algebra. This is the reused grading owner.
- `OperatorAlgebra.PeirceSpine.StarGrading`: adjoint and grading identities.
- `OperatorAlgebra.NoncommutativeCayleyPair`: explicit two-sided resolvents
  and the opposite-sign Cayley convention.
- `OperatorAlgebra.PeirceMoebiusCocycle`: corner-valued graph fractions and
  padded-unit inverse certificates. This is not the PG transform of a whole
  transfer operator.
- `OperatorAlgebra.TomitaMobiusKreinR3Bridge`: `cayleySquashUnit` and
  `diskKernel_cayleySquash` already state the full two-point Cayley kernel
  identity, as well as operator automorphy kernels. No duplicate Cayley API
  is introduced by this task.
- Native Mathlib `IsStarProjection`, `Units`, `StarOrderedRing`, and
  `IsUnit.star_left_conjugate_nonneg_iff` provide the required carrier and cone.

The filename `PeircePotapovGinzburgCayley.lean` in the intake was not found
in the searched current checkouts or the upstream default-branch search.
The new owner has this name under `lean/InfoGeometry/OperatorAlgebra/`.

## Contract

Carrier: arbitrary associative unital ring `A`; a star ring for adjoint laws;
a native partially ordered `StarOrderedRing` for inequalities. No complex
scalar is used. `P` is an idempotent for involution and a star projection for
defect transport. `u : Aˣ` has value `(1-P)*W+P`.

1. Construct numerator, denominator and PG using the certified unit.
2. Prove the polynomial exchange identities.
3. Prove the transformed denominator equals `u^{-1}` and PG is involutive.
4. Prove the two-point kernel identity and its diagonal defect congruence.
5. Deduce lossless equality and passive inequality equivalences.
6. Prove the transfer-defect product law and closure of passive cascades.
7. Prove the actual noncommutative feedback elimination law separately;
   distinguish this binary Redheffer operation from the unary PG map.
8. Use the PG graph equation to prove `PG(W2*W1) = redheffer(PG(W1),PG(W2))`
   for native two-port matrices over any ring. The transfer direction is
   left-to-right, so the second transfer matrix multiplies on the left.
9. Prove the real-compatible colligation kernel from `D+star D=C*J*star C`,
   `star J=J`, `J*J=1`, and certified units `z+D` and `w+D`:
   `J-F(z)*J*star F(w)=star C*Rz*(z+star w)*star Rw*C`, where
   `F(z)=1-star C*Rz*C*J`.

The algebraic dependencies are 1 -> 2 -> 3 and 1 -> 4 -> 5;
the independent product identity gives 6, and the certified feedback inverse
gives 7. The graph equation plus 7 gives 8. The resolvent balance identity
gives 9 and its order consequences. A historical association or shared
vocabulary is not a proof edge.

## Explicit boundaries

- A `J`-contractive inequality does not automatically supply an inverse of
  `(1-P)W+P` in arbitrary operator algebras.
- Losslessness here means the displayed one-sided adjoint equality. It is not
  called unitary unless invertibility or the second adjoint identity is proved.
- The transfer inequality uses the convention chosen in the contract; reversing
  the transfer direction reverses the corresponding flux inequality.
- Positive-real analytic impedance and passive physical realization are not
  consequences of one pointwise algebraic inequality alone.
- The existing Cayley kernel theorem is an inspected owner; its old proof
  closure is not newly certified merely by this task's PG compilation.
- The Livsic formula needs a spectral half-plane and resolvent-domain
  hypothesis. Arbitrary nonselfadjoint operators are not identified with finite
  passive circuits.
- The new colligation theorem uses a square star-ring carrier, and proves the
  right-oriented inequality `F*J*star F <= J` when `0 <= z+star z`.
  It does not construct analytic realization or rectangular coupling spaces.
- `pgTransform_map` supplies algebraic equivariance under ring homomorphisms.
  Applying it to a modular automorphism requires that automorphism and its
  action on the chosen projection to be supplied by an actual modular owner.
- General operator balls and half-planes are not automatically the symmetric
  Siegel upper half-space or an arithmetic quotient carrying modular forms.
- No assertion of historical priority, absent prior modular connections, or
  first machine verification is made.

## Source review and validation

Status: **PASS for the five task modules and their imported pinned dependency closure**.
The four mathematical owners contain 36 theorems and 10 definitions.
`PeirceScatteringAudit.lean` audits all 46 declarations, with no omissions,
extra records, or duplicates.

The final normal shared-lock command was:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.OperatorAlgebra.PeirceScatteringAudit
```

Result: exit 0, `Build completed successfully (1246 jobs)`, with no warnings
or errors in the final run. The job count includes dependency checks and
cached replay; it is not a count of freshly compiled files.

The transitive axiom audit reports:

| Axiom set | Declarations |
|---|---:|
| None | 5 |
| `propext` | 13 |
| `propext`, `Quot.sound` | 7 |
| `propext`, `Classical.choice`, `Quot.sound` | 21 |

There is no `sorryAx` or other custom axiom in any of the 46 audited results.
The scoped lexical debt scan also reports zero proof holes/custom axioms, and
the scoped semantic-content audit reports zero blocking or review findings.
The strict staged proof gate passed. These source scans and the transitive
kernel-axiom audit are distinct checks.

An independent non-authoring reviewer checked the theorem contracts, factor
order, graph composition, colligation signs, noncommuting witness, final
source hashes, actual module build records, and all 46 axiom outputs. The
final verdict is PASS. Compiler-driven proof repairs made associativity,
zero-difference reasoning, and native `Fin 2` index normalization explicit;
no theorem statement or hypothesis was weakened.

Validation used an independent checkout based directly on upstream `main` at
`73513a3e99bd421f234506da4eb17d75121ac39b`, with its own project outputs and
Lake's supported local overrides for existing pinned dependencies. Each new
module's actual compiler invocation used the independent source/output paths
and excluded the original project's output root from `LEAN_PATH`. The
unchanged `PeirceSpine.Basic` artifact was reused. The existing Cayley/R3 owner
was inspected for reuse but is outside this new compilation target.

Environment: Lean 4.34.1; Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The toolchain, root manifest,
Lake configuration, and repository gates are unchanged. Publication runs the
unchanged pre-push hook on the exact final commit before creating its remote
branch.

Final build-log SHA-256:
`49b64553f0608347efc82f6ef22eb5d65017bedd625a4fdd3db8845f675111a7`.

### Reviewed Lean source hashes

| Source | SHA-256 |
|---|---|
| `PeircePotapovGinzburgCayley.lean` | `dd248e47070b38c2036418796575967d6b9feec30120c0ab4c6638b05d0316a8` |
| `RedhefferFeedback.lean` | `7d1b9e4f3944fecb4e8aa1349748950b24e119c35716842d95fb176ba78dc9b5` |
| `PassiveColligationKernel.lean` | `f3cd40a653faa8473a0874496dabb1b64ea42c79b5ef61923c7d147fa0c8f4a1` |
| `PeirceScatteringCascade.lean` | `8ff79afb147112d2090519bdd6749f1767503fc65d74bf940db6dbfd0929aa31` |
| `PeirceScatteringAudit.lean` | `e2a4252681c86fb39d5a9c689338bb2ff407ecc3acdc96121eab4172af4ad43e` |

## Supporting records

- [Original intake](PEIRCE_SCATTERING_INTAKE_20261215.md), retained as unverified
  source material.
- [Historical source audit](PEIRCE_SCATTERING_HISTORY_20261215.md), with 22 linked
  primary records, including the 1929–1930 and 1992 corrections.
