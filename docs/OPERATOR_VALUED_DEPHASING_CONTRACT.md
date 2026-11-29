# Operator-valued grading dephasing: theorem contract

## Provenance and intent

This task starts from the user's proposed `OperatorTowerLindbladBridge` module
and its accompanying kernel, rate, and physical interpretations. The intended
finite statement concerns the **entire** algebra `Matrix (Fin 2) (Fin 2) B`
for an arbitrary unital, possibly noncommutative ring `B`.

The implementation checkout starts at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, on
`feat/modular-dephasing-square`. Earlier unpushed local work discussed in the
conversation is unavailable in this runtime. This change does not claim to
recover those commits or their verification artifacts.

## Native owners and dependency order

1. `Algebra.IdempotentProjector` owns `IsIdempotent`, complementary
   idempotents, and the four Peirce corners.
2. `Algebra.PeirceDeWittChiralSplit` owns `grading`, `evenPart`, and
   `oddPart`, with the decomposition of every ring element.
3. `Algebra.PeirceParityClosure` proves
   `oddPart_eq_double_commutator` and `oddPart_zero_iff_commute` without
   cancellation assumptions.
4. `Algebra.PeirceParityTorsion` owns exact torsion obstructions. This change
   extends it with the grading commutator, its square, and kernel conditions.
5. `Clifford.OperatorValuedJones` owns `Gamma_mat = diag(1,-1)`.
   The downstream dephasing owner specializes the Peirce result using native
   `Matrix.single`, `Matrix.diagonal`, `Matrix.diag`, and `Matrix.scalar`.
6. A separate boundary owner gives concrete counterexamples, and a declaration
   audit checks the complete changed/new mathematical owners and reused owners.

No second matrix-unit API, custom commutator, replacement matrix carrier, or
complex coordinate generator is introduced. The bounded recursive import
search found no literal full `Mathlib` import in the selected owner closure.

## Exact mathematical targets

For an idempotent `p` in an arbitrary ring `A`, put
`g = grading p = 2*p - 1`. The native odd projection satisfies

\[
[p,[p,x]]=\operatorname{oddPart}_p(x),\qquad
[g,x]=2\,[p,x],\qquad
[g,[g,x]]=4\,\operatorname{oddPart}_p(x).
\]

Multipliers here are repeated addition. The first equality is reused from
the existing owner. The exact zero condition for the third equality is
`4 • oddPart p x = 0`. If doubling on `A` is injective, the zero condition is
equivalent to `p*x = x*p`, and to the vanishing of the first grading
commutator. The injectivity premise is supplied, not constructed for every
ring. The idempotent double-commutator kernel needs no such premise.

On the full `2 × 2` matrix algebra, the specializations are

\[
[\Gamma,X]=
\begin{pmatrix}0&2X_{01}\\-2X_{10}&0\end{pmatrix},\qquad
[\Gamma,[\Gamma,X]]=4\bigl(X-\operatorname{diagonal}(\operatorname{diag}X)\bigr).
\]

This recovers the four matrix-unit identities, but also covers arbitrary
noncommuting entries. Diagonal matrices, including coefficient scalar
matrices, are annihilated. Standard matrix units commute with coefficient
scalar matrices; neither family is asserted to be in the ambient center.

## Refutations and limits

- Over `ZMod 4`, the first commutator of `E01` is nonzero and its square is
  zero. Thus the two kernels need not coincide over arbitrary rings.
- Over `ZMod 2`, the grading is the identity and both commutators vanish on
  the whole matrix algebra, including off-diagonal matrices.
- Even over the reals, a collective two-bit grading has an off-diagonal
  matrix unit between `01` and `10` in its centralizer. A one-bit kernel
  theorem does not identify the full word diagonal at every tower level.
- Characteristic zero by itself does not imply injective doubling:
  `ℤ × ZMod 4` is a counterexample to that inference.
- The coefficient `4` changes quadratically if the grading is rescaled.
  It does not identify a dissipative time scale with a Jones index,
  exceptional-point monodromy, or a gravitational entropy coefficient.

The first three counterexamples have named Lean declarations in the boundary
owner. The characteristic-zero product example and the scaling observation
are explanatory mathematics, without additional Lean theorem claims. The
two-bit example uses the explicit index `Fin 2 × Fin 2`; it does not assert a
new transport theorem to a separately defined `BitWord 2` carrier.

The code proves finite associative-ring identities. No positivity, star
structure, completely positive semigroup, trace, exponential convergence,
Tomita–Takesaki modular group, subfactor index, analytic completion, or
gravitational law is constructed by this task. Those claims require separate
carriers, hypotheses, maps, and proofs.

## Verification record

Use the pinned Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, through the maintained focused
wrapper `verification/clifford-peirce-walsh/check.py`. This is a scoped build
of canonical repository sources, not a whole-repository certificate.

Required evidence: build the selected owners; elaborate a declaration audit;
inspect actual `#print axioms` results; scan the staged proof surface; obtain
independent semantic and verification reviews. No custom axioms, proof holes,
unsafe bypasses, or `native_decide` are admissible. Use of Lean's foundational
axioms must be reported honestly rather than called an empty dependency list.

The final aggregate build on 2026-11-29 exited successfully:

```bash
python3 verification/clifford-peirce-walsh/check.py build \
  InfoGeometry.Canonical.OperatorValuedDephasingAudit
```

It checked the canonical sources above and their required imports. The new
and changed owners emitted no warnings. The build replayed one pre-existing
unused-simp-argument warning in `Clifford.OperatorValuedJones`; that owner was
not edited by this task.

The executable audit observed 297 declarations and 243 theorems (including
generated declarations) in seven owners:

| Owner | Audited declarations |
|---|---:|
| `Algebra.PeirceParityTorsion` | 11 |
| `Clifford.OperatorValuedJonesDephasing` | 20 |
| `Canonical.OperatorValuedDephasingBoundaries` | 7 |
| `Algebra.PeirceParityClosure` | 35 |
| `Algebra.PeirceDeWittChiralSplit` | 95 |
| `Algebra.IdempotentProjector` | 37 |
| `Clifford.OperatorValuedJones` | 92 |

The observed axiom union was `[propext, Classical.choice, Quot.sound]`.
The general grading-square identity individually used `[propext]`; the
matrix-square identity, its diagonal-kernel corollary, the matrix-unit action,
and the characteristic-four counterexample each used the three foundations.
Thus the accepted claim is absence of additional axioms, not an empty axiom
dependency list. The guard also passed its missing/empty-owner and
unsafe/partial-declaration checks.

The user's original block was separately checked verbatim and failed on the
absent `Mathlib.Data.Matrix.Notation` module in this pinned Mathlib. A second
diagnostic changing only that import to
`Mathlib.LinearAlgebra.Matrix.Notation` reached the explicit `B` argument
errors (`Type` supplied where `Fin 2` was expected). Those draft files were
not promoted as owners.

Independent semantic review and final independent QA both passed. QA used a
single maintained `check.py env python3 ...` transaction to retain the shared
lock across the focused aggregate build and fresh `lean` elaborations of all
three mathematical owners and the audit. Every command exited zero; the fresh
audit independently reproduced the counts and axiom readbacks above. The
mathematical source and index hashes were unchanged throughout verification.

The final strict staged proof gate, strict OpenGauss screener, strict refuter,
static Gate 4 review, scoped semantic-content audit, and staged whitespace
check all exited zero, with no findings. Static Gate 4 explicitly reported
`STATIC_REVIEW_PASSED_KERNEL_UNVERIFIED`; its lexical review is separate from
the executed Lean evidence. The semantic-content audit read all four selected
Lean files and found no blocking or review findings.

Acceptance is limited to the finite associative-ring statements in this
contract. Root/default builds and unrelated project surfaces were not
certified. The patch adds 29 named theorems and one finite grading definition.
