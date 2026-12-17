# Peirce, neutral geometry, and modular theory: theorem contract

## Provenance and intent

User mathematical intake, 15 December 2026: a proposed three-level dictionary
from dually flat information geometry through an idempotent/super-Grassmannian
to Tomita--Takesaki theory. The requested implementation is the algebraic
Peirce triple on the off-diagonal tangent, reusing current native Lean owners.
The upstream publication instruction in this conversation remains active.

Source baseline: `73513a3e99bd421f234506da4eb17d75121ac39b`.
Pinned environment: Lean `v4.34.1`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.
This document records theorem scope; source review is not a fresh certificate
for all existing owners named below.

### Intake claims retained for review

1. A dually flat statistical manifold with potential `log Z` has a canonical
   global para-Kähler product of primal and dual coordinates.
2. The Fisher metric and the neutral cross metric are identified.
3. For an idempotent `P`, the equation `PX + XP = X` identifies the tangent
   with `PA(1-P) ⊕ (1-P)AP`.
4. With `S = 2P - 1`, the formulas `KX = SX`, `g(X,Y) = τ(XY)`, and
   `ω(X,Y) = τ(SXY)` give the requested compatible algebraic forms.
5. Any cyclic trace makes both Peirce halves Lagrangian.
6. `ω(X,Y) = (1/2) τ(S[X,Y])` is the KKS form.
7. Replacing the cyclic trace by a supertrace gives the same geometry in the
   super case and permits a modular/positive-state interpretation.
8. Primal/dual halves are respectively a von Neumann algebra and its commutant;
   Legendre swap is modular conjugation; divergence is a log-modular
   expectation; BKM is an unimplemented next analytical step.

## Exact normalization and carriers

For a unital associative algebra, an idempotent `P` determines `Q = 1-P` and
the first-order tangent equation

\[
T_P=\{X:PX+XP=X\}=PAQ\oplus QAP.
\]

This is the tangent of the full idempotent locus at the algebraic level.
It is not by itself a construction of a smooth manifold. In `End(V)`, an
idempotent records both image and complementary kernel. The ordinary
Grassmannian of images alone has a different carrier. For a self-adjoint
projection and self-adjoint tangent, `SX` is skew-adjoint; the proposed
involution does not preserve that smaller tangent carrier.

Let `τ` be additive and cyclic. The useful division-free identity is

\[
\omega(X,Y)=\tau(SXY)=\tau(P[X,Y]).
\]

Consequently alternation can be proved without cancelling two. The displayed
half-commutator formula additionally requires two to be invertible. A distinct
plus/minus eigenspace characterization also needs a characteristic hypothesis;
in characteristic two, `S = 1`.

With tangent convention `X=[a,P]`, `Y=[b,P]`, the orientation is

\[
\omega([a,P],[b,P])=-\tau(P[a,b]).
\]

Thus the form is the negative of the KKS convention whose displayed
coadjoint-orbit formula is `+τ(P[a,b])`. The sign is a convention, not a
failure of the algebra. The odd tangent is not a Lie subalgebra; its
odd-odd commutator is even.

Cyclicity does not imply nondegeneracy. Zero trace is a countermodel. More
substantively, ordinary trace on upper triangular two-by-two real matrices,
with `P=E11`, vanishes on all products of tangent vectors. Native full matrix
trace instead separates opposite corners. The implementation must derive its
nondegeneracy from that existing theorem, or retain an explicit faithful
pairing hypothesis in a genuinely general algebra.

## Current owners and reuse decisions

| Mathematical content | Inspected current owner | Reuse decision |
| --- | --- | --- |
| First-order tangent, off-diagonal decomposition, double commutator, generator uniqueness and stabilizer | `Core/IdempotentTangent.lean` | Reuse; no duplicate tangent identities. |
| Native complex tangent submodule, odd projector, even complement | `Canonical/MatrixPeirceZorn/MatrixGeometry.lean` | Existing concrete tangent carrier. |
| Opposite-corner trace separation | `Core/PeirceMatrixTracePairing.lean` | Existing matrix nondegeneracy input. |
| Native perfect pairing and dual equivalence of opposite corners | `Core/PeirceMatrixPerfectPairing.lean` | Existing dual-pair construction. |
| Ordinary and grade-weighted trace decompositions | `OperatorAlgebra/PeirceTraceForms.lean`, `PeirceTracePairing.lean` | Reuse symmetry/sign identities; do not identify weighted trace with a symmetric metric on all matrices. |
| Tangent cyclic cancellation and triple products | `OperatorAlgebra/PeirceTangentTrace.lean` | Existing algebraic cancellation, not a manifold closedness theorem. |
| Native real matrix parity and supertrace | `OperatorAlgebra/FiniteParitySupertrace.lean` | Reuse grading, projectors, supertrace, and odd cyclicity. |
| Legendre graph isotropy, orthogonality and factor-two neutral pullback | `Geometry/LegendreGraphGeometry.lean`, `DualFlatKreinLegendreGraph.lean` | Already proved; no new graph wrapper. |
| Positive BKM cannot be anti-invariant on the same nonzero carrier | `Canonical/SouriauOnsagerBKMParaKahlerObstruction.lean` | Existing obstruction, not an open task. |
| Genuine log-partition Fréchet Hessian = centered BKM | `Canonical/NoncommutativeGibbsBKMHessianBridge.lean` | Existing noncommuting two-direction theorem. |
| Positive two-sheet density and native operator logarithm | `OperatorAlgebra/PeirceSpine/TwoSheetFunctionalCalculus.lean` | Exact Peirce-to-operator bridge after adding positive state data. |
| Two-sheet commutator and genuine resolvent integral | `OperatorAlgebra/PeirceSpine/TwoSheetModular.lean`, `TwoSheetBKM.lean`, `TwoSheetBKMReal.lean` | Already constructed; not an empty BKM socket. |
| Full matrix relative modular operator and log expectation | `Canonical/MatrixRelativeModular.lean` | Requires two strictly positive state inputs. |
| Left/right regular-representation commutants | `Canonical/ComplexMatrixTomitaCommutantDuality.lean` | Distinct from square-zero Peirce corner bimodules. |
| Actual closed Tomita adjoint square | `Canonical/ClosedTomitaAdjointSquare.lean` | General closability explicit; tracial and finite faithful instances are discharged in their own owners. |

The exact intake names `PeirceSplitVonNeumannQuotient`,
`IsotropicWittLightconeCAR`, `TomitaGraphPolarDecomposition`, and
`CStarModularRefinementGroup` were not found in the baseline checkout's
`lean/`, `src/`, or `lib/` source-file inventory. Equivalent mathematics is
mapped to inspected current owners above; no claim is made about other
branches or unmerged developments.

## New implementation contracts

### Peirce trace geometry

`OperatorAlgebra/PeirceTangentTraceForm.lean` adds six generic theorems with
carrier `Ring A` and additive cyclic `τ : A →+ M`, `AddCommGroup M`.
They prove the single-projector normalization, self-alternation, skewness,
doubled-commutator formula, equality with the existing curvature trace, and
the exact KKS generator orientation. There is no division by two.

`Canonical/PeirceTangentParaHermitian.lean` uses exactly the existing
`MatrixGeometry.tangentSpace p` on arbitrary finite **complex** matrices.
It introduces no duplicate tangent, ambient trace, or corner carrier. The
new forms are native restrictions/compositions of the existing bilinear
trace form; the corner submodules are native pullbacks of existing corner
ranges. The two arguments remain independent and need not commute.

Theorems derive `paraEquiv`, symmetry, anti-isometry, alternation and actual
nondegeneracy. Nondegeneracy follows from the existing opposite-corner trace
injectivity; it is not an assumed structure field. The positive and negative
corners are proved to be exactly the two eigenspaces, complementary, and each
equal to its own native right orthogonal for the alternating form.

The same module constructs `realTraceForm = Re Tr(XY)` and
`realSymplecticForm = Re Tr((2p-1)XY)` on the **underlying real module of that
same complex tangent**. Testing against `Y` and `iY` transfers nondegeneracy
and the exact complex-submodule orthogonals. This is not a theorem about a
real-entry matrix slice or a self-adjoint tangent. There is no new signature,
dimension, smoothness, integrability, or differential-form theorem.

Key public declarations:

- `paraMap_involutive`, `paraMap_val_eq_grading_mul`;
- `traceForm_nondegenerate`, `symplecticForm_nondegenerate`;
- `mem_positiveTangent_iff_paraMap_eq`,
  `mem_negativeTangent_iff_paraMap_eq_neg`,
  `positiveTangent_negativeTangent_isCompl`;
- `symplecticForm_orthogonal_positive`,
  `symplecticForm_orthogonal_negative`;
- `realTraceForm_nondegenerate`, `realSymplecticForm_nondegenerate`,
  `realSymplecticForm_orthogonal_positive`,
  `realSymplecticForm_orthogonal_negative`.

### Supertrace positivity and insertion

Carrier: native `Matrix n n ℝ` for an arbitrary finite index type.
Existing owner: `FiniteParitySupertrace` with diagonal weight `Γ` and
`supertrace sign A = Matrix.trace (Γ * A)`.

The substantive new classification is

\[
\bigl(\forall A\succeq0,\ \operatorname{str}_{s}(A)\ge0\bigr)
\iff \forall i,\ s_i\ge0.
\]

For involutive signs, positivity is therefore equivalent to every sign being
`+1`. A negative coordinate supplies an actual rank-one positive semidefinite
projector with ordinary trace one and supertrace minus one. The hypotheses do
not assume the desired positivity conclusion.

Double insertion `str(ΓX)=tr(X)` follows from `Γ²=1`. On products this makes
the proposed trace/supertrace metric and two-form exchange roles. A mixed-sign
matrix-unit witness establishes opposite nonzero product supertraces.

## Geometric and modular boundaries

For independent coordinates on `V ⊕ V*`, use

\[
g((v,\alpha),(w,\beta))=\beta(v)+\alpha(w),\qquad
\omega((v,\alpha),(w,\beta))=\beta(v)-\alpha(w).
\]

On a symmetric graph `v ↦ (v,Hv)`, the neutral pullback is `2H` and the
symplectic pullback is zero. Half-normalizing `g` also half-normalizes the
compatible `ω`. Positive Fisher/Hessian geometry is recovered on the graph;
it is not equal to the ambient neutral form on the same carrier.

The Fenchel--Young gap has independent arguments. At conjugate points it is
zero; with a second primal point it becomes the Bregman divergence. For a
regular common-support exponential family, the convention is

\[
F(\theta,\nabla\psi(\theta'))
=B_\psi(\theta,\theta')
=\mathrm{KL}(p_{\theta'}\Vert p_\theta).
\]

A global primal-dual product needs global affine/Legendre data. A flat
torsion-free affine connection gives a global cotangent-bundle construction.
A pointwise algebraic triple alone does not establish smoothness,
integrability, or closedness of a manifold two-form.

For the relative modular owner, the convention is

\[
\Delta_{\sigma\mid\rho}(X)=\sigma X\rho^{-1},\qquad
-\langle\sqrt\rho,\log\Delta_{\sigma\mid\rho}\sqrt\rho\rangle
=\operatorname{Tr}\rho(\log\rho-\log\sigma).
\]

The same-state expression is zero. A general Legendre swap is not thereby
identified with antiunitary modular conjugation. A supplied unitary
conjugation group is not a construction of modular flow from the state.

Supertrace has the graded cyclic sign, and cannot replace a faithful positive
state when a negative parity sector is present. A supermanifold requires an
explicit parity model and graded tensor/integrability conventions; a CAR
representation or an idempotent grading alone does not supply these.

## Independent review and validation record

Generation, mathematical review, and acceptance are separate. Algebra,
geometry, and current-owner mapping received independent read-only review.
All compiler/cache operations use `/tmp/info-geometry-build.lock`; the
user's choice to keep verification serialized is preserved. No toolchain or
dependency pins are changed.

The three mathematical modules contain 48 explicit public theorems, nine
private theorem helpers, eight public definitions, and one private
definition. These source-level counts are distinct from generated kernel
declarations.

`Canonical/PeirceParaModularAudit.lean` audits by exact imported-module
ownership, without excluding private or generated constants. It checks full
private import data and compares the module constant inventory against the
live environment in both directions. It rejects introduced axioms, unsafe
or partial declarations, and any transitive axiom outside `propext`,
`Classical.choice`, and `Quot.sound`.

Observed native build: `InfoGeometry.Canonical.PeirceParaModularAudit` and
its selected dependency closure completed successfully. The live audit
passed over **93 kernel constants**: 84 theorem constants and nine
definitions, including 17 private constants. Owner counts were 12 parity,
nine generic trace, and 72 tangent-geometry constants. The only transitive
axioms found were the three allowed foundations. Compilation and the audit
do not establish the outstanding manifold or modular identifications.

Reproducible root-checkout commands, using the pinned installed toolchain:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.PeirceParaModularAudit
python3 tools/infra/run_locked_lean.py --exclusive-lock --check-files lean/InfoGeometry/Canonical/ParityTraceFormExchange.lean lean/InfoGeometry/OperatorAlgebra/PeirceTangentTraceForm.lean lean/InfoGeometry/Canonical/PeirceTangentParaHermitian.lean lean/InfoGeometry/Canonical/PeirceParaModularAudit.lean -- -DwarningAsError=true
```

The warnings-as-errors file check passed for all four new sources, including
the live audit. The unmodified staged proof gate passed. A comment-aware
source scan found no proof holes, custom axioms, `native_decide`, unsafe, or
partial declarations. Independent semantic review accepted the generic
identities, the full tangent and real-part construction, both eigenspace
directions and complementarity, the supertrace classification, and the audit
coverage logic. All conclusions remain limited to the carriers stated here.

See the [validation receipt](peirce-para-modular-20261215/validation.json) and
the [authentic strict-check output](peirce-para-modular-20261215/strict-check.log).
The upstream PR records the result of the unmodified pre-push gate against
the exact published commit. No whole-repository or all-default-target build
is claimed. Existing dependencies emit some historical lint/deprecation
warnings; the task does not suppress those or modify their source.

## Primary literature used for scope review

- Loustau and Sanders, *Bi-Lagrangian structures and Teichmüller theory*,
  Definition 2.4 and Proposition 2.5:
  <https://brice.loustau.eu/ressources/BiLagrangian.pdf>.
- Fox, *Einstein-like geometric structures on surfaces*, printed p. 580,
  cotangent construction and graph normalization:
  <https://www.numdam.org/item/ASNSP_2013_5_12_3_499_0.pdf>.
- Nielsen, *Statistical Divergences between Densities of Truncated Exponential
  Families with Nested Supports*, equations (9)--(14):
  <https://www.mdpi.com/1099-4300/24/3/421>.
- Deligne and Morgan, *Notes on Supersymmetry*, §1.6, equation (1.6.6):
  <https://ncatlab.org/nlab/files/DeligneMorgan-NotesOnSusy.pdf>.
