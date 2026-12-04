# Independent recovered-source audit — 2026-12-04

Role: A-A, independent semantic recovery audit. The auditor did not author or
modify the four Lean owners. This is a source review, not QA-A acceptance.

## Disposition

**PASS for the bounded semantic source audit of the recovered candidate.**
**Native elaboration, warning checks, recursive declaration axiom inspection,
and final acceptance remain unrun / `[qa_blocked]`.**

No mathematical target requiring revision was found in the four recovered
files. No accepted theorem or proof-term claim is made from this review.

## Exact source identity

| File in the recovery directory | Lines | SHA256 |
|---|---:|---|
| `FMDDiracFactorization.lean` | 209 | `56b5eae75d59bb6668ce320dd2a2dcdc5585b3f219fc58e0203dc3aa46038ca6` |
| `FMDVariationalEnergy.lean` | 234 | `7a0bfceaaa8f6c869de40ae431851898d32c123dd8d4b1d16aeac90440a594a6` |
| `FMDGaussianWidth.lean` | 199 | `11af8c5d6c3423e0a4cdf94a00c4a8f24bb2732ba576374faf71b546f610cdf4` |
| `FMDExamples.lean` | 191 | `1062cc827196f22fc10b8a4a19d726fbba5d8a7391f53088e6df9c1a4e7adf41` |

These equal the previous turn's recorded candidate hashes. Hash equality is
recovery provenance, not mathematical proof. All 833 recovered source lines
were read. Relevant baseline owner declarations were independently read at
`e2aa23c786c63c8992e8936346ed5f7782e4e164` through `git show`.

A read-only import traversal independently found exactly 24 local repo modules:
20 existing dependencies and the four owners. It found 59 source `theorem`
declarations across the owners (9, 18, 15, and 17 respectively, including five
private helper theorems). These are source inventory counts, not counts of
kernel-accepted declarations. The eventual native audit must also include
generated declarations; source regular expressions cannot establish that
coverage.

## Claims and owner alignment

### Ordered Dirac and Lévy–Leblond identities

`FMDDiracFactorization.lean:44–101` uses the actual existing real 8 by 8 Daviau
matrices and full Clifford anticommutator. The source preserves matrix products
and signature `(+---)`. Opposite scalar mass signs give the difference of
squares; the same-sign square includes `2 μ² I − 2 μ D`.

Baseline confirmation: `Clifford/DaviauRealDirac8x8.lean:175–185,226–235` defines
`gammaR`, the real Minkowski signature, and its anticommutator. No intertwiner
with the separate Weyl representation is assumed.

`FMDDiracFactorization.lean:109–159` is over an arbitrary associative ring. For
the block `[S,-M;T,-S]`, the source retains diagonal terms `S²−MT`, `S²−TM` and
off-diagonal terms `MS−SM`, `TS−ST`. Equality with the repeated proposed diagonal
requires all three stated commutators. The existing real matrix units obstruct
the unqualified repeated diagonal for every scalar mass. The real endomorphism
specialization at lines 169–203 removes only the commutators actually killed by
the central scalar mass; `TS−ST` remains and must be assumed zero for the final
factorization.

Baseline confirmation: `Algebra/SupermatrixKoszul.lean:31–37` has genuine block
matrices; `OperatorAlgebra/FreedGradedCalculus.lean:149–156` supplies the ordered
block-square identity; `FiniteMatrixNoncommutativeWitness.lean:22–34` supplies
actual noncommuting real matrix units. There is no commutative surrogate.

### Bounded real energy and compression

`FMDVariationalEnergy.lean:40–174` uses native continuous linear maps and the
native Rayleigh quotient on a real inner-product space. The second-moment norm
formula requires symmetry; dividing by the state norm has the required nonzero
state hypothesis where cancellation is used. The residual identity gives
variance = second moment − mean squared. RMS equals the absolute mean exactly
on the stated eigenvector equation; equality with the mean includes the
nonnegative-mean condition. The lower bound is an explicit quadratic-form
input, not inferred from a projection.

`FMDVariationalEnergy.lean:176–230` introduces completeness precisely for the
adjoint-based compression. It uses the actual existing `V† H V` construction,
does not infer surjectivity, and transports a bound on the isometry's range.

Baseline confirmation: `OperatorAlgebra/IsometricCompression.lean:30–40,138–146`
defines the bounded adjoint compression and its star law;
`Analysis/RealOperatorGapCentering.lean:54–65` relates the genuine native Loewner
order to the quadratic form. The source does not establish domains or lower
bounds for an interacting unbounded Dirac or many-body operator.

### Real Gaussian covariance, inverse, trace form, and Siegel point

`FMDGaussianWidth.lean:44–106` defines `C = a(I−ββᵀ)` and
`P = a⁻¹(I+(1−βᵀβ)⁻¹ββᵀ)`; ordered multiplication and the native matrix inverse
are explicitly related. Positivity uses `a>0` and `βᵀβ<1`, with no positivity
certificate smuggled in as a new field.

Lines 109–155 preserve the full vector expression, distinguish longitudinal
and orthogonal directions, give a non-scalar three-dimensional instance, and
read covariance through the actual native Gaussian kernel. Baseline
`OperatorAlgebra/MatrixGaussianKernel.lean:109–144` defines the measure-valued
kernel from `multivariateGaussian` and proves its covariance for positive
definite precision.

Lines 172–183 evaluate the existing trace-defined expression
`½ trace(C⁻¹ X C⁻¹ X)` for `X=ββᵀ`. Baseline
`Architecture/MatrixSymmetricConeFisherRao.lean:66–68` is exactly that matrix
form. The recovered proof contains the last reviewed associativity repair,
without a theorem-statement change.

Lines 188–197 construct the existing real Siegel structure with `X=−Q` and
`Y=P/2`, with the actual symmetry and positivity obligations. Baseline
`Geometry/RealSiegelSpace.lean:21–32` is that real-pair structure. The amplitude
factor of two agrees with the stated exponential convention.

Two boundaries must remain explicit in publication prose: this is a stipulated
contracted covariance family, not a constructed Lorentz/spinor boost or squeeze
pushforward; and the trace-form calculation does not derive Fisher information
from a likelihood/score, a BKM metric, or a gravity theory.

### Concrete examples

`FMDExamples.lean:39–98` uses an actual continuous linear map on real
two-dimensional Euclidean space, `diag(1,3)`, with nonzero state `(1,1)`.
Mean 2, second moment 5, variance 1, and strict RMS gap are consistent; the
identity lower bound is meaningful. This distinguishes the two objective
values; it does not prove that their minimizers differ on an arbitrary chosen
variational family.

Lines 103–189 give a real three-dimensional positive inverse pair, actual
Gaussian covariance values, Fisher trace-form value `1/18`, and the Siegel
imaginary coordinate `diag(2/3,1/2,1/2)`. These are concrete nontrivial
instances of the candidate formulas, not replacements of the general
noncommutative statements by diagonal toys.

## Integrity and remaining checks

The exact `sha256sum` command was run over the four files and matched all four
prior hashes. A bounded `rg` search of these source files for `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`, `partial`, and `True`-valued proof wrappers
returned no matches (exit 1 means no matches). All four required copyright
headers were read at byte zero. No compiler, test suite, or repository gate
was executed by this auditor.

The source contains no local custom axioms, placeholder proofs, anonymous
certificate structures, or fabricated scalar stand-ins. That text/source
finding does not substitute for recursive axiom inspection of elaborated
declarations. Import/API elaboration and warning-as-error behavior still need
the pinned native run, followed by a distinct QA-A context. Ordinary Mathlib
noncomputability and inherited foundational axioms must be classified from
actual declaration output.

No code CAPA is required by this bounded semantic audit. Maintain the stated
publication boundaries and `[qa_blocked]` status until decisive native checks
have actually run against the exact published bytes.

## Publication-repair addendum — 2026-12-04

The same independent A-A auditor reviewed the two subsequent publication
repairs against the untouched recovered files. The publication checkout is
`/tmp/fmd-publication-20261204`. Both the worktree files and their actual staged
Git blobs were hashed independently; each staged blob matches its worktree
file and the new SHA256 below.

| File | Recovered SHA256 | Staged publication SHA256 |
|---|---|---|
| `FMDDiracFactorization.lean` | `56b5eae75d59bb6668ce320dd2a2dcdc5585b3f219fc58e0203dc3aa46038ca6` | `18dc667257a5edc56691377a8549901f6b28466a824ac6c89e514c14c5490df4` |
| `FMDExamples.lean` | `1062cc827196f22fc10b8a4a19d726fbba5d8a7391f53088e6df9c1a4e7adf41` | `e2abd868a9a2a2f5018e0742173305edb9862e18c2a80cac3233a230b572abe7` |

### Exact source changes

The complete recovered-to-publication diff for `FMDDiracFactorization.lean` is:

```diff
@@ -5,6 +5,7 @@
 -/
 import InfoGeometry.Clifford.DaviauRealDirac8x8
 import InfoGeometry.OperatorAlgebra.FreedGradedCalculus
+import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness

 /-!
 # Ordered Dirac and Lévy–Leblond factorization identities
```

This names a dependency already imported at line 6 of the existing
`OperatorAlgebra/FreedGradedCalculus.lean`. The candidate already uses
`matrixUnit01`, `matrixUnit10`, and `matrix_units_noncommute` from that owner.
The new direct import does not introduce another carrier, hypothesis, axiom,
or local module into the transitive closure. No theorem statement or proof
body changed.

The complete recovered-to-publication diff for `FMDExamples.lean` is:

```diff
@@ -56,8 +56,7 @@
 /-- The strict RMS/mean gap below persists despite a uniform positive lower bound. -/
 theorem twoLevelHamiltonian_lower_bound :
     (1 : TwoLevelSpace →L[ℝ] TwoLevelSpace) ≤ twoLevelHamiltonian := by
-  have hform : ∀ x : TwoLevelSpace,
-      (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, twoLevelHamiltonian x⟫_ℝ := by
+  have hform : ∀ x : TwoLevelSpace, (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, twoLevelHamiltonian x⟫_ℝ := by
     intro x
     rw [twoLevelHamiltonian_apply, EuclideanSpace.real_norm_sq_eq,
       EuclideanSpace.inner_eq_star_dotProduct]
```

Only the line break and indentation within the existing `hform` type changed.
The scalar coefficient, quantifier, variables, inequality, inner product, and
the following proof steps are identical. In particular, the real scalar bound
is retained; it is not replaced with a scalar surrogate for an operator claim.

### Scope verdict

**PASS for the semantic scope of both publication repairs.** The source
changes preserve all mathematical statements and proof steps. The direct
import makes an existing noncommutativity witness explicit, while the line
join exposes an already explicit real-scalar type to the staged source
screener. These are source clarity/formatting repairs, not changes to the
screener or attempts to remove a mathematical obligation.

The orchestrator reports that the changes address concrete staged-source
screener findings. This auditor verified the exact diffs and staged bytes;
the forthcoming distinct QA context must verify the actual gate rerun.
Neither this review nor the import/formatting changes provide native compiler
acceptance, a recursive axiom audit, or a passing pre-push gate. The candidate
remains `[qa_blocked]` pending those checks. The original recovery copies and
their earlier hashes remain unchanged.

## Proposed native-product spelling review — 2026-12-04

A subsequent proposed source clarification changed the first
`matrixUnit10 * matrixUnit10` in the matrix-unit obstruction theorem to
`Matrix.mul (matrixUnit10 : Matrix (Fin 2) (Fin 2) ℝ) matrixUnit10`.
Its actual staged SHA256 was
`fa3405a6826b9fb1dd2ac22772e191218a5e468036587e77570574037cc9eb3f`.

**REQUEST_CHANGES:** this spelling was not approved. Independent retrieval of
the exact pinned Mathlib source at
`d13f23b723b8a846827a245b89c10fc7d3f11612` showed that
[`Mathlib/Data/Matrix/Mul.lean`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Matrix/Mul.lean)
defines the native product through `HMul` and `Mul` instances at lines
294–303. It defines no `Matrix.mul` constant or alias. The old module docstring
still names `Matrix.mul`, but that text is not an API declaration. The retrieved
`Mathlib/Data/Matrix/Basic.lean` and `Mathlib/LinearAlgebra/Matrix/Defs.lean` also
contain no such declaration or alias.

The requested correction is to restore the actual native infix operation, or
use another interface whose declaration exists at the pin. A source scanner's
recognition of the text `Matrix.mul` cannot establish Lean well-formedness.
If the scanner does not recognize a valid typed matrix product, preserve that
diagnosed limitation as an outstanding gate rather than introduce an
unconfirmed identifier to obtain a static PASS. No compiler was executed by
this reviewer; this is a source-backed API finding, not a reported compiler
diagnostic. The earlier semantic PASS applies to the previously reviewed
`18dc6672…` publication source, not this subsequent proposal.

## Reversion closure — 2026-12-04

The unsupported `Matrix.mul` proposal was reverted. This auditor independently
hashed the actual staged Git blobs again: `FMDDiracFactorization.lean` is
`18dc667257a5edc56691377a8549901f6b28466a824ac6c89e514c14c5490df4`,
and `FMDExamples.lean` remains
`e2abd868a9a2a2f5018e0742173305edb9862e18c2a80cac3233a230b572abe7`.
The recovered-to-worktree Dirac diff again consists solely of the approved
direct import. The preceding REQUEST_CHANGES finding is therefore closed by
reversion; the rejected `fa3405…` proposal is historical and is not the final
reviewed publication source.

The earlier bounded semantic PASS applies to these final source bytes. The
remaining source-scanner limitation is explicitly outstanding; this review
does not claim local pre-commit, pre-push, native compiler, or final QA
acceptance. The authorized publication remains an unaccepted draft with those
gate results disclosed. No further source or gate change was made by this
auditor.
