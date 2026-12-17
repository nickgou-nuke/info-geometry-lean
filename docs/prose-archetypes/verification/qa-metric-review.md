# Independent QA: Bloch ball metric comparison

## Decision

**Accepted on 14 December 2026.** The current integrated module passed a fresh,
serialized Lean compilation and a native audit of every declaration owned by
the module. There were **zero compiler warnings**, **59 audited declarations**,
and the axiom union was exactly `propext`, `Classical.choice`, and `Quot.sound`.
Independent semantic review found no requested source changes.

This review was performed by the algebra reviewer, who did not author the
metric module. The reviewed source was not edited during QA.

## Exact source and environment

| Item | Observed value |
|---|---|
| Module | `InfoGeometry.Geometry.BlochBallMetricComparison` |
| Source | `lean/InfoGeometry/Geometry/BlochBallMetricComparison.lean` |
| Repository | `/workspace/scratch/bff785b7f243/info-geometry-lean` |
| Base revision | `73513a3e99bd421f234506da4eb17d75121ac39b` |
| Source SHA-256 | `e02c15edce38949d6d837ad5f242ffd0e7fa4da3c69a5e380e412272e8f2c63d` |
| Source fingerprint | `34045b13572dfb8b03e530e919b9e90c063f1630330a932dce6f58bca31a3285` |
| Lean | `leanprover/lean4:v4.34.1` |
| Lean executable commit | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| QA output | `/workspace/scratch/bff785b7f243/verification/qa-metric` |
| Generated `.olean` SHA-256 | `a023883aad8d5cb8ed9093f69b39d9dc5bea6bcc8ce578ce771af2e52cc2d7cc` |

The output directory did not exist before this run. The checker copied the
current source and compiled it afresh; `reused` is `false`. Its repository
source closure contains exactly this module, whose imports are native Mathlib
modules. The pinned Mathlib dependency artifacts were used; this run does not
claim to recompile all of Mathlib or the complete repository.

## Reproducible verification

Run from the repository root:

```bash
python3 tools/quality/check_clifford_dirac.py \
  --mathlib-root /workspace/scratch/7d6d5ebabccf/native-validation/mathlib \
  --lean /workspace/scratch/7d6d5ebabccf/native-validation/lean-4.34.1-linux/bin/lean \
  --output /workspace/scratch/bff785b7f243/verification/qa-metric \
  --target InfoGeometry.Geometry.BlochBallMetricComparison
```

The maintained checker used the shared `BuildLock`, queued behind the existing
`compact-cartan-standard-lake` holder, and completed with process exit code 0.
Neither `--incremental` nor `--skip-audit` was used. No lock, compiler process,
dependency source, pin, or cache was modified to obtain admission.

Its terminal result was:

```text
CHECK InfoGeometry.Geometry.BlochBallMetricComparison exit 0 warnings 0
AXIOM AUDIT {'InfoGeometry.Geometry.BlochBallMetricComparison': 59} ['[propext, Classical.choice, Quot.sound]']
PASSED
```

The checker verifies source bytes and dependency pins before and after the
run. Its generated Lean audit enumerates owned declarations by module identity,
rejects unsafe and partial declarations, and rejects every axiom outside the
three permitted standard axioms. The independent post-run check also confirmed
that the current source, copied source, recorded source hash, and every digest
in `evidence-sha256.json` agree. Zero warnings were checked explicitly, because
the checker's automatic warning rejection is narrower than its supported
generic target list.

Evidence is recorded in:

- `verification/qa-metric/report.json`
- `verification/qa-metric/axioms.log`
- `verification/qa-metric/evidence-sha256.json`
- `verification/qa-metric/src/CliffordDiracAudit.lean`
- `verification/qa-metric/InfoGeometry.Geometry.BlochBallMetricComparison.log`

The module log is empty. The report SHA-256 is
`86c9e3f6f8516e0afa70ff1237b966a2861291b2ebacb59f0164411a2d3fe1cc`.
The axiom-log SHA-256 is
`4350c50e97cc15444f45b53a3e26f51b2b914595f370a4afbf1e921b4667cc7b`.

### Declaration counts

The source states **4 definitions and 25 theorems**. Every one appears in the
fresh native audit. The count 59 additionally includes generated declarations;
it must not be reported as 59 theorems.

The earlier combined development audit counted 45 declarations for the same
source hash. Direct comparison of both declaration-name sets showed that their
symmetric difference consists solely of generated `_simp_*` helpers under
`kleinForm_apply_eq_conformal_bures`, `buresForm_radial`, and
`kleinForm_radial`. Every source-level definition and theorem is present in both
audits. The present independent acceptance evidence is the fresh 59-declaration
audit; no further compiler run was needed to reconcile this reporting detail.

## Semantic review

Let `E` be a real inner product space, let `r` be the base point, and put
`d = 1 - ‖r‖²`. The construction uses `LinearMap.BilinForm ℝ E`, with the
rank-one form built from native linear maps. Its two tangent arguments remain
independent. The source formula is retained as `proseForm` rather than silently
replaced by the intended Bures formula.

The checked forms are

\[
g_B(r)(u,v)=\frac14\left(\langle u,v\rangle+
  \frac{\langle r,u\rangle\langle r,v\rangle}{d}\right),
\]

\[
g_K(r)(u,v)=\frac{\langle u,v\rangle}{d}+
  \frac{\langle r,u\rangle\langle r,v\rangle}{d^2},
\qquad g_P=\frac12g_K.
\]

These exactly reproduce the normalization stated in the module and the prose
tensor at intake lines 911–937, repeated at 1457–1483.

| Review point | Finding |
|---|---|
| Algebraic carrier | Actual native bilinear forms, including the full rank-one term; no scalar surrogate replaces the tensor. |
| Symmetry | Follows from the real inner product and scalar multiplication; recorded with native `IsSymm`. |
| Denominators | `‖r‖ < 1` explicitly supplies `0 < d`; every theorem clearing this denominator has the needed hypothesis. |
| Positivity | The inner-product term is strictly positive on nonzero vectors; the radial square term is nonnegative. Native positive semidefiniteness is also recorded for Bures. |
| Conformal comparison | `g_K = (4/d) • g_B` is proved as an equality of bilinear forms; the source form has factor `2/d`. |
| Orthogonal directions | The rank-one correction vanishes when `⟨r,u⟩ = 0`, while the Klein tangential factor remains `1/d`. |
| Radial directions | `g_B(r)(r,r)=‖r‖²/(4d)` and `g_K(r)(r,r)=‖r‖²/d²`, with the correct distinct denominators. |
| Constant rescaling | The explicit real-line witness compares `r=0` and `r=1/2` with tangent 1. The source/Bures ratios are respectively `2` and `8/3`, so one constant cannot fit both. |

The exact witness values are `g_B(0)(1,1)=1/4`, `g_P(0)(1,1)=1/2`,
`g_B(1/2)(1,1)=1/3`, and `g_P(1/2)(1,1)=8/9`. This confirms that the
contradiction is substantive and does not arise from impossible hypotheses.

## Proof boundaries

The positive-form and comparison theorems hold in every real inner product
space. The explicit `no_constant_rescaling_on_real_ball` theorem is stated on
`E = ℝ`; it is a one-dimensional restriction, not a separately formalized
three-dimensional qubit theorem. The general bilinear comparison does retain
arbitrary tangent vectors in arbitrary `E`.

The module does not derive these coordinate formulas from a matrix square-root
Bures distance or an SLD equation. It does not construct a smooth manifold,
identify a hyperboloid pullback, prove a curvature value, or prove geodesic
completeness. It also does not rule out a change of coordinates or establish
physical spacetime, time evolution, or causal dynamics. Its statements about a
constant rescaling concern the displayed forms in the same coordinates.

The definitions use Lean's total real inverse; they are therefore terms even
on the unit sphere. Their positive-metric interpretation and denominator
cancellation theorems explicitly concern the open ball. No boundary extension
or divergence theorem is claimed. These limits are correctly stated in the
module header and current development documentation.

**No acceptance blockers remain for this module within the stated scope.**
