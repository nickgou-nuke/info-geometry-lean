# Reconstructed twistor and thermal framework

## Provenance and status

This is a new reconstruction of the six-module extension described in the
conversation of 13 December 2026. The original source files were not present in
the recovered archive or the published branch. It is not a byte-for-byte recovery.
The source baseline is PR #527 at commit
`a4311417681c625497c91074a630d80429827138`.

The surviving notes name `MetricPencilSpectral`, `IncidenceFrameAction`,
`PrimeCelestialRecovery`, the integration module `TwistorThermalFramework`, the
audit `TwistorThermalAudit`, and this guide. They also preserve the formulas
below. The three names `ProjectiveTwistorIncidence`, `BoostLogitTransport`, and
`PrimeBoostCompatibility` are chosen for the reconstructed owners; their
historical filenames were not recovered.

The six owners and their integration/audit modules have been reconstructed.
Native compilation, declaration-axiom inspection, all six individual kernel
replays, and both source gates passed. The verification section records their
precise scope; publication-hook evidence is recorded separately.

## Exact theorem contracts

### 1. Relative matrix pencils

Owner: `InfoGeometry.Geometry.MetricPencilSpectral`.

The carrier is the full algebra of finite square matrices over a commutative
coefficient ring. Matrix multiplication remains noncommutative. Reference and
frame matrices are native `Units`, so inverses come with two-sided certificates.
For `P` invertible and arbitrary `H`, the relative operator is `P⁻¹ H`.
Common congruence by `C` gives

\[
(CPC^T)^{-1}(CHC^T)=(C^T)^{-1}(P^{-1}H)C^T.
\]

The native characteristic polynomial and algebra spectrum are therefore
invariant. The determinant pencil factors as

\[
\det(P-zH)=\det(P)\det(I-zP^{-1}H).
\]

The eigenvalue pencil is separately defined as `λP-H`; its determinant is
`det P` times the characteristic polynomial evaluated at `λ`. The distinction
between these two parameters prevents a reciprocal-eigenvalue mistake.
No symmetry, positivity, diagonalization, or commutation of the matrices is
assumed. Transpose specializes to the real adjoint; complex conjugate transpose
is not claimed by this real construction.

Reused owner: native Mathlib matrix units, determinant, characteristic polynomial,
and algebra spectrum. Existing diagonal spectral summaries and assumption-only
metric packets do not supply this full-matrix result.

### 2. Projective graph incidence

Owner: `InfoGeometry.Twistor.ProjectiveTwistorIncidence`.

The primary spinor is `Fin 2 → ℝ`. A point is a full real `2 × 2` matrix `X`.
The incidence embedding is the injective real linear map

\[
\operatorname{Inc}_X(\pi)=(X\pi,\pi).
\]

Its range is a native rank-two `Submodule` of `ℝ² × ℝ²`. Its projectivization
is a subset of Mathlib's native `Projectivization`, with both subspace and
quotient-map image descriptions. The exact intersection theorem is

\[
L_X\cap L_Y\ne\varnothing \quad\Longleftrightarrow\quad \det(X-Y)=0.
\]

The proof uses the native nonzero-kernel criterion. The carrier is real split
incidence geometry. The determinant quadratic form on all real `2 × 2`
matrices has split signature; it is not identified with a four-dimensional
Lorentzian spacetime or the complex Penrose construction.

Reused owners: Mathlib projectivization and matrix linear maps. The repository's
real `Twistor.Incidence` supplies vector-level precedent; `PenroseIncidence`
uses complex carriers. The new implication is the real quotient-level theorem.

### 3. Certified frame action

Owner: `InfoGeometry.Twistor.IncidenceFrameAction`.

For the native matrix unit `C`, the block linear equivalence is
`(ω,π) ↦ (Cω,(Cᵀ)⁻¹π)`. The point action is `X ↦ CXCᵀ`. Their compatibility is

\[
T_C(\operatorname{Inc}_X\pi)
=\operatorname{Inc}_{CXC^T}((C^T)^{-1}\pi).
\]

The linear equivalence descends to an actual projective equivalence. The
construction includes composition, identity, and transport of projective
incidence lines. It also preserves the singular-separation criterion. The
transpose-unit construction is shared with the relative-spectrum owner.

### 4. Positive boosts and log-odds

Owner: `InfoGeometry.Canonical.BoostLogitTransport`.

Positive null weights `(u,v)` are transported by
`(u,v) ↦ (exp(r)u,exp(-r)v)`. This is the existing real null-boost action
restricted to its invariant positive cone. Under
`(t,x)=((u+v)/2,(u-v)/2)`, it is the real Lorentz boost in one space and one time
dimension. Normalization `p=u/(u+v)` lands strictly between zero and one and
intertwines the boost with

\[
F_r(p)=\frac{e^r p}{e^r p+e^{-r}(1-p)},\qquad
\operatorname{logit}(F_r(p))=\operatorname{logit}(p)+2r.
\]

The rapidity between two interior probabilities is uniquely half their
log-odds difference. These are probability weights, so the factor `2` is tied
to the specified action. Square-root amplitudes would use half this exponent.

Reused owners: `ModularParaHyperkahlerBridge.nullBoost`, real exponential and
hyperbolic-function identities, and the existing `BipolarCayleyOccupation.logOdds`
and `BipolarCrossRatioLog.logistic` equivalence.
Here `logOdds` is the real logit `log(p/(1-p))`; its earlier owner is reused.

### 5. Arithmetic temperature compatibility

Owner: `InfoGeometry.Arithmetic.PrimeBoostCompatibility`.

For a prime `r` and inverse temperature `β > 1`, the existing normalized
Bost-Connes sum over odd valuations is

\[
p_r(\beta)=\frac{1}{1+r^\beta},\qquad
\operatorname{logit}(p_r(\beta))=-\beta\log r.
\]

For admissible `β,γ`, boost rapidity `(β-γ) log r / 2` transports the first
prime marginal to the second. The unique boost from this prime marginal to
the expanding shear probability has rapidity
`log(larger) + β log(r)/2`. All statements about the convergent arithmetic
sum retain `β > 1`; an elementary logistic formula alone does not extend the
normalized infinite measure outside that domain.
The shear target lies above `1/2`, while every admissible prime marginal lies
below it. Consequently the prime-to-shear theorem is a transport of binary
probabilities; its endpoint is not asserted to be another arithmetic state at
an admissible inverse temperature.

The integral shear matrix is mapped entrywise into the full real matrix
algebra. Its native relative spectrum with identity reference metric is proved
to be exactly `{larger, smaller}` by its existing characteristic-polynomial
factorization. The shear probability is `larger/(larger+smaller)`. Thus the
normalization is explicitly tied to the spectrum of the full shear matrix.

Reused owners: `PrimeParityLogit`, `ShearMonodromy`, and `PrimeShearRecovery`,
together with the reconstructed `MetricPencilSpectral` owner.

### 6. Projective observation and ordered operator recovery

Owner: `InfoGeometry.Canonical.PrimeCelestialRecovery`.

The operator carrier is an arbitrary associative real algebra, with a certified
idempotent for the Peirce decomposition. Operators are not replaced by scalar
expectation values or commuting matrices. An observation retains the Peirce
diagonal and the left-minus-right logarithmic discrepancy. Its existing inverse
is the first component plus one quarter of the second.

The missing quotient compatibility is an actual affine projective chart:
an observation `v` is represented by `[1,v]` in the projectivization of
`ℝ × (A × A)`. The leading coordinate fixes the common nonzero scale.
Its injectivity and normalization recover the entire operator reading from
that projective point. Applying it at the distinct prime and shear parameters
then recovers the ordered pair of noncommutative letters in
`(1-p) A + p B` by the existing two-sample inverse.

The separate spinor chart `p ↦ [p,1-p]` is also constructed and proved
injective. Composing it with the incidence embedding gives a point of the real
projective incidence line. The native projective boost intertwines this chart
with `F_r`, and the prime-to-shear boost reaches the shear sampling point on
that line. The probability chart and the operator-observation chart have
different, explicit carriers; arbitrary quantum states are not identified with
spacetime twistors. The leading coordinate in `[1,v]` retains the observation's
amplitude. Projectivizing `v` alone would generally discard its scale.

## Integration and boundaries

`InfoGeometry.Canonical.TwistorThermalFramework` imports the six owners.
`InfoGeometry.Canonical.TwistorThermalAudit` checks their declaration axioms.
The earlier monodromy, matrix-zeta, Euler-limit, noncommutative observation,
and finite-Gamma modules remain their existing owners.

The new dependencies follow the actual maps proved above:

```mermaid
flowchart TD
  M["Relative matrix spectrum"] --> F["Frame transport"]
  I["Projective graph incidence"] --> F
  M --> A["Prime and shear probabilities"]
  B["Positive boost and log-odds"] --> A
  F --> R["Projective ordered recovery"]
  A --> R
  P["Existing Peirce observation inverse"] --> R
```

The construction does not prove Schanuel's conjecture, arithmetic algebraic
independence of `e` and `π`, an identity with Riemann zeta, the Unruh effect,
Tomita-Takesaki theory, general knot invariants, or a full unification of those
subjects. Those targets require their own carriers and additional theorems.
The reconstructed exact finite-dimensional and algebraic maps are the result.

## Verification

The environment remains pinned to Lean `v4.34.1` (compiler
`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. No dependency revision, tracked
build configuration, or maintained gate changes are part of this reconstruction.
The user explicitly authorized isolated verification in this independent checkout,
with one compiler invocation at a time and its own outputs. The maintained build
API used its supported `existing_lock` argument with a task-owned lock. No other
task's compiler was stopped.

### Completed proof and source checks

| Check | Observed result |
|---|---|
| Native build | Exit 0 for the exact 51-owner repository dependency closure rooted at `InfoGeometry.Canonical.TwistorThermalAudit`. All eight new Lean files are included. Successful unchanged owners were reused only after source/dependency fingerprints and all recorded artifact hashes matched. |
| Named source theorems | 108 across the six mathematical owners. |
| Declaration audit | 223 owned constants, including 174 theorem constants after generated auxiliaries. All six owners are selected by module provenance, including private/generated declarations. No owned axioms, unsafe declarations, or partial declarations passed the audit. |
| Transitive axiom dependencies | Exactly the observed set `propext`, `Classical.choice`, `Quot.sound`; no dependency outside this permitted set. |
| Individual kernel replay | All six mathematical owners passed separate native `leanchecker --verbose` invocations, exit 0. Imported dependencies are reused, rather than independently replayed by each invocation. |
| Strict staged source gate | Passed for the final eight Lean source hashes. |
| Semantic-vacuity heuristic | Exit 0 in `--fail-on error` mode: zero errors, 17 reviewed warnings concerning computation/simplification lemmas and the native matrix-unit alias. The report is a lexical heuristic, separate from the declaration audit and theorem-statement review. |

Four nonblocking native Lean linter warnings remain in the arithmetic and recovery
owners: unnecessary tactic sequencing, a redundant `change`, an unused section
instance in a helper theorem, and an unused simp argument. They were reviewed and
retained without suppressing any linter. Warnings from unchanged dependencies are
also preserved in the raw logs.

The actual session commands were `python3 verify_twistor_isolated.py`,
`python3 replay_twistor_isolated.py`, and `python3 run_twistor_source_gates.py`.
The build harness calls
`tools.infra.build.run_locked_lake_build([module], wait_for_lock=True, existing_lock=task_lock)`
in dependency order. The replay harness serializes
`lake env leanchecker --verbose <owner>`. The source harness runs
`tools/quality/proof_proxy_staged_gate.py --strict` on all eight source paths and
`tools/quality/semantic_vacuity_gate.py` on the same paths with `--fail-on error`.

For a fresh provisioned checkout, the maintained shared-lock build command is:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Canonical.TwistorThermalAudit
```

The integration archive includes complete target lists and reproduction commands.
The session scripts retained as evidence may contain this workspace's absolute
paths; use the archive's `REPRODUCE.md` for a new checkout.

`TWISTOR_THERMAL_VERIFICATION.json` binds the final sources, guide, pinned
configuration, build logs, declaration JSONL, source gates, and replay logs by
SHA-256. The installed pre-commit and pre-push hooks run after receipt creation;
their actual outcomes and the exact published tree are recorded in the PR and
archive's publication evidence. The receipt does not certify a hook before it runs.
Hosted CI is separate from these local checks.

This is verification of the named reconstruction and its build closure. The
historical evidence for the earlier monodromy and finite-Gamma development remains
separately labelled. No whole-repository or whole-Mathlib replay is claimed.
