# Riemann prime waves: epistemic compilation

Status: source-grounded, limited-scope audit with metriplectic matching
Current checkout: `2348e3b2d2b41d2dfd5b8b603b09916ed561ad07`
Search coverage: `git ls-files '*.lean'` found 58,639 tracked Lean files; a
physical `find` found 902,351 `.lean` files outside `.git`, including generated
and dependency trees. A full physical-file `rg --no-ignore --hidden` content
scan matched 1,172 files for zeta/prime-wave/metriplectic search terms. The
physical counts are discovery coverage, not repo-owned proof owners. I then
read the relevant repo-owned definitions, imports, hypotheses, proofs, and
consumers in `lean/` and mirrored `src/`, while classifying `.lake`, virtualenv,
archive, report, artifact, integration, and external-reference hits separately.
This is a full content search followed by a scoped source audit, not a manual
deep read of all 902,351 files and not a repository-wide archetype census.
External Alpöge/Sernau developments were not imported or rebuilt.

The 1,172 content matches by physical subtree were: `.lake` 193,
`.venv-py312` 8, `agent_memory_recovery` 5,
`agent_memory_recovery_stitched` 3, `agent_writes_recovery_v4` 3,
`archive` 1, `artifacts` 12, `external_refs` 587, `integrations` 59,
`lean/` 140, `proofs/` 8, `reports/` 42, `src/` 107, `tests/` 2, and
`tmp/` 2. Repo-owned deep inspection followed the relevant source owners and
their consumers; external, generated, archived, and recovery copies were
counted as search hits, not treated as active proof authority.

## Claim ledger

| ID | Transcript claim | Ground truth in this checkout | Status |
|---|---|---|---|
| P1 | The prime staircase steps at primes and prime powers. | `ArithmeticFunction.vonMangoldt` has value `log p` on `p^k` for prime `p`, `k ≠ 0`, and is zero off prime powers. `PrimeDistributionLaw.chebyshevPsiFinite` is the finite sum of these weights. This is the von Mangoldt/Chebyshev `ψ` staircase, not the unweighted prime-counting function `π`. | `[kernel_verified]` for the finite weight facts |
| P2 | Zeta stores the prime factors and prime-power weights through its Euler product and logarithmic derivative. | Pinned Mathlib proves `riemannZeta_eulerProduct_hasProd`, `riemannZeta_eulerProduct_tprod`, and convergence of finite prime products `riemannZeta_eulerProduct` for `1 < Re(s)`. `ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative` identifies the von Mangoldt Dirichlet series with `-ζ'/ζ` on that same half-plane. | `[kernel_verified]` under `1 < Re(s)` |
| P3 | Summing zero waves reconstructs the prime staircase. | `Arithmetic/ExplicitFormula.lean` defines finite zero sums, but `ExplicitFormula` stores the formula itself as `formula_holds`; `explicitFormulaFromRH` receives `hformula` as an argument and returns that data. The separate `PrimeZeroWaveAmplitude` owner constructs actual finite height cutoffs of nontrivial zeta zeros and proves finite amplitude bounds; it does not construct an ordered infinite sum or derive the explicit formula. | `[accepted_limited_scope]`: actual finite zero set and finite estimates are proved; infinite analytic explicit formula remains open |
| P4 | Each zero contributes a wave with envelope `x^(Re ρ)` and phase from `Im ρ`. | `PrimeZeroWaveAmplitude` proves the exact amplitude, phase, and cosine/sine real-part formula for an individual supplied complex exponent. It also proves finite conjugate-pair and finite actual-zero-cutoff results. Its RH finite-wave expansion explicitly assumes RH. `ZetaPrimeFluctuationBridge.PrimeWaveEnvelope` remains an abstract contract whose readout is not tied to actual zeta. | `[kernel_verified]` for single-term and finite unconditional identities; `[bucket_2_conditional]` for the finite RH expansion; infinite zero-wave reconstruction remains open |
| P5 | Every nontrivial zeta zero has real part `1/2` (RH). | Mathlib defines `_root_.RiemannHypothesis`. Local owners prove reductions to right-half-plane nonvanishing and conditional implications from Mertens square-root cancellation. No inspected local theorem discharges those premises. | `[bucket_3_open_debt]` locally; no RH proof is supplied by this repository lane |
| P6 | The November 2026 Lean proof announcement settles RH. | External pages report an announced proof and extensive build/kernel checks. A source build and standard axiom list establish formal checking only when the exact theorem statement and proof artifact are checked. The public human-readable accounts remain drafts; one independent audit explicitly says it is not a certification and does not settle the mathematical mechanism. | External evidence; not imported or independently reproduced here |
| P7 | “Every one of trillions of computed zeros sits exactly on the line.” | Finite numerical verification, even if extensive, is not the universal quantifier in RH. No local theorem turns a finite zero scan into RH. | Computational evidence only; not a proof |
| P8 | Random-walk heuristics predict a fixed typical error such as `0.21√x`. | This is a statistical/numerical heuristic in the transcript. No theorem or data-analysis protocol in the audited owners establishes that constant or an RH implication. | `[bucket_3_open_debt]` |

The second supplied transcript corrects several simplifications in the first:
it distinguishes the unweighted `π` staircase from the von Mangoldt `ψ`
staircase and explicitly says that no individual zero corresponds to an
individual prime. The remaining analytic qualification is that an explicit
formula requires a specified smoothing/half-weight convention, an ordering and
convergence prescription for the zero sum, and lower-order terms. Its
individual wave envelope is not by itself a bound on the combined error.

## Metriplectic/Souriau translation

The transcript can be matched to the repository's flow owners, but the match
is partial and typed:

| Prime-wave motif | Repository carrier | Exact relation | Classification |
|---|---|---|---|
| Prime powers contribute pulses of size `log p` | `MangoldtFunctionalMobiusParityBridge` | `Λ(p^k)=log p` for prime `p`, positive `k`; zero off prime powers | finite arithmetic fact |
| Logarithmic derivative packages those pulses | `ActualRiemannZetaVonMangoldtBridge` | `L(Λ,s) = -ζ'(s)/ζ(s)` under `1 < Re(s)` | analytic theorem in the convergence half-plane |
| Scalar potential, gradient, and flow | `Arithmetic/ActualZetaRealPartitionDerivativeBridge`, `Dynamics/ActualZetaSouriauFlowBridge` | `Φ(β)=log(realPartitionSeries β)`; for `β>1`, `Φ'(β)=actualZetaEntropyGradient β`; `Xκ(β)=-κ² Φ'(β)=actualZetaMetriplecticFlowField κ β` | kernel theorem; nonnegative for every real `κ`, only on `β>1` |
| Generic reversible plus dissipative dynamics | `Thermo/GenericMetriplecticFlow` | `flow = L dH + M dS`; hypotheses imply `dH(flow)=0` and `0≤dS(flow)` | theorem conditional on the `System` fields; finite linear state/covector carrier |
| Zeta potential as an actual GENERIC instance | `Dynamics/ActualZetaSouriauFlowBridge` | For state space `ℝ`, take `dH=0`, `L=0`, `dS=-Φ'(β)·id`, and `M(α)=κ²·α(1)`; the square mobility fields hold for every real `κ` and flow is `-κ²Φ'(β)` | constructed pointwise one-dimensional `System`; on `β>1` its flow equals the actual zeta-derived Souriau field |
| Finite prime thermodynamics | `PrimeGrandCanonicalEnsemble`, `PrimeGrandCanonicalSouriauBregman` | finite prime-register partitions, Gibbs weights, response/Hessian formulas | finite model; no infinite Euler product or analytic continuation |
| Damped prime-wave potential and field | `Dynamics/ActualZetaSouriauFlowBridge` | `Φσ,N(t)=-∑_{2≤n<N} Λ(n)/(n^σ log n) cos(t log n)`; its negative derivative with mobility `κ²` is a finite sine packet, converging for `σ>1` to `κ² Im(-ζ'/ζ)(σ+it)` | kernel theorem from actual von Mangoldt `L`-series summability; finite cutoff and convergent half-plane only |
| Zeta zeros as dissipative zero modes | `Canonical/MetriplecticZetaResonance` | `isZetaZeroMode` is defined as `M_diss ρ=0`; `s_coordinate` is defined as `(1/2-γ)+iE` | proxy definitions; the “critical line” theorem assumes `γ=0`, and no actual zeta zero is an input |
| Zero waves drive a metriplectic trajectory | no proved owner found in the searched source set | no map from actual zero contributions / explicit-formula sums into `System.flow` | open bridge |

The scalar potential is now used to construct a pointwise one-dimensional
instance of the generic `System`, not merely a standalone formula. Put
`Φ(β)=log(realPartitionSeries β)` and use the real state space `V=ℝ`:

```text
dH = 0                         L = 0
dS(x) = -Φ'(β) x               M(α) = κ² α(1)
flow = L(dH) + M(dS) = -κ² Φ'(β)
```

The proof checks the generic skewness, Casimir, symmetry, and nonnegativity
fields constructively for every `κ : ℝ`, then proves the generated flow equals the existing
`actualZetaMetriplecticFlowField` on `β>1`. On that domain, the real partition
series equals actual `riemannZeta`, and the derivative owner establishes
`Φ'(β)=actualZetaEntropyGradient β`. Thus the constructed vector field is
exactly `-κ² Φ'`, with nonnegative entropy production for the chosen entropy
covector `dS=-dΦ`.

The formula `actualZetaPotentialGradientFlow κ` is a vector field
`ℝ → ℝ`. The GENERIC owner `System ℝ` is a fixed linear/covector system, so
`actualZetaPotentialSystem κ β hκ` is a pointwise realization at each `β`, not
a single state-dependent GENERIC structure over the whole line. The proof
establishes this pointwise vector field and its entropy-rate theorem. It does
not prove existence/global behavior of integral curves, extend the zeta
identity through analytic continuation, or turn the zero-wave expansion into
this trajectory. The generic theorem remains conditional on its fields, while
the new finite scalar instance discharges those fields concretely.

The same flow owner also constructs a damped finite cosine potential
\[
\Phi_{\sigma,N}(t)=-\sum_{n\in[0,N),\,n\ge2}
  \frac{\Lambda(n)}{n^\sigma\log n}\cos(t\log n).
\]
It proves that differentiation yields the finite damped sine packet and,
when `σ > 1`, that the packets converge to
`-Im(LSeries(vonMangoldt, σ + it)) = Im(-ζ'/ζ(σ + it))`.
Thus the associated finite negative-gradient fields converge to the scaled
imaginary logarithmic derivative in this half-plane. This is the prime-side
Dirichlet series, not the zero-side explicit formula; no zero-height spike or
critical-line convergence is concluded. The finite damped potential also has
an explicitly constructed `System ℝ`: zero energy and reversible terms,
covector `-Φ' · id`, and dissipative mobility `κ²` times the positive
evaluation pairing. Its owned flow theorem identifies the system flow with
the finite negative-gradient field, and its entropy-rate theorem follows from
the generic system law. No convergence premise is needed for these finite
system theorems; `σ > 1` is used only for the infinite-series limit.

The finite grand-canonical prime-register model is a separate Souriau
thermodynamic lane. Its finite partition/Hessian identities do not supply the
analytic Euler product or identify its response metric with the zero-wave
amplitudes. Likewise, `MetriplecticZetaResonance` does not formalize RH: its
“zero-mode” predicate is zero dissipation by definition and its spectral
coordinate is stipulated. It must not be treated as a bridge from zeros of
`riemannZeta` to a critical-line attractor.

The compiled unified graph in
`Synthesis/RepositoryGroundedBreathingCausalPoset.lean` records the
potential-to-system-to-field bridge and keeps the generic rate theorem as a
separately reusable result. Its finite wave branch is grounded in
`PrimeZeroWaveAmplitude`, and is not an edge into the potential-flow branch:

```text
Φ(β)=log Z(β) ──(derivative, β>1)──▶ Xκ(β)=-κ Φ'(β)
       │                                     │
       └────────▶ 1D GENERIC System ─────────┘
von Mangoldt L-series ───────────────────────────▶ Xκ(β)≥0 (κ≥0, β>1)

arbitrary generic System fields ──▶ energy rate = 0, entropy rate ≥ 0

complex power x^ρ/ρ ──▶ exact amplitude and logarithmic phase
actual finite zero cutoff ──▶ finite actual-zero amplitude bound

actual finite explicit-formula packet [formula is an input field]
        ──(conditional)──▶ finite prime-error envelope

Riemann Hypothesis ──(conditional, finite cutoff)──▶ actual zero-wave expansion

finite zero-wave branch                 log-partition potential branch
        [no map to flow]                       [constructed GENERIC field]

finite prime Souriau ensemble       abstract zeta-zero-mode proxy
       [separate nodes]                     [separate node]
```

Thus the video’s “waves” can be described as spectral/arithmetic correction
terms, and the zeta log-partition potential now generates a concrete
one-dimensional metriplectic vector field. An identification of the explicit
zero-wave sum with trajectories of this field is still absent.

## Exact local theorem route

The Lean owners establish the following dependency fragments:

```text
prime-power von Mangoldt evaluation
    [finite arithmetic; log p on p^k]

von Mangoldt Dirichlet series
    ──(Re s > 1)──▶ actual zeta logarithmic derivative

Euler product over primes
    ──(Re s > 1)──▶ actual riemannZeta

MertensSquareRootCancellation
    ──(conditional Mellin/analytic-continuation theorem)──▶ Mathlib RH

ZetaRightHalfPlaneNonvanishing
    ──(functional-equation reduction)──▶ Mathlib RH

ExplicitFormula packet [formula is an input field]     PrimeWaveEnvelope [abstract fields]
                 no proved edge                         no proved edge
```

The RH arrows are conditional functions, not evidence that the hypotheses
hold. The finite actual-zero expansion is separate from the explicit-formula
error estimate and does not reconstruct `ψ(x)`. The right-half-plane statement
is proved equivalent to RH in `RiemannHypothesisHalfPlaneReduction`; using that
direction alone does not make it easier. `MertensSquareRootCancellation` is
defined as a square-root bound with every positive epsilon, and
`MertensMellinRiemannHypothesis` proves the implication from that premise. Its
owner documentation explicitly says it does not prove the premise.

### Additional source check: classical prime-counting owners

A targeted search of `lean/`, `src/`, and the pinned Mathlib `Mathlib/`
confirmed that the current Mathlib checkout has substantive Chebyshev results
in `Mathlib.NumberTheory.Chebyshev`: `Chebyshev.psi_eq_sum_theta`,
`Chebyshev.primeCounting_eq_theta_div_log_add_integral`,
`Chebyshev.eventually_primeCounting_le`, `Chebyshev.pi_ge`, and
`Chebyshev.pi_le_log4_mul_div`. These connect the actual prime-counting
function to the Chebyshev theta/psi functions and give bounds. They are useful
arithmetic results, but this inspected owner does not provide the Riemann
explicit formula expressing the prime-counting error as a sum over zeta zeros,
nor a proof of the Prime Number Theorem asymptotic.

`ActualRiemannZetaVonMangoldtBridge` is also substantive but has a narrower
domain: its theorem identifies the von Mangoldt Dirichlet series with
`-ζ'/ζ` only when `1 < Re(s)`. The zero-amplitude module proves estimates for
finite sums over supplied complex numbers. There remains no checked theorem
composing these fragments into a zero-sum formula for the actual Chebyshev or
prime-counting function. This search is bounded to the stated source roots and
the pinned Mathlib tree; it is not a claim that no such theorem exists outside
those materials.

Within that finite carrier, `zero_wave_real_part` proves the exact oscillatory
term formula
`Re(x^ρ/ρ) = x^(Re ρ) * ((Re ρ * cos(Im ρ * log x) + Im ρ * sin(Im ρ * log x)) / ((Re ρ)^2 + (Im ρ)^2))`
for `x > 0`, and `conjugate_zero_summand_pair` proves that a term plus its
conjugate is twice its real part. These identities explain the amplitude and
frequency of a single supplied zero term; they do not prove zero existence,
dominance in an infinite sum, or the prime-counting explicit formula.
`critical_line_conjugate_pair_wave` gives the same paired contribution with
the square-root envelope under the explicit premise `Re ρ = 1/2`.
`riemannHypothesis_actual_zero_pair_wave` derives that statement from the RH
proposition for an actual nontrivial zeta zero, so it remains conditional on
RH and does not establish that premise.

The prime-side carrier has a precise endpoint convention. The new
`smoothedChebyshevPsi_nat_eq` theorem proves that at every positive integer
`n`, its endpoint average equals `Chebyshev.psi n - Λ(n)/2`; away from integer
discontinuities, the existing owner identifies it directly with Mathlib's
`Chebyshev.psi`.

For finite sums, `finite_zero_sum_real_wave_expansion` aggregates the
individual cosine/sine formulas unconditionally, retaining the exponent
`Re ρ` term by term. `exists_actual_zeta_zero_height_cutoff_wave_expansion`
applies this to the canonical finite set of actual nontrivial zeros with
bounded height. The square-root envelope only appears in the separate RH
conditional theorem below.

The owner also proves `finite_RH_zero_sum_real_wave_expansion`: for any
supplied finite set consisting of actual nontrivial zeta zeros, and under RH,
the **real part** of Mathlib's finite `zeroSum` is the sum of the explicit
cosine/sine amplitudes with common envelope `x^(1/2)`. The real-part statement
does not need conjugation closure; the separate theorem
`finite_zero_sum_real_of_conjugation_closed` establishes reality when closure
is supplied. `exists_RH_actual_zero_height_cutoff_wave_expansion` applies this
to the canonical finite height cutoff of actual nontrivial zeta zeros, with
the cutoff theorem providing the set and its bound. Both results are still
finite and conditional on RH; neither establishes RH, zero existence,
convergence of an infinite sum, or the prime explicit formula.

The combined theorem `exists_RH_actual_zero_height_cutoff_real_wave_packet`
returns one canonical cutoff together with both the RH real-part expansion
and the zero imaginary part from conjugation closure. Its axiom audit reports
only `propext`, `Classical.choice`, and `Quot.sound`.

The search also located Mathlib's genuine Euler product in
`Mathlib.NumberTheory.EulerProduct.DirichletLSeries`. Its finite prime products
converge to `riemannZeta s` for `1 < s.re`, and its `HasProd` and `tprod`
variants give the corresponding infinite-product statements. Together with
the repository's von Mangoldt logarithmic-derivative bridge, this formally
grounds the transcript's prime-factorization/log-derivative account in the
domain of absolute convergence. It does not analytically continue that
identity into the critical strip or derive a prime-counting explicit formula
from the zeros.

The lemmas `chebyshevPsi_eq_mathlib` and
`smoothedChebyshevPsi_eq_mathlib` in `PrimeZeroWaveAmplitude.lean` close only a
carrier-convention gap: the finite cutoff sum agrees with Mathlib's `ψ`, and
the project's smoothed version agrees away from integer cutoffs. The latter
does not prove the formula field of the `ExplicitFormula` packet.

The module reuses the repository owner
`RiemannZetaZeroLocationEquivalences.criticalStrip_box_zeros_finite`, which
proves that actual nontrivial zeta zeros with `|Im ρ| ≤ T` form a finite set.
It extracts that set as a `Finset ℂ` and combines it with the triangle
inequality to bound the corresponding finite zero sum. This is the canonical
height cutoff in the critical strip, not a closed-disk surrogate. The bound
retains the individual factors `1 / ‖ρ‖`; it supplies neither an asymptotic
zero count nor convergence/equality to an explicit formula.

`exists_nontrivial_zeta_zero_height_cutoff_RH_bound` specializes the finite
estimate under RH and an explicit uniform height separation `H ≤ |Im ρ|` for
the cutoff zeros. It yields the finite bound
`card(Z) * x^(1/2) / H`; the RH premise, height separation, and finite cutoff
are all visible. No limiting or global prime-error estimate is inferred.

Using `RiemannZetaConjugation.riemannZeta_conj`, the module also proves that
this finite height cutoff is closed under complex conjugation. Thus the cutoff
can satisfy the `zeros_conjugate_pairs` field of the finite formula packet.
The theorem `finite_zero_sum_real_of_conjugation_closed` proves the finite
sum is real for positive real `x` whenever its index set is conjugation-stable;
`exists_actual_zeta_zero_height_cutoff_real_sum` specializes this to the actual
finite height cutoff. This is finite Schwarz symmetry of the supplied sum,
not convergence or a real-valued infinite explicit formula.
The separate `formula_holds` field remains an explicit input, so this
structural compatibility does not prove that packet's claimed formula.

The machine-readable graph is the existing unified
[`RepositoryGroundedBreathingCausalPoset.lean`](../lean/InfoGeometry/Synthesis/RepositoryGroundedBreathingCausalPoset.lean).
Its direct dependency edges carry exact theorem-shaped implications and have
a strict rank. The prime arithmetic, finite actual zero-wave, and
potential-generated flow nodes now live in that same carrier. The damped
prime-wave field is connected to the actual logarithmic derivative for
`σ > 1`; finite zero-wave packets remain disconnected from this field, and no
zero-sum explicit formula is asserted. This remains a selected source-grounded
graph, not an ordering of every repository archetype.

## External proof claim: current classification

Andrew Rubinstein’s Waterloo page records the 20 November announcement, the
25 November shortened Lean proof, and reports compile, axiom, kernel replay,
and independent-kernel checks. The page also labels the expository accounts
work in progress and says the original proof’s long guide does not itself prove
the principal auxiliary theorems. An independent 27 November audit reports a
source build and the expected Mathlib RH type/axioms, but explicitly says it is
not a certification of the proof. A constant `True` auxiliary predicate by
itself does not refute a kernel-checked derivation; the relevant questions are
whether the closed proof term checks against the intended theorem and whether
the source/dependencies preserve that statement. This repository has not
downloaded or compiled that external archive in this task.

External references:

- [Waterloo proof and verification status](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)
- [Independent build and dependency audit (arXiv:2611.37492)](https://arxiv.org/abs/2611.37492)
- [Community Lean formalization and theorem statements](https://github.com/leanprover-community/riemann-hypothesis)

## Scope and next formalization gap

The closest small, non-proxy target is to replace the `ExplicitFormula` data
packet with a theorem for a precisely specified finite truncation/smoothing,
then prove convergence to a limiting formula under explicit analytic
hypotheses. That requires an actual zero enumeration/order, contour or Mellin
argument, and convergence estimates; the current finite `Finset` packet cannot
stand in for them. The current task does not add a new RH proof or connect
abstract wave envelopes to actual zeta zeros.
