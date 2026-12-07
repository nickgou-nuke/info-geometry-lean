# Quantum clocks and polynomial counting correlations

Date: 2026-12-07. Source baseline:
`5342d1e3a81af4671e34ead737215ec57bdf496f`.
Upstream publication base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The local source baseline has the same tree
`00cbd8f4d162c92c87de8a34e5d9dc64a8437435` as the published PR 508 commit
`8aa32ba8a0295ede8f47bad0885a115eb7055e7c`.

## Scope and implementation

The supplied interview transcript concerns quantum proper-time clocks,
interferometric visibility, resonant graviton detection, phonon counting and
second-order correlations. The precise reusable additions are ten theorem
statements with explicit proof scripts in three existing owners: a real
phase-plane projection residual and its
saturation criteria; a mixed polynomial canonical commutator and all-power
vacuum action; and algebraic Fock adjointness, normally ordered moment
scaling, a number-operator factorial moment and correlation invariance.

These are mathematical ingredients for those applications. This patch does
not construct a gravitational detector, identify proper time with modular
time, or prove field quantization from detector clicks. No original source
declaration, source lane, or transcript was removed. Existing interfaces and
dependency pins are preserved; no new assumption structure or carrier was
introduced.

**Native validation is pending.** The mathematical statements and proof
scripts have been source-reviewed; this draft does not claim that Lean has
accepted these additions. See the validation record below.

The input is `Pasted text(20261207-173143).txt`, SHA-256
`9a08d014e963839d6bf53312de1a51cd0d6a69be70843851d339fe12f5c54cfa`.
It is a transcript requiring source correction, not a proof authority. In
particular, the primary papers identify the physicist as **Igor Pikovski**.
The earlier Fenchel–Zorn work remains on its separately published draft,
[PR 508](https://github.com/nickgou-nuke/info-geometry-lean/pull/508).

## Search coverage and ownership

Before owner selection, exact-symbol and alternate-form searches were
followed by reading definitions, theorem hypotheses, proofs, imports and
consumers. The accompanying
[keyword inventory](QUANTUM_CLOCK_COUNTING_KEYWORD_INVENTORY_2026_12_07.json)
records all patterns, matching paths and line numbers. It enumerates and
reads all **58,105 materialized tracked Lean paths**, with zero missing paths
and zero read errors: 28,585 in `lean/`, 27,088 in `src/`, 1,076 in `proofs/`,
and the remaining tracked external-reference, verification, historical and
other source paths. Twelve tracked symlink paths are included; this is a
path count, not a count of unique source contents.

The 33 Gitlink roots are separately enumerated. Their unmaterialized
contents were not searched. A filesystem enumeration including ignored
paths found no additional untracked Lean owner. No current compiler-backed
declaration graph was available to certify a complete semantic dependency
inventory. The exhaustive claim concerns materialized lexical enumeration;
the semantic audit is bounded to the relevant owners and consumers below.

| Lexical family | Matching paths, including both source lanes |
|---|---:|
| Clocks, proper time and time dilation | 50 |
| Real phase and internal phase | 200 |
| Interference, coherence and visibility | 618 |
| Gravitons, phonons and detector language | 185 |
| Bosonic operators, CCR and Fock pairing | 5,288 |
| Counting and correlations | 114 |
| Mode mixing and conversion | 899 |
| Semiclassical and quantum-gravity limits | 43 |

These overlapping counts include comments and lexical false positives. A
keyword match is not a theorem identifying two mathematical constructions.
The pre-edit inventory is independently bound to the baseline by recomputing
its source fingerprint with the exact baseline blobs for the five changed
owners; the resulting hash matches
`4a8917845d212070824abac88355bd8380b7bee0165df17e7a27342fcd55449f`.

The five changed Lean owners have identical pre-change blobs at the source
baseline and the upstream publication base. Their repository import closure
uses the three selected owners and the unchanged
`Canonical/FiniteDimensionalCCRNoGo.lean`; remaining imports are Mathlib.
The seven-file publication therefore targets `main` without including the
separate Fenchel–Zorn patch. The lexical inventory retains its original
source baseline rather than being relabeled as a scan of another tree.

All owner paths in the following table are relative to
`lean/InfoGeometry/`, unless another root is shown.

| Transcript archetype | Existing source | Precise source scope and use |
|---|---|---|
| Two real phase quadratures | `QuantumGeometry/RealPhaseObservableGram.lean`; `Krein/InternalPhaseGram.lean` | Actual orthogonal square root of minus one, Gram positivity and Bessel bounds. The generic phase owner receives the residual and saturation results. |
| Phase-independent transition strength | `Physics/NuclearRealClockTransitionStrength.lean` | `twoQuadratureStrength` and endpoint phase-rotation invariance. A general transition operator does not automatically give a visibility bounded by one. |
| Unitary phase evolution | `OperatorAlgebra/RealPhaseExponentialFlow.lean`; `Canonical/RealDoubledWaveplate.lean` | Exponential/group/isometry results on their stated carriers. A star-algebra phase element and an inner-product-space isometry require a representation map before being identified. |
| Normalized overlap and partial trace | `QuantumGeometry/Projective/NormalizedOverlapDifferential.lean`; `Quantum/FinitePartialTrace.lean`; `Quantum/DensityMatrixPurity.lean` | Actual overlap differentiation, finite partial traces and density-purity calculations. These owners do not yet compute a controlled proper-time path–clock experiment. |
| Interferometry and COW | `Optics/MannheimDoubleSlitSpacetimeCoherence.lean`; `Quantum/MannheimCOWAndSpinorPrecession.lean` | A genuine two-path matrix calculation and stated COW formulas. The former's tent-shaped `coherenceVisibility` is a defined model, not a derived clock-state overlap. |
| Proper-time coordinates | `Geometry/RindlerLapseCalculus.lean`; `Chronometry/MatrixClock.lean` | Coordinate derivatives and metric pullback in the first owner; an order-12 companion matrix in the second. Neither name supplies a quantum proper-time Hamiltonian. |
| Bosonic creation, annihilation and occupation | `Twistor/RealTwistorPolynomialCCR.lean`; `Twistor/RealTwistorFockPairing.lean` | Native real multivariable polynomials, multiplication, differentiation, exact CCR and an explicitly constructed positive factorial pairing. These are the selected operator owners. |
| Existing number defect | `Quantum/BosonicCCRNumberDefect.lean`; `Physics/NuclearPhononRPAAlgebra.lean` | The former proves a number-defect identity on a supplied `PhononRPA` carrier; the latter has an actual shift representation without the selected Fock pairing. No proxy witness is introduced to transport the new result. |
| Glauber language and detector rates | `Probability/GlauberTensorCopulaInvariance.lean`; `Probability/DetectorGlauberCorrelatorInversion.lean` | Finite scalar separable sums and scalar rates. Their names do not establish noncommutative quantum correlations. |
| Two-port scattering | `proofs/TwoPortScatteringCoefficients.lean` | A real indefinite-metric scattering identity, without the vacuum Fock-moment transfer theorem. |
| Gravitational and acoustic terminology | `Canonical/GravitationalSolderingTracelessBridge.lean`; `Physics/AcousticTrappedSurfaceHorizonDecoupling.lean`; `Physics/Section29QuantumEffectiveAction.lean` | Stated tetrad/scalar, acoustic-horizon and truncated effective-action results. They are not a resonant quantum detector dynamics or a quantum-jump observation. |

The phase owner's direct aggregate consumer is `InfoGeometry/All.lean`.
Polynomial consumers include `RealTwistorFockPairing`,
`RealTwistorOneParticleSector`, `RealTwistorDualCCR`,
`RealSupertwistorOperators` and `RealConstructs`. Both existing polynomial
owners have byte-identical `src/` counterparts and receive the same changes.
The phase owner has no `src/` counterpart; none is manufactured. The new
symbols were separately checked for collisions. Existing consumer APIs are
preserved.

## Real phase-plane geometry

Use the existing native real inner-product space `H` and linear isometry
equivalence `J : H ≃ₗᵢ[ℝ] H`, with `J (J x) = -x`. Completeness is not assumed.
For `‖u‖ = 1`, let

\[
q_0=\langle u,v\rangle,\qquad q_1=\langle Ju,v\rangle,
\qquad r=v-q_0u-q_1Ju.
\]

The new results prove

\[
\|r\|^2=\|v\|^2-q_0^2-q_1^2,
\qquad
q_0^2+q_1^2=\|v\|^2
\iff v=q_0u+q_1Ju
\iff v\in\operatorname{span}_{\mathbb R}\{u,Ju\}.
\]

| New declaration in `RealPhaseObservableGram` | Role |
|---|---|
| `phase_projection_residual_norm_sq` | Computes the actual explicit projection residual using the orthogonality of `u` and `J u`. |
| `phase_overlap_eq_norm_sq_iff_projection` | Turns equality in the existing Bessel bound into vector reconstruction. |
| `phase_overlap_eq_norm_sq_iff_mem_span` | Expresses the equality criterion with native `Submodule.span` and `Submodule.mem_span_pair`. |

For unit `v`, the residual gives exactly the deficit of the squared
two-quadrature overlap from one. The patch does not define an arbitrary
function named visibility and assume its interpretation. Operational fringe
visibility still requires a path–clock state, controlled internal evolution,
a phase sweep, recombination and Born probabilities. Optimal which-path
distinguishability further requires a measurement or trace-norm theorem.

## Noncommutative polynomial mode transport

For finite mode index type `ι`, retain

\[
\mathcal P=\mathbb R[X_i\mid i\in\iota],\quad
a_i=\partial_{X_i},\quad c_i(p)=X_i p,\quad N_i=c_i a_i.
\]

The mode set is finite; the full polynomial representation is infinite
dimensional when the index type is nonempty. The operator algebra is native
`Module.End ℝ (MvPolynomial ι ℝ)`. The pairing is the existing finite
coefficient construction

\[
B(X^m,X^n)=\delta_{mn}\prod_i m_i!.
\]

Its strict positivity and creation–annihilation adjointness are previously
proved, not fields assumed in a newly introduced structure. Define, only as
mathematical shorthand here,

\[
A=r a_i+s a_j,\qquad C=r c_i+s c_j.
\]

The two additions to `RealTwistorPolynomialCCR` are:

| New declaration | Exact result |
|---|---|
| `mixed_annihilate_create_commutator` | For `i ≠ j`, `A C − C A = (r²+s²) I`. |
| `mixed_annihilate_pow_apply_of_vacuum` | From `a_j p = 0`, every natural power satisfies `A^k p = r^k a_i^k p`. |

The second proof derives preservation of the auxiliary vacuum under signal
annihilation from commuting partial derivatives, then proves the power law
by induction. It does not assume a scalar attenuation law in place of an
operator calculation.

The five additions to `RealTwistorFockPairing` are:

| New declaration | Exact result |
|---|---|
| `mixed_create_pow_annihilate_pow_adjoint` | `B(C^k p,q) = B(p,A^k q)`. |
| `number_second_factorial_fockPairing` | `B(p,(N_i²−N_i)p) = B(a_i²p,a_i²p)`, deriving the number defect from the actual CCR. |
| `mixed_annihilate_pow_fockPairing_of_vacuum` | Under the auxiliary vacuum condition, `B(A^k p,A^k p) = (r²)^k B(a_i^k p,a_i^k p)`. |
| `mixed_normalOrdered_fockPairing_of_vacuum` | The same quantity is the expectation `B(p,C^k A^k p)` of the actual normally ordered noncommutative operator. |
| `mixed_annihilate_second_correlation_of_vacuum` | If additionally `r ≠ 0` and `a_i p ≠ 0`, the transmitted first moment is strictly positive and the normalized second-order ratio is unchanged. |

Explicitly, the final theorem proves both positivity and

\[
\frac{B(A^2p,A^2p)B(p,p)}{B(Ap,Ap)^2}
=
\frac{B(a_i^2p,a_i^2p)B(p,p)}{B(a_ip,a_ip)^2}.
\]

The factor `B(p,p)` permits an unnormalized state. The nonzero hypotheses
give a positive denominator; a totalized `0/0` is not being described as a
physical vacuum correlation. Arbitrary real coefficients give a scaling
law. Attenuation adds `r² ≤ 1`; the canonical mixed bosonic mode additionally
uses distinct modes and `r²+s² = 1`.

The output result is a **normally ordered correlation**. For distinct modes
`i ≠ j`, put `N_b = C A`. Its number-factorial interpretation must retain the
normalization: the operator identity is
`N_b² − (r²+s²) N_b = C² A²`, and only in the canonical case does its left
side become `N_b(N_b−1)`. This generalized output-number identity follows
algebraically from the proved mixed CCR but is not exported as an additional
theorem in this patch. The exported number-factorial bridge is for the
existing `N_i`.

These results concern pure real polynomial states and finite algebraic
operations. No Hilbert completion, dense embedding, coherent-state limit,
general mixed-state extension or implemented beam-splitter unitary is
claimed. A Hamiltonian derivation of `r(t),s(t)` and a noisy detector model
remain separate developments.

## Established dependency order

The following arrows record mathematical use in this patch. They do not
identify the two carriers or assert physical causal influence.

```mermaid
flowchart TD
  J["Orthogonal phase J² = −I"] --> P["Phase-plane residual"]
  P --> S["Bessel saturation and span"]
  D["Polynomial differentiation and CCR"] --> A["Mixed commutator"]
  D --> V["Vacuum power action"]
  B["Positive factorial pairing and adjoints"] --> M["Normally ordered moment scaling"]
  V --> M
  D --> F["Input number factorial moment"]
  B --> F
  M --> G["Positive-mean correlation invariant"]
```

The clock branch and the counting branch remain incomparable until an
explicit representation or experiment construction connects them. Earlier
five-gradings, Majorana screens, modular reflections, causal-cone dilation
and nuclear CAR models are not identified with these bosonic operators by
terminology alone.

## Primary-source alignment and physical corrections

1. Zych, Costa, Pikovski and Brukner,
   [*Quantum interferometric visibility as a witness of general relativistic proper time*](https://arxiv.org/abs/1105.4531),
   Nature Communications 2, 505 (2011): clock-state overlap controls
   interferometric contrast in the specified experiment. Proper-time
   differences can give revivals; a universal monotone loss or universal
   cosine formula does not follow. The phase-plane patch supplies geometric
   ingredients, not the experimental derivation.
2. Tobar, Manikandan, Beitel and Pikovski,
   [*Detecting single gravitons with quantum sensing*](https://arxiv.org/abs/2308.15440),
   Nature Communications 15, 7229 (2024): a proposed massive acoustic
   resonator and quantum-jump sensing scheme. It is not a report of an
   accomplished graviton-counting experiment.
3. Toccacelo, Beitel, Andersen and Pikovski,
   [*Quantum State Characterization of Gravitational Waves via Graviton Counting Statistics*](https://arxiv.org/html/2602.09125v1)
   (2026), especially the mode-conversion and second-order-correlation
   sections: vacuum auxiliary input gives loss-invariant normalized
   correlations; thermal noise and state tomography require additional
   analysis. The Lean patch implements the polynomial operator mechanism,
   without the paper's dynamical or general Gaussian-state construction.
4. Carney, Domcke and Rodd,
   [*Graviton detection and the quantization of gravity*](https://arxiv.org/abs/2308.12988),
   Physical Review D 109, 044009 (2024): a classical gravitational drive
   coupled to a quantum detector can reproduce discrete clicks. Additional
   nonclassicality tests distinguish stronger claims. No universal
   no-classical-gravity theorem is asserted here.
5. Kent,
   [*Simple refutation of the Eppley–Hannah argument*](https://arxiv.org/abs/1807.08708)
   (2018): the argument's assumptions about classical coupling to quantum
   states matter. It cannot be treated as an assumption-free theorem
   requiring quantization.
6. Colella, Overhauser and Werner,
   [*Observation of Gravitationally Induced Quantum Interference*](https://doi.org/10.1103/PhysRevLett.34.1472)
   (1975): the correct COW names. The transcript's attribution is garbled.

An ensemble correlation identity does not specify the number of trials
needed to estimate it. Nor does \(g^{(2)}\) determine an arbitrary counting law:
Poisson mean one and the distribution assigning probability one half to
each of zero and two both have mean one and second factorial moment one,
yet differ as distributions. This is an explanatory counterexample, not a
new Lean result in this patch. One event containing five phonons does not
determine an ensemble moment or provide a precision guarantee. A count or
factorial count can be a one-sample estimator; its uncertainty requires a
sampling model and an error analysis.

## Transcript coverage beyond the implemented owners

| Transcript interval | Mathematical target | Boundary of this patch |
|---|---|---|
| 00:03:25–00:16:06 | Internal evolution along a trajectory, controlled path evolution and clock overlap | The phase-plane geometry is implemented; a proper-time generator, joint state and Born fringe calculation are not. |
| 00:16:06–00:18:36 | Classical–quantum consistency and no-go arguments | A hybrid state space, dynamics, conservation and signalling hypotheses must be specified. Personal priors do not become hypotheses of a fabricated theorem. |
| 00:27:36–00:28:31 | Bell/CHSH bounds and joint probability models | A separate correlation-model branch; it is not inferred from the phase-plane residual. |
| 00:35:02–00:43:55 | Linearized gravity, tensor gauge symmetry, absorption and source flux | No linearized Einstein operator, gauge quotient or physical absorption rate is constructed here. |
| 00:43:55–01:00:35 | Quadrupole coupling, mechanical resonance, damping, thermal populations and selection rules | Polynomial occupation algebra is available. The interaction, dissipative evolution and rotational selection rules remain separate constructions. A phonon is not assigned graviton helicity by naming it spin two. |
| 01:08:16–01:10:55 | Moment transfer, normalized correlations and state inference | The operator moment law is implemented. Full counting laws, arbitrary state tomography and finite-data estimation are not consequences of the second-order ratio. |
| 01:17:29–01:23:23 | Null-result inference and classical-drive alternatives | A calibrated source-to-count likelihood and a specified alternative model are required; finite exposure without clicks does not alone refute an energy-frequency relation. |
| 01:23:23–01:25:19 | Effective excitations and observational equivalence | Distinguishability requires a model-to-observable map and unequal predictions. No microscopic gravity theory is selected by the current algebra. |

The remaining interview segments contain forecasts, methodology, pedagogy,
sponsorship and closing remarks. They do not determine additional theorem
statements. The table records the development frontier without asserting
that every listed construction is absent from every repository owner.

A bounded follow-up found more substantive existing owners for these
frontiers. They are source-audit findings, not additional freshly compiled
targets of this patch:

| Further archetype | Existing carrier or result | Connecting construction still needed here |
|---|---|---|
| Trace-free quadrupole | `Geometry/DeWittMatrixForm.lean` constructs `spatialTraceFreePart` and proves its trace and reconstruction laws. `Projective/GrassmannMeanMotionAndTidalHarmonics.lean` constructs `tidalQuadrupole` and proves a gravitational-force directional derivative. | An actual detector mass quadrupole, rotational covariance, tensor interaction and selection rules. `FierzStressProjectionContext` supplies its `spin2Projector` as data; it does not derive the physical projector. |
| Dissipative quantum evolution | `Modular/SchrodingerGKSLFlowBridge.lean` constructs a finite-matrix flow, semigroup and ODE results; `Modular/RealifiedSchrodingerGKSL.lean` proves realification intertwining. | A bridge from these finite carriers to the bosonic polynomial domain, with an appropriate oscillator state and domain/noise analysis. |
| Concrete thermal channel | `Modular/GKSLGibbsAndDuallyFlatSpinCumulants.lean` constructs a two-state CAR thermal channel and Kraus representation. | A two-state CAR channel is not the oscillator CCR attenuation channel. The displayed normalization `∑ K†K = I` certifies trace preservation of the Schrödinger map; its theorem name must not be used to infer that a general thermal map preserves the identity. |
| Actual count probability | `Spectrometry/DecoupledBernoulliMoments.lean` constructs a finite product `PMF` and proves covariance and accepted-count variance. | Connect oscillator measurements to repeated records and prove exposure/noise-dependent estimates. `PoissonGibbsModel` gives Gibbs weights rather than a Poisson sampling law; a scalar `poissonPMF` formula elsewhere is not an inference pipeline. |

The bounded Bell/CHSH follow-up found only unrelated lexical matches in the
inspected `lean/`, `src/` and `proofs/` paths. It does not certify
repository-wide absence. A common classical outcome model and its actual
correlation inequality remain separate from this patch.

## Validation status

At this publication checkpoint the source and independent mathematical
reviews are complete. A fresh invocation of the unchanged maintained
verifier with `--no-wait` returned **2** at the shared-lock acquisition step,
reporting the lock held by `twin-current:2520`. It did not start the native
compiler. The earlier diagnostic log likewise records a lock request and
has no successful build result. No native compilation, axiom-audit,
warnings-as-errors file-check, scoped source-gate or full publication-gate
pass is claimed for this patch.

The fresh attempt's receipt records unchanged hashes for all five selected
Lean sources. Its log SHA-256 and exact command are retained in the keyword
inventory. The user renewed the upstream publication request after the
missing validation was disclosed. This change is published as an unmerged
draft; the outstanding acceptance checks remain required before merging.

The planned check uses the repository-pinned Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, with ordinary native package
locations and no dependency changes. The final audit repeats the selected
native Lake build under its own held shared lock, then binds the resulting
exports and full selected source closure before inspecting declarations.
This avoids assuming that an artifact is the output of an earlier build
merely because its filename is unchanged.

The canonical phase file and the actual two `src` owner files are to be
elaborated with warnings as errors against the selected canonical imports.
That is a bounded source file check, not an independent `src` closure build.
The full root build and
publication gate are not established by these checks. Prior full-gate
blockers are recorded in the
[Fenchel–Zorn audit](https://github.com/nickgou-nuke/info-geometry-lean/blob/8aa32ba8a0295ede8f47bad0885a115eb7055e7c/docs/FENCHEL_ZORN_BKM_ATTACHMENT_AUDIT_2026_12_07.md);
they are not silently reclassified as new successful validation.

## Nearest further constructions

The next clock step is an actual controlled two-path state and Born fringe
calculation, followed by a specified proper-time evolution. The next
counting step is a canonical two-mode evolution and the mixed output-number
factorial identity, followed by state completion or mixed-state extensions
as needed. Noise, estimator uncertainty and classical-model exclusion
require their own hypotheses and proofs. These targets remain in this
contract rather than as proof holes or assumed law fields in source owners.
