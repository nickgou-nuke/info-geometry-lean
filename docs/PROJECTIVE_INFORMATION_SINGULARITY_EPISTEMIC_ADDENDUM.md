# Projective-information singularity: epistemic addendum

This addendum extends [the projective contact and Peirce compilation](PROJECTIVE_CONTACT_PEIRCE_EPISTEMIC_COMPILATION.md) with the later Plücker/logit/dilaton/log-étale claims. It records exact formula scope and counterchecks; it does not duplicate Lean declarations or promote analogies to theorem dependencies.

## Claim ledger

| ID | Candidate statement | Grounded status |
|---|---|---|
| A1 | For a secant through `(x₁,y₁)` and `(x₂,y₂)`, with `x₂-x₁ ≠ 0`, slope `p=(y₂-y₁)/(x₂-x₁)`, and minors `p₀₁=x₂-x₁`, `p₁₂=x₁y₂-x₂y₁`, one has `p₁₂/p₀₁=x₁p-y₁`. | `[accepted_limited_scope]` Elementary affine algebra, already stated in the supplied candidate `plucker_minors_ratio_equals_legendre_transform`. It is not a Legendre–Fenchel conjugacy theorem and adds no operator or twistor map. No scalar duplicate was added. |
| A2 | For a differentiable curve, `x y'(x)-y(x)` is the degree-one Euler defect; for an affine chord `y=px-z*`, it equals `z*`. | `[accepted_limited_scope]` Direct calculus/algebra. To infer global degree-one homogeneity from vanishing defect requires a domain and regularity statement along rays; one pointwise equation alone is not that theorem. |
| A3 | For `s=σ+iγ`, the scalar `λ=s-1/2` has `Re λ=0` iff `σ=1/2`; if `γ≠0`, then `Im(λ²)=0` and `Re(λ²)≤0` iff `σ=1/2`. | `[accepted_limited_scope]` Correct complex arithmetic. This characterizes a scalar; it does not constrain zeros of any zeta or L-function. The corresponding candidate theorem does not define a scale-flow operator or prove an eigenfunction equation. |
| A4 | On the punctured affine line, the rational coefficients satisfy `1/s - 1/(s-1)=1/(s(1-s))`. | `[accepted_limited_scope]` Correct after `s≠0,1`. Calling these coefficients “log-étale 1-forms” requires a differential-form/log-scheme carrier; the proposed Lean `Field` functions only prove a rational identity. |
| A5 | On real `0<s<1`, `log(s/(1-s))` vanishes at `1/2` and changes sign under `s↦1-s`; its derivative is `1/(s(1-s))`. | `[accepted_limited_scope]` The parity and zero are elementary real-log facts; the derivative requires a differentiable function statement. The pasted candidate proves parity and zero, not the derivative. `Real.log`'s axiom footprint must be inspected; its use is noncomputable and does not meet a blanket zero-`Classical.choice` claim without that audit. |
| A6 | Pullback under `f(s)=1-s` exchanges `ds/s` and `ds/(s-1)`. | `[accepted_limited_scope]` Correct with the pullback differential sign `df=-ds`. The pasted Lean statement encodes coefficient identities with a leading minus sign; it does not define Kähler differentials or an étale site. The resulting 2-by-2 swap matrix is a representation on this two-element formal basis, not by itself a Clifford-algebra theorem. |
| A7 | The critical line is the zero-dilaton locus and the Riemann Hypothesis follows because positive operator energy forbids zeros away from it. | `[bucket_3_open_debt]` The first clause is a scalar coordinate criterion when the logit is defined; the second has no supplied map from zeta zeros to a positive operator/state and no theorem connecting such an energy to zero exclusion. RH remains outside the Lean consequences recorded here. |
| A8 | The inverse modular-`λ` uniformization has the displayed asymptotic `τ≈(i/π)log(λ/[16(1-λ)])` and its translation is `τ↦τ+1`. | `[countermodel_found]` Under the usual convention `q=e^{πiτ}` and `λ(τ)=16q+O(q²)`, inversion gives `τ≈(1/(πi))log(λ/16)=-(i/π)log(λ/16)` modulo branch/period choices, so the supplied sign is reversed. NIST DLMF §23.17 gives the expansion `λ=16q(1+O(q))` and `q=e^{πiτ}`; the defining congruence subgroup `Γ(2)` has translation period `2` (a unit translation is not in `Γ(2)`). See [DLMF §23.17](https://dlmf.nist.gov/23.17) and Simons, [“The Fourier Coefficients of the Modular Function λ(τ)”](https://doi.org/10.4153/CJM-1952-007-6). Neither asymptotic identifies the arithmetic IUT log-link. |
| A9 | `c(s)=(s-1)/s` satisfies `log(-c(s))=-logit(s)`. | `[bucket_2_conditional]` Algebraically `-c(s)=(1-s)/s`; the logarithmic identity holds modulo `2πi` and requires a chosen branch/domain avoiding `0` and `1`. No global complex logit is defined on the punctured sphere. For any branch, `Re(logit(s))=0` iff `|s/(1-s)|=1`, equivalent to `Re(s)=1/2`. This coordinate fact is not a zeta-zero theorem. |

## Source-grounded owner map

- The finite affine Plücker minor calculation is present as a proposed formula in the intake; the bounded search `rg -n "plucker_minors_ratio_equals_legendre_transform|euler_dilaton_defect_equals_plucker_legendre_intercept|dilatonEigenvalue|logEtaleOmega0" lean -g '*.lean'` found no repository Lean declaration with those names. This is not evidence that the identities are absent from all equivalent formulations.
- The existing contact/convex owners are [`Geometry/LegendreDuality.lean`](../lean/InfoGeometry/Geometry/LegendreDuality.lean), with `projectiveIncidenceDefect_eq_fenchelGap` and `FenchelYoungEquality` laws, and [`Twistor/FenchelContactIncidence.lean`](../lean/InfoGeometry/Twistor/FenchelContactIncidence.lean), which builds a nonzero native endomorphism dyad and an actual idempotent projector. The latter has real normed-space and continuous-dual carriers; it is not the 2D secant calculation.
- The existing contact involution is [`Canonical/KleinErlangenSphereContactAndBinaryForms.lean`](../lean/InfoGeometry/Canonical/KleinErlangenSphereContactAndBinaryForms.lean), `klein_sec9_contact_legendre_unification`. It uses contact coordinates `(x,z,p)` and proves the contact-form sign law in that carrier.
- The existing three-horizon ring owner is [`OperatorAlgebra/PeirceSpine/ThreeHorizonHodgeDecompositionPoset.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/ThreeHorizonHodgeDecompositionPoset.lean); the five grouped integer-weight equations are collected in [`ThreeHorizonIntegerFiveGradingBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/ThreeHorizonIntegerFiveGradingBridge.lean). Those results do not construct differential forms on the tripod or an analytic scale-flow representation.
- `rg -n "TannakaDuality|Aut.*[Ff]iber|tensor automorphism|Tannakian" lean/InfoGeometry -g '*.lean'` found finite-group Tannaka imports/usages and a comodule owner whose module comment explicitly separates itself from later reconstruction results. The bounded search did not find a repository-owned general fiber-functor reconstruction theorem. Thus the Tannakian slogan cannot be used as a proved edge from the Peirce theorem.

## Literature retrieval record

Read-only Alexandria retrievals were run against `http://127.0.0.1:8538`, database `alexandria_dag_brain`; all results are tagged `retrieval_context_only`, not Lean evidence.

- The Klein/Erlangen and Peirce query returned material from *Sophus Lie and Felix Klein: The Erlangen Program and its Impact in Mathematics and Physics* and McCrimmon's *A Taste of Jordan Algebras*.
- The Legendre/contact query returned literature on Legendre/projective duality and generalized Legendre transforms.
- The five-grading query returned a parabolic-geometry source defining a `|k|`-graded Lie algebra by a direct sum and `[g_i,g_j]⊆g_{i+j}`, as well as Jordan Peirce-decomposition material.
- The modular-λ query returned only low-relevance theta/lambda material; it did not supply adequate evidence for the claimed asymptotic or deck transformation. The sign and period correction above are a direct check against the standard `q=e^{πiτ}` normalization and should be source-verified before being promoted to a literature-cited statement.

## Cotangent action, Fisher metric, and spectral claims

The follow-up proposes that the tripod reflection acts by the Pauli swap and the order-three map acts by the same matrix as its coordinate representation. For the stated rational forms

```text
ω₀ = ds/s,       ω₁ = ds/(s-1),
f(s) = 1-s,      c(s) = 1/(1-s),
```

the pullbacks, computed using `d(f(s))=-ds` and `d(c(s))=ds/(1-s)^2`, are indeed

```text
f*ω₀ = ω₁,            f*ω₁ = ω₀,
c*ω₀ = -ω₁,           c*ω₁ = ω₀-ω₁.
```

Thus the coefficient matrices on the column `(ω₀,ω₁)ᵀ` are

```text
X = [[0,1],[1,0]],       C = [[0,-1],[1,-1]].
```

Direct matrix multiplication gives `X²=I`, `C³=I`, and `X C X=C²`; this is the standard two-dimensional linear representation of the `S₃` presentation. This coordinate computation is not yet a Lean action on algebraic de Rham cohomology. The current checkout search found no `TripodGL2` or `DilatonPluckerLogEtaleBridge` source files or declarations, so the supplied modules were not compiled as repository owners. Nor does the displayed basis make this a unitary qubit-Clifford representation: `CᵀC ≠ I` in the standard Euclidean inner product. A Clifford/unitary label requires an explicit Hilbert structure and compatibility proof (and a stated Pauli-group action).

The square of the logit differential is

```text
(dξ)² = dp² / (p²(1-p)²),       ξ=log(p/(1-p)).
```

For a Bernoulli model, the Fisher–Rao metric is

```text
g_FR = dp²/(p(1-p)) = p(1-p)(dξ)²
     = dξ²/(4 cosh²(ξ/2)).
```

Therefore `(dξ)²` is related to the Fisher metric by a nonconstant factor; it is not the Fisher metric itself. It is also a quadratic differential, while the hyperbolic metric of the three-punctured sphere is a complete real Riemannian metric. Equating them needs additional data and a proved comparison. Divergence of the logit at `p→0,1` does not by itself imply infinite Fisher–Rao distance; the one-dimensional Fisher–Rao distance to those endpoints is finite.

For the scale eigenvalue, the repository already has [`BerryKeatingDilationSpectrum.lean`](../lean/InfoGeometry/Physics/BerryKeatingDilationSpectrum.lean). It defines `mellinMultiplier s = i*(s-1/2)` and proves scalar real/imaginary-part identities and the location where this multiplier is real. This is a convention distinct from the proposed `D_scale` eigenvalue `s-1/2`; neither scalar calculation establishes a dissipative flow, Lyapunov exponent, stationary-state criterion, or zeta-zero restriction. The existing [`RiemannXiCayleyZeroBridge.lean`](../lean/InfoGeometry/Arithmetic/RiemannXiCayleyZeroBridge.lean) proves, among other statements, completed-`Xi` reflection and the critical-line/Cayley-unit-circle equivalence. It transfers a zero equation between `Xi` and `ζ` in the critical strip; it does not exclude zeros away from the critical line.

No source-grounded path was found from an invariant tractor norm to the spectrum of a zeta-related operator, or from the proposed tripod matrices to either of those arithmetic owners. The claims that off-line zeros are “leaky resonances,” that a tractor norm forbids them, and that only zero-dissipation eigenstates can be zeta zeros remain `[bucket_3_open_debt]`. The scalar equivalence `Re(s-1/2)=0 ↔ Re(s)=1/2` is not a proof about which `s` satisfy `ζ(s)=0`.

The standard modular-λ normalization used in the cusp correction is documented by [NIST DLMF §23.17](https://dlmf.nist.gov/23.17), which gives `λ(τ)=16q(1+O(q))` and `q=e^{πiτ}`; Simons' paper [defines the same λ function and Γ(2) invariance](https://doi.org/10.4153/CJM-1952-007-6). These sources support the sign/period check, not the proposed identification with Mochizuki's arithmetic log-link.

## Deduplication and implementation decision

The proposed `ArnoldProjectiveLegendreContactBridge` duplicates the contact involution already owned by `klein_sec9_contact_legendre_unification`, while its incidence equality duplicates `Geometry.LegendreDuality` and its Plücker calculation is a separate scalar affine identity. The later `DilatonPluckerLogEtaleBridge` would add more scalar fields/functions and a formal two-vector swap but would not connect them to the noncommutative Peirce operator or the zeta function. In keeping with the repository's noncommutative target and the instruction not to add scalar/diagonal stand-ins, neither proposed module was added.

The shortest credible future bridge is an explicitly typed map from the actual homogeneous Fenchel contact pair / endomorphism in `Twistor.FenchelContactIncidence` to a projective-line or differential-form carrier, with its pullback and incidence laws proved. A zeta result would additionally need a defined operator family, a theorem relating its spectrum/functional to zeros, and a valid positivity or resolvent argument. Those maps and implications are not supplied by matching the coordinates `s`, `logit`, and `s-1/2`.

## Rapidity, Fisher–Rao, and the Cayley circle candidate

The newest proposed `ProjectiveRapidityLogitZetaBridge` overlaps with existing owners and needs a correction to its metric interpretation. Its claim ledger is:

| ID | Candidate statement | Grounded status |
|---|---|---|
| R1 | For `v∈(-1,1)`, `p=(1+v)/2` has `logit(p)=log((1+v)/(1-v))=2 artanh(v)`; Einstein addition `v₁₂=(v₁+v₂)/(1+v₁v₂)` multiplies odds and adds their logarithms. | `[accepted_limited_scope]` The odds identity is elementary under the open-interval hypotheses; taking real logs is valid because the odds are positive. [`AitchisonJaynesRapidityBridge.lean`](../lean/InfoGeometry/Physics/AitchisonJaynesRapidityBridge.lean) already defines `einsteinVelocityAdd` and proves `einsteinVelocityAdd_odds` and `einsteinVelocityAdd_logOdds`. [`AitchisonRapidityApollonian.lean`](../lean/InfoGeometry/Physics/AitchisonRapidityApollonian.lean) owns `logit_eq_two_rapidity`, `perturb_odds`, `perturb_logit_additive`, `perturb_rapidity_additive`, and (in the current source) `normalizedVelocity_perturb_eq_einsteinAdd`. Thus the proposed new module would duplicate existing owners. The rapidity convention is `logit/2`. This is additive odds/evidence algebra; calling it Bayesian evidence composition needs a statistical model and update assumptions. The supplied standalone proof was not compiled. |
| R2 | For `p(φ)=(1+tanh φ)/2`, `4p(1-p)cosh²φ=1`. | `[accepted_limited_scope]` This scalar identity is correct. But differentiating gives `dp/dφ=sech²φ/2`, hence `dp²/[p(1-p)]=sech²φ dφ²`. The pasted prose that calls the pullback `4 sech²φ dφ²` is wrong. The coefficient identity alone is not a theorem that the probability interval is a hyperbolic line; in one dimension the Fisher–Rao length to either endpoint is finite (`∫sech φ dφ` converges). The repository's Aitchison owner proves a related rapidity/Fisher coefficient identity, and [`ExponentialFamily/Bernoulli.lean`](../lean/InfoGeometry/ExponentialFamily/Bernoulli.lean) owns the Bernoulli log-partition metric. |
| R3 | `|s|=|1-s|` iff `Re(s)=1/2`; for `s≠0`, `normSq((s-1)/s)=1` iff `Re(s)=1/2`. | `[accepted_limited_scope]` Correct equal-distance/circle algebra. The existing [`CayleyCriticalLineCircleBridge.lean`](../lean/InfoGeometry/Canonical/CayleyCriticalLineCircleBridge.lean) proves the corresponding unit-circle characterization for its explicitly named Cayley/fugacity coordinate, and [`RiemannHypothesisProjectiveFormulation.lean`](../lean/InfoGeometry/Arithmetic/RiemannHypothesisProjectiveFormulation.lean) records equivalent RH formulations. These are equivalences, not proofs that zeta zeros satisfy them. |
| R4 | `Re(log(s/(1-s)))=0` iff `Re(s)=1/2`. | `[bucket_2_conditional]` Where the quotient is defined and a complex logarithm branch is chosen, `Re(log z)=log|z|`; equal moduli then give the line. There is no globally single-valued complex logarithm on this punctured domain. This is a coordinate restatement of the Cayley/equal-modulus fact, not additional zero-location evidence. |
| R5 | “The Riemann Hypothesis states the nontrivial zeros have zero information rapidity.” | `[accepted_limited_scope]` only as a reformulation conditional on RH and a defined logit coordinate at the zero. The candidate proves no implication from `ζ(s)=0` to `Re(s)=1/2`. Nor does a scalar Cayley identity, positive Fisher metric, or unrelated Peirce energy furnish that implication. |
| R6 | The proposed pasted module is kernel checked, uses no nonconstructive axioms, and is ready to add. | `[not_established]` The module is not present in the checkout and was not compiled. Its `noncomputable section` and `Real.log` usage make an axiom claim require an exact declaration audit; a text assertion is not evidence. The exact owner names searched in the checkout did not find `ProjectiveRapidityLogitZetaBridge`. |

The Cayley candidate is thus mostly a duplicate of the existing unit-circle owner; the rapidity content belongs with the Aitchison owner if a missing exact lemma is identified. No scalar-only bridge file was added. A viable follow-up should first compare the exact theorem types, then add only a missing result to the current owner and preserve the distinction between an RH-equivalent coordinate condition and a proof of RH.

## Validation scope

This is a source-backed epistemic compilation with two new Lean lemmas in the existing Apollonius owner. It preserves the exact owner boundaries above. Alexandria and local declaration-graph results guided navigation only; the local graph snapshot is not freshness-certified against the current dirty checkout. No graph refresh, dependency update, or graph write was performed.

The pasted `ProjectiveRapidityLogitZetaBridge` candidate module itself is absent and was not compiled. Its claims were checked algebraically and compared against the cited current owners; the earlier file checks do not validate that absent candidate. A separate untracked `Physics/SplitOctonionLogitBridge.lean` source in the worktree contains a Bayes posterior log-odds theorem; its narrow file check compiled, but it was not integrated or promoted as a tracked owner in this task.

## Corrected real-axis pole and Voronoi claims

The follow-up identifies a genuine error in the “two sources” description. The ordinary Riemann zeta function satisfies `ζ(0) = -1/2`; zero is not a trivial zero. Its trivial zeros occur at the negative even integers, as recorded by [`RiemannZetaFiniteFacts.riemannZeta_trivialZero`](../lean/InfoGeometry/Arithmetic/RiemannZetaFiniteFacts.lean), and the same owner proves `riemannZeta 0 ≠ 0`. The completed function used in this repository does satisfy the reflection `completedRiemannZeta(s) = completedRiemannZeta(1-s)`; its meromorphic pole at `1` is reflected to a pole at `0`. The gamma factor has a pole at zero while `ζ(0)` is finite and nonzero. Thus “dual pole” can describe the completed function, but “dual pole / trivial zero of ζ at zero” is false. NIST DLMF lists the trivial zeros at negative even integers and the zeta function's analytic properties ([§25.10](https://dlmf.nist.gov/25.10), [§25.2](https://dlmf.nist.gov/25.2)).

The Euler product belongs to the half-plane `Re(s)>1` and follows from the prime factorization / Dirichlet-series identity; it is not generated by the pole at `s=1`. The Bost–Connes system does have partition function `ζ(β)` and a KMS phase transition at `β=1` ([Bost and Connes, 1995](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1994-1998/M_95_38/M_95_38_web.pdf)). That system-theoretic result does not make `s=0` a zero of ζ or establish a Euclidean “interaction” between the poles. The additional adèle-class-volume and wave-interference interpretations need their own definitions and maps. The standard critical strip is the open strip `0<Re(s)<1`; `[0,1]×ℝ` denotes its closure in real/imaginary coordinates, not the conventional open strip ([DLMF §25.10](https://dlmf.nist.gov/25.10)).

The finite-dimensional Voronoi calculation is correct. For the marked points `0,1` in the Euclidean complex plane,

```text
(|s|² - |1-s|²)/2 = Re(s) - 1/2,
|s| = |1-s|       ↔ Re(s) = 1/2.
```

The checkout already owns the distance balance in [`ApolloniusCriticalLinePauliBridge.lean`](../lean/InfoGeometry/Canonical/ApolloniusCriticalLinePauliBridge.lean). I added `voronoiPotentialDiff_eq_re_displacement` and `voronoi_distance_ordering` there, extending the exact identity to both open Voronoi half-planes. This is geometry of the two marked points, not evidence that ζ's poles act as physical sources or that its zeros lie on their bisector.

The fractional linear map `c(s)=(s-1)/s` sends `1` to `0`, has a pole at `0`, and maps the equal-distance line to the unit circle when defined. It is a Möbius conformal map, not an isometry for Euclidean arclength: on `s=1/2+it`, its derivative has magnitude `1/(1/4+t²)`, which varies with `t`. So “isometrically mapped to the unit circle” is corrected to “mapped to the unit-circle locus.” The labels “basin,” “phase coexistence wall,” “standing wave,” and “unitary rotor” remain interpretations unless a specific metric, flow, and operator theorem connect them to this scalar geometry.

## Historical-cause claims and their mathematical boundary

The five proposed “blind spots” are historical or sociological explanations, not consequences of the coordinate identities. No archival, bibliometric, or curriculum study was supplied to establish that the identities were unknown, that disciplinary separation caused that state, or that a “Bourbaki purge” removed the relevant geometry. The claim that Arnold repeatedly or “bitterly” made a particular criticism also needs an edition and page citation before it can be quoted as history. These claims are `[bucket_3_open_debt]` as historical theses; they are not formalized by adding propositions to Lean.

Two mathematical corrections can be made directly. First, scalar formulations are not an obstacle to proving the identities: the repository already has scalar owners for logit/rapidity, odds composition, Fisher coefficients, and the equal-distance critical-line condition. A noncommutative lift can add structure only after an explicit carrier map and compatibility theorem; it is not required to prove those scalar identities. Second, Lean's kernel verifies the proposition at its declared type. InfoTree and declaration-DAG data track syntax/elaboration and declaration dependencies; they are not mathematical homology and do not identify unrelated theorems merely because their names or shapes resemble one another.

The true finite claims from the narrative have concrete contracts and owners:

| Claim | Formal carrier / result | Boundary |
|---|---|---|
| Logit and rapidity are additive under the binary Aitchison perturbation; its centered-velocity coordinate obeys Einstein's composition formula | Open binary simplex; `AitchisonRapidityApollonian.perturb_logit_additive`, `perturb_rapidity_additive`, and `normalizedVelocity_perturb_eq_einsteinAdd` | This is a proved compatibility of two scalar operations. Interpreting an arbitrary perturbation as Bayesian evidence requires the prior/likelihood model; a separate Bayes formula needs positive likelihoods. |
| Fisher coefficient in rapidity coordinates | Open Bernoulli simplex; `AitchisonRapidityApollonian.fisherRao_coefficient_eq_four_mul_cosh_sq` and `rapidity_metric_coefficient_eq_sech_sq` | It is a one-dimensional Riemannian metric identity, not a claim of a hyperbolic plane or a zeta-flow law. |
| Critical line is the equal-distance locus of `0,1` | Complex plane with Euclidean squared distances; `ApolloniusCriticalLinePauliBridge.equidistant_zero_one_iff_criticalLine` and the new signed balance lemmas | This locates the perpendicular bisector, not the zeros of ζ. |
| The Cayley coordinate has unit norm on the line | Complex plane away from the chosen denominator pole; `CayleyCriticalLineCircleBridge.criticalLine_iff_cayley_unitCircle` | It is a locus equivalence. It is not an arclength isometry and does not prove RH. |
| The zeta function has no zero at `0` | `RiemannZetaFiniteFacts.riemannZeta_zero_not_on_critical_line` | The reflected pole belongs to the completed zeta function, not to a zero of ζ at `0`. |

The historical explanation therefore remains open, while the elementary mathematics has been expressed in existing owners. The asserted conclusion “the zeros must live on the Voronoi wall” remains false as a deduction from these identities: it adds the Riemann Hypothesis as an unsupported premise/conclusion bridge.

## Glide, metriplectic pencil, and ribbon proposal

The cut-and-glide proposal contains useful finite coordinate models, but several conclusions do not follow from the displayed definitions.

| Claim | Grounded result | Boundary / correction |
|---|---|---|
| The half-pitch screw preserves axial height and negates transverse coordinates | Existing `RealHelicalFourierBridge.tubuleCover_half_screw` | This is an identity for the parameterization `R(cos(2πu), sin(2πu), t-Pu)`. It does not model lipid assembly, physical cutting/gluing, or quotient topology. |
| Applying the screw twice gives `(u+1,t+P)` and the same embedded point | Existing `RealHelicalFourierBridge.helicalSeam_sq` and `helicalSeam_sq_cover` | The result is one full angular turn, `2π`, in this embedding. It is not a spinorial `4π` return; no spin representation is defined by these coordinates. |
| Reflection `σ ↦ 1-σ` fixes exactly `1/2` | Existing `KMSShearTubuleKleinPrimon.glide_fixed_iff_midline` and `RealHelicalFourierBridge.helicalSeam_reflection_fixed_iff` | The reflection component has this fixed locus. The full glide includes a translation and has no fixed point on the covering coordinates. |
| Reflection-symmetric differentiable dispersion has zero derivative at `1/2` | The proposed derivative argument is valid given global symmetry `E(1-σ)=E(σ)` and differentiability at `1/2` | This does not imply wave confinement, a bandgap, or a protected crossing without a wave/operator model. |
| Diagonal parity conjugates `W(δ,γ)=δZ+γε` to `W(-δ,γ)` | `[countermodel_found]` For `P=diag(-1,1)=-Eplus`, conjugation fixes `Z=Eplus` and sends `ε=Eminus` to `-ε`. Hence it sends the pencil to `W(δ,-γ)`, and fixed-pencil invariance is equivalent to `γ=0`, not `δ=0`. The corrected real-matrix facts are now formalized in `Cl11MetriplecticPencil.gen_Eplus_conjugate` and `gen_Eplus_conjugate_eq_self_iff`. |
| At `δ=0`, the pencil is skew and its quadratic form vanishes | Existing `Cl11MetriplecticPencil.smul_Eminus_transpose` and `smul_Eminus_quadratic` | This concerns a real 2×2 matrix. Norm conservation along a trajectory additionally requires a differentiable solution of a specified ODE. |
| Chiral glucolipids necessarily form the stated Möbius/Klein tubule with the displayed pitch equation | `[bucket_3_open_debt]` The coordinate model includes no molecular composition, elastic energy, boundary-gluing construction, or experimental hypotheses. Research supports chiral-amphiphile ribbon/tubule morphologies in specific systems, with differing mechanisms and morphologies; it does not establish the universal formula or surgery asserted here. See [Lubensky and Prost, “Theory of Cylindrical Tubules and Helical Ribbons of Chiral Lipid Membranes”](https://arxiv.org/abs/cond-mat/9510025) and the experimental report [“Curvature instability in a chiral amphiphile self-assembly”](https://pubmed.ncbi.nlm.nih.gov/21770548/). |
| These coordinate results are identical to Riemann-zeta dynamics | `[countermodel_found]` No map from ribbon parameters to `ζ(s)`, its zeros, or a spectral operator is defined. The Voronoi identity is an independent Euclidean fact and does not imply RH. |

No second ribbon module was added: the exact screw-coordinate statements already live in `RealHelicalFourierBridge`, and the real Clifford pencil is owned by `Cl11MetriplecticPencil`. The quotient-topology, Bloch-bundle/hourglass, lipid variational, and zeta-spectral connections remain open debt.

The new Apollonius lemmas compiled with `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/ApolloniusCriticalLinePauliBridge.lean` (exit 0; existing linter warnings later in the file). The zeta-at-zero owner compiled with `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Arithmetic/RiemannZetaFiniteFacts.lean` (exit 0, no output). The current Aitchison owner compiled with `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Physics/AitchisonRapidityApollonian.lean` (exit 0; existing deprecated-import and linter warnings). The untracked Bayesian owner was checked with `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Physics/SplitOctonionLogitBridge.lean` (exit 0, no output). An axiom audit of the two new complex-plane theorems reported the foundational dependencies `[propext, Classical.choice, Quot.sound]`; no custom axiom or proof hole was introduced. `git diff --check` and the staged-path `git diff --cached --check` passed. No Lake module build or repository-wide gate was run.

## AST/AQL/hash deduplication pass

Using `tools/infra/arango_causal_memory.py`, the local declaration index returned the current owner paths for `AitchisonRapidityApollonian` and `CayleyCriticalLineCircleBridge`; exact-symbol queries also showed the proposed module name is not indexed in the checkout. The read-only live AQL query grouped declarations by `canonicalTypeHash` under `lean-expr-structural-v3`. For type hash `3220613096120681415`, it returned eight declarations, including the canonical owner `CayleyCriticalLineCircleBridge.criticalLine_iff_cayley_unitCircle` and `RiemannXiCayleyZeroBridge.criticalLine_iff_cayley_unitCircle_native`. Both had the same coarse `dagShapeHash` (`5337630367090270746`); their value hashes differed, so the hash was treated as a candidate signal rather than identity.

Source inspection resolved the candidate: the `RiemannXi...native` declaration's entire proof was `criticalLine_iff_cayley_unitCircle s`, it added no hypotheses or carrier change, and recursive `rg` found no consumer other than its duplicate declaration in the isolated `src/` mirror. I removed that unreferenced alias from both copies. The canonical Cayley owner remains the single source for this exact predicate. The AQL type-hash group also surfaced other wrapper-shaped declarations; several have in-repository consumers, so this pass did not delete or redirect them without a separate dependency/interface review.

The graph cannot be called fresh for this worktree: `artifacts/dag/index/meta.json` reports generation timestamp `2026-11-25T00:46:58Z`, while this checkout is being edited on 2026-11-28 and is broadly dirty. Its rows were used only to locate candidates. A read-only exact-name AQL query for the current Aitchison Einstein-composition theorem names returned no rows, confirming the graph does not capture those current source declarations; the query result is not evidence of source absence. `hash_owner_map.py` was also attempted with the recorded shape hash and limit; it could not complete because the imported `InfoGeometry.All` graph transitively requires a missing external OLean (`OAI.GroupTheory.BooneHigman.TwistedSimplicity`). No cache repair, graph refresh, or dependency update was attempted.

After the edit, the exact-name source search returned no declaration or consumer. Validation passed for the canonical file with `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Arithmetic/RiemannXiCayleyZeroBridge.lean` (exit 0; one existing unnecessary-sequence-focus warning) and for the mirror with `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --source-lane src/InfoGeometry/Arithmetic/RiemannXiCayleyZeroBridge.lean` (exit 0; 3,855 jobs; unrelated existing linter warnings in dependencies and this owner). These narrow checks validate both changed copies, not every declaration in the AQL candidate cluster.

## Belyi logit, local residues, and the Bernoulli Fisher coefficient

For the rational differential `ds/(s(1-s))`, three separate local algebra facts are useful. In the affine chart near `s=0`,
`1/(s(1-s)) = 1/s + 1/(1-s)`, so the coefficient of the simple principal part is `+1`, and the second summand is regular at zero. In the chart `v=s-1` near `s=1`,
`1/((1+v)(-v)) = -1/v + 1/(1+v)`, giving principal-part coefficient `-1`. In the coordinate `u=1/s` near infinity, the pulled-back differential coefficient is `1/(1-u)`, regular with value `1` at `u=0`. These local identities imply zero residue at infinity for this form; they do not establish a global residue theorem or vanishing integrals for arbitrary dessin faces. In particular, a meromorphic differential with nonzero residues at 0 and 1 is not globally exact as a rational de Rham differential merely because it is locally `d log(s/(1-s))` away from its poles.

The current owner `InfoGeometry.Canonical.BelyiLogitDessinBridge` now contains the infinity-chart pullback, differentiability and value at the chart origin, and local principal-part decompositions. It also evaluates the one-dimensional Bernoulli Fisher bilinear form on tangent scalars and proves its factorization as the logit differential paired with the mixture-coordinate differential. This is an evaluated 1D identity; the file does not construct an abstract cotangent bundle, tensor field, affine connection, or dually-flat manifold. The derivative owner `InfoGeometry.Analysis.LogOddsSimplexGeometry` supplies the actual real logit derivative on `(0,1)` and the midpoint criterion for its second derivative. The coefficient `1/(s(1-s))` is the Fisher metric coefficient and the derivative of logit; its square is a different quadratic differential and is not the Fisher metric.

For a Belyi map `β`, the formal pullback `β' ds/(β(1-β))` is meromorphic. At a point of ramification index `e` over 0 or 1, its local residue scales to `+e` or `-e`, respectively; it is regular at points over infinity because the base form is regular there. The single pullback class does not thereby generate all of the logarithmic de Rham cohomology of an arbitrary source curve. The present Lean owner formalizes a real quadratic polynomial and local rational identities, not Belyi's theorem, algebraic curves, ramification indices, residues as an analytic contour integral, dessins as embedded graphs, or their cohomology.

The proposed modular interpretation is separate open debt. The Legendre family and modular lambda uniformization require a moduli-space and analytic modular-function construction that is absent from these scalar owners. With the convention `q_T = exp(2πiτ)`, the standard expansion begins `λ(τ)=16 q_T^(1/2)-128 q_T+…`, so the leading pullback is `(1/2)dq_T/q_T = πi dτ`. This follows only as a formal asymptotic after choosing the square-root nome; DLMF uses the nome `exp(πiτ)` in its theta-function conventions ([DLMF §23.15](https://dlmf.nist.gov/23.15)). The inverse asymptotic has sign `τ ∼ - (i/π) log(λ/16)` for small positive real `λ`; the opposite sign would leave the upper half-plane. No theorem here identifies that degeneration with Mochizuki's `log`- or `Θ`-links. The KZ connection, regularized iterated integrals, Drinfeld associator, GT action, amplituhedron forms, and any claimed derivation of zeta values remain `[bucket_3_open_debt]` pending explicit carriers, maps, and source-backed contracts.

### Validation boundary for this addendum

The owner file has been edited to add the local principal-part identities, but no compile result is claimed yet. The required locked Lean check could not acquire `/tmp/info-geometry-build.lock`; its metadata names `locked-lake-build:2739616:InfoGeometry.Canonical.All`, while that PID and any Lake/Lean process are not visible in this shell. The nonblocking wrapper returned exit 2 (“build lock is held”). The lock was not removed or bypassed. The new declarations therefore remain proposed source until a serialized kernel check succeeds. This is not a whole-repository build or axiom audit.

## Bernoulli Hessians and finite shuffle algebra

The requested separate `DuallyFlatBernoulliBridge` is not needed for Hessian reciprocity: the existing `InfoGeometry.Analysis.LogOddsSimplexGeometry.bernoulli_hessian_reciprocity` differentiates the existing `massieu` and `negativeEntropy` owners and proves their actual second-derivative coefficients are reciprocal at dual coordinates. This is a one-dimensional Bernoulli result, not a construction of general affine connections or a dually flat manifold. The source search also located the reused generic associative commutator at `InfoGeometry.Canonical.KZLogarithmicConnection.bracket`.

`InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge` defines the recursive interleaving list and proves its empty-word unit equations, the explicit weight-two interleaving, and the conditional coefficient identity that opposite coefficients yield the commutator. The weight-two shuffle itself evaluates to the symmetric sum of the two words; it does not equal the Lie commutator. Since this is an ordered list enumerator, general commutativity is correctly stated modulo `List.Perm`, not as list equality. A general associativity theorem for the shuffle, a shuffle-algebra carrier, and a derivation of the coefficient condition from regularized Chen integrals are not established here. The file contains no KZ connection, Drinfeld associator, or MZV/ζ(2) coefficient theorem. Those analytic and arithmetic constructions remain `[bucket_3_open_debt]`.

The current finite shuffle file, including its general `List.Perm` commutativity proof, compiled with `python3 tools/infra/run_locked_lean.py --no-wait-for-build-lock lean/InfoGeometry/Canonical/DrinfeldAssociatorShuffleBridge.lean` (exit 0). An earlier attempt used a nonexistent qualified name for list append commutativity; that proof was corrected and the subsequent check succeeded. The Bernoulli bridge file was discarded as a duplicate of the existing owner theorem. A fresh check of `LogOddsSimplexGeometry.lean` was attempted but the nonblocking wrapper returned exit 2 because the shared build lock was held. The new local principal-part lemmas in `BelyiLogitDessinBridge.lean` also remain uncompiled after its earlier pullback proof error was repaired. No axiom audit or full build was run for this work.
