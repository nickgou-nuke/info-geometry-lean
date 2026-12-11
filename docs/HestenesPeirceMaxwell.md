# Hestenes–Peirce, real Hodge, dual continuity, and Gibbs Onsager transport

## Status and provenance

This is the source-grounded contract and acceptance record for eight new Lean
modules and their required changes to existing owners. The focused native
checks passed: eleven selected roots, 46 repository modules in the combined
import closures, and 352 owned declarations audited. All selected roots have
zero compiler warnings; their axiom dependencies are limited to `propext`,
`Classical.choice`, and `Quot.sound`.

This is scoped kernel acceptance. The root Lake package and the full legacy
trajectory owner were not rebuilt. The root publication boundary below
records the missing external inputs; publication is not certified by the
focused checks.

- Intake date: 2026-12-07, using the session's Europe/Sofia date.
- Repository audited: `nickgou-nuke/info-geometry-lean`.
- Source-audit base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Pinned Lean: `leanprover/lean4:v4.34.1`, from `lean-toolchain`.
- Pinned Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`,
  from the Mathlib entry in `lake-manifest.json`.
- [Preserved latest intake](HestenesPeirceMaxwellIntake.md):
  a transcription of the user-supplied proposal visible in the conversation,
  including its narrative, escaped formatting, equations, and closing question.
  This is not a claim of a byte-for-byte export of the chat transport.
- Earlier user instructions authorize implementation and upstream publication:
  “implement in codebase what is missing” and “publish on upstream”.
  The pasted proposal is evaluated as mathematical intake, including its
  unsupported or incorrect claims; it is not treated as source authority.

- Subsequent clarification: “optimal transport by gradient flow the exponential
  family loggenerating operator of the suprizal”. Its exact wording is appended
  to the intake. The added real transport branch distinguishes the matrix
  exponent, scalar log-partition, operator surprisal, and Onsager response.
- The user explicitly approved isolated validation after the shared Lean lock
  was occupied by another task. The exact question and answer are preserved in
  the intake. The approved execution uses separate task outputs and reads the
  unchanged dependency cache. Both final maintained runs passed, as recorded
  below.

The eight new owners preserve distinct carriers and assumptions. No equation
between a Clifford current, a Maxwell source, a Gibbs variation, and a Berry
curvature is established merely by using related names.

## Implemented owners

| Module | Actual carrier | Smallest added result |
| --- | --- | --- |
| [HestenesPeirceBridge](../lean/InfoGeometry/Canonical/HestenesPeirceBridge.lean) | Concrete real `HestenesCl14.Cl14` and its even-spinor subalgebra | Construct the normalized Peirce projector from the actual current pair and recover the existing Peirce generators. |
| [HestenesMaxwellRealHodge](../lean/InfoGeometry/Canonical/HestenesMaxwellRealHodge.lean) | Existing native bivector submodule `Bivector13 Q`; explicitly enlarged product of two such submodules | Compute the real half-map obstruction and construct complementary projectors on the doubled real carrier. |
| [ZornDualMaxwellContinuity](../lean/InfoGeometry/Canonical/ZornDualMaxwellContinuity.lean) | Existing `DifferentialCarrier (R := ℝ)`, `ZornVec3 ℝ`, and `MaxwellSource` | Derive both continuity laws and the exact obstruction to nonzero exchange under the unmodified dual equations. |
| [RealMatrixGibbsSurprisal](../lean/InfoGeometry/Thermo/RealMatrixGibbsSurprisal.lean) | Full real matrix algebra `Matrix n n ℝ` | Differentiate the actual CFC surprisal along self-adjoint exponent curves without a commutation assumption. |
| [RealMatrixGibbsMobility](../lean/InfoGeometry/Thermo/RealMatrixGibbsMobility.lean) | Real continuous-linear maps on the full real matrix algebra | Construct the normalized exponential differential, its commutator chain rule, and the actual normalized-density derivative. |
| [RealMatrixGibbsMobilityPositivity](../lean/InfoGeometry/Thermo/RealMatrixGibbsMobilityPositivity.lean) | Real Hilbert–Schmidt pairings of arbitrary full matrix insertions | Prove symmetry and nonnegativity by factoring the ordered exponential integrand into a matrix square. |
| [RealMatrixGibbsOnsager](../lean/InfoGeometry/Thermo/RealMatrixGibbsOnsager.lean) | A finite family of actual real matrix inner derivations | Construct a symmetric nonnegative Onsager map, its flux and divergence, trace cancellation, and the double-commutator heat direction. |
| [RealMatrixGibbsOnsagerEntropy](../lean/InfoGeometry/Thermo/RealMatrixGibbsOnsagerEntropy.lean) | Actual normalized Gibbs curves and the existing CFC entropy | Derive the entropy-production formula and interval monotonicity from the constructed density ODE, retaining trajectory hypotheses. |

All eight owners are integrated, exported through `InfoGeometry.All`, and
included in the successful focused checks. Two existing Duhamel/trajectory
owners also change through the generic-theorem extraction described below;
the existing Tomita import repair is recorded separately. Those changes do
not increase the count of eight new modules. The legacy forwarding change
has the narrower compatibility verification described below.

## Atomic claim ledger

Here `owner-backed` means that the named declaration and proof are present in
the inspected preexisting source; it does not claim a fresh build of every
such owner. `kernel-verified` means the new statement was elaborated and its
owned declaration passed the native axiom audit, with its named hypotheses
retained. In particular, a conditional trajectory theorem does not prove
existence of that trajectory. `open debt` and `interpretation-only` claims
are excluded from the new theorem conclusions.

| ID | Intake claim or proposed identification | Grounded status and correction |
| --- | --- | --- |
| A1 | The Hestenes current squares and anticommutator obey the stated Fierz relations. | `owner-backed` by `diracCurrent_sq`, `axialCurrent_sq`, and `diracCurrent_axialCurrent_anticomm`. |
| A2 | The half-sum and half-difference are square-zero and construct a Peirce spine. | `kernel-verified`; null identities hold without normalization, while the recovery and inverse statements retain `v ≠ 0`. |
| A3 | The Peirce grading exchanges the two null currents. | Corrected `kernel-verified`: conjugation by the grading negates each current; conjugation by the constructed unit of the Dirac current exchanges them. |
| H1 | The real maps `(id ± H)/2` project onto Hodge eigensectors when `H² = -id`. | Corrected `kernel-verified`: their idempotence defect is `-id/2`. Only the zero input satisfies the idempotence equation. |
| H2 | A real projector split can be constructed. | `kernel-verified` on the explicitly doubled carrier, with a constructed square-plus-identity map. Existing complexified projectors are separately `owner-backed`. |
| M1 | The four dual Maxwell equations imply vector and axial continuity. | `kernel-verified` on the existing finite algebraic differential carrier, with the equations and time/spatial commutation explicit as hypotheses. |
| M2 | Those same unmodified equations support nonzero right/left exchange. | Corrected `kernel-verified`: the exchange rate must be zero. A nonzero rate requires altered source dynamics or another identification. |
| G1 | Surprisal is the negative logarithm of the normalized Gibbs density. | `kernel-verified` definition using the actual `CFC.log` and the existing constructed density. |
| G2 | Its variation is a centered operator variation. | `kernel-verified` along self-adjoint curves: `S' = expectation A • 1 - A`, with zero instantaneous expectation. |
| T1 | Exponential response gives the noncommutative density/logarithm chain rule. | `kernel-verified`: the actual normalized Fréchet differential satisfies `M_K([L, log rho]) = [L, rho]`; the surprisal form has the opposite sign. |
| T2 | Finite commutator gradients define a positive transport response. | `kernel-verified`: the constructed `sum delta_L^* M_K delta_L` is symmetric and nonnegative. Scalar directions are in its kernel; strict positivity or a complete kernel classification is not asserted. |
| T3 | The chosen surprisal direction obeys continuity and produces entropy. | `kernel-verified`: `rho' = O_K(S)` implies the constructed finite-generator continuity equation and nonnegative actual entropy derivative. The density ODE is an explicit hypothesis; trajectory existence remains a separate obligation. |
| T4 | These identities already construct a Wasserstein metric and its gradient flow. | `open debt` for the new real branch: a compatible tangent metric or action-minimization construction, its kernel treatment, and a new trajectory-existence theorem are still needed. |
| T5 | Existing transport convergence and flow-existence owners provide further source precedents. | `owner-backed`: `SinkhornTotalSupport` constructs square Sinkhorn convergence and its unique supported KL projection; `GibbsBKMMetriplecticPicardExistence` constructs a distinct complex local flow. Their precise hypotheses and carriers remain explicit below. |
| X1 | The Clifford equation is equivalent to the supplied component system. | `open debt` for these modules: no spacetime Clifford derivative/component equivalence is constructed. |
| X2 | Maxwell fields and sources follow from an entropy/QGT action. | `open debt`: no constitutive map, spacetime action, or Euler–Lagrange derivation is supplied. |
| X3 | The algebraic grading or current conjugation is physical spatial parity. | `interpretation-only` until an action on spacetime, fields, and spinors is defined and checked. |

## 1. Native Hestenes–Peirce contract

### Source and carrier

[HestenesCurrentAlgebra](../lean/InfoGeometry/Canonical/HestenesCurrentAlgebra.lean)
defines, for `ψ : HestenesCl14.ClPlus14`, actual Clifford sandwiches

$$
J=\psi\gamma_0\widetilde\psi,\qquad
K=\psi\gamma_3\widetilde\psi,\qquad
v=s(\psi)^2+p(\psi)^2.
$$

The carrier is the repository's concrete real spacetime Clifford algebra,
with generators indexed by `Fin 4`. The source proves

$$
J^2=v1,\qquad K^2=-v1,\qquad JK+KJ=0,\qquad v\ge0.
$$

The source's internal faithful even-Pauli calculation does not change the
carrier of these current statements. The new owner imports this owner,
[PeirceSpine/Basic](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean),
and `Mathlib.Tactic.Module`.

### Constructed statements

Define `nullPlus` and `nullMinus` by

$$
n_+=\tfrac12(J+K),\qquad n_-=\tfrac12(J-K).
$$

The checked statements `nullPlus_sq`, `nullMinus_sq`, `null_anticomm`,
`null_comm`, and the sum/difference readouts give

$$
n_\pm^2=0,\quad
\{n_+,n_-\}=v1,\quad
[n_+,n_-]=KJ,\quad
n_++n_-=J,\quad n_+-n_-=K.
$$

No hypothesis `v ≠ 0` is used for these statements.

### Explicit vectors on the original Minkowski null cone

The bridge also imports
[HestenesCurrentGeometry](../lean/InfoGeometry/Canonical/HestenesCurrentGeometry.lean)
and the existing explicit `singularSpinor` from
[HestenesNativeDiracCurrent](../lean/InfoGeometry/Canonical/HestenesNativeDiracCurrent.lean).
For `q = 1 + sigmaEven 2`, their actual sandwich identities give

$$
J(\psi q)=\psi J(q)\widetilde\psi
=2(J(\psi)+K(\psi))=4n_+(\psi).
$$

Define vectors of the original `HestenesCl14.V14` by

$$
x_+(\psi)=\tfrac14\operatorname{currentCoordinates}(\psi q),\qquad
x_-(\psi)=\operatorname{currentCoordinates}(\psi)-x_+(\psi).
$$

The additional checked theorems identify their actual Clifford embeddings
and Minkowski quadratic forms:

$$
\iota(x_\pm)=n_\pm,\qquad Q_{14}(x_\pm)=0,\qquad
x_++x_-=\operatorname{currentCoordinates}(\psi).
$$

Their difference gives an explicit vector witness for the axial current.
Thus the square-zero result is connected to the native null cone through
constructed vector coordinates. This includes the cone apex; no nonzero-ray,
time-orientation, source/sink, or spacetime-flow claim is inferred.

### Normalized Peirce construction

Under the explicit hypothesis `v ≠ 0`, define

$$
P=v^{-1}n_+n_-,\qquad S=P-(1-P).
$$

The new owner constructs `currentProjector`, proves its idempotency and
complement formula, and specializes the actual Peirce operations:

$$
\begin{aligned}
1-P&=v^{-1}n_-n_+,&
P J(1-P)&=n_+,&
(1-P)JP&=n_-,\\
\operatorname{genPhi}(P,J,J)&=J,&
\operatorname{genJ}(P,J,J)&=K,&
\operatorname{genV}(P,J,J)&=v1,\\
\operatorname{genSig}(P,J,J)&=KJ,&
S&=v^{-1}KJ,& S^2&=1.
\end{aligned}
$$

Both raw Peirce inputs are the original Dirac current. No structure field
assumes a desired corner identity. The grading identities reuse the existing
`peirce_nf` normalizer and imply

$$
[S,J]=2K,\qquad [S,K]=2J,\qquad
S\,\operatorname{genV}(P,J,J)=KJ.
$$

Multiplication order is significant throughout. Scalar coefficients act by
real scalar multiplication; the Clifford multiplication is not commutative.

### Grading, exchange, and the central boundary

The two distinct actions are recorded explicitly:

$$
S n_+ S=-n_+,\qquad S n_- S=-n_-,
$$

$$
J^{-1}=v^{-1}J,\qquad
J n_+J^{-1}=n_-,\qquad J n_-J^{-1}=n_+.
$$

`diracCurrentUnit` constructs an actual `Units Cl14` witness and proves both
inverse equations. This is an algebraic exchange, with no claimed physical
spatial-parity interpretation.

`peirce_genV_comm_eq_zero` states

$$
[\operatorname{genV}(P,J,J),X]=0\quad\text{for every }X\in\mathrm{Cl}_{1,3}.
$$

This scalar inner derivation supplies no nontrivial spacetime evolution.
The normalization premise cannot be replaced by `ψ ≠ 0`:
[HestenesNativeDiracCurrent](../lean/InfoGeometry/Canonical/HestenesNativeDiracCurrent.lean)
already constructs a nonzero spinor with a nonzero square-zero current in
`exists_nonzero_spinor_with_nonzero_null_current`.

## 2. Real Hodge obstruction and doubled-projector contract

### Exact source assumptions

[HestenesBivectorCarrier](../lean/InfoGeometry/Canonical/HestenesBivectorCarrier.lean)
defines `Bivector13 Q` as the submodule spanned by six named products of
spacetime generators. The new owner specializes its coefficient ring to
`ℝ` and retains

`[AddCommGroup M] [Module ℝ M]`,
`Q : QuadraticForm ℝ M`,
`[HasVolumeElement ℝ M Q] [HasSpacetimeBasis Q]`.

The existing volume class includes `Omega * Omega = -1`; the spacetime
class supplies four orthogonal generators and the volume-product equation.
The new owner does not construct those classes for every quadratic form,
identify this interface with concrete `HestenesCl14.Q14`, or assert
six-dimensionality without the existing linear-independence premise.

The native map `H = hodgeBivector Q` acts by right Clifford multiplication
`F ↦ F * Omega`. Closure and `H.comp H = -LinearMap.id` are already proved
in the owner. Its `omega_comm_bivector` theorem also specifies the permitted
left/right interchange on this submodule.

### Correct real and doubled formulas

The existing
[HestenesMaxwellSelfDualField](../lean/InfoGeometry/Canonical/HestenesMaxwellSelfDualField.lean)
names `F + F * Omega` and `F - F * Omega` as self-dual/anti-self-dual
readouts and proves that Hodge rotation interchanges them with a sign.
Those names do not prove idempotency.

The new owner defines `hodgeHalfPlus` and `hodgeHalfMinus`, with labels
following that owner:

$$
R_\pm=\tfrac12(\mathrm{id}\pm H),\qquad
R_\pm(R_\pm F)-R_\pm F=-\tfrac12F.
$$

It identifies these values with half of the existing Faraday readouts.
It also states `R_\pm(R_\pm F)=R_\pm F ↔ F=0` and
`R_+ + R_- = id`. Swapping the labels to match the intake does not remove
the idempotence defect.

On the explicitly enlarged product `Bivector13 Q × Bivector13 Q`, construct

$$
\mathcal K(F,G)=(-HG,HF),\qquad \mathcal K^2=\mathrm{id}.
$$

The new owner instantiates
[LinearInvolutionProjectors](../lean/InfoGeometry/Algebra/LinearInvolutionProjectors.lean)
with this proved involution:

$$
\Pi_\pm=\tfrac12(\mathrm{id}\pm\mathcal K),\quad
\Pi_\pm^2=\Pi_\pm,\quad
\Pi_+\Pi_-=\Pi_-\Pi_+=0,\quad
\Pi_++\Pi_-=\mathrm{id},\quad
\Pi_+-\Pi_-=\mathcal K,\quad
\mathcal K\Pi_\pm=\pm\Pi_\pm.
$$

These are projectors on the product, not on the original real Faraday field.
No new complex scalar is inserted into the original Clifford algebra.
Correct complexified projectors already exist separately in
[HestenesBivectorSelfDuality](../lean/InfoGeometry/Canonical/HestenesBivectorSelfDuality.lean)
on `TensorProduct ℝ ℂ (Bivector13 Q)`. The new gap is the real half-map
obstruction and explicit product-real construction, not an absence of all
existing self-duality formalizations.

## 3. Dual Maxwell continuity and exchange contract

### Actual differential scope

The new owner imports
[ZornMaxwellSourceDifferentialBridge](../lean/InfoGeometry/Canonical/ZornMaxwellSourceDifferentialBridge.lean).
Its source chain includes
[ZornFiniteVectorCalculus](../lean/InfoGeometry/Canonical/ZornFiniteVectorCalculus.lean)
and
[ZornMaxwellSourceReadout](../lean/InfoGeometry/Canonical/ZornMaxwellSourceReadout.lean).

`DifferentialCarrier` supplies additive derivations of a coefficient ring,
their product rules, and commuting spatial derivatives. The existing source
carrier specializes to `ℝ`, and the new owner preserves that specialization.
The time/spatial commutation law is an explicit theorem hypothesis:

$$
D_i(D_t x)=D_t(D_i x).
$$

This is an algebraic differential interface on real coefficients. The new
module does not instantiate it with a smooth spacetime function algebra or
construct a Clifford-valued Dirac operator.

### External equations and exact consequences

For arbitrary real three-vectors `E,B` and existing external sources `V,A`,
the hypotheses are exactly

$$
\begin{aligned}
\operatorname{div}E&=\rho_V,&
\operatorname{curl}B-D_tE&=j_V,\\
\operatorname{div}B&=\rho_A,&
-\operatorname{curl}E-D_tB&=j_A.
\end{aligned}
$$

Let `C(S) = D_t S.rho + divergence D S.current`.
`conservation_of_gauss_ampere` drops the prior single-potential restriction;
`dualSource_conservation` applies that result to `(E,B)` and `(B,-E)`:

$$
C(V)=0,\qquad C(A)=0.
$$

`rightSource` and `leftSource` are componentwise real source coordinates

$$
R=\tfrac12(V+A),\qquad L=\tfrac12(V-A).
$$

They are not identified with Hodge eigenprojectors or fermionic Weyl currents.
Additivity justifies half-scaling of the derivative maps. The exact identities
and balance equivalence are

$$
C(R)=\tfrac12(C(V)+C(A)),\qquad
C(L)=\tfrac12(C(V)-C(A)),
$$

$$
\big(C(R)=q\ \land\ C(L)=-q\big)
\iff
\big(C(V)=0\ \land\ C(A)=2q\big).
$$

Consequently, under the same unmodified dual Maxwell hypotheses,
`chiralSource_conservation_of_dual_maxwell` gives `C(R)=C(L)=0` and
`exchange_eq_zero_of_dual_maxwell` gives `q=0`.
The new owner does not manufacture a mass term or identify `q` with a
pseudoscalar fermion bilinear or anomaly.

`axial_source_zero_of_single_potential` records the stronger boundary of
the existing global potential construction: its homogeneous equations force
both `A.rho = 0` and every `A.current i = 0`.

## 4. Real noncommuting Gibbs-surprisal contract

### Constructed density and logarithm

The new owner extends the namespace of
[RealMatrixGibbs](../lean/InfoGeometry/Thermo/RealMatrixGibbs.lean).
The carrier is `Matrix n n ℝ` with `[Fintype n] [DecidableEq n]`.
The logarithm/analytic curve statements additionally require `[Nonempty n]`
and self-adjoint exponents.

The existing definitions are

$$
Z(K)=\operatorname{Tr}e^K,\qquad
\rho(K)=Z(K)^{-1}e^K,\qquad
\psi(K)=\log Z(K),\qquad
\langle A\rangle_K=\operatorname{Tr}(\rho(K)A).
$$

The defined `surprisal K` is the actual `-CFC.log (density K)`.
The existing `log_density` theorem, valid for self-adjoint `K`, yields

$$
\mathcal S(K)=\psi(K)1-K.
$$

`entropy_eq_expectation_surprisal` relates the existing CFC entropy to
`expectation K (surprisal K)`. Here `K` is the exponent; if the separate
physical convention is `K=-βH`, the formula reads `S=βH+log Z • 1`.

### Derivative domain and normalization

The curve theorem assumes

`K : ℝ → Matrix n n ℝ`,
`hself : ∀ s, IsSelfAdjoint (K s)`, and
`hK : HasDerivAt K A t`.

The whole-curve self-adjointness keeps the function equality for the actual
CFC logarithm valid throughout the differentiation argument. The theorem
does not assert an ambient derivative of the totalized CFC logarithm at
arbitrary non-self-adjoint perturbations.

The existing `hasDerivAt_massieu_curve` follows from the real
noncommutative exponential derivative and cyclic trace, with no
`Commute (K t) A` premise. The new owner then gives

$$
\frac{d}{dt}\mathcal S(K(t))
=\langle A\rangle_{K(t)}1-A,\qquad
\left\langle\frac{d}{dt}\mathcal S(K(t))\right\rangle_{K(t)}=0.
$$

The second identity uses the constructed density's trace normalization.
It is the expectation of the operator derivative in the instantaneous state;
it does not assert that the entropy of an evolving state is constant.
The affine specialization `K+t • A` requires self-adjoint `K,A` and
retains noncommuting directions.

### QGT and curvature boundaries

The QGT convention must be stated when a later constitutive bridge is written.
[QuantumGeometry/Projective/QGT](../lean/InfoGeometry/QuantumGeometry/Projective/QGT.lean)
defines `berryCurvature = -2 * Im QGT`, and
[QuantumGeometry/TensorBridge](../lean/InfoGeometry/QuantumGeometry/TensorBridge.lean)
proves `Q = g - (i/2) Ω`. Its uncertainty bound therefore carries
`Ω²/4`. A bound written for `Im Q` uses a different normalization.
Positive-Hilbert Gram bounds cannot be transferred to an indefinite Krein
metric without another theorem.

[OperatorFrechetForms](../lean/InfoGeometry/Canonical/OperatorFrechetForms.lean)
already proves `frechetExtDeriv_logPartitionOneForm_eq_zero` on the domain
`tracedExponential H ∈ Complex.slitPlane`. Its symmetric Hessian is BKM
covariance and can be nonzero. A nonzero Berry curvature therefore needs a
distinct connection; it cannot be this exact expectation one-form's exterior
derivative on that domain.

## 5. Real commutator Onsager transport contract

### Response of the exponential family

The new branch continues the existing real Gibbs calculus on `Matrix n n ℝ`.
The matrix `K` is the exponent, `psi = log (trace (exp K))` is the scalar
log-partition, and `S = -CFC.log (density K)` is the operator surprisal.
The response is a constructed real continuous-linear map:

$$
M_K(A)=Z(K)^{-1}D\exp_K[A]
      =Z(K)^{-1}\int_0^1e^{(1-s)K}Ae^{sK}\,ds.
$$

`gibbsMobility_apply_integral`, `trace_gibbsMobility`, and
`gibbsMobility_one` give the ordered integral and normalization identities

$$
\operatorname{Tr}M_K(A)=\langle A\rangle_K,\qquad M_K(1)=\rho(K).
$$

`hasDerivAt_density_curve_centered` derives the derivative of the actual
normalized exponential from the derivative of the exponent curve, with the
instantaneous partition explicitly nonzero:

$$
\dot\rho=M_K(A-\langle A\rangle_K1),\qquad
\operatorname{Tr}\dot\rho=0.
$$

On a self-adjoint exponent curve,
`hasDerivAt_density_curve_of_surprisal` also gives
`rho' = -M_K(S')`. This relation between coordinate derivatives does not by
itself choose a dynamical equation. No `Commute K A` premise is introduced.

The lower commutator rule yields

$$
M_K([K,A])=[\rho(K),A].
$$

For self-adjoint `K` and nonzero dimension,
`gibbsMobility_log_density_commutator` and
`gibbsMobility_surprisal_commutator` use the actual CFC identity to give

$$
M_K([L,\log\rho(K)])=[L,\rho(K)],\qquad
M_K([L,S(K)])=-[L,\rho(K)].
$$

The inserted real matrix `L` is arbitrary. These are noncommutative statements
on the original full real matrix carrier.

### Nonnegative action and the finite Onsager map

The positivity owner proves, for self-adjoint `K`, symmetry of
`Tr(A* M_K(B))` for arbitrary real matrices `A,B`. In nonzero dimension it also
proves nonnegativity of `Tr(A* M_K(A))`. Here star is the native real matrix
transpose. The proof writes each ordered self-pairing as
`Tr(C* C)` with

$$
C=e^{(1-s)K/2}Ae^{sK/2}.
$$

The factorization does not require `A` to commute with `K` or to be symmetric.
The result is a nonnegative quadratic form; strict positivity and a complete
kernel theorem are not conclusions of this owner.

For any finite family of full real matrices `L_i`, define actual continuous
inner derivations `delta_i(A) = [L_i,A]`. The theorem
`trace_star_matrixCommutatorCLM` computes their Hilbert–Schmidt adjoints as
`delta_i^*(A) = [L_i^*,A]`. The constructed map is

$$
\mathcal O_{K,L}
 =\sum_i\delta_i^*\circ M_K\circ\delta_i.
$$

For self-adjoint `K` in nonzero dimension,
`trace_star_gibbsOnsager_eq_sum`, `trace_star_gibbsOnsager_symm`, and
`trace_star_gibbsOnsager_nonneg` prove

$$
\begin{aligned}
\mathcal A_{K,L}(U)
&:=\operatorname{Tr}(U^*\mathcal O_{K,L}U)\\
&=\sum_i\operatorname{Tr}\bigl((\delta_iU)^*M_K(\delta_iU)\bigr)\ge0,
\end{aligned}
$$

and symmetry of its bilinear form. `trace_gibbsOnsager` and
`gibbsOnsager_one` separately prove

$$
\operatorname{Tr}(\mathcal O_{K,L}U)=0,\qquad \mathcal O_{K,L}(1)=0.
$$

The frame may be degenerate or empty. The new owner does not assume or prove
that the scalar direction is the whole kernel, so this quadratic form has
not yet been promoted to a norm on every density tangent space.

### Continuity, heat sign, and conditional entropy production

The finite divergence reuses
[InnerDivergenceCharge](../lean/InfoGeometry/OperatorAlgebra/InnerDivergenceCharge.lean)
with the negative-adjoint convention. The actual constitutive flux and
divergence are

$$
W_i(K,U)=M_K(\delta_iU),\qquad
\operatorname{div}_L W=-\sum_i\delta_i^*W_i.
$$

`gibbsOnsager_add_divergence_flux` proves

$$
\mathcal O_{K,L}U+\operatorname{div}_L W(K,U)=0.
$$

This is a finite inner-derivation continuity identity, with trace cancellation;
it has not been identified with the spacetime Maxwell divergence. Applying
it to an actual density curve satisfying `rho' = O_K(S)` gives the
trajectory continuity equation through `density_continuity_of_hasDerivAt`.

The CFC chain rule fixes the heat sign in `gibbsOnsager_surprisal_heat`:

$$
\mathcal O_{K,L}S(K)
=-\sum_i[L_i^*,[L_i,\rho(K)]].
$$

For a self-adjoint frame, `gibbsOnsager_surprisal_isSelfAdjoint` proves that
this direction is self-adjoint. The frame matrices need not commute with the
density or with one another. Together with trace cancellation this is an
admissible infinitesimal self-adjoint trace-zero direction; preservation of
strict positivity along a newly constructed solution is a further obligation.

Write the existing scalar entropy as

$$
\mathscr H(K)=-\operatorname{Tr}(\rho(K)\log\rho(K))
             =\operatorname{Tr}(\rho(K)S(K)).
$$

The entropy owner assumes an actual self-adjoint exponent curve with its
actual derivative, and an actual derivative of its normalized density that
satisfies the constructed law

$$
\dot\rho=\mathcal O_{K,L}S(K).
$$

It then derives, rather than assumes, the entropy derivative:

$$
\frac{d}{dt}\mathscr H(K(t))
=\operatorname{Tr}\bigl(S(K(t))\mathcal O_{K(t),L}S(K(t))\bigr)
=\mathcal A_{K(t),L}(S(K(t)))\ge0.
$$

`hasDerivAt_entropy_gibbsOnsager` gives the exact derivative;
`deriv_entropy_gibbsOnsager_nonneg` and
`deriv_negEntropy_gibbsOnsager_nonpos` fix both signs.
`monotoneOn_entropy_gibbsOnsager` gives entropy monotonicity on a closed
interval when the exponent and density derivative hypotheses hold throughout
that interval. The force is the actual constructed self-adjoint surprisal.
These are conditional trajectory theorems; no entropy derivative,
dissipation inequality, or transport metric is installed as a structure field.

`entropy_constant_of_density_return` records a constraint on the proposed
breather: if such a curve returns to the same density at two endpoints, its
entropy is constant throughout the intervening interval. This follows from
the actual entropy definition and the derived monotonicity. It does not
assert that the density or field is stationary; that stronger conclusion
would require an appropriate kernel argument.

### Existing transport convergence and flow existence

The repository already contains substantive results beyond conditional
interfaces. Their exact carriers and conclusions must remain visible:

| Existing source owner | Source-backed result | Relation to this branch |
| --- | --- | --- |
| [SinkhornTotalSupport](../lean/InfoGeometry/Physics/SinkhornTotalSupport.lean), `exists_sinkhorn_KL_projection_of_totalSupport` | For a finite square nonnegative kernel with total support, constructs a doubly stochastic matrix with the same support, proves convergence of the actual unit-marginal Sinkhorn iterates to it, and proves the supported KL Pythagorean identity and unique minimum. No feasible coupling or limit is supplied as a hypothesis. | Genuine finite transport scaling and KL projection. No equality with the new real matrix Onsager law is asserted. |
| [GibbsBKMMetriplecticPicardExistence](../lean/InfoGeometry/Canonical/GibbsBKMMetriplecticPicardExistence.lean), `exists_gibbsMetriplectic_trajectory_with_second_law` | Constructs a local self-adjoint trajectory on complex finite operators, with relative-potential monotonicity and strict derivative decay away from its target under the stated assumptions. | Genuine local existence for a different field; it is not an existence proof for the new real commutator heat equation. |
| [SouriauMetriplecticAttentionLindblad](../lean/InfoGeometry/Canonical/SouriauMetriplecticAttentionLindblad.lean), `lindbladSol_hasDerivAt` and `lindbladSol_pure_dissipation_tendsto` | In a complete real normed algebra, an idempotent `P` commuting with `Omega` gives an explicit solution of `X' = [Omega,X] - gamma [P,[P,X]]`. Pure dissipation with `gamma > 0` converges to the component commuting with `P`. | A genuine explicit single-projector solution, inspected from source outside this focused validation. Its hypotheses do not establish positive, trace-one Gibbs trajectories for general generator families. |

The complex Picard theorem uses self-adjoint `H_eq`, `sigma`, and initial
`H0`, nonzero dimension, and `Commute sigma H_eq`. Its exponent equation is

$$
\dot H=-i[H_{\rm eq},H]-\mathcal K_{\rho_H}(\rho_H-\sigma).
$$

Its potential is `Re log (Tr exp H) - Re Tr (sigma * H)`. The induced density
flow contains two Kubo–Mori responses. It differs from both the new real
commutator equation and the separately stated conditional natural-gradient
exponent equation `H' = -i[H_eq,H] - (H-H_eq)`. A real response on observables,
an inverse metric on density tangents, and a transport metric are not
identified solely by sharing the BKM name.

The explicit projector solution is

$$
X(t)=e^{t\Omega}\bigl(X_0-(1-e^{-\gamma t})[P,[P,X_0]]\bigr)e^{-t\Omega}.
$$

On the full real matrix algebra, for a self-adjoint idempotent `P`,
`Omega = 0`, and `gamma = 1`, this vector field at `X = density K` agrees
with the single-generator formula for the new heat direction. The prior
generic theorem itself assumes no star, positivity, trace normalization,
or differentiable Gibbs exponent.

## Proof-dependency order

These are the actual dependency chains in the checked source. They are
separate branches; no cross-branch bridge is inferred from analogy. This is
proof dependence, not an identification with physical spacetime causality.

| Upstream owner or checked fact | Downstream checked conclusion |
| --- | --- |
| Native current square/anticommutator theorems | Null-current algebra |
| Actual sandwich composition, explicit singular spinor, and current coordinates | Native vector embeddings and `Q14 = 0` for both null currents |
| Null-current algebra and `v ≠ 0` | Constructed projector, inverse, corner recovery |
| Corner recovery and existing Peirce normalizer | Generator identifications, grading laws, central-inner-derivation boundary |
| Native current inverse and anticommutation | Actual exchange by Dirac-current conjugation |
| Actual bivector Hodge square-minus-identity law | Real half-map defect; square-plus-identity doubled map |
| Constructed doubled map and existing involution-projector API | Complementary projectors and eigenvalue laws on the product |
| Divergence–curl and time–divergence identities, supplied external equations | Both source continuities |
| Additive source-coordinate formulas | Exchange equivalence and zero-exchange obstruction under dual Maxwell |
| CFC log-density identity and actual Massieu derivative | Surprisal curve derivative |
| Trace normalization | Zero expectation of the centered surprisal derivative |
| Generic Banach-algebra exponential FTC and existing Duhamel differential | Normalized real response commutator chain |
| Actual partition/exponential derivatives and trace normalization | Centered density derivative and `rho' = -M_K(S')` |
| Ordered exponential square factorization and cyclic transpose trace | Nonnegative symmetric real mobility |
| Actual inner derivations, their computed adjoints, and mobility | Constructed Onsager map, nonnegative action, trace cancellation, and flux continuity |
| Actual CFC log-density commutator rule | Double-commutator heat direction with the surprisal sign |
| Actual Gibbs entropy calculus and the explicit density ODE | Entropy-production formula and interval monotonicity |

## Remaining constitutive and PDE obligations

1. **Construct the field domain.** Choose smooth spacetime fields and actual
   partial derivatives, establish regularity and mixed-partial hypotheses, and
   connect their component calculus to the native Clifford equation with all
   grade, metric, sign, and unit conventions explicit.
2. **Connect the concrete Clifford owners.** If the Hodge interface is used
   with the concrete `Cl14` current construction, instantiate or transport
   its volume/spacetime-generator data and prove compatibility. A common
   descriptive name is not that bridge.
3. **Choose and construct the constitutive map.** Specify a state family
   `x ↦ ρ(x)`, the relevant surprisal or scalar entropy, an information
   metric where needed to raise indices, and a connection whose curvature
   supplies the proposed magnetic component. Prove the maps into actual
   Faraday fields and sources.
4. **Derive the field equations.** Define the action or other dynamical
   principle and its admissible variations, then prove the intended equations.
   The present Maxwell equations remain hypotheses; the Gibbs derivative
   alone selects no field action or source law.
5. **Resolve magnetic sources and mixing.** A single global potential has
   the homogeneous-source obstruction above. Nonzero magnetic sources need
   an appropriate extended field construction. Fermionic axial
   nonconservation needs a separate coupling law and an identification with
   any Maxwell source; it cannot be added to the same unmodified continuity
   equations with a nonzero exchange rate.
6. **Define physical symmetry actions.** To call an operation physical
   spatial parity or chirality, supply its action on spacetime, spinors,
   fields, and sources, and prove covariance. The Peirce grading and the
   algebraic exchange already have distinct, exact actions.
7. **Construct the real transport metric.** Solve the continuity-potential
   problem on an appropriate tangent space or quotient, control the Onsager
   kernel, and construct a compatible action minimum or distance. A
   nonnegative response with `1` in its kernel is not yet a nondegenerate
   metric or an optimal-transport minimizer.
8. **Construct solutions of the new real law.** Establish existence in the
   faithful-density domain, regularity of an exponent representation, and
   any desired global or convergence result for the chosen generator family.
   The current real entropy theorem is conditional on actual curve
   derivatives. The existing complex local Picard theorem concerns its own
   distinct field and cannot be silently transferred between carriers.
9. **State each dynamical conclusion at its proved scope.** The real branch
   adds a constitutive finite flux and conditional entropy production. It
   does not derive Maxwell equations, couple the Clifford currents to that
   flux, or establish a breathing/radial-renormalization PDE. Those require
   further definitions and compatibility theorems.

## Search coverage and independent review

Workers inspected definitions, imports, hypotheses, theorem bodies, and
nearby consumers at the audit base. Searches covered all restored `lean/`
sources for the exact current, Peirce, dual-continuity, Hodge, projector,
real-Gibbs, surprisal-derivative, Duhamel, commutator, BKM, Sinkhorn, JKO,
and finite/quantum-transport vocabularies, followed by carrier-aware inspection
of alternate owners. The transport audit read the actual total-support
Sinkhorn theorem and the complex Picard existence theorem; it does not
classify all transport-named files as assumed interfaces.

The current search found existing native vector/current geometry, an explicit
singular-current counterexample, and matrix/Fock CAR bridges; none supplied
the chosen native current projector. The Hodge search found existing correct
complexified projectors as well as native real rotation laws. The continuity
search found potential-derived homogeneous/source laws but no normalized
right/left exchange obstruction in this source carrier. The Gibbs search
found scalar, diagonal, spectral, and algebraic-generator surprisal owners
whose contracts differ from the actual full-real-matrix CFC curve derivative.
This is a declared vocabulary-and-owner audit, not a proof of semantic
absence of every possible equivalent encoding.

Source and mathematical reviews were assigned separately: the Maxwell worker
reviewed the Hestenes–Peirce candidate; the algebra worker reviewed the Gibbs
candidate; the Gibbs worker reviewed the real Hodge candidate. Reviews found
no outstanding mathematical blocker in the stated contracts. This review
record does not replace elaboration or axiom inspection.

The real mobility and lower extraction received independent source review for
carrier preservation, exact typeclass assumptions, CFC domain restrictions,
normalization, and commutator signs. The positivity proof was checked against
its full-matrix Gram factorization. The Onsager and entropy contracts retain
actual trajectory hypotheses and distinguish nonnegative action from a
constructed metric. The final independent transport review found no
outstanding issue in these contracts and checked all thirteen recorded
transport-source hashes against the integrated files. Compilation and native
axiom results are recorded below.

## Required owner changes and focused CI

### Generic commutator theorem extraction

The existing generic theorem `integral_exp_smul_commutator_eq` assumes only a
real Banach algebra. Its FTC proof is moved from
[BKMMetriplecticTrajectorySecondLaw](../lean/InfoGeometry/Canonical/BKMMetriplecticTrajectorySecondLaw.lean)
to the existing
[NoncommutativeDuhamelDerivative](../lean/InfoGeometry/OperatorAlgebra/NoncommutativeDuhamelDerivative.lean)
owner, which already supplies the required imports and assumptions. The old
qualified declaration is preserved by a forwarding body because the existing
Gap C audit names it. The new lower theorem
`exponentialDerivative_apply_commutator` combines that proof with the owned
Duhamel differential and the native substitution `s -> 1-s`.

At source audit, the real-surprisal closure contains eight local modules;
the lower Duhamel closure contains three, all already among those eight.
The legacy trajectory closure contains 321, of which 315 are additional to
the real-surprisal closure. The extraction keeps those legacy dependencies
out of the new real mobility import chain. The legacy forwarding owner still
requires its own explicit validation; compiling the new real targets does
not certify the whole legacy source file.

### Existing Tomita import repair

`FiniteHestenesTomitaBridge` used a transitive import of
`HestenesCircularCARTransport`, although its definitions and proofs need only
`HestenesKreinMatrixBridge` and the existing `FiniteSpinAlgebra` import.
The changed import retains those direct owners and their declarations.
Source review of `FiniteHestenesModularOperator` and
`HestenesHermitianMatrixBridge` found no use of removed transitive symbols.
The umbrella modules independently import the circular CAR owner.

This removes an unrelated synthesis chain from the selected proof closure;
it changes no mathematical definition or hypothesis. Native compilation of
the modified owner and both substantive consumers remains part of acceptance.
The focused workflow
[hestenes-peirce-maxwell.yml](../.github/workflows/hestenes-peirce-maxwell.yml)
selects eleven roots: all eight new owners, the changed lower Duhamel owner,
the modified Tomita owner, and its finite modular consumer. The existing
Hermitian matrix consumer is also compiled as a dependency. The maintained
checker recompiles the selected source closure and inspects every declaration
owned by the selected modules, including generated and private declarations.
The workflow separately requires zero compiler warnings in all eleven roots.
It fetches the exact source commit and unchanged Mathlib pin, verifies the
Lean distribution checksum, and never restores repository compilation outputs.

The local checks use two disjoint root selections: the five Clifford/Maxwell
roots and the six Duhamel/Gibbs roots. Together these select the same eleven
roots as CI. A separate native compatibility check imports the lower owner,
elaborates the exact legacy qualified forwarding declaration and its original
statement, and checks both its same-namespace rewrite and the qualified name
used by the existing Gap C audit. That compatibility check does not rebuild
the 321-module legacy owner closure. Neither the focused workflow nor the
compatibility slice certifies the root Lake package or `InfoGeometry.All`.

## Relation to existing mathematics and physics

These are connections to existing structures, not evidence for a new physical
field equation. The following primary sources fix the relevant interpretations:

| Primary source | Relevant connection and boundary |
| --- | --- |
| [Hestenes, *Spacetime Physics with Geometric Algebra* (2003)](https://davidhestenes.net/geocalc/pdf/SpacetimePhysics.pdf), equations 160–163 and 220 | Real Clifford current identities and the electric/magnetic source formulation of Maxwell. The new Peirce projector is derived from the current algebra; a magnetic source is not thereby identified with a fermionic axial bilinear. |
| [Adler, *Axial-Vector Vertex in Spinor Electrodynamics* (1969)](https://journals.aps.org/pr/abstract/10.1103/PhysRev.177.2426) | The original anomaly result shows that fermionic axial conservation can fail even in a massless quantum theory. This is separate matter-current dynamics, not a consequence of the present dual-Maxwell conservation theorem. |
| [Crooks, *Measuring Thermodynamic Length* (2007)](https://threeplusone.com/pubs/Crooks2007c.pdf), equations 1–6 | Gibbs normalization, centered statistics, covariance, and Fisher information provide the classical statistical analogue of the surprisal derivative. The new noncommuting matrix identity is justified by Lean's matrix calculus, without assuming `dρ = ρ d(log ρ)` or identifying it with the symmetric logarithmic derivative. |
| [Ozawa and Goldman, *Extracting the Quantum Metric Tensor through Periodic Driving* (2018)](https://arxiv.org/abs/1803.05818), equation 1 | The parameter-space Gram tensor uses `Im Q = -Ω/2`. This fixes a normalization; it does not identify Berry curvature with a spacetime electromagnetic field. |

The transport comparison is with Carlen–Maas,
[*Gradient Flow and Entropy Inequalities for Quantum Markov Semigroups with
Detailed Balance*](https://www.janmaas.org/wp-content/uploads/2016/09/2016-Carlen-Maas.pdf).
This is a mathematical correspondence, not a Lean import of their results.

| Primary-source location | Precise correspondence and remaining gap |
| --- | --- |
| Lemma 5.5 and Remark 5.6, equation (5.7) | At zero modular frequency, their logarithmic-mean response takes `[L, log rho]` to `[L, rho]`. The new real Gibbs theorem proves the corresponding commutator identity through normalized Duhamel calculus. No nonzero-frequency or arbitrary reference-state extension is claimed. |
| Theorem 7.3 and Definition 7.4 | Their continuity-potential solution supports a weighted tangent metric. Our constructed response, action, and continuity identity do not yet provide that potential-solving theorem or metric. |
| Theorem 7.6 | A quantum Markov semigroup satisfying their detailed-balance assumptions becomes relative-entropy gradient flow in that metric. The new real modules prove conditional entropy production; they do not supply a detailed-balance semigroup or full metric-gradient-flow theorem. |

For symmetric generators, the algebraic expansion

$$
-[L,[L,\rho]]=2L\rho L-L^2\rho-\rho L^2
$$

matches the usual complex Lindblad dissipator with jump operator
`sqrt(2) L`; see [Lindblad (1976)](https://link.springer.com/article/10.1007/BF01608499),
Theorem 2. This correspondence does not add a complex completely positive
semigroup theorem to the present real Lean carrier.

As an analytic illustration, a simultaneously diagonal generator family
gives `rho_ab(t) = exp(-t * sum_i (ell_ia - ell_ib)^2) * rho_ab(0)`.
This formula is not a new Lean theorem in this change. Its spectral decay
connects to diffusion filtering and multiscale coarse graining, as developed
in [Coifman–Maggioni, *Diffusion Wavelets* (2006)](https://www.math.ucdavis.edu/~saito/data/diffgeomharm/ACHA-Special/diffusionwavelets.pdf).
The correspondence does not identify matrix diffusion scales with spacetime
lightcones or construct the proposed radial renormalization dynamics.

## Root publication boundary

The maintained root publication gate has not been run in this environment.
A static traversal of leading import headers from `InfoGeometry.All` reaches
22,109 locally available source owners: 22,101 at the base commit plus the
eight new owners. It excludes build caches, comments, and import-shaped text
after non-header commands such as existing `#exit` commands. Missing external
sources are recorded as boundaries; their unknown transitive imports are not
included in that count.

Two required source boundaries prevent reproducing that root build with the
recorded inputs:

- The eight imported `Coxeter.*` modules use the recorded gitlink
  `857527a5ee35ddb64127654b821aabd99d2c178d`. The declared repository's
  [exact-revision request](https://api.github.com/repos/mlyean/lean-coxeter/contents/Coxeter/Basic.lean?ref=857527a5ee35ddb64127654b821aabd99d2c178d)
  returned `404: No commit found for the ref` on 2026-12-07. The root
  [import-surface record](SYMMETRY_GROUP_IMPORT_SURFACE.txt) and
  [symmetry inventory](SYMMETRY_GROUP_INVENTORY.md) independently record this
  same pin. No different revision has been selected.
- The 23 distinct imported `OAI.*` boundary modules require the absent
  `external_refs/openai-math/lean` tree. No corresponding root gitlink,
  manifest pin, or source revision was found in the inspected configuration
  and provenance. HomotopyHypothesis's separately documented vendored OpenAI
  revision does not identify this missing root checkout's revision.

Neither required source tree was found in the three known local checkouts.
These are bounded source-availability observations, not claims that a commit
or repository is permanently unavailable. Dependency pins and publication
hooks remain unchanged. The focused checks below do not certify
`InfoGeometry.All`, and authorization to use isolated validation outputs does
not itself waive the root publication gate.

## Validation and publication record

All results in this section were observed on 2026-12-07 against the unchanged
Lean and Mathlib pins above. The source-audit base is
`e2aa23c786c63c8992e8936346ed5f7782e4e164`; each native report also records the
SHA-256 of every source in its closure. The acceptance aggregation checked
those hashes, the verification-helper hashes, compiled artifact hashes, and
the exact correspondence with the eleven CI roots before accepting results.

| Check | Recorded result and coverage |
| --- | --- |
| Clifford/Maxwell native run | Passed: five selected roots, 34 repository modules in the import closure, 208 owned declarations audited. |
| Duhamel/Gibbs native run | Passed: six selected roots, thirteen repository modules in the import closure, 144 owned declarations audited. |
| Combined selected surface | Eleven distinct roots; 46 distinct repository modules in the union; 352 owned declarations. |
| Selected-root warnings | Zero in all eleven selected roots. Some unchanged imported owners retain preexisting warnings; this is not a claim that the entire closure is warning-free. |
| Native owned-declaration axiom inspection | Passed for public, private, and generated owned declarations; only `propext`, `Classical.choice`, and `Quot.sound`. |
| Legacy FTC compatibility | Passed: the original qualified forwarding declaration, its unchanged statement, same-namespace rewrite, and qualified audit reference elaborate. The statement bytes match the base; the full 321-module legacy owner was not rebuilt. |
| Strict staged proof gate | Passed over all twelve changed Lean files. |
| Strict OpenGauss source screen | Passed over all twelve changed Lean files; zero violations. |
| Semantic-content gate | Passed over all twelve changed Lean files; zero findings. |
| Diff and source headers | `git diff --check HEAD` passed; required Lean copyright headers are present. |
| Workflow syntax | YAML parsed; four shell blocks passed `bash -n`; three embedded Python blocks parsed; eleven unique roots. This is not a GitHub Actions execution result. |
| Mathlib transitive source pins | All eight prepared transitive source checkouts match the pinned Mathlib manifest. |
| Root Lake / `InfoGeometry.All` | Not run; required Coxeter and OAI source inputs remain unresolved as documented above. |
| Publication | Requires the applicable root gate or an explicit user exception. The isolated-validation approval alone does not grant that exception. |

### Native declaration counts

These are owned declarations, including generated/private declarations;
they are not a count of public theorems alone.

| Selected owner | Audited declarations |
| --- | ---: |
| `InfoGeometry.Canonical.HestenesPeirceBridge` | 76 |
| `InfoGeometry.Canonical.ZornDualMaxwellContinuity` | 32 |
| `InfoGeometry.Canonical.HestenesMaxwellRealHodge` | 31 |
| `InfoGeometry.Canonical.FiniteHestenesTomitaBridge` | 29 |
| `InfoGeometry.Canonical.FiniteHestenesModularOperator` | 40 |
| `InfoGeometry.OperatorAlgebra.NoncommutativeDuhamelDerivative` | 40 |
| `InfoGeometry.Thermo.RealMatrixGibbsSurprisal` | 12 |
| `InfoGeometry.Thermo.RealMatrixGibbsMobility` | 26 |
| `InfoGeometry.Thermo.RealMatrixGibbsMobilityPositivity` | 10 |
| `InfoGeometry.Thermo.RealMatrixGibbsOnsager` | 44 |
| `InfoGeometry.Thermo.RealMatrixGibbsOnsagerEntropy` | 12 |

### Executed focused commands

The local task wrappers invoke the unchanged maintained
`tools/quality/check_clifford_dirac.py`. Under the user's explicit isolation
approval, their only runtime adjustment is the default lock path:
`/tmp/info-geometry-hestenes-peirce-20261207.lock` for the first run and
`/tmp/info-geometry-hestenes-gibbs-20261207.lock` for the second. They use
disjoint outputs and read the unchanged dependency cache. Compiler, source
fingerprint, process, and native axiom checks remain enabled.

```bash
python -u artifacts/hestenes-peirce/run_isolated_validation.py \
  --mathlib-root /home/agent/hestenes-mathlib-4341 \
  --lean /workspace/scratch/02ef46b52a97/toolchain/lean-4.34.1-linux/bin/lean \
  --output /workspace/scratch/5d9ea96ddde4/hestenes_repo/artifacts/hestenes-peirce/isolated-validation \
  --target InfoGeometry.Canonical.HestenesPeirceBridge \
  --target InfoGeometry.Canonical.ZornDualMaxwellContinuity \
  --target InfoGeometry.Canonical.HestenesMaxwellRealHodge \
  --target InfoGeometry.Canonical.FiniteHestenesTomitaBridge \
  --target InfoGeometry.Canonical.FiniteHestenesModularOperator \
  --incremental

python -u artifacts/hestenes-peirce/run_isolated_gibbs_validation.py \
  --mathlib-root /home/agent/hestenes-mathlib-4341 \
  --lean /workspace/scratch/02ef46b52a97/toolchain/lean-4.34.1-linux/bin/lean \
  --output /workspace/scratch/5d9ea96ddde4/hestenes_repo/artifacts/hestenes-peirce/gibbs-validation \
  --target InfoGeometry.OperatorAlgebra.NoncommutativeDuhamelDerivative \
  --target InfoGeometry.Thermo.RealMatrixGibbsSurprisal \
  --target InfoGeometry.Thermo.RealMatrixGibbsMobility \
  --target InfoGeometry.Thermo.RealMatrixGibbsMobilityPositivity \
  --target InfoGeometry.Thermo.RealMatrixGibbsOnsager \
  --target InfoGeometry.Thermo.RealMatrixGibbsOnsagerEntropy \
  --incremental
```

Incremental reuse requires matching source/dependency fingerprints and
compiled artifact hashes. Both final runs reran their native axiom audit;
neither used `--skip-audit`. Earlier failed or interrupted diagnostic runs
are not accepted evidence. The checked-in workflow uses fresh repository
outputs and the standard shared lock on its own runner.

### Local evidence digests

Paths below are relative to the task's `artifacts/hestenes-peirce` output
area. These execution artifacts are kept out of the source commit; the
workflow separately uploads its own reports, logs, and source snapshots.
A local check is not a CI or root-package certificate.

| Evidence | SHA-256 |
| --- | --- |
| `isolated-validation/report.json` | `90ea9c495b38c05e5ce070412e80deb2b3e5e744fe22d2bfe246096634c4ec37` |
| `gibbs-validation/report.json` | `1153bdd0a988eb511f647a246dc5dc1a10d709af8d590f9ecdb877f53adb83f2` |
| `legacy-compatibility/report.json` | `423b07c9d8e850a46e0498a3ed34395854f62de4efa4f41bb053d2827e8a8d2a` |
| `final-static-report.json` | `c5820c70f28d820fc38566bd7f1a7ab8ccdeae246e6ad0f37a8b336d7d7b42f1` |
| `acceptance.json` | `aa2edb56076545a4dcd78af4d9b2097ed69b487670e2cc4387ad190c5a6bc931` |

The legacy statement SHA-256 is
`b9424d4148732286cdbc39c98bd2e59e5ab3136363dad86de36e739de9393641`.
The full mathematical boundaries remain those in the claim ledger and the
remaining-obligations section; successful compilation does not strengthen
those statements beyond their declared carriers and hypotheses.
