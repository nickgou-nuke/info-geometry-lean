# Scattering, logarithmic residues, and the proposed fluid bridge

## Intake and disposition

This note compiles the proposed identification of resonances with logarithmic
monodromy on a doubled sphere, loop-braid transport, and Craik–Criminale
blowup. The vocabulary suggests useful search directions, but the proposed
identifications do not follow from the repository's current owners. The exact
finite or local statements below are retained; unsupported arrows are marked
as open debt.

The continuation of the stream adds Gamow vectors, a Schottky double, the
Hadamard product, and noncommutative Clifford cylinder fibers. These claims
are audited against their actual carriers below; the added vocabulary does
not change the status of the proposed composite bridge.

## Corrections to the proposed mathematics

### Logarithmic derivative of zeta

For `Re(s) > 1`, the Euler product gives

```text
-ζ'(s)/ζ(s) = Σ_{n≥1} Λ(n) n^(-s).
```

As a meromorphic differential, `-dζ/ζ = -(ζ'/ζ) ds`, a zero of order `m`
has residue `-m`, while the simple pole of `ζ` at `s = 1` has residue `+1`.
Thus the proposed signs were reversed. The contour integral is `2πi` times
the signed sum of residues; it is not unconditionally `2πi` at every zero
unless the zero is known to be simple and the form's sign is chosen
accordingly. See the [logarithmic derivative formula and residue convention](https://riemann.tamnd.com/learn/complex-analysis/).

The repository's `RiemannPoleZeroMonodromy` owner proves a finite algebraic
residue/order statement for a supplied local divisor packet. It does not
construct analytic zeta zeros, contour integrals, or a global scattering
surface. `SelbergGutzwillerZetaBridge` identifies the finite prime-power
amplitude with the corresponding von Mangoldt Dirichlet term; its “orbit” is
a data structure and does not prove that primes are geometric periodic orbits.

Stronger analytic owners already exist. Mathlib's
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and
`ActualRiemannZetaVonMangoldtBridge` identify the von Mangoldt Dirichlet series
with `-ζ'/ζ` only on `Re(s) > 1`. `ZetaEulerLaurentMonodromy` proves that
`ζ'/ζ` has residue `+m` at a zero of certified multiplicity `m` (and residue
`-1` at the simple pole of ζ), while `-ζ'/ζ` has the opposite signs. The
actual-zeta circle-period owner proves the corresponding local integral under
an explicit factorization. Reuse these results; they do not give a global
zero enumeration or a global Hadamard product.

The displayed infinite product is naturally a Hadamard product for completed
xi (up to normalization), not a stand-alone new identity about ζ. Recovering
ζ requires the completion factors and their gamma contribution. For a
genus-one factor `(1 - s/ρ) exp(s/ρ)`, logarithmic differentiation contributes
`1/(s-ρ) + 1/ρ`; the stream omits the `1/ρ` terms, and termwise differentiation
also requires the canonical convergence/order argument. The repo has a finite
two-root factor calculation and the finite genus-one factor theorem
`hadamard_genusOne_factor_log_deriv` in
`Analysis/HadamardFactorLogDerivBridge`, plus a supplied finite xi-product
statement in `Arithmetic/ExplicitFormula`; none establishes the infinite
product identity. `Analysis/ScatteringLogarithmicArchetypesAudit.lean` records
the axiom dependencies of the new finite theorem and the inverse obstruction.

### Modular-surface scattering

The modular surface's Eisenstein scattering coefficient is conventionally
written, up to normalization, as

```text
φ(s) = √π Γ(s - 1/2) / Γ(s) · ζ(2s - 1) / ζ(2s).
```

This is a meromorphic continuation statement for the Eisenstein scattering
coefficient. Its poles require accounting for the gamma factors, numerator,
denominator, multiplicities, and cancellations. It does not say without
qualification that every zeta zero is a pole of one fixed scattering
operator. Nor does it identify the physical and continued resolvent sheets
with two copies of `CP¹` glued along `R⁺`. A Schottky double is defined for a
bordered Riemann surface with its boundary reflection; it is not a generic
name for a resolvent's analytic continuation surface. See
[Borthwick's modular-surface spectral theory notes](https://math.dartmouth.edu/~specgeom/Borthwick_slides.pdf)
and the [Lax–Phillips automorphic scattering reference](https://books.google.com/books?id=yaSdw4PxPsUC).

Gamow vectors do have rigorous formulations using rigged Hilbert spaces and
resonance poles of analytically continued resolvents or scattering matrices.
That does not make a rigged Hilbert space “merely” a Schottky double, nor does
it make a resonance pole a logarithmic pole at spatial infinity. With the
outgoing-wave convention `exp(i k r)`, `Im(k) < 0` gives growth; writing
`k = k_r - i k_i` with `k_i > 0` gives the same factor `exp(k_i r)`. Spectral
parameter continuation does not compactify the radial coordinate or turn that
growth into a divisor residue. See [Mathematical Models for Unstable Quantum
Systems and Gamow States](https://pmc.ncbi.nlm.nih.gov/articles/PMC9222900/).

The qualified statement that nontrivial zeta zeros occur in the resonance
data of automorphic scattering has a genuine literature basis. This is a
scattering-theoretic reformulation, not a proof of the Riemann Hypothesis and
not evidence that a self-adjoint Hilbert–Pólya approach is impossible. The
historical claim that the community “repressed” or ignored resonances is not
supported here and should be removed absent historical sources.

### Logarithmic forms and flatness

An expression `A = Σ tᵢ d log(fᵢ)` is not automatically a flat connection.
Flatness requires `dA + A ∧ A = 0`; for the KZ connection this follows from
the infinitesimal braid relations on the coefficients together with the
configuration-space differential-form relations. See
[Kohno's account of KZ flatness](https://www.ms.u-tokyo.ac.jp/~kohno/papers/kohno_config.pdf).
Likewise, a logarithmic derivative of a scalar meromorphic function is a
closed one-form away from its divisor, but it does not by itself supply a
noncommutative KZ connection or a braid-group representation.

### Loop braids, functional equation, and Euler flow

The loop braid group acts on configurations of unlinked circles under a
specified motion-group construction. The proposed text gives no configuration
space, bundle, connection, or representation identifying its generators with
the modular scattering operator. The displayed mixed relations alone do not
construct that representation.

The group is indeed the motion group of unlinked, unknotted circles in
three-space and is related to welded braids, but its standard presentation
uses loop-exchange and loop-passage generators with its own mixed relations.
Calling one generator the Krein fundamental symmetry `J = 2P_L - 1` does not
identify them: the group action, representation space, and intertwiner must
be defined. See [A journey through loop braid groups](https://doi.org/10.1016/J.EXMATH.2016.12.003).

The zeta functional equation relates values at `s` and `1-s`; it does not
construct Tomita's modular conjugation `J`, a Keldysh doubling, or a theorem
placing all zeros on `Re(s)=1/2`. Those are additional maps and implications.

The Euler Riccati equation and the wave-pressure correction are also not
shown to be a flat logarithmic connection. The existing pressure owner treats
the quadratic potential and a rank-one Hessian/trace identity. It contains no
map to a punctured sphere, a configuration space `M_{0,n}`, or a divisor
collision. Consequently “Euler blowup is puncture collision” is an analogy,
not a theorem in the current development.

The Craik–Criminale pressure correction is quadratic in the linear phase and
has constant rank-one Hessian. It is not a logarithmic potential. Its existing
rank-one trace theorem is a finite-dimensional operator calculation; no point
configuration or Deligne–Mumford degeneration is part of its carrier.

## Additional owner search: spectral, fluid, and coefficient fibers

| Archetype | Existing source | Exact boundary |
|---|---|---|
| Actual zeta logarithmic derivative | `Arithmetic/ActualRiemannZetaVonMangoldtBridge.lean`; Mathlib `NumberTheory/LSeries/Dirichlet` | Convergent Dirichlet-series identity on `Re(s)>1` |
| Zeta divisor and local residues | `Arithmetic/ZetaEulerLaurentMonodromy.lean`; `Canonical/ActualRiemannZetaLogDerivativeCirclePeriodBridge.lean` | Actual zeta simple-pole normalization; zero-residue theorem has simple-zero hypotheses; circle periods require local factorization |
| Hadamard factor differentiation | `Analysis/HadamardFactorLogDerivBridge.lean`; `Arithmetic/ExplicitFormula.lean` | Finite genus-one factor identity includes `1/ρ`; infinite xi-product appears as supplied equality data |
| Fluid pressure trace | `Analysis/RankOneTrace.lean`, `pressure_hessian_trace_eq_neg_two_trace_comp_rankOne` | Finite-dimensional real inner-product space and scalar coefficient identity; no PDE blowup |
| Zeta divisor sheet bookkeeping | `Arithmetic/MeromorphicLogLocalSystem.lean` | Integer winding/divisor data; not an analytic cover of a zeta resolvent |
| Two-sheet loxodromic/scattering archetype | `Canonical/BipolarScatteringVortexPristineChain.lean` and imported bipolar owners | Explicit finite matrix, phase, and marked-node identities; no RH or automatic vortex assignment |
| Clifford tower and binary cylinders | `Clifford/Cl11JordanWignerCARBridge.lean`, `Canonical/CantorWordCliffordTowerBridge.lean`, and `OperatorAlgebra/CantorBernoulliCylinder*` | Matrix/tower and cylinder algebra statements; integral equivalence depends on the quadratic-form convention |

Targeted searches in the arithmetic, analysis, canonical, Clifford, and
operator-algebra lanes found no owner defining a Gamow rigged-Hilbert carrier,
a Schottky double of a scattering surface, an `LB_n` representation on zeta
data, or a map from Euler shear trajectories to `M̄_{0,n}`. This is a bounded
source search, not a semantic review of every repository file or external
reference.

## Further correction: the proposed five-step causal chain

The later five-archetype diagram does not form a causal chain. Its valid pieces
belong to separate carriers:

* For the displayed `2 × 2` shear matrices, the square identity
  `L(σ, θ)^2 = (σ² - θ²) k² I` is an elementary matrix identity. Nilpotency is
  equivalent to `σ² = θ²` only with hypotheses excluding zero divisors and
  degenerate `k`; over a commutative ring, a zero product does not imply a
  zero factor. Even over `ℝ`, this algebraic discriminant does not identify
  the zeta critical line without a separately defined parameter map.
* The square-zero rank-one shear and its symmetric/skew decomposition are
  legitimate operator identities already owned by the rank-one analysis
  lane. The special diagonal saddle's cross term can vanish for its chosen
  entries; the general Craik–Criminale Riccati identity instead retains both
  ordered terms `DN + ND` and cancels them against the actual derivative of
  `N`. Neither calculation implies a zeta resonance theorem.
* The 2D incompressible Euler vorticity is a scalar satisfying a transport
  equation; the 3D vorticity is a vector and has the stretching term
  `Sω`. The phrase “vortex stretching vanishes in 2D” is shorthand for the
  dimension-specific vorticity equation, not a generic matrix equation
  `Sω = 0`. Smooth 2D incompressible Euler data have global smooth evolution
  in the standard settings; this does not formalize or explain a 3D blowup.
* For a root system, `ρ` is half the sum of its positive roots. `GL(1)` has no
  roots, hence its root half-sum is zero. The rank-one root system of `SL(2)`
  has one positive root and `ρ = α/2`; in the usual Eisenstein parameter
  `s = 1/2 + λ`, the reflection `s ↦ 1-s` is `λ ↦ -λ`. This is a valid
  representation-theoretic source of the center `1/2` for that Eisenstein
  parameter, not a proof that zeta zeros lie there, nor a `GL(1)` Weyl-vector
  derivation.
* Under ordinary Dirichlet convolution of arithmetic functions, an inverse
  exists only when the value at `1` is invertible. Since `Λ(1)=0`, the von
  Mangoldt function has no Dirichlet-convolution inverse. The quotient
  `-ζ/ζ'` is a meromorphic quotient of functions where defined; it is not the
  Dirichlet series of an inverse arithmetic function. Its zeros/poles require
  separate analytic hypotheses and do not repair the missing convolution
  inverse. The exact obstruction is now formalized in
  `ActualRiemannZetaVonMangoldtBridge.vonMangoldt_has_no_dirichlet_convolution_right_inverse`.

The standard 2D transport/global-regularity fact is described in the
[two-dimensional vorticity literature](https://mathnet.ru/links/6df75d60819055adb2e704c61a60f893/rm6761_eng.pdf);
the Eisenstein functional equation for `SL₂` is an `s ↔ 1-s` symmetry in its
own automorphic parameter ([modular forms notes](https://mathweb.ucsd.edu/~apollack/1_modular_forms_GL2.pdf)).
Neither source supplies the proposed bridges to Euler blowup or the zeta zero
location.

## Repository-grounded claim ledger

| Claim | Current owner / exact scope | Disposition |
|---|---|---|
| Finite prime-power amplitude equals the von Mangoldt Dirichlet term | `lean/InfoGeometry/Physics/SelbergGutzwillerZetaBridge.lean`; finite `GutzwillerOrbit` records | `[accepted_limited_scope]`; no geometric orbit construction |
| Signed local residue equals a supplied divisor order | `lean/InfoGeometry/Arithmetic/RiemannPoleZeroMonodromy.lean`; finite algebraic local-divisor data | `[accepted_limited_scope]`; no analytic zeta divisor or contour theorem |
| Logarithmic connections and residue brackets | `lean/InfoGeometry/Canonical/KZLogarithmicConnection.lean`; inspect its stated algebraic carrier and hypotheses | `[accepted_limited_scope]`; does not imply global scattering monodromy |
| Weight-two shuffle/commutator identity | `lean/InfoGeometry/Canonical/DrinfeldAssociatorShuffleBridge.lean`; conditional coefficient identity | `[accepted_limited_scope]`; module explicitly excludes Chen integrals, KZ construction, and associator coefficients |
| Craik–Criminale rank-one pressure trace | `lean/InfoGeometry/Analysis/RankOneTrace.lean`, theorem `pressure_hessian_trace_eq_neg_two_trace_comp_rankOne`; finite-dimensional real inner-product space and coefficient equation | `[accepted_limited_scope]`; no logarithmic potential or puncture collision |
| Zeta zeros as modular scattering resonances | Not derived by the owners above | `[bucket_3_open_debt]`; requires a precise scattering operator and parameter map, including cancellations and multiplicities |
| Loop-braid monodromy equals scattering across a double | No such carrier/map found in the bounded searches above | `[bucket_3_open_debt]`; first specify configuration space, bundle, connection, and representation |
| Zeta functional equation is modular conjugation / proves the critical line | No implication in the cited owners | `[bucket_3_open_debt]`; the functional equation alone supplies no such operator or RH implication |
| Euler blowup is a boundary collision in `M_{0,n}` | No map or theorem in the pressure/shear owners | `[bucket_3_open_debt]`; analogy only until a map and compatibility theorem exist |
| Gamow growth is a residue at a compactified spatial puncture | Rigged-Hilbert/scattering literature treats resonance states and continued poles; no spatial compactification is constructed here | `[analogy_only]`; parameter-plane poles and radial growth are distinct |
| Infinite zeta Hadamard formula and termwise derivative | Finite product owners exist; global xi product and convergence are not established by the searched owners | `[bucket_3_open_debt]`; use xi, include genus-one correction terms, and justify convergence |
| Dirichlet-convolution inverse of `Λ` | `ActualRiemannZetaVonMangoldtBridge.vonMangoldt_has_no_dirichlet_convolution_right_inverse` | `[kernel_verified]`; evaluation at `1` refutes any right inverse |
| Loop-braid generator equals Krein `J` | No group representation/intertwiner found in the searched lanes | `[bucket_3_open_debt]`; an involution relation alone is insufficient |
| Noncommutative coefficient fibers | Existing finite matrix/cylinder owners | `[reuse_existing]`; distinguish central integer matrix coefficients from arbitrary fiber elements |
| Critical line is an `SL₂`/`GL₁` Weyl-vector necessity | Rank-one `SL₂` Eisenstein symmetry has center `1/2`; `GL₁` has empty roots | `[qualified_analogy]`; does not locate zeta zeros or follow from the displayed loxodromic square |
| `Λ` has an inverse under Dirichlet convolution | `Λ(1)=0`; convolution invertibility criterion fails | `[refuted]`; `-ζ/ζ'` is not that inverse's Dirichlet series |
| 2D Euler has no vorticity stretching | Dimension-specific scalar transport equation | `[accepted_limited_scope]`; not the assertion `Sω=0` for an arbitrary tensor model |

## Causal structure that is actually supported

```text
finite prime-power records ──> von Mangoldt Dirichlet term
finite local divisor data ───> signed algebraic residue
rank-one wave data ──────────> pressure Hessian trace identity
KZ coefficient relations ───> flatness (under their stated hypotheses)
```

There is currently no proved arrow joining these four branches. In particular,
the following proposed composite is not available:

```text
Euler shear → puncture collision → loop-braid monodromy
            → modular scattering poles → all zeta zeros on the critical line
```

## Smallest responsible next formalization

Do not add duplicate residue, von Mangoldt, pressure, or matrix-cylinder
theorems: those nearest local statements already have owners. A genuinely new
formalization needs a precise carrier and source theorem first, such as a
specified scattering operator with meromorphic continuation, a concrete
loop-braid action and representation, or a constructed map from a fluid
configuration to a moduli-space boundary. Until then these are development
frontiers, not assumptions to insert into Lean.

## Audit of the proposed `SchottkyMeromorphicBraidBridge` and
`WeylVectorVortexLadderBridge` snippets

The pasted Lean programs are proposals, not evidence that files with those
names exist or compile in this checkout. Their exact formulas separate into
valid local algebra and unsupported interpretations:

| Proposed item | Mathematical/source correction | Existing owner / disposition |
|---|---|---|
| `dLog_mul`, `dLog_inv` | Valid commutative-ring identities for the supplied formal derivative values and inverse equations. They prove the product/inverse rule for `f⁻¹ df`; they do not construct a differential form, flat connection, or monodromy. | `Canonical/KZLogarithmicConnection.lean`, `Canonical/KZResidueBracket`, and `Projective/Conf3ConcreteDLog` already carry form-level and conditional curvature statements. Reuse those carriers. |
| `matrix_riccati_linearization` | Its algebraic core is valid in an associative ring given `X * X_inv = 1`, `X_ddot + P * X = 0`, and `A_dot` defined by the displayed expression. As written it has no time variable, derivative, matrix determinant, invertibility locus, or blowup notion. It proves neither “iff det X = 0” nor a Picard–Fuchs/Deligne–Mumford interpretation. | `Analysis/RankOneTrace.lean` owns the relevant rank-one trace identity. The determinant/blowup and moduli-space claims remain open. |
| `welded_loop_braid_2_relations` | The displayed matrices prove involution/square/anticommutation identities, not an `LB₂` presentation or representation. The matrix `[[0,1],[1,0]]` swaps coordinates; the usual Krein fundamental symmetry for a fixed decomposition is `diag(I,-I)`, so equality with `J=2P_L-1` needs an explicit carrier change and intertwiner. | Existing braid and welded-projector owners are finite actions/readouts with their own carriers. No identification with a Krein `J` or zeta scattering was found in this bounded search. |
| `loop_braid_3_universal_relations` | A list of matrix equalities is not a group representation unless the generators are shown invertible and all defining relations of the specified group are supplied. One concrete signed-permutation model is not a universal presentation. | Keep existing finite braid actions separate; the proposed LB action on a doubled scattering bundle is open debt. |
| `throat_residue_reflection` | Correctly records the sign change of a scalar difference under `s ↦ 1-s`, given the stated inverse. It does not establish analytic pole reflection for a resolvent or identify sheets of a Schottky double. | Existing zeta symmetry and local divisor owners retain their exact scopes. |
| `weyl_reflect_rank_one`, `weyl_fixed_iff_rho` | The affine map `s ↦ 2ρ-s` has a unique fixed *point* `s=ρ` when 2 is invertible; it does not identify a complex fixed point with a vertical line. Also `GL₁` has an empty root system and root half-sum zero. The center `1/2` is relevant to the rank-one `SL₂` Eisenstein parameter or completed zeta functional equation, not a nontrivial `GL₁` Weyl vector. | `Arithmetic/RiemannZetaEvidenceCorridor.critical_line_fixed_locus` proves the actual anti-linear fixed-locus statement; `Arithmetic/ZetaSymmetryHeuristicComplement` proves that symmetry permits off-axis zero pairs. Do not add scalar Weyl aliases. |
| Symmetric/skew matrix transposition parity | For `Sᵀ=S` and `Wᵀ=-W`, `SW+WS` is skew-symmetric and `SW-WS` is symmetric. These are algebraic transpose identities; they do not imply a vorticity transport law. | Newly proved in `Canonical/SouriauMatrixTransposeParity.symmetric_skew_anticommutator_transpose` and `symmetric_skew_commutator_transpose`; finite matrix scope only. |
| `two_dim_strain_vorticity_anticomm` | The displayed 2×2 identity is true for traceless symmetric `S` and skew `W`. It is not the 2D Euler vorticity equation, and anticommutation is not the reason for global regularity. In 2D, vorticity is a scalar transported by the flow; in 3D its vector equation has stretching `Sω`. | PDE references support the dimension-specific laws ([2D Euler notes](https://math.stanford.edu/~ryzhik/notes-256B-24.pdf), [3D Euler notes](https://www.math.ucdavis.edu/~hunter/notes/euler.pdf)). The matrix identity alone is not a global PDE theorem. |
| `three_dim_vortex_stretching_nonzero` | The displayed equality can hold for the chosen matrices, but the theorem type has no hypothesis `λ * ω ≠ 0`; it does not prove its “nonzero” conclusion. Even with that hypothesis, the example would not prove Euler blowup. | `[countermodel_found]` for the theorem name/comment as written; blowup is not a consequence. |
| `clifford_tower_dimension_eval` | It computes four values of `4^n`. It does not prove the all-`n` dimension theorem, construct `Cl(n,n)`, prove `Cl(n,n) ≃ M_{2^n}(ℝ)`, or imply conformal geometry, triality, or vortex stretching. | Reuse the split-Clifford tower owners for actual algebra isomorphisms; keep numerical evaluation distinct. |

The proposed chain is not deductive: a scalar logarithmic derivative does not
construct a Schottky double; a double does not produce a fluid configuration
map; a Riccati chart formula does not produce loop-braid monodromy. Each arrow
needs a defined source and target, an actual map, and compatibility theorems.

### Audit of the proposed `ArnoldJacobiModularBridge`

The latest stream reuses four existing carriers and adds one narrowly scoped
planar identity. It does not identify KZ flatness, fluid blowup, or modular
spectral theory with one another.

| Proposed claim | Correct scope and repository disposition |
|---|---|
| Scalar Arnold partial-fraction identity and the three-point logarithmic-form relation | `Projective/Conf3ConcreteDLog` already proves the form-level Arnold relation. The scalar partial-fraction identity is a local coefficient calculation; KZ flatness additionally needs the coefficient infinitesimal-braid/CYBE relations in `Canonical/KZLogarithmicConnection`. Neither statement models an LLM or word entanglement. |
| `Tr(Ẋ X⁻¹) = d(log det X)/dt` | `Analysis/FiniteMatrixJacobiDerivative` proves the finite-dimensional determinant derivative under entrywise differentiability and invertibility. `Canonical/OperatorialItakuraSaitoFramework.finite_logDet_derivative_readout` gives the real log-determinant form. At a singular matrix the inverse/log formula is undefined; `det X = 0` alone does not imply that a chosen logarithmic derivative blows up, and this is not a fluid singularity theorem. |
| Transpose parity of the strain–vorticity products | `Canonical/SouriauMatrixTransposeParity` proves the dimension-independent Jordan anticommutator is transpose-skew and the commutator transpose-symmetric. The new `Analysis/PlanarStrainVorticity` owner sharpens the planar case to `{S,W} = tr(S) W`; its zero consequence requires trace-free strain. This is matrix algebra only, not the reason for 2D Euler global regularity. |
| Peirce resolution of the real involution | `Canonical/KreinDoubledCartanPeirce` already owns the two idempotents, orthogonality, completeness, and involution decomposition over a ring. A weighted diagonal matrix identity follows from that carrier. The proposed word “density” additionally needs state normalization/positivity assumptions and an identified state model; the algebraic matrix identity alone is not an analytic density operator. |

The proposed scalar `arnold_logarithmic_relation` is valid under its distinctness
hypotheses, but its proof sketch uses an inverse/common-denominator rewrite that
should not be copied as a new owner when the repository already has the
configuration-space form theorem. The proposed 2×2 formula omits the necessary
trace-zero hypothesis when concluding vanishing. The planar owner added for
this intake proves the exact stronger identity for arbitrary diagonal entries
and then derives the trace-zero case. No formula here establishes KZ holonomy,
matrix blowup, Euler regularity/blowup, or a modular density-matrix functional
calculus.

The live Auto-Ontology REST service was reachable during this audit. Its
substring lookup found the existing Conf3 theorem (the query returned two
matches) and returned zero matches for both the new planar theorem and the
generic transpose-parity theorem. This is evidence that the projection does
not currently index these source declarations; it is not evidence that the
Lean source is absent, and no database refresh or write was performed.

### Root-system parameter and the critical line

The completed zeta functional equation has symmetry `s ↦ 1-s`; its
holomorphic fixed set is the single point `s=1/2`. The *anti-linear* map
`s ↦ 1-conj(s)` has fixed set `Re(s)=1/2`. The repository already proves
that fixed-locus theorem in `RiemannZetaEvidenceCorridor.critical_line_fixed_locus`.
Its separate theorem
`ZetaSymmetryHeuristicComplement.even_symmetry_allows_off_axis_zero_pair`
blocks the inference from functional symmetry alone to zero confinement.
For `GL₁`, the Weyl group is trivial; the `SL₂` rank-one Weyl symmetry of an
Eisenstein parameter is a different representation-theoretic setting.

For Euler, the 2D and 3D vorticity laws are genuinely different dimensional
statements. The finite matrix calculations do not model transport, pressure,
or a velocity field. The 3D example's nonzero anticommutator illustrates a
linear-algebra coupling only; it does not establish nonlinear growth estimates
or singularity formation.

### Validation status

The finite genus-one factor identity and the Dirichlet-inverse obstruction
have passed the focused kernel/build checks recorded below. No
`SchottkyMeromorphicBraidBridge.lean` or `WeylVectorVortexLadderBridge.lean`
was added. The snippets' overclaims remain open or refuted at the exact scopes
listed above.

## Validation boundary

This is a source-grounded claim contract, not a Lean theorem. Owner names and
statements were searched in the current checkout with targeted `rg --files`
and `rg -n` queries over the relevant lanes; Mathlib's exact von-Mangoldt
theorem was inspected. Sage checked the finite genus-one factor identity.
Both new declarations compiled, and the focused audit target built with 3781
jobs. Their transitive axiom dependencies are `propext`, `Classical.choice`,
and `Quot.sound`. The audit build emitted a warning that the LeanArchitect
dependency checkout has local changes; the new owner files emitted no
warnings. Web sources provide context only and do not promote repository
theorems.

### November 2026 announcements and the local proof boundary

The two external announcements are real, but they do not change the logical
scope of the local owners. Tao's 23 November post reports the Alpöge–Buckmaster–
Coiculescu finite-time singularity result for smooth three-dimensional Euler
solutions on `T³`; this repository's Craik–Criminale modules prove local ODE,
rank-one operator, and profile-wave identities. They do not formalize the
authors' localization estimates, periodic construction, or singularity theorem
([Tao's post](https://terrytao.wordpress.com/2026/11/23/finite-time-singularity-formation-for-the-three-dimensional-euler-equations/)).

Alpöge announced a Lean formalization of RH and Dirichlet GRH on 20 November.
Independent reports document full archive compilation and kernel/dependency
checks. The initial archive's scale and limited exposition were subsequently
updated: human-readable reconstructions/editions appeared later in November.
The status is therefore “externally announced and independently machine-
checked, with exposition now available,” not “unread forever” or “proved by
this repository” ([Alpöge's note](https://alpo.ge/remark.pdf), [independent
check record](https://github.com/aapolipponen/rh-lean-check-lumi), [reader's
guide and exposition](https://github.com/rh-lean-roadmap/rh-lean-roadmap)). We
have not imported, rebuilt, or independently audited that archive in this
checkout. The often-repeated 250,000-page figure refers to an unpublished
generated exposition described in the announcement, not the Lean archive;
later public guides provide human-readable accounts. Tao's documented “Maths
2.0” call is a case for prioritizing understanding as AI increases proof
production, but the quotation in the intake is not sourced verbatim to him
([Nature, 22 October 2026](https://www.nature.com/articles/d41586-026-03389-1)).

The claim that the local “structural invariant framework explains why the AI
proofs work” is not a theorem or an established dependency. The affine
reflection's fixed point, a finite loxodromic matrix-square identity, transpose
parity, and Craik–Criminale nilpotent cancellation do not imply RH/GRH or the
periodic Euler singularity result. Reflection symmetry alone permits off-line
zero pairs; the displayed loxodromic identity has no zeta-zero input; and
finite shear algebra supplies none of the analytic estimates required by the
Euler construction. These remain distinct source results and proof
architectures until an explicit map and proved implication connect them.

The “2D forbidden / 3D permitted” contrast is useful only as a limited
description of vorticity stretching: two-dimensional Euler transports scalar
vorticity, while three-dimensional Euler has the stretching term `Sω`. A
chosen nonzero 3×3 anticommutator example illustrates an algebraic coupling; it
does not prove that this coupling causes blowup, nor that a pressure Hessian
fails to absorb a specified term in a PDE solution. Likewise, `det X = 0`
marks failure of the chart `Ẋ X⁻¹` at that point; without additional hypotheses
it is not equivalent to blowup of a fluid gradient.

The affine reflection `s ↦ 1-s` has the holomorphic fixed point `1/2`; the
critical line is the fixed locus of the anti-linear reflection
`s ↦ 1-conj(s)`. Neither fixed-locus statement locates zeta zeros. The
root-theoretic slogan in the intake must also keep its group straight: `GL₁`
has no roots, while the half-shift `1/2` occurs in rank-one `SL₂`/completed-zeta
normalizations.
