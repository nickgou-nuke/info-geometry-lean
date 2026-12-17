# Geometric hydrodynamics: formal scope and application map

This note records a source-grounded relationship between finite-dimensional
matrix identities in this repository and hydrodynamic language used to
interpret them. It is an interface map, not a theorem identifying nuclear HFB
with the Euler equation on a diffeomorphism group or with the Navier--Stokes
equation.

## Claim ledger

| Topic | Owner and exact scope | What this does not establish |
|---|---|---|
| Projector tangent algebra | [`EulerArnoldGrassmannCurvatureBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/EulerArnoldGrassmannCurvatureBridge.lean) defines `isCartanHoriz R Y := R * Y + Y * R = Y` and proves that commutators with an idempotent give such tangent vectors. The carrier is an associative ring. | A smooth or infinite-dimensional Grassmann manifold, a Riemannian metric on `SDiff(M)`, or Arnold's identification of incompressible Euler flow with its geodesics. |
| Conservative commutator flow | The same owner defines `eulerArnoldFlow R Ω := [Ω,R]`; cyclicity in its `StarTrace` record gives `τ (Ω * eulerArnoldFlow R Ω) = 0`. The trace-like laws and positivity are fields of the structure supplied to the theorem. | A derived Euler--Arnold equation, a physical nuclear energy functional, or conservation of angular momentum for every numerical solver. |
| Double-bracket dissipation | The owner defines `navierStokesFlow R Ω E := [Ω,R] - [R,[R,E]]`. Its energy inequality assumes self-adjoint `R,E`, the `StarTrace` laws, and `[E,Ω]=0`. | The Navier--Stokes PDE, a viscosity tensor, or an unconstrained energy-decay theorem without the displayed commutation hypothesis. |
| HFB projector geometry | [`HfbOrthogonalGrassmannian.lean`](../lean/InfoGeometry/Physics/HfbOrthogonalGrassmannian.lean) uses finite matrices over a commutative ring. `IsHfbProjector` packages idempotency, symmetry, and particle--hole complementarity. Conjugation and a Cayley retraction preserve this predicate when orthogonality and a two-sided inverse are supplied. | Construction of the inverse for every step, global geodesic completeness, an exact continuous-time numerical trajectory, or error-free floating-point evolution. |
| Finite metriplectic algebra | [`SuperMetriplecticGrassmannian.lean`](../lean/InfoGeometry/SuperGrassmannian/SuperMetriplecticGrassmannian.lean) works with finite real Nambu matrices. Its metric is a structure whose linearity, symmetry, and positive-semidefinite laws are explicit fields. The module proves algebraic degeneracy and positivity results for that carrier. | A supermanifold, an `OSp` action, a nuclear constitutive law, or a verified Julia integrator. |
| Conditional Casimir wall | [`GeometricHydrodynamicsCasimirHorizonBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/GeometricHydrodynamicsCasimirHorizonBridge.lean) proves conservation of an observable `J` for its abstract Plücker metriplectic flow when `[J,dH]=0`; its energy inequality additionally assumes a positive-semidefinite mobility. | The Julia relaxation and cranking routines. | No source-level map currently identifies their `J_x`, derivative, mobility, and update with all theorem inputs. The conditional algebraic theorem does not certify every run. |
| Odd/skew response | [`DiracTakabayasiOddViscosityBridge.lean`](../lean/InfoGeometry/Physics/DiracTakabayasiOddViscosityBridge.lean) proves a trace-pairing identity: a skew-adjoint response contributes zero to the stated quadratic form on a self-adjoint argument, under the supplied star-invariant trace laws. | A continuum odd-viscosity PDE or a measured transport coefficient. The source is locally present in the worktree, but is not covered here by a fresh compiler result. |
| Two-projection horizon | [`HalmosTwoProjectionBruhatHorizon.lean`](../lean/InfoGeometry/OperatorAlgebra/HalmosTwoProjectionBruhatHorizon.lean) takes a `HalmosDecomposition P Q` certificate as input and derives algebraic identities for its three idempotents and `Υ`. | A construction of that certificate for every pair, a general spectral theorem, or a guarantee that all GCM norm matrices remain well-conditioned. |
| Relativistic Nambu/Krein blocks | [`RelativisticNambuPeirceKreinRHB.lean`](../lean/InfoGeometry/Nuclear/RelativisticNambuPeirceKreinRHB.lean) & [`RelativisticDiracWaleckaLightcone.lean`](../lean/InfoGeometry/OperatorAlgebra/RelativisticDiracWaleckaLightcone.lean) prove identities for finite `4 × 4` and `2 × 2` matrices and commuting `(β, τ_z)` Peirce sectors over a ring (`.olean` built, axioms OK). | A relativistic nuclear field theory, a continuum Dirac-HFB solver, or equivalence between Dirac `β`-odd `Δ_{+-}` pairing and spatial `Π`-odd `fp ↔ 0g_{9/2}` valence mixing. |
| Coadjoint metriplectic & Casimir wall | [`CoadjointPluckerMetriplectic.lean`](../lean/InfoGeometry/SuperMetriplectic/CoadjointPluckerMetriplectic.lean) (`.olean` built) defines `liePoisson`, `PluckerMobility4.B4`, and `metriplectic2Flow`, proving `isoenergetic_energy_conserved` and `isoenergetic_entropy_nonneg`. [`GeometricHydrodynamicsCasimirHorizonBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/GeometricHydrodynamicsCasimirHorizonBridge.lean) (`.olean` built, axioms OK) proves `casimir_cooling_diss_zero`, `casimir_cooling_conserved_of_comm`, `casimir_cooling_energy_nonincreasing`, `horizonCutoff_mul_upsilon`, and `madelungSiegel_phase_shift`. | An infinite-dimensional Siegel upper half-plane `𝔥_+(B)` Fréchet manifold, or a proof that unconstrained `run_metriplectic_relaxation!` runs preserve `⟨J_x⟩` numerically without explicit constraints. |
| Pure-boundary Brockett vs. CAR/CCR separation | [`EulerArnoldBrockettGrassmannBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/EulerArnoldBrockettGrassmannBridge.lean) (`.olean` built, axioms OK) proves `eulerArnold_energy_conserved` and `brockett_energy_nonincreasing`. [`FermionBosonBogoliubovCurvatureMadelung.lean`](../lean/InfoGeometry/OperatorAlgebra/FermionBosonBogoliubovCurvatureMadelung.lean) (`.olean` built, axioms OK) proves `boson_squeeze_not_fermion_unitary`, sectional curvature sign inversion (`compact_grassmann_curv_eq_norm_sq` vs. `noncompact_cone_curv_eq_neg_norm_sq`), and `madelung_fubini_study_eq_fisher_add_kinetic`. | Continuum hydrodynamic PDE equivalence or thermal entropy ascent on pure projectors `R² = R` (where `jordanMetric_pure_eq_zero` forbids `Ṡ > 0`). |
| Split Witt CAR, DeWitt split, Clausius & Logit–Schur | [`SplitCliffordDeWittJacobsonBoundaryBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/SplitCliffordDeWittJacobsonBoundaryBridge.lean) and [`FermiHorizonLogitJordanSchurBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/FermiHorizonLogitJordanSchurBridge.lean) (both `.olean` built, axioms OK) prove split-vs-definite Clifford separation, `(n(n-1) ϕ² - Tr(X₀²))` DeWitt split, `4D` Einstein trace-reversal involution, `δS = β δQ`, `tanh²(k/2) + 4ρ(1-ρ) = 1`, commutative Schur duality vs. `ℤ₂`-graded `2×2` Berezinian duality. | Continuum diffeomorphism-invariant Einstein dynamics (`G_{μν} = 8πG T_{μν}`), black hole area-law microstate counting, or continuum transport derivation of `η/s = ħ/(4π k_B)`. |
| Hill–Wheeler whitening-residual contract | [`HillWheelerWhiteningResidualAudit.lean`](../lean/InfoGeometry/OperatorAlgebra/HillWheelerWhiteningResidualAudit.lean) (`.olean` built, axioms OK) proves `projected_residual_eq_whitened_residual_sub_defect`, `whitened_eigenproblem_iff_projected_residual_zero`, and the `2 × 2` counterexample `retained_residual_zero_but_full_residual_nonzero`. | A guarantee that truncated small-norm directions yield zero ambient residual `r_full`, or full-matrix accuracy independent of the kept subspace cut. |

## Relation to the numerical programs

The Julia code provides a separate computational layer. For example,
`ge64_hfb_grassmann.jl` implements a finite-matrix HFB iteration, while
`ge64_metriplectic_hfb.jl` implements a relaxation routine with explicit
model parameters and constraints. `amp_gcm_3d_engine.jl` contains finite
projection/GCM and Pfaffian routines. Similar variable names and matching
matrix identities do not prove that these implementations instantiate a
particular Lean theorem. Such a claim needs a documented representation map,
the hypotheses discharged by the runtime data, and a numerical error analysis.

In particular, the abstract bridge gives a conditional Casimir theorem, not a
unconditional property of the Julia relaxation routine. Applying it to
`⟨J_x⟩` requires a map identifying the code's observable, energy derivative,
mobility, and update with the Lean inputs, plus verification of `[J_x,dH]=0`
and the positivity hypothesis for energy descent. A parity-component argument
likewise needs the precise group, species factorization, determinant
condition, and update path used by that run.

## Safe interpretation

The finite commutator and projector identities are useful algebraic models for
coadjoint-orbit and metriplectic ideas. Calling them a “quantum Arnold fluid”
or a “formally certified realization” is, at present, an interpretation or
research program. To promote either phrase to a theorem-backed claim would
require at least:

1. an explicit state-space and map from the physical model to the Lean carrier;
2. a proof that the proposed dynamics are transported by that map;
3. a precise metric, Hamiltonian, constraints, and conservation laws;
4. for a continuum-fluid claim, the function spaces, differential operators,
   regularity assumptions, and the theorem relating the resulting equation to
   geodesic flow on `SDiff(M)`.

## Verification status

This is a source inspection, not a build or axiom audit. Repository status is
currently dirty and includes unrelated work. No fresh compiler result is
asserted for the owners above by this note. The exact proposition, hypotheses,
and source revision must be recorded alongside any future verification claim;
a successful narrow build would certify only that selected Lean surface.
