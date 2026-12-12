# Codebase Status

> Status: `maintained local guide`
> Source reviewed: 2026-12-02 at [`d40faf2c3a`](https://github.com/nickgou-nuke/info-geometry-lean/commit/d40faf2c3a)
> Scope: live repository inventory and architectural summary at `d40faf2c3a`, combined with the latest recorded scoped umbrella build verification (`2026-11-25` on `616205f5cf`, `31,041` Lake jobs). This status refresh is a source/link audit, not a fresh whole-repository CI rebuild.
> See: [README.md](../README.md), [docs/README.md](README.md), [docs/REPOSITORY_BOUNDARY_POLICY.md](REPOSITORY_BOUNDARY_POLICY.md)

## Observed Live Surface (`d40faf2c3a`, 2026-12-02)

- **Toolchain & package:** Lean `leanprover/lean4:v4.34.1` ([`lean-toolchain`](../lean-toolchain)), package `infogeometry` ([`lakefile.lean`](../lakefile.lean)).
- **Lean library (`lean/InfoGeometry/`):** `18,509` `.lean` files across `208` subdirectories (`All.lean`, `AllExhaustive.lean`, `Canonical/All.lean`, `Audit.lean`, `Meta/`, `Foundations/InfoGeometryCoreLibrary.lean`, `SuperMetriplectic/All.lean`, plus `src/InfoGeometry/` containing `16,879` `.lean` files).
- **Tooling, verification & CAS cross-check surfaces:**
  - `tools/infra/` (`544` `.py` files): locked Lean/Lake build wrappers, DAG/Arango refresh scripts, Lean-to-Julia contract exporters (`export_lean_julia_contracts.py`), and Darwin phylogeny pipeline (`darwin_phylogeny_pipeline.py`).
  - `tools/quality/` (`130` `.py` files): Pauli seal audit, vacuity gates, translation-registry checks, and OpenGauss screeners.
  - `tools/repository_evolution/` (`24` `.py` files): source-first refactoring map, `repo-phylogeny/v2` exporter, fossil overlay, DNA character trees, and latent taxonomy.
  - Finite CAS cross-check suites: `tools/gap/` (`125` files), `tools/sage/` (`139` files), `tools/sympy/` (`925` files).
- **Latest recorded scoped umbrella build provenance:** See [docs/README.md](README.md) (`2026-11-25` working-tree `.olean` verification on top of `616205f5cf`: `InfoGeometry.SuperMetriplectic.All`, `InfoGeometry.Foundations.InfoGeometryCoreLibrary`, `InfoGeometry.Canonical.All`, `InfoGeometry.All`, and `InfoGeometry.Audit`, `31,041` Lake jobs). Modules added between `2026-11-26` and `2026-12-02` carry their own per-module/PR verification records; validate modified targets via `python3 tools/infra/run_locked_lean.py` or `python3 tools/infra/run_locked_lake_build.py`.

## Foundational Theorem Clusters (Maintained Spine)

1. **Master Arithmetic Identity & Souriau–Bost–Connes Transition** (`InfoGeometry.Arithmetic.UnifiedCapstone`, `InfoGeometry.Canonical.SouriauBostConnesTransition`, `InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal`): Euler product $\prod_p (1 - p^{-\beta})^{-1} = \zeta(\beta)$ for $\beta > 1$, Möbius dual $\zeta(\beta)^{-1}$, zero-temperature crystallization, profinite $\widehat{\mathbb{Z}}^\times$ low-temperature KMS phase separation, and Souriau–Fisher log-energy variance asymptotics (`14/14` proved archetypes D1–D7; unconditional RH and full $C^*$-algebraic $\mathrm{KMS}_\beta$ classification remain explicit open frontiers).
2. **Cantor Crystal, Cuntz $\mathcal{O}_2$ & Double-Cylinder Erlangen 2.0 Colimit** (`InfoGeometry.Canonical.ConcreteHilbertSewnAnomaly`, `InfoGeometry.Canonical.ConcreteHilbertCuntzO2`, `InfoGeometry.Categorical.CantorDoubleCylinderColimitAlgebra`): completed $\ell^2$ Cuntz $\mathcal{O}_2$ branch decomposition $S_L S_L^* + S_R S_R^* = I$, $\mathrm{Cl}(1,1)$ sewing involutions $(J_{\ell_2}, \varepsilon_{\ell_2})$, non-zero sewn Cantor vacuum $\Omega_{\mathrm{sewn}}$, vanishing chiral expectation on $J_{\ell_2}$-paired families, and swap-invariant noncommutativity of $\varinjlim M_{2^n}(\mathbb{R})$.
3. **Peirce Defect Spine, Two-Sheeted Krein & Lattice OS Transfer Semigroups** (`InfoGeometry.OperatorAlgebra.PeirceDefectBridge`, `InfoGeometry.Canonical.PeirceTetraktysColimitCoercivity`, `InfoGeometry.Canonical.PeircePolygonKreinBottMasterSynthesis`, `InfoGeometry.OperatorAlgebra.OsterwalderSchraderPeirceColimitBridge`): associative-ring idempotency defect calculus, `Cl(1,1)^{⊗n}` inductive colimit `Limit`, multi-period `Cl(5,5)` Bott spinor embeddings, all-`m` Penrose/Fibonacci and Eisenstein–Chebyshev towers, lattice Elitzur gauge projection, and multi-site Osterwalder–Schrader reflection positivity with spectral mass gap.
4. **Dissipative Quantum Information Geometry & Noncommutative Iwasawa KAN** (`InfoGeometry.Modular.BlochBallUmegakiAndQuantumSpohn`, `InfoGeometry.Modular.SchrodingerGKSLFlowBridge`, `InfoGeometry.Algebra.NoncommutativeWeylCartanKANPolarEquivariance`, `InfoGeometry.Canonical.WeylTraceKANPolarEquivariance`): open-Bloch-ball Umegaki coherence Pythagoras, forward GKSL Kolmogorov generator ODE and quantum Spohn relaxation, plus the $(\mathcal{K}\mathcal{P}, \preceq)$ diamond poset for Weyl–Cartan trace-determinant splits and Iwasawa $K A N$ / polar equivariance.
5. **Unified Leibniz–Derivation–Fréchet–Onsager Architecture & Classical Erlangen Pillars** (`InfoGeometry.Canonical.LeibnizDerivationFrechetOnsagerCapstone`, `InfoGeometry.Erlangen.KleinIcosahedralQuinticModularJ`, `InfoGeometry.Erlangen.BirkhoffHilbertConeMetric`, `InfoGeometry.Erlangen.SmoothCartanGeometry`): closed Gaps A–D unifying 39 `*Derivation` lanes, Fréchet–CE–Onsager forms, and trajectory Second Law monotonicity, alongside $A_5 \subset \mathrm{PSU}(2)$ / modular $j$-invariant, Birkhoff–Hilbert projective cone contraction, and smooth Cartan geometries.
6. **Thermodynamic LLM & Attention Geometry** (`InfoGeometry.LLM/`): split-signature $\mathrm{Cl}(1,1)$ Krein query–key interaction energy, softmax as Gibbs/KMS equilibrium, MoE routing under Bregman divergence, and continuous-depth scaling limits.

## Recent Developments (`2026-11-26` – `2026-12-02`)

- **Smooth Yang–Mills `Cl(1,1)` Tower, Dirac–Kähler Spin Tower, Palatini–Cartan Gravity & OS Pre-Hilbert Reconstruction:**
  - `lean/InfoGeometry/Canonical/YangMillsContinuumCl11TowerBridge.lean`: `ymRealifyHom : Mat4C →ₐ[ℝ] MatStage 3`, `exteriorFormToCl11Stage4`, `a → 0` Wilson plaquette convergence inside `MatStage 7` and `Cl11TensorTowerLimit.Limit`.
  - `lean/InfoGeometry/Canonical/YangMillsDiracKahlerSpinTowerBridge.lean`: `Λ•(ℝ^{1,1}) ≅ Cl(1,1) ≅ M₂(ℝ)` and `Λ•(ℝ^{1,3}) ≅ Cl(3,1) ≅ M₄(ℝ)` Lorentzian Hodge star, bilinear trace formula, Bogomolny inequalities, and `2×2` chiral spin tower.
  - `lean/InfoGeometry/Canonical/RealDiracPalatiniVariationBridge.lean` & `lean/InfoGeometry/Canonical/DoubledMinkowskiSpinToGravityCapstone.lean`: real Dirac–Palatini–Cartan variational field equations, Einstein–Cartan torsion lock, and MacDowell–Mansouri / doubled-Minkowski spin-to-gravity capstone.
  - `lean/InfoGeometry/OperatorAlgebra/OsterwalderSchraderContinuumReconstruction.lean`: abstract `OSForm` and strictly positive-definite `OSQuotient`, Glimm–Jaffe dyadic contraction, and $a \to 0^+$ critical-coupling mass-gap scaling limit (distinct from full 4D interacting continuum Wightman Yang–Mills).
- **Chiral Split-Octonion Zorn Operators, `Cl(4,3)` Incidence & Souriau–Neeb–Weinstein Foliation:**
  - `lean/InfoGeometry/Canonical/ZornChiralCircularFourVectorOperatorsBridge.lean`: wires chiral circular 4-vector operators directly on `ZornMatrix R`, proving `Cl(4,3)` anticommutation, visible nonassociativity, and hyperplane non-incidence `IsUnit (L Z(x, p)) ↔ minkPair x p ≠ 0`.
  - `lean/InfoGeometry/Canonical/TwoSheetedSplitOctonionDiracOperatorSystem.lean`, `lean/InfoGeometry/Canonical/ErlangenTwoZeroOperatorRing.lean`, `lean/InfoGeometry/Canonical/DaviauLochakChiralDiracBridge.lean`, and `lean/InfoGeometry/Canonical/PolarizedWeylDiracLorentzColorBridge.lean`.
  - `lean/InfoGeometry/Canonical/SouriauNeebWeinsteinFoliationBridge.lean`: wires Barbaresco's transverse symplectic–metric bifoliation, Neeb's coadjoint central extension, and Weinstein's cocycle groupoid to `CartanSouriauAffineCocycle.Datum`, proving Fisher–Souriau Hessian positivity, strict finite-support Gibbs max-entropy, and `SU(1,1)` Poincaré-disk moment maps.
- **Constructive Tomita–Takesaki Duality, UHF Powers States, Twisted Crossed Products & Klein Crosscaps:**
  - `lean/InfoGeometry/Modular/ComplexMatrixTomitaDuality.lean`, `lean/InfoGeometry/Algebra/UHFPowersModularState.lean`, `lean/InfoGeometry/OperatorAlgebra/TwistedCrossedProduct.lean`, and `lean/InfoGeometry/Canonical/FilteredGNSTomitaFormResolvent.lean`.
  - `lean/InfoGeometry/Canonical/KleinBottleTomitaCrosscapBridge.lean`, `lean/InfoGeometry/Topology/KleinRealOperatorDescent.lean`, and `lean/InfoGeometry/Topology/KleinPeirceDifferential.lean` (continuous twisted odd differential on real Klein–Krein sections).
- **Infinite Bost–Connes Euler–Hecke Recurrences & Riemann Zeta Zero Equivalences:**
  - `lean/InfoGeometry/Arithmetic/BostConnesEulerProductKMSClassification.lean`: infinite Euler product of `partitionSeries`, conditional Hecke scaling recurrences, and normalized infinite-Euler-product Hecke character functional `bcEulerCharacterFunction`.
  - `lean/InfoGeometry/Arithmetic/RiemannZetaZeroLocationEquivalences.lean`: critical-strip confinement, functional-equation zero symmetry, bounded box finiteness, and exact global equivalences `riemannHypothesis_iff_halfStrip_zeroFree`, `riemannHypothesis_iff_liCayley_unitCircle`, and `riemannHypothesis_iff_liCayley_le_one`.
  - `lean/InfoGeometry/Canonical/PolarizedThroatGradedPowerAndPrimonBridge.lean`: algebraic polarized spheres, Krein involution, superalgebraic primon gas, and Klein `V₄` scattering unitarity.
- **Kaplansky–Kato Grassmannians, Modular Parabolic–Cyclotomic Synthesis & Arnold SDiff Closures:**
  - `lean/InfoGeometry/Canonical/KaplanskyKatoGrassmannianBridge.lean`: star-ring Kaplansky retraction, Krein null-cone obstruction, unconditional C*-algebra retraction & oblique fiber norm `‖P + u‖^2 = 1 + ‖u‖^2`, Kato bare & polar unitary intertwiners, holomorphic self-adjoint freeze, sharpness witnesses, and bimodule homotopy.
  - `lean/InfoGeometry/Canonical/ModularParabolicCyclotomicSynthesis.lean`: 4-node `ModularParabolicNambuArchetype` diamond poset linking dual nilpotent roots `(d, B)`, double/triple parabolic shears `Λ₆` / `w_J`, `PresentedGroup` / `SL(2, ℤ)` representations, left-multiplication Jordan lift, and Nambu 3-brackets.
  - `lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenMainClosure.lean` & `lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenBridgeClosure.lean`.
- **Quantum Many-Body / Plabic / Sign-Free TQD & Dual-Engine Lean–Julia Contracts:**
  - `lean/InfoGeometry/Canonical/FermionicSlaterBitmaskCARBridge.lean`, `lean/InfoGeometry/Canonical/PlabicPluckerSlaterBridge.lean`, `lean/InfoGeometry/Canonical/PlabicDiracGaugeAndHolonomyBridge.lean` (separating Kasteleyn `ℤ/2` vertex-gauge covariance from periodic `U(1)` Peierls-phase lattice holonomy), and `lean/InfoGeometry/Canonical/TwistedQuantumDoubleSignFree.lean` (finite SSE diagonal/permutation invariance and two-qubit off-diagonal sign witness).
  - Dual-engine Julia contract suite (`docs/DUAL_ENGINE_LEAN_JULIA_PIPELINE.md`, `tools/infra/export_lean_julia_contracts.py`, `tools/infra/julia_contracts/`): `NuclearGrassmann.jl`, `NuclearRecouplingInterface.jl`, `SU2SpinNetwork.jl`, and `chakravala/ChakravalaGA.jl`.
- **Continuous-Depth Attention & Upstream PR #482–#490 Bridges:**
  - `lean/InfoGeometry/LLM/ContinuousDepthTransformerScalingLimit.lean`: discrete Grönwall Neural ODE convergence (`L → ∞`) and Doeblin exponential attention-consensus decay (`t → ∞`).
  - Integrated contract bridges: `docs/KLEIN_PEIRCE_DIFFERENTIAL_CONTRACT.md`, `docs/CRAIK_CRIMINALE_REAL_BRIDGE.md`, `docs/OPERATOR_VALUED_DEPHASING_CONTRACT.md`, `docs/NULL_CONE_INFORMATION_GEOMETRY.md`, `docs/TRIAXIAL_ANHARMONIC_ACTION_CONTRACT.md`, `docs/SOUTO_MOBIUS_AUDIT.md`, `docs/SPIN_COEFFICIENT_OPERATOR_GEOMETRY_CONTRACT.md`, and `docs/verification/PLASTIC_DISTORTION_CONTRACT.md`.

## Documentation Truth Model

Current authority order:

1. `lean/`, `src/`, and `lakefile.lean` (the kernel-checked truth layer; verify live compilation via `tools/infra/run_locked_lean.py` / `tools/infra/run_locked_lake_build.py` and the latest scoped verification record in [docs/README.md](README.md)).
2. `src/igf/` and maintained scripts under `tools/` (`tools/infra/`, `tools/quality/`, `tools/repository_evolution/`).
3. Maintained entry docs listed in [README.md](../README.md) and [docs/README.md](README.md), plus this status guide.
4. Generated reports (`reports/`, `artifacts/dag/`) and `reference memory` / `historical` notes (`docs/black_books/` remains untouched research material by design).

## Native Lean Proof Closure Mandate

Replacing witness-gated and external-certificate scaffolding with native Lean proofs remains the top-priority mandate:

- Witness packets, certificate fields, external certificates, and assumption interfaces are temporary scaffolding only—never final mathematical closure or promotion authority.
- Promoted propositions must be discharged by native Lean derivation chains in-repo (`owner -> translator -> Mathlib-rooted proof path`).
- When a native Lean proof is not yet available, record the gap explicitly as open closure debt; never resolve debt with prose wording or remove debt labels without a kernel-checked proof term.
