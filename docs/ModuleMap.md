# Module Map

> Status: `maintained local guide`
> Source reviewed: 2026-12-02 at [`d40faf2c3a`](https://github.com/nickgou-nuke/info-geometry-lean/commit/d40faf2c3a)
> Note: Maintained as a discovery index across `lean/InfoGeometry/` (`18,509` `.lean` files in `208` subdirectories) and `src/InfoGeometry/` (`16,879` `.lean` files); inspect actual Lean owners before claiming theorem coverage.
> See: [README.md](../README.md), [docs/README.md](README.md), [docs/rn_tomita_typeiii_coverage_matrix.md](rn_tomita_typeiii_coverage_matrix.md), [docs/CODEBASE_STATUS.md](CODEBASE_STATUS.md)

This is the short practical map of the current codebase.

## Primary Entry Surfaces

Lean:

- `lean/InfoGeometry.lean`
- `lean/InfoGeometry/Library.lean`
- `lean/InfoGeometry/Canonical/All.lean`
- `lean/InfoGeometry/All.lean`
- `lean/InfoGeometry/AllExhaustive.lean`
- `lean/InfoGeometry/Audit.lean`
- `lean/InfoGeometry/Meta/`

Python & Dual-Engine Tooling:

- `src/igf/cli.py`
- `src/igf/pipeline/`, `src/igf/graph/`, `src/igf/artifacts/`, `src/igf/config/`, `src/igf/policy/`
- `tools/infra/` (including `darwin_phylogeny_pipeline.py`, `export_lean_julia_contracts.py`, and `julia_contracts/`)
- `tools/repository_evolution/` (`refactoring_map.py`, `phylogeny_export.py`, `git_fossil_overlay.py`, `dna_character_tree.py`, `latent_taxonomy.py`)
- `tools/quality/`, `tools/frontier/`, `tools/docs/`, `tools/alexandria/`, `tools/leantrail/`

## Major Lean Families Present

The following thematic groups organize the core active subtrees under `lean/InfoGeometry/` (208 subdirectories total — inspect `lean/InfoGeometry/` directly for exhaustive listings, and [docs/rn_tomita_typeiii_coverage_matrix.md](rn_tomita_typeiii_coverage_matrix.md) for the Tomita–Takesaki / modular-flow / GNS ontology):

- **Foundations, Architecture & Verification:** `Architecture`, `Canonical`, `Compatibility`, `Core`, `Foundations`, `Lint`, `Meta`, `ProofTelemetry`, `Verification`
- **Algebra, Clifford, Lie & Exceptional:** `Albert`, `Algebra`, `Algebraic`, `Cartan`, `Clifford`, `CliffordWeyl`, `Exceptional`, `Hestenes`, `Jordan`, `JordanDecomposition`, `Lie`, `Noncommutative`, `RootSystem`, `SplitOctonions`, `Superalgebra`, `TKK`, `Weyl`
- **Category Theory, Colimits & Topology:** `Cantor`, `Categorical`, `Category`, `CategoryTheory`, `Cohomology`, `ColimitContinuum`, `Erlangen`, `Graph`, `HodgeCohomology`, `KTheory`, `Order`, `Topological`, `Topology`, `Twistor`
- **Analysis, Information Geometry & Measure:** `Amari`, `Analysis`, `Analytic`, `Convex`, `ExponentialFamily`, `Geometry`, `InformationGeometry`, `Measure`, `MeasureProjective`, `MeasureTheory`, `OptimalTransport`, `Optimization`, `Probability`, `Projective`, `Riemannian`, `Statistical`, `Volume`
- **Operator Algebras, Modular, Tomita & Arithmetic:** `Adelic`, `Arithmetic`, `Automorphic`, `BostConnes`, `GrandCanonical`, `IndexTheory`, `Krein`, `Modular`, `NCG`, `OperatorAlgebra`, `OperatorAlgebras`, `Peirce`, `Spectral`, `Tomita`, `TraceFormula`
- **Physics, Gauge, Gravity, Nuclear & Thermodynamic ML:** `AQFT`, `Attention`, `CFT`, `CondensedMatter`, `Conformal`, `Cosmology`, `Gauge`, `Hydrodynamics`, `Instanton`, `Integrable`, `LLM`, `LatticeGauge`, `Nuclear`, `NuclearPhysics`, `NuclearReactions`, `Physics`, `Quantum`, `QuantumContext`, `QuantumGravity`, `SLT`, `Spacetime`, `StandardModel`, `SuperGrassmannian`, `SuperMetriplectic`, `Supergeometry`, `Supersymmetry`, `Thermodynamics`

Selected bridge surfaces that connect these families (including `2026-11-26`–`2026-12-02` additions):

- `lean/InfoGeometry/Canonical/ZornChiralCircularFourVectorOperatorsBridge.lean`
- `lean/InfoGeometry/Canonical/SouriauNeebWeinsteinFoliationBridge.lean`
- `lean/InfoGeometry/Canonical/KaplanskyKatoGrassmannianBridge.lean`
- `lean/InfoGeometry/Canonical/ModularParabolicCyclotomicSynthesis.lean`
- `lean/InfoGeometry/Canonical/YangMillsContinuumCl11TowerBridge.lean`
- `lean/InfoGeometry/Canonical/YangMillsDiracKahlerSpinTowerBridge.lean`
- `lean/InfoGeometry/Canonical/RealDiracPalatiniVariationBridge.lean`
- `lean/InfoGeometry/Canonical/DoubledMinkowskiSpinToGravityCapstone.lean`
- `lean/InfoGeometry/Canonical/ErlangenTwoZeroOperatorRing.lean`
- `lean/InfoGeometry/Canonical/TwoSheetedSplitOctonionDiracOperatorSystem.lean`
- `lean/InfoGeometry/OperatorAlgebra/OsterwalderSchraderContinuumReconstruction.lean`
- `lean/InfoGeometry/Arithmetic/BostConnesEulerProductKMSClassification.lean`
- `lean/InfoGeometry/Arithmetic/RiemannZetaZeroLocationEquivalences.lean`
- `lean/InfoGeometry/Canonical/FermionicSlaterBitmaskCARBridge.lean`
- `lean/InfoGeometry/Canonical/PlabicPluckerSlaterBridge.lean`
- `lean/InfoGeometry/Canonical/PlabicDiracGaugeAndHolonomyBridge.lean`
- `lean/InfoGeometry/Canonical/TwistedQuantumDoubleSignFree.lean`
- `lean/InfoGeometry/Modular/ComplexMatrixTomitaDuality.lean`
- `lean/InfoGeometry/Algebra/UHFPowersModularState.lean`
- `lean/InfoGeometry/OperatorAlgebra/TwistedCrossedProduct.lean`
- `lean/InfoGeometry/Canonical/FilteredGNSTomitaFormResolvent.lean`
- `lean/InfoGeometry/Canonical/KleinBottleTomitaCrosscapBridge.lean`
- `lean/InfoGeometry/Topology/KleinPeirceDifferential.lean`
- `lean/InfoGeometry/Canonical/ArnoldSDiffFlowErlangenMainClosure.lean`
- `lean/InfoGeometry/LLM/ContinuousDepthTransformerScalingLimit.lean`
- `lean/InfoGeometry/Canonical/PolarizedThroatGradedPowerAndPrimonBridge.lean`

- `lean/InfoGeometry/Canonical/MoebiusVirasoroBridge.lean`
- `lean/InfoGeometry/Canonical/PrimeExteriorSugawaraBridge.lean`
- `lean/InfoGeometry/Arithmetic/PrimeExteriorMobiusBridge.lean`
- `lean/InfoGeometry/GrandUnification/HodgeTrifactorBridge.lean`
- `lean/InfoGeometry/Krein/TomitaMatrixAtom.lean`
- `lean/InfoGeometry/Arithmetic/ZetaSymmetryAdaptedDefinitions.lean`
- `lean/InfoGeometry/Arithmetic/WittenParityIndex.lean`
- `lean/InfoGeometry/Canonical/UHFInductiveColimitBoundary.lean`
- `lean/InfoGeometry/Canonical/CuntzCantorBoundaryShift.lean`
- `lean/InfoGeometry/Canonical/CantorBoundaryCuntzShift.lean`
- `lean/InfoGeometry/Canonical/BostConnesSuperalgebra.lean`
- `lean/InfoGeometry/Canonical/EvansHarmonicTrap.lean`
- `lean/InfoGeometry/Canonical/DeformedIdeleAction.lean`
- `lean/InfoGeometry/Canonical/DeformedIdeleDysonBridge.lean`
- `lean/InfoGeometry/Canonical/FinitePhenomenologyReadout.lean`
- `lean/InfoGeometry/Algebra/NonCommutativeIsometry.lean`
- `lean/InfoGeometry/Arithmetic/SpectorPrimonGasBridge.lean`
- `lean/InfoGeometry/Arithmetic/CastroThetaScalingBridge.lean`
- `lean/InfoGeometry/Canonical/HaugManiYinYangBridge.lean`
- `lean/InfoGeometry/Canonical/BiquaternionTorsionBridge.lean`
- `lean/InfoGeometry/Clifford/GullDoranPseudoscalarBridge.lean`
- `lean/InfoGeometry/Arithmetic/KudinoorWittenIndexBridge.lean`

For the 2026-06-10 finite index-theorem milestone, see
[noncommutative-index-theorem-milestone.md](noncommutative-index-theorem-milestone.md).
For the centered zeta coordinate API, see
[centered-zeta-coordinate-api.md](centered-zeta-coordinate-api.md).
For the finite Cuntz-Cantor shift API, see
[cuntz-cantor-boundary-shift-api.md](cuntz-cantor-boundary-shift-api.md).
For the finite Cuntz/Weyl UHF bridge API, see
[cuntz-weyl-uhf-bridge-api.md](cuntz-weyl-uhf-bridge-api.md).
For the finite Bost-Connes/Witten supertrace API, see
[bost-connes-superalgebra-api.md](bost-connes-superalgebra-api.md).
For the finite Evans harmonic-trap lattice API, see
[evans-harmonic-trap-api.md](evans-harmonic-trap-api.md).
For the finite deformed-idele/Cuntz commutator API, see
[deformed-idele-action-api.md](deformed-idele-action-api.md).
For the finite Spector primon-gas arithmetic API, see
[spector-primon-gas-bridge-api.md](spector-primon-gas-bridge-api.md).
For the finite Castro theta/scaling API, see
[castro-theta-scaling-bridge-api.md](castro-theta-scaling-bridge-api.md).
For the finite Haug-Mani real doubled bridge API, see
[haug-mani-yin-yang-bridge-api.md](haug-mani-yin-yang-bridge-api.md).
For the finite quaternion condensate API, see
[quaternion-condensate-api.md](quaternion-condensate-api.md).
For the finite quaternion embedding API, see
[quaternion-embedding-api.md](quaternion-embedding-api.md).
For the finite split-octonion/Zorn trace API, see
[octonion-condensate-api.md](octonion-condensate-api.md).
For the finite biquaternion `SU(2)` commutator API, see
[biquaternion-su2-api.md](biquaternion-su2-api.md).
For the finite Weyl / crystal surface API, see
[weyl-crystal-surface-api.md](weyl-crystal-surface-api.md).
For the finite Berry / Klein / Bott bridge API, see
[klein-berry-boundary-bott-api.md](klein-berry-boundary-bott-api.md).
For the external braid / Fibonacci precedent map, see
[external-braid-fibonacci-map.md](external-braid-fibonacci-map.md).
For the finite inverse-zeta / Weyl / Witten master-key API, see
[inverse-zeta-weyl-master-key-api.md](inverse-zeta-weyl-master-key-api.md).
For the Katz-Sarnak density/symmetry index, see
[katz-sarnak-density-index.md](katz-sarnak-density-index.md).
For the finite Gull-Doran-Lasenby pseudoscalar bridge API, see
[gull-doran-pseudoscalar-bridge-api.md](gull-doran-pseudoscalar-bridge-api.md).
For the finite emergent-gravity action-variation API, see
[emergent-gravity-action-variation-api.md](emergent-gravity-action-variation-api.md).
For the additive-combinatorics bounds API, see
[additive-combinatorics-bounds-api.md](additive-combinatorics-bounds-api.md).
For the finite Kudinoor supersymmetry/Witten-index bridge API, see
[kudinoor-witten-index-bridge-api.md](kudinoor-witten-index-bridge-api.md).
For the unified finite matrix witness index, see
[finite-matrix-witness-index.md](finite-matrix-witness-index.md).
For the finite phenomenology readout dictionary, see
[finite-phenomenology-readout-api.md](finite-phenomenology-readout-api.md).

The practical rule is simple:

- use `Audit.lean` and `Meta/` to understand architecture and policy
- use owner modules under `Canonical/`, `Arithmetic/`, `Projective/`, and
  related families for the actual theorem surface
- use umbrella files only after you know the owner path you care about

## Tooling, Evolution & Dual-Engine Families Present

- `src/igf/` (`config`, `artifacts`, `graph`, `pipeline`, `policy`)
- `tools/repository_evolution/` (`refactoring_map.py`, `phylogeny_export.py`, `git_fossil_overlay.py`, `dna_character_tree.py`, `latent_taxonomy.py` — see [../tools/repository_evolution/README.md](../tools/repository_evolution/README.md))
- `tools/infra/darwin_phylogeny_pipeline.py` & `evolution_*.py` / `darwin_*.py` (see [DARWIN_PIPELINE_BLUEPRINT.md](DARWIN_PIPELINE_BLUEPRINT.md))
- `tools/infra/julia_contracts/` & `tools/infra/export_lean_julia_contracts.py` (`NuclearGrassmann.jl`, `NuclearRecouplingInterface.jl`, `SU2SpinNetwork.jl`, `chakravala/ChakravalaGA.jl` — see [DUAL_ENGINE_LEAN_JULIA_PIPELINE.md](DUAL_ENGINE_LEAN_JULIA_PIPELINE.md))
- `tools/alexandria/` & `tools/infra/` Auto-Ontology scripts (see [AUTO_ONTOLOGY_AGENT_OPERATIONS.md](AUTO_ONTOLOGY_AGENT_OPERATIONS.md))

## Current Operator Commands

Start with:

```bash
lake script run changedVerify
lake script run dagStatus
lake script run dagDoctor
```

For the Python package:

```bash
igf preflight
igf build
igf validate
igf run
```

## Read By Task

If you need architecture:

- `lean/InfoGeometry/Audit.lean`
- `lean/InfoGeometry/Meta/`
- [OperationalIntent.md](OperationalIntent.md)

If you need tooling:

- [../tools/README.md](../tools/README.md)
- [../tools/infra/README.md](../tools/infra/README.md)
- [LeanTrail.md](LeanTrail.md)

If you need onboarding:

- [GETTING_STARTED.md](GETTING_STARTED.md) (archived original: [root-archive/Installation.md](root-archive/Installation.md))
- [root-archive/NEWCOMER_PATH.md](root-archive/NEWCOMER_PATH.md)

If you need current status:

- [README.md](README.md) (documentation map and latest scoped verification provenance)
- [CODEBASE_STATUS.md](CODEBASE_STATUS.md) (live surface inventory and developments through `2026-12-02`)
