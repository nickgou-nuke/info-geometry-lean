# Peirce, spinor, geometry, and stress: source-backed framework

This document records a source-level synthesis of the related Lean developments.
It distinguishes proved maps from thematic similarity. The claims below are
scoped to the named declarations and their hypotheses; they do not assert one
global physical model or a theorem connecting every lane.

## The shared mathematical shape

Several owners use a common progression:

1. **Split a carrier:** an idempotent gives directed corners; a grading or
   Clifford basis gives homogeneous pieces.
2. **Form bilinear operations:** products and anticommutators turn pairs of
   odd or spinor inputs into even operators, scalar readouts, or Clifford
   channels.
3. **Transport the result:** a representation, equivalence, or equivariant
   form moves an algebraic object to a matrix, vector, or frame carrier.
4. **Contract or differentiate:** trace identities, causal quadratic forms,
   covariant derivatives, or conservation laws require their own explicit
   hypotheses.

This is a useful organizational pattern. It is not itself a Lean theorem and
does not identify the different carriers appearing in the repository.

```mermaid
flowchart LR
  P[Idempotent / Peirce cut] --> C[Directed corners and parity]
  C --> D[Graded adjoint and supercharge identities]
  D -->|specific CAR/Cl55 realizations| Cl[Native Clifford algebra]
  Cl --> F[Finite spinor representation and Fierz channels]
  F -->|Hestenes current map| V[Four-vector and causal cone]
  Cl -->|rotor action and derivative| G[Frame / connection geometry]
  G -->|requires equivariance and bijectivity| S[Soldering equivalence]
  T[Finite metric trace-subtraction law] --> M[Maxwell stress trace]
  T --> K[Canonical scalar stress trace]
  M -->|field equations and differential hypotheses| MC[Maxwell stress conservation]
  F -. conditional projector/readout .-> M
```

The dashed edge is an interface with supplied compatibility data, not a
derived map from Fierz reconstruction to the Maxwell tensor.

## Proved connections and their actual scope

| Connection | Owner declarations | What the Lean types establish |
|---|---|---|
| Idempotent to source/sink corners | [`PeirceSpine/Basic.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean): `conePlus`, `coneMinus`, `conePlus_sq_zero`, `coneMinus_sq_zero`, `genV` | In an associative ring with an idempotent `P`, `P*A*(1-P)` and `(1-P)*C*P` are opposite directed corners; their same-direction squares vanish and `genV` is their anticommutator. These are algebraic identities, without a spatial differential operator. |
| Odd adjoint to inner even action | [`IntrinsicGradedAdjoint.lean`](../lean/InfoGeometry/OperatorAlgebra/IntrinsicGradedAdjoint.lean): `ringGradedAdjoint_square_apply`, `ringGradedAdjoint_square_eq_zero_iff`, `ringGradedAdjoint_mixed_apply` | Given an involutive algebra automorphism and odd charges, the square and mixed anticommutator of actual additive operators equal commutator actions by `Q*Q` and `Q*S+S*Q`. Pointwise, the square vanishes on `X` exactly when `X` commutes with `Q*Q`; the global operator square vanishes exactly when `Q*Q` is central. |
| Tripotent to integer grading | [`TripotentIntegerGrading.lean`](../lean/InfoGeometry/Core/TripotentIntegerGrading.lean): `adGradeDecomposeAlgEquiv`, `superBracket_mem_adGrade`, `adGradeSuperBracket_jacobi` | Under `S*S*S=S`, the existing adjoint eigenspaces form an internal direct sum and a graded algebra; the algebra equivalence reconstructs the original algebra. The grading is supported in degrees `-2` through `2`. This is not automatically the same grading as conjugation by a Peirce sign. |
| CAR and soldered momentum | [`RealTetractysTranslationSolderingBridge.lean`](../lean/InfoGeometry/Canonical/RealTetractysTranslationSolderingBridge.lean): `solderedCARCharges_anticommutator`, `realKrein_solderedCARCharges_anticommutator` | In the stated real two-mode, split `(2,2)` carrier, the spinor-indexed CAR anticommutator is the corresponding entry of the supplied momentum matrix; the result transports to the doubled Krein carrier. It does not identify this signature with physical `(+---)` spacetime, and the source separately shows that a general upper block need not be odd for the total tensor grading. |
| Clifford channels to operator reconstruction | [`SplitSpinorFierz.lean`](../lean/InfoGeometry/CliffordWeyl/SplitSpinorFierz.lean): `all_grade_fierz_reconstruction`, `all_grade_fierz_product` | At each finite stage, the stated spinor equivalence and basis reconstruct the soldered operator from all Clifford blades and give the coefficient product identity. This is finite-dimensional operator reconstruction, not arbitrary tensor-field reconstruction. |
| Even spinor to causal vector | [`HestenesCurrentGeometry.lean`](../lean/InfoGeometry/Canonical/HestenesCurrentGeometry.lean): `iota_currentCoordinates`, `Q14_currentCoordinates`, `currentCoordinates_future_causal` | In the native `Cl(1,3)` even-spinor carrier, the constructed current is in the vector inclusion's range; its quadratic form is nonnegative, and a nonzero spinor gives strictly positive time coordinate in the file's `(+---)` convention. |
| Rotor derivative to frame connection | [`CartanHestenesRotorSpinConnectionMaurerCartanSynthesis.lean`](../lean/InfoGeometry/Synthesis/CartanHestenesRotorSpinConnectionMaurerCartanSynthesis.lean): `clRotor_actionExteriorDerivative_frame`, `clRotor_actionExteriorDerivative_frame_const` | Under the rotor inverse laws and a Lie action satisfying the declared Leibniz rule, differentiating `R γ R⁻¹` gives the commutator with the logarithmic derivative plus transported variation of `γ`; the constant-frame theorem removes the latter term. |
| Odd form to soldering equivalence | [`MaurerCartanFrameTransport.lean`](../lean/InfoGeometry/OperatorAlgebra/MaurerCartanFrameTransport.lean): `SolderingOneForm`, `SolderingOneForm.frameEquiv` | The structure requires oddness, an action, equivariance, injectivity, and surjectivity onto the odd subspace as fields. The equivalence follows from these assumptions. It does not construct those fields for every charge-derived form. |
| Metric subtraction to trace | [`MetricTraceSubtraction.lean`](../lean/InfoGeometry/Algebra/MetricTraceSubtraction.lean): `weighted_trace_adjustment` | For a finite index type and explicit contraction law `ε i * g i j = if i=j then 1 else 0`, the trace of `Q - c*g*s` is the trace of `Q` minus `card(ι)*c*s`. This is the common algebraic trace engine for the two stress owners below. |
| Maxwell tensor to trace and conservation | [`MaxwellStressTensor.lean`](../lean/InfoGeometry/Conformal/MaxwellStressTensor.lean): `metricTrace_tensor`, `metricTrace_tensor_fin4`; [`MaxwellStressConservation.lean`](../lean/InfoGeometry/Conformal/MaxwellStressConservation.lean): `weighted_tensor_divergence_zero` | The trace formula is `(1 - d/4) fieldSquare` for the defined diagonal involutive metric and arbitrary `F`. Conservation is a separate theorem requiring derivations, constant metric coefficients, antisymmetry, Bianchi, and vacuum Maxwell equations. |
| Canonical scalar tensor to trace | [`CanonicalScalarStress.lean`](../lean/InfoGeometry/Physics/CanonicalScalarStress.lean): `scalarQuadratic_metricTrace`, `stressTensor_metricTrace_eq_neg_kinetic` | In the fixed four-dimensional `(-,+,+,+)` frame, the canonical scalar tensor's metric trace is `-lambda * derivativeContraction`. These trace theorems are pointwise algebraic and do not require a field equation. |
| Scalar stress to wave-equation jet | [`CanonicalScalarStress.lean`](../lean/InfoGeometry/Physics/CanonicalScalarStress.lean): `scalarStressDivergence_eq_waveOperator_mul_gradient`, `scalarStressDivergence_eq_zero_of_waveOperator_eq_zero` | For a symmetric second-derivative array, the explicitly differentiated finite tensor has divergence `lambda * scalarWaveOperator(h) * v[nu]`; it vanishes when that wave-operator value is zero. This is a pointwise finite-jet identity, not a global PDE existence or regularity theorem. |

## Correctly conditional or still open joins

### Peirce charges to translation

The intrinsic graded-adjoint theorem proves that an anticommutator induces an
inner commutator action. The CAR specialization can make that even element a
scalar, in which case the induced commutator is zero. Nontrivial translation
requires a representation in which the anticommutator is a non-scalar momentum
operator; the real tetractys owner proves such an identity in its own split
`(2,2)` carrier. No theorem presently identified here transports that exact
momentum object to the `(+---)` Hestenes current carrier.

`SuperTKKConformalClosure.SuperchargeSquareRoot` states mixed and same-chirality
grade-landing laws and surjectivity as structure fields. A concrete instance
must prove those fields; the interface alone is not a construction of the full
translation sector.

### Fierz channels to physical stress

Finite Fierz reconstruction is a theorem about operators in a specified
Clifford representation. A stress projection requires a separately supplied
projector and readout compatibility in `FierzStressProjectionBridge`. Until a
map from the selected bilinear channels to the Maxwell or canonical scalar
stress definition is proved, this connection remains conditional.

### Frame geometry to spacetime dynamics

Rotor transport and Maurer–Cartan/curvature identities establish algebraic
frame geometry under their action and differentiability hypotheses. A
`SolderingOneForm` gives a frame equivalence only after oddness,
equivariance, injectivity, and surjectivity are supplied. These results alone
do not give a metric-compatible physical connection, Einstein equation, or
solution of a field equation.

### Stress owners are now unified only at the trace operation

The shared trace theorem is a real reusable bridge: Maxwell and canonical
scalar trace proofs instantiate the same finite identity with different base
tensors, metrics, and coefficients. Maxwell conservation is derived under
explicit differential field hypotheses. The scalar owner now also proves a
finite local jet divergence identity and its wave-equation zero case; that
does not construct a global scalar field or solve a PDE. No equivalence between
the two stress tensors is claimed.

## Source search and validation boundary

The source audit searched theorem/definition text and imports under `lean/` and
`src/`, including stress-tensor formulas, trace contractions, Peirce corner
definitions, graded-adjoint identities, Clifford/Fierz reconstruction,
spinor-current maps, frame transport, soldering hypotheses, and consumers of
the two stress owners. This is a semantic source search, not a claim that every
stress-related declaration in the repository was individually reviewed. The
`src/` owners are not assumed to mirror the `lean/` owners.

For the in-progress trace integration, these targets were built successfully:

- `InfoGeometry.Conformal.MaxwellStressTensor`
- `InfoGeometry.Physics.CanonicalScalarStress`
- `InfoGeometry.Conformal.MaxwellStressConservation`
- `InfoGeometry.Physics.ScalarKineticBalance`

The targeted build of `InfoGeometry.Conformal.MannheimOpenDebtConstructiveClosure`
returned failure while building the external package target
`LeanArchitect/Architect/Command.lean`: its `OLeanEntries` callback has an
API/type mismatch at line 17 and `.server` is unresolved at line 18. The
Mannheim target is therefore not reported as validated. The Clifford, Peirce,
Fierz, Hestenes-current, and rotor owners in the ledger were source-reviewed
here, not freshly compiled as part of this work. No online declaration-graph
refresh or Auto-Ontology write was performed.

The incremental `scalar_stress_divergence_jet` queue run completed its source
search, formalist, and archivist stages. The critic emitted an `empty_where`
finding for the existing `spatialGradientSq_nonneg`; its source has a direct
`Finset.sum_nonneg` proof, so that report is a linter false positive. The two
new scalar divergence declarations were separately checked with `#print
axioms`; they depend only on `propext`, `Classical.choice`, and `Quot.sound`.
