# Finster causal-fermion interview: epistemic compilation

## Provenance and source scope

The intake is the supplied interview transcript with Felix Finster and the
Google Scholar profile [F7ppNroAAAAJ](https://scholar.google.com/citations?user=F7ppNroAAAAJ&hl=de).
The profile endpoint was not retrievable in this environment, so literature
coverage is a targeted primary-paper set, not a complete bibliography of the
profile. Alexandria ingested 35 arXiv source records into two local retrieval
artifacts (20 papers / 4,151 chunks and 15 papers / 4,379 chunks). Alexandria
output has `retrieval_context_only` authority; its records are navigation and
source-digest evidence, not Lean proof evidence.

The selected primary sources include [the causal-variational framework](https://arxiv.org/abs/0811.2666),
[the CFS introduction](https://arxiv.org/abs/1102.2585), [discrete spacetimes,
causation, and finite propagation speed](https://arxiv.org/abs/1812.00238),
[the continuum limit](https://arxiv.org/abs/1605.04742), [the causal action and
surface-layer integrals](https://arxiv.org/abs/1711.07058), [the elementary CFS
introduction](https://arxiv.org/abs/1908.08451), [classical gravity and
beyond](https://arxiv.org/abs/2109.05906), [baryogenesis](https://arxiv.org/abs/2111.05556),
[the Standard Model and octonions](https://arxiv.org/abs/2403.00360), [effective
collapse](https://arxiv.org/abs/2405.19254), and [a collapse mechanism without
heating](https://arxiv.org/abs/2511.06392). This is a relevant-paper digest,
not a claim that every result of these papers has been formalized.

## Current-checkout evidence

At baseline commit `2348e3b2d2b41d2dfd5b8b603b09916ed561ad07`, the claimed
commit `41f623ce26500388a42a46dfb79ceabe736c4a8d` was not present and the
claimed `lean/InfoGeometry/CausalFermion/` package was absent. The source
search found no CFS-specific owner for local correlation operators, closed
chains, causal action, surface-layer integrals, or the continuum-limit bridge.
The nearby owners do not supply those bridges: `Canonical/DiracSea.lean` is a
finite combinatorial model; `Physics/KreinBornRule.lean` is a finite matrix
readout; and `OperatorAlgebra/BaryonAsymmetryWitness.lean` stores an accounting
identity. Their source comments and types bound their scope.

## Ground-truth finite theorem contract

For finite types `S` and `H`, real matrices
`η : Matrix S S ℝ` and `E F : Matrix S H ℝ`, define

```text
x_E = -(Eᵀ η E)                       : Matrix H H ℝ
P(E,F) = -(E Fᵀ η)                   : Matrix S S ℝ
C(E,F) = P(E,F) P(F,E)               : Matrix S S ℝ
A = Eᵀ η                             : Matrix H S ℝ
B = E Fᵀ η F                         : Matrix S H ℝ
```

The implemented exact claim is `x_E x_F = A B`, `C(E,F) = B A`, followed by
Mathlib's rectangular characteristic-polynomial theorem
`Matrix.charpoly_mul_comm'`:

```text
X^(card S) * charpoly(x_E x_F) = X^(card H) * charpoly(C(E,F)).
```

This retains matrix multiplication order and both carrier dimensions. It does
not assert equality of full spectra when dimensions differ. It does not prove
that the actual CFS operator class, spin form, or spectral list has been
constructed.

The relevant existing Mathlib owner is
`Matrix.charpoly_mul_comm'` in
`Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`. Repository-near owners
`Algebra/FiniteRankTrace.lean`, `Physics/KreinBornRule.lean`, and
`Canonical/DiracSea.lean` were inspected and do not already state the finite
rectangular CFS bridge.

## Formalization dependency poset

This is a poset of prerequisites for formalization, **not** the causal
separation relation of a causal fermion system. CFS spectral separation is
symmetric in its two spacetime points. The separately defined future/past
orientation uses additional data; the CFS account notes that the resulting
ordering need not be transitive or defined for every causally separated pair
([causal structure](https://causal-fermion-system.com/theory/physics/causal-structure/)).
Neither relation should be identified with this task-dependency graph.

Arrows below are theorem dependencies only where the corresponding definitions
or implications are explicit. Dashed/open edges are research targets, not
proved arrows.

```mermaid
flowchart TD
  FiniteEval[Finite matrices E, F, and arbitrary η] --> Corr[Algebraic local-correlation matrices]
  FiniteEval --> Kern[Two-point kernels]
  Corr --> Fact[AB and BA factorizations]
  Kern --> Fact
  Fact --> Charpoly[Dimension padded characteristic polynomial identity]
  ComplexEval[Complex E, F, and Hermitian η] --> ComplexCorr[Complex local correlations]
  ComplexCorr --> SpinRange[Actual image submodule and induced Hermitian pairing]
  SpinRange -->|assuming orthogonal range projection| ProjectedKernel[Range-compressed CFS kernel]
  ProjectedKernel --> PairingAdjoint[Endpoint pairing-adjoint law]
  ProjectedKernel --> IntrinsicClosedChain[Composition on the actual range carrier]
  IntrinsicClosedChain -->|Hermitian second endpoint| ProjectedProduct[π_E x_F x_E on range x_E]
  IntrinsicClosedChain --> RangeRoots[Characteristic roots on range x_E with multiplicity]
  RangeRoots --> PaddedRangeRoots[Zero padding to length N at least card S]
  ComplexEval --> ComplexKern[Complex two-point kernels]
  ComplexKern -. identify full-carrier and range-compressed maps .-> ProjectedKernel
  ComplexCorr --> ComplexFact[Complex AB and BA factorizations]
  ComplexKern --> ComplexFact
  ComplexFact --> ComplexCharpoly[Complex padded characteristic-polynomial identity]
  ComplexKern --> ClosedChain[Finite complex closed chain on Fin 2n]
  ClosedChain --> RootMultiset[Characteristic roots with algebraic multiplicity]
  RootMultiset --> RootVariance[Uncorrected root-modulus variance]
  RootVariance --> FiniteSpace[Zero variance iff all root moduli agree]
  ClosedChain --> SymmetricKernel[Endpoint-symmetric closed-chain spectral functional]
  RootMultiset --> SymmetricKernel
  RootMultiset --> FiniteKappa[Finite 2n-entry pointwise κ-Lagrangian]
  FiniteKappa --> FiniteAction[Finite weighted double-sum action analogue]
  SiteWeights[Finite nonnegative site weights] --> FiniteAction
  SiteWeights --> AtomicMeasure[Finite atomic measure on the site type]
  AtomicMeasure --> AtomicSupport[Support equals positive-weight sites under explicit discrete topology]
  AtomicMeasure --> BochnerSum[Bochner integral equals the weighted finite sum]
  BochnerSum --> IteratedAction[Iterated integral equals the finite action]
  FiniteAction --> IteratedAction
  SymmetricKernel --> FiniteVariation[Exact finite quadratic variation]
  FiniteAction --> FiniteVariation
  FiniteVariation --> Stationary[Constant-potential, zero-mass stationary identity]
  FiniteVariation --> PotentialCharacterization[Finite stationary coefficient iff constant potential]
  FiniteVariation --> LinewiseFermat[Linewise local minimum implies stationary coefficient]
  PotentialCharacterization --> LinewiseFermat
  FiniteAction --> BoundaryKKT[Simplex boundary KKT: potential above average; equality on support]
  FiniteVariation --> BoundaryKKT
  Hermitian[Finite Hermitian matrix] --> SpectralFactor[Operator-dependent spectral-sign factorization]
  SparseRows[Optional row assignment for each spectral column] --> SparseGram[Diagonal Gram formula from occupied-slot injectivity]
  Inertia[Positive and negative eigenvalue counts ≤ n] --> SlotEmbedding[Positive and negative supports embedded in separate Fin n blocks]
  SlotEmbedding --> SparseRows
  SparseGram --> FixedSignature[Fixed (n,n) finite CFS evaluation factorization]
  SpectralUnitary[Finite Hermitian spectral theorem] --> FixedSignature
  Inertia --> FixedSignature
  FixedSignature -. finite carrier only; Hilbert measure and analytic CFS data remain open .-> CFSFrame[General CFS realization]
  Weights[Finite real weight list] --> Lagrangian[Pairwise-square Lagrangian]
  Lagrangian --> Positivity[Nonnegativity and equal-weight zero criterion]
  Lagrangian --> KappaZero[For κ positive, corrected action vanishes exactly on zero weights]
  RangeSpectrum[Finite intrinsic range-chain roots] --> FullFiniteSpectrum[Full S-carrier roots with padded zeros]
  FullFiniteSpectrum --> Moduli[Finite real root-modulus multiset]
  Moduli --> FiniteAction[Finite κ-corrected closed-chain action]
  Charpoly -. general Hilbert-space CFS roots and multiplicities remain open .-> SpectralList[General CFS spectral modulus list]
  SpectralList -.-> Weights
  Lagrangian -. actual eigenvalue list plus κ constrained variations .-> EL[Euler-Lagrange equations]
  EL -. continuum expansion and error control .-> Limits[Dirac-Maxwell / Einstein-Dirac limits]
  EL -. stochastic assumptions and effective dynamics .-> Collapse[Born-compatible collapse model]
  SectorAnsatz[Vacuum-sector ansatz; chiral asymmetry is input] -. conditional sector and chirality hypotheses .-> SM[Gauge and generation results]
  EL -. corrected Dirac equation and cosmology .-> Baryo[Baryogenesis rate]
```

The upstream CFS representation uses complex Hilbert and spin-space data. No
map from that representation to the arbitrary real matrices in this finite
module is implemented; establishing such a representation is separate open
debt, not an edge in the proved dependency graph.

## Claim status ledger

| Interview claim | Status in this checkout |
|---|---|
| Evaluation operators, kernels, closed-chain factorization | Finite real-matrix fragment is formalized in `FiniteOperatorKernel.lean`. |
| Finite-dimensional operator-class fragment | `FiniteOperatorClass.lean` defines Hermitian complex matrices with positive/negative eigenvalue-count bounds, proves rank at most `2n`, and constructs the zero matrix inhabitant. `FiniteAdmissibleOperatorClosedness.lean` proves that this admissible subset is closed by identifying positive/negative root counts with Hermitian inertia and using multiplicity-preserving root subsequences. The full subtype remains unbounded, so compact-parameter minimization does not apply directly. Later action coercivity, trace-moment closure, and lower semicontinuity establish full-subtype minimizer existence for the finite `κ = 1` action under a feasible real-trace constraint; `FiniteFullSubtypeTraceMinimizer.lean` proves feasibility exactly for `n > 0` and (`d > 0` or target `τ = 0`). The infinite-dimensional Hilbert-space class and its universal measure remain open. |
| Hermitian local-correlation factorization | `FiniteHermitianFactorization.lean` first represents every finite Hermitian matrix as `-Eᴴ η E` with an operator-dependent diagonal involution. It now also proves the fixed `(n,n)` signature theorem: from positive and negative eigenvalue counts `≤ n`, it assigns nonzero eigenmodes injectively to separate `Fin n` row blocks, leaves zero modes unoccupied, proves the packed Gram matrix is `-diag(λ)`, and transports it through Mathlib's spectral unitary. The resulting evaluation map has carrier `Fin (2*n) × Fin d`. The fixed spin form is proved Hermitian and involutive, and its definition has `n` entries of each sign. The theorem `exists_admissible_fixed_signature_factorization` consumes the existing `admissibleOperator` predicate directly. This is finite-dimensional complex matrix algebra; it is not the infinite-dimensional CFS Hilbert-space representation theorem. |
| Admissibility of local correlations | `balancedLocalCorrelation_admissible` now proves that every finite complex evaluation map with the fixed balanced `(n,n)` spin form yields an `admissibleOperator n`. Its proof bounds the positive and negative eigenvalue counts separately by restricting to their spectral subspaces and showing the corresponding `Fin n` Gram blocks are injective. Because the local correlation is `-Eᴴ η E`, the positive eigenspace is controlled by the negative `η` block and vice versa. `balancedLocalCorrelation_rank_le_spinDimension` remains the weaker rank bound, and `balancedLocalCorrelation_admissible_zero_spin` remains a direct proof of the degenerate case. The separate converse theorem `exists_admissible_fixed_signature_factorization` still starts from an already admissible operator. This closes the finite complex matrix inertia gap only; the infinite-dimensional CFS Hilbert-space representation and measure/support construction remain open. |
| Intrinsic finite spin space and pairing | `FiniteSpinSpace.lean` defines the actual range submodule of a complete complex inner-product space operator and the restricted form `-⟪u, A v⟫`. For self-adjoint `A`, `finiteSpinPairing_hermitian` proves Hermitian symmetry and `finiteSpinPairing_nondegenerate` proves nondegeneracy on `range A`, using the ambient positive inner product. The induced form itself is not claimed positive. The owner now bridges native complex matrices to continuous operators on `EuclideanSpace ℂ ι` using `Matrix.toEuclideanLin`; a Hermitian matrix gives a self-adjoint operator, and finite dimensionality supplies completeness and the ambient orthogonal projection on its actual range. |
| Range-compressed two-point kernel | `FiniteSpinSpace.lean` defines `finiteProjectedKernel A B : range B →L range A` by applying `B` and then the ambient Hilbert orthogonal projection onto `range A`. It proves the representative formula, projection identities, the coincident-endpoint identity `finiteProjectedKernel A A u = A u`, and the endpoint law `b_A(P_{AB}u,v)=b_B(u,P_{BA}v)` when `B` is self-adjoint. Matrix wrappers instantiate the same construction on actual finite matrix ranges. In particular, `finiteEvaluationProjectedKernel` uses the ranges of the finite local-correlation matrices from `FiniteComplexKernel.lean`; its endpoint law needs only Hermiticity of the second local-correlation operator, with a corollary from a Hermitian spin form. This is separate from the existing algebraic `complexKernel η E F` on its full `S` carrier; no map identifying those carriers or kernels is proved. |
| Intrinsic range-space closed chain | `FiniteSpinSpace.lean` composes `P_AB` after `P_BA` as `finiteSpinClosedChain` on `range A`. It proves the representative formula `π_A B π_B A`; if `B` is self-adjoint, `B π_B = B`, so the formula reduces to `π_A B A`. For Hermitian `η`, the evaluation specialization applies this result to the local-correlation matrices and acts on the actual range of `x_E`. The operator and carrier are not identified with the older `S`-carrier `complexClosedChain`; the subsequent spectrum bridge proves their characteristic-root multisets agree after padding. |
| Intrinsic range-space spectrum and padding | `FiniteSpinSpectrum.lean` defines the algebraic spectrum of a finite-dimensional complex-linear endomorphism as `LinearMap.charpoly.roots`, proves root cardinality equals `finrank`, and identifies the matrix specialization with the existing `algebraicSpectrum`. It proves `finrank (range x_E) ≤ card S` by factoring `x_E` through the evaluation carrier, so the intrinsic spectrum can be padded to length `card S`. `FiniteSpinSpectrumBridge.lean` then proves, for Hermitian `η`, equality of this padded multiset with the full `S`-carrier `complexClosedChain` roots. On `Fin d`, it transports the roots through complex norm to `algebraicSpectrumModuli`, retaining multiplicities and padded zeros. This is finite complex matrix spectral data; it does not establish a general Hilbert-space CFS spectral list. |
| Support spacetime for finite empirical measures | `FiniteMeasureSpacetime.lean` defines `finiteCausalSpacetime μ` as the native topological support of a supplied probability measure on `FiniteCFSOperator n d` and proves it closed, nonempty, and conull. For a finite empirical probability pushforward, it proves that this support is exactly the image of positive-weight operator sites. On a common finite source family, a strictly interior convex mixture of two ensembles has support equal to the union of the endpoint supports. It constructs second countability of the finite matrix carrier and inherits it on the admissible subtype, which supplies the Lindelöf hypothesis for Mathlib's support results. This formalizes support for supplied finite-dimensional measures; it does not construct or select a physical CFS measure. |
| CFS measure selection and full measure-space minimizer | A compact-parameter result is formalized in `FiniteCompactMeasureMinimizer.lean` and `FiniteCompactMeasureKKT.lean`: for a continuous map from a compact Hausdorff parameter space into the finite admissible operator subtype, the real intrinsic pair-action energy has a probability-measure minimizer; each such minimizer satisfies the pointwise potential inequality, equality almost everywhere, and equality on the measure support. `FiniteFullSubtypeMeasureKKT.lean` gives a conditional full-subtype first-variation theorem for compactly supported minimizers among compactly supported probability measures. Separately, `FiniteFullSubtypeTraceMinimizer.lean` now proves existence of a possibly noncompactly supported global minimizer for the finite `κ = 1` action under a real-trace constraint, whenever `n > 0` and (`d > 0` or the target trace is zero). The KKT owner does not yet derive a multiplier or pointwise variational inequality for this trace-constrained minimizer. The carrier `FiniteCFSOperator n d` consists of admissible complex matrices, despite the real-valued kernel and energy. Identifying the real energy with the ENNReal action requires `n > 0` and `κ ≥ 0`; the closed-chain action interpretation is likewise only established in the positive-spin range. No continuum Euler--Lagrange theorem is claimed. |
| Finite spectral-weight Lagrangian | `FiniteSpectralAction.lean` defines the pairwise-square functional for an explicit finite real list and proves nonnegativity, the equal-weight zero criterion, and κ-term nonnegativity. It now also proves that for `κ > 0`, the corrected functional vanishes exactly on the zero list, without requiring entries to be nonnegative. Constant nonzero entries provide a checked boundary: the uncorrected variance is zero while the corrected functional is strictly positive. |
| Generic complex matrix roots | `FiniteAlgebraicSpectrum.lean` uses Mathlib's characteristic-polynomial root multiset, preserving algebraic multiplicity, and proves its cardinality is the full matrix dimension `d`. It proves every such multiset can be enumerated as a `Fin d` tuple without losing repetitions; the chosen enumeration is noncomputable and is not asserted continuous. It also recovers the monic characteristic polynomial as the finite product over that enumerated root multiset. The owner proves continuity of each fixed characteristic-polynomial coefficient, specializes Mathlib's one-sided root-approximation theorem, proves the variance, first root-modulus moment, and second root-modulus moment formulas on tuples, and proves the finite variance equals second moment minus squared first moment divided by `d` for `d > 0`. `FiniteAlgebraicSpectrumCompactness.lean` proves multiplicity-preserving subsequence extraction and continuity of all three matrix root functionals. Each is Borel measurable on the finite matrix carrier. The generic variance remains normalized by `d`; it is not itself the CFS functional. |
| Finite spacelike spectral criterion | `FiniteSpectralSeparation.lean` defines `finiteMatrixSpacelike A` by equality of the moduli of every pair of characteristic roots and proves this is equivalent to zero `matrixRootModulusVariance`, for every finite dimension including `d = 0`. The variance sums retain root multiplicities; spacelikeness is a finite spectral classification only and supplies no time orientation or causal order. The result concerns the uncorrected variance, not the κ-corrected action. |
| Finite complex evaluation and closed-chain Lagrangian | `FiniteComplexKernel.lean` uses conjugate-transpose evaluation maps, proves the complex `AB`/`BA` factorization and padded characteristic-polynomial identity, and defines a pointwise κ-corrected Lagrangian on a spin carrier of dimension `2n`. Its characteristic-root multiset has `2n` entries with algebraic multiplicity. `FiniteKappaActionBridge.lean` proves that this action is the pairwise-square variance plus κ correction of the padded intrinsic range-chain modulus multiset, under Hermitian `η`. This is not integrated against a measure. |
| Finite weighted action analogue | `FiniteDiscreteAction.lean` integrates the pointwise finite κ-Lagrangian by an explicit finite double sum with site weights. It proves nonnegativity for nonnegative weights, vanishing for the zero weight function, and quadratic scaling under weight rescaling. This is a finite discrete sum, not a measure-theoretic CFS action, constrained minimization theorem, or continuum variational principle. |
| Finite atomic measure bridge | `FiniteActionMeasure.lean` builds a native `Measure` from certified nonnegative weights on a finite measurable site type, proves its total mass, singleton masses, and probability-measure specialization under unit total weight, and proves the single Bochner integral equals the weighted finite sum. With explicit topological and discrete-topology instances, its support is exactly the positive-weight sites. It also pushes that measure through any measurable map into a T1 target whose open sets are measurable, proving the target support equals the image of the positive-weight sites; collisions aggregate nonnegative atom masses. This can be instantiated with the native complex local-correlation map into the complex matrix carrier when its measurability is supplied. It does not prove that correlations satisfy finite CFS operator-class inertia bounds or select a physical measure. `FiniteCFSMeasureAction.lean` defines the extended `ENNReal` product-measure action on the admissible subtype for supplied S-finite measures, proves its Tonelli iterated-integral representation and endpoint-swap symmetry, and handles all spin bounds. It proves the exact source-indexed double-sum formula for finite weighted atomic operator measures and identifies that extended action exactly with `ENNReal.ofReal` of the existing real-valued finite admissible action. These finite empirical bridges do not establish a continuum CFS action. |
| Finite action variation and minimizer existence | `FiniteActionVariation.lean` derives symmetry of the finite bilinear form from endpoint symmetry, an exact quadratic perturbation identity, and cancellation of its linear term when the finite potential is constant and the signed direction has zero total mass. It proves the converse: on a finite nonempty site type, the first-variation coefficient vanishes for every zero-total-mass direction iff the potential is constant. It derives the directional derivative and applies Mathlib's Fermat theorem to linewise local minima. The probability simplex is compact, the finite action is continuous in the weights, and `exists_finiteDiscreteCausalAction_minimizer` constructs a global minimizer for any nonempty finite site set. `exists_finiteDiscreteCausalAction_minimizer_boundaryKKT` supplies the boundary potential condition at such a minimizer. A sufficiency theorem proves that this boundary inequality implies global minimality when the quadratic action is nonnegative on every zero-total-mass signed direction; this conditional positive-semidefiniteness hypothesis is explicit and is not inferred from pointwise kernel nonnegativity. On the simplex interior, a constrained local minimum gives a globally constant potential. `FiniteCFSMeasureAction.lean` transports this minimum to the extended action on native probability measures induced by that same finite site family. `FiniteCompactMeasureKKT.lean` proves the compact-parameter first variation directly: the potential is everywhere at least the energy and equals it almost everywhere for any global minimizing probability measure; continuity upgrades the latter to equality on the parameter measure's support. `FiniteFullSubtypeMeasureKKT.lean` proves the analogous pointwise inequality and almost-everywhere equality on the full admissible operator subtype, conditional on compact support and minimizing among compactly supported probability measures, then upgrades equality to the full support using a compact-support parametric-integral continuity argument for positive spin bound. Full-subtype trace-constrained minimizer existence is established later using action coercivity and moment closure; neither KKT result supplies the trace multiplier or a continuum variational principle. |
| General CFS Lagrangian from Hilbert-space closed-chain eigenvalues | The finite complex evaluation model now has a proved range-to-full-chain root bridge and an action identity. Open: no map from the general Hilbert-space CFS operator product/spin-space construction to this finite model, nor a general Hilbert-space spectral multiplicity and zero-padding theorem, has been formalized. |
| Surface-layer inner product and Born rule | Open: existing finite `KreinBornRule` is not the surface-layer construction or measurement theorem. |
| CFS Euler–Lagrange equations and minimizers | The finite-dimensional measure action and full-subtype trace-constrained minimizer exist under the hypotheses recorded above. A trace-constrained multiplier/pointwise KKT theorem, the infinite-dimensional measure/action, and the continuum Euler–Lagrange principle remain open. |
| Dirac–Maxwell / Einstein–Dirac continuum limits | Open: no CFS asymptotic construction or error-controlled limit bridge found. |
| Chirality and sector assumptions | Conditional in the source literature; the interview explicitly says chiral asymmetry is input. |
| Collapse model | The literature reports a nonrelativistic effective result with stochastic/nonlinear corrections and Born-compatible collapse. Not formalized here. |
| Heating / energy conservation | The interview describes this analysis as preliminary. The later [no-heating paper](https://arxiv.org/abs/2511.06392) treats higher-order Planck-scale corrections; no unrestricted exact conservation claim is formalized here. |
| Baryogenesis | Proposed mechanism and ongoing rate calculation; no physical prediction theorem formalized. |
| Quantum gravity / graviton | Explicit open debt in the interview; no theorem claimed. |

The intrinsic range-pairing and projected-kernel results are further proved
bridges: the former uses the actual image carrier and proves nondegeneracy
from self-adjointness, not from the fixed-signature factorization; the latter
uses the positive ambient Hilbert projection. The finite matrix specialization
uses the actual Euclidean carrier and derives its projection from
finite-dimensional completeness. The endpoint pairing-adjoint law is proved
for the range-compressed kernel, including local-correlation operators when
the spin form is Hermitian. Composing the two range kernels gives the
intrinsic closed chain on `range x_E`, with an exact projected representative
formula and a self-adjoint simplification. The later finite spectrum bridge
proves equality of characteristic-root multisets between the intrinsic chain
and the full `S`-carrier chain under Hermiticity; it does not identify these
operators as maps on the same carrier. The fixed `Fin (2*n)` factorization
carrier is still not identified with `range A`, and the full-carrier
`complexKernel` is still not identified with the range-compressed CFS kernel.
Those carrier/kernel identifications remain open obligations.

The formalization does not convert an interview assertion into a hypothesis
field and then label the resulting projection as a derivation. It promotes
only the finite matrix identities, the finite Hermitian inertia/rank fragment,
the generic characteristic-root multiplicity result, and the explicit-list
spectral results above, together with the finite weighted action analogue.
For finite Hermitian matrices in the declared inertia class, it now also proves
representability using a fixed balanced spin form, with packed Gram entries
and spectral-unitary transport checked in Lean. The infinite-dimensional CFS
Hilbert-space representation and measure, physical selection of spacetime
support, infinite-dimensional constrained minimizers, surface-layer/Born-rule
results, continuum limits, and physical claims in the interview remain
separate open obligations. Finite-dimensional full-subtype trace-constrained
minimizers are established later in this report.
Further modules must have exact source-backed theorem contracts and should
reuse the named existing owners only after proving carrier maps and
compatibility laws.

## Finite matrix spin-space verification record

The current matrix specialization is in `FiniteSpinSpace.lean`. It realizes
`Matrix ι ι ℂ` on `EuclideanSpace ℂ ι`, takes the actual range submodule, and
derives its orthogonal projection from finite-dimensional completeness. The
new evaluation specialization uses the ranges of
`complexLocalCorrelation η E` and proves the endpoint pairing-adjoint law.
The carrier distinction above is confirmed by a bounded source search: the
range-compressed CFS kernel acts on subspaces of the `H` carrier, whereas
`complexKernel η E F` is an `S × S` matrix. No canonical equivalence or
intertwiner was found. A scalar calculation (`S = H = Fin 1`, `η = 1`,
`E = 2`, `F = 3`) gives projected-kernel coefficient `-9` and algebraic
kernel coefficient `-6`; this is a candidate counterexample to literal
identification, not yet a Lean theorem. Any future bridge must state a
different transported operator and prove its carrier map and compatibility.

For this tranche, the final source was checked in a worktree based on
revision `2348e3b2d2b41d2dfd5b8b603b09916ed561ad07`, using Lean 4.34.1 and
the pinned Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The
exact validation commands were:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

The direct checks, warnings-as-errors build, strict screener, staged gate, and
cached whitespace check passed. The audited theorems depend only on
`propext`, `Classical.choice`, and `Quot.sound`. The OpenGauss CLI command
`python3 tools/infra/opengauss_cli.py review lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean --gate GATE_4 --verify-kernel`
did not complete after static preflight and was interrupted (exit 130); it is
not counted as a pass. The exact finite-matrix scope received an independent
A-A source review and QA-A rerun; QA-A disposition is
`ACCEPTED_WITH_LIMITED_SCOPE`. These checks do not close the carrier bridge or
any infinite-dimensional, measure-theoretic, continuum, or physical debt
listed above.

## Intrinsic closed-chain extension verification

The next finite theorem layer defines the closed chain as the composition
`P_AB ∘ P_BA` on `range A`. The exact representative is
`π_A B π_B A`; for self-adjoint `B`, projection removal gives `π_A B A`.
The evaluation specialization applies this to the actual local-correlation
operators on `EuclideanSpace ℂ H`. A later theorem proves equality of the
intrinsic and full-chain characteristic-root multisets under Hermiticity, but
does not identify the operators as the same endomorphism or identify their
carriers.

The integrated owner was checked with:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteSpinSpace.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

The owner check passed, the warnings-as-errors module build passed (3542
jobs), the axiom audit passed with only `propext`, `Classical.choice`, and
`Quot.sound` for all audited declarations, and strict screening reported zero
traps. An independent A-A reviewed the candidate and the integrated theorem
diff with `PASS`. QA-A independently reran the owner check, warnings-as-errors
build, axiom audit, strict screener, cached whitespace check, and strict
staged proof-proxy gate on the final staged source snapshot; all passed, with
disposition `ACCEPTED_WITH_LIMITED_SCOPE`. At that intermediate checkpoint,
the spectral map to the full `S`-carrier, measure/action, continuum, and
physical claims remained open; later sections record the finite bridge added
afterward.

## Intrinsic range-spectrum extension verification

The new finite spectral step is in `FiniteSpinSpectrum.lean`. Its carrier is
the native submodule `finiteEvaluationSpinSpace η E`, and its endomorphism is
the actual `finiteEvaluationClosedChain η E F`. The characteristic roots
retain algebraic multiplicity. The exact range-dimension bound is proved from
`complexLocalCorrelation η E = (-(Eᴴ * η)) * E` and Mathlib's native matrix
rank lemmas, so no rank hypothesis is needed to pad to any `N ≥ card S`. For
`S = Fin (2*n)`, the theorem gives exactly `2*n` roots after zero padding. The
later `FiniteSpinSpectrumBridge.lean` owner now proves root transport to
`complexClosedChain` under the explicit Hermiticity hypothesis.

The source checks performed for this extension were:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteSpinSpectrum.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteSpinSpectrum.lean --strict
```

The direct owner check and warnings-as-errors module build passed. The Lean
dependency audit reports only `propext`, `Classical.choice`, and `Quot.sound` for
the seven new audited theorems. The strict screener reported zero traps. The
build also emitted the observed repository warning that the local
`LeanArchitect` dependency has changes; the selected target still built
successfully. Independent QA-A acceptance for the final bridge is recorded in
the final verification section below.

## Full finite closed-chain root bridge

`FiniteSpinSpectrumBridge.lean` closes the finite spectral gap. For finite
index types `S` and `H`, complex matrices `η`, `E`, and `F`, and the explicit
hypothesis `η.IsHermitian`, the roots of the intrinsic closed-chain
endomorphism on `range (complexLocalCorrelation η E)`, padded to `card S`,
equal the roots of the full `S`-carrier matrix `complexClosedChain η E F`.
Equality is of `Multiset ℂ`, so algebraic multiplicities, including the zero
roots, are retained. The proof uses the actual range restriction, the
rectangular `AB`/`BA` characteristic-polynomial identity, and cancellation of
the common polynomial power. The canonical `Fin d` corollary identifies the
result with the repository's existing `algebraicSpectrum` API.

For `S = Fin d`, the bridge also proves that mapping the padded intrinsic
roots by complex norm gives exactly `algebraicSpectrumModuli` of the full
closed-chain matrix. Thus the real modulus list consumed by the existing
finite spectral action is now connected to the range-chain roots, with the
same multiplicity and zero padding. This is a list-level input bridge; it does
not by itself introduce a new action functional or derive the continuum CFS
action.

`FiniteKappaActionBridge.lean` proves that, for the usual carrier `Fin (2*n)`,
the existing `finiteClosedChainKappaLagrangian` equals the explicit pairwise
square double sum and κ correction computed from the padded intrinsic
range-chain modulus multiset. The proof uses the root-to-modulus transport and
the actual multiset cardinality, preserving every multiplicity and padded zero.
This closes the finite spectral-action input bridge. It remains a finite
complex-matrix theorem, not an infinite-dimensional CFS spectral theorem; the
measure-theoretic variational principle, continuum limits, and physical claims
remain open. No time-orientation or causal-order theorem follows from this
finite spacelike criterion.

`FiniteSpectralSeparation.lean` also proves that the uncorrected root-modulus
variance is zero exactly when all characteristic-root moduli agree. This
finite spacelike predicate is defined on the root multiset, and the proof
handles `d = 0` separately. It does not characterize the κ-corrected action
and does not construct an arrow of time or causal order.

In `FiniteSpectralAction.lean`, positive `κ` has a distinct zero set: the
corrected functional vanishes exactly when every entry is zero, even for
arbitrary signed real entries. A constant nonzero list is the checked witness
that the uncorrected variance can vanish while the corrected functional is
strictly positive.

`FiniteKappaZeroBridge.lean` connects the positive-κ zero-set theorem to the
actual finite closed-chain action. For Hermitian `η` and `κ > 0`, that action
vanishes exactly when every member of the zero-padded intrinsic range-chain
characteristic-root multiset has zero complex norm. The theorem includes
`n = 0`, where the padded multiset is empty. This is a finite spectral claim;
zero characteristic roots do not imply that the closed-chain operator itself
is zero, as the nilpotent counterexample above illustrates.

## Finite spectral/action bridge verification

The final finite bridge sources are `FiniteSpinSpectrumBridge.lean`,
`FiniteKappaActionBridge.lean`, `FiniteKappaZeroBridge.lean`,
`FiniteSpectralSeparation.lean`, and the updated `FiniteSpectralAction.lean`.
The root and action bridge results require
`η.IsHermitian`; the action identity uses the standard `Fin (2*n)` spin index.
It expresses the existing pointwise finite κ-action directly through the
padded intrinsic range-chain modulus multiset, with denominator
`2 * μ.card`. No positive-dimension assumption is added to the identity or
the finite spacelike variance criterion.

The final checks used Lean 4.34.1 and the pinned Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteKappaActionBridge.lean
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteSpectralSeparation.lean
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteSpectralAction.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteSpinSpectrumBridge.lean lean/InfoGeometry/CausalFermion/FiniteKappaActionBridge.lean lean/InfoGeometry/CausalFermion/FiniteSpectralSeparation.lean lean/InfoGeometry/CausalFermion/FiniteSpectralAction.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteSpinSpectrumBridge.lean lean/InfoGeometry/CausalFermion/FiniteKappaActionBridge.lean lean/InfoGeometry/CausalFermion/FiniteSpectralSeparation.lean lean/InfoGeometry/CausalFermion/FiniteSpectralAction.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteSpinSpectrumBridge.lean lean/InfoGeometry/CausalFermion/FiniteKappaActionBridge.lean lean/InfoGeometry/CausalFermion/FiniteSpectralSeparation.lean lean/InfoGeometry/CausalFermion/FiniteSpectralAction.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

All checks passed. The build completed 3546 jobs and emitted the existing
local-changes warning for `.lake/packages/LeanArchitect`. The audited new
declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The strict screener found zero traps. Independent A-A passed, and a distinct
QA-A reran the locked build, axiom audit, strict screener, and staged gate on
the matching staged/worktree snapshot, with disposition
`ACCEPTED_WITH_LIMITED_SCOPE`. The full repository build and analytic or
physical CFS claims are not certified by these targeted checks.

## Positive-κ closed-chain zero-set bridge verification

`FiniteKappaZeroBridge.lean` proves the finite equivalence between vanishing
of the κ-corrected closed-chain action and zero norm for every root in the
padded intrinsic range-chain multiset. The theorem requires `η.IsHermitian`
and `0 < κ`; it covers `n = 0` by proving the padded multiset is empty. It
does not infer that the operator vanishes.

The final integrated checks used the pinned Lean and Mathlib revisions above:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteKappaZeroBridge.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteKappaZeroBridge.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteKappaZeroBridge.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteKappaZeroBridge.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

The direct check passed. The warnings-as-errors module build completed 3547
jobs, with the observed local-changes warning for `.lake/packages/LeanArchitect`.
The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`;
the strict screener found zero traps; the staged proof-proxy gate and cached
whitespace check passed. Independent A-A and QA-A dispositions are recorded
after the final staged-snapshot review. This theorem is finite and conditional;
the infinite-dimensional or continuum action, continuum limit, and physical
claims remain open.

## Finite stationarity/potential converse

`FiniteActionVariation.lean` now proves that on a finite nonempty site type,
the bilinear first-variation coefficient vanishes for every signed direction
of total mass zero if and only if the finite potential is constant. The
converse tests the direction `Pi.single x 1 - Pi.single x₀ 1`, which compares
the potential at two sites. Together with the existing constant-potential
implication, this is a complete finite-dimensional characterization of the
stationarity coefficient. It does not impose nonnegativity on the perturbed
weights or assert a sign for the quadratic variation, and it is not the
measure-theoretic CFS Euler–Lagrange theorem.

A bounded `repo-owned` search across the CFS owners and related potential or
stationarity declarations found the existing constant-potential implication
but no converse for this finite CFS bilinear form. This is a bounded search,
not a claim that no equivalent result exists anywhere in the repository.

The converse was checked in the existing finite-variation owner with the
pinned Lean 4.34.1 / Mathlib revision:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

## Finite simplex variational conditions

`FiniteActionVariation.lean` defines the real line restriction
`finiteDiscreteCausalActionAlong`. The exact quadratic variation identity
proves its derivative at zero is twice the bilinear first-variation
coefficient. Mathlib's `IsLocalMin.hasDerivAt_eq_zero` then shows that if
every zero-total-mass affine direction has a local minimum at zero, the
finite potential is constant. The conclusion also uses the existing
stationarity/potential equivalence.

The linewise result is now connected to a constrained finite simplex minimum.
`finiteProbabilitySimplex` is defined as the function-valued range of
Mathlib's native `Convexity.StdSimplex` weights, and
`mem_finiteProbabilitySimplex_iff` records its nonnegative, unit-mass
characterization. The theorem
`finiteProbabilitySimplex_affineLine_feasible_near_zero` proves that a
strictly positive weight vector remains in this simplex along each zero-mass
affine line on a neighborhood of zero. Restricting `IsLocalMinOn` by the
continuous line map then supplies the premise of
`finiteDiscreteCausalPotential_eq_const_of_linewise_localMin`.

Thus `finiteDiscreteCausalPotential_eq_const_of_simplex_localMin` proves:
for the finite complex-matrix discrete action, a local minimum on the
nonnegative normalized simplex at a strictly positive weight has constant
finite potential. This is only a finite-dimensional constrained result. It
does not cover boundary minimizers (the two-sided directions may be infeasible)
or the measure-theoretic CFS Euler–Lagrange theorem. A bounded source search
also found the repository's `Probability/AitchisonFinite.lean` positive-simplex
pattern; the theorem here uses the more general finite site type and the native
Mathlib simplex weight carrier.

At a boundary minimum, the correct conclusion is weaker. The theorem
`finiteDiscreteCausalPotential_boundaryKKT` follows the feasible segment from
the minimizing weight vector to each simplex vertex. Its one-sided derivative
gives

```text
weightedAverage(potential) ≤ potential(j)       for every site j
potential(i) = weightedAverage(potential)       whenever weight(i) > 0
```

The second statement follows because all weighted gaps are nonnegative and
their weighted sum is zero. No sign hypothesis on `κ` or positivity assumption
on the point-pair kernel is used for this first-order condition. At a boundary
point, the potential need not be globally constant: the zero-weight sites may
have strictly larger potential. For the two-site symmetric kernel
`[[0, 1], [1, 0]]` and weights `(1, 0)`, the potential is `(0, 1)` and its
weighted average is `0`, so the KKT inequalities
hold with strict inequality at the unoccupied site. This is a generic
finite-kernel witness; it has not been realized as a kernel induced by the
finite CFS spectral construction. It explains why the interior theorem's
global constancy proof cannot be extended to boundary minima without further
structure. The result remains a finite discrete condition and does not establish
the measure-theoretic CFS Euler--Lagrange theorem.

`FiniteCompactMeasureKKT.lean` adds a distinct compact-parameter theorem for the
real intrinsic finite pair-action kernel. Its site carrier is
`FiniteCFSOperator n d`, a subtype of complex matrices; “real” describes the
kernel values and Bochner energy. Given a compact Hausdorff space `X`, a
continuous map from `X` into this carrier, and a global minimizer among
`ProbabilityMeasure X`, mixing the minimizer with a Dirac probability proves
`energy ≤ potential(x)` for every `x`. Fubini gives that the potential gap has
integral zero; nonnegativity then proves `potential = energy` almost everywhere
with respect to the minimizing measure. This first-variation theorem itself
has no sign condition on `κ`. Identifying its real energy with the repository's
ENNReal measure action requires `n > 0` and `κ ≥ 0`; interpreting the kernel as
the padded closed-chain action also uses the proved positive-spin bridge. The
result minimizes only over measures on the chosen compact parameter space.
Continuity of the potential, proved by the native parametric-integral theorem,
upgrades the almost-everywhere equality to equality at every point of the
parameter measure's support.

`FiniteFullSubtypeMeasureKKT.lean` treats measures directly on the full
admissible operator subtype, which is not assumed compact. Given a compactly
supported probability measure that minimizes the ENNReal action among
compactly supported probability measures, the owner uses the feasible mixture
`(1 - t) μ + t δ_A`. Its support lies in the compact union of `support μ` and
`{A}`. Compact-support integrability identifies the ENNReal action with the
real product-measure energy for the minimizer and each mixture. The exact
quadratic variation then proves the pointwise potential inequality for every
admissible operator, and Fubini gives equality μ-almost everywhere. This is a
conditional theorem for a supplied minimizer; it does not prove that one
exists. For positive spin bound, continuity of the potential follows by
integrating the continuous intrinsic product-root kernel over the compact
support in the second variable; the selected-representative kernel is
identified with that intrinsic kernel by the proved positive-spin action
bridge. Continuity upgrades the almost-everywhere equality to equality at
every point of `support μ`. The zero-spin case follows from the existing
zero-kernel theorem. The support equality remains conditional on compact
support and minimization among compactly supported probabilities.

For the finite discrete action, `finiteDiscreteCausalPotential_boundaryKKT`
is now paired with a sufficiency theorem. If the potential is everywhere at
least its weight-average and the quadratic action is nonnegative on all signed
zero-mass directions, then the candidate weights globally minimize over the
finite probability simplex. The second hypothesis is conditional positive
semidefiniteness of the actual finite CFS kernel; the development does not
derive it from pointwise nonnegativity of the pairwise spectral Lagrangian.

The compact-parameter theorem has no sign condition on `κ`. Identifying its
real energy with the repository's ENNReal measure action requires `n > 0` and
`κ ≥ 0`; interpreting the kernel as the padded closed-chain action also uses
the proved positive-spin bridge. Neither result proves a continuum
Euler--Lagrange theorem.

The latest finite-owner checks for the sufficiency and full-support upgrades
were:

```text
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean -DwarningAsError=true
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteFullSubtypeMeasureKKT.lean -DwarningAsError=true
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean -DwarningAsError=true
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean lean/InfoGeometry/CausalFermion/FiniteFullSubtypeMeasureKKT.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean lean/InfoGeometry/CausalFermion/FiniteFullSubtypeMeasureKKT.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean lean/InfoGeometry/CausalFermion.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteActionVariation.lean lean/InfoGeometry/CausalFermion/FiniteFullSubtypeMeasureKKT.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean lean/InfoGeometry/CausalFermion.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

The strict OpenGauss screener reports zero traps. The native audit includes
the new declarations and prints only the foundational axioms. The repository
build above is targeted to `InfoGeometry.CausalFermion`; it is not a
whole-repository build.

## Empirical actions on admissible finite operators

`FiniteCFSOperator n d` is a subtype of all complex `d × d` matrices satisfying
the Hermitian and two inertia bounds. It is not a finite type, so the existing
finite atomic measure cannot be applied directly to that entire subtype. The
new owner `FiniteAdmissibleAction.lean` instead takes a finite source type `M`
and a family `sites : M → FiniteCFSOperator n d`. For each site it selects the
fixed `(n,n)` evaluation representative given by
`FixedSignatureSlots.exists_admissible_fixed_signature_factorization`.

The contract includes an explicit reconstruction theorem from the selected
representative, a pointwise theorem that the finite κ-corrected closed-chain
Lagrangian is unchanged under any replacement representatives with the same
local-correlation operators, and an iterated-Bochner-integral identity using
the existing finite atomic source measure. Thus the action is a finite
empirical construction on actual inertia-bounded operator sites, and the
evaluation choice does not affect its value. Pushforward support for the
finite source sites is already provided by `finiteAtomicImageMeasure` when its
measurability and target-topology hypotheses are supplied.

The owner `FiniteMeasureSpacetime.lean` now defines the support of any supplied
probability measure on that subtype and proves it closed, nonempty, and
conull. The second-countability instance is derived from the finite matrix
product topology and inherited by the admissible subtype. This does not make
`FiniteCFSOperator n d` itself finite, construct
or select a physical measure on the full subtype, or establish a continuum
CFS action. For positive `n`, `FiniteOperatorPairAction.lean` now proves
Borel measurability of the finite κ-corrected action kernel on the admissible
operator-pair subtype. This uses the pointwise equality with the intrinsic
operator-product kernel; it does not assert measurability of the selected
evaluation representatives. The degenerate `n = 0` case is also covered:
the closed-chain carrier is empty, the padded root multiset and action vanish,
and the selected kernel is Borel measurable. The earlier finite empirical
integral identity still does not construct a measure on the full subtype or
prove a continuum variational principle.
The prior review recorded QA-A disposition `ACCEPTED_WITH_LIMITED_SCOPE` with
a 156-entry CFS axiom audit for that earlier source snapshot. The audit was
later expanded to 203 entries after the spectral continuity and action-kernel
extension, then to 205 entries for the zero-spin closure; current validation
is recorded at the end of this file.

## Characteristic-root perturbation extension

`FiniteAlgebraicSpectrum.lean` also specializes Mathlib's
`Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt` to equal-dimensional
complex matrices. Given a root of `A.charpoly` and a uniform strict bound on
the coefficient differences between `A.charpoly` and `B.charpoly`, the new
theorem `exists_charpoly_root_near_of_coefficients` produces a root of
`B.charpoly` with Mathlib's explicit distance estimate. This establishes
one-sided root proximity. The same owner now defines the pairwise-modulus
variance on a finite ordered root tuple, proves that tuple functional
continuous, and proves its value is independent of the chosen enumeration
whenever the enumerated multisets agree. The multiset enumeration itself is
not chosen continuously. `FiniteAlgebraicSpectrumCompactness.lean` supplies
the multiplicity-preserving compactness argument: every convergent matrix
sequence has a root-tuple subsequence whose limit enumerates the limiting
roots with multiplicity. A contradiction argument proves convergence of the
matrix root-modulus variance along the full sequence. The unconditional result
is `SeqContinuous`; `Continuous` is derived for the standard matrix topology
using second countability of the finite product. The first and second
root-modulus moments are now proved continuous and Borel measurable by the
same multiplicity-preserving subsequence argument. The owner also proves
`algebraicSpectrum_norm_lt_of_charpoly_coeff_bound`: if all coefficients below
the monic leading term are bounded by `M`, every root has norm below `M + 1`.
Together with coefficient continuity, this supplies the root-bound ingredient
for sequential compactness. The new production module
`FiniteAlgebraicSpectrumCompactness.lean` formalizes bounded root-tuple
subsequence extraction, proves that subsequential limits factor the limiting
characteristic polynomial (retaining multiplicities), completes the
subsequence-to-sequence argument for sequential continuity, and derives full
continuity using the second-countable finite-product topology on matrices.
`FiniteOperatorPairAction.lean` defines an intrinsic operator-pair action on
admissible finite matrices. Its `2*n` normalization is explicit and is not
silently replaced by the ambient matrix dimension. A polynomial-root lemma
shows that adjoining dimension-forced zero roots preserves both root-modulus
moments. Combining that lemma with the pairwise-variance moment identity proves
that, for `0 < n`, the intrinsic product-root action equals the existing
fixed-signature evaluation-representative closed-chain action. The existing
selected-representative kernel is consequently Borel measurable on the
finite admissible operator-pair subtype without asserting that the selected
representatives themselves vary measurably. The equivalence theorem uses the
actual rectangular characteristic-polynomial bridge and keeps algebraic
multiplicity. At `n = 0`, the spin carrier is empty, so the closed-chain root
multiset and action vanish; the selected kernel is identically zero and
Borel measurable. These results concern a finite-dimensional Borel kernel;
they do not construct a measure on the full operator class or the continuum
variational action.

Validation for this extension:

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAlgebraicSpectrum.lean
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAlgebraicSpectrumCompactness.lean
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteOperatorPairAction.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion.FiniteOperatorPairAction InfoGeometry.CausalFermion InfoGeometry.CausalFermion.FiniteAxiomAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteOperatorPairAction.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean lean/InfoGeometry/CausalFermion.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteAlgebraicSpectrumCompactness.lean --strict
```

The earlier focused checks passed for the exact spectrum and compactness
modules. The zero-spin extension adds two audited theorems: empty-spin
closed-chain action vanishing and Borel measurability of the selected kernel
at `n = 0`. Final validation passed as follows: the warnings-as-errors Lake
build completed all 3579 selected jobs; direct locked Lean checking of the
native audit completed with 205 `#print axioms` entries, all depending only on
`propext`, `Classical.choice`, and `Quot.sound`; the strict staged proof gate
passed for the operator-pair owner, umbrella, audit, and report; strict
OpenGauss screening passed with zero traps; and `git diff --cached --check`
passed for the three task-owned paths. Lake emitted a warning that the
pre-existing LeanArchitect dependency directory has local changes; the
warnings-as-errors build still exited successfully. A prior diff-gate run
reported `ok` but also noted these staged files are additions absent from
`HEAD`, so that base comparison is limited in this dirty checkout. Independent
A-A and QA-A read-only reviews passed the zero-spin source and scope review;
neither review substitutes for the native build or audit.

The finite trace-constrained full-subtype minimizer is established above.
Selecting a preferred physical measure from CFS dynamics and proving a
continuum variational principle remain open obligations.

## Extended action for supplied operator measures

`FiniteCFSMeasureAction.lean` completes the measurable-kernel layer into an
extended-valued measure action. For `κ ≥ 0`, it embeds the proved nonnegative
real kernel into `ℝ≥0∞` and integrates it over the product of two supplied
measures on `FiniteCFSOperator n d`. The value may be infinite, so no
unproved integrability or moment condition is hidden in the definition. The
module proves that the extended action is the corresponding iterated lower
integral by Tonelli for S-finite measures, and is symmetric under exchange of
the two measures using endpoint symmetry and `lintegral_prod_swap`. The kernel
measurability theorem covers all `n`, including the empty-spin case.

This supplies a native finite-dimensional measure-level action for arbitrary
input S-finite measures under the stated nonnegative-`κ` condition. For each
pair of S-finite measure arguments, the extended action is separately
additive and homogeneous over `ℝ≥0∞`; these identities hold in the extended
nonnegative reals, including infinite action values. For each
nonempty finite family of admissible operators, the existing compact finite
simplex minimum is now transported to the extended action among probability
measures generated by that family. It does not select a physical measure or
prove a minimum among arbitrary measures on the full admissible subtype, nor
derive a measure-theoretic constrained Euler–Lagrange equation. For finite
weighted atomic operator measures, the product-measure
action expands into the exact source-indexed double sum of nonnegative pair
contributions and equals `ENNReal.ofReal` of the existing real-valued
`finiteAdmissibleCausalAction`. Its `toReal` therefore recovers that action,
and the extended action is finite. More generally, supplied probability
measures whose supports are compact have finite extended action: continuity
bounds the kernel on the product support, and support conullness reduces the
integral to that compact region. The compact-support theorem does not assume
the entire admissible operator subtype is compact. These results do not imply
finite action for arbitrary S-finite measures or identify a general
S-finite action with a real-valued Bochner integral. For the compactly
supported probability measures above, a separate `toReal` theorem identifies
the finite extended action with the Bochner integral of the real kernel,
using the proved nonnegativity and finite lower integral.

The new owner is imported by `InfoGeometry.CausalFermion` and adds twenty-four
audited declarations: the extended kernel and measure-action definitions,
kernel measurability and nonnegativity, the exact nonnegative-real embedding,
Tonelli's iterated-integral identity, kernel/action endpoint symmetry, the
Dirac-pair evaluation identity, the finite weighted atomic source-indexed
double-sum identity, and its exact `ENNReal.ofReal` identification with the
real finite admissible action, its `toReal` recovery and finiteness, and
nonnegativity of the finite real action. It also proves separate additivity
and `ℝ≥0∞`-homogeneity in both measure arguments for S-finite measures. It
proves continuity of the
selected kernel, its boundedness on compact pair sets, finite action for
probability measures with compact supports, Bochner integrability of the real
kernel in that setting, recovery of the real Bochner integral from the
extended action, and a measure-level minimizer among empirical probability
measures on a fixed nonempty finite site family.
Validation for this extension:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion.FiniteCFSMeasureAction InfoGeometry.CausalFermion InfoGeometry.CausalFermion.FiniteAxiomAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteCFSMeasureAction.lean lean/InfoGeometry/CausalFermion/FiniteOperatorPairAction.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteCFSMeasureAction.lean --strict
```

The locked warnings-as-errors build completed all 3580 selected jobs, and the
direct locked audit completed with 230 entries whose axiom dependencies are
only `propext`, `Classical.choice`, and `Quot.sound`, including the weighted
sum, real-action identification, compact-support finiteness, `toReal` recovery,
and atomic finiteness theorems.
The strict staged proof gate passed for the new owner and its integration
surface; strict OpenGauss screening passed with zero traps. The repository-wide
staged diff gate was attempted but did not pass in this shared checkout: it
reported many unrelated staged additions and edits relative to `HEAD`, so that
aggregate result does not isolate this CFS change. The scoped staged proof gate
and `git diff --cached --check` passed for the task-owned paths. Independent A-A and QA-A
read-only reviews accepted the compact-support finiteness theorem's hypotheses
and scope; the follow-up A-A review also accepted the explicit Bochner
integrability and `toReal` recovery bridge. The atomic real-action identification
uses `ENNReal.ofReal`, and no normalization assumption is present for its finite
weights. No general real-valued S-finite Bochner identity is claimed. The build
emitted a local-changes warning for the LeanArchitect dependency directory and
exited successfully.

## Compact parameter-space minimizer

`FiniteCompactMeasureMinimizer.lean` now connects compactness to the existing
extended finite CFS measure action. Its parameter space `X` has a compact
topology, a measurable space with `BorelSpace` and `OpensMeasurableSpace`, is
Hausdorff, second-countable, and pseudo-metrizable. The minimizer theorem also
requires `[Inhabited X]`, so the parameter space is nonempty. For a continuous
`site : X → FiniteCFSOperator n d`, the intrinsic product kernel is continuous,
and its double-integral energy is continuous on `ProbabilityMeasure X`.
Compactness therefore gives a minimizer. When `n > 0`,
the selected-representative admissible kernel equals the intrinsic
product-root kernel. The pushforward map sends each parameter probability
measure to a compactly supported probability measure on the admissible
operator subtype. A native product-map and integral-map argument identifies
the pulled-back real energy with the `toReal` value of the existing extended
measure action. Thus for `n > 0` and `κ ≥ 0`, the code proves a minimizer of
that action **among pushforwards from the supplied compact parameter space**.

It does not prove a minimizer over every probability measure on the full
admissible operator class, prove tightness for noncompact parameter spaces, or
derive the measure-theoretic Euler–Lagrange equations. The selected owner and
axiom audit are checked with:

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteCompactMeasureMinimizer.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
```

## Compact-family minimizer with trace and boundedness constraints

`FiniteCompactConstrainedMeasureMinimizer.lean` extends the compact-parameter
existence result to a closed feasible set with both a prescribed mean real
trace and an upper bound on the integrated squared pair-spectral weight. The
parameter space is compact and Hausdorff with the Borel and metrizability
instances needed by `ProbabilityMeasure`; a continuous site map takes values
in `FiniteCFSOperator n d`. For positive spin bound, the squared pair-spectral
weight is continuous because the existing theorem identifies it with the
difference of the `κ = 1` and `κ = 0` finite action kernels. Both constraint
functionals are continuous in the probability measure, so their equality and
sublevel conditions define a closed, hence compact, feasible set. Assuming
that set is nonempty, continuity of the compact energy gives a constrained
minimizer.

The theorem assumes feasibility; it does not construct a measure meeting an
arbitrary trace target and boundedness bound. It minimizes only over measures
supported on the image of the supplied compact parameter family. In
particular, it does not prove compactness or minimizer existence on the full
admissible operator subtype. The exact conclusion and hypotheses are in
`exists_finiteCFSCompactTraceBoundedMinimizer`.

For `n > 0` and `κ ≥ 0`,
`exists_finiteCFSCompactTraceBoundedMeasureActionMinimizer` transports this
result to the existing ENNReal CFS measure action. It proves minimality among
pushforwards of feasible parameter-space measures. The proof uses the
compact-support finiteness theorem to establish that both action values are
finite before reflecting the real `toReal` comparison. It does not extend
the competitor class to arbitrary measures on the full operator subtype.
The two parameter-space constraints are identified exactly with the trace
and pair-spectral second moments of the pushed-forward operator measure by
`finiteCFSCompactTraceMoment_eq_pushforward` and
`finiteCFSCompactBoundednessMoment_eq_pushforward`; their conjunction is
characterized by `mem_finiteCFSCompactTraceBoundedFeasibleSet_iff_pushforward`.

The owner and axiom audit are checked with:

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteCompactConstrainedMeasureMinimizer.lean -DwarningAsError=true
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
```

## The full admissible subtype is not compact

`FiniteOperatorNoncompactness.lean` proves that when `n > 0`, the carrier
`FiniteCFSOperator n 1` is noncompact. Its one-dimensional matrices
`diag(t)` are Hermitian, have one positive eigenvalue and no negative
eigenvalues for every `t > 0`, and therefore satisfy the inertia bounds. Their
real trace is `t`, so the trace image is unbounded above. This is a finite
matrix obstruction to applying the compact-parameter existence proof
directly to the full operator subtype. It does not rule out full-subtype
minimizer existence: the later tightness, moment-closure, and lower
semicontinuity results establish the direct method, and the final feasibility
theorem supplies a finite-action witness exactly when `d > 0` or the target
trace is zero (under `n > 0`).

## Pair spectral moment controls a finite-support Frobenius second moment

`FiniteAlgebraicSpectrum.lean` now proves that the sum of characteristic-root
moduli (with algebraic multiplicity) dominates the modulus of the matrix
trace. `FiniteTraceConstrainedMeasureMinimizer.lean` specializes this to each
admissible pair: the CFS pair-spectral weight bounds
`‖trace (A * B)‖`, preserving the ordered product. The new
`FiniteSupportPairMomentCoercivity.lean` realifies all matrix entries into
`2*d^2` real coordinates and proves

```text
(∑ x, w x * finiteCFSOperatorRealifiedFrobeniusSq (sites x))^2
  ≤ (2*d^2) * finiteCFSFiniteSupportPairSpectralMoment sites w
```

for every finite source family and nonnegative weights. Its proof identifies
the real coordinate dot product with `Re(trace (A * B))`, uses the
characteristic-root trace estimate pointwise, and applies the finite
weighted-Gram-matrix bound. Both admissible factors are Hermitian; the matrix
product remains ordered as `A * B`. This closes the finite-support
finite-rank moment step. It does not by itself establish uniform
tightness for arbitrary probability measures or a minimizer on the full
noncompact admissible subtype. No full-subtype minimizer existence theorem
follows from this finite estimate alone.

For a finite source family with nonnegative weights and pair moment at most
`B`, `finiteCFSFiniteSupportFrobeniusTail_le_sqrt_pairMoment` also proves the
explicit empirical tail estimate

```text
weight {x | R^2 < finiteCFSOperatorRealifiedFrobeniusSq (sites x)}
  ≤ sqrt((2*d^2) * B) / R^2,   R > 0.
```

For finite empirical probability measures (unit-mass weights) with uniformly
bounded pair moment, this supplies the tail-control estimate used in a
uniform tightness argument. This finite-support owner itself does not prove
compactness of the Frobenius sublevels or measure-family tightness; the later
`FiniteMeasureTightness.lean` owner closes those steps and proves weak lower
semicontinuity of the extended finite action.

`FiniteMeasurePairMomentCoercivity.lean` now proves the corresponding
measure-level inequality for an arbitrary supplied measure on the admissible
operator subtype, under explicit second-moment hypotheses. Every mixed product
of two realified coordinates must be Bochner-integrable, and the squared
ordered pair-spectral weight must be integrable on the product measure. Under
those assumptions, the theorem bounds the square of the integrated
realified-Frobenius square by `2*d^2` times the iterated integral of the
squared pair weight. It uses the same Hermitian coordinate identity and
ordered `A * B` trace estimate as the finite theorem. For `n > 0`, a finite
extended action at `κ = 1` supplies integrability of the squared pair weight:
that weight is exactly the `κ = 1` kernel minus the nonnegative `κ = 0`
kernel, so it is dominated by the integrable `κ = 1` kernel. A separate
corollary proves that compact support of a probability measure supplies all
coordinate and pair-weight integrability hypotheses. The further owner
`FiniteMeasurePairMomentIntegrability.lean` removes compact support for the
second-moment conclusion: finite κ=1 action for a probability measure on the
finite admissible subtype implies Bochner integrability of its realified
Frobenius-square function. The proof restricts to increasing bounded
Frobenius sublevel sets, applies the pair-moment estimate on each restriction,
and uses monotone convergence. It also proves the quantitative bound
`(∫ FrobeniusSq dμ)^2 ≤ 2*d^2*(Action₁(μ,μ)).toReal`. Together with the
following closedness and tightness results, this gives uniform tightness for
bounded-action probability families. The later Portmanteau theorem supplies
lower semicontinuity of the extended action along weakly convergent
probability sequences. `FiniteTraceMomentCoercivity.lean` now proves that a
common finite κ=1 action bound also makes real-trace second moments uniformly
bounded. Bounded continuous clipping then proves convergence of real-trace
expectations under weak convergence, so fixed trace-moment constraints are
closed on these action-bounded families. The full-subtype direct-method
theorem is now proved below, with its finite-action feasibility condition
discharged by an explicit Dirac witness and an exact zero-dimensional boundary.

The same owner proves Markov's tail estimate and combines it with the
action-to-moment bound: for every real threshold `R > 0`,
`μ {A | R ≤ FrobeniusSq(A)} ≤ ofReal (sqrt (2*d^2*Action₁(μ,μ).toReal) / R)`.
Thus any family with a common finite upper bound on κ=1 action has uniformly
small tail mass as `R` grows. `FiniteAdmissibleOperatorClosedness.lean` proves
the finite admissible subtype is closed in its complex matrix carrier, and
`FiniteMeasureTightness.lean` proves that every realified-Frobenius-square
sublevel in that subtype is compact. Combining this compactness with the tail
bound, `finiteCFSMeasureAction_bounded_family_isTight` proves uniform tightness
of a family of probability measures with a common finite κ=1 action bound,
for positive spin bound. This is a tightness theorem on the finite-dimensional
admissible subtype. `finiteCFSMeasureAction_bounded_family_hasCompactClosure`
then applies Mathlib's Prokhorov theorem to prove compactness of the closure of
that family in the weak topology on probability measures. Preservation of the
real-trace moment on action-bounded weakly convergent sequences is proved by
`tendsto_finiteCFSMeasureTraceMoment_of_weak_of_uniform_action_bound` and
`finiteCFSMeasureTraceMoment_eq_of_tendsto_of_uniform_action_bound` in
`FiniteTraceMomentCoercivity.lean`. `FiniteFullSubtypeTraceMinimizer.lean`
combines these results to prove existence of a full-subtype trace-constrained
minimizer, conditional on a feasible probability measure with finite κ=1
action. The same owner now discharges that feasibility hypothesis for every
real trace target when `n > 0` and `d > 0`: a one-coordinate real diagonal
matrix has the requested trace and rank at most one, so its positive and
negative inertia are each at most one; its Dirac probability has finite action
because the pair kernel is a finite real value embedded in `ENNReal`. Thus the
finite-dimensional full-subtype minimizer is unconditional for positive spin
and matrix dimensions. Under the theorem's standing hypothesis `n > 0`, the
exact feasibility criterion is also proved:
`finiteCFSMeasureTraceMoment_finiteAction_nonempty_iff` states that a finite-
action trace-feasible probability exists exactly when `d > 0` or the target is
zero. At `d = 0`, every trace moment vanishes. Preservation of other unbounded
moments also remains open.
`finiteCFSMeasureAction_le_liminf_of_tendsto_probabilityMeasure`
also proves lower semicontinuity of the extended action along weakly convergent
sequences: the product probability measure depends continuously on its two
factors, and the continuous nonnegative action kernel satisfies Mathlib's
integral Portmanteau inequality. In the metrizable probability-measure space,
the sequence result proves topological lower semicontinuity. The conditional
direct-method implication is formalized in
`FiniteFullSubtypeTraceMinimizer.lean`; its finite-action feasibility input is
now constructed in that owner. For positive spin bound the full-subtype
minimizer follows exactly for targets with `d > 0` or `τ = 0`.

### Noncompact finite-action moment closure

At the current checkout, `FiniteMeasurePairMomentIntegrability.lean` proves
three additional statements: finite action implies integrability of the
realified Frobenius-square; the integrated squared pair weight is bounded by
the real value of the extended action; and the operator second moment obeys
the quantitative action bound above. The new owner passed the locked direct
Lean check with warnings as errors, and `InfoGeometry.CausalFermion` rebuilt
with `--wfail` (3,613 selected jobs). The native CFS axiom audit compiled with
warnings as errors; the three new declarations use only the permitted
foundational axioms. The strict OpenGauss screen reported zero traps and the
scoped staged proof gate passed. Lake emitted the pre-existing warning that
the local `LeanArchitect` dependency has changes. This is scoped owner/build
evidence, not a whole-repository certification.

`FiniteMeasureTightness.lean` closes the uniform-tightness step. It proves
compactness of realified-Frobenius-square sublevels using closed admissibility,
finite-dimensional properness, and coordinate bounds; uniform tightness from
the Markov/action bound; compactness of weak closures by Prokhorov; and weak
lower semicontinuity of the extended action. Its sequence liminf inequality
implies lower semicontinuity because the weak probability-measure space is
metrizable. The real-trace constraint preservation step is supplied by
`FiniteTraceMomentCoercivity.lean` for uniformly action-bounded weakly
convergent sequences. `FiniteFullSubtypeTraceMinimizer.lean` now proves that
these hypotheses yield a global minimizer on the full subtype. Its theorem
`exists_finiteCFSMeasureTraceConstrainedAction_minimizer_of_feasible_dimension`
constructs the finite-action feasible Dirac measure internally whenever the
exact finite-dimensional trace feasibility criterion holds, using the
rank-one diagonal witness and native spectral rank/inertia facts.

## Finite trace-constrained empirical minimizer

`FiniteTraceConstrainedMeasureMinimizer.lean` adds a second, finite-support
existence result that retains the CFS trace constraint. For a finite source
family `sites : M → FiniteCFSOperator n d`, it defines the moment
`∑ x, w x * Re(trace (sites x).1)`. A separate theorem proves that the
imaginary part of each admissible operator trace is zero, so this real moment
is the ordinary matrix trace on the Hermitian subtype. The owner also proves
that the weighted source moment equals the Bochner integral of the real trace
under the pushed-forward finite measure, including when source sites collide.
The feasible set is
the existing unit probability simplex intersected with the inverse image of
one real target. Its compactness follows from continuity of the moment and
closedness of the target level set.

Given a proof that this feasible set is nonempty, `exists_finiteTraceConstrainedCausalAction_minimizer`
constructs a global minimizer of the real finite action on it. For `κ ≥ 0`,
`exists_finiteTraceConstrainedOperatorProbabilityMeasure_minimizer` transports
that result through the existing finite atomic measure/action identity to
the ENNReal action. Both minimization theorems restrict competitors to the
same supplied finite family and the same trace target. They do not prove
feasibility for arbitrary targets or prove existence among all measures on
the full admissible subtype. A trace constraint alone does not provide
compactness of the unbounded full operator subtype.

## Finite volume, trace, and boundedness constraints

The standard CFS boundedness functional is
`∫∫ |xy|^2 dρ(x) dρ(y) ≤ C`, where `|xy|` is the sum of absolute values of
the eigenvalues counted with algebraic multiplicity ([CFS boundedness and
spectral weight definition](https://causal-fermion-system.com/theory/math/basic-definitions/)).
`FiniteTraceConstrainedMeasureMinimizer.lean` defines the corresponding finite
source moment using `matrixRootModulusSum ((sites x).1 * (sites y).1)`, squared
and weighted by `w x * w y`. The full `d × d` characteristic-root multiset
retains algebraic multiplicities; zero roots outside the `2*n` spin list
contribute zero to spectral weight. For positive spin dimension, the owner
proves that this squared spectral weight equals the change in the existing
admissible pair action when its `κ` coefficient changes from `0` to `1`.
This uses the repository's padded-root bridge to the actual `2*n` closed
chain, rather than identifying unrelated dimensions.

The owner also proves that the finite moment is the iterated Bochner integral
of `|xy|^2` under the pushed empirical measure, including source collisions.
It defines the feasible finite source set by unit mass, a prescribed trace
moment, and the boundedness-moment upper bound. This set is compact, so a
finite action minimizer exists whenever it is nonempty; for `κ ≥ 0`, the
result transports to the existing ENNReal action. The theorem remains
restricted to one supplied finite family and assumes feasibility. It does
not establish a minimizing measure over the full admissible operator class,
uniform tightness, or continuum CFS existence.

For a minimizer and any other feasible source weights, the owner also proves
an exact quadratic variational inequality. The competitor difference has
zero total mass and zero trace moment, and the action change is
`2 * B(u - w, w) + S(u - w) ≥ 0`, with `B` the existing noncommutative
finite-action bilinear form and `S` its quadratic diagonal. The quadratic
remainder is retained: the pair-spectral boundedness sublevel is not assumed
convex, so this statement does not introduce an unjustified Lagrange
multiplier or assert a first-order KKT condition for the boundedness constraint.
The boundedness moment has its own exact quadratic expansion with both
ordered cross terms kept distinct. At a feasible point where its upper bound
is active, every other feasible competitor makes the sum of those cross
terms and the moment of the weight difference nonpositive. Together, these
are finite secant conditions for the two quadratic functionals; they do not
identify a multiplier or a continuum Euler–Lagrange equation.

The owner was checked with:

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteTraceConstrainedMeasureMinimizer.lean -DwarningAsError=true
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean -DwarningAsError=true
```

Current-checkout validation completed for this boundedness and variational
tranche: the new owner passed
the warnings-as-errors direct Lean check; `InfoGeometry.CausalFermion` built
with `--wfail` (3606 selected jobs); and the full native axiom-audit file
compiled with warnings as errors. The new declarations' transitive axiom
footprint is limited to `propext`, `Classical.choice`, and `Quot.sound`.
The build emitted the existing local-changes warning for the LeanArchitect
dependency. A strict OpenGauss source screen reported zero traps, and the
scoped cached diff check passed. The staged tree contains extensive unrelated
work, so these checks are scoped to this CFS tranche and do not certify the
repository-wide staged diff or all repository owners.

## Full-subtype trace feasibility completion

`FiniteFullSubtypeTraceMinimizer.lean` closes the finite-action feasibility
input for its direct-method theorem. For `n > 0` and `d > 0`, a diagonal
Hermitian matrix with the real target `τ` in one coordinate and zero elsewhere
has rank at most one, is admissible, and has real trace `τ`; its Dirac
probability has finite `κ = 1` action. For `d = 0`, every real-trace moment is
zero and the zero-operator Dirac is feasible exactly for `τ = 0`. Therefore
`finiteCFSMeasureTraceMoment_finiteAction_nonempty_iff` proves the exact
criterion `0 < d ∨ τ = 0` under `0 < n`, and
`exists_finiteCFSMeasureTraceConstrainedAction_minimizer_of_feasible_dimension`
constructs the corresponding global minimizer. This is a finite-dimensional,
full-admissible-subtype result for the repository's `κ = 1` action; it does not
select a physical CFS measure or prove an infinite-dimensional/continuum
variational principle.

Validation for this source snapshot:

```bash
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteFullSubtypeTraceMinimizer.lean -DwarningAsError=true
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail InfoGeometry.CausalFermion
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean -DwarningAsError=true
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/CausalFermion/FiniteFullSubtypeTraceMinimizer.lean lean/InfoGeometry/CausalFermion.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean --strict
python3 tools/quality/proof_proxy_staged_gate.py --strict lean/InfoGeometry/CausalFermion/FiniteFullSubtypeTraceMinimizer.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean
git diff --cached --check -- lean/InfoGeometry/CausalFermion/FiniteFullSubtypeTraceMinimizer.lean lean/InfoGeometry/CausalFermion/FiniteAxiomAudit.lean docs/FINSTER_CFS_EPISTEMIC_COMPILATION.md
```

The direct Lean check and Lake build passed; the latter completed 3,617 jobs
with the pre-existing warning that `.lake/packages/LeanArchitect` has local
changes. The native audit passed with warnings as errors; the five added
declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Strict
OpenGauss screening and the scoped staged proof gate passed with zero traps.
Read-only A-A and QA-A reviews accepted the witness and exact feasibility
criterion. The broader report still has extensive unrelated staged changes;
this evidence is scoped to the listed CFS files.

`FiniteTraceMomentPointMix.lean` now proves the reusable trace-feasibility
step: if the base real-trace function is integrable, mixing a probability
measure of mean trace `τ` with a Dirac mass at an operator of trace `τ`
preserves that mean exactly. The hypothesis is explicit because an arbitrary
probability measure on the noncompact subtype need not integrate the unbounded
trace function. This theorem establishes admissibility of the variation; it
does not establish the action's first variation.

The next finite variational gap is a trace-constrained first-variation/KKT
statement. The existing full-subtype potential inequality assumes compact
support. The direct-method minimizer is not known to have compact support, so
extending the variation to finite-action measures requires proving fixed-point
potential integrability and the corresponding quadratic mixture identity. A
sufficient pointwise estimate, using the presently proposed coarse
Gershgorin/root-count bound, would be
`K₁(A,B) ≤ (d + 1) * d^2 * FrobSq(A) * FrobSq(B)`: the `κ = 1` action is
bounded by `(d + 1)` times the squared Frobenius norm of the ordered product
`A * B`, while the proposed estimate bounds its root-square sum by `d^2`
times that matrix Frobenius square. Matrix Frobenius submultiplicativity and
the existing finite-action second-moment theorem would then give integrability
of every fixed-`A` potential. The spectral/Frobenius inequality and this
domination bridge are not yet formalized. No multiplier theorem is claimed
here.

The point-mixture trace theorem was checked with the exact current checkout:
`run_locked_lean.py` on its owner and the CFS umbrella Lake target passed with
warnings as errors; the declaration was added to `FiniteAxiomAudit.lean`, whose
native check also passed. Its transitive axiom footprint is only
`propext`, `Classical.choice`, and `Quot.sound`. Strict OpenGauss screening and
the scoped staged proof gate passed for the touched Lean files. The Lake build
reported an existing local-changes warning for `.lake/packages/LeanArchitect`.
This evidence is scoped to the CFS target and the named files.
