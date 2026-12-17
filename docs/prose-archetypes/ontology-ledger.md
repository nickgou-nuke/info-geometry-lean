# Late-source archetype review

## Scope and provenance

Source: `upload/Pasted text(20261214-142851).txt`, 1,749 lines.
This review covers lines 850–1247 and the repeated material at 1248–1749.
Line numbers below refer to that unchanged upload. They record provenance of
claims, not evidence that the source's assertions are true.

The structural interpretation is not unique. The useful mathematical content
is a sequence of typed constructions, invariants, quotient maps, and explicit
proof obligations. It is not a recovery of hidden thought or a proof of the
source's cosmology.

## Exact duplicate map

| First occurrence | Repeated occurrence | Comparison |
|---|---|---|
| 702–1000 | 1248–1546 | Exactly equal, 299 lines; second position = first + 546. |
| 1001 | 1547 | One spelling change: `импулсно-базирана` becomes `импусно-базирана`; no mathematical change. |
| 1002–1202 | 1548–1748 | Exactly equal, 201 lines; same offset. |
| 1203 | 1749 | Same text except the last repeated line omits the final black-square marker. |

The late repeated block supplies no additional mathematical assumptions or
results. The unique ending at 1204–1247 is present only once.

## Line-linked mathematical ledger

| Source lines | Prose motif | Canonical mathematical object | Exact disposition and missing implication |
|---|---|---|---|
| 854–866 | Spacetime as a Hermitian matrix | Real vector space of Hermitian 2×2 matrices; Pauli coordinate map; determinant quadratic form | `det X = t² − x² − y² − z²` is an algebraic identity. A Hermitian matrix is an unnormalized positive state only when positive semidefinite. `X ≥ 0` is equivalent to `t ≥ sqrt(x²+y²+z²)`. The determinant identity alone does not provide positivity. |
| 867–871 | Timelike, null, spacelike points | Sign stratification of a quadratic form | Valid for vectors/displacements relative to an origin. In an affine spacetime, causal classification concerns differences of points, not an absolute invariant label of every point. |
| 873–883 | Density normalization and purity | Positive-cone normalization, trace-one slice, rank-one boundary | For future-oriented nonzero `X`, `ρ=X/(2t)` and `Tr ρ²=(1+‖r‖²)/2`, `r=x/t`. Normalization forgets positive scale: `ρ(cX)=ρ(X)` for `c>0`. Pure states describe projectivized future null rays, not the full null cone. |
| 885–908 | Lorentzian signature from Euclidean Majoranas | Clifford word construction and square/anticommutator certificates | Given six pairwise anticommuting unit-square generators, `γ₁γ₂γ₃` squares to −1 and anticommutes with `γ₄,γ₅,γ₆`. This gives a valid signature-changing representation. It is not a unique selection of signature, a gauge equivalence without a specified group action, or a construction of time orientation or causal dynamics. |
| 911–925 | Quantum Fisher metric and a singular boundary | Two distinct positive bilinear forms on the open ball; conformal comparison | The displayed tensor is half the Klein hyperbolic coordinate form, not the SLD/Bures form. The exact conformal relation is below. Divergence of coordinate coefficients does not imply infinite path distance. |
| 925–926 | A Kähler potential for all information geometry | Fubini–Study geometry on pure states `CP¹` | The potential `log(1+|z|²)` applies to the two-real-dimensional pure-state space with a specified normalization. The full three-dimensional Bloch ball cannot be a Kähler manifold. The source does not prove a pullback relating its interior tensor to this potential. |
| 928–937 | Time as information length | Pullback of a metric along a chosen curve | The displayed fixed-spatial-coordinate pullback is correct for the source's half-Klein form. Its coefficient depends on `t` and `x`, so it is not a universal proportionality. For `x=0`, all `t>0` yield the same maximally mixed normalized state and zero information speed. A state alone cannot recover the lost time/scale coordinate. |
| 939–953 | Complex time and poles | Laplace transform, generator resolvent, analytic continuation, spectral data | The transform variable is dual to time. A convergence domain and transform hypotheses are needed; it is not automatically the entire plane. A finite-dimensional generator gives meromorphic resolvent data; general infinite-dimensional evolution can have continuous spectrum. Recovering a time-dependent function is not deriving physical time as state-space distance. |
| 961–987 | Spinors from Clifford generators | Module representation via an algebra homomorphism | A linear map on the vector generators satisfying the square relation extends by `CliffordAlgebra.lift`. A merely linear map on the whole Clifford algebra with a square condition only on generators need not itself be multiplicative. The displayed gamma-square checks have a factor-of-two error: `Γμ²=gμμ I`, while `{Γμ,Γμ}=2gμμ I`. The explicit matrices use signature `(+,−,−,−)`, despite a preceding reference to `Cl(3,1)`. A Dirac equation additionally specifies dynamics. |
| 989–1001 | Odd generators produce translation | Lie superalgebra extension, symmetric odd bracket, super-Jacobi identities | Standard four-dimensional mixed-chirality relation has `{Qα^I, Q̄dotβ_J}=2δ^I_J σμ_{α dotβ} Pμ`; scalar central terms belong in the same-chirality `{Q,Q}` bracket with `εαβ Z^{IJ}`. The source puts an undotted epsilon tensor into a mixed dotted/undotted bracket. Bracket declarations do not construct supercharges or prove an extension from the Clifford algebra. |
| 1003–1016 | Mass as central charge or mixedness | Positive-energy representation, BPS inequality, momentum mass shell | `m ≥ |Z|` requires a unitary positive-energy supersymmetry representation and conventions. If one separately identifies a positive four-vector as momentum `p=(E,p⃗)` and imposes `E²−|p⃗|²=m²`, the normalized Pauli state satisfies `Tr ρ²=1−m²/(2E²)`. This is a relative invariant involving energy, not a derivation of particle mass from arbitrary density-matrix entropy or position coordinates. |
| 1018–1035 | Symmetry by Clifford conjugation | Pin twisted adjoint and Spin action | General Pin action is `v↦α(S)vS⁻¹`, with grading involution `α`; for a product of `k` vectors it includes `(-1)^k`. Ordinary conjugation suffices for even Spin elements. The reflection formula `−ava⁻¹` is correct. Generating unit vectors need not be mutually orthogonal. Which connected Lorentz subgroup is covered must be stated. |
| 1037–1046 | Real structures, CPT, conservation | Antilinear or real-linear symmetries with explicit square; variational symmetry | Time reversal can square to +1 or −1; only the +1 case is an involutive real structure, while −1 is quaternionic type. Charge conjugation on wavefunctions and charge-conjugation implementation on a field Hilbert space are different carriers. CPT and Noether require field/action/regularity hypotheses beyond a finite Clifford representation. |
| 1048–1061 | Gauge interactions and all particles from the substrate | Gauge group representation, connection, field content, Lagrangian | The prose specifies no faithful construction of Standard Model representations, chirality, couplings, anomalies, or dynamics. These remain model-building requirements, not consequences of the named superalgebra. |
| 1069–1092 | Möbius time, sheets, phase cancellation | Branched cover, monodromy, real structure, invariant bilinear readout | A pole does not entail a branch point: `1/(s−a)` is single-valued. Möbius transformations, a Möbius band, and braids are different objects. Reality can be certified by a star-fixed observable or a real-linear conjugation; phase invariance can be certified by a quotient or invariant bilinear. Neither needs an asserted Möbius topology. |
| 1094–1109 | Pairing and a boson–fermion transformer | Z₂ grading and odd-to-even multiplication/bracket | Odd plus odd parity gives even parity. This algebraic fact does not prove fusion rules, pair creation/breaking, a braid-group representation, or a conversion between physical particles. Those require actual state spaces, maps, and dynamics. |
| 1111–1129 | Acceleration, heat, condensation, gravity | KMS/restriction of a state; thermal response; independent gravitational model | A detector temperature or restricted thermal state does not establish a universal entropy increase, condensation, or Einstein curvature. The information state, accessible algebra, Hamiltonian, and dynamical law must be specified. |
| 1131–1145 | Holography and area entropy | Entanglement entropy for a specified bipartition; geometric entropy correspondence under hypotheses | Arbitrary states/regions need not obey a pure area law. Invoking black-hole thermodynamics or Ryu–Takayanagi does not establish an unrestricted area law in this model or a monotone rule that more entanglement always gives more curvature. |
| 1147–1152 | DIII Majorana boundary protection | Symmetry class plus dimension, gapped Hamiltonian, nontrivial invariant, boundary theorem | Membership in a symmetry class alone does not imply a nontrivial phase or zero modes. A Bloch-state-space boundary is not automatically a physical sample boundary on which a bulk-boundary theorem applies. |
| 1154–1162 | Pure boundary equals light cone; quantum gravity is topological | Projectivized future null cone; separately specified TQFT | `S²` is a cross-section/space of future null rays after positive normalization. It is not the whole three-dimensional null cone. A divergent coordinate metric does not imply metric-independent dynamics and hence does not prove a TQFT or a quantum-gravity model. |
| 1170–1178 | Maximally mixed vacuum and spontaneous matter | Central density operator; unitary conjugation invariance; additional state dynamics | `I/d` is invariant under every unitary. Therefore unitary evolution alone cannot move it to a nonzero Bloch vector. Maximum entropy is not in general minimum energy; an energy/free-energy functional is required. Any claimed symmetry-breaking process must add a justified dynamical mechanism. |
| 1180–1195 | Accelerated Bloch motion and phase volume | Coordinate change `r=x/t`, chain rule, Jacobian/Liouville equation | For `t≠0`, `r''+(2/t)r'=x''/t` is an exact kinematic identity. In three dimensions the induced `(r,r')` flow has divergence `−6/t` and the asserted determinant factor under appropriate ODE hypotheses. These coordinate-volume statements do not derive Unruh thermality or a Boltzmann distribution. Constant acceleration need not preserve the Bloch ball. |
| 1197–1209 | Conformal extension and universal coupling | Orthogonal/conformal Lie algebra, representation Casimir, conformal action | Distinguish the group `SO(4,2)` from its Lie algebra `so(4,2)`. A central/Casimir eigenvalue can label representations; it does not determine a universal physical coupling. A holomorphic function is conformal only where its derivative is nonzero; holomorphy alone does not make dynamics invariant under a conformal group. |
| 1211–1220 | Topological charges, tenfold classification, perfect computation | Central extensions/cohomology; specified topological phase classification; error model | Centrality alone is not topological quantization or protection. The tenfold scheme is a classification problem with its own dimension, Hamiltonian, symmetry, stability, and interaction scope; it is not a theorem classifying all possible universes. Error-free computation requires an operational model and cannot follow from a symmetry label. |
| 1222–1247 | Information ontology and self-observation | Interpretation and research motivation | These are philosophical/model proposals, not propositions already determined by the preceding finite algebra. Keep them outside `.proved` mathematical evidence. |

## The strongest salvage: two geometries on the same ball

Write `d=1−‖r‖²>0`, and let `u,v` be independent tangent vectors. The precise
coordinate forms are

\[
g_B(r)(u,v)=\tfrac14\left(\langle u,v\rangle+
  \frac{\langle r,u\rangle\langle r,v\rangle}{d}\right),
\]

\[
g_K(r)(u,v)=\frac{\langle u,v\rangle}{d}+
  \frac{\langle r,u\rangle\langle r,v\rangle}{d^2},
\qquad G_{\mathrm{source}}=\tfrac12g_K=\frac2d g_B.
\]

Thus the source formula has real mathematical content, but its label mixes two
different geometries. This cannot be repaired by one constant normalization.
On a radial one-dimensional slice with unit tangent, at `r=0` the ratio
`G_source/g_B` is 2; at `r=1/2` it is 8/3.

For `r=x/t` with fixed spatial `x`, set `R=|x|²` and assume `t²>R`, `t>0`.
The two pullback coefficients are

\[
G_{\mathrm{source}}(\dot r,\dot r)=\frac{R}{2(t^2-R)^2},
\qquad
g_B(\dot r,\dot r)=\frac{R}{4t^2(t^2-R)}.
\]

For radial paths from the center, the Bures Riemannian length is
`(1/2) arcsin r`, with finite boundary value `π/4`. The half-Klein radial length
is `(1/√2) artanh r` and diverges. These analytic length facts explain the
source's conflation; they are not claimed as proved by the new Lean candidate.
The metric-coefficient comparison is the proved target.

Primary literature checked for the correction:

- Liu et al., *Quantum Fisher information matrix and multiparameter estimation*,
  DOI [10.1088/1751-8121/ab5d4d](https://iopscience.iop.org/article/10.1088/1751-8121/ab5d4d),
  equation (24), gives the full-rank qubit SLD information in Bloch coordinates.
- *Fisher Information as the Squared Lorentz Factor: Conformal Equivalence of the
  Bures and Beltrami–Klein Metrics on the Qubit Bloch Ball*,
  [Quantum Reports 8(3), 68](https://www.mdpi.com/2624-960x/8/3/68), explicitly
  states `g_K=4/(1−r²) g_B`.
- Sommers and Życzkowski, *Bures volume of the set of mixed quantum states*,
  [arXiv:quant-ph/0304041](https://arxiv.org/abs/quant-ph/0304041), discusses the
  radial and tangential metric decomposition.

## Dependency graph: causal proof prerequisites

These are mathematical prerequisites, not physical temporal causes.

| Earlier data | Constructed map or structure | Later statement |
|---|---|---|
| Quadratic form `Q` | `CliffordAlgebra Q` and `ι` | Square and polarized anticommutator identities. |
| Clifford identities | Multiplication, commutator, normalized bivectors | Vector adjoint action and bracket closure. |
| Representation with a compatible star and positive inner product | Adjoint and positive squares | Obstructions to all-self-adjoint negative-square generators. |
| Hermitian positive matrix with positive trace | Division by trace | Trace-one density and positive-scale quotient. |
| Pauli representation plus trace normalization | Determinant and trace of square | Mixed interior, pure boundary, projectivized future cone. |
| A chosen coordinate bilinear form and `‖r‖<1` | Native `LinearMap.BilinForm` | Positivity and conformal comparison. |
| A differentiable curve and specified metric | Metric pullback and integration | Path length, which does not reconstruct discarded scale. |
| State plus algebra and modular hypotheses | Modular automorphism group | KMS strip and time-orientation identities; separate from metric path length. |
| A specified action or Hamiltonian and symmetry | Variation/commutator | Conservation laws and actual dynamics. |
| A Hamiltonian family, gap, symmetry representation, topology | Topological invariant and bulk-boundary construction | Protected boundary states only under those hypotheses. |

The prose repeatedly skips the middle column. An archetype compiler should
produce that column and expose each missing assumption rather than replace
every arrow with a verbal equivalence.

## Existing native owners and honest reuse boundaries

The following source was inspected in the full `7d6d5ebabccf` checkout.
These are source observations, not a new whole-repository build certificate.

| Owner | Useful declarations/content | Boundary |
|---|---|---|
| `Meta/ArchetypePipeline.lean` | `TypedArchetype Input status`, `promoteToProved`, `discharge`, axiom auditor | Existing native evidence gating should be reused. A phase number is scheduling metadata, not a mathematical implication or an equivalence theorem. |
| `Algebra/ArchetypeInstances.lean` | Registration and promotion of actual Zorn and KAN claims | Demonstrates the existing pattern; theorem substance lies in owner proofs supplied as evidence. |
| `Canonical/PauliHestenesSpinMomentum.lean` | Pauli determinant/trace, null/rank consequences, momentum readout | Some later structures contain assumed action/transport certificates; distinguish those conditional interfaces from the explicit finite determinant proof. |
| `Geometry/PauliParavectorBridge.lean` | Geometry coordinate adapter, determinant and adjugate identities | Already covers finite Minkowski determinant algebra; no need to rebrand it as a new spacetime derivation. |
| `Modular/BlochBallUmegakiAndQuantumSpohn.lean` | `blochState`, `blochState_selfAdjoint_trace_coords`, `purity_defect_and_det_bloch` | Rich existing density/purity and modular context; any bridge must match normalization and hypotheses. |
| `OperatorAlgebra/PeirceBiSandwich/Supertwistor16AndRealBloch.lean` | Real doubled Pauli carrier, Hermitian centralizer, pure projector boundary | Uses a realified four-dimensional carrier. Its ordinary real trace and idempotent ranks differ from complex two-dimensional conventions; transport needs explicit trace factors. |
| `Physics/QuantumRetrodictionInformationGeometry.lean` | Real matrix SLD trace forms and Bures factor 1/4 | Does not give the Bloch-coordinate Klein comparison. |
| `External/Auto/BuresMetricClosedCartography.lean` | Explicit density algebra and a simplified scalar `buresMetric` | Its metric is `(dx²+dy²+dz²)/(1−r²)`, lacking the rank-one term; it cannot be reused as the exact Bures tensor. |
| `External/Auto/BuresInformationGeodesicFlow.lean` | Euclidean finite-shadow quantities | Does not provide a Bures pullback or geodesic theorem. |
| `Projective/BuresMetricStabilization.lean` | Conditional finite-stage metric transport | A concrete analytic metric is supplied, not constructed there. |
| `Algebra/RealPauliCausalCone.lean` | Split-quaternion `(2,2)` determinant transport | Its `purity` is a determinant definition. Do not equate this carrier with positive Hermitian `(1,3)` qubits or ordinary `Tr ρ²`. |

## Typed intermediate layer recommendation

Reuse `TypedArchetype` and supply actual theorem terms. A proved entry should
record the exact parameterized proposition and its evidence. For an implication
`H → C`, the proved object certifies the implication, not that a physical model
supplies `H`.

Keep provenance and status beside the mathematical content. The outgoing
semantic maps should be genuine `AlgHom`, `LinearMap`, `Equiv`, quotient maps,
or explicit pullback identities with commuting-diagram proofs. Two entries
with similar names, shapes, or graph neighborhoods are only candidate matches.
Their carriers and invariants must agree before one can assert an equivalence.

Avoid a bare enum plus ordinal ranking as a substitute for the dependency
graph. A useful edge is an actual construction with a theorem about what it
preserves or forgets. In particular, normalization has both a preservation
certificate (trace one, positivity) and an information-loss certificate
(positive-scale invariance).

## Candidate produced

`candidates/BlochBallMetricComparison.lean` constructs the two full native
real bilinear forms, proves their evaluation formulas and symmetry, certifies
strict positivity on nonzero tangents inside the open ball, proves the bundled
conformal identity and radial/tangential consequences, and disproves a single
constant rescaling using two base points. No compiler was run by this worker;
the parent performs serialized validation. Independent semantic review by the
geometry worker found no mathematical blocker.

The algebraic comparison is a concrete contribution. A matrix SLD/Bures
derivation, analytic boundary lengths, pure-state Kähler charts, and cosmological
interpretations remain separate targets rather than implicit consequences.

## Independent review of the algebra candidate

Read `candidates/CliffordBivectorAction.lean` without running the compiler.
The product commutator, `1/4` bivector normalization, four-term bivector bracket,
and polar-form skewness identity have consistent signs. Native span induction
then proves Lie-subalgebra closure without requiring nondegeneracy. The
orthonormal-plane noncentrality argument uses native Clifford nontriviality
under invertible 2 and is mathematically valid. Pinned Mathlib source confirms
the span-induction binder pattern and the `Algebra.commutes` rewrite idiom.
No mathematical blocker or likely API failure was found by this review.
