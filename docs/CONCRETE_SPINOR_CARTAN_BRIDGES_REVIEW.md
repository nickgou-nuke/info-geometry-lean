# Independent source review and notation corrections

**Review status:** independent source-based A–A review; this is not compiled
acceptance. The reviewer ran no Lean process or build and made no owner
changes. Base-source comparisons use
`e2aa23c786c63c8992e8936346ed5f7782e4e164`; candidate paths below identify the
proposed sources. Parent compilation results are a separate validation record.

## Candidate review

| Candidate | Independent finding | Exact qualification |
|---|---|---|
| [`BilinearFormScaling.lean`](../lean/InfoGeometry/Core/BilinearFormScaling.lean), declarations at 23 and 56 | No mathematical defect found. Nonzero scalar multiplication preserves and reflects both separating conditions. The scalar-detection iff retains the necessary hypotheses. | Integral-domain cancellation is used; the final iff also needs `B.Nondegenerate` and `[Nontrivial V]`. Pinned Mathlib defines `Nondegenerate` as the conjunction of left and right separation. |
| [`CliffordReadoutBilinear.lean`](../lean/InfoGeometry/Clifford/CliffordReadoutBilinear.lean), 29, 61, 97, 115 | The native Clifford anticommutator has the correct factor two. Its half-readout is `ω 1 * associated Q v w`; the bundled-form equality and nondegeneracy criterion follow. | Base-form nondegeneracy is explicitly assumed, and the scalar iff excludes a trivial vector carrier. No positivity or spinor-nonvanishing inference is made. |
| [`EmergentSpacetimeBilinear.lean`](../lean/InfoGeometry/Physics/EmergentSpacetimeBilinear.lean), appended declarations at 129–249 | The concrete `Q55` associated form is proved nondegenerate by the existing positive and negative coordinate vectors. The final scalar is exactly the signed Krein norm squared. | The metric carrier is native `V55 = ℝ⁵ × ℝ⁵`. The result is neither a four-dimensional Lorentzian identification nor nondegeneracy of the bilinear form on the whole operator algebra. Nonzero spinors can have zero signed unit readout. |
| [`TorsionSpinorCurrent.lean`](../lean/InfoGeometry/Canonical/TorsionSpinorCurrent.lean), 48, 106, 156, 195, 212, 237 | The real axial-dual tensor, orientation, determinant law, and actual `SL(2,ℂ)` pullback are mathematically consistent. Three slots remain active, with a nonzero first-slot-sensitive witness. | `S_abc = ε_abcd Σ^d` is a covariant three-form. The determinant rows are `(u,v,w,Σ)`, giving `S_123 = -Σ⁰`. Its finite stress consumer still uses its existing Euclidean contractions; Lorentz covariance of that stress is not established by this tensor theorem. |
| [`DiracTripleReality.lean`](../lean/InfoGeometry/Canonical/DiracTripleReality.lean), 38, 81, 124, 137, 207, 299 | The normalized alternating triple is Dirac anti-adjoint. Therefore the raw real part vanishes. The phased expectation, witness, and condensate normalization have the correct signs. Similarity and bilinear transport retain noncommutative multiplication order. | `imaginarySpinCurrent = Im(z) = Re(-i z)`, where `z = ψ†γ⁰γ^[abc]ψ`. The generic frame theorem transports the metric and gamma frame and assumes `T*S=1`; it is not itself a constructed Lorentz vector-index action. |
| [`TorsionSpinorGammaBridge.lean`](../lean/InfoGeometry/Canonical/TorsionSpinorGammaBridge.lean), 66, 72, 83, 133 | The public source type and existing antisymmetry theorem type are preserved. The replacement uses all three lowered indices and an explicit phase. No extra assumption is added to the public source API. | The source value intentionally changes. It is `Re(ψ†γ⁰ i γ_[abc] ψ) = -η_aa η_bb η_cc Im(z)`. This is not the old first-index-independent bivector readout. |

### Sign and matrix-order checks

For `tripleWitness = (1,0,0,0)`, the owner matrices give
`rawTripleBilinear ... 0 1 2 = -i`. Consequently the candidate witnesses
`imaginarySpinCurrent ... 0 1 2 = -1`,
`condensateSpinorSource ... 0 1 2 = 1/2`, and
`gammaSpinorSource ... 0 1 2 = 1` agree. The last source uses `+i` and
lowered gamma indices, whereas `imaginarySpinCurrent` uses `-i` on the upper
triple. These different conventions are explicit and must remain visible.

The condensate identity is correctly

\[
\operatorname{Re}\bigl(\bar\psi\gamma^a\Sigma^{bc}\psi\bigr)
=-\tfrac12\operatorname{Im}
  \bigl(\bar\psi\gamma^{[a}\gamma^b\gamma^{c]}\psi\bigr),
\qquad \Sigma^{bc}=\tfrac{i}{4}[\gamma^b,\gamma^c].
\]

Repeated-index vector terms have imaginary expectation after the extra
factor `i`, so their real parts vanish. Thus this statement is valid also
when indices repeat; it is not only a distinct-index formula.

The proof of triple similarity uses actual matrix products and the existing
`ring_conj_mul_change_basis`. Word cancellation is justified by `T*S=1`.
The `module` proofs only rearrange additive combinations of fixed words;
the scalar `ring` proofs follow entry expansion. No commutativity of the
matrix algebra is assumed.

**API boundary:** `Idx`, `realPartReadout`, `lorentzGenerator_swap`,
`bivectorBilinear_antisymm`, `gammaSpinorSource`, and
`gammaSpinorTorsion_antisymm` keep their names and types. The latter theorem
still delegates to `spinorTorsion_antisymm`. The source's defining values
change as required. The source search found only aggregate imports of the
old owner (`CoverageClosure` and `AllExhaustive`) and no additional direct
consumer of the old source formula in the searched source lanes.

**Remaining identification boundary:** the real-eight-component axial-dual
source and the complex-four-component gamma source are each constructed,
but their equality through a particular realification/intertwiner is not
proved by these candidates. Their separate covariance and normalization
theorems must not be conflated into that missing identification.

## Independently reviewed focused completions

[`LorentzianVectorSolderingEquivariance`](../lean/InfoGeometry/Canonical/LorentzianVectorSolderingEquivariance.lean)
constructs the genuine unit representation
`D_g=diag(g,(g⁻¹)†)` and proves the existing paired Pauli vector map is
equivariant on its four-dimensional real range. The lower block follows
from adjugation, which applies also to singular/null Pauli matrices. The
review checked the common sigma-two convention, reversed adjugate product
order, inverse-adjoint Weyl action, and `frameTransport` inverse convention.
The full-odd dimension obstruction and missing derivation lane remain.

[`HestenesNullRotationPolynomial`](../lean/InfoGeometry/Canonical/HestenesNullRotationPolynomial.lean)
constructs `U=1+C(B)X`, with `B=(gamma 0+gamma 3)*gamma 1` and `B²=0`.
Every real specialization is in native Mathlib `spinGroup Q14`, through
an explicit product of two vectors with quadratic value `-1`. The review
checked the actual Pin-star convention, even membership, ordered products,
and the nonzero current derivative coefficient `-2 • gamma 1`. The rotor
derivative is nonzero; its constant connection has zero derivative.

These are source reviews. Their completed elaboration and axiom inspections
must be recorded separately before accepting the Lean artifacts.

## Item 7: owner-specific notation

The same displayed letters label different mathematical objects. The
following table gives the actual declarations rather than a universal
interpretation of those letters.

| Displayed notation | Actual owner/declarations | Exact object and law | Required distinction |
|---|---|---|---|
| Split-octonion `N±` | [`Canonical/SplitOctonionThreeColorChiralRelations.lean`](../lean/InfoGeometry/Canonical/SplitOctonionThreeColorChiralRelations.lean): `InfoGeometry.Canonical.modularNPlus`, `modularNMinus` at 11–15; square and mixed-product theorems at 58–102 | Native rational split-octonions `(1 ± fundamentalSymmetry)/2`, with the actual `splitOctonionMulQ` product. Each is idempotent; both ordered mixed products vanish. | These are the diagonal Peirce idempotents, not the off-diagonal square-zero charges called `N±` in the associative Peirce spine. |
| Split-octonion `Σ±(c)` | Same owner: `modularSigmaPlus`, `modularSigmaMinus` at 17–21; laws at 104–148 | `(modularJ c ∓ phaseAxis c)/2`. Each squares to zero; the ordered opposite products are `modularNPlus` and `modularNMinus`. | These are the color-indexed square-zero generators in this native owner. The product is nonassociative; associative Peirce lemmas cannot be transplanted without a representation bridge. |
| Associative Peirce `N₊`, `N₋` | [`OperatorAlgebra/PeirceSpine/Basic.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean): `conePlus P A`, `coneMinus P C` at 50–52; laws at 102 and 110 | `P*A*(1-P)` and `(1-P)*C*P`. In an associative ring, under `P*P=P`, any two upper-corner elements multiply to zero, and similarly for lower-corner elements. | The diagonal idempotents here are `P` and `1-P`. Neither corner charge is generally an idempotent. |
| Peirce grading `S` | Same Basic owner: `invS P` at 48; [`PeirceSpine/Supercharge.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Supercharge.lean): `parityConj` at 36 and `parityConj_involutive_ring_action` at 164 | `S=P-(1-P)=2P-1`, with `S²=1` when `P²=P`; parity acts as `X ↦ S*X*S`. | This is an involution derived from one idempotent. It is not a generic tripotent with a nonzero middle eigenspace. |
| Tripotent and its middle cut | [`Physics/Algebra/TripotentPeirceProjectors.lean`](../lean/InfoGeometry/Physics/Algebra/TripotentPeirceProjectors.lean): `InfoGeometry.Physics.Algebra.projPos`, `projNeg`, `projZero` at 27–29; [`PeirceSpine/TripotentParity.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/TripotentParity.lean): `invS_projZero_eq`, `invS_projZero_sq` at 70–83 | For `T³=T`, `P±=(T²±T)/2` and `P₀=1-T²`. The middle-cut parity involution is `invS(P₀)=1-2T²`, not `T`. | Involution and tripotence are different hypotheses. Integer parity is related to `parityConj (projZero T)` by `InfoGeometry.Core.TripotentAdjoint.parityConj_projZero_of_mem_adGrade` in [`Core/TripotentIntegerGrading.lean`](../lean/InfoGeometry/Core/TripotentIntegerGrading.lean) at 132–141: weights `±1` are odd, `-2,0,2` even. |
| RealChiral diagonal action `(g,g)` | [`Physics/RealChiralLorentzRepresentation.lean`](../lean/InfoGeometry/Physics/RealChiralLorentzRepresentation.lean): `ChiralCarrier`, `diagonalRepresentation`, `chirality` at 21, 25, 42; underlying [`RealSpinorLorentzRepresentation.lean`](../lean/InfoGeometry/Physics/RealSpinorLorentzRepresentation.lean): `realSpinorRepresentation` at 24 | Two copies of the defining complex two-spinor action, each restricted to real scalars: `(ψ₁,ψ₂) ↦ (gψ₁,gψ₂)`. The sheet grading is `(ψ₁,-ψ₂)`. | The two sheets do not implement opposite complex Weyl representations merely by being named chiral. |
| Opposite Weyl action `(g,(g⁻¹)†)` | [`OperatorAlgebra/RealWeylAdjointSpinRepresentation.lean`](../lean/InfoGeometry/OperatorAlgebra/RealWeylAdjointSpinRepresentation.lean): `rightWeyl` at 47, `rightWeylRepresentation` at 75, `chiralSpinPair` at 85, `actWeylPair` at 99 | The right Weyl factor is inverse-adjoint; inverse and adjoint each reverse multiplication, so their composite is a homomorphism. The paired spinor action is exactly `(gψL,(g⁻¹)†ψR)`. | Do not substitute the right multiplier `g†` from the Hermitian-vector action `X ↦ gXg†` for the right-handed spinor representation. `rightAdjointMultiplier_mul_reverse` at 40 records that multiplier's opposite product order. |

## Review disposition

No mathematical sign, normalization, or matrix-ring defect was found in the
reviewed statements at their explicit scope. The qualifications above are
part of the source contract. Acceptance still requires the parent's exact
source compilation and required consumer checks; this memo does not certify
those executions.
