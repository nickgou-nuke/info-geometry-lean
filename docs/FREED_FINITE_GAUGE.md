# Freed finite gauge theory: algebraic formalization

Source: Daniel S. Freed, *Higher Algebraic Structures and Quantization*,
arXiv:hep-th/9212115v2 (1993), supplied PDF. The relevant calculations are
§§8–9, especially (8.31), (9.14), (9.18)–(9.25). The paper distinguishes its
general assertions from the explicit finite-group computations.

## Formalized dependency chain

1. A group G and an additive abelian coefficient group A give inhomogeneous
   cochains with trivial G-action. A may be an additive circle group.
2. The differential satisfies d₃(d₂ b) = 0. Changing a three-cochain by d₂ b
   preserves the cocycle condition.
3. For right conjugation x^g = g⁻¹ x g, define
   θ(x,g,h) = ω(x,g,h) − ω(g,x^g,h) + ω(g,h,x^(gh)).
   The four cocycle equations telescope to the groupoid two-cocycle identity.
4. A normalized ω gives a genuine Mathlib groupoid. Its arrows x → y are
   (g,a) with x^g = y and a ∈ A. Composition adds the two phases and θ.
   The inverse and both inverse laws are constructed.
5. The tensor phase κ(x,y,g) =
   ω(x,y,g) − ω(x,g,y^g) + ω(g,x^g,y^g)
   satisfies the product-flux compatibility and associator naturality
   identities. The pentagon is the original three-cocycle equation.
6. Replacing ω by ω + d₂ b changes θ by the groupoid coboundary of
   λ(x,g) = b(g,x^g) − b(x,g).
7. The Mathlib comparison identifies d₂ and d₃ with the differentials of
   inhomogeneous cochains for the trivial integer representation. The
   Z₂ example proves that its cocycle is not in the image of Mathlib's
   degree-two differential. Its lifted generator squares to a nonidentity
   central sign, whose square is the identity.

The formulas use additive phases and right conjugation. Freed uses multiplicative
torsors and a left-conjugation convention. The modules establish the stated
cochain identities under the declared convention. They do not identify
particular geometric trivializations with these choices.

## Files

* `FreedFiniteTransgression` contains cochains, the pentagon, transgression,
  and the change-of-cochain formula.
* `FreedTwistedGroupoid` constructs the phase extension as a Mathlib groupoid.
* `FreedTensorCoherence` proves compatibility with product fluxes and
  associator naturality.
* `FreedMathlibCohomology` compares with Mathlib's bar differential.
* `FreedZ2Example` supplies a finite nontrivial example.
* `tests/FreedFiniteGaugeAudit.lean` checks axiom dependencies.

## Boundaries

The Z₂ example has coefficients in ZMod 2. Its nontriviality theorem concerns
that coefficient group. No identification of its class in H³(BZ₂; R/Z) is
asserted. The development does not construct manifolds, bundle groupoids,
geometric transgression, path integrals, a full quasi-Hopf algebra, an R-matrix,
or the equivalence with a modular tensor category. Those require additional
constructions and proofs. The algebraic phase extension is not a proof of
Freed's geometric gluing or reconstruction assertions.
