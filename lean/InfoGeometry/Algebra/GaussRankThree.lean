/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Gauss rank-3 factorization of complex multiplication (Core B.2, ring-general form)

Corrected statement of the "Gauss 3-multiply identity" claim, translated from
prose to math:

Over **any commutative ring** `R` (e.g. `ZMod p`, where the computation is exact
with no rounding, unlike IEEE-754 floating point which is not a ring), complex
multiplication `(a + b·i)(c + d·i)` factors through **three** scalar
multiplications:

  `m₁ = a·c`, `m₂ = b·d`, `m₃ = (a + b)·(c + d)`,
  real `= m₁ − m₂`, imag `= m₃ − m₁ − m₂`.

Formally, the map `gaussComplexMul : R² × R² → R²` factors as
`gaussRecombine ∘ gaussThreeProducts` where `gaussThreeProducts : R² × R² → R³`
is bilinear (proved componentwise in `gaussThreeProducts_add/smul_left/right`),
i.e. the bilinear rank of complex multiplication over `R` is at most 3
(Gauss; Strassen's bound is unrelated to the rank-2 Strassen matrix product).

This bilinear-rank fact is completely unrelated to cyclotomic Gauss sums
`τ(χ) = Σ χ(a) ζ^a` — different "Gauss". The modular congruence versions
(`gauss_three_mul_real_modEq`, `gauss_three_mul_imag_modEq`) live in
`InfoGeometry.Canonical.OzakiIIGaussComplexCRT`.
-/

namespace InfoGeometry.Algebra.GaussRankThree

variable {R : Type*} [CommRing R]

/-- Complex multiplication as a map `R² × R² → R²`, `(a,b)*(c,d) = (ac−bd, ad+bc)`,
valid over any commutative ring. -/
def gaussComplexMul (z w : R × R) : R × R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Gauss's three products: a bilinear map `R² × R² → R³`. -/
def gaussThreeProducts (z w : R × R) : R × R × R :=
  (z.1 * w.1, z.2 * w.2, (z.1 + z.2) * (w.1 + w.2))

/-- Recombination of the three products back into the complex product. -/
def gaussRecombine (t : R × R × R) : R × R :=
  (t.1 - t.2.1, t.2.2 - t.1 - t.2.1)

/-- **Gauss rank-3 identity**: over any commutative ring, complex multiplication
factors through three scalar multiplications. -/
theorem gauss_rank_three (z w : R × R) :
    gaussRecombine (gaussThreeProducts z w) = gaussComplexMul z w := by
  unfold gaussRecombine gaussThreeProducts gaussComplexMul
  exact Prod.ext (by ring) (by ring)

/-- The factorization as an equation of functions. -/
theorem gauss_factorization :
    gaussComplexMul (R := R) = fun z w => gaussRecombine (gaussThreeProducts z w) :=
  funext fun z => funext fun w => (gauss_rank_three z w).symm

theorem gaussThreeProducts_add_left (z z' w : R × R) :
    gaussThreeProducts (z + z') w = gaussThreeProducts z w + gaussThreeProducts z' w := by
  unfold gaussThreeProducts
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem gaussThreeProducts_add_right (z w w' : R × R) :
    gaussThreeProducts z (w + w') = gaussThreeProducts z w + gaussThreeProducts z w' := by
  unfold gaussThreeProducts
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem gaussThreeProducts_smul_left (c : R) (z w : R × R) :
    gaussThreeProducts (c • z) w = c • gaussThreeProducts z w := by
  unfold gaussThreeProducts
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem gaussThreeProducts_smul_right (z : R × R) (c : R) (w : R × R) :
    gaussThreeProducts z (c • w) = c • gaussThreeProducts z w := by
  unfold gaussThreeProducts
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

end InfoGeometry.Algebra.GaussRankThree

#print axioms InfoGeometry.Algebra.GaussRankThree.gauss_rank_three
#print axioms InfoGeometry.Algebra.GaussRankThree.gauss_factorization
#print axioms InfoGeometry.Algebra.GaussRankThree.gaussThreeProducts_add_left
#print axioms InfoGeometry.Algebra.GaussRankThree.gaussThreeProducts_add_right
#print axioms InfoGeometry.Algebra.GaussRankThree.gaussThreeProducts_smul_left
#print axioms InfoGeometry.Algebra.GaussRankThree.gaussThreeProducts_smul_right
