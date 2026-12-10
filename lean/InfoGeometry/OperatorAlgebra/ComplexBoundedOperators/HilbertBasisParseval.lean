/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# AFP CBO Hilbert-basis and Parseval adapters

This file exposes Mathlib's Hilbert basis existence, reconstruction, and
Parseval identities in the repository CBO namespace.
-/

noncomputable section

open scoped InnerProductSpace
open scoped BigOperators
open scoped lp

namespace InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
namespace HilbertBasisParseval

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hilbertBasis_hasSum_repr (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => b.repr x i • b i) x :=
  b.hasSum_repr x

theorem hilbertBasis_hasSum_repr_symm (b : HilbertBasis ι ℂ E) (f : ℓ²(ι, ℂ)) :
    HasSum (fun i => f i • b i) (b.repr.symm f) :=
  b.hasSum_repr_symm f

/-- Parseval identity in bilinear `HasSum` form. -/
theorem hilbertBasis_parseval_hasSum (b : HilbertBasis ι ℂ E) (x y : E) :
    HasSum (fun i => ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ) ⟪x, y⟫_ℂ :=
  b.hasSum_inner_mul_inner x y

theorem hilbertBasis_parseval_summable (b : HilbertBasis ι ℂ E) (x y : E) :
    Summable (fun i => ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ) :=
  b.summable_inner_mul_inner x y

/-- Parseval identity as a `tsum`. -/
theorem hilbertBasis_parseval_tsum (b : HilbertBasis ι ℂ E) (x y : E) :
    (∑' i, ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ) = ⟪x, y⟫_ℂ :=
  b.tsum_inner_mul_inner x y

/-- Products of the coefficients of two vectors in the same orthonormal
family are absolutely summable, with total mass at most the product of the
vector norms. This is the Hilbert-space estimate used for resolving the
identity at a cut in Chandrasekaran (4.30). Completeness of the family is
needed for the Parseval identity above, whereas the bound uses Bessel's inequality. -/
theorem orthonormal_matrix_elements_absolute {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {e : ι → F} (he : Orthonormal 𝕜 e) (x y : F) :
    (Summable fun i => ‖⟪x, e i⟫_𝕜 * ⟪e i, y⟫_𝕜‖) ∧
      (∑' i, ‖⟪x, e i⟫_𝕜 * ⟪e i, y⟫_𝕜‖) ≤ ‖x‖ * ‖y‖ := by
  have hfinite (s : Finset ι) : (∑ i ∈ s, ‖⟪x, e i⟫_𝕜 * ⟪e i, y⟫_𝕜‖) ≤ ‖x‖ * ‖y‖ := by
    calc
      (∑ i ∈ s, ‖⟪x, e i⟫_𝕜 * ⟪e i, y⟫_𝕜‖) =
          ∑ i ∈ s, ‖⟪e i, x⟫_𝕜‖ * ‖⟪e i, y⟫_𝕜‖ := by
        simp only [norm_mul, norm_inner_symm (𝕜 := 𝕜) x]
      _ ≤ Real.sqrt (∑ i ∈ s, ‖⟪e i, x⟫_𝕜‖ ^ 2) *
          Real.sqrt (∑ i ∈ s, ‖⟪e i, y⟫_𝕜‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ Real.sqrt (‖x‖ ^ 2) * Real.sqrt (‖y‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (he.sum_inner_products_le x))
          (Real.sqrt_le_sqrt (he.sum_inner_products_le y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)]
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

end HilbertBasisParseval
end InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
