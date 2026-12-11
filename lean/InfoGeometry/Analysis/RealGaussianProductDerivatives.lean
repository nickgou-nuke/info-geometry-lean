/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.RealGaussianPairIntegrals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
set_option autoImplicit false

/-!
# Coordinate derivatives and their integrals for anisotropic real Gaussians

The derivative is Mathlib's actual derivative along a coordinate line. The
finite-product integral theorem applies to Cartesian Lebesgue measure. No
assumed derivative or overlap table enters the construction.
-/

noncomputable section

namespace InfoGeometry.Analysis.RealGaussianPairIntegrals

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem productOverlap_symm {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) :
    productOverlap a b r t = productOverlap b a t r := by
  apply Finset.prod_congr rfl
  intro i _
  exact overlapValue_symm (ha i) (hb i) (r i) (t i)

/-- Differentiate a scalar function along the `i`th coordinate at `x`. -/
def coordinateDerivative (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

theorem productEnvelope_update (a r x : ι → ℝ) (i : ι) (s : ℝ) :
    productEnvelope a r (Function.update x i s) =
      envelope (a i) (r i) s *
        ∏ j ∈ Finset.univ.erase i, envelope (a j) (r j) (x j) := by
  unfold productEnvelope
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_productEnvelope_coordinate (a r x : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => productEnvelope a r (Function.update x i s))
      (-a i * (x i - r i) * productEnvelope a r x) (x i) := by
  have hf : (fun s : ℝ => productEnvelope a r (Function.update x i s)) =
      (fun s : ℝ => envelope (a i) (r i) s *
        ∏ j ∈ Finset.univ.erase i, envelope (a j) (r j) (x j)) := by
    funext s
    exact productEnvelope_update a r x i s
  rw [hf]
  convert (hasDerivAt_envelope (a i) (r i) (x i)).mul_const
    (∏ j ∈ Finset.univ.erase i, envelope (a j) (r j) (x j)) using 1
  unfold productEnvelope
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

theorem coordinateDerivative_productEnvelope (a r x : ι → ℝ) (i : ι) :
    coordinateDerivative (productEnvelope a r) i x =
      -a i * (x i - r i) * productEnvelope a r x :=
  (hasDerivAt_productEnvelope_coordinate a r x i).deriv

theorem product_pair_derivative_factorization (a b r t x : ι → ℝ) (i : ι) :
    productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x =
      ∏ j, if j = i then envelope (a j) (r j) (x j) *
        deriv (envelope (b j) (t j)) (x j)
      else envelope (a j) (r j) (x j) * envelope (b j) (t j) (x j) := by
  rw [coordinateDerivative_productEnvelope]
  have hfactor (j : ι) :
      (if j = i then envelope (a j) (r j) (x j) *
          deriv (envelope (b j) (t j)) (x j)
        else envelope (a j) (r j) (x j) * envelope (b j) (t j) (x j)) =
      (if j = i then -b j * (x j - t j) else 1) *
        (envelope (a j) (r j) (x j) * envelope (b j) (t j) (x j)) := by
    by_cases h : j = i
    · simp only [h, ite_true, deriv_envelope]
      ring
    · simp only [h, ite_false, one_mul]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', ← productEnvelope_mul]
  ring

theorem integrable_product_pair_derivative {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) (i : ι) :
    Integrable (fun x : ι → ℝ =>
      productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x) := by
  simp_rw [product_pair_derivative_factorization]
  apply Integrable.fintype_prod (f := fun j (x : ℝ) =>
    if j = i then envelope (a j) (r j) x * deriv (envelope (b j) (t j)) x
    else envelope (a j) (r j) x * envelope (b j) (t j) x)
  intro j
  by_cases h : j = i
  · simp only [h, ite_true]
    exact integrable_pair_deriv (ha i) (hb i) (r i) (t i)
  · simp only [h, ite_false]
    exact integrable_pair (ha j) (hb j) (r j) (t j)

theorem integral_product_pair_derivative {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) (i : ι) :
    (∫ x : ι → ℝ,
      productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x) =
      (a i * b i * (t i - r i) / (a i + b i)) * productOverlap a b r t := by
  simp_rw [product_pair_derivative_factorization]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (x : ℝ) => if j = i then envelope (a j) (r j) x *
      deriv (envelope (b j) (t j)) x
    else envelope (a j) (r j) x * envelope (b j) (t j) x)]
  have hfactor (j : ι) :
      (∫ x : ℝ, if j = i then envelope (a j) (r j) x *
        deriv (envelope (b j) (t j)) x
      else envelope (a j) (r j) x * envelope (b j) (t j) x) =
      (if j = i then a j * b j * (t j - r j) / (a j + b j) else 1) *
        overlapValue (a j) (b j) (r j) (t j) := by
    by_cases h : j = i
    · simp only [h, ite_true]
      exact integral_pair_deriv (ha i) (hb i) (r i) (t i)
    · simp only [h, ite_false, one_mul]
      exact integral_pair (ha j) (hb j) (r j) (t j)
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

end InfoGeometry.Analysis.RealGaussianPairIntegrals
