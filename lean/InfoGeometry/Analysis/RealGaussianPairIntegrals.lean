/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false

/-!
# Overlaps and first derivatives of real Gaussian envelopes

These are actual Lebesgue integrals, with integrability and derivative proofs.
`a` is a positive precision in the amplitude, so the normalized probability
variance of `envelope a r` is `1 / (2*a)`. Finite products give anisotropic
envelopes in a fixed coordinate frame. Oscillatory phases, complex widths,
Lorentz transformations, and positive-energy projection are separate questions.
-/

noncomputable section

namespace InfoGeometry.Analysis.RealGaussianPairIntegrals

open MeasureTheory
open scoped BigOperators

/-- A real, unnormalized Gaussian amplitude with precision `a` and center `r`. -/
def envelope (a r x : ℝ) : ℝ := Real.exp (-a * (x - r) ^ 2 / 2)

/-- Center of the product of two Gaussian amplitudes. -/
def pairCenter (a b r t : ℝ) : ℝ := (a * r + b * t) / (a + b)

/-- The spatial separation factor obtained by completing the square. -/
def pairFactor (a b r t : ℝ) : ℝ :=
  Real.exp (-a * b * (r - t) ^ 2 / (2 * (a + b)))

/-- The evaluated one-dimensional overlap, before normalization of the orbitals. -/
def overlapValue (a b r t : ℝ) : ℝ :=
  pairFactor a b r t * Real.sqrt (2 * Real.pi / (a + b))

theorem envelope_pos (a r x : ℝ) : 0 < envelope a r x := Real.exp_pos _

theorem completed_square (a b r t x : ℝ) (hs : a + b ≠ 0) :
    -a * (x - r) ^ 2 / 2 + -b * (x - t) ^ 2 / 2 =
      -a * b * (r - t) ^ 2 / (2 * (a + b)) +
        -((a + b) / 2) * (x - pairCenter a b r t) ^ 2 := by
  unfold pairCenter
  field_simp [hs]
  ring

theorem envelope_mul_envelope (a b r t x : ℝ) (hs : a + b ≠ 0) :
    envelope a r x * envelope b t x =
      pairFactor a b r t *
        Real.exp (-((a + b) / 2) * (x - pairCenter a b r t) ^ 2) := by
  rw [envelope, envelope, ← Real.exp_add, completed_square a b r t x hs,
    Real.exp_add]
  rfl

theorem integrable_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    Integrable (fun x : ℝ => envelope a r x * envelope b t x) := by
  have hs : 0 < (a + b) / 2 := by positivity
  have h := ((integrable_exp_neg_mul_sq hs).comp_sub_right
    (pairCenter a b r t)).const_mul (pairFactor a b r t)
  simpa only [envelope_mul_envelope a b r t _ (ne_of_gt (add_pos ha hb))] using h

theorem integral_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    (∫ x : ℝ, envelope a r x * envelope b t x) = overlapValue a b r t := by
  simp_rw [envelope_mul_envelope a b r t _ (ne_of_gt (add_pos ha hb))]
  rw [integral_const_mul,
    integral_sub_right_eq_self
      (fun x : ℝ => Real.exp (-((a + b) / 2) * x ^ 2)) (pairCenter a b r t),
    integral_gaussian]
  unfold overlapValue
  congr 2
  rw [div_div_eq_mul_div]
  ring

theorem overlapValue_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    0 < overlapValue a b r t := by
  unfold overlapValue pairFactor
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (div_pos
    (mul_pos (by norm_num) Real.pi_pos) (add_pos ha hb)))

theorem overlapValue_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    overlapValue a b r t = overlapValue b a t r := by
  rw [← integral_pair ha hb, ← integral_pair hb ha]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

/-- Oddness gives zero for Mathlib's totalized integral. For `s ≤ 0` this
does not assert convergence; every Gaussian application below has `s > 0`. -/
theorem integral_centered_linear_gaussian (s : ℝ) :
    (∫ x : ℝ, x * Real.exp (-s * x ^ 2)) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-s * x ^ 2))
    (volume : Measure ℝ)
  have hneg : (fun x : ℝ => (-x) * Real.exp (-s * (-x) ^ 2)) =
      (fun x : ℝ => -(x * Real.exp (-s * x ^ 2))) := by
    funext x
    rw [neg_sq, neg_mul]
  rw [hneg, integral_neg] at h
  linarith

theorem integrable_centered_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    Integrable (fun x : ℝ =>
      (x - pairCenter a b r t) * (envelope a r x * envelope b t x)) := by
  have hs : 0 < (a + b) / 2 := by positivity
  have h := ((integrable_mul_exp_neg_mul_sq hs).comp_sub_right
    (pairCenter a b r t)).const_mul (pairFactor a b r t)
  convert h using 1
  funext x
  rw [envelope_mul_envelope a b r t x (ne_of_gt (add_pos ha hb))]
  ring

theorem integral_centered_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    (∫ x : ℝ, (x - pairCenter a b r t) *
      (envelope a r x * envelope b t x)) = 0 := by
  have hf : (fun x : ℝ => (x - pairCenter a b r t) *
      (envelope a r x * envelope b t x)) =
      (fun x : ℝ => pairFactor a b r t * ((x - pairCenter a b r t) *
        Real.exp (-((a + b) / 2) * (x - pairCenter a b r t) ^ 2))) := by
    funext x
    rw [envelope_mul_envelope a b r t x (ne_of_gt (add_pos ha hb))]
    ring
  rw [hf, integral_const_mul,
    integral_sub_right_eq_self
      (fun x : ℝ => x * Real.exp (-((a + b) / 2) * x ^ 2)) (pairCenter a b r t),
    integral_centered_linear_gaussian, mul_zero]

theorem integrable_linear_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t u : ℝ) :
    Integrable (fun x : ℝ => (x - u) * (envelope a r x * envelope b t x)) := by
  have h := (integrable_centered_pair ha hb r t).add
    ((integrable_pair ha hb r t).const_mul (pairCenter a b r t - u))
  convert h using 1
  funext x
  simp only [Pi.add_apply]
  ring

theorem integral_linear_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t u : ℝ) :
    (∫ x : ℝ, (x - u) * (envelope a r x * envelope b t x)) =
      (pairCenter a b r t - u) * overlapValue a b r t := by
  have hf : (fun x : ℝ => (x - u) * (envelope a r x * envelope b t x)) =
      (fun x : ℝ => (x - pairCenter a b r t) *
        (envelope a r x * envelope b t x) + (pairCenter a b r t - u) *
          (envelope a r x * envelope b t x)) := by
    funext x
    ring
  rw [hf, integral_add (integrable_centered_pair ha hb r t)
    ((integrable_pair ha hb r t).const_mul _), integral_centered_pair ha hb,
    zero_add, integral_const_mul, integral_pair ha hb]

theorem hasDerivAt_envelope (a r x : ℝ) :
    HasDerivAt (envelope a r) (-a * (x - r) * envelope a r x) x := by
  have h := (((hasDerivAt_id x).sub_const r).pow 2).const_mul (-a)
  have h' := (h.div_const 2).exp
  refine h'.congr_deriv ?_
  dsimp [envelope]
  ring

theorem deriv_envelope (a r x : ℝ) :
    deriv (envelope a r) x = -a * (x - r) * envelope a r x :=
  (hasDerivAt_envelope a r x).deriv

theorem pair_deriv_eq (a b r t x : ℝ) :
    envelope a r x * deriv (envelope b t) x =
      -b * ((x - t) * (envelope a r x * envelope b t x)) := by
  rw [deriv_envelope]
  ring

theorem integrable_pair_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    Integrable (fun x : ℝ => envelope a r x * deriv (envelope b t) x) := by
  simp_rw [pair_deriv_eq]
  exact (integrable_linear_pair ha hb r t t).const_mul (-b)

theorem integral_pair_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    (∫ x : ℝ, envelope a r x * deriv (envelope b t) x) =
      (a * b * (t - r) / (a + b)) * overlapValue a b r t := by
  simp_rw [pair_deriv_eq]
  rw [integral_const_mul, integral_linear_pair ha hb]
  have hcoeff : -b * (pairCenter a b r t - t) = a * b * (t - r) / (a + b) := by
    unfold pairCenter
    field_simp
    ring
  rw [← mul_assoc, hcoeff]

theorem integral_pair_deriv_skew {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t : ℝ) :
    (∫ x : ℝ, envelope a r x * deriv (envelope b t) x) =
      -(∫ x : ℝ, envelope b t x * deriv (envelope a r) x) := by
  rw [integral_pair_deriv ha hb, integral_pair_deriv hb ha,
    overlapValue_symm ha hb r t]
  ring

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

/-- An anisotropic real amplitude in fixed Cartesian coordinates. -/
def productEnvelope (a r x : ι → ℝ) : ℝ := ∏ i, envelope (a i) (r i) (x i)

/-- Product of the evaluated one-dimensional overlaps. -/
def productOverlap (a b r t : ι → ℝ) : ℝ :=
  ∏ i, overlapValue (a i) (b i) (r i) (t i)

theorem productEnvelope_mul (a b r t x : ι → ℝ) :
    productEnvelope a r x * productEnvelope b t x =
      ∏ i, envelope (a i) (r i) (x i) * envelope (b i) (t i) (x i) := by
  simp only [productEnvelope, Finset.prod_mul_distrib]

theorem integrable_product_pair {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) :
    Integrable (fun x : ι → ℝ => productEnvelope a r x * productEnvelope b t x) := by
  simp_rw [productEnvelope_mul]
  exact Integrable.fintype_prod
    (f := fun i (x : ℝ) => envelope (a i) (r i) x * envelope (b i) (t i) x)
    (fun i => integrable_pair (ha i) (hb i) (r i) (t i))

theorem integral_product_pair {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) :
    (∫ x : ι → ℝ, productEnvelope a r x * productEnvelope b t x) =
      productOverlap a b r t := by
  simp_rw [productEnvelope_mul]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i (x : ℝ) => envelope (a i) (r i) x * envelope (b i) (t i) x)]
  exact Finset.prod_congr rfl (fun i _ => integral_pair (ha i) (hb i) (r i) (t i))

theorem productOverlap_pos {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : ι → ℝ) :
    0 < productOverlap a b r t :=
  Finset.prod_pos (fun i _ => overlapValue_pos (ha i) (hb i) (r i) (t i))

end FiniteCoordinates

end InfoGeometry.Analysis.RealGaussianPairIntegrals
