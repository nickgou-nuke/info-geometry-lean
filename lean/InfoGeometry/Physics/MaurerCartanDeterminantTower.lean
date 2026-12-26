/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.AssociativeGaugeConnection
import InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge

/-!
# Frame convention and determinant curvature

The associative gauge owner uses the left conjugation convention. This bridge
uses the inverse frame change, matching the local connection formula in
EntropyDeRhamBerryHolonomyBridge. All statements are algebraic in specified
Leibniz directions. Products here are associative products, not exterior
powers of differential forms.
-/

noncomputable section

namespace InfoGeometry.Physics.MaurerCartanDeterminantTower

open InfoGeometry.Geometry.AssociativeGaugeConnection

variable {R A : Type*} [Ring R] [Ring A] [Module R A] [SMulCommClass R A A]

omit [SMulCommClass R A A] in
theorem leibniz_unit_inverse (D : Module.End R A) (hD : IsLeibniz D) (g : Aˣ) :
    D (↑g⁻¹ : A) = -((↑g⁻¹ : A) * D (g : A) * (↑g⁻¹ : A)) := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    simp only [one_mul, mul_one] at h
    exact add_eq_left.mp h.symm
  have h := hD (g : A) (↑g⁻¹ : A)
  rw [Units.mul_inv, h1] at h
  have hh := congrArg (fun x : A => (↑g⁻¹ : A) * x) h
  simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

omit [SMulCommClass R A A] in
/-- The right-frame convention is g⁻¹ a g + g⁻¹ Dg. -/
theorem frame_potential (D : Module.End R A) (hD : IsLeibniz D)
    (a : A) (g : Aˣ) :
    gaugePotential D a g⁻¹ =
      (↑g⁻¹ : A) * a * (g : A) + (↑g⁻¹ : A) * D (g : A) := by
  simp only [gaugePotential, conjugate, inv_inv, leibniz_unit_inverse D hD g]
  simp only [mul_assoc, neg_mul, sub_neg_eq_add, Units.inv_mul, mul_one]

/-- The pure-frame connection has zero curvature in commuting directions. -/
theorem frame_flat (D E : Module.End R A) (hD : IsLeibniz D) (hE : IsLeibniz E)
    (hDE : ∀ x, D (E x) = E (D x)) (g : Aˣ) :
    curvature D E ((↑g⁻¹ : A) * D (g : A)) ((↑g⁻¹ : A) * E (g : A)) = 0 := by
  have hd := frame_potential D hD 0 g
  have he := frame_potential E hE 0 g
  simp only [mul_zero, zero_mul, zero_add] at hd he
  rw [← hd, ← he, curvature_gauge_covariant D E hD hE hDE]
  simp [curvature, conjugate]

/-- Covariance in the frame convention used by the local determinant bridge. -/
theorem frame_curvature (D E : Module.End R A) (hD : IsLeibniz D) (hE : IsLeibniz E)
    (hDE : ∀ x, D (E x) = E (D x)) (a b : A) (g : Aˣ) :
    curvature D E
      ((↑g⁻¹ : A) * a * (g : A) + (↑g⁻¹ : A) * D (g : A))
      ((↑g⁻¹ : A) * b * (g : A) + (↑g⁻¹ : A) * E (g : A)) =
      (↑g⁻¹ : A) * curvature D E a b * (g : A) := by
  rw [← frame_potential D hD, ← frame_potential E hE,
    curvature_gauge_covariant D E hD hE hDE]
  simp [conjugate]

omit [SMulCommClass R A A] in
theorem conjugate_power (g : Aˣ) (x : A) (k : ℕ) :
    conjugate g (x ^ k) = (conjugate g x) ^ k := by
  induction k with
  | zero => simp [conjugate]
  | succ k ih =>
    rw [pow_succ, ← conjugate_mul, ih, pow_succ]

/-- Every cyclic trace of a curvature power is frame invariant. This is
an algebraic ingredient of Chern–Weil theory. -/
theorem trace_curvature_power_frame (D E : Module.End R A)
    (hD : IsLeibniz D) (hE : IsLeibniz E) (hDE : ∀ x, D (E x) = E (D x))
    (τ : A →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (a b : A) (g : Aˣ) (k : ℕ) :
    τ ((curvature D E
      ((↑g⁻¹ : A) * a * (g : A) + (↑g⁻¹ : A) * D (g : A))
      ((↑g⁻¹ : A) * b * (g : A) + (↑g⁻¹ : A) * E (g : A))) ^ k) =
        τ ((curvature D E a b) ^ k) := by
  rw [frame_curvature D E hD hE hDE]
  have hc : (↑g⁻¹ : A) * curvature D E a b * (g : A) =
      conjugate g⁻¹ (curvature D E a b) := rfl
  rw [hc, ← conjugate_power, cyclic_conjugate τ hτ]

/-- The trace of the pure-frame logarithmic form is closed in commuting
directions, for a trace compatible with the coefficient algebra. -/
theorem trace_frame_closed (D E : Module.End R A) (hD : IsLeibniz D)
    (hE : IsLeibniz E) (hDE : ∀ x, D (E x) = E (D x))
    (τ : A →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (g : Aˣ) :
    τ (D ((↑g⁻¹ : A) * E (g : A))) =
      τ (E ((↑g⁻¹ : A) * D (g : A))) := by
  have h := congrArg τ (frame_flat D E hD hE hDE g)
  simp only [curvature, map_sub, map_add, map_zero] at h
  rw [hτ ((↑g⁻¹ : A) * D (g : A)) ((↑g⁻¹ : A) * E (g : A))] at h
  exact sub_eq_zero.mp (by simpa only [add_sub_cancel_right] using h)

/-- The determinant curvature in the local bridge agrees with the trace
of the transformed curvature in commuting coefficient directions. -/
theorem determinant_curvature_frame {n : Type*} [Fintype n] [DecidableEq n]
    (D E : Module.End ℂ (Matrix n n ℂ))
    (hD : IsLeibniz D) (hE : IsLeibniz E) (hDE : ∀ x, D (E x) = E (D x))
    (a b : Matrix n n ℂ) (g : (Matrix n n ℂ)ˣ) :
    Matrix.trace (curvature D E
      ((↑g⁻¹ : Matrix n n ℂ) * a * (g : Matrix n n ℂ) +
        (↑g⁻¹ : Matrix n n ℂ) * D (g : Matrix n n ℂ))
      ((↑g⁻¹ : Matrix n n ℂ) * b * (g : Matrix n n ℂ) +
        (↑g⁻¹ : Matrix n n ℂ) * E (g : Matrix n n ℂ))) =
      InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge.determinantCurvatureComponent
        (Matrix.trace (D b)) (Matrix.trace (E a)) := by
  rw [frame_curvature D E hD hE hDE]
  rw [Matrix.trace_mul_comm (_ * _) _, ← Matrix.mul_assoc]
  simp [curvature,
    InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge.determinantCurvatureComponent,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm a b]

section GradedTrace

variable {B : Type*} [Ring B]

/-- On powers of a degree-one element, the graded Leibniz rule and
Maurer–Cartan equation force the even powers to have zero differential.
The differential is represented by an additive map on the ambient algebra. -/
theorem differential_even_power (d : B →+ B) (θ : B)
    (h1 : d 1 = 0) (hθ : d θ = -(θ ^ 2))
    (hleib : ∀ x, d (θ * x) = d θ * x - θ * d x) (k : ℕ) :
    d (θ ^ (2 * k)) = 0 := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [show 2 * (k + 1) = 1 + (1 + 2 * k) by omega,
      pow_add, pow_one, pow_add, pow_one, hleib, hleib, ih, hθ]
    noncomm_ring

/-- The differential of an odd power is minus the following even power. -/
theorem differential_odd_power (d : B →+ B) (θ : B)
    (h1 : d 1 = 0) (hθ : d θ = -(θ ^ 2))
    (hleib : ∀ x, d (θ * x) = d θ * x - θ * d x) (k : ℕ) :
    d (θ ^ (2 * k + 1)) = -(θ ^ (2 * k + 2)) := by
  rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_one,
    hleib, differential_even_power d θ h1 hθ hleib, hθ]
  rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
  noncomm_ring

/-- Graded cyclicity kills the trace of even powers and hence closes the
odd trace tower. The sign hypothesis is the graded cyclic trace law for
θ and its odd powers. -/
theorem trace_odd_power_closed {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (τ : B →+ M) (d : B →+ B) (θ : B)
    (h1 : d 1 = 0) (hθ : d θ = -(θ ^ 2))
    (hleib : ∀ x, d (θ * x) = d θ * x - θ * d x)
    (hcyc : ∀ k : ℕ, τ (θ * θ ^ (2 * k + 1)) =
      -(τ (θ ^ (2 * k + 1) * θ))) (k : ℕ) :
    τ (d (θ ^ (2 * k + 1))) = 0 := by
  rw [differential_odd_power d θ h1 hθ hleib, map_neg]
  have hc := hcyc k
  rw [← pow_succ', ← pow_succ] at hc
  have hc' : τ (θ ^ (2 * k + 2)) = -(τ (θ ^ (2 * k + 2))) := by
    simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using hc
  have hz : (2 : ℕ) • τ (θ ^ (2 * k + 2)) = 0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hc'
  rw [(nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp hz, neg_zero]

/-- A trace that is a cochain map sends the odd powers to cocycles. -/
theorem trace_odd_power_cocycle {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (τ : B →+ M) (d : B →+ B) (dS : M →+ M)
    (θ : B) (h1 : d 1 = 0) (hθ : d θ = -(θ ^ 2))
    (hleib : ∀ x, d (θ * x) = d θ * x - θ * d x)
    (hcyc : ∀ k : ℕ, τ (θ * θ ^ (2 * k + 1)) =
      -(τ (θ ^ (2 * k + 1) * θ)))
    (hco : ∀ x, dS (τ x) = τ (d x)) (k : ℕ) :
    dS (τ (θ ^ (2 * k + 1))) = 0 := by
  rw [hco]
  exact trace_odd_power_closed τ d θ h1 hθ hleib hcyc k

/-- Substitution of the pure-gauge Maurer–Cartan equation into the cubic
Chern–Simons expression. The rational coefficient fixes the normalization. -/
theorem pure_gauge_cs3 {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Algebra ℚ B] (τ : B →ₗ[ℚ] M)
    (d : B →+ B) (θ : B) (hθ : d θ = -(θ ^ 2)) :
    τ (θ * d θ + (2 / 3 : ℚ) • θ ^ 3) =
      -(1 / 3 : ℚ) • τ (θ ^ 3) := by
  have he : θ * d θ + (2 / 3 : ℚ) • θ ^ 3 = (-(1 / 3) : ℚ) • θ ^ 3 := by
    rw [hθ, mul_neg, ← pow_succ']
    module
  rw [he, map_smul]

/-- The cubic transgression identity in an associative differential-form
model. The cyclicity hypotheses are the indicated graded trace laws. -/
theorem cs3_transgression {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Algebra ℚ B] (τ : B →ₗ[ℚ] M)
    (d : B →ₗ[ℚ] B) (Γ : B)
    (hleft : ∀ x, d (Γ * x) = d Γ * x - Γ * d x)
    (hdd : d (d Γ) = 0)
    (hodd : τ (Γ * (d Γ * Γ)) = -τ ((d Γ * Γ) * Γ))
    (heven : τ (Γ ^ 2 * d Γ) = τ (d Γ * Γ ^ 2))
    (hfour : τ (Γ ^ 4) = 0) :
    τ (d (Γ * d Γ + (2 / 3 : ℚ) • Γ ^ 3)) = τ ((d Γ + Γ ^ 2) ^ 2) := by
  have h3 : d (Γ ^ 3) = d Γ * Γ ^ 2 - Γ * d Γ * Γ + Γ ^ 2 * d Γ := by
    rw [show Γ ^ 3 = Γ * (Γ * Γ) by noncomm_ring, hleft, hleft]
    noncomm_ring
  have hcs : d (Γ * d Γ + (2 / 3 : ℚ) • Γ ^ 3) =
      d Γ * d Γ + (2 / 3 : ℚ) • (d Γ * Γ ^ 2 - Γ * d Γ * Γ + Γ ^ 2 * d Γ) := by
    rw [map_add, map_smul, hleft, hdd, mul_zero, sub_zero, h3]
  have hF : (d Γ + Γ ^ 2) ^ 2 =
      d Γ * d Γ + (d Γ * Γ ^ 2 + Γ ^ 2 * d Γ) + Γ ^ 4 := by
    noncomm_ring
  rw [hcs, hF]
  simp only [map_add, map_sub, map_smul, hfour, add_zero, heven]
  rw [show τ (Γ * d Γ * Γ) = -τ (d Γ * Γ ^ 2) by
    simpa only [mul_assoc, pow_two] using hodd]
  module

end GradedTrace

end InfoGeometry.Physics.MaurerCartanDeterminantTower
