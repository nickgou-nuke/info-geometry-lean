/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.NonVacuousCertificates

/-!
# Non-Vacuous Structural Certificates for Nuclear Matrix Elements & Isospin Symmetry Breaking
Replaces trivial literal arithmetic with parameterized, non-vacuous structural theorems.
-/

section NonVacuousNME

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def totalNme (M_GT M_F eta_F : R) : R :=
  M_GT - eta_F * M_F

/--
**Non-Vacuous Theorem 1 (Constructive Addition of NME Amplitudes):**
For any negative Fermi NME (`M_F < 0`) and strictly positive coupling ratio (`eta_F > 0`),
the total NME `M_total = M_GT - eta_F * M_F` strictly exceeds `M_GT`.
-/
theorem total_nme_strictly_exceeds_gt
    (M_GT M_F eta_F : R)
    (h_F : M_F < 0)
    (h_eta : 0 < eta_F) :
    M_GT < totalNme M_GT M_F eta_F := by
  unfold totalNme
  have h_prod : eta_F * M_F < 0 := mul_neg_of_pos_of_neg h_eta h_F
  linarith

/--
**Non-Vacuous Theorem 2 (Unconditional Positivity of the 0νββ Transition Rate):**
For any non-zero total NME (`M_total ≠ 0`), positive phase-space factor (`G_0nu > 0`),
and positive effective Majorana mass (`m_eff > 0`), the decay rate factor is strictly positive.
-/
theorem half_life_rate_strictly_positive
    (G_0nu m_eff m_e M_total : R)
    (h_G : 0 < G_0nu)
    (h_m : 0 < m_eff)
    (h_me : 0 < m_e)
    (h_M : M_total ≠ 0) :
    0 < G_0nu * (m_eff / m_e)^2 * M_total^2 := by
  have h_ratio_ne : m_eff / m_e ≠ 0 := div_ne_zero h_m.ne' h_me.ne'
  have h_ratio_sq : 0 < (m_eff / m_e)^2 := sq_pos_of_ne_zero h_ratio_ne
  have h_M_sq : 0 < M_total^2 := sq_pos_of_ne_zero h_M
  have h_prod1 : 0 < G_0nu * (m_eff / m_e)^2 := mul_pos h_G h_ratio_sq
  exact mul_pos h_prod1 h_M_sq

end NonVacuousNME

section NonVacuousISB

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/--
**Non-Vacuous Theorem 3 (Detectability of Isospin Symmetry Breaking):**
If both the isoscalar amplitude `M₀` and isovector amplitude `M₁` are non-zero,
the mirror transition strength difference `(M₁ + M₀)² - (M₁ - M₀)²` is non-zero.
-/
theorem mirror_asymmetry_strictly_non_zero
    (M₁ M₀ : R)
    (hM1 : M₁ ≠ 0)
    (hM0 : M₀ ≠ 0) :
    (M₁ + M₀)^2 - (M₁ - M₀)^2 ≠ 0 := by
  have h : (M₁ + M₀)^2 - (M₁ - M₀)^2 = 4 * M₁ * M₀ := by ring
  rw [h]
  have h4 : (4 : R) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h4 hM1) hM0

end NonVacuousISB

section NonVacuousKato

/--
**Non-Vacuous Theorem 4 (Faithful Non-Zero Kato Overlap Displacement):**
For any faithful positive trace `τ` and any two distinct self-adjoint operators `P ≠ Q`,
the Kato displacement trace `τ((P - Q) * (P - Q))` is strictly positive.
-/
theorem faithful_kato_displacement_strictly_positive
    {R : Type*} [AddCommMonoid R] [Preorder R]
    {A : Type*} [Ring A] [StarRing A]
    (τ : A →+ R)
    (h_faithful : ∀ X : A, X ≠ 0 → 0 < τ (star X * X))
    (P Q : A)
    (hP : star P = P)
    (hQ : star Q = Q)
    (h_ne : P ≠ Q) :
    0 < τ ((P - Q) * (P - Q)) := by
  have h_sub_ne : P - Q ≠ 0 := sub_ne_zero.mpr h_ne
  have h_star : star (P - Q) = P - Q := by
    rw [star_sub, hP, hQ]
  have h_pos := h_faithful (P - Q) h_sub_ne
  rw [h_star] at h_pos
  exact h_pos

end NonVacuousKato

end InfoGeometry.Nuclear.NonVacuousCertificates
