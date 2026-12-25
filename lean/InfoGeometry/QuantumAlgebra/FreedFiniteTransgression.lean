/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite gauge theory and transgression

The additive inhomogeneous cochain identities underlying the finite-group
construction in Freed, *Higher Algebraic Structures and Quantization*,
§§8–9. The right-conjugation convention is (x^g=g^{-1}xg).
The identities hold for any group and additive abelian coefficient group.
In particular, the coefficients may be `AddCircle (1 : ℝ)`.

This file concerns algebraic cochains. It does not construct the geometric
path integral or identify its cohomology class.
-/

namespace InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- Right conjugation, used to index the arrows of the conjugation groupoid. -/
def rightConj (x g : G) : G := g⁻¹ * x * g

@[simp] theorem rightConj_one (x : G) : rightConj x 1 = x := by
  simp [rightConj]

theorem rightConj_mul (x g h : G) :
    rightConj (rightConj x g) h = rightConj x (g * h) := by
  simp [rightConj, mul_inv_rev, mul_assoc]

theorem mul_rightConj (x g : G) : g * rightConj x g = x * g := by
  simp [rightConj, mul_assoc]

/-- Inhomogeneous differential of a two-cochain, with trivial coefficients. -/
def d₂ (b : G → G → A) (x y z : G) : A :=
  b y z - b (x * y) z + b x (y * z) - b x y

/-- Inhomogeneous differential of a three-cochain. -/
def d₃ (w : G → G → G → A) (x y z t : G) : A :=
  w y z t - w (x * y) z t + w x (y * z) t - w x y (z * t) + w x y z

def IsThreeCocycle (w : G → G → G → A) : Prop :=
  ∀ x y z t, d₃ w x y z t = 0

def IsNormalizedThree (w : G → G → G → A) : Prop :=
  (∀ x y, w 1 x y = 0) ∧ (∀ x y, w x 1 y = 0) ∧ (∀ x y, w x y 1 = 0)

/-- A change of trivialization by a two-cochain changes a three-cochain by d₂. -/
theorem d₃_d₂ (b : G → G → A) (x y z t : G) : d₃ (d₂ b) x y z t = 0 := by
  simp only [d₃, d₂, mul_assoc]
  abel

theorem cocycle_add_coboundary (w : G → G → G → A) (b : G → G → A)
    (hw : IsThreeCocycle w) :
    IsThreeCocycle (fun x y z => w x y z + d₂ b x y z) := by
  intro x y z t
  have h := hw x y z t
  have hb := d₃_d₂ b x y z t
  simp only [d₃] at h hb ⊢
  calc
    _ = (w y z t - w (x * y) z t + w x (y * z) t - w x y (z * t) + w x y z) +
          (d₂ b y z t - d₂ b (x * y) z t + d₂ b x (y * z) t -
            d₂ b x y (z * t) + d₂ b x y z) := by abel
    _ = 0 := by rw [h, hb, add_zero]

/-- Transgression of a three-cochain to the right conjugation groupoid. -/
def transgress (w : G → G → G → A) (x g h : G) : A :=
  w x g h - w g (rightConj x g) h + w g h (rightConj x (g * h))

/-- The cocycle identity on composable arrows of the conjugation groupoid. -/
theorem transgress_cocycle (w : G → G → G → A) (hw : IsThreeCocycle w)
    (x g h k : G) :
    transgress w x g h + transgress w x (g * h) k =
      transgress w (rightConj x g) h k + transgress w x g (h * k) := by
  have h₁ := hw x g h k
  have h₂ := hw g (rightConj x g) h k
  have h₃ := hw g h (rightConj x (g * h)) k
  have h₄ := hw g h k (rightConj x (g * (h * k)))
  have hc : rightConj (rightConj x g) h = rightConj x (g * h) := rightConj_mul x g h
  have hc' : rightConj (rightConj x g) (h * k) = rightConj x (g * (h * k)) :=
    rightConj_mul x g (h * k)
  have hc'' : rightConj (rightConj x (g * h)) k = rightConj x (g * (h * k)) := by
    rw [rightConj_mul, mul_assoc]
  have hg : g * rightConj x g = x * g := mul_rightConj x g
  have hh : h * rightConj x (g * h) = rightConj x g * h := by
    rw [← hc, mul_rightConj]
  have hk : k * rightConj x (g * (h * k)) = rightConj x (g * h) * k := by
    rw [← hc'', mul_rightConj]
  -- The four cocycle equations telescope along the conjugation chain.
  calc
    _ = (transgress w (rightConj x g) h k + transgress w x g (h * k)) +
          (d₃ w x g h k - d₃ w g (rightConj x g) h k +
            d₃ w g h (rightConj x (g * h)) k -
            d₃ w g h k (rightConj x (g * (h * k)))) := by
              simp only [transgress, d₃, hg, hh, hk, hc, hc', mul_assoc]
              abel
    _ = _ := by
      change d₃ w x g h k = 0 at h₁
      change d₃ w g (rightConj x g) h k = 0 at h₂
      change d₃ w g h (rightConj x (g * h)) k = 0 at h₃
      change d₃ w g h k (rightConj x (g * (h * k))) = 0 at h₄
      rw [h₁, h₂, h₃, h₄]
      simp only [transgress, hc, hc', sub_zero, add_zero]

theorem transgress_one_left (w : G → G → G → A) (hn : IsNormalizedThree w)
    (x h : G) : transgress w x 1 h = 0 := by
  simp [transgress, rightConj, hn.1, hn.2.1]

theorem transgress_one_right (w : G → G → G → A) (hn : IsNormalizedThree w)
    (x g : G) : transgress w x g 1 = 0 := by
  simp [transgress, hn.2.2, hn.2.1]

/-- The three-cochain is the scalar pentagon equation for a skeletal associator. -/
theorem associator_pentagon (w : G → G → G → A) (hw : IsThreeCocycle w)
    (x y z t : G) :
    w x y z + w x (y * z) t + w y z t =
      w x y (z * t) + w (x * y) z t := by
  have h := hw x y z t
  unfold d₃ at h
  -- Additive rearrangement of the cocycle identity.
  calc
    _ = (w y z t - w (x * y) z t + w x (y * z) t - w x y (z * t) +
          w x y z) + (w x y (z * t) + w (x * y) z t) := by abel
    _ = _ := by rw [h, zero_add]

/-- The change of transgressed cocycle under a change of two-cochain. -/
def transgressGauge (b : G → G → A) (x g : G) : A :=
  b g (rightConj x g) - b x g

theorem transgress_d₂ (b : G → G → A) (x g h : G) :
    transgress (d₂ b) x g h =
      transgressGauge b (rightConj x g) h - transgressGauge b x (g * h) +
        transgressGauge b x g := by
  have hh : h * rightConj x (g * h) = rightConj x g * h := by
    rw [← rightConj_mul, mul_rightConj]
  simp only [transgress, d₂, transgressGauge, rightConj_mul, mul_rightConj,
    hh]
  abel

end InfoGeometry.QuantumAlgebra.FreedFiniteTransgression
