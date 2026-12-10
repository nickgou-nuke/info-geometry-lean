/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Noncommutative Radon–Nikodym Logarithmic Derivations

This module establishes the exact non-commutative formalization of:
1. Arbitrary (non-commutative) ring derivations `D : A → A`.
2. Left and Right logarithmic derivatives for non-commuting units:
   `dlog_L(u) = u⁻¹ * D(u)`
   `dlog_R(u) = D(u) * u⁻¹`
3. The exact Noncommutative Maurer-Cartan / Connes Gauge Cocycle product rule:
   `dlog_L(u * v) = v⁻¹ * dlog_L(u) * v + dlog_L(v)`
   `dlog_R(u * v) = dlog_R(u) + u * dlog_R(v) * u⁻¹`
4. The Noncommutative Inversion Duality:
   `dlog_L(u⁻¹) = - dlog_R(u)`
5. The relative Noncommutative Radon–Nikodym unit `Δ_{u, v} = u * v⁻¹` and chain rule.

All proofs are complete in native Mathlib without custom axioms.
-/

noncomputable section

namespace InfoGeometry.Modular.NoncommutativeRN

variable {A : Type*} [Ring A]

/-- A Leibniz derivation on an arbitrary (noncommutative) ring A. -/
structure NoncommutativeDerivation (A : Type*) [Ring A] where
  toFun : A → A
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  leibniz' : ∀ x y, toFun (x * y) = toFun x * y + x * toFun y

namespace NoncommutativeDerivation

variable (D : NoncommutativeDerivation A)

instance : CoeFun (NoncommutativeDerivation A) (fun _ => A → A) where
  coe D := D.toFun

@[simp] theorem map_add (x y : A) : D (x + y) = D x + D y := D.map_add' x y
@[simp] theorem leibniz (x y : A) : D (x * y) = D x * y + x * D y := D.leibniz' x y

@[simp]
theorem map_zero : D 0 = 0 := by
  have h : D 0 + D 0 = D 0 + 0 := by
    rw [add_zero, ← D.map_add, add_zero]
  exact add_left_cancel h

@[simp]
theorem map_neg (x : A) : D (-x) = - D x := by
  have h : D x + D (-x) = 0 := by
    rw [← D.map_add, add_neg_cancel, D.map_zero]
  exact eq_neg_of_add_eq_zero_right h

@[simp]
theorem map_sub (x y : A) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

@[simp]
theorem map_one : D 1 = 0 := by
  have h : D 1 = D 1 + D 1 := by
    calc
      D 1 = D (1 * 1) := by rw [mul_one]
      _ = D 1 * 1 + 1 * D 1 := D.leibniz 1 1
      _ = D 1 + D 1 := by rw [mul_one, one_mul]
  have h2 : (D 1 + D 1) - D 1 = D 1 - D 1 := congrArg (fun x => x - D 1) h.symm
  simpa using h2

/-- Every derivation annihilates the natural-number scalar line. -/
@[simp]
theorem map_nsmul_one (n : ℕ) : D (n • (1 : A)) = 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [succ_nsmul, D.map_add, ih, D.map_one]
      simp

@[ext]
theorem ext {D E : NoncommutativeDerivation A}
    (h : ∀ x : A, D x = E x) : D = E := by
  cases D with
  | mk D Dadd Dleib =>
    cases E with
    | mk E Eadd Eleib =>
      congr
      funext x
      exact h x

end NoncommutativeDerivation

open NoncommutativeDerivation

/-!
=============================================================================
SECTION 2: Closure of Bundled Noncommutative Derivations under Commutators
=============================================================================
-/

/-- The commutator of two bundled derivations. -/
def commutatorDerivation (D E : NoncommutativeDerivation A) :
    NoncommutativeDerivation A where
  toFun x := D (E x) - E (D x)
  map_add' x y := by
    rw [D.map_add, E.map_add, D.map_add, E.map_add]
    abel
  leibniz' x y := by
    rw [E.leibniz, D.leibniz]
    rw [D.map_add, E.map_add]
    rw [D.leibniz, D.leibniz, E.leibniz, E.leibniz]
    simp only [sub_mul, mul_sub]
    noncomm_ring

@[simp]
theorem commutatorDerivation_apply
    (D E : NoncommutativeDerivation A) (x : A) :
    commutatorDerivation D E x = D (E x) - E (D x) := rfl

theorem commutatorDerivation_map_one
    (D E : NoncommutativeDerivation A) :
    commutatorDerivation D E 1 = 0 := by
  simp [commutatorDerivation]

/-- The commutator construction satisfies the Jacobi identity pointwise. -/
theorem commutatorDerivation_jacobi
    (D E F : NoncommutativeDerivation A) (x : A) :
    commutatorDerivation D (commutatorDerivation E F) x -
        commutatorDerivation E (commutatorDerivation D F) x =
      commutatorDerivation (commutatorDerivation D E) F x := by
  simp [commutatorDerivation]
  noncomm_ring

/-- The derivation commutator is antisymmetric pointwise. -/
theorem commutatorDerivation_swap
    (D E : NoncommutativeDerivation A) (x : A) :
    commutatorDerivation E D x = -commutatorDerivation D E x := by
  simp [commutatorDerivation]

/-- The self-commutator of a derivation vanishes pointwise. -/
@[simp] theorem commutatorDerivation_self
    (D : NoncommutativeDerivation A) (x : A) :
    commutatorDerivation D D x = 0 := by
  simp [commutatorDerivation]

/-- The bundled inner derivation generated by `K`. -/
def innerDerivationOf (K : A) : NoncommutativeDerivation A where
  toFun X := K * X - X * K
  map_add' X Y := by
    simp only [mul_add, add_mul]
    abel
  leibniz' X Y := by
    calc
      K * (X * Y) - (X * Y) * K =
          (K * X - X * K) * Y + X * (K * Y - Y * K) := by
            simp only [mul_assoc, sub_mul, mul_sub]
            abel

@[simp]
theorem innerDerivationOf_apply (K X : A) :
    innerDerivationOf K X = K * X - X * K := rfl

/-- The inner-derivation assignment is additive in its generator, pointwise. -/
theorem innerDerivationOf_add_apply (K L x : A) :
    innerDerivationOf (K + L) x =
      innerDerivationOf K x + innerDerivationOf L x := by
  simp only [innerDerivationOf_apply, add_mul, mul_add]
  abel

@[simp]
theorem innerDerivationOf_zero_apply (x : A) :
    innerDerivationOf (0 : A) x = 0 := by
  simp [innerDerivationOf_apply]

theorem innerDerivationOf_neg_apply (K x : A) :
    innerDerivationOf (-K) x = -(innerDerivationOf K x) := by
  simp only [innerDerivationOf_apply, neg_mul, mul_neg]
  abel

/-- The bundled commutator of inner derivations is inner again. -/
theorem commutatorDerivation_inner_apply
    (K₁ K₂ x : A) :
    commutatorDerivation (innerDerivationOf K₁) (innerDerivationOf K₂) x =
      innerDerivationOf (K₁ * K₂ - K₂ * K₁) x := by
  simp only [commutatorDerivation, innerDerivationOf]
  noncomm_ring

theorem commutatorDerivation_inner
    (K₁ K₂ : A) :
    commutatorDerivation (innerDerivationOf K₁) (innerDerivationOf K₂) =
      innerDerivationOf (K₁ * K₂ - K₂ * K₁) := by
  apply NoncommutativeDerivation.ext
  intro x
  exact commutatorDerivation_inner_apply K₁ K₂ x

/-- The outer/inner commutator intertwiner, pointwise. -/
theorem commutatorDerivation_inner_right_apply
    (D : NoncommutativeDerivation A) (K x : A) :
    commutatorDerivation D (innerDerivationOf K) x =
      innerDerivationOf (D K) x := by
  simp only [commutatorDerivation, innerDerivationOf]
  rw [D.map_sub, D.leibniz, D.leibniz]
  noncomm_ring

theorem commutatorDerivation_inner_right
    (D : NoncommutativeDerivation A) (K : A) :
    commutatorDerivation D (innerDerivationOf K) =
      innerDerivationOf (D K) := by
  apply NoncommutativeDerivation.ext
  intro x
  exact commutatorDerivation_inner_right_apply D K x

/-- The same outer/inner intertwiner with the inner derivation on the left.
It is the antisymmetric companion of `commutatorDerivation_inner_right`. -/
theorem commutatorDerivation_inner_left_apply
    (D : NoncommutativeDerivation A) (K x : A) :
    commutatorDerivation (innerDerivationOf K) D x =
      innerDerivationOf (-D K) x := by
  calc
    commutatorDerivation (innerDerivationOf K) D x =
        -commutatorDerivation D (innerDerivationOf K) x := by
          rw [commutatorDerivation_swap]
    _ = -innerDerivationOf (D K) x := by
          rw [commutatorDerivation_inner_right_apply]
    _ = innerDerivationOf (-D K) x := by
          simp only [innerDerivationOf_apply, neg_mul, mul_neg]
          abel

theorem commutatorDerivation_inner_left
    (D : NoncommutativeDerivation A) (K : A) :
    commutatorDerivation (innerDerivationOf K) D =
      innerDerivationOf (-D K) := by
  apply NoncommutativeDerivation.ext
  intro x
  exact commutatorDerivation_inner_left_apply D K x

/-- The kernel of the inner-derivation map is exactly the ring centre,
stated pointwise without assuming commutativity of `A`. -/
theorem innerDerivationOf_eq_zero_iff_central (K : A) :
    (∀ x : A, innerDerivationOf K x = 0) ↔
      ∀ x : A, K * x = x * K := by
  constructor
  · intro h x
    have hx := h x
    simpa [innerDerivationOf_apply, sub_eq_zero] using hx
  · intro h x
    simp [innerDerivationOf_apply, h x]

theorem commutatorDerivation_inner_right_eq_zero_iff_central
    (D : NoncommutativeDerivation A) (K : A) :
    (∀ x : A,
      commutatorDerivation D (innerDerivationOf K) x = 0) ↔
      ∀ x : A, D K * x = x * D K := by
  rw [show (∀ x : A,
      commutatorDerivation D (innerDerivationOf K) x = 0) ↔
      ∀ x : A, innerDerivationOf (D K) x = 0 by
        constructor
        · intro h x
          rw [← commutatorDerivation_inner_right_apply D K x]
          exact h x
        · intro h x
          rw [commutatorDerivation_inner_right_apply D K x]
          exact h x]
  exact innerDerivationOf_eq_zero_iff_central (D K)

/-- Equality of two inner derivations is equality of their commutators with
every element; this is the quotient-by-centre formulation of inner data. -/
theorem innerDerivationOf_eq_iff_central_difference (K L : A) :
    innerDerivationOf K = innerDerivationOf L ↔
      ∀ x : A, (K - L) * x = x * (K - L) := by
  constructor
  · intro h x
    have hx : (innerDerivationOf K) x = (innerDerivationOf L) x := by rw [h]
    simp only [innerDerivationOf_apply] at hx
    calc
      (K - L) * x = (K * x - x * K) - (L * x - x * L) + x * (K - L) := by
        rw [sub_mul, mul_sub]
        noncomm_ring
      _ = (L * x - x * L) - (L * x - x * L) + x * (K - L) := by rw [hx]
      _ = x * (K - L) := by
        rw [sub_self, zero_add]
  · intro h
    apply NoncommutativeDerivation.ext
    intro x
    have hx := h x
    simp only [innerDerivationOf_apply]
    calc
      K * x - x * K = (K - L) * x + (L * x - x * K) := by
        rw [sub_mul]
        noncomm_ring
      _ = x * (K - L) + (L * x - x * K) := by rw [hx]
      _ = L * x - x * L := by
        rw [mul_sub]
        noncomm_ring

/-- Noncommutative Left Logarithmic Derivative:
    dlog_L(u) = u⁻¹ * D(u) -/
def dlogL (D : NoncommutativeDerivation A) (u : Aˣ) : A :=
  (u⁻¹ : Aˣ).val * D (u.val)

/-- Noncommutative Right Logarithmic Derivative:
    dlog_R(u) = D(u) * u⁻¹ -/
def dlogR (D : NoncommutativeDerivation A) (u : Aˣ) : A :=
  D (u.val) * (u⁻¹ : Aˣ).val

section Star

variable [StarRing A]

/-- For a star-compatible derivation, the left logarithmic derivative of a
unitary is skew-adjoint. The carrier is an arbitrary associative star ring;
the unit structure on `u` supplies the other inverse equation. -/
theorem dlogL_star_eq_neg_of_unitary
    (D : NoncommutativeDerivation A)
    (hDstar : ∀ x : A, D (star x) = star (D x))
    (u : Aˣ) (hu : star (u : A) * (u : A) = 1) :
    star (dlogL D u) = -dlogL D u := by
  have hinv : star (u : A) = ((u⁻¹ : Aˣ) : A) :=
    left_inv_eq_right_inv hu (Units.mul_inv u)
  have hstarInv : star ((u⁻¹ : Aˣ) : A) = (u : A) := by
    rw [← hinv, star_star]
  have hderiv :
      D (((u⁻¹ : Aˣ) : A)) * (u : A) +
        ((u⁻¹ : Aˣ) : A) * D (u : A) = 0 := by
    have h := D.leibniz (((u⁻¹ : Aˣ) : A)) (u : A)
    rw [Units.inv_mul, D.map_one] at h
    exact h.symm
  unfold dlogL
  rw [star_mul, ← hDstar (u : A), hinv, hstarInv]
  exact eq_neg_of_add_eq_zero_left hderiv

/-- Multiplication by a commuting skew-adjoint element carries a
skew-adjoint logarithmic derivative to a self-adjoint element. In a complex
`*-algebra`, this is the algebraic form used for the `-i` Wigner--Smith
readout; the theorem itself does not identify an element with a physical
scattering time delay. -/
theorem mul_dlogL_selfAdjoint_of_commute
    (D : NoncommutativeDerivation A)
    (hDstar : ∀ x : A, D (star x) = star (D x))
    (u : Aˣ) (hu : star (u : A) * (u : A) = 1)
    (j : A) (hj : star j = -j)
    (hcomm : Commute j (dlogL D u)) :
    star (j * dlogL D u) = j * dlogL D u := by
  rw [star_mul, hj, dlogL_star_eq_neg_of_unitary D hDstar u hu, neg_mul_neg]
  exact hcomm.eq.symm

end Star

/-- The right logarithmic derivative is the unit-conjugate of the left one. -/
theorem dlogR_eq_conjugate_dlogL
    (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogR D u = (u : Aˣ).val * dlogL D u * (u⁻¹ : Aˣ).val := by
  dsimp [dlogL, dlogR]
  calc
    D (u.val) * (u⁻¹ : Aˣ).val =
        ((u : Aˣ).val * (u⁻¹ : Aˣ).val) * D (u.val) *
          (u⁻¹ : Aˣ).val := by
            rw [Units.mul_inv, one_mul]
    _ = (u : Aˣ).val *
          ((u⁻¹ : Aˣ).val * D (u.val)) *
            (u⁻¹ : Aˣ).val := by
          simp only [mul_assoc]

/-- The inverse conjugation recovers the left logarithmic derivative. -/
theorem dlogL_eq_conjugate_dlogR
    (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogL D u = (u⁻¹ : Aˣ).val * dlogR D u * (u : Aˣ).val := by
  dsimp [dlogL, dlogR]
  calc
    (u⁻¹ : Aˣ).val * D (u.val) =
        ((u⁻¹ : Aˣ).val * D (u.val)) *
          ((u⁻¹ : Aˣ).val * (u : Aˣ).val) := by
            rw [Units.inv_mul, mul_one]
    _ = (u⁻¹ : Aˣ).val *
          (D (u.val) * (u⁻¹ : Aˣ).val) * (u : Aˣ).val := by
          simp only [mul_assoc]

/-- The right logarithmic derivative of an inner derivation is the associated
    noncommutative gauge shift. -/
theorem dlogR_innerDerivationOf (K : A) (u : Aˣ) :
    dlogR (innerDerivationOf K) u =
      K - (u : A) * K * (u⁻¹ : Aˣ).val := by
  dsimp [dlogR, innerDerivationOf]
  have hu : (u : A) * (u⁻¹ : Aˣ).val = 1 := Units.mul_inv u
  calc
    (K * (u : A) - (u : A) * K) * (u⁻¹ : Aˣ).val =
        (K * (u : A)) * (u⁻¹ : Aˣ).val -
          ((u : A) * K) * (u⁻¹ : Aˣ).val := by rw [sub_mul]
    _ = K - (u : A) * K * (u⁻¹ : Aˣ).val := by
      rw [mul_assoc, hu, mul_one]

/-- The left logarithmic derivative of an inner derivation is the opposite
    conjugation shift. -/
theorem dlogL_innerDerivationOf (K : A) (u : Aˣ) :
    dlogL (innerDerivationOf K) u =
      (u⁻¹ : Aˣ).val * K * (u : A) - K := by
  dsimp [dlogL, innerDerivationOf]
  have hu : (u⁻¹ : Aˣ).val * (u : A) = 1 := Units.inv_mul u
  calc
    (u⁻¹ : Aˣ).val * (K * (u : A) - (u : A) * K) =
        (u⁻¹ : Aˣ).val * (K * (u : A)) -
          (u⁻¹ : Aˣ).val * ((u : A) * K) := by rw [mul_sub]
    _ = (u⁻¹ : Aˣ).val * K * (u : A) -
        ((u⁻¹ : Aˣ).val * (u : A)) * K := by simp only [mul_assoc]
    _ = (u⁻¹ : Aˣ).val * K * (u : A) - K := by rw [hu, one_mul]

/-- Vanishing of the right inner logarithmic derivative is exactly the
centralizer condition for the implementing element and unit. -/
theorem dlogR_innerDerivationOf_eq_zero_iff (K : A) (u : Aˣ) :
    dlogR (innerDerivationOf K) u = 0 ↔ Commute K (u : A) := by
  rw [dlogR_innerDerivationOf]
  constructor
  · intro h
    have hconj : (u : A) * K * (u⁻¹ : Aˣ).val = K := (sub_eq_zero.mp h).symm
    calc
      K * (u : A) = ((u : A) * K * (u⁻¹ : Aˣ).val) * (u : A) := by
        rw [hconj]
      _ = (u : A) * K * ((u⁻¹ : Aˣ).val * (u : A)) := by
        simp only [mul_assoc]
      _ = (u : A) * K := by simp
  · intro h
    apply sub_eq_zero.mpr
    exact (calc
      (u : A) * K * (u⁻¹ : Aˣ).val = (K * (u : A)) * (u⁻¹ : Aˣ).val := by
        rw [h.eq]
      _ = K * ((u : A) * (u⁻¹ : Aˣ).val) := by simp only [mul_assoc]
      _ = K := by simp).symm

/-- Vanishing of the left inner logarithmic derivative is exactly the
    centralizer condition for the implementing element and unit. -/
theorem dlogL_innerDerivationOf_eq_zero_iff (K : A) (u : Aˣ) :
    dlogL (innerDerivationOf K) u = 0 ↔ Commute K (u : A) := by
  rw [dlogL_innerDerivationOf]
  constructor
  · intro h
    have hconj : (u⁻¹ : Aˣ).val * K * (u : A) = K := sub_eq_zero.mp h
    calc
      K * (u : A) = ((u : A) * (u⁻¹ : Aˣ).val) * K * (u : A) := by
        rw [Units.mul_inv, one_mul]
      _ = (u : A) * ((u⁻¹ : Aˣ).val * K * (u : A)) := by
        simp only [mul_assoc]
      _ = (u : A) * K := by rw [hconj]
  · intro h
    apply sub_eq_zero.mpr
    calc
      (u⁻¹ : Aˣ).val * K * (u : A) =
          (u⁻¹ : Aˣ).val * (K * (u : A)) := by simp only [mul_assoc]
      _ = (u⁻¹ : Aˣ).val * ((u : A) * K) := by rw [h.eq]
      _ = K := by
        rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The two inner logarithmic derivatives vanish simultaneously exactly on
the centralizer of the implementing unit. -/
theorem dlog_innerDerivationOf_eq_zero_iff (K : A) (u : Aˣ) :
    dlogR (innerDerivationOf K) u = 0 ∧
      dlogL (innerDerivationOf K) u = 0 ↔
    Commute K (u : A) := by
  constructor
  · intro h
    exact (dlogR_innerDerivationOf_eq_zero_iff K u).mp h.1
  · intro h
    exact ⟨
      (dlogR_innerDerivationOf_eq_zero_iff K u).mpr h,
      (dlogL_innerDerivationOf_eq_zero_iff K u).mpr h
    ⟩

/-- The right logarithmic derivative detects stationary units exactly. -/
theorem dlogR_eq_zero_iff (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogR D u = 0 ↔ D u.val = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun x : A => x * u.val) h
    simpa [dlogR, mul_assoc, u.inv_val] using h'
  · intro h
    simp [dlogR, h]

/-- The left logarithmic derivative detects stationary units as well. -/
theorem dlogL_eq_zero_iff (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogL D u = 0 ↔ D u.val = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun x : A => u.val * x) h
    simpa [dlogL, mul_assoc, u.val_inv] using h'
  · intro h
    simp [dlogL, h]

@[simp]
theorem dlogL_one (D : NoncommutativeDerivation A) :
    dlogL D 1 = 0 := by
  dsimp [dlogL]
  rw [D.map_one, mul_zero]

@[simp]
theorem dlogR_one (D : NoncommutativeDerivation A) :
    dlogR D 1 = 0 := by
  dsimp [dlogR]
  rw [D.map_one, zero_mul]

/-- 🏆 THEOREM 1: Noncommutative Logarithmic Product Rule (Connes Gauge Cocycle).
    dlog_L(u * v) = v⁻¹ * dlog_L(u) * v + dlog_L(v)
    This is the fundamental Noncommutative Maurer-Cartan / Gauge Cocycle transformation. -/
theorem dlogL_mul_noncommutative (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogL D (u * v) = (v⁻¹ : Aˣ).val * dlogL D u * (v : Aˣ).val + dlogL D v := by
  dsimp [dlogL]
  rw [D.leibniz]
  have h_inv : ((u * v)⁻¹ : Aˣ).val = (v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val := by
    rw [mul_inv_rev, Units.val_mul]
  rw [h_inv]
  calc
    ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val) * (D (u.val) * (v.val) + (u.val) * D (v.val))
      = ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val) * (D (u.val) * (v.val)) +
        ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val) * ((u.val) * D (v.val)) := by rw [mul_add]
    _ = (v⁻¹ : Aˣ).val * ((u⁻¹ : Aˣ).val * D (u.val)) * (v.val) +
        (v⁻¹ : Aˣ).val * (((u⁻¹ : Aˣ).val * (u.val)) * D (v.val)) := by
          simp only [mul_assoc]
    _ = (v⁻¹ : Aˣ).val * ((u⁻¹ : Aˣ).val * D (u.val)) * (v.val) +
        (v⁻¹ : Aˣ).val * (1 * D (v.val)) := by
          have hu : (u⁻¹ : Aˣ).val * (u.val) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [hu]
    _ = (v⁻¹ : Aˣ).val * ((u⁻¹ : Aˣ).val * D (u.val)) * (v.val) +
        (v⁻¹ : Aˣ).val * D (v.val) := by rw [one_mul]

/-- 🏆 THEOREM 2: Noncommutative Right Logarithmic Product Rule.
    dlog_R(u * v) = dlog_R(u) + u * dlog_R(v) * u⁻¹ -/
theorem dlogR_mul_noncommutative (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogR D (u * v) = dlogR D u + (u : Aˣ).val * dlogR D v * (u⁻¹ : Aˣ).val := by
  dsimp [dlogR]
  rw [D.leibniz]
  have h_inv : ((u * v)⁻¹ : Aˣ).val = (v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val := by
    rw [mul_inv_rev, Units.val_mul]
  rw [h_inv]
  calc
    (D (u.val) * (v.val) + (u.val) * D (v.val)) * ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val)
      = (D (u.val) * (v.val)) * ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val) +
        ((u.val) * D (v.val)) * ((v⁻¹ : Aˣ).val * (u⁻¹ : Aˣ).val) := by rw [add_mul]
    _ = D (u.val) * ((v.val * (v⁻¹ : Aˣ).val) * (u⁻¹ : Aˣ).val) +
        (u.val * (D (v.val) * (v⁻¹ : Aˣ).val)) * (u⁻¹ : Aˣ).val := by
          simp only [mul_assoc]
    _ = D (u.val) * (1 * (u⁻¹ : Aˣ).val) +
        (u.val * (D (v.val) * (v⁻¹ : Aˣ).val)) * (u⁻¹ : Aˣ).val := by
          have hv : (v.val * (v⁻¹ : Aˣ).val) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [hv]
    _ = D (u.val) * (u⁻¹ : Aˣ).val +
        (u.val * (D (v.val) * (v⁻¹ : Aˣ).val)) * (u⁻¹ : Aˣ).val := by rw [one_mul]

/-- Under the precise commutation hypothesis that kills the conjugation term,
the right noncommutative logarithmic derivative becomes additive. -/
theorem dlogR_mul_of_commute (D : NoncommutativeDerivation A) (u v : Aˣ)
    (h_comm : Commute (u : Aˣ).val (dlogR D v)) :
    dlogR D (u * v) = dlogR D u + dlogR D v := by
  rw [dlogR_mul_noncommutative]
  have hu : (u : Aˣ).val * (u⁻¹ : Aˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    dlogR D u + (u : Aˣ).val * dlogR D v * (u⁻¹ : Aˣ).val
        = dlogR D u + ((u : Aˣ).val * dlogR D v) * (u⁻¹ : Aˣ).val := by
          simp only [mul_assoc]
    _ = dlogR D u + ((dlogR D v) * (u : Aˣ).val) * (u⁻¹ : Aˣ).val := by
          rw [h_comm.eq]
    _ = dlogR D u + dlogR D v * ((u : Aˣ).val * (u⁻¹ : Aˣ).val) := by
          simp only [mul_assoc]
    _ = dlogR D u + dlogR D v := by rw [hu, mul_one]

/- A central left factor removes the conjugation term in the right cocycle. -/
theorem dlogR_mul_of_central (D : NoncommutativeDerivation A) (c u : Aˣ)
    (h_central : ∀ x, (c : Aˣ).val * x = x * (c : Aˣ).val) :
    dlogR D (c * u) = dlogR D c + dlogR D u := by
  apply dlogR_mul_of_commute
  exact h_central (dlogR D u)

/-- 🏆 THEOREM 3: Noncommutative Inversion Duality:
    dlog_L(u⁻¹) = - dlog_R(u) -/
theorem dlogL_inv_eq_neg_dlogR (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogL D (u⁻¹) = - dlogR D u := by
  have h_prod : D (u.val * (u⁻¹ : Aˣ).val) = 0 := by
    have hu : u.val * (u⁻¹ : Aˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hu, D.map_one]
  rw [D.leibniz] at h_prod
  -- h_prod : D u * u⁻¹ + u * D(u⁻¹) = 0
  have h_shift : u.val * D (u⁻¹ : Aˣ).val = - (D (u.val) * (u⁻¹ : Aˣ).val) := by
    exact eq_neg_of_add_eq_zero_right h_prod
  dsimp [dlogL, dlogR]
  have h_inv_inv : ((u⁻¹ : Aˣ)⁻¹ : Aˣ).val = u.val := rfl
  rw [h_inv_inv, h_shift]

theorem dlogR_inv_eq_neg_dlogL (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogR D (u⁻¹) = - dlogL D u := by
  have h := dlogL_inv_eq_neg_dlogR D (u⁻¹)
  rw [inv_inv] at h
  rw [h, neg_neg]

/-- 🏆 THEOREM 4: Noncommutative Commuting Homomorphism:
    If v commutes with dlog_L(u), then dlog_L(u * v) = dlog_L(u) + dlog_L(v). -/
theorem dlogL_mul_of_commute (D : NoncommutativeDerivation A) (u v : Aˣ)
    (h_comm : dlogL D u * (v : Aˣ).val = (v : Aˣ).val * dlogL D u) :
    dlogL D (u * v) = dlogL D u + dlogL D v := by
  rw [dlogL_mul_noncommutative]
  have hv : (v⁻¹ : Aˣ).val * (v : Aˣ).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    (v⁻¹ : Aˣ).val * dlogL D u * (v : Aˣ).val + dlogL D v
      = (v⁻¹ : Aˣ).val * (dlogL D u * (v : Aˣ).val) + dlogL D v := by simp only [mul_assoc]
    _ = (v⁻¹ : Aˣ).val * ((v : Aˣ).val * dlogL D u) + dlogL D v := by rw [h_comm]
    _ = ((v⁻¹ : Aˣ).val * (v : Aˣ).val) * dlogL D u + dlogL D v := by simp only [mul_assoc]
    _ = 1 * dlogL D u + dlogL D v := by rw [hv]
    _ = dlogL D u + dlogL D v := by rw [one_mul]

/-- 🏆 THEOREM 5: Noncommutative Central Cocycle Homomorphism:
    For any central unit c ∈ Z(Aˣ), dlog_L(u * c) = dlog_L(u) + dlog_L(c). -/
theorem dlogL_mul_of_central (D : NoncommutativeDerivation A) (u c : Aˣ)
    (h_central : ∀ x, x * (c : Aˣ).val = (c : Aˣ).val * x) :
    dlogL D (u * c) = dlogL D u + dlogL D c := by
  apply dlogL_mul_of_commute
  exact h_central (dlogL D u)

/-- Relative Noncommutative Modular Radon–Nikodym unit: Δ_{u, v} = u * v⁻¹ -/
def rnUnit (u v : Aˣ) : Aˣ := u * v⁻¹

/-- Connes Noncommutative Chain Rule: Δ_{u, w} = Δ_{u, v} * Δ_{v, w} -/
theorem rnUnit_chain_rule (u v w : Aˣ) :
    rnUnit u w = rnUnit u v * rnUnit v w := by
  dsimp [rnUnit]
  group

@[simp]
theorem rnUnit_self (u : Aˣ) :
    rnUnit u u = 1 := by
  dsimp [rnUnit]
  exact mul_inv_cancel u

theorem rnUnit_swap (u v : Aˣ) :
    rnUnit v u = (rnUnit u v)⁻¹ := by
  dsimp [rnUnit]
  group

/-- Right logarithmic cocycle of a relative Radon--Nikodym unit. -/
theorem dlogR_rnUnit (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogR D (rnUnit u v) =
      dlogR D u - (u : Aˣ).val * dlogL D v * (u⁻¹ : Aˣ).val := by
  dsimp [rnUnit]
  rw [dlogR_mul_noncommutative, dlogR_inv_eq_neg_dlogL]
  simp only [mul_neg, neg_mul, sub_eq_add_neg]

@[simp]
theorem dlogR_rnUnit_self (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogR D (rnUnit u u) = 0 := by
  rw [rnUnit_self, dlogR_one]

theorem dlogL_rnUnit_swap (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogL D (rnUnit v u) = -dlogR D (rnUnit u v) := by
  rw [rnUnit_swap]
  exact dlogL_inv_eq_neg_dlogR D (rnUnit u v)

/-- Noncommutative Logarithmic Cocycle of relative Radon-Nikodym unit:
    dlog_L(Δ_{u, v}) = v * dlog_L(u) * v⁻¹ - dlog_R(v) -/
theorem dlogL_rnUnit (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogL D (rnUnit u v) =
      (v : Aˣ).val * dlogL D u * (v⁻¹ : Aˣ).val - dlogR D v := by
  dsimp [rnUnit]
  rw [dlogL_mul_noncommutative, dlogL_inv_eq_neg_dlogR]
  have h_inv_inv : ((v⁻¹ : Aˣ)⁻¹ : Aˣ).val = (v : Aˣ).val := rfl
  rw [h_inv_inv, sub_eq_add_neg]

@[simp]
theorem dlogL_rnUnit_self (D : NoncommutativeDerivation A) (u : Aˣ) :
    dlogL D (rnUnit u u) = 0 := by
  rw [rnUnit_self, dlogL_one]

theorem dlogR_rnUnit_swap (D : NoncommutativeDerivation A) (u v : Aˣ) :
    dlogR D (rnUnit v u) = -dlogL D (rnUnit u v) := by
  rw [rnUnit_swap]
  exact dlogR_inv_eq_neg_dlogL D (rnUnit u v)

/-- Left logarithmic derivative of a relative unit along a composable chain.

The first leg is transported by the inverse second leg, as required in the
noncommutative Maurer--Cartan product rule.
-/
theorem dlogL_rnUnit_chain (D : NoncommutativeDerivation A)
    (u v w : Aˣ) :
    dlogL D (rnUnit u w) =
      (rnUnit v w)⁻¹.val * dlogL D (rnUnit u v) *
          (rnUnit v w).val + dlogL D (rnUnit v w) := by
  rw [rnUnit_chain_rule]
  exact dlogL_mul_noncommutative D (rnUnit u v) (rnUnit v w)

/-- Right logarithmic derivative of a relative unit along a composable chain. -/
theorem dlogR_rnUnit_chain (D : NoncommutativeDerivation A)
    (u v w : Aˣ) :
    dlogR D (rnUnit u w) =
      dlogR D (rnUnit u v) +
        (rnUnit u v).val * dlogR D (rnUnit v w) *
          (rnUnit u v)⁻¹.val := by
  rw [rnUnit_chain_rule]
  exact dlogR_mul_noncommutative D (rnUnit u v) (rnUnit v w)

end InfoGeometry.Modular.NoncommutativeRN
