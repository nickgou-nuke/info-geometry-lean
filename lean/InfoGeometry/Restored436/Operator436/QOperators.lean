/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Polynomial substitution operators and the law tested by a defect

The operator product is composition on the additive group of integer
polynomials. Evaluation at one identifies two operator families even
though one is commutative and the other has a nonzero commutator.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.QOperators

open Polynomial Finset

def qInteger (n : ℕ) : ℤ[X] := ∑ j ∈ range n, X ^ j

@[simp] theorem qInteger_zero : qInteger 0 = 0 := by simp [qInteger]

theorem qInteger_succ (n : ℕ) : qInteger (n + 1) = qInteger n + X ^ n :=
  Finset.sum_range_succ _ _

theorem qInteger_geom (n : ℕ) : qInteger n * (X - 1) = X ^ n - 1 :=
  geom_sum_mul X n

theorem qInteger_mul (m n : ℕ) :
    qInteger (m * n) = qInteger m * (qInteger n).comp (X ^ m) := by
  have hx : (X - 1 : ℤ[X]) ≠ 0 := by
    rw [sub_ne_zero]
    exact X_ne_C 1
  apply mul_right_cancel₀ hx
  rw [qInteger_geom]
  calc
    X ^ (m * n) - 1 = ((qInteger n).comp (X ^ m)) * (X ^ m - 1) := by
      simp only [qInteger, Polynomial.sum_comp, pow_comp, X_comp]
      rw [geom_sum_mul, ← pow_mul]
    _ = (qInteger m * (qInteger n).comp (X ^ m)) * (X - 1) := by
      rw [← qInteger_geom]
      ring

@[simp] theorem eval_qInteger_one (n : ℕ) : (qInteger n).eval 1 = n := by
  simp [qInteger]

/-- Substitution followed by multiplication by the geometric sum. -/
def T (n : ℕ) : AddMonoid.End ℤ[X] where
  toFun f := qInteger n * f.comp (X ^ n)
  map_zero' := by simp
  map_add' f g := by simp [add_comp, mul_add]

@[simp] theorem T_apply (n : ℕ) (f : ℤ[X]) :
    T n f = qInteger n * f.comp (X ^ n) := rfl

theorem T_mul (m n : ℕ) : T m * T n = T (m * n) := by
  apply AddMonoidHom.ext
  intro f
  change T m (T n f) = T (m * n) f
  simp only [T_apply, mul_comp, comp_assoc, pow_comp, X_comp, ← pow_mul]
  rw [qInteger_mul]
  ring

theorem T_commute (m n : ℕ) : T m * T n = T n * T m := by
  rw [T_mul, T_mul, Nat.mul_comm]

@[simp] theorem T_one : T 1 = 1 := by
  apply AddMonoidHom.ext
  intro f
  change T 1 f = f
  simp [T_apply, qInteger]

@[simp] theorem eval_T_one (n : ℕ) (f : ℤ[X]) :
    (T n f).eval 1 = (n : ℤ) * f.eval 1 := by
  simp

/-- The same operator need not be idempotent although it satisfies its
natural multiplicative composition law. -/
theorem eval_idempotence_defect (n : ℕ) (f : ℤ[X]) :
    (((T n) ^ 2 - T n) f).eval 1 = (n : ℤ) * ((n : ℤ) - 1) * f.eval 1 := by
  change ((T n (T n f) - T n f).eval 1) = _
  simp only [eval_sub, eval_T_one]
  ring

/-- A shifted version has the same value after evaluation at one. -/
def U (n : ℕ) : AddMonoid.End ℤ[X] where
  toFun f := X * T n f
  map_zero' := by simp
  map_add' f g := by simp [mul_add]

@[simp] theorem U_apply (n : ℕ) (f : ℤ[X]) : U n f = X * T n f := rfl

theorem eval_U_one (n : ℕ) (f : ℤ[X]) : (U n f).eval 1 = (T n f).eval 1 := by
  simp

theorem U_comp (m n : ℕ) (f : ℤ[X]) :
    U m (U n f) = X ^ (m + 1) * T (m * n) f := by
  calc
    U m (U n f) = (X * X ^ m) * T m (T n f) := by
      simp only [U_apply, T_apply, mul_comp, X_comp]
      ring
    _ = X ^ (m + 1) * T (m * n) f := by
      rw [← pow_succ']
      exact congrArg (fun g : AddMonoid.End ℤ[X] => X ^ (m + 1) * g f) (T_mul m n)

theorem shifted_commutator_apply (m n : ℕ) (f : ℤ[X]) :
    (U m * U n - U n * U m) f = X * (X ^ m - X ^ n) * T (m * n) f := by
  change U m (U n f) - U n (U m f) = _
  rw [U_comp, U_comp, Nat.mul_comm n m]
  ring

theorem commutator_two_three_at_two :
    (((U 2 * U 3 - U 3 * U 2) (1 : ℤ[X])).eval 2) = -504 := by
  rw [shifted_commutator_apply]
  norm_num [T_apply, qInteger, Finset.sum_range_succ]

/-- A noncommuting pair of actual additive operators on polynomials. -/
theorem U_two_three_noncommute : U 2 * U 3 ≠ U 3 * U 2 := by
  intro h
  have hz : U 2 * U 3 - U 3 * U 2 = 0 := sub_eq_zero.mpr h
  have he := commutator_two_three_at_two
  rw [hz] at he
  norm_num at he

end InfoGeometry.Arithmetic.QOperators
