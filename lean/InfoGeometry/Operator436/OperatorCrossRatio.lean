/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Fractional transformations and the ordered operator cross-ratio

The coefficients belong to an arbitrary unital ring. All inverse laws require
actual units. The Schur coefficient is proved to be a unit from the invertible
two-by-two matrix and the chart denominator.

The cross-ratio has the order (13)(23)⁻¹(24)(14)⁻¹. This differs from the affine
ordering in the repository's Projective.NoncommutativeCrossRatio owner.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.Transport

variable {R : Type*} [Ring R]

abbrev Block := Matrix (Fin 2) (Fin 2) R

def shear (z : R) : Block (R := R) := !![1, z; 0, 1]

theorem shear_mul_neg (z : R) : shear z * shear (-z) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]

def shearUnit (z : R) : (Block (R := R))ˣ where
  val := shear z
  inv := shear (-z)
  val_inv := shear_mul_neg z
  inv_val := by simpa using shear_mul_neg (-z)

/-- An invertible block acting by the same coefficient unit on both components. -/
def diagonalBlock (u : Rˣ) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![↑u, 0; 0, ↑u]
  inv := !![↑(u⁻¹), 0; 0, ↑(u⁻¹)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul]

theorem block_noncommutative [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨shear 1, !![1, 0; 1, 1], ?_⟩
  intro h
  have he := congrArg (fun M : Block (R := R) => M 0 0) h
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two] at he

/-- The diagonal entry of an invertible lower triangular block is invertible
when the other diagonal entry is invertible. No stable-finiteness assumption
on the coefficient ring is needed. -/
theorem isUnit_schur_block (w c d : R) (h : IsUnit (!![w, 0; c, d] : Block))
    (hd : IsUnit d) : IsUnit w := by
  obtain ⟨M, hM⟩ := h
  let N : Block (R := R) := ↑(M⁻¹)
  have hl : N * !![w, 0; c, d] = 1 := by rw [← hM]; exact Units.inv_mul M
  have hr : !![w, 0; c, d] * N = 1 := by rw [← hM]; exact Units.mul_inv M
  have hl01 := congrArg (fun T : Block (R := R) => T 0 1) hl
  have hl00 := congrArg (fun T : Block (R := R) => T 0 0) hl
  have hr00 := congrArg (fun T : Block (R := R) => T 0 0) hr
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hl01 hl00 hr00
  have hn : N 0 1 = 0 := by
    have hh := congrArg (fun r : R => r * Ring.inverse d) hl01
    simpa [mul_assoc, Ring.mul_inverse_cancel _ hd] using hh
  refine ⟨⟨w, N 0 0, hr00, ?_⟩, rfl⟩
  simpa [hn] using hl00

def fractional (a b c d z : R) : R :=
  (a * z + b) * Ring.inverse (c * z + d)

def weight (a b c d z : R) : R :=
  a - fractional a b c d z * c

theorem fractional_mul_den (a b c d z : R) (hz : IsUnit (c * z + d)) :
    fractional a b c d z * (c * z + d) = a * z + b := by
  rw [fractional, mul_assoc, Ring.inverse_mul_cancel _ hz, mul_one]

/-- Row and column elimination expose the coefficient that conjugates
the ordered cross-ratio. -/
theorem eliminate (a b c d z : R) (hz : IsUnit (c * z + d)) :
    shear (-fractional a b c d z) * !![a, b; c, d] * shear z =
      !![weight a b c d z, 0; c, c * z + d] := by
  have hq := fractional_mul_den a b c d z hz
  have hqd : fractional a b c d z * d =
      a * z + b - fractional a b c d z * c * z := by
    calc
      _ = fractional a b c d z * (c * z + d) -
          fractional a b c d z * c * z := by noncomm_ring
      _ = _ := by rw [hq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, weight, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring [hqd]

theorem weight_isUnit (a b c d z : R)
    (hM : IsUnit (!![a, b; c, d] : Block)) (hz : IsUnit (c * z + d)) :
    IsUnit (weight a b c d z) := by
  apply isUnit_schur_block _ c _ _ hz
  rw [← eliminate a b c d z hz]
  exact ((shearUnit (-fractional a b c d z)).isUnit.mul hM).mul (shearUnit z).isUnit

theorem fractional_sub (a b c d x y : R)
    (hx : IsUnit (c * x + d)) (hy : IsUnit (c * y + d)) :
    fractional a b c d x - fractional a b c d y =
      weight a b c d x * (x - y) * Ring.inverse (c * y + d) := by
  apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hy).mpr
  rw [sub_mul, fractional_mul_den _ _ _ _ _ hy]
  calc
    _ = (fractional a b c d x * (c * x + d) - (a * x + b)) +
        weight a b c d x * (x - y) := by unfold weight; noncomm_ring
    _ = _ := by rw [fractional_mul_den _ _ _ _ _ hx, sub_self, zero_add]

theorem fractional_sub_isUnit (a b c d x y : R)
    (hM : IsUnit (!![a, b; c, d] : Block))
    (hx : IsUnit (c * x + d)) (hy : IsUnit (c * y + d))
    (hxy : IsUnit (x - y)) :
    IsUnit (fractional a b c d x - fractional a b c d y) := by
  rw [fractional_sub _ _ _ _ _ _ hx hy]
  exact ((weight_isUnit a b c d x hM hx).mul hxy).mul hy.ringInverse

/-- The two denominators of the geometric cross-ratio stay invertible. -/
theorem crossRatio_domain (a b c d x₁ x₂ x₃ x₄ : R)
    (hM : IsUnit (!![a, b; c, d] : Block))
    (h₁ : IsUnit (c * x₁ + d)) (h₂ : IsUnit (c * x₂ + d))
    (h₃ : IsUnit (c * x₃ + d)) (h₄ : IsUnit (c * x₄ + d))
    (h₂₃ : IsUnit (x₂ - x₃)) (h₁₄ : IsUnit (x₁ - x₄)) :
    IsUnit (fractional a b c d x₂ - fractional a b c d x₃) ∧
      IsUnit (fractional a b c d x₁ - fractional a b c d x₄) :=
  ⟨fractional_sub_isUnit a b c d x₂ x₃ hM h₂ h₃ h₂₃,
    fractional_sub_isUnit a b c d x₁ x₄ hM h₁ h₄ h₁₄⟩

theorem inverse_fractional_sub (a b c d x y : R)
    (hM : IsUnit (!![a, b; c, d] : Block))
    (hx : IsUnit (c * x + d)) (hy : IsUnit (c * y + d)) :
    Ring.inverse (fractional a b c d x - fractional a b c d y) =
      (c * y + d) * Ring.inverse (x - y) * Ring.inverse (weight a b c d x) := by
  rw [fractional_sub _ _ _ _ _ _ hx hy,
    Ring.inverse_mul (Or.inr hy.ringInverse),
    Ring.inverse_inverse hy,
    Ring.inverse_mul (Or.inl (weight_isUnit a b c d x hM hx)), mul_assoc]

def crossRatio (x₁ x₂ x₃ x₄ : R) : R :=
  (x₁ - x₃) * Ring.inverse (x₂ - x₃) * (x₂ - x₄) * Ring.inverse (x₁ - x₄)

/-- The chart maps actual unit differences to unit differences, and its
cross-ratio changes by inner conjugation. -/
theorem crossRatio_covariant (a b c d x₁ x₂ x₃ x₄ : R)
    (hM : IsUnit (!![a, b; c, d] : Block))
    (h₁ : IsUnit (c * x₁ + d)) (h₂ : IsUnit (c * x₂ + d))
    (h₃ : IsUnit (c * x₃ + d)) (h₄ : IsUnit (c * x₄ + d)) :
    crossRatio (fractional a b c d x₁) (fractional a b c d x₂)
        (fractional a b c d x₃) (fractional a b c d x₄) =
      weight a b c d x₁ * crossRatio x₁ x₂ x₃ x₄ *
        Ring.inverse (weight a b c d x₁) := by
  have h₃c (y : R) : Ring.inverse (c * x₃ + d) * ((c * x₃ + d) * y) = y :=
    Ring.inverse_mul_cancel_left _ _ h₃
  have h₄c (y : R) : Ring.inverse (c * x₄ + d) * ((c * x₄ + d) * y) = y :=
    Ring.inverse_mul_cancel_left _ _ h₄
  have h₂c (y : R) : Ring.inverse (weight a b c d x₂) *
      (weight a b c d x₂ * y) = y :=
    Ring.inverse_mul_cancel_left _ _ (weight_isUnit a b c d x₂ hM h₂)
  rw [crossRatio, fractional_sub _ _ _ _ _ _ h₁ h₃,
    inverse_fractional_sub _ _ _ _ _ _ hM h₂ h₃,
    fractional_sub _ _ _ _ _ _ h₂ h₄,
    inverse_fractional_sub _ _ _ _ _ _ hM h₁ h₄]
  simp only [crossRatio, mul_assoc, h₃c, h₄c, h₂c]

/-- Equality to the old cross-ratio is exactly a commutation condition. -/
theorem crossRatio_fixed_iff (a b c d x₁ x₂ x₃ x₄ : R)
    (hM : IsUnit (!![a, b; c, d] : Block))
    (h₁ : IsUnit (c * x₁ + d)) (h₂ : IsUnit (c * x₂ + d))
    (h₃ : IsUnit (c * x₃ + d)) (h₄ : IsUnit (c * x₄ + d)) :
    crossRatio (fractional a b c d x₁) (fractional a b c d x₂)
        (fractional a b c d x₃) (fractional a b c d x₄) =
      crossRatio x₁ x₂ x₃ x₄ ↔
      Commute (weight a b c d x₁) (crossRatio x₁ x₂ x₃ x₄) := by
  rw [crossRatio_covariant _ _ _ _ _ _ _ _ hM h₁ h₂ h₃ h₄]
  have hw := weight_isUnit a b c d x₁ hM h₁
  constructor
  · intro h
    have he := congrArg (fun t => t * weight a b c d x₁) h
    exact (by simpa [mul_assoc, Ring.inverse_mul_cancel _ hw] using he :
      weight a b c d x₁ * crossRatio x₁ x₂ x₃ x₄ =
      crossRatio x₁ x₂ x₃ x₄ * weight a b c d x₁)
  · intro h
    rw [h.eq, mul_assoc, Ring.mul_inverse_cancel _ hw, mul_one]

end InfoGeometry.Arithmetic.Transport
