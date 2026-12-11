/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentIdealLifting
import Mathlib.LinearAlgebra.Matrix.Notation
set_option autoImplicit false

/-!
# Noncommutative CRT counterexamples

The triangular example is the actual subring of upper triangular two-by-two
matrices, over an arbitrary coefficient ring. Its two ideals are kernels of
the diagonal ring homomorphisms. Their ordered products differ although they
are comaximal. The integer example distinguishes quotient reduction from
lifting an idempotent back into the original ring.
-/

namespace InfoGeometry.Algebra.NoncommutativeCRTExamples

open InfoGeometry.Core.IdempotentGraphGrassmannian

variable (A : Type*) [Ring A]

/-- The upper triangular subring of two-by-two matrices. -/
def triangular : Subring (Matrix (Fin 2) (Fin 2) A) where
  carrier := {x | x 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' hx hy := by simpa using congrArg₂ (· + ·) hx hy
  neg_mem' hx := by simpa using congrArg Neg.neg hx
  mul_mem' {x y} hx hy := by
    change x 1 0 = 0 at hx
    change y 1 0 = 0 at hy
    change (x * y) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

/-- The first diagonal entry is a ring homomorphism on this subring. -/
def diagonal₀ : triangular A →+* A where
  toFun x := x.1 0 0
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.1 * y.1) 0 0 = _
    have hy : y.1 1 0 = 0 := y.2
    simp [Matrix.mul_apply, Fin.sum_univ_two, hy]

/-- The second diagonal entry is also a ring homomorphism. -/
def diagonal₁ : triangular A →+* A where
  toFun x := x.1 1 1
  map_zero' := rfl
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.1 * y.1) 1 1 = _
    have hx : x.1 1 0 = 0 := x.2
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

def firstKernel : Ideal (triangular A) := RingHom.ker (diagonal₀ A)
def secondKernel : Ideal (triangular A) := RingHom.ker (diagonal₁ A)

instance : (firstKernel A).IsTwoSided := inferInstanceAs (RingHom.ker _).IsTwoSided
instance : (secondKernel A).IsTwoSided := inferInstanceAs (RingHom.ker _).IsTwoSided

@[simp] theorem mem_firstKernel (x : triangular A) :
    x ∈ firstKernel A ↔ x.1 0 0 = 0 := Iff.rfl

@[simp] theorem mem_secondKernel (x : triangular A) :
    x ∈ secondKernel A ↔ x.1 1 1 = 0 := Iff.rfl

def e₀₀ : triangular A := ⟨!![1, 0; 0, 0], rfl⟩
def e₀₁ : triangular A := ⟨!![0, 1; 0, 0], rfl⟩
def e₁₁ : triangular A := ⟨!![0, 0; 0, 1], rfl⟩

theorem triangular_comaximal : firstKernel A ⊔ secondKernel A = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have h := (firstKernel A ⊔ secondKernel A).add_mem
    (show e₁₁ A ∈ firstKernel A ⊔ secondKernel A from
      Ideal.mem_sup_left (by simp [e₁₁]))
    (show e₀₀ A ∈ firstKernel A ⊔ secondKernel A from
      Ideal.mem_sup_right (by simp [e₀₀]))
  have he : e₁₁ A + e₀₀ A = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e₀₀, e₁₁]
  rwa [he] at h

/-- The product in this order is zero, despite comaximality. -/
theorem first_mul_second_eq_bot : firstKernel A * secondKernel A = ⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  have hx₀ : x.1 0 0 = 0 := hx
  have hy₁ : y.1 1 1 = 0 := hy
  have hx₁₀ : x.1 1 0 = 0 := x.2
  have hy₁₀ : y.1 1 0 = 0 := y.2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx₀, hy₁, hx₁₀, hy₁₀]

/-- Reversing the product recovers the intersection. -/
theorem second_mul_first_eq_inf :
    secondKernel A * firstKernel A = firstKernel A ⊓ secondKernel A := by
  apply le_antisymm
  · exact le_inf Ideal.mul_le_right Ideal.mul_le_left
  · intro x hx
    have he : e₀₀ A * x = x := by
      apply Subtype.ext
      ext i j
      have hx₁ : x.1 1 1 = 0 := hx.2
      have hx₁₀ : x.1 1 0 = 0 := x.2
      fin_cases i <;> fin_cases j <;>
        simp [e₀₀, Matrix.mul_apply, Fin.sum_univ_two, hx₁₀, hx₁]
    rw [← he]
    exact Ideal.mul_mem_mul (by simp [e₀₀]) hx.1

theorem intersection_sq_eq_bot :
    (firstKernel A ⊓ secondKernel A) ^ 2 = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    (firstKernel A ⊓ secondKernel A) ^ 2 =
        (firstKernel A ⊓ secondKernel A) * (firstKernel A ⊓ secondKernel A) := by
          rw [Submodule.pow_succ, Submodule.pow_one]
    _ ≤ firstKernel A * secondKernel A := Ideal.mul_mono inf_le_left inf_le_right
    _ = ⊥ := first_mul_second_eq_bot A

theorem e₀₁_mem_inf : e₀₁ A ∈ firstKernel A ⊓ secondKernel A := by
  constructor <;> simp [e₀₁]

theorem e₀₁_ne_zero [Nontrivial A] : e₀₁ A ≠ 0 := by
  intro h
  have hh := congrArg (fun x : triangular A => x.1 0 1) h
  have h10 : (1 : A) = 0 := by simpa [e₀₁] using hh
  exact one_ne_zero h10

theorem ordered_products_ne [Nontrivial A] :
    firstKernel A * secondKernel A ≠ secondKernel A * firstKernel A := by
  rw [first_mul_second_eq_bot, second_mul_first_eq_inf]
  intro h
  have hm := e₀₁_mem_inf A
  rw [← h, Submodule.mem_bot] at hm
  exact e₀₁_ne_zero A hm

/-- The proposed off-diagonal Bézout example has zero product. -/
theorem corrected_bezout_product :
    (e₀₀ A + e₀₁ A) * (e₁₁ A - e₀₁ A) = 0 := by
  apply Subtype.ext
  ext i j
  change (((e₀₀ A).1 + (e₀₁ A).1) * ((e₁₁ A).1 - (e₀₁ A).1)) i j = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e₀₀, e₀₁, e₁₁]

/-- Left and right raw representatives can nevertheless differ. -/
theorem triangular_sided_discrepancy :
    e₀₁ A * e₁₁ A - e₁₁ A * e₀₁ A = e₀₁ A := by
  apply Subtype.ext
  ext i j
  change ((e₀₁ A).1 * (e₁₁ A).1) i j -
    ((e₁₁ A).1 * (e₀₁ A).1) i j = (e₀₁ A).1 i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [e₀₁, e₁₁]

/-- The native triangular ring is noncommutative when its
coefficient ring is nontrivial. -/
theorem triangular_noncommutative [Nontrivial A] :
    e₀₁ A * e₁₁ A ≠ e₁₁ A * e₀₁ A := by
  intro h
  have hd := triangular_sided_discrepancy A
  rw [h, sub_self] at hd
  exact e₀₁_ne_zero A hd.symm

/-- The same explicit elements witness noncommutativity on the native matrix
carrier underlying the triangular subring. -/
theorem triangular_matrix_noncommutativity [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨(e₀₁ A).1, (e₁₁ A).1, ?_⟩
  intro h
  apply triangular_noncommutative A
  exact Subtype.ext h

/-- A square-zero off-diagonal seed is removed by one polynomial correction. -/
theorem triangular_one_step_correction : newtonPeirceStep (e₀₁ A) = 0 := by
  have hsq : e₀₁ A * e₀₁ A = 0 := by
    apply Subtype.ext
    ext i j
    change ((e₀₁ A).1 * (e₀₁ A).1) i j = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [e₀₁]
  unfold newtonPeirceStep
  simp [mul_assoc, hsq]

/-- The modular idempotent `4 mod 6` has no integral idempotent lift. -/
theorem integer_mod_six_no_idempotent_lift :
    ¬ ∃ e : ℤ, IsIdempotentElem e ∧ (6 : ℤ) ∣ e - 4 := by
  rintro ⟨e, he, hc⟩
  have hz : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · norm_num [h] at hc
  · have h₁ : e = 1 := sub_eq_zero.mp h
    norm_num [h₁] at hc

theorem integer_four_has_modular_defect :
    (6 : ℤ) ∣ idempotencyDefect (4 : ℤ) := by
  norm_num [idempotencyDefect]

end InfoGeometry.Algebra.NoncommutativeCRTExamples
