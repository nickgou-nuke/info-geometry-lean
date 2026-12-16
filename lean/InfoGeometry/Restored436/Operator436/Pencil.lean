/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.PointCount
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Congruence of an invertible pencil and incidence in a module

The leading coefficient is an independent unit, distinct from a Peirce
idempotent unless the decomposition is trivial. A scalar phase may be used
in incidence, including a complex phase or a real parameter.
-/

namespace InfoGeometry.Arithmetic.Pencil
noncomputable section

section Ring
variable {A : Type*} [Ring A] [StarRing A]

theorem normalized_congruence (P C : Aˣ) (H : A) :
    (↑((C * P * star C)⁻¹) : A) * ((C : A) * H * (↑(star C) : A)) =
      (↑((star C)⁻¹) : A) * ((↑P⁻¹ : A) * H) * (↑(star C) : A) := by
  simp [mul_inv_rev, mul_assoc]

variable {M : Type*} [AddCommGroup M] [Module A M]

def incidence (X : A) (p : M) : M × M := (X • p, p)

def contragredient (C : Aˣ) (t : M × M) : M × M :=
  ((C : A) • t.1, (↑((star C)⁻¹) : A) • t.2)

theorem incidence_equivariant (C : Aˣ) (X : A) (p : M) :
    contragredient C (incidence X p) =
      incidence ((C : A) * X * (↑(star C) : A)) ((↑((star C)⁻¹) : A) • p) := by
  apply Prod.ext
  · simp only [contragredient, incidence, smul_smul, mul_assoc, Units.mul_inv, mul_one]
  · rfl

variable {K : Type*} [CommRing K] [Algebra K A]
    [Module K M] [IsScalarTower K A M]

theorem phase_incidence_equivariant (j : K) (C : Aˣ) (X : A) (p : M) :
    contragredient C (j • (X • p), p) =
      (j • (((C : A) * X * (↑(star C) : A)) • ((↑((star C)⁻¹) : A) • p)),
        (↑((star C)⁻¹) : A) • p) := by
  apply Prod.ext
  · simp only [contragredient, smul_comm (C : A) j, smul_smul, mul_assoc, Units.mul_inv, mul_one]
  · rfl

end Ring

section Determinant
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

theorem determinant_factor (P : (Matrix n n K)ˣ) (H : Matrix n n K) (z : K) :
    ((P : Matrix n n K) - z • H).det =
      (P : Matrix n n K).det * (1 - z • ((↑P⁻¹ : Matrix n n K) * H)).det := by
  rw [← Matrix.det_mul]
  congr 1
  simp [mul_sub, ← mul_assoc]

theorem normalized_trace_congruence [StarRing K] (P C : (Matrix n n K)ˣ)
    (H : Matrix n n K) :
    Matrix.trace ((↑((C * P * star C)⁻¹) : Matrix n n K) *
      ((C : Matrix n n K) * H * (↑(star C) : Matrix n n K))) =
      Matrix.trace ((↑P⁻¹ : Matrix n n K) * H) := by
  rw [normalized_congruence]
  exact Matrix.trace_units_conj' _ _

/-- The matrix carrier used by the trace example retains noncommuting elements. -/
theorem exists_noncommuting :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X :=
  PointCount.exists_noncommuting

/-- Raw trace can change under congruence by an invertible real matrix. -/
theorem congruence_trace_counterexample :
    ∃ C : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      Matrix.trace ((C : Matrix (Fin 2) (Fin 2) ℝ) * 1 * star (C : Matrix (Fin 2) (Fin 2) ℝ)) =
        17 / 4 ∧
      Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  let c : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,1/2]
  let d : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,0;0,2]
  have hc : c * d = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [c,d,Matrix.mul_apply,Fin.sum_univ_two]
  have hd : d * c = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [c,d,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨⟨c,d,hc,hd⟩, ?_, ?_⟩
  · norm_num [c, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply]
  · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

end Determinant
end
end InfoGeometry.Arithmetic.Pencil
