/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebraic.PalevGreenSuperalgebra

/-!
# Stoilova–Palev ↔ 5-Graded Super-Poincaré Bridge

Connects:
1. Stoilova & Van der Jeugt (2005) length-5 `A(m|n)` (`Step 2, j - i = 1`, Eq. 3.10)
   Peirce wings directly to `InfoGeometry.Algebra.TripotentFrame` (`gradeP1`, `gradeP2`,
   `superPoincareTrans`, and `superPoincareTrans_mul`).
2. Palev (1996) `osp(3|2)` Green generators (`osp32FMinus`, `osp32BMinus`) to a concrete
   `5×5` `TripotentFrame` (`Pp = E₀₀ + E₁₁`, `P0 = E₂₂`, `Pm = E₃₃ + E₄₄`), showing that
   the `gradeP1` projections of `F⁻` (left wing) and `B⁻` (right wing) generate the
   `gradeP2` Super-Poincaré translation sector.
-/

namespace InfoGeometry.Superalgebra

open Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebraic

section AbstractSuperPoincareBridge

variable {A : Type*} [Ring A] (F : TripotentFrame A)

/-- Left Stoilova wing `Pp * X * P0` inside `TripotentFrame.gradeP1`. -/
def stoilovaLeftWing (X : A) : A := F.Pp * X * F.P0

/-- Right Stoilova wing `P0 * X * Pm` inside `TripotentFrame.gradeP1`. -/
def stoilovaRightWing (X : A) : A := F.P0 * X * F.Pm

/-- `TripotentFrame.gradeP1` is the exact sum of the two Stoilova Eq. (3.10) wings. -/
theorem gradeP1_eq_stoilova_wings (X : A) :
    F.gradeP1 X = stoilovaLeftWing F X + stoilovaRightWing F X := rfl

/-- Same-side Stoilova wings square to zero inside `TripotentFrame`. -/
theorem stoilova_wings_same_side_vanish (X X' Y Y' : A) :
    stoilovaLeftWing F X * stoilovaLeftWing F X' = 0 ∧
      stoilovaRightWing F Y * stoilovaRightWing F Y' = 0 := by
  refine ⟨?_, ?_⟩
  · exact (peirce_wing_same_side_vanish F.Pp F.P0 F.P0_Pp F.Pp_P0 X X' Y Y').1
  · calc (F.P0 * Y * F.Pm) * (F.P0 * Y' * F.Pm)
        = F.P0 * Y * (F.Pm * F.P0) * Y' * F.Pm := by simp only [mul_assoc]
      _ = 0 := by rw [F.Pm_P0]; simp

/-- Stoilova `gradeP1 * gradeP1 = gradeP2` Super-Poincaré closure on `TripotentFrame`. -/
theorem stoilova_supercharge_to_momentum (X Y : A) :
    (stoilovaLeftWing F X + stoilovaRightWing F X) *
      (stoilovaLeftWing F Y + stoilovaRightWing F Y) =
      F.gradeP2 (X * F.P0 * Y) :=
  (F.five_grade_multiplication_laws X Y).1

/-- Salam–Strathdee Super-Poincaré group law driven by Stoilova wings. -/
theorem stoilova_superPoincare_group_law (half Θ₁ X₁ Θ₂ X₂ : A)
    (h_two : half + half = 1) (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half Θ₁ X₁ * F.superPoincareTrans half Θ₂ X₂ =
      F.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁)) :=
  F.superPoincareTrans_mul half Θ₁ X₁ Θ₂ X₂ h_two h_comm

end AbstractSuperPoincareBridge

section Osp32ConcreteSuperPoincare

variable {R : Type*} [CommRing R]

private lemma mat5E_mul_sp (i j k l : Fin 5) :
    (mat5E i j : Matrix (Fin 5) (Fin 5) R) * mat5E k l =
      if j = k then mat5E i l else 0 := by
  ext r c
  simp only [mat5E, Matrix.mul_apply]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc]
    · intro b _ hb; simp [hb]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · simp only [hj, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbj : b = j
    · subst hbj; simp [hj]
    · simp [hbj]

/-- Concrete `5×5` `TripotentFrame` on `osp(3|2)`:
`Pp = e₀₀ + e₁₁`, `Pm = e₃₃ + e₄₄`, and `P0 = 1 - Pp - Pm = e₂₂` (rank-1 middle sector). -/
def osp32TripotentFrame : TripotentFrame (Matrix (Fin 5) (Fin 5) R) where
  Pp := mat5E 0 0 + mat5E 1 1
  Pm := mat5E 3 3 + mat5E 4 4
  hpp := by
    simp only [Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add]
  hmm := by
    simp only [Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add]
  hpm := by
    simp only [Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      add_zero]
  hmp := by
    simp only [Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      add_zero]

private lemma osp32TripotentFrame_P0 :
    (osp32TripotentFrame : TripotentFrame (Matrix (Fin 5) (Fin 5) R)).P0 = mat5E 2 2 := by
  unfold TripotentFrame.P0 osp32TripotentFrame
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat5E]

/-- Palev's `osp(3|2)` `F⁻` projects onto the left `gradeP1` wing `s2 • e₁₂`
and `B⁻` projects onto the right `gradeP1` wing `s2 • e₂₃`. -/
theorem osp32_green_gradeP1_wings (s2 : R) :
    (osp32TripotentFrame : TripotentFrame (Matrix (Fin 5) (Fin 5) R)).gradeP1 (osp32FMinus s2) =
        s2 • mat5E 1 2 ∧
      (osp32TripotentFrame : TripotentFrame (Matrix (Fin 5) (Fin 5) R)).gradeP1 (osp32BMinus s2) =
        s2 • mat5E 2 3 := by
  unfold TripotentFrame.gradeP1
  rw [osp32TripotentFrame_P0]
  unfold osp32TripotentFrame osp32FMinus osp32BMinus
  refine ⟨?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      sub_zero, add_zero, zero_add, Matrix.zero_mul, smul_zero]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, mat5E_mul_sp, Fin.reduceEq, ↓reduceIte,
      sub_zero, add_zero, zero_add, Matrix.zero_mul, smul_zero]

/-- Concrete non-commutativity witness on `osp32TripotentFrame` over `[Nontrivial R]`. -/
theorem osp32_tripotent_noncomm_witness [Nontrivial R] :
    (osp32FMinus (1 : R)) * (osp32BMinus (1 : R)) ≠
      (osp32BMinus (1 : R)) * (osp32FMinus (1 : R)) := by
  intro h
  have h13 := congr_fun (congr_fun h 1) 3
  simp [osp32FMinus, osp32BMinus, mat5E, Matrix.mul_apply] at h13

end Osp32ConcreteSuperPoincare

end InfoGeometry.Superalgebra
