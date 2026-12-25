/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Five grades for a matrix tripotent -/
noncomputable section
namespace InfoGeometry.ChiralPlabic.Peirce
open Matrix
def peircePlus {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (J * J + J)

def peirceZero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - J * J

def peirceMinus {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (J * J - J)

def tripotentFiveGrade {n : ℕ} (J X : Matrix (Fin n) (Fin n) ℂ) :
    ℤ → Matrix (Fin n) (Fin n) ℂ
  | 2 => peircePlus J * X * peirceMinus J
  | 1 => peircePlus J * X * peirceZero J + peirceZero J * X * peirceMinus J
  | 0 => peircePlus J * X * peircePlus J + peirceZero J * X * peirceZero J +
      peirceMinus J * X * peirceMinus J
  | -1 => peirceZero J * X * peircePlus J + peirceMinus J * X * peirceZero J
  | -2 => peirceMinus J * X * peircePlus J
  | _ => 0


def ad {n : ℕ} (J X : Matrix (Fin n) (Fin n) ℂ) := J * X - X * J

theorem ad_add {n : ℕ} (J X Y : Matrix (Fin n) (Fin n) ℂ) :
    ad J (X + Y) = ad J X + ad J Y := by
  unfold ad
  noncomm_ring

theorem ad_sandwich {n : ℕ} (J P Q X : Matrix (Fin n) (Fin n) ℂ)
    (a b : ℂ) (hp : J * P = a • P) (hq : Q * J = b • Q) :
    ad J (P * X * Q) = (a - b) • (P * X * Q) := by
  unfold ad
  calc
    _ = (J * P) * X * Q - (P * X) * (Q * J) := by noncomm_ring
    _ = _ := by rw [hp, hq]; simp only [smul_mul_assoc, mul_smul_comm, sub_smul]

theorem tripotent_fiveGraded_peirce_decomposition {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J * J = J)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X = tripotentFiveGrade J X (-2) + tripotentFiveGrade J X (-1) +
        tripotentFiveGrade J X 0 + tripotentFiveGrade J X 1 +
        tripotentFiveGrade J X 2 ∧
      (∀ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        J * tripotentFiveGrade J X m - tripotentFiveGrade J X m * J =
          (m : ℂ) • tripotentFiveGrade J X m) := by
  have hsumP : peircePlus J + peirceZero J + peirceMinus J = 1 := by
    unfold peircePlus peirceZero peirceMinus
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hJPp : J * peircePlus J = peircePlus J ∧ peircePlus J * J = peircePlus J := by
    unfold peircePlus
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, hJ, add_comm]
    · rw [Matrix.smul_mul, Matrix.add_mul, hJ, add_comm]
  have hJP0 : J * peirceZero J = 0 ∧ peirceZero J * J = 0 := by
    unfold peirceZero
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, sub_self]
    · rw [Matrix.sub_mul, Matrix.one_mul, hJ, sub_self]
  have hJPm : J * peirceMinus J = -peirceMinus J ∧ peirceMinus J * J = -peirceMinus J := by
    unfold peirceMinus
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hJ, ← smul_neg, neg_sub]
    · rw [Matrix.smul_mul, Matrix.sub_mul, hJ, ← smul_neg, neg_sub]

  have jp : J * peircePlus J = (1 : ℂ) • peircePlus J := by simpa using hJPp.1
  have pj : peircePlus J * J = (1 : ℂ) • peircePlus J := by simpa using hJPp.2
  have jz : J * peirceZero J = (0 : ℂ) • peirceZero J := by simpa using hJP0.1
  have zj : peirceZero J * J = (0 : ℂ) • peirceZero J := by simpa using hJP0.2
  have jm : J * peirceMinus J = (-1 : ℂ) • peirceMinus J := by simpa using hJPm.1
  have mj : peirceMinus J * J = (-1 : ℂ) • peirceMinus J := by simpa using hJPm.2
  refine ⟨?_, ?_⟩
  · have hX : X = (peircePlus J + peirceZero J + peirceMinus J) * X *
        (peircePlus J + peirceZero J + peirceMinus J) := by
      rw [hsumP, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hX]
    simp only [tripotentFiveGrade, Matrix.add_mul, Matrix.mul_add]
    abel
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals change ad J (tripotentFiveGrade J X _) = _
    all_goals simp only [tripotentFiveGrade, ad_add]
    · rw [ad_sandwich J _ _ X (-1) 1 jm pj]; norm_num
    · rw [ad_sandwich J _ _ X 0 1 jz pj, ad_sandwich J _ _ X (-1) 0 jm zj]
      module
    · rw [ad_sandwich J _ _ X 1 1 jp pj, ad_sandwich J _ _ X 0 0 jz zj,
        ad_sandwich J _ _ X (-1) (-1) jm mj]
      module
    · rw [ad_sandwich J _ _ X 1 0 jp zj, ad_sandwich J _ _ X 0 (-1) jz mj]
      module
    · rw [ad_sandwich J _ _ X 1 (-1) jp mj]; norm_num
end InfoGeometry.ChiralPlabic.Peirce
