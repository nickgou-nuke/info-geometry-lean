/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Canonical

open Matrix Finset BigOperators

noncomputable section

variable (𝕜 : Type*) [CommRing 𝕜]

def leviCivita3 (a b c : Fin 3) : 𝕜 :=
  if a = b ∨ b = c ∨ a = c then 0
  else if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else -1

theorem leviCivita3_skew (a b c : Fin 3) :
    leviCivita3 𝕜 b a c = -leviCivita3 𝕜 a b c ∧
    leviCivita3 𝕜 a c b = -leviCivita3 𝕜 a b c ∧
    leviCivita3 𝕜 c b a = -leviCivita3 𝕜 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [leviCivita3]

theorem leviCivita3_contract_eq_det (v w u : Fin 3 → 𝕜) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita3 𝕜 a b c * v a * w b * u c) =
      (!![v 0, v 1, v 2; w 0, w 1, w 2; u 0, u 1, u 2] :
        Matrix (Fin 3) (Fin 3) 𝕜).det := by
  rw [Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, leviCivita3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
  ring

theorem leviCivita3_gl3_transform (g : Matrix (Fin 3) (Fin 3) 𝕜) (a b c : Fin 3) :
    (∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
      g a a' * g b b' * g c c' * leviCivita3 𝕜 a' b' c') =
      g.det * leviCivita3 𝕜 a b c := by
  have hsum_reorder :
      (∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
        g a a' * g b b' * g c c' * leviCivita3 𝕜 a' b' c') =
      (∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
        leviCivita3 𝕜 a' b' c' * g a a' * g b b' * g c c') := by
    refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b' _ =>
      Finset.sum_congr rfl (fun c' _ => by ring)))
  rw [hsum_reorder, leviCivita3_contract_eq_det 𝕜 (g a) (g b) (g c)]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Matrix.det_fin_three, leviCivita3] <;> ring

theorem leviCivita3_sl3_su3_invariant (g : Matrix (Fin 3) (Fin 3) ℂ)
    (hg_det : g.det = 1) (a b c : Fin 3) :
    (∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
      g a a' * g b b' * g c c' * leviCivita3 ℂ a' b' c') =
      leviCivita3 ℂ a b c := by
  rw [leviCivita3_gl3_transform ℂ g a b c, hg_det, one_mul]

theorem leviCivita3_self_contraction :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita3 𝕜 a b c * leviCivita3 𝕜 a b c) = 6 := by
  simp [Fin.sum_univ_three, leviCivita3]
  norm_num

end

end InfoGeometry.Canonical
