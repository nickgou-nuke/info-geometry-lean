/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic

/-!
# Exterior parity and the finite Dirac operator
The coordinate carrier is the real exterior algebra in its ordered mask
basis, with explicit creation and contraction operators.
-/
set_option maxHeartbeats 400000
noncomputable section
namespace InfoGeometry.ChiralPlabic.Exterior16

abbrev Mask4 := Bool × Bool × Bool × Bool
abbrev Ext4R := Mask4 → ℝ

def maskGrade (b : Mask4) : ℕ :=
  (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) +
    (if b.2.2.1 then 1 else 0) + (if b.2.2.2 then 1 else 0)

theorem ext4_binomial_grade_counts :
    Fintype.card Mask4 = 16 ∧
      (Finset.univ.filter (fun b : Mask4 => maskGrade b = 0)).card = 1 ∧
      (Finset.univ.filter (fun b : Mask4 => maskGrade b = 1)).card = 4 ∧
      (Finset.univ.filter (fun b : Mask4 => maskGrade b = 2)).card = 6 ∧
      (Finset.univ.filter (fun b : Mask4 => maskGrade b = 3)).card = 4 ∧
      (Finset.univ.filter (fun b : Mask4 => maskGrade b = 4)).card = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def extWedge (a : Fin 4) : Ext4R →ₗ[ℝ] Ext4R where
  toFun f b :=
    match a with
    | 0 => if b.1 then f (false, b.2.1, b.2.2.1, b.2.2.2) else 0
    | 1 => if b.2.1 then (if b.1 then -1 else 1) * f (b.1, false, b.2.2.1, b.2.2.2) else 0
    | 2 => if b.2.2.1 then (if b.1 != b.2.1 then -1 else 1) *
        f (b.1, b.2.1, false, b.2.2.2) else 0
    | 3 => if b.2.2.2 then (if (b.1 != b.2.1) != b.2.2.1 then -1 else 1) *
        f (b.1, b.2.1, b.2.2.1, false) else 0
  map_add' f g := by
    ext b; fin_cases a <;> simp <;> split_ifs <;> ring
  map_smul' r f := by
    ext b; fin_cases a <;> simp <;> split_ifs <;> ring

def extContract (a : Fin 4) : Ext4R →ₗ[ℝ] Ext4R where
  toFun f b :=
    match a with
    | 0 => if b.1 then 0 else f (true, b.2.1, b.2.2.1, b.2.2.2)
    | 1 => if b.2.1 then 0 else (if b.1 then -1 else 1) * f (b.1, true, b.2.2.1, b.2.2.2)
    | 2 => if b.2.2.1 then 0 else (if b.1 != b.2.1 then -1 else 1) *
        f (b.1, b.2.1, true, b.2.2.2)
    | 3 => if b.2.2.2 then 0 else (if (b.1 != b.2.1) != b.2.2.1 then -1 else 1) *
        f (b.1, b.2.1, b.2.2.1, true)
  map_add' f g := by
    ext b; fin_cases a <;> simp <;> split_ifs <;> ring
  map_smul' r f := by
    ext b; fin_cases a <;> simp <;> split_ifs <;> ring

theorem extWedge_extContract_car (a b : Fin 4) (ω : Ext4R) :
    extWedge a (extContract b ω) + extContract b (extWedge a ω) =
      (if a = b then (1 : ℝ) else 0) • ω ∧
      extWedge a (extWedge a ω) = 0 ∧
      extContract a (extContract a ω) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;> fin_cases b <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [extWedge, extContract] <;> ring
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [extWedge]
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [extContract]

def chiralityEnd : Ext4R →ₗ[ℝ] Ext4R where
  toFun ω b := (if (b.1 != b.2.1) != (b.2.2.1 != b.2.2.2) then -1 else 1) * ω b
  map_add' _ _ := by ext b; simp [mul_add]
  map_smul' _ _ := by ext b; simp <;> ring

def chiralProjectorPlus : Ext4R →ₗ[ℝ] Ext4R :=
  (1 / 2 : ℝ) • (LinearMap.id + chiralityEnd)

def chiralProjectorMinus : Ext4R →ₗ[ℝ] Ext4R :=
  (1 / 2 : ℝ) • (LinearMap.id - chiralityEnd)

def chiralDirac (k : Fin 4 → ℝ) : Ext4R →ₗ[ℝ] Ext4R :=
  ∑ a : Fin 4, k a • (extWedge a + extContract a)

def chiralDiracPlus (k : Fin 4 → ℝ) : Ext4R →ₗ[ℝ] Ext4R :=
  chiralProjectorMinus.comp ((chiralDirac k).comp chiralProjectorPlus)

def chiralDiracMinus (k : Fin 4 → ℝ) : Ext4R →ₗ[ℝ] Ext4R :=
  chiralProjectorPlus.comp ((chiralDirac k).comp chiralProjectorMinus)

set_option maxHeartbeats 400000

private theorem clifford_anticomm_0 (b : Fin 4) (ω : Ext4R) :
    (extWedge 0 + extContract 0) ((extWedge b + extContract b) ω) +
      (extWedge b + extContract b) ((extWedge 0 + extContract 0) ω) =
        (if (0 : Fin 4) = b then (2 : ℝ) else 0) • ω := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem clifford_anticomm_1 (b : Fin 4) (ω : Ext4R) :
    (extWedge 1 + extContract 1) ((extWedge b + extContract b) ω) +
      (extWedge b + extContract b) ((extWedge 1 + extContract 1) ω) =
        (if (1 : Fin 4) = b then (2 : ℝ) else 0) • ω := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem clifford_anticomm_2 (b : Fin 4) (ω : Ext4R) :
    (extWedge 2 + extContract 2) ((extWedge b + extContract b) ω) +
      (extWedge b + extContract b) ((extWedge 2 + extContract 2) ω) =
        (if (2 : Fin 4) = b then (2 : ℝ) else 0) • ω := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem clifford_anticomm_3 (b : Fin 4) (ω : Ext4R) :
    (extWedge 3 + extContract 3) ((extWedge b + extContract b) ω) +
      (extWedge b + extContract b) ((extWedge 3 + extContract 3) ω) =
        (if (3 : Fin 4) = b then (2 : ℝ) else 0) • ω := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases b <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

theorem clifford_anticommutator (a b : Fin 4) (ω : Ext4R) :
    (extWedge a + extContract a) ((extWedge b + extContract b) ω) +
      (extWedge b + extContract b) ((extWedge a + extContract a) ω) =
        (if a = b then (2 : ℝ) else 0) • ω := by
  fin_cases a
  · exact clifford_anticomm_0 b ω
  · exact clifford_anticomm_1 b ω
  · exact clifford_anticomm_2 b ω
  · exact clifford_anticomm_3 b ω

theorem chirality_sq : chiralityEnd.comp chiralityEnd = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  funext ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [chiralityEnd]

theorem chirality_anticommute (a : Fin 4) :
    chiralityEnd.comp (extWedge a + extContract a) =
      -(extWedge a + extContract a).comp chiralityEnd := by
  apply LinearMap.ext
  intro ω
  funext ⟨b0, b1, b2, b3⟩
  fin_cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [chiralityEnd, extWedge, extContract] <;> ring

theorem projector_sum : chiralProjectorPlus + chiralProjectorMinus = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  funext b
  simp [chiralProjectorPlus, chiralProjectorMinus]
  ring

theorem projector_cross : chiralProjectorPlus.comp chiralProjectorMinus = 0 := by
  apply LinearMap.ext
  intro ω
  funext ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [chiralProjectorPlus, chiralProjectorMinus, chiralityEnd] <;> ring

theorem dirac_anticommute (k : Fin 4 → ℝ) :
    chiralityEnd.comp (chiralDirac k) = -(chiralDirac k).comp chiralityEnd := by
  apply LinearMap.ext
  intro ω
  funext b
  have h (a : Fin 4) :
      chiralityEnd ((extWedge a + extContract a) ω) b =
        -((extWedge a + extContract a) (chiralityEnd ω)) b :=
    congrFun (LinearMap.congr_fun (chirality_anticommute a) ω) b
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply] 
  unfold chiralDirac
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dirac_square (k : Fin 4 → ℝ) :
    (chiralDirac k).comp (chiralDirac k) = (∑ a : Fin 4, k a ^ 2) • LinearMap.id := by
  apply LinearMap.ext
  intro ω
  funext b
  have h (a c : Fin 4) :
      ((extWedge a + extContract a) ((extWedge c + extContract c) ω)) b +
      ((extWedge c + extContract c) ((extWedge a + extContract a) ω)) b =
        (if a = c then (2 : ℝ) else 0) * ω b := by
    exact congrFun (clifford_anticommutator a c ω) b
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h33 := h 3 3
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h12 := h 1 2
  have h13 := h 1 3
  have h23 := h 2 3
  simp at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, chiralDirac, Fin.sum_univ_four,
    LinearMap.add_apply, map_add, map_smul, Pi.add_apply] 
  linear_combination
    (k 0 ^ 2 / 2) * h00 + (k 1 ^ 2 / 2) * h11 +
    (k 2 ^ 2 / 2) * h22 + (k 3 ^ 2 / 2) * h33 +
    (k 0 * k 1) * h01 + (k 0 * k 2) * h02 + (k 0 * k 3) * h03 +
    (k 1 * k 2) * h12 + (k 1 * k 3) * h13 + (k 2 * k 3) * h23

end InfoGeometry.ChiralPlabic.Exterior16
