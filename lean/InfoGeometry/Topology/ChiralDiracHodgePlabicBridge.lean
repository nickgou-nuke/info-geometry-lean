/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Topology.ChiralDiracHodgePlabicBridge

open Matrix

section WignerSU4Exterior16AndChiralDiracHodge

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

def maskComp (b : Mask4) : Mask4 :=
  (!b.1, !b.2.1, !b.2.2.1, !b.2.2.2)

def hodgeInversions (b : Mask4) : ℕ :=
  (if b.2.1 && !b.1 then 1 else 0) +
    (if b.2.2.1 && !b.1 then 1 else 0) +
    (if b.2.2.1 && !b.2.1 then 1 else 0) +
    (if b.2.2.2 && !b.1 then 1 else 0) +
    (if b.2.2.2 && !b.2.1 then 1 else 0) +
    (if b.2.2.2 && !b.2.2.1 then 1 else 0)

def hodgeSign (b : Mask4) : ℝ :=
  (-1 : ℝ) ^ hodgeInversions b

def hodgeStar4 : Ext4R →ₗ[ℝ] Ext4R where
  toFun ω b := hodgeSign (maskComp b) * ω (maskComp b)
  map_add' ω₁ ω₂ := by ext b; simp [mul_add]
  map_smul' r ω := by ext b; simp; ring

def IsPureGrade (k : ℕ) (ω : Ext4R) : Prop :=
  ∀ b : Mask4, maskGrade b ≠ k → ω b = 0

theorem hodgeStar4_reverses_grade {k : ℕ} (hk : k ≤ 4) {ω : Ext4R}
    (hω : IsPureGrade k ω) :
    IsPureGrade (4 - k) (hodgeStar4 ω) := by
  intro b hb
  change hodgeSign (maskComp b) * ω (maskComp b) = 0
  have hcomp_grade : maskGrade (maskComp b) = 4 - maskGrade b := by
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hgb : maskGrade b ≤ 4 := by
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hne : maskGrade (maskComp b) ≠ k := by
    intro heq
    apply hb
    omega
  rw [hω (maskComp b) hne, mul_zero]

theorem hodgeStar4_sq_on_grade {k : ℕ} {ω : Ext4R} (hω : IsPureGrade k ω) :
    hodgeStar4 (hodgeStar4 ω) = ((-1 : ℝ) ^ (k * (4 - k))) • ω := by
  ext b
  by_cases hgk : maskGrade b = k
  · subst hgk
    change hodgeSign (maskComp b) * (hodgeSign (maskComp (maskComp b)) *
        ω (maskComp (maskComp b))) =
      (-1 : ℝ) ^ (maskGrade b * (4 - maskGrade b)) * ω b
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [maskComp, hodgeSign, hodgeInversions, maskGrade] <;> norm_num
  · have h1 : ω b = 0 := hω b hgk
    have hcomp2 : maskComp (maskComp b) = b := by
      rcases b with ⟨b0, b1, b2, b3⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
    change hodgeSign (maskComp b) * (hodgeSign (maskComp (maskComp b)) *
        ω (maskComp (maskComp b))) =
      (-1 : ℝ) ^ (k * (4 - k)) * ω b
    rw [hcomp2, h1, mul_zero, mul_zero, mul_zero]

def extInner (ω η : Ext4R) : ℝ :=
  ∑ b : Mask4, ω b * η b

def bivectorEmbed (p01 p02 p03 p12 p13 p23 : ℝ) : Ext4R
  | (true, true, false, false) => p01
  | (true, false, true, false) => p02
  | (true, false, false, true) => p03
  | (false, true, true, false) => p12
  | (false, true, false, true) => p13
  | (false, false, true, true) => p23
  | _ => 0

def kleinQReal (p01 p02 p03 p12 p13 p23 : ℝ) : ℝ :=
  p01 * p23 - p02 * p13 + p03 * p12

def vol4Form : Ext4R :=
  fun b => if b = (true, true, true, true) then 1 else 0

def bivectorSelfDual (ω : Ext4R) : Ext4R :=
  (1 / 2 : ℝ) • (ω + hodgeStar4 ω)

def bivectorAntiSelfDual (ω : Ext4R) : Ext4R :=
  (1 / 2 : ℝ) • (ω - hodgeStar4 ω)

theorem bivector_wignerSU4_hodge_klein (p01 p02 p03 p12 p13 p23 : ℝ) :
    let p := bivectorEmbed p01 p02 p03 p12 p13 p23
    let pPlus := bivectorSelfDual p
    let pMinus := bivectorAntiSelfDual p
    IsPureGrade 2 p ∧
      pPlus + pMinus = p ∧
      hodgeStar4 pPlus = pPlus ∧
      hodgeStar4 pMinus = -pMinus ∧
      extInner pPlus pMinus = 0 ∧
      extInner p (hodgeStar4 p) = 2 * kleinQReal p01 p02 p03 p12 p13 p23 ∧
      extInner pPlus pPlus - extInner pMinus pMinus =
        2 * kleinQReal p01 p02 p03 p12 p13 p23 := by
  intro p pPlus pMinus
  have hp_grade : IsPureGrade 2 p := by
    rintro ⟨b0, b1, b2, b3⟩ hb
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [p, bivectorEmbed, maskGrade] at hb ⊢
  have hsq : hodgeStar4 (hodgeStar4 p) = p := by
    have hsq0 := hodgeStar4_sq_on_grade hp_grade
    norm_num at hsq0
    exact hsq0
  have hsum : pPlus + pMinus = p := by
    ext b
    dsimp [pPlus, pMinus, bivectorSelfDual, bivectorAntiSelfDual]
    simp; ring
  have heigP : hodgeStar4 pPlus = pPlus := by
    dsimp [pPlus, bivectorSelfDual]
    rw [map_smul, map_add, hsq, add_comm]
  have heigM : hodgeStar4 pMinus = -pMinus := by
    ext b
    dsimp [pMinus, bivectorAntiSelfDual]
    rw [map_smul, map_sub, hsq]
    simp; ring
  have hortho : extInner pPlus pMinus = 0 := by
    unfold extInner
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pPlus, pMinus, bivectorSelfDual,
      bivectorAntiSelfDual, hodgeStar4, LinearMap.coe_mk, AddHom.coe_mk, maskComp, hodgeSign,
      hodgeInversions, p, bivectorEmbed, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]
    norm_num; ring
  have hklein : extInner p (hodgeStar4 p) = 2 * kleinQReal p01 p02 p03 p12 p13 p23 := by
    unfold extInner kleinQReal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hodgeStar4, LinearMap.coe_mk,
      AddHom.coe_mk, maskComp, hodgeSign, hodgeInversions, p, bivectorEmbed,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]
    norm_num; ring
  have hdiff : extInner pPlus pPlus - extInner pMinus pMinus =
      2 * kleinQReal p01 p02 p03 p12 p13 p23 := by
    unfold extInner kleinQReal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pPlus, pMinus, bivectorSelfDual,
      bivectorAntiSelfDual, hodgeStar4, LinearMap.coe_mk, AddHom.coe_mk, maskComp, hodgeSign,
      hodgeInversions, p, bivectorEmbed, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]
    norm_num; ring
  exact ⟨hp_grade, hsum, heigP, heigM, hortho, hklein, hdiff⟩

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

theorem bivector_wedge_self_eq_two_kleinQ_vol4 (p01 p02 p03 p12 p13 p23 : ℝ) :
    let p := bivectorEmbed p01 p02 p03 p12 p13 p23
    p01 • (extWedge 0 (extWedge 1 p)) +
      p02 • (extWedge 0 (extWedge 2 p)) +
      p03 • (extWedge 0 (extWedge 3 p)) +
      p12 • (extWedge 1 (extWedge 2 p)) +
      p13 • (extWedge 1 (extWedge 3 p)) +
      p23 • (extWedge 2 (extWedge 3 p)) =
      (2 * kleinQReal p01 p02 p03 p12 p13 p23) • vol4Form := by
  intro p
  ext ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, p, bivectorEmbed, vol4Form, kleinQReal] <;>
    ring

set_option maxHeartbeats 400000 in
theorem extWedge_extContract_car (a b : Fin 4) (ω : Ext4R) :
    extWedge a (extContract b ω) + extContract b (extWedge a ω) =
      (if a = b then (1 : ℝ) else 0) • ω ∧
      extWedge a (extWedge a ω) = 0 ∧
      extContract a (extContract a ω) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;> fin_cases b <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [extWedge, extContract] <;> try ring
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [extWedge]
  · ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (dsimp [extContract]; try simp)

def chiralityEnd : Ext4R →ₗ[ℝ] Ext4R where
  toFun ω b := (if (b.1 != b.2.1) != (b.2.2.1 != b.2.2.2) then -1 else 1) * ω b
  map_add' _ _ := by ext b; simp [mul_add]
  map_smul' _ _ := by ext b; simp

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

private theorem extWedge_extContract_cliff_0 (c : Fin 4) (η : Ext4R) :
    (extWedge 0 + extContract 0) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 0 + extContract 0) η) =
    (if (0 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem extWedge_extContract_cliff_1 (c : Fin 4) (η : Ext4R) :
    (extWedge 1 + extContract 1) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 1 + extContract 1) η) =
    (if (1 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem extWedge_extContract_cliff_2 (c : Fin 4) (η : Ext4R) :
    (extWedge 2 + extContract 2) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 2 + extContract 2) η) =
    (if (2 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem extWedge_extContract_cliff_3 (c : Fin 4) (η : Ext4R) :
    (extWedge 3 + extContract 3) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 3 + extContract 3) η) =
    (if (3 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  ext ⟨b0, b1, b2, b3⟩
  fin_cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, extContract] <;> try ring

private theorem extWedge_extContract_cliff (a c : Fin 4) (η : Ext4R) :
    (extWedge a + extContract a) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge a + extContract a) η) =
    (if a = c then (2 : ℝ) else 0) • η := by
  fin_cases a
  · exact extWedge_extContract_cliff_0 c η
  · exact extWedge_extContract_cliff_1 c η
  · exact extWedge_extContract_cliff_2 c η
  · exact extWedge_extContract_cliff_3 c η

theorem chiralDirac_splitting_and_laplacian (k : Fin 4 → ℝ) :
    chiralityEnd.comp chiralityEnd = LinearMap.id ∧
      chiralProjectorPlus + chiralProjectorMinus = LinearMap.id ∧
      chiralProjectorPlus.comp chiralProjectorMinus = 0 ∧
      chiralityEnd.comp (chiralDirac k) = -(chiralDirac k).comp chiralityEnd ∧
      chiralDirac k = chiralDiracPlus k + chiralDiracMinus k ∧
      (chiralDirac k).comp (chiralDirac k) = (∑ a : Fin 4, k a ^ 2) • LinearMap.id := by
  have hchir_sq : chiralityEnd.comp chiralityEnd = LinearMap.id := by
    apply LinearMap.ext; intro ω; ext ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [chiralityEnd]
  have hproj_sum : chiralProjectorPlus + chiralProjectorMinus = LinearMap.id := by
    apply LinearMap.ext; intro ω; ext b
    simp [chiralProjectorPlus, chiralProjectorMinus]
    ring
  have hproj_ortho : chiralProjectorPlus.comp chiralProjectorMinus = 0 := by
    apply LinearMap.ext; intro ω; ext ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [chiralProjectorPlus, chiralProjectorMinus, chiralityEnd]
  have hanti_single : ∀ a : Fin 4,
      chiralityEnd.comp (extWedge a + extContract a) =
        -(extWedge a + extContract a).comp chiralityEnd := by
    intro a
    apply LinearMap.ext; intro ω; ext ⟨b0, b1, b2, b3⟩
    fin_cases a <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [chiralityEnd, extWedge, extContract] <;> try ring
  have hanti : chiralityEnd.comp (chiralDirac k) = -(chiralDirac k).comp chiralityEnd := by
    apply LinearMap.ext; intro ω; ext b
    unfold chiralDirac
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, Pi.neg_apply, map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 4)) = Finset.univ) fun a _ => ?_
    have h := congrFun (LinearMap.congr_fun (hanti_single a) ω) b
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h, mul_neg]
  have hblocks : chiralDirac k = chiralDiracPlus k + chiralDiracMinus k := by
    unfold chiralDiracPlus chiralDiracMinus chiralProjectorPlus chiralProjectorMinus
    apply LinearMap.ext; intro ω; ext b
    have ha := congrFun (LinearMap.congr_fun hanti ω) b
    have hs := congrFun (LinearMap.congr_fun hchir_sq ((chiralDirac k) ω)) b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at ha hs ⊢
    have hanti2 : (chiralDirac k) (chiralityEnd ω) b = -chiralityEnd ((chiralDirac k) ω) b := by
      linarith
    have hanti3 : chiralityEnd ((chiralDirac k) (chiralityEnd ω)) b = -(chiralDirac k) ω b := by
      have h1 := congrFun (LinearMap.congr_fun hanti (chiralityEnd ω)) b
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply] at h1
      have h2' : chiralityEnd (chiralityEnd ω) = ω := by
        ext x; exact congrFun (LinearMap.congr_fun hchir_sq ω) x
      rw [h2'] at h1
      exact h1
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hlap : (chiralDirac k).comp (chiralDirac k) = (∑ a : Fin 4, k a ^ 2) • LinearMap.id := by
    apply LinearMap.ext; intro ω; ext b
    have hsq_single : ∀ a : Fin 4, ∀ η : Ext4R,
        (extWedge a + extContract a) ((extWedge a + extContract a) η) = η := by
      intro a η
      have h := extWedge_extContract_cliff a a η
      simp only [↓reduceIte] at h
      ext x
      have hx := congrFun h x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
      linarith
    unfold chiralDirac
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Fin.sum_univ_four, LinearMap.add_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h01 := congrFun (extWedge_extContract_cliff 0 1 ω) b
    have h02 := congrFun (extWedge_extContract_cliff 0 2 ω) b
    have h03 := congrFun (extWedge_extContract_cliff 0 3 ω) b
    have h12 := congrFun (extWedge_extContract_cliff 1 2 ω) b
    have h13 := congrFun (extWedge_extContract_cliff 1 3 ω) b
    have h23 := congrFun (extWedge_extContract_cliff 2 3 ω) b
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, LinearMap.add_apply,
      map_add, Pi.add_apply, Pi.zero_apply] at h01 h02 h03 h12 h13 h23
    have h00 := congrFun (hsq_single 0 ω) b
    have h11 := congrFun (hsq_single 1 ω) b
    have h22 := congrFun (hsq_single 2 ω) b
    have h33 := congrFun (hsq_single 3 ω) b
    simp only [LinearMap.add_apply, map_add, Pi.add_apply] at h00 h11 h22 h33
    linear_combination (k 0 * k 0) * h00 + (k 1 * k 1) * h11 + (k 2 * k 2) * h22 +
      (k 3 * k 3) * h33 + (k 0 * k 1) * h01 + (k 0 * k 2) * h02 + (k 0 * k 3) * h03 +
      (k 1 * k 2) * h12 + (k 1 * k 3) * h13 + (k 2 * k 3) * h23
  exact ⟨hchir_sq, hproj_sum, hproj_ortho, hanti, hblocks, hlap⟩

end WignerSU4Exterior16AndChiralDiracHodge

section TwistedPlabicTensorNetAndUrbanRenewal

inductive PlabicColor where
  | white
  | black
  deriving DecidableEq

structure Plucker6 (R : Type*) where
  p01 : R
  p02 : R
  p03 : R
  p12 : R
  p13 : R
  p23 : R
  deriving DecidableEq

def pluckerKlein {R : Type*} [CommRing R] (p : Plucker6 R) : R :=
  p.p01 * p.p23 - p.p02 * p.p13 + p.p03 * p.p12

def pluckerFromMat2x4 {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 4) R) : Plucker6 R where
  p01 := W 0 0 * W 1 1 - W 0 1 * W 1 0
  p02 := W 0 0 * W 1 2 - W 0 2 * W 1 0
  p03 := W 0 0 * W 1 3 - W 0 3 * W 1 0
  p12 := W 0 1 * W 1 2 - W 0 2 * W 1 1
  p13 := W 0 1 * W 1 3 - W 0 3 * W 1 1
  p23 := W 0 2 * W 1 3 - W 0 3 * W 1 2

private theorem plucker_exchange_scalar {R : Type*} [CommRing R]
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ : R) :
    (a₀₀ * a₁₂ - a₀₂ * a₁₀) * (a₀₁ * a₁₃ - a₀₃ * a₁₁) =
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) * (a₀₂ * a₁₃ - a₀₃ * a₁₂) +
        (a₀₀ * a₁₃ - a₀₃ * a₁₀) * (a₀₁ * a₁₂ - a₀₂ * a₁₁) ∧
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) * (a₀₂ * a₁₃ - a₀₃ * a₁₂) -
        (a₀₀ * a₁₂ - a₀₂ * a₁₀) * (a₀₁ * a₁₃ - a₀₃ * a₁₁) +
        (a₀₀ * a₁₃ - a₀₃ * a₁₀) * (a₀₁ * a₁₂ - a₀₂ * a₁₁) = 0 := by
  constructor <;> ring

theorem plucker_exchange_relation {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 4) R) :
    let p := pluckerFromMat2x4 W
    p.p02 * p.p13 = p.p01 * p.p23 + p.p03 * p.p12 ∧ pluckerKlein p = 0 :=
  plucker_exchange_scalar (W 0 0) (W 0 1) (W 0 2) (W 0 3) (W 1 0) (W 1 1) (W 1 2) (W 1 3)

def twistedCyclicShift {R : Type*} [CommRing R] (ε : R) (p : Plucker6 R) : Plucker6 R where
  p01 := p.p12
  p02 := p.p13
  p03 := ε * p.p01
  p12 := p.p23
  p13 := ε * p.p02
  p23 := ε * p.p03

def cyclicTwistHalfTurn {R : Type*} [CommRing R] (ε : R) (p : Plucker6 R) : Plucker6 R :=
  twistedCyclicShift ε (twistedCyclicShift ε p)

theorem twisted_plucker_exchange_and_cyclicTwist_involution {R : Type*} [CommRing R]
    {ε : R} (hε : ε ^ 2 = 1) (p : Plucker6 R) :
    pluckerKlein (twistedCyclicShift ε p) = ε * pluckerKlein p ∧
      pluckerKlein (cyclicTwistHalfTurn ε p) = pluckerKlein p ∧
      cyclicTwistHalfTurn ε (cyclicTwistHalfTurn ε p) = p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pluckerKlein twistedCyclicShift
    ring
  · unfold cyclicTwistHalfTurn pluckerKlein twistedCyclicShift
    ring_nf
    rw [hε]
    ring
  · cases p
    unfold cyclicTwistHalfTurn twistedCyclicShift
    have h : ∀ x : R, ε * (ε * x) = x := fun x => by linear_combination x * hε
    simp only [h]

theorem cyclicTwist_fourfold_id {R : Type*} [CommRing R]
    {ε : R} (hε : ε ^ 2 = 1) (p : Plucker6 R) :
    cyclicTwistHalfTurn ε (cyclicTwistHalfTurn ε p) = p := by
  cases p with
  | mk p01 p02 p03 p12 p13 p23 =>
      unfold cyclicTwistHalfTurn twistedCyclicShift
      have h : ∀ x : R, ε * (ε * x) = x := fun x => by linear_combination x * hε
      simp only [h]

def clusterMutate (p : Plucker6 ℝ) : Plucker6 ℝ :=
  { p with p02 := (p.p01 * p.p23 + p.p03 * p.p12) / p.p02 }

theorem clusterMutate_properties {p : Plucker6 ℝ}
    (hp01 : 0 < p.p01) (hp02 : 0 < p.p02) (hp03 : 0 < p.p03)
    (hp12 : 0 < p.p12) (hp23 : 0 < p.p23) :
    0 < (clusterMutate p).p02 ∧
      clusterMutate (clusterMutate p) = p ∧
      pluckerKlein { p with p13 := (clusterMutate p).p02 } = 0 := by
  have hnum : 0 < p.p01 * p.p23 + p.p03 * p.p12 := by positivity
  have hmut_pos : 0 < (clusterMutate p).p02 := div_pos hnum hp02
  refine ⟨hmut_pos, ?_, ?_⟩
  · cases p
    unfold clusterMutate
    congr 1
    dsimp at hp02 hnum ⊢
    field_simp [hp02.ne', hnum.ne']
  · unfold pluckerKlein clusterMutate
    dsimp
    field_simp [hp02.ne']
    ring

structure PlabicSquareFace where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ

def PlabicSquareFace.AllPos (F : PlabicSquareFace) : Prop :=
  0 < F.x0 ∧ 0 < F.x1 ∧ 0 < F.x2 ∧ 0 < F.x3 ∧ 0 < F.x4

def PlabicSquareFace.monodromyProd (F : PlabicSquareFace) : ℝ :=
  F.x0 * F.x1 * F.x2 * F.x3 * F.x4

def faceSquareMoveFwd (F : PlabicSquareFace) : PlabicSquareFace where
  x0 := F.x0⁻¹
  x1 := F.x1 * (1 + F.x0)
  x2 := F.x2 * (1 + F.x0⁻¹)⁻¹
  x3 := F.x3 * (1 + F.x0)
  x4 := F.x4 * (1 + F.x0⁻¹)⁻¹

def faceSquareMoveRev (F : PlabicSquareFace) : PlabicSquareFace where
  x0 := F.x0⁻¹
  x1 := F.x1 * (1 + F.x0⁻¹)⁻¹
  x2 := F.x2 * (1 + F.x0)
  x3 := F.x3 * (1 + F.x0⁻¹)⁻¹
  x4 := F.x4 * (1 + F.x0)

theorem faceSquareMove_urban_renewal {F : PlabicSquareFace} (hF : F.AllPos) :
    (faceSquareMoveFwd F).AllPos ∧
      faceSquareMoveRev (faceSquareMoveFwd F) = F ∧
      faceSquareMoveFwd (faceSquareMoveRev F) = F ∧
      (faceSquareMoveFwd F).monodromyProd = F.monodromyProd := by
  rcases hF with ⟨hx0, hx1, hx2, hx3, hx4⟩
  have h1x0 : 0 < 1 + F.x0 := by linarith
  have h1inv : 0 < 1 + F.x0⁻¹ := by positivity
  have hall : (faceSquareMoveFwd F).AllPos := by
    unfold PlabicSquareFace.AllPos faceSquareMoveFwd
    exact ⟨inv_pos.mpr hx0, mul_pos hx1 h1x0, mul_pos hx2 (inv_pos.mpr h1inv),
      mul_pos hx3 h1x0, mul_pos hx4 (inv_pos.mpr h1inv)⟩
  have hrev_fwd : faceSquareMoveRev (faceSquareMoveFwd F) = F := by
    cases F
    unfold faceSquareMoveRev faceSquareMoveFwd
    dsimp at hx0 h1x0 h1inv ⊢
    congr 1
    · exact inv_inv _
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne']
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne']
  have hfwd_rev : faceSquareMoveFwd (faceSquareMoveRev F) = F := by
    cases F
    unfold faceSquareMoveFwd faceSquareMoveRev
    dsimp at hx0 h1x0 h1inv ⊢
    congr 1
    · exact inv_inv _
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne']
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne']
    · rw [inv_inv]; field_simp [h1x0.ne']
  have hmon : (faceSquareMoveFwd F).monodromyProd = F.monodromyProd := by
    unfold PlabicSquareFace.monodromyProd faceSquareMoveFwd
    dsimp
    field_simp [hx0.ne', h1x0.ne', h1inv.ne']
    ring
  exact ⟨hall, hrev_fwd, hfwd_rev, hmon⟩

end TwistedPlabicTensorNetAndUrbanRenewal

section GlideKleinCrosscapAndFiveGradedSuperPoincare

def rightMoverKreinFlip {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (p.1, -p.2)

def glideReflect {d : ℕ} (δL δR : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (p.1 + δL, -p.2 + δR)

def narainSplitNorm {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (∑ i : Fin d, p.1 i ^ 2) - (∑ i : Fin d, p.2 i ^ 2)

theorem glideReflect_kleinBottle_and_narain_invariance {d : ℕ}
    (δL δR : Fin d → ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    narainSplitNorm (rightMoverKreinFlip p) = narainSplitNorm p ∧
      glideReflect δL δR (glideReflect δL δR p) = (p.1 + ((2 : ℝ) • δL), p.2) := by
  refine ⟨?_, ?_⟩
  · unfold narainSplitNorm rightMoverKreinFlip
    simp
  · unfold glideReflect
    ext i
    · simp [two_smul, add_assoc]
    · simp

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
    · simp only [tripotentFiveGrade]
      simp only [← Matrix.mul_assoc]
      rw [hJPm.1]
      simp only [Matrix.mul_assoc]
      rw [hJPp.2]
      ext i j; simp; try ring
    · simp only [tripotentFiveGrade, Matrix.mul_add, Matrix.add_mul]
      simp only [← Matrix.mul_assoc]
      rw [hJP0.1, hJPm.1]
      simp only [Matrix.mul_assoc]
      rw [hJPp.2, hJP0.2]
      ext i j; simp; try ring
    · simp only [tripotentFiveGrade, Matrix.mul_add, Matrix.add_mul]
      simp only [← Matrix.mul_assoc]
      rw [hJPp.1, hJP0.1, hJPm.1]
      simp only [Matrix.mul_assoc]
      rw [hJPp.2, hJP0.2, hJPm.2]
      ext i j; simp; try ring
    · simp only [tripotentFiveGrade, Matrix.mul_add, Matrix.add_mul]
      simp only [← Matrix.mul_assoc]
      rw [hJPp.1, hJP0.1]
      simp only [Matrix.mul_assoc]
      rw [hJP0.2, hJPm.2]
      ext i j; simp; try ring
    · simp only [tripotentFiveGrade]
      simp only [← Matrix.mul_assoc]
      rw [hJPp.1]
      simp only [Matrix.mul_assoc]
      rw [hJPm.2]
      ext i j; simp; try ring

def superPoincareMomentum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (Q * Qᴴ + Qᴴ * Q)

def vecNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (ψ i)

theorem superPoincare_lightcone_positivity {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    let P := superPoincareMomentum Q
    Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • P ∧
      Pᴴ = P ∧
      (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = vecNormSq (Qᴴ *ᵥ ψ) + vecNormSq (Q *ᵥ ψ) ∧
      0 ≤ (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re ∧
      ((star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = 0 ↔ Q *ᵥ ψ = 0 ∧ Qᴴ *ᵥ ψ = 0) ∧
      (Q * Q = 0 → (Q + Qᴴ) * (Q + Qᴴ) = (2 : ℂ) • P) := by
  intro P
  have h2P : Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • P := by
    dsimp [P, superPoincareMomentum]
    rw [smul_smul]; norm_num
  have hHerm : Pᴴ = P := by
    dsimp [P, superPoincareMomentum]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, add_comm]
    norm_num
  have hdot_norm : ∀ u : Fin n → ℂ, (star u ⬝ᵥ u).re = vecNormSq u := fun u => by
    unfold vecNormSq
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hexp : (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re =
      vecNormSq (Qᴴ *ᵥ ψ) + vecNormSq (Q *ᵥ ψ) := by
    have hQstar : star ψ ᵥ* Q = star (Qᴴ *ᵥ ψ) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hterm1 : star ψ ⬝ᵥ ((Q * Qᴴ) *ᵥ ψ) = star (Qᴴ *ᵥ ψ) ⬝ᵥ (Qᴴ *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star ψ) Q (Qᴴ *ᵥ ψ), hQstar]
    have hterm2 : star ψ ⬝ᵥ ((Qᴴ * Q) *ᵥ ψ) = star (Q *ᵥ ψ) ⬝ᵥ (Q *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star ψ) Qᴴ (Q *ᵥ ψ),
        ← Matrix.star_mulVec]
    rw [← h2P, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hterm1, hterm2,
      hdot_norm, hdot_norm]
  have hnn1 : 0 ≤ vecNormSq (Qᴴ *ᵥ ψ) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hnn2 : 0 ≤ vecNormSq (Q *ᵥ ψ) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hbps : (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = 0 ↔ Q *ᵥ ψ = 0 ∧ Qᴴ *ᵥ ψ = 0 := by
    rw [hexp]
    constructor
    · intro h0
      have h1 : vecNormSq (Q *ᵥ ψ) = 0 := by linarith
      have h2 : vecNormSq (Qᴴ *ᵥ ψ) = 0 := by linarith
      refine ⟨?_, ?_⟩
      · ext i
        have hi : Complex.normSq ((Q *ᵥ ψ) i) ≤ vecNormSq (Q *ᵥ ψ) :=
          Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp (le_antisymm (h1 ▸ hi) (Complex.normSq_nonneg _))
      · ext i
        have hi : Complex.normSq ((Qᴴ *ᵥ ψ) i) ≤ vecNormSq (Qᴴ *ᵥ ψ) :=
          Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp (le_antisymm (h2 ▸ hi) (Complex.normSq_nonneg _))
    · rintro ⟨hq1, hq2⟩
      simp [vecNormSq, hq1, hq2]
  have hnilp : Q * Q = 0 → (Q + Qᴴ) * (Q + Qᴴ) = (2 : ℂ) • P := by
    intro hQ2
    have hQH2 : Qᴴ * Qᴴ = 0 := by
      rw [← Matrix.conjTranspose_mul, hQ2, Matrix.conjTranspose_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQ2, hQH2, zero_add, add_zero, h2P]
  exact ⟨h2P, hHerm, hexp, by linarith, hbps, hnilp⟩

end GlideKleinCrosscapAndFiveGradedSuperPoincare

end InfoGeometry.Topology.ChiralDiracHodgePlabicBridge
