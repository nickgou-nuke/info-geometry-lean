/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace ChiralDiracHodgePlabicBridge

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
  have hbound : maskGrade b ≤ 4 := by
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hne : maskGrade (maskComp b) ≠ k := by
    intro heq
    apply hb
    have hk4 : k ≤ 4 := hk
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
    convert hodgeStar4_sq_on_grade hp_grade using 1 <;> norm_num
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
      hodgeInversions, p, bivectorEmbed, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    simp [pPlus, pMinus, bivectorSelfDual, bivectorAntiSelfDual, p, hodgeStar4,
      maskComp, hodgeSign, hodgeInversions, bivectorEmbed] <;> ring
  have hklein : extInner p (hodgeStar4 p) = 2 * kleinQReal p01 p02 p03 p12 p13 p23 := by
    unfold extInner kleinQReal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hodgeStar4, LinearMap.coe_mk,
      AddHom.coe_mk, maskComp, hodgeSign, hodgeInversions, p, bivectorEmbed]
    simp [p, hodgeStar4, maskComp, hodgeSign, hodgeInversions, bivectorEmbed] <;> ring
  have hdiff : extInner pPlus pPlus - extInner pMinus pMinus =
      2 * kleinQReal p01 p02 p03 p12 p13 p23 := by
    unfold extInner kleinQReal
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pPlus, pMinus, bivectorSelfDual,
      bivectorAntiSelfDual, hodgeStar4, LinearMap.coe_mk, AddHom.coe_mk, maskComp, hodgeSign,
      hodgeInversions, p, bivectorEmbed, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    simp [pPlus, pMinus, bivectorSelfDual, bivectorAntiSelfDual, p, hodgeStar4,
      maskComp, hodgeSign, hodgeInversions, bivectorEmbed] <;> ring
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

private theorem dirac_cliff_0 (c : Fin 4) (η : Ext4R) :
    (extWedge 0 + extContract 0) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 0 + extContract 0) η) =
    (if (0 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  fin_cases c <;>
    (ext ⟨b0, b1, b2, b3⟩
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
       simp [extWedge, extContract] <;> try ring)

private theorem dirac_cliff_1 (c : Fin 4) (η : Ext4R) :
    (extWedge 1 + extContract 1) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 1 + extContract 1) η) =
    (if (1 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  fin_cases c <;>
    (ext ⟨b0, b1, b2, b3⟩
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
       simp [extWedge, extContract] <;> try ring)

private theorem dirac_cliff_2 (c : Fin 4) (η : Ext4R) :
    (extWedge 2 + extContract 2) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 2 + extContract 2) η) =
    (if (2 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  fin_cases c <;>
    (ext ⟨b0, b1, b2, b3⟩
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
       simp [extWedge, extContract] <;> try ring)

private theorem dirac_cliff_3 (c : Fin 4) (η : Ext4R) :
    (extWedge 3 + extContract 3) ((extWedge c + extContract c) η) +
      (extWedge c + extContract c) ((extWedge 3 + extContract 3) η) =
    (if (3 : Fin 4) = c then (2 : ℝ) else 0) • η := by
  fin_cases c <;>
    (ext ⟨b0, b1, b2, b3⟩
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
       simp [extWedge, extContract] <;> try ring)

private theorem chirality_anti_single (a : Fin 4) :
    chiralityEnd.comp (extWedge a + extContract a) =
      -(extWedge a + extContract a).comp chiralityEnd := by
  ext ω ⟨b0, b1, b2, b3⟩
  fin_cases a <;>
    (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [chiralityEnd, extWedge, extContract] <;> ring)

theorem chiralDirac_splitting_and_laplacian (k : Fin 4 → ℝ) :
    chiralityEnd.comp chiralityEnd = LinearMap.id ∧
      chiralProjectorPlus + chiralProjectorMinus = LinearMap.id ∧
      chiralProjectorPlus.comp chiralProjectorMinus = 0 ∧
      chiralityEnd.comp (chiralDirac k) = -(chiralDirac k).comp chiralityEnd ∧
      chiralDirac k = chiralDiracPlus k + chiralDiracMinus k ∧
      (chiralDirac k).comp (chiralDirac k) = (∑ a : Fin 4, k a ^ 2) • LinearMap.id := by
  have hchir_sq : chiralityEnd.comp chiralityEnd = LinearMap.id := by
    ext ω ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [chiralityEnd]
  have hproj_sum : chiralProjectorPlus + chiralProjectorMinus = LinearMap.id := by
    ext ω b
    simp [chiralProjectorPlus, chiralProjectorMinus]
    ring
  have hproj_ortho : chiralProjectorPlus.comp chiralProjectorMinus = 0 := by
    ext ω ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [chiralProjectorPlus, chiralProjectorMinus, chiralityEnd]
  have hanti_single : ∀ a : Fin 4,
      chiralityEnd.comp (extWedge a + extContract a) =
        -(extWedge a + extContract a).comp chiralityEnd :=
    chirality_anti_single
  have hanti : chiralityEnd.comp (chiralDirac k) = -(chiralDirac k).comp chiralityEnd := by
    unfold chiralDirac
    apply LinearMap.ext
    intro ω
    funext b
    have h (a : Fin 4) := congrFun (LinearMap.congr_fun (hanti_single a) ω) b
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [h a]
    ring
  have hblocks : chiralDirac k = chiralDiracPlus k + chiralDiracMinus k := by
    unfold chiralDiracPlus chiralDiracMinus chiralProjectorPlus chiralProjectorMinus
    apply LinearMap.ext
    intro ω
    funext b
    have ha := congrFun (LinearMap.congr_fun hanti ω) b
    have hs := congrFun (LinearMap.congr_fun hchir_sq ((chiralDirac k) ω)) b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at ha hs ⊢
    have hchir_lin : chiralityEnd (chiralityEnd ((chiralDirac k) ω)) b = (chiralDirac k) ω b := hs
    have hanti2 : (chiralDirac k) (chiralityEnd ω) b = -chiralityEnd ((chiralDirac k) ω) b := by
      linarith
    have hanti3 : chiralityEnd ((chiralDirac k) (chiralityEnd ω)) b = -(chiralDirac k) ω b := by
      have h1 := congrFun (LinearMap.congr_fun hanti (chiralityEnd ω)) b
      have h2 := congrFun (LinearMap.congr_fun hchir_sq ω) b
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply,
        Pi.neg_apply] at h1 h2
      have h2' : chiralityEnd (chiralityEnd ω) = ω := by
        ext x; exact congrFun (LinearMap.congr_fun hchir_sq ω) x
      rw [h2'] at h1
      exact h1
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hlap : (chiralDirac k).comp (chiralDirac k) = (∑ a : Fin 4, k a ^ 2) • LinearMap.id := by
    apply LinearMap.ext
    intro ω
    funext b
    have hcliff : ∀ a c : Fin 4, ∀ η : Ext4R,
        (extWedge a + extContract a) ((extWedge c + extContract c) η) +
          (extWedge c + extContract c) ((extWedge a + extContract a) η) =
        (if a = c then (2 : ℝ) else 0) • η := by
      intro a c η
      fin_cases a
      · exact dirac_cliff_0 c η
      · exact dirac_cliff_1 c η
      · exact dirac_cliff_2 c η
      · exact dirac_cliff_3 c η
    have hsq_single : ∀ a : Fin 4, ∀ η : Ext4R,
        (extWedge a + extContract a) ((extWedge a + extContract a) η) = η := by
      intro a η
      have h := hcliff a a η
      simp only [↓reduceIte] at h
      ext x
      have hx := congrFun h x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
      linarith
    unfold chiralDirac
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sum, map_smul, Fin.sum_univ_four]
    have h01 := congrFun (hcliff 0 1 ω) b
    have h02 := congrFun (hcliff 0 2 ω) b
    have h03 := congrFun (hcliff 0 3 ω) b
    have h12 := congrFun (hcliff 1 2 ω) b
    have h13 := congrFun (hcliff 1 3 ω) b
    have h23 := congrFun (hcliff 2 3 ω) b
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul, Pi.add_apply,
      Pi.zero_apply] at h01 h02 h03 h12 h13 h23
    have h00 := congrFun (hsq_single 0 ω) b
    have h11 := congrFun (hsq_single 1 ω) b
    have h22 := congrFun (hsq_single 2 ω) b
    have h33 := congrFun (hsq_single 3 ω) b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h01 h02 h03 h12 h13 h23 h00 h11 h22 h33 ⊢
    linear_combination (k 0 ^ 2) * h00 + (k 1 ^ 2) * h11 +
      (k 2 ^ 2) * h22 + (k 3 ^ 2) * h33 +
      (k 0 * k 1) * h01 + (k 0 * k 2) * h02 + (k 0 * k 3) * h03 +
      (k 1 * k 2) * h12 + (k 1 * k 3) * h13 + (k 2 * k 3) * h23

  exact ⟨hchir_sq, hproj_sum, hproj_ortho, hanti, hblocks, hlap⟩

end WignerSU4Exterior16AndChiralDiracHodge

end ChiralDiracHodgePlabicBridge
