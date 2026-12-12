/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LorentzianLeechII125
import InfoGeometry.Geometry.SiegelSplitCliffordBridge
import Mathlib.Tactic

/-!
# Eichler–Siegel Group Action, `II_{1,1}` Swap Involution, and `Cl(1,1)` Null Transport

Extends `LorentzianLeechII125` and `SiegelSplitCliffordBridge` with the explicit
group action and bilinear-form isometry laws of Eichler–Siegel translations on `II_{1,25}`,
together with the `Cl(1,1)` null raising/lowering action on the `II_{1,1}` hyperbolic summand:

1. `eichlerShift_zero`, `eichlerShift_add`, `eichlerPerm`: proves `Λ₂₄ ∋ λ ↦ eichlerShift λ`
   is an additive group action by permutations of `II125`.
2. `eichlerShift_add_vec` & `lorentzInner_eichlerShift`: linear isometry preserving the full
   Lorentzian bilinear form `lorentzInner`.
3. `weylSwap` & `hyperbolicProj`: hyperbolic-plane swap involution `weylNull ↔ weylDual`
   intertwined directly with `cl11Chirality`, `cl11NullPlus`, `cl11NullMinus`, `cl11ProjPlus`,
   and `cl11ProjMinus`.
-/

namespace InfoGeometry.Combinatorics.LorentzianLeechCl11Dynamics

open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Combinatorics.LorentzianLeechII125
open InfoGeometry.Geometry.SiegelSplitCliffordBridge
open scoped Matrix

set_option autoImplicit false

private theorem leechNormSqDiv16_add {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) :
    innerNumerator (a + b) (a + b) / 16 =
      innerNumerator a a / 16 + innerNumerator a b / 8 + innerNumerator b b / 16 := by
  obtain ⟨ka, hka⟩ := leech_sixteen_dvd_normSq ha
  obtain ⟨kb, hkb⟩ := leech_sixteen_dvd_normSq hb
  obtain ⟨kab, hkab⟩ := leech_eight_dvd_inner ha hb
  have hexp :
      innerNumerator (a + b) (a + b) =
        innerNumerator a a + 2 * innerNumerator a b + innerNumerator b b := by
    rw [innerNumerator_add_left, innerNumerator_comm a (a + b), innerNumerator_add_left,
      innerNumerator_comm b (a + b), innerNumerator_add_left, innerNumerator_comm b a]
    ring
  have ha' : innerNumerator a a = 16 * ka := hka
  have hb' : innerNumerator b b = 16 * kb := hkb
  rw [hexp, ha', hb', hkab]
  have h16 : 16 * ka + 2 * (8 * kab) + 16 * kb = 16 * (ka + kab + kb) := by ring
  have h8 : (8 * kab) / 8 = kab := by
    rw [mul_comm (8 : ℤ) kab, Int.mul_ediv_cancel _ (by decide)]
  have hka_d : (16 * ka) / 16 = ka := by
    rw [mul_comm (16 : ℤ) ka, Int.mul_ediv_cancel _ (by decide)]
  have hkb_d : (16 * kb) / 16 = kb := by
    rw [mul_comm (16 : ℤ) kb, Int.mul_ediv_cancel _ (by decide)]
  rw [h16, mul_comm (16 : ℤ) (ka + kab + kb), Int.mul_ediv_cancel _ (by decide), h8, hka_d, hkb_d]

theorem eichlerShift_zero (x : II125) : eichlerShift 0 x = x := by
  rcases x with ⟨x1, x2, x3⟩
  apply Prod.ext
  · simp [eichlerShift]
  · apply Prod.ext
    · have h0 : innerNumerator x1.1 0 = 0 := by
        rw [innerNumerator_comm, innerNumerator_zero_left]
      have h00 : innerNumerator 0 0 = 0 := innerNumerator_zero_left 0
      simp [eichlerShift, h0, h00]
    · rfl

theorem eichlerShift_add (lam₁ lam₂ : numeratorAddSubgroup) (x : II125) :
    eichlerShift (lam₁ + lam₂) x = eichlerShift lam₁ (eichlerShift lam₂ x) := by
  rcases x with ⟨x1, x2, x3⟩
  apply Prod.ext
  · simp only [eichlerShift]
    rw [smul_add]
    abel
  · apply Prod.ext
    · simp only [eichlerShift]
      change x2 + innerNumerator x1.1 (lam₁.1 + lam₂.1) / 8 +
          x3 * (innerNumerator (lam₁.1 + lam₂.1) (lam₁.1 + lam₂.1) / 16) =
        (x2 + innerNumerator x1.1 lam₂.1 / 8 + x3 * (innerNumerator lam₂.1 lam₂.1 / 16)) +
          innerNumerator (x1.1 + x3 • lam₂.1) lam₁.1 / 8 +
          x3 * (innerNumerator lam₁.1 lam₁.1 / 16)
      have h1 : innerNumerator x1.1 (lam₁.1 + lam₂.1) / 8 =
          innerNumerator x1.1 lam₁.1 / 8 + innerNumerator x1.1 lam₂.1 / 8 := by
        rw [innerNumerator_comm, leechInnerDiv8_add_left lam₁.2 lam₂.2 x1.2,
          innerNumerator_comm lam₁.1 x1.1, innerNumerator_comm lam₂.1 x1.1]
      have h2 : innerNumerator (x1.1 + x3 • lam₂.1) lam₁.1 / 8 =
          innerNumerator x1.1 lam₁.1 / 8 + x3 * (innerNumerator lam₁.1 lam₂.1 / 8) := by
        have hsm : x3 • lam₂.1 ∈ numerator := (x3 • lam₂).2
        rw [leechInnerDiv8_add_left x1.2 hsm lam₁.2, leechInnerDiv8_zsmul_left x3 lam₂.2 lam₁.2,
          innerNumerator_comm lam₂.1 lam₁.1]
      rw [h1, h2, leechNormSqDiv16_add lam₁.2 lam₂.2]
      ring
    · rfl

theorem eichlerShift_add_vec (lam : numeratorAddSubgroup) (x y : II125) :
    eichlerShift lam (x + y) = eichlerShift lam x + eichlerShift lam y := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  apply Prod.ext
  · simp only [eichlerShift, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  · apply Prod.ext
    · simp only [eichlerShift, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]
      rw [leechInnerDiv8_add_left x1.2 y1.2 lam.2]
      ring
    · rfl

private theorem two_mul_lorentzInner (x y : II125) :
    2 * lorentzInner x y = lorentzNormSq (x + y) - lorentzNormSq x - lorentzNormSq y := by
  simp only [lorentzNormSq, lorentzInner_add_left, lorentzInner_add_right, lorentzInner_symm y x]
  ring

theorem lorentzInner_eichlerShift (lam : numeratorAddSubgroup) (x y : II125) :
    lorentzInner (eichlerShift lam x) (eichlerShift lam y) = lorentzInner x y := by
  have h2 := two_mul_lorentzInner (eichlerShift lam x) (eichlerShift lam y)
  have h2' := two_mul_lorentzInner x y
  rw [← eichlerShift_add_vec, lorentzNormSq_eichlerShift, lorentzNormSq_eichlerShift,
    lorentzNormSq_eichlerShift] at h2
  linarith

/-- Eichler–Siegel translation bundled as a permutation of `II125`. -/
def eichlerPerm (lam : numeratorAddSubgroup) : Equiv.Perm II125 where
  toFun := eichlerShift lam
  invFun := eichlerShift (-lam)
  left_inv x := by rw [← eichlerShift_add, neg_add_cancel, eichlerShift_zero]
  right_inv x := by rw [← eichlerShift_add, add_neg_cancel, eichlerShift_zero]

theorem eichlerPerm_add (lam₁ lam₂ : numeratorAddSubgroup) :
    eichlerPerm (lam₁ + lam₂) = (eichlerPerm lam₂).trans (eichlerPerm lam₁) := by
  ext x : 1
  exact eichlerShift_add lam₁ lam₂ x

/-- Hyperbolic-plane swap involution exchanging the two `II_{1,1}` isotropic generators. -/
def weylSwap (x : II125) : II125 :=
  (x.1, x.2.2, x.2.1)

@[simp]
theorem weylSwap_involutive (x : II125) : weylSwap (weylSwap x) = x := by
  rcases x with ⟨x1, x2, x3⟩
  rfl

@[simp]
theorem weylSwap_weylNull : weylSwap weylNull = weylDual :=
  rfl

@[simp]
theorem weylSwap_weylDual : weylSwap weylDual = weylNull :=
  rfl

theorem lorentzInner_weylSwap (x y : II125) :
    lorentzInner (weylSwap x) (weylSwap y) = lorentzInner x y := by
  simp only [lorentzInner, weylSwap]
  ring

theorem lorentzNormSq_weylSwap (x : II125) :
    lorentzNormSq (weylSwap x) = lorentzNormSq x :=
  lorentzInner_weylSwap x x

/-- Real two-component projection of the hyperbolic plane `II_{1,1} ⊂ II_{1,25}`. -/
def hyperbolicProj (x : II125) : Fin 2 → ℝ :=
  ![(x.2.1 : ℝ), (x.2.2 : ℝ)]

theorem cl11Chirality_weylNull :
    cl11Chirality.mulVec (hyperbolicProj weylNull) = hyperbolicProj weylNull := by
  ext i
  fin_cases i <;> simp [cl11Chirality, hyperbolicProj, weylNull, Matrix.mulVec, dotProduct]

theorem cl11Chirality_weylDual :
    cl11Chirality.mulVec (hyperbolicProj weylDual) = -hyperbolicProj weylDual := by
  ext i
  fin_cases i <;> simp [cl11Chirality, hyperbolicProj, weylDual, Matrix.mulVec, dotProduct]

theorem cl11NullPlus_weylDual :
    cl11NullPlus.mulVec (hyperbolicProj weylDual) = hyperbolicProj weylNull := by
  ext i
  fin_cases i <;> simp [cl11NullPlus, hyperbolicProj, weylNull, weylDual, Matrix.mulVec, dotProduct]

theorem cl11NullMinus_weylNull :
    cl11NullMinus.mulVec (hyperbolicProj weylNull) = (2 : ℝ) • hyperbolicProj weylDual := by
  ext i
  fin_cases i <;> simp [cl11NullMinus, hyperbolicProj, weylNull, weylDual, Matrix.mulVec, dotProduct]

theorem cl11ProjPlus_weylNull :
    cl11ProjPlus.mulVec (hyperbolicProj weylNull) = hyperbolicProj weylNull := by
  ext i
  fin_cases i
  · simp [cl11ProjPlus, cl11Chirality, hyperbolicProj, weylNull, Matrix.mulVec, dotProduct]
    norm_num
  · simp [cl11ProjPlus, cl11Chirality, hyperbolicProj, weylNull, Matrix.mulVec, dotProduct]

theorem cl11ProjMinus_weylDual :
    cl11ProjMinus.mulVec (hyperbolicProj weylDual) = hyperbolicProj weylDual := by
  ext i
  fin_cases i
  · simp [cl11ProjMinus, cl11Chirality, hyperbolicProj, weylDual, Matrix.mulVec, dotProduct]
  · simp [cl11ProjMinus, cl11Chirality, hyperbolicProj, weylDual, Matrix.mulVec, dotProduct]
    norm_num

end InfoGeometry.Combinatorics.LorentzianLeechCl11Dynamics
