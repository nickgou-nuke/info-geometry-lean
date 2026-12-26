/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.KleinQuotientDeckInvariants
import InfoGeometry.Canonical.FreedAnomaliesAndQuantumClocks

/-!
# Klein Glide Cohomological Obstruction and Graded Berezinian Cancellation

This module promotes the degree-dependent Klein glide anomaly
`G_m T_y G_m⁻¹ = (-1)^m T_y⁻¹` from an isolated matrix relation to an explicit
normalized group 2-cocycle on the Klein-bottle deck group `Γ_K = ℤ ⋊₋₁ ℤ`
(`KleinDeckGroup`), proves its exact nontriviality classification, identifies it
with the mod-two cup product `α ⌣ β`, compares it to the twisted Chern pullback
cokernel `coker(π*) ≅ ℤ/2ℤ`, and establishes graded Berezinian anomaly
cancellation.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Topology.KleinGlideCohomologicalObstruction

open InfoGeometry.Topology.KleinQuotientDeckInvariants
open InfoGeometry.Canonical.FreedAnomaliesAndQuantumClocks

section KleinNormalFormAndGroup

scoped instance instGroupKleinDeckGroup : Group KleinDeckGroup where
  mul := KleinDeckGroup.mul
  one := KleinDeckGroup.one
  inv := KleinDeckGroup.inv
  mul_assoc := KleinDeckGroup.mul_assoc
  one_mul := KleinDeckGroup.one_mul
  mul_one := KleinDeckGroup.mul_one
  inv_mul_cancel := KleinDeckGroup.mul_left_inv

theorem klein_conjugation_relation :
    KleinDeckGroup.b * KleinDeckGroup.a * KleinDeckGroup.b⁻¹ = KleinDeckGroup.a⁻¹ := by
  change KleinDeckGroup.mul
      (KleinDeckGroup.mul KleinDeckGroup.b KleinDeckGroup.a)
      (KleinDeckGroup.inv KleinDeckGroup.b) = KleinDeckGroup.inv KleinDeckGroup.a
  norm_num [KleinDeckGroup.mul, KleinDeckGroup.inv, KleinDeckGroup.a, KleinDeckGroup.b, signZ]

private theorem signZ_cast_zmod2 (n : ℤ) : ((signZ n : ℤ) : ZMod 2) = 1 := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [signZ, h]

end KleinNormalFormAndGroup

section ArithmeticGlideCocycleAndCentralExtension

/-- Additive mod-two character measuring orientation reversal (`r mod 2`). -/
def orientationChar (g : KleinDeckGroup) : ZMod 2 :=
  (g.n : ZMod 2)

/-- Additive mod-two character measuring transverse translation parity (`s mod 2`). -/
def translationChar (g : KleinDeckGroup) : ZMod 2 :=
  (g.m : ZMod 2)

theorem orientationChar_mul (g h : KleinDeckGroup) :
    orientationChar (g * h) = orientationChar g + orientationChar h := by
  change ((g.n + h.n : ℤ) : ZMod 2) = (g.n : ZMod 2) + (h.n : ZMod 2)
  push_cast
  ring

theorem translationChar_mul (g h : KleinDeckGroup) :
    translationChar (g * h) = translationChar g + translationChar h := by
  change ((g.m + signZ g.n * h.m : ℤ) : ZMod 2) = (g.m : ZMod 2) + (h.m : ZMod 2)
  rw [Int.cast_add, Int.cast_mul, signZ_cast_zmod2, one_mul]

/-- Cup product `(α ⌣ β)(g, h) = α(g) * β(h)` in `ZMod 2`. -/
def cupProduct (α β : KleinDeckGroup → ZMod 2) (g h : KleinDeckGroup) : ZMod 2 :=
  α g * β h

/-- Normalized group 2-cocycle `c_m((r, s), (r', s')) = (-1)^(m * r * s')` valued in
`Multiplicative (ZMod 2)`. -/
def glideCocycle (m : ℤ) : NormTwoCocycle KleinDeckGroup (Multiplicative (ZMod 2)) where
  c g h := Multiplicative.ofAdd ((m : ZMod 2) * orientationChar g * translationChar h)
  norm_left g := by
    change Multiplicative.ofAdd ((m : ZMod 2) * ((0 : ℤ) : ZMod 2) * translationChar g) = 1
    simp
  norm_right g := by
    change Multiplicative.ofAdd ((m : ZMod 2) * orientationChar g * ((0 : ℤ) : ZMod 2)) = 1
    simp
  cocycle g₁ g₂ g₃ := by
    rw [← ofAdd_add, ← ofAdd_add]
    congr 1
    rw [orientationChar_mul, translationChar_mul]
    ring

theorem glideCocycle_eq_cupProduct (m : ℤ) (g h : KleinDeckGroup) :
    Multiplicative.toAdd ((glideCocycle m).c g h) =
      (m : ZMod 2) * cupProduct orientationChar translationChar g h := by
  simp [glideCocycle, cupProduct, mul_assoc]

/-- Centrally extended Klein group `Γ̃_K(m)` defined by `glideCocycle m`. -/
abbrev KleinCentralExt (m : ℤ) :=
  CentralExt KleinDeckGroup (Multiplicative (ZMod 2)) (glideCocycle m)

/-- Lifted glide generator `G_m = (1, b)`. -/
def liftedGlide (m : ℤ) : KleinCentralExt m :=
  ⟨1, KleinDeckGroup.b⟩

/-- Lifted transverse translation generator `T_y = (1, a)`. -/
def liftedTranslation (m : ℤ) : KleinCentralExt m :=
  ⟨1, KleinDeckGroup.a⟩

theorem lifted_klein_relation (m : ℤ) :
    liftedGlide m * liftedTranslation m * (liftedGlide m)⁻¹ =
      ⟨Multiplicative.ofAdd (m : ZMod 2), KleinDeckGroup.a⁻¹⟩ := by
  apply CentralExt.ext
  · change (1 * 1 * (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a) *
        (1⁻¹ * ((glideCocycle m).c KleinDeckGroup.b⁻¹ KleinDeckGroup.b)⁻¹) *
        (glideCocycle m).c (KleinDeckGroup.b * KleinDeckGroup.a) KleinDeckGroup.b⁻¹ =
      Multiplicative.ofAdd (m : ZMod 2)
    have hba : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a =
        Multiplicative.ofAdd (m : ZMod 2) := by
      simp [glideCocycle, orientationChar, translationChar, KleinDeckGroup.b, KleinDeckGroup.a]
    have hbb : (glideCocycle m).c KleinDeckGroup.b⁻¹ KleinDeckGroup.b = 1 := by
      change Multiplicative.ofAdd ((m : ZMod 2) * ((-1 : ℤ) : ZMod 2) * ((0 : ℤ) : ZMod 2)) = 1
      simp
    have hbab : (glideCocycle m).c (KleinDeckGroup.b * KleinDeckGroup.a) KleinDeckGroup.b⁻¹ = 1 := by
      change Multiplicative.ofAdd ((m : ZMod 2) * ((1 : ℤ) : ZMod 2) * ((0 : ℤ) : ZMod 2)) = 1
      simp
    rw [hba, hbb, hbab]
    simp
  · change KleinDeckGroup.b * KleinDeckGroup.a * KleinDeckGroup.b⁻¹ = KleinDeckGroup.a⁻¹
    exact klein_conjugation_relation

end ArithmeticGlideCocycleAndCentralExtension

section CocycleNontrivialityAndSplitting

/-- A normalized 2-cocycle `α : G × G → A` is a coboundary (cohomologically trivial)
if there exists `f : G → A` with `α(x, y) = f(x) * f(y) * f(x * y)⁻¹`. -/
def IsCoboundary (G A : Type*) [Group G] [CommGroup A] (α : NormTwoCocycle G A) : Prop :=
  ∃ f : G → A, ∀ x y : G, α.c x y = f x * f y * (f (x * y))⁻¹

theorem trivialNormTwoCocycle_isCoboundary :
    IsCoboundary PUnit PUnit trivialNormTwoCocycleWitness :=
  ⟨fun _ => (), fun _ _ => rfl⟩

/-- Exact classification of the Klein glide 2-cocycle: `[c_m] = 0 ↔ m ≡ 0 (mod 2)`. -/
theorem glideCocycle_isCoboundary_iff (m : ℤ) :
    IsCoboundary KleinDeckGroup (Multiplicative (ZMod 2)) (glideCocycle m) ↔
      (m : ZMod 2) = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hba : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a =
        f KleinDeckGroup.b * f KleinDeckGroup.a * (f (KleinDeckGroup.b * KleinDeckGroup.a))⁻¹ :=
      hf KleinDeckGroup.b KleinDeckGroup.a
    have hbab : (glideCocycle m).c (KleinDeckGroup.b * KleinDeckGroup.a) KleinDeckGroup.b⁻¹ =
        f (KleinDeckGroup.b * KleinDeckGroup.a) * f KleinDeckGroup.b⁻¹ *
          (f (KleinDeckGroup.b * KleinDeckGroup.a * KleinDeckGroup.b⁻¹))⁻¹ :=
      hf (KleinDeckGroup.b * KleinDeckGroup.a) KleinDeckGroup.b⁻¹
    have hbb : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.b⁻¹ =
        f KleinDeckGroup.b * f KleinDeckGroup.b⁻¹ *
          (f (KleinDeckGroup.b * KleinDeckGroup.b⁻¹))⁻¹ :=
      hf KleinDeckGroup.b KleinDeckGroup.b⁻¹
    have haa : (glideCocycle m).c KleinDeckGroup.a KleinDeckGroup.a⁻¹ =
        f KleinDeckGroup.a * f KleinDeckGroup.a⁻¹ *
          (f (KleinDeckGroup.a * KleinDeckGroup.a⁻¹))⁻¹ :=
      hf KleinDeckGroup.a KleinDeckGroup.a⁻¹
    have h1 : f 1 = 1 := by
      have h11 := hf 1 1
      rw [(glideCocycle m).norm_left 1, one_mul] at h11
      have hmul := congrArg (fun z => z * f 1) h11
      simpa [mul_assoc] using hmul.symm
    have hc_ba : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a =
        Multiplicative.ofAdd (m : ZMod 2) := by
      simp [glideCocycle, orientationChar, translationChar, KleinDeckGroup.b, KleinDeckGroup.a]
    have hc_bab : (glideCocycle m).c (KleinDeckGroup.b * KleinDeckGroup.a) KleinDeckGroup.b⁻¹ = 1 := by
      change Multiplicative.ofAdd ((m : ZMod 2) * ((1 : ℤ) : ZMod 2) * ((0 : ℤ) : ZMod 2)) = 1
      simp
    have hc_bb : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.b⁻¹ = 1 := by
      change Multiplicative.ofAdd ((m : ZMod 2) * ((1 : ℤ) : ZMod 2) * ((0 : ℤ) : ZMod 2)) = 1
      simp
    have hc_aa : (glideCocycle m).c KleinDeckGroup.a KleinDeckGroup.a⁻¹ = 1 := by
      change Multiplicative.ofAdd ((m : ZMod 2) * ((0 : ℤ) : ZMod 2) * ((-1 : ℤ) : ZMod 2)) = 1
      simp
    rw [mul_inv_cancel, h1, inv_one, mul_one] at hbb haa
    rw [hc_bb] at hbb
    rw [hc_aa] at haa
    rw [klein_conjugation_relation] at hbab
    rw [hc_bab] at hbab
    have hinv_a : f KleinDeckGroup.a⁻¹ = (f KleinDeckGroup.a)⁻¹ := by
      have := congrArg (fun z => (f KleinDeckGroup.a)⁻¹ * z) haa
      simpa [mul_assoc] using this.symm
    have hinv_b : f KleinDeckGroup.b⁻¹ = (f KleinDeckGroup.b)⁻¹ := by
      have := congrArg (fun z => (f KleinDeckGroup.b)⁻¹ * z) hbb
      simpa [mul_assoc] using this.symm
    have hzmod2 : ∀ z : Multiplicative (ZMod 2), z * z = 1 := by
      intro z
      change Multiplicative.ofAdd (Multiplicative.toAdd z) *
          Multiplicative.ofAdd (Multiplicative.toAdd z) = 1
      rw [← ofAdd_add]
      have ha2 : ∀ x : ZMod 2, x + x = 0 := by decide
      rw [ha2 (Multiplicative.toAdd z)]
      rfl
    have hcancel : (f KleinDeckGroup.b * f KleinDeckGroup.a * (f (KleinDeckGroup.b * KleinDeckGroup.a))⁻¹) *
        (f (KleinDeckGroup.b * KleinDeckGroup.a) * f KleinDeckGroup.b⁻¹ * (f KleinDeckGroup.a⁻¹)⁻¹) =
        f KleinDeckGroup.a * f KleinDeckGroup.a := by
      rw [hinv_a, hinv_b, inv_inv]
      calc (f KleinDeckGroup.b * f KleinDeckGroup.a * (f (KleinDeckGroup.b * KleinDeckGroup.a))⁻¹) *
            (f (KleinDeckGroup.b * KleinDeckGroup.a) * (f KleinDeckGroup.b)⁻¹ * f KleinDeckGroup.a)
          = (f KleinDeckGroup.b * (f KleinDeckGroup.b)⁻¹) *
              ((f (KleinDeckGroup.b * KleinDeckGroup.a))⁻¹ * f (KleinDeckGroup.b * KleinDeckGroup.a)) *
              (f KleinDeckGroup.a * f KleinDeckGroup.a) := by ac_rfl
        _ = f KleinDeckGroup.a * f KleinDeckGroup.a := by simp
    have hprod : (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a =
        f KleinDeckGroup.a * f KleinDeckGroup.a := by
      calc (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a
          = (glideCocycle m).c KleinDeckGroup.b KleinDeckGroup.a * 1 := (mul_one _).symm
        _ = (f KleinDeckGroup.b * f KleinDeckGroup.a * (f (KleinDeckGroup.b * KleinDeckGroup.a))⁻¹) *
              (f (KleinDeckGroup.b * KleinDeckGroup.a) * f KleinDeckGroup.b⁻¹ * (f KleinDeckGroup.a⁻¹)⁻¹) := by
            rw [hba, ← hbab]
        _ = f KleinDeckGroup.a * f KleinDeckGroup.a := hcancel
    rw [hc_ba, hzmod2 (f KleinDeckGroup.a)] at hprod
    exact ofAdd_eq_one.mp hprod
  · intro hm
    refine ⟨fun _ => 1, fun x y => ?_⟩
    simp [glideCocycle, hm]

end CocycleNontrivialityAndSplitting

section ChernPullbackCokernelAndBerezinianCancellation

/-- The twisted pullback `H²(K; ℤ_ε) → H²(T²; ℤ)` is multiplication by `2`. -/
def twistedPullback (k : ℤ) : ℤ :=
  2 * k

/-- Descent obstruction class `Obs(L_m) = m mod 2 ∈ ℤ/2ℤ`. -/
def descentObstruction (m : ℤ) : ZMod 2 :=
  (m : ZMod 2)

theorem descentObstruction_zero_iff_in_pullback (m : ℤ) :
    descentObstruction m = 0 ↔ m ∈ Set.range twistedPullback := by
  unfold descentObstruction twistedPullback
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- Comparison theorem: `Obs(L_m) = 0 ↔ [c_m] = 0`. -/
theorem descentObstruction_eq_glideCocycle_obstruction (m : ℤ) :
    (m ∈ Set.range twistedPullback) ↔
      IsCoboundary KleinDeckGroup (Multiplicative (ZMod 2)) (glideCocycle m) := by
  rw [← descentObstruction_zero_iff_in_pullback, glideCocycle_isCoboundary_iff]
  rfl

/-- Graded Berezinian cocycle for `(m₀, m₁) : ℤ × ℤ`. -/
def berezinianCocycle (m₀ m₁ : ℤ) : NormTwoCocycle KleinDeckGroup (Multiplicative (ZMod 2)) :=
  glideCocycle (m₀ - m₁)

theorem berezinianCocycle_eq_ratio (m₀ m₁ : ℤ) (g h : KleinDeckGroup) :
    (berezinianCocycle m₀ m₁).c g h =
      (glideCocycle m₀).c g h * ((glideCocycle m₁).c g h)⁻¹ := by
  change Multiplicative.ofAdd (((m₀ - m₁ : ℤ) : ZMod 2) * orientationChar g * translationChar h) =
    Multiplicative.ofAdd ((m₀ : ZMod 2) * orientationChar g * translationChar h) *
      (Multiplicative.ofAdd ((m₁ : ZMod 2) * orientationChar g * translationChar h))⁻¹
  rw [← ofAdd_neg, ← ofAdd_add]
  congr 1
  push_cast
  ring

/-- Graded Berezinian anomaly cancellation: `[c_Ber] = 0 ↔ m₀ ≡ m₁ (mod 2)`. -/
theorem berezinian_anomaly_cancellation (m₀ m₁ : ℤ) :
    IsCoboundary KleinDeckGroup (Multiplicative (ZMod 2)) (berezinianCocycle m₀ m₁) ↔
      (m₀ : ZMod 2) = (m₁ : ZMod 2) := by
  unfold berezinianCocycle
  rw [glideCocycle_isCoboundary_iff, Int.cast_sub, sub_eq_zero]

end ChernPullbackCokernelAndBerezinianCancellation

end InfoGeometry.Topology.KleinGlideCohomologicalObstruction
