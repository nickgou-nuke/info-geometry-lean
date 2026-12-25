/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LocalRT.CyclicDescent
import InfoGeometry.Canonical.C12CyclotomicPhase
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Framed phases and oriented descent
The cyclic character test models the framed Z/24 to oriented Z/6
quotient used in Proposition B.16. The bordism identification itself is
not constructed here.
-/
namespace InfoGeometry.LocalRT

noncomputable def phaseRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24)

theorem phaseRoot_primitive : IsPrimitiveRoot phaseRoot 24 := by
  exact Complex.isPrimitiveRoot_exp 24 (by decide)

noncomputable def phaseValue (x : ZMod 24) : ℂ := phaseRoot ^ x.val

theorem phaseValue_injective : Function.Injective phaseValue := by
  intro x y h
  apply ZMod.val_injective
  exact phaseRoot_primitive.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h

theorem phaseValue_add (x y : ZMod 24) :
    phaseValue (x + y) = phaseValue x * phaseValue y := by
  simp only [phaseValue, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ phaseRoot_primitive.pow_eq_one).symm

@[simp] theorem phaseValue_zero : phaseValue 0 = 1 := by
  simp [phaseValue]

noncomputable def framedPhase (k x : ZMod 24) : ℂ := phaseValue (k * x)

theorem framedPhase_factors_iff (k : ZMod 24) :
    (∃ f : ZMod 6 → ℂ, ∀ x : ZMod 24,
      f (reduction (by decide : 6 ∣ 24) x) = framedPhase k x) ↔
      ∃ j : ZMod 24, k = 4 * j := by
  have hc : ∀ a : ZMod 24, a * 6 = 0 ↔ ∃ j : ZMod 24, a = 4 * j := by decide
  rw [← hc]
  constructor
  · rintro ⟨f, hf⟩
    have h6 : reduction (by decide : 6 ∣ 24) (6 : ZMod 24) = 0 := by decide
    have h0 := hf 0
    have h := hf 6
    rw [h6] at h
    have he : framedPhase k 6 = framedPhase k 0 := by
      rw [← h, ← h0]
      rfl
    have hz := phaseValue_injective he
    simpa [framedPhase] using hz
  · intro hk
    let χ : ZMod 24 →+ ZMod 24 := AddMonoidHom.mulLeft k
    have hχ : χ (6 : ZMod 24) = 0 := hk
    obtain ⟨d, hd⟩ := (character_descends_iff (by decide : 6 ∣ 24) χ).2 hχ
    refine ⟨fun y => phaseValue (d y), ?_⟩
    intro x
    have hx := DFunLike.congr_fun hd x
    exact congrArg phaseValue hx

/-- The quotient to six modes agrees with the existing twelve-mode owner. -/
theorem sixMode_compatibility (x : ZMod 24) :
    reduction (by decide : 6 ∣ 24) x =
      InfoGeometry.Canonical.C12CyclotomicPhase.toSixMode
        (reduction (by decide : 12 ∣ 24) x) := by
  change (ZMod.castHom (by decide : 6 ∣ 24) (ZMod 6)) x =
    (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6))
      ((ZMod.castHom (by decide : 12 ∣ 24) (ZMod 12)) x)
  exact (RingHom.congr_fun (ZMod.castHom_comp (by decide : 6 ∣ 12)
    (by decide : 12 ∣ 24)) x).symm

end InfoGeometry.LocalRT
