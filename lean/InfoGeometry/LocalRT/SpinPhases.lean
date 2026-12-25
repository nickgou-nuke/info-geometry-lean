/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LocalRT.BordismLabels
import InfoGeometry.LocalRT.FramedPhases
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Spin-phase descent
An explicit choice of extension of the primitive framed phase to the
middle spin label group of B.14. This models the descent criterion in B.16.
-/
namespace InfoGeometry.LocalRT

noncomputable def spinRoot : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 48)

theorem spinRoot_primitive : IsPrimitiveRoot spinRoot 48 :=
  Complex.isPrimitiveRoot_exp 48 (by decide)

noncomputable def spinValue (x : ZMod 48) : ℂ := spinRoot ^ x.val

theorem spinValue_injective : Function.Injective spinValue := by
  intro x y h
  apply ZMod.val_injective
  exact spinRoot_primitive.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h

theorem spinValue_add (x y : ZMod 48) :
    spinValue (x + y) = spinValue x * spinValue y := by
  simp only [spinValue, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ spinRoot_primitive.pow_eq_one).symm

@[simp] theorem spinValue_zero : spinValue 0 = 1 := by
  simp [spinValue]

theorem spinRoot_sq : spinRoot ^ 2 = phaseRoot := by
  unfold spinRoot phaseRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem double24_val (x : ZMod 24) : (double24 x).val = 2 * x.val := by
  revert x
  decide

theorem spinValue_double24 (x : ZMod 24) : spinValue (double24 x) = phaseValue x := by
  simp only [spinValue, phaseValue, double24_val, pow_mul, spinRoot_sq]

theorem double24_mul_reduction (k : ZMod 48) (x : ZMod 24) :
    k * double24 x = double24 ((reduction (by decide : 24 ∣ 48) k) * x) := by
  revert k x
  decide

noncomputable def spinPhase (k : ZMod 48) (p : ZMod 48 × ZMod 2) : ℂ :=
  spinValue (spinCoefficient k p)

theorem spinPhase_restrict_framed (k : ZMod 48) (x : ZMod 24) :
    spinPhase k (framedToSpin x) = framedPhase (reduction (by decide : 24 ∣ 48) k) x := by
  change spinValue (k * double24 x) = phaseValue _
  rw [double24_mul_reduction, spinValue_double24]

theorem spinPhase_factors_iff (k : ZMod 48) :
    (∃ f : ZMod 6 → ℂ, ∀ p : ZMod 48 × ZMod 2,
      f (spinToOriented p) = spinPhase k p) ↔
      ∃ j : ZMod 48, k = 16 * j := by
  rw [← spinCoefficient_descends_iff]
  constructor
  · rintro ⟨f, hf⟩
    apply (additive_descent_iff _ spinToOriented_surjective _).2
    intro p hp
    have hp' : spinToOriented p = 0 := hp
    have he : spinPhase k p = spinPhase k 0 := by
      rw [← hf p, ← hf 0, hp', map_zero]
    have hz := spinValue_injective he
    simpa [spinPhase, spinCoefficient] using hz
  · rintro ⟨d, hd⟩
    refine ⟨fun z => spinValue (d z), ?_⟩
    intro p
    exact congrArg spinValue (DFunLike.congr_fun hd p)

end InfoGeometry.LocalRT
