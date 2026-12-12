/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.AnharmonicPunctures
import Mathlib.Tactic

/-!
# Anharmonic `M_{0,4}` Moduli Invariance and Cyclic Branched Covers of `ℙ¹ \ {0, 1, ∞}`

Extends `AnharmonicPunctures` with the full `S₃` anharmonic group action on
`M_{0,4} ≃ ℙ¹ \ {0, 1, ∞}`, Klein's `S₃`-invariant `j`-invariant `jInvariant`, and the
`d`-sheeted cyclic branched cover `CyclicCover d a b := { (z, w) // w^d = z^a (z - 1)^b }`
with free and fiber-transitive `μ_d` deck group action.
-/

noncomputable section

namespace InfoGeometry.Geometry.ModuliM04BranchedCover

open InfoGeometry.Geometry.AnharmonicPunctures

set_option autoImplicit false

theorem punctured_sub_one_ne_zero (z : Punctured) : z.1 - 1 ≠ 0 :=
  sub_ne_zero.mpr z.2.2

/-- Order-3 cyclic anharmonic automorphism `z ↦ 1 - z⁻¹` generating `A₃ ⊂ S₃` on `M_{0,4}`. -/
def cycle3 (z : Punctured) : Punctured :=
  exchange (inversion z)

theorem cycle3_val (z : Punctured) : (cycle3 z).1 = 1 - z.1⁻¹ :=
  rfl

theorem cycle3_cube (z : Punctured) : cycle3 (cycle3 (cycle3 z)) = z := by
  apply Subtype.ext
  have hz0 : z.1 ≠ 0 := z.2.1
  have hz1 : z.1 - 1 ≠ 0 := punctured_sub_one_ne_zero z
  change 1 - (1 - (1 - z.1⁻¹)⁻¹)⁻¹ = z.1
  field_simp [hz0, hz1]
  ring

/-- `S₃`-invariant modular `j`-function on `M_{0,4} ≃ ℂ \ {0, 1}`. -/
def jInvariant (z : Punctured) : ℂ :=
  256 * (z.1 ^ 2 - z.1 + 1) ^ 3 / (z.1 ^ 2 * (1 - z.1) ^ 2)

theorem jInvariant_exchange (z : Punctured) :
    jInvariant (exchange z) = jInvariant z := by
  have hz0 : z.1 ≠ 0 := z.2.1
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm z.2.2)
  change 256 * ((1 - z.1) ^ 2 - (1 - z.1) + 1) ^ 3 / ((1 - z.1) ^ 2 * (1 - (1 - z.1)) ^ 2) =
    256 * (z.1 ^ 2 - z.1 + 1) ^ 3 / (z.1 ^ 2 * (1 - z.1) ^ 2)
  field_simp [hz0, h1z]
  ring

theorem jInvariant_inversion (z : Punctured) :
    jInvariant (inversion z) = jInvariant z := by
  have hz0 : z.1 ≠ 0 := z.2.1
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm z.2.2)
  have hinv_sub : 1 - z.1⁻¹ ≠ 0 := by
    intro h
    apply h1z
    have h' : z.1⁻¹ = 1 := sub_eq_zero.mp h |>.symm
    have h'' : z.1 = 1 := inv_eq_one.mp h'
    simp [h'']
  change 256 * ((z.1⁻¹) ^ 2 - z.1⁻¹ + 1) ^ 3 / ((z.1⁻¹) ^ 2 * (1 - z.1⁻¹) ^ 2) =
    256 * (z.1 ^ 2 - z.1 + 1) ^ 3 / (z.1 ^ 2 * (1 - z.1) ^ 2)
  rw [div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hz0)) (pow_ne_zero 2 hinv_sub))
    (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 2 h1z))]
  field_simp [hz0]
  ring

theorem jInvariant_cycle3 (z : Punctured) :
    jInvariant (cycle3 z) = jInvariant z := by
  rw [cycle3, jInvariant_exchange, jInvariant_inversion]

/-- `d`-sheeted cyclic branched cover `w^d = z^a (z - 1)^b` over `ℂ \ {0, 1}`. -/
def CyclicCover (d : ℕ) (a b : ℤ) : Type :=
  { p : Punctured × ℂ // p.2 ^ d = p.1.1 ^ a * (p.1.1 - 1) ^ b }

/-- Covering projection `(z, w) ↦ z` onto `M_{0,4}`. -/
def coverProj {d : ℕ} {a b : ℤ} (p : CyclicCover d a b) : Punctured :=
  p.1.1

theorem coverFiber_ne_zero {d : ℕ} {a b : ℤ} (p : CyclicCover d a b) (hd : 0 < d) :
    p.1.2 ≠ 0 := by
  intro hw
  have hpow : p.1.2 ^ d = 0 := by
    rw [hw]
    exact zero_pow (Nat.ne_of_gt hd)
  have hrhs : p.1.1.1 ^ a * (p.1.1.1 - 1) ^ b ≠ 0 := by
    apply mul_ne_zero
    · exact zpow_ne_zero a p.1.1.2.1
    · exact zpow_ne_zero b (punctured_sub_one_ne_zero p.1.1)
  exact hrhs (p.2.symm.trans hpow)

/-- Deck transformation acting on the fiber coordinate by a `d`-th root of unity `ζ`. -/
def deckAction {d : ℕ} {a b : ℤ} (ζ : ℂ) (hζ : ζ ^ d = 1) (p : CyclicCover d a b) :
    CyclicCover d a b :=
  ⟨(p.1.1, ζ * p.1.2), by
    calc
      (ζ * p.1.2) ^ d = ζ ^ d * p.1.2 ^ d := mul_pow ζ p.1.2 d
      _ = 1 * (p.1.1.1 ^ a * (p.1.1.1 - 1) ^ b) := by rw [hζ, p.2]
      _ = p.1.1.1 ^ a * (p.1.1.1 - 1) ^ b := one_mul _⟩

theorem coverProj_deckAction {d : ℕ} {a b : ℤ} (ζ : ℂ) (hζ : ζ ^ d = 1) (p : CyclicCover d a b) :
    coverProj (deckAction ζ hζ p) = coverProj p :=
  rfl

theorem deckAction_one {d : ℕ} {a b : ℤ} (p : CyclicCover d a b) :
    deckAction 1 (one_pow d) p = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp [deckAction]

theorem deckAction_mul {d : ℕ} {a b : ℤ} (ζ₁ ζ₂ : ℂ) (h₁ : ζ₁ ^ d = 1) (h₂ : ζ₂ ^ d = 1)
    (p : CyclicCover d a b) :
    deckAction ζ₁ h₁ (deckAction ζ₂ h₂ p) =
      deckAction (ζ₁ * ζ₂) (by rw [mul_pow, h₁, h₂, one_mul]) p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp [deckAction, mul_assoc]

theorem deckAction_free_on_fiber {d : ℕ} {a b : ℤ} (hd : 0 < d)
    (μ₁ μ₂ : {ζ : ℂ // ζ ^ d = 1})
    (p : CyclicCover d a b) (heq : deckAction μ₁.1 μ₁.2 p = deckAction μ₂.1 μ₂.2 p) :
    μ₁ = μ₂ := by
  have hw : μ₁.1 * p.1.2 = μ₂.1 * p.1.2 := congrArg (fun q => q.1.2) heq
  exact Subtype.ext (mul_right_cancel₀ (coverFiber_ne_zero p hd) hw)

theorem deckAction_transitive_on_fiber {d : ℕ} {a b : ℤ} (hd : 0 < d)
    (p q : CyclicCover d a b) (hsame : coverProj p = coverProj q) :
    ∃ (ζ : ℂ) (hζ : ζ ^ d = 1), deckAction ζ hζ p = q := by
  have hp0 : p.1.2 ≠ 0 := coverFiber_ne_zero p hd
  let ζ : ℂ := q.1.2 / p.1.2
  have hζ : ζ ^ d = 1 := by
    dsimp [ζ]
    rw [div_pow, p.2, q.2, show p.1.1 = coverProj p from rfl, show q.1.1 = coverProj q from rfl, hsame]
    refine div_self ?_
    exact mul_ne_zero (zpow_ne_zero a q.1.1.2.1) (zpow_ne_zero b (punctured_sub_one_ne_zero q.1.1))
  refine ⟨ζ, hζ, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hsame
  · dsimp [deckAction, ζ]
    exact div_mul_cancel₀ q.1.2 hp0

end InfoGeometry.Geometry.ModuliM04BranchedCover
