/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KleinFourPinCohomology
import InfoGeometry.Canonical.KleinPinMultiplierComparison

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KleinFourBottlePinPullback

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Physics.KleinFourPinCohomology

/-- The abelianization quotient homomorphism `π : 𝒦 → V₄` sending `a ↦ p`, `b ↦ t`. -/
def piV4 (g : KleinGroup) : V4 := (alpha g, beta g)

@[simp] theorem piV4_one : piV4 1 = 0 := by
  simp [piV4]

@[simp] theorem piV4_mul (g h : KleinGroup) : piV4 (g * h) = piV4 g + piV4 h := by
  simp [piV4]

@[simp] theorem piV4_a : piV4 a = pV4 := by
  exact Prod.ext alpha_a beta_a

@[simp] theorem piV4_b : piV4 b = tV4 := by
  exact Prod.ext alpha_b beta_b

@[simp] theorem piV4_b_inv : piV4 b⁻¹ = tV4 := by
  have h : piV4 (b * b⁻¹) = 0 := by rw [mul_inv_cancel, piV4_one]
  rw [piV4_mul, piV4_b] at h
  have : tV4 + tV4 = 0 := by decide
  ext
  · have h1 := congrArg Prod.fst h
    simp [tV4] at h1
    exact h1
  · have h2 := congrArg Prod.snd h
    change (1 : ZMod 2) + (piV4 b⁻¹).2 = 0 at h2
    change (piV4 b⁻¹).2 = 1
    revert h2
    have haux : ∀ y : ZMod 2, 1 + y = 0 → y = 1 := by decide
    exact haux _

/-- Pull back a `V₄` binary 2-cocycle along `π : 𝒦 → V₄`. -/
def pullback (u : V4Multiplier) : Multiplier where
  c g h := u.c (piV4 g) (piV4 h)
  left_one g := by rw [piV4_one, u.left_zero]
  right_one g := by rw [piV4_one, u.right_zero]
  law g h k := by
    simp only [piV4_mul]
    exact u.law (piV4 g) (piV4 h) (piV4 k)

/-- **Pin multiplier comparison theorem:** pulling back a `V₄` multiplier `(α, β, γ)`
to the Klein bottle group `𝒦` produces the exact binary defect `π*(α, β, γ) = β + γ`.
The sign `α` disappears because `𝒦` imposes no order-two relation on `a`. -/
theorem defect_pullback_eq_beta_add_gamma (u : V4Multiplier) :
    defect (pullback u) = invBeta u + invGamma u := by
  change u.c (piV4 a) (piV4 b) + u.c (piV4 b) (piV4 b⁻¹) - u.c (piV4 b⁻¹) (piV4 a) =
    invBeta u + invGamma u
  rw [piV4_a, piV4_b, piV4_b_inv]
  change u.c pV4 tV4 + u.c tV4 tV4 - u.c tV4 pV4 = u.c tV4 tV4 + (u.c pV4 tV4 + u.c tV4 pV4)
  have hsub : ∀ x : ZMod 2, -x = x := by decide
  rw [sub_eq_add_neg, hsub]
  ring

theorem defect_pullback_canonical (α β γ : ZMod 2) :
    defect (pullback (canonicalV4 α β γ)) = β + γ := by
  rw [defect_pullback_eq_beta_add_gamma,
      show invBeta (canonicalV4 α β γ) = β from congrArg (fun x => x.2.1) (invariants_canonicalV4 α β γ),
      show invGamma (canonicalV4 α β γ) = γ from congrArg (fun x => x.2.2) (invariants_canonicalV4 α β γ)]

/-- **Berezinian anomaly cancellation under pullback:** depends only on `β + γ`, never on `α`. -/
theorem berezinian_pullback_anomaly_cancel (parity α β γ : ZMod 2) :
    parity * defect (pullback (canonicalV4 α β γ)) = parity * (β + γ) := by
  rw [defect_pullback_canonical]

theorem berezinian_pullback_independent_of_alpha (parity α₁ α₂ β γ : ZMod 2) :
    parity * defect (pullback (canonicalV4 α₁ β γ)) =
    parity * defect (pullback (canonicalV4 α₂ β γ)) := by
  rw [berezinian_pullback_anomaly_cancel, berezinian_pullback_anomaly_cancel]

end InfoGeometry.Physics.KleinFourBottlePinPullback
