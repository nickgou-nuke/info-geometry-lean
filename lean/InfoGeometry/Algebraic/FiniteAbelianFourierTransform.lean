/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import InfoGeometry.Algebraic.SouriauCharacterPeirceCentralizer

/-!
# Finite Abelian Group Fourier Analysis via Native `AddChar G ℂ`

Upgrades finite weighted sums (`SouriauCharacterPeirceCentralizer.characterTransform`) to full
Pontryagin–Fourier harmonic analysis over any finite abelian group `G` using Mathlib's native
character group `AddChar G ℂ`:

1. **Definitions & `characterTransform` bridge:**
   `fourierTransform f ψ = ∑ g, f g * star (ψ g) = characterTransform (fun g => star (ψ g)) f`,
   inverse transform `invFourierTransform`, additive convolution `addConvolution`, and
   `l2Inner f h = ∑ g, star (f g) * h g`.
2. **Direct & dual character orthogonality:**
   `char_orthogonality` (`∑ g, star (ψ₁ g) * ψ₂ g = δ_{ψ₁,ψ₂} |G|`) via `AddChar.sum_eq_ite`,
   and `dual_orthogonality` (`∑ ψ, star (ψ g) * ψ h = δ_{g,h} |G|`) via `AddChar.sum_apply_eq_ite`
   from Pontryagin duality.
3. **Exact Fourier inversion & linear equivalence:**
   `fourier_inversion`, `fourier_dual_inversion`, and `fourierEquiv : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)`.
4. **Exact Plancherel, Parseval, Convolution & Translation-Modulation laws:**
   `plancherel_inner`, `parseval_norm_sq`, `fourierTransform_addConvolution`, and
   `fourierTransform_translate`.
-/

noncomputable section

namespace InfoGeometry.Algebraic.FiniteAbelianFourier

open InfoGeometry.Algebraic.SouriauPeirce

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier transform of `f : G → ℂ` at a genuine additive character `ψ : AddChar G ℂ`:
`ℱ(f)(ψ) = ∑ g : G, f g * star (ψ g)`. -/
def fourierTransform (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ g : G, f g * star (ψ g)

/-- Inverse Fourier transform recovering a function on `G` from a function on `AddChar G ℂ`. -/
def invFourierTransform (F : AddChar G ℂ → ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, F ψ * ψ g

/-- Finite abelian additive convolution `(f * h)(g) = ∑ x : G, f x * h (g - x)`. -/
def addConvolution (f h : G → ℂ) (g : G) : ℂ :=
  ∑ x : G, f x * h (g - x)

/-- Unnormalized `ℓ²(G)` sesquilinear inner product `∑ g, star (f g) * h g`. -/
def l2Inner (f h : G → ℂ) : ℂ :=
  ∑ g : G, star (f g) * h g

theorem fourierTransform_eq_characterTransform (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierTransform f ψ = characterTransform (fun g => star (ψ g)) f := by
  unfold fourierTransform characterTransform
  refine Finset.sum_congr rfl fun g _ => ?_
  exact mul_comm (f g) (star (ψ g))

theorem fourierTransform_eq_inv (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierTransform f ψ = ∑ g : G, f g * ψ (-g) := by
  unfold fourierTransform
  refine Finset.sum_congr rfl fun g _ => ?_
  have hConj : ψ (-g) = star (ψ g) := by
    rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    rfl
  rw [hConj]

/-- Direct character orthogonality on `G`:
`∑ g : G, star (ψ₁ g) * ψ₂ g = if ψ₁ = ψ₂ then |G| else 0`. -/
theorem char_orthogonality (ψ₁ ψ₂ : AddChar G ℂ) [Decidable (ψ₁ = ψ₂)] :
    ∑ g : G, star (ψ₁ g) * ψ₂ g = if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
  classical
  have hTerm : ∀ g : G, star (ψ₁ g) * ψ₂ g = (ψ₂ - ψ₁) g := fun g => by
    have hConj : ψ₁ (-g) = star (ψ₁ g) := by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      rfl
    rw [AddChar.sub_apply, hConj, mul_comm]
  simp_rw [hTerm]
  rw [AddChar.sum_eq_ite (ψ₂ - ψ₁)]
  by_cases h : ψ₁ = ψ₂
  · subst h
    simp
  · have hSub : ψ₂ - ψ₁ ≠ 0 := mt sub_eq_zero.mp (fun heq => h heq.symm)
    simp [hSub, h]

/-- Dual character orthogonality via finite abelian Pontryagin duality:
`∑ ψ : AddChar G ℂ, star (ψ g) * ψ h = if g = h then |G| else 0`. -/
theorem dual_orthogonality [DecidableEq G] (g h : G) :
    ∑ ψ : AddChar G ℂ, star (ψ g) * ψ h = if g = h then (Fintype.card G : ℂ) else 0 := by
  have hTerm : ∀ ψ : AddChar G ℂ, star (ψ g) * ψ h = ψ (h - g) := fun ψ => by
    have hConj : ψ (-g) = star (ψ g) := by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      rfl
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hConj, mul_comm]
  simp_rw [hTerm]
  rw [AddChar.sum_apply_eq_ite (h - g)]
  by_cases hgh : g = h
  · subst hgh
    simp
  · have hSub : h - g ≠ 0 := mt sub_eq_zero.mp (fun heq => hgh heq.symm)
    simp [hSub, hgh]

theorem fourierTransform_add (f h : G → ℂ) :
    fourierTransform (f + h) = fourierTransform f + fourierTransform h := by
  funext ψ
  simp [fourierTransform, add_mul, Finset.sum_add_distrib]

theorem fourierTransform_smul (c : ℂ) (f : G → ℂ) :
    fourierTransform (c • f) = c • fourierTransform f := by
  funext ψ
  simp [fourierTransform, Finset.mul_sum, mul_assoc]

theorem invFourierTransform_add (F H : AddChar G ℂ → ℂ) :
    invFourierTransform (F + H) = invFourierTransform F + invFourierTransform H := by
  funext g
  simp [invFourierTransform, add_mul, Finset.sum_add_distrib, mul_add]

theorem invFourierTransform_smul (c : ℂ) (F : AddChar G ℂ → ℂ) :
    invFourierTransform (c • F) = c • invFourierTransform F := by
  funext g
  simp only [invFourierTransform, Pi.smul_apply, smul_eq_mul]
  have hSum : ∑ ψ : AddChar G ℂ, (c * F ψ) * ψ g = c * ∑ ψ : AddChar G ℂ, F ψ * ψ g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  rw [hSum]
  ring

/-- Exact Fourier inversion theorem on any finite abelian group `G`. -/
theorem fourier_inversion [DecidableEq G] [Nonempty G] (f : G → ℂ) (g : G) :
    invFourierTransform (fourierTransform f) g = f g := by
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold invFourierTransform fourierTransform
  calc
    (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, (∑ x : G, f x * star (ψ x)) * ψ g
        = (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ∑ x : G, f x * (star (ψ x) * ψ g) := by
          congr 1
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * ∑ ψ : AddChar G ℂ, star (ψ x) * ψ g := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (if x = g then f x * (Fintype.card G : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dual_orthogonality x g]
          split_ifs <;> simp
    _ = (Fintype.card G : ℂ)⁻¹ * (f g * (Fintype.card G : ℂ)) := by simp
    _ = f g := by
          rw [mul_comm (f g) (Fintype.card G : ℂ), ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]

/-- Dual Fourier inversion theorem on `AddChar G ℂ`. -/
theorem fourier_dual_inversion [Nonempty G] (F : AddChar G ℂ → ℂ) (ψ : AddChar G ℂ) :
    fourierTransform (invFourierTransform F) ψ = F ψ := by
  classical
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fourierTransform invFourierTransform
  calc
    ∑ g : G, ((Fintype.card G : ℂ)⁻¹ * ∑ φ : AddChar G ℂ, F φ * φ g) * star (ψ g)
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ g : G, ∑ φ : AddChar G ℂ, F φ * (star (ψ g) * φ g) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => by ring
    _ = (Fintype.card G : ℂ)⁻¹ *
            ∑ φ : AddChar G ℂ, F φ * ∑ g : G, star (ψ g) * φ g := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun φ _ => by
            rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ *
            ∑ φ : AddChar G ℂ, (if ψ = φ then F φ * (Fintype.card G : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [char_orthogonality ψ φ]
          split_ifs <;> simp
    _ = (Fintype.card G : ℂ)⁻¹ * (F ψ * (Fintype.card G : ℂ)) := by simp
    _ = F ψ := by
          rw [mul_comm (F ψ) (Fintype.card G : ℂ), ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]

/-- The finite abelian Fourier transform as a `ℂ`-linear isomorphism `(G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)`. -/
def fourierEquiv [DecidableEq G] [Nonempty G] : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toFun := fourierTransform
  invFun := invFourierTransform
  map_add' := fourierTransform_add
  map_smul' := fourierTransform_smul
  left_inv f := funext (fourier_inversion f)
  right_inv F := funext (fourier_dual_inversion F)

/-- Exact Plancherel inner-product identity:
`∑ ψ, star (ℱ f ψ) * ℱ h ψ = |G| * ∑ g, star (f g) * h g`. -/
theorem plancherel_inner [DecidableEq G] (f h : G → ℂ) :
    ∑ ψ : AddChar G ℂ, star (fourierTransform f ψ) * fourierTransform h ψ =
      (Fintype.card G : ℂ) * l2Inner f h := by
  unfold fourierTransform l2Inner
  have hExpand : ∀ ψ : AddChar G ℂ,
      star (∑ x : G, f x * star (ψ x)) * ∑ y : G, h y * star (ψ y) =
        ∑ x : G, ∑ y : G, star (f x) * h y * (star (ψ y) * ψ x) := by
    intro ψ
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul, star_star]
    ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  have hSwap :
      ∑ x : G, ∑ ψ : AddChar G ℂ, ∑ y : G, star (f x) * h y * (star (ψ y) * ψ x) =
        ∑ x : G, ∑ y : G, star (f x) * h y * ∑ ψ : AddChar G ℂ, star (ψ y) * ψ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hSwap]
  calc
    ∑ x : G, ∑ y : G, star (f x) * h y * ∑ ψ : AddChar G ℂ, star (ψ y) * ψ x
        = ∑ x : G, ∑ y : G, (if y = x then star (f x) * h y * (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [dual_orthogonality y x]
          split_ifs <;> simp
    _ = ∑ x : G, star (f x) * h x * (Fintype.card G : ℂ) := by simp
    _ = (Fintype.card G : ℂ) * ∑ x : G, star (f x) * h x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

/-- Exact Parseval norm-squared identity:
`∑ ψ : AddChar G ℂ, ‖ℱ f ψ‖ ^ 2 = |G| * ∑ g : G, ‖f g‖ ^ 2`. -/
theorem parseval_norm_sq [DecidableEq G] (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖fourierTransform f ψ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
  have hComplex := plancherel_inner f f
  have hStarMul : ∀ z : ℂ, star z * z = (‖z‖ : ℂ) ^ 2 := fun z => by
    rw [mul_comm, show star z = starRingEnd ℂ z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hL :
      (∑ ψ : AddChar G ℂ, star (fourierTransform f ψ) * fourierTransform f ψ) =
        ((∑ ψ : AddChar G ℂ, ‖fourierTransform f ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun ψ _ => hStarMul (fourierTransform f ψ)
  have hR :
      (Fintype.card G : ℂ) * l2Inner f f =
        (((Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
    unfold l2Inner
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun g _ => hStarMul (f g)
  rw [hL, hR] at hComplex
  exact Complex.ofReal_injective hComplex

/-- Exact Fourier convolution theorem: `ℱ(f * h) = ℱ(f) · ℱ(h)`. -/
theorem fourierTransform_addConvolution (f h : G → ℂ) (ψ : AddChar G ℂ) :
    fourierTransform (addConvolution f h) ψ = fourierTransform f ψ * fourierTransform h ψ := by
  unfold fourierTransform addConvolution
  calc
    ∑ g : G, (∑ x : G, f x * h (g - x)) * star (ψ g)
        = ∑ g : G, ∑ x : G, f x * (h (g - x) * star (ψ g)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : G, ∑ g : G, f x * (h (g - x) * star (ψ g)) := Finset.sum_comm
    _ = ∑ x : G, f x * star (ψ x) * ∑ y : G, h y * star (ψ y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hShift :
              ∑ g : G, f x * (h (g - x) * star (ψ g)) =
                f x * star (ψ x) * ∑ g : G, h (g - x) * star (ψ (g - x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hAdd : star (ψ g) = star (ψ x) * star (ψ (g - x)) := by
              have hg : g = x + (g - x) := (add_sub_cancel x g).symm
              conv_lhs => rw [hg, AddChar.map_add_eq_mul, star_mul, mul_comm]
            rw [hAdd]
            ring
          rw [hShift]
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
    _ = (∑ x : G, f x * star (ψ x)) * ∑ y : G, h y * star (ψ y) := by
          rw [← Finset.sum_mul]

/-- Exact translation-modulation identity for `fourierTransform`. -/
theorem fourierTransform_translate (f : G → ℂ) (a : G) (ψ : AddChar G ℂ) :
    fourierTransform (fun g => f (g - a)) ψ = star (ψ a) * fourierTransform f ψ := by
  unfold fourierTransform
  rw [Finset.mul_sum]
  have hShift :
      ∑ g : G, f (g - a) * star (ψ g) = ∑ g : G, star (ψ a) * (f (g - a) * star (ψ (g - a))) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hAdd : star (ψ g) = star (ψ a) * star (ψ (g - a)) := by
      have hg : g = a + (g - a) := (add_sub_cancel a g).symm
      conv_lhs => rw [hg, AddChar.map_add_eq_mul, star_mul, mul_comm]
    rw [hAdd]
    ring
  rw [hShift]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun g => ?_
  rfl

end InfoGeometry.Algebraic.FiniteAbelianFourier
