/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinPresentedGroup
import InfoGeometry.Canonical.Berezinian
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The Klein parity cup product and scalar Berezinian anomaly

Uses the existing presented group, with trivial `ZMod 2` coefficients.
The relator detects the cup product in actual Mathlib H², even against
arbitrary (not necessarily normalized) cochain primitives.

The degree is a supplied parity. Comparison with a geometric Pin lift,
determinant line of a family, or a bundle connection is not assumed.
-/

noncomputable section

namespace InfoGeometry.Canonical.KleinBerezinianCocycle

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup

abbrev F₂ := ZMod 2
abbrev a : KleinGroup := toKlein genA
abbrev b : KleinGroup := toKlein genB

private theorem alpha_relation :
    (Multiplicative.ofAdd (1 : F₂)) * 1 *
        (Multiplicative.ofAdd (1 : F₂))⁻¹ = 1⁻¹ := by simp

private theorem beta_relation :
    (1 : Multiplicative F₂) * Multiplicative.ofAdd 1 * 1⁻¹ =
        (Multiplicative.ofAdd (1 : F₂))⁻¹ := by
  change (0 : F₂) + 1 + (-0) = -1
  decide

def alphaHom : KleinGroup →* Multiplicative F₂ :=
  kleinRep (Multiplicative.ofAdd 1) 1 alpha_relation

def betaHom : KleinGroup →* Multiplicative F₂ :=
  kleinRep 1 (Multiplicative.ofAdd 1) beta_relation

def alpha (g : KleinGroup) : F₂ := (alphaHom g).toAdd
def beta (g : KleinGroup) : F₂ := (betaHom g).toAdd

@[simp] theorem alpha_mul (g h : KleinGroup) :
    alpha (g * h) = alpha g + alpha h := by
  change (alphaHom (g * h)).toAdd = _
  rw [map_mul]
  rfl

@[simp] theorem beta_mul (g h : KleinGroup) :
    beta (g * h) = beta g + beta h := by
  change (betaHom (g * h)).toAdd = _
  rw [map_mul]
  rfl

@[simp] theorem alpha_one : alpha 1 = 0 := by
  change (alphaHom 1).toAdd = _
  rw [map_one]
  rfl

@[simp] theorem beta_one : beta 1 = 0 := by
  change (betaHom 1).toAdd = _
  rw [map_one]
  rfl

@[simp] theorem alpha_a : alpha a = 1 :=
  congrArg Multiplicative.toAdd (kleinRep_relator_relation _ _ alpha_relation).1

@[simp] theorem alpha_b : alpha b = 0 :=
  congrArg Multiplicative.toAdd (kleinRep_relator_relation _ _ alpha_relation).2

@[simp] theorem beta_a : beta a = 0 :=
  congrArg Multiplicative.toAdd (kleinRep_relator_relation _ _ beta_relation).1

@[simp] theorem beta_b : beta b = 1 :=
  congrArg Multiplicative.toAdd (kleinRep_relator_relation _ _ beta_relation).2

/-- The grading cup product with a supplied degree parity. -/
def cup (d : F₂) (g h : KleinGroup) : F₂ := d * alpha g * beta h

theorem cup_identity (d : F₂) (g h j : KleinGroup) :
    cup d (g * h) j + cup d g h = cup d h j + cup d g (h * j) := by
  simp only [cup, alpha_mul, beta_mul]
  ring

@[simp] theorem cup_a_b (d : F₂) : cup d a b = d := by rw [cup, alpha_a, beta_b, mul_one, mul_one]

abbrev Coeff := Rep.trivial F₂ KleinGroup F₂

/-- Actual native low-degree group cohomology cocycle. -/
def kleinCocycle (d : F₂) : cocycles₂ Coeff :=
  ⟨fun p => cup d p.1 p.2, (mem_cocycles₂_iff _).2 (by
    intro g h j
    change cup d (g * h) j + cup d g h = cup d h j + cup d g (h * j)
    exact cup_identity d g h j)⟩

def kleinClass (d : F₂) : H2 Coeff := H2π Coeff (kleinCocycle d)

private theorem ab_relation : a * b = b⁻¹ * a := by
  calc
    a * b = (a * b * a⁻¹) * a := by simp [mul_assoc]
    _ = b⁻¹ * a := by rw [klein_generator_relation]

/-- Every putative primitive is ruled out unless the degree parity vanishes. -/
theorem primitive_forces_zero (d : F₂) (f : KleinGroup → F₂)
    (hf : ∀ g h : KleinGroup, f h - f (g * h) + f g = cup d g h) :
    d = 0 := by
  have h0 := hf 1 1
  simp only [cup, alpha_one, beta_one, mul_zero, one_mul, sub_self, zero_add] at h0
  have hb := hf b b⁻¹
  rw [cup, alpha_b, mul_zero, zero_mul, mul_inv_cancel, h0, sub_zero] at hb
  have htwo : f b + f b = 0 := by
    rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]
  have hbinv : f b⁻¹ = f b := by
    linear_combination hb - htwo
  have hab := hf a b
  rw [cup_a_b, ab_relation] at hab
  have hba := hf b⁻¹ a
  rw [cup, beta_a, mul_zero, hbinv] at hba
  linear_combination hba - hab

/-- Vanishing in the native coboundary submodule, not merely pointwise. -/
theorem cup_mem_coboundaries_iff (d : F₂) :
    (fun p : KleinGroup × KleinGroup => cup d p.1 p.2) ∈ coboundaries₂ Coeff ↔ d = 0 := by
  constructor
  · intro h
    rcases h with ⟨f, hf⟩
    apply primitive_forces_zero d f
    intro g h
    have e := congrFun hf (g, h)
    change f h - f (g * h) + f g = cup d g h at e
    exact e
  · rintro rfl
    refine ⟨0, ?_⟩
    ext p
    change (0 : F₂) - 0 + 0 = cup 0 p.1 p.2
    simp [cup]

theorem kleinClass_eq_zero_iff (d : F₂) : kleinClass d = 0 ↔ d = 0 := by
  rw [kleinClass, H2π_eq_zero_iff]
  exact cup_mem_coboundaries_iff d

theorem kleinClass_one_ne_zero : kleinClass 1 ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : F₂) ≠ 0) ((kleinClass_eq_zero_iff 1).1 h)

/-- The even and odd sectors cancel precisely when their parities agree. -/
theorem kleinClass_eq_iff (d e : F₂) : kleinClass d = kleinClass e ↔ d = e := by
  change H2π Coeff (kleinCocycle d) = H2π Coeff (kleinCocycle e) ↔ d = e
  rw [H2π_eq_iff]
  have hfun : (⇑(kleinCocycle d) - ⇑(kleinCocycle e)) =
      (fun p : KleinGroup × KleinGroup => cup (d - e) p.1 p.2) := by
    funext p
    change cup d p.1 p.2 - cup e p.1 p.2 = cup (d - e) p.1 p.2
    simp only [cup]
    ring
  rw [hfun, cup_mem_coboundaries_iff, sub_eq_zero]

/-- The real sign associated to a binary parity. -/
def sign (x : F₂) : ℝ := if x = 0 then 1 else -1

theorem sign_ne_zero (x : F₂) : sign x ≠ 0 := by
  by_cases hx : x = 0 <;> simp [sign, hx]

theorem sign_eq_one_iff (x : F₂) : sign x = 1 ↔ x = 0 := by
  by_cases hx : x = 0 <;> norm_num [sign, hx]

private theorem parity_cases (x : F₂) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sign_add (x y : F₂) : sign (x + y) = sign x * sign y := by
  rcases parity_cases x with rfl | rfl <;> rcases parity_cases y with rfl | rfl <;>
    simp [sign, show (1 : F₂) ≠ 0 by decide,
      show (1 : F₂) + 1 = 0 by decide]

/-- The real sign-valued multiplier satisfies the multiplicative cocycle law. -/
theorem sign_cup_identity (d : F₂) (g h j : KleinGroup) :
    sign (cup d (g * h) j) * sign (cup d g h) =
      sign (cup d h j) * sign (cup d g (h * j)) := by
  rw [← sign_add, ← sign_add, cup_identity]

/-- The actual, existing scalar Berezinian is the quotient of the two signs. -/
theorem ber_sign_sub (x y : F₂) :
    Berezinian.ber (sign x) (sign y) (sign_ne_zero y) = sign (x - y) := by
  rcases parity_cases x with rfl | rfl <;> rcases parity_cases y with rfl | rfl <;>
    simp [sign, Berezinian.ber, show (1 : F₂) ≠ 0 by decide,
      show (0 : F₂) - 1 = 1 by decide]

def berAnomaly (d e : F₂) (g h : KleinGroup) : ℝ :=
  Berezinian.ber (sign (cup d g h)) (sign (cup e g h)) (sign_ne_zero _)

theorem berAnomaly_eq_sign (d e : F₂) (g h : KleinGroup) :
    berAnomaly d e g h = sign (cup (d - e) g h) := by
  rw [berAnomaly, ber_sign_sub]
  congr 1
  simp only [cup]
  ring

/-- Pointwise scalar cancellation is equivalent to native H² cancellation. -/
theorem berAnomaly_cancel_iff (d e : F₂) :
    (∀ g h : KleinGroup, berAnomaly d e g h = 1) ↔ kleinClass d = kleinClass e := by
  rw [kleinClass_eq_iff]
  constructor
  · intro h
    have hab := h a b
    rw [berAnomaly_eq_sign, cup_a_b, sign_eq_one_iff, sub_eq_zero] at hab
    exact hab
  · rintro rfl g h
    rw [berAnomaly_eq_sign, sub_self]
    simp [sign, cup]

/-- Integer degrees are compared only after reduction modulo two. -/
theorem integer_degree_cancel_iff (m n : ℤ) :
    (∀ g h : KleinGroup, berAnomaly (m : F₂) (n : F₂) g h = 1) ↔
      (m : F₂) = (n : F₂) :=
  (berAnomaly_cancel_iff _ _).trans (kleinClass_eq_iff _ _)

end InfoGeometry.Canonical.KleinBerezinianCocycle
