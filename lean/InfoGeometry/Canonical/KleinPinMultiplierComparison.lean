/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinBerezinianCocycle
import Mathlib.Algebra.Group.MinimalAxioms

noncomputable section
namespace InfoGeometry.Canonical.KleinPinMultiplierComparison

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle

/-- A normalized binary multiplier. The cocycle law is supplied only here;
it will be derived from projective multiplication below. -/
structure Multiplier where
  c : KleinGroup → KleinGroup → F₂
  left_one : ∀ g, c 1 g = 0
  right_one : ∀ g, c g 1 = 0
  law : ∀ g h j, c (g * h) j + c g h = c h j + c g (h * j)

def canonical (d : F₂) : Multiplier where
  c := cup d
  left_one g := by simp [cup]
  right_one g := by simp [cup]
  law := cup_identity d

def subtract (u v : Multiplier) : Multiplier where
  c g h := u.c g h - v.c g h
  left_one g := by rw [u.left_one, v.left_one, sub_self]
  right_one g := by rw [u.right_one, v.right_one, sub_self]
  law g h j := by
    linear_combination u.law g h j - v.law g h j

/-- The central sign of ABA⁻¹B, not the square of the glide A. -/
def defect (u : Multiplier) : F₂ :=
  u.c a b + u.c b b⁻¹ - u.c b⁻¹ a

theorem canonical_defect (d : F₂) : defect (canonical d) = d := by
  change cup d a b + cup d b b⁻¹ - cup d b⁻¹ a = d
  rw [cup_a_b, cup, alpha_b, mul_zero, zero_mul, cup, beta_a, mul_zero]
  simp

private theorem ab_eq : a * b = b⁻¹ * a := by
  calc
    a * b = (a * b * a⁻¹) * a := by simp [mul_assoc]
    _ = b⁻¹ * a := by rw [klein_generator_relation]

/-- Twisted extension is constructed, rather than assumed split. -/
@[ext] structure Extension (u : Multiplier) where
  base : KleinGroup
  phase : F₂

namespace Extension
variable (u : Multiplier)

instance : One (Extension u) := ⟨⟨1, 0⟩⟩
instance : Mul (Extension u) :=
  ⟨fun x y => ⟨x.base * y.base, x.phase + y.phase + u.c x.base y.base⟩⟩
instance : Inv (Extension u) :=
  ⟨fun x => ⟨x.base⁻¹, -x.phase - u.c x.base⁻¹ x.base⟩⟩

instance : Group (Extension u) := Group.ofLeftAxioms
  (by
    intro x y z
    apply Extension.ext
    · exact mul_assoc _ _ _
    · change (x.phase + y.phase + u.c x.base y.base) + z.phase +
          u.c (x.base * y.base) z.base =
        x.phase + (y.phase + z.phase + u.c y.base z.base) +
          u.c x.base (y.base * z.base)
      linear_combination u.law x.base y.base z.base)
  (by
    intro x
    apply Extension.ext
    · exact one_mul _
    · change 0 + x.phase + u.c 1 x.base = x.phase
      rw [u.left_one, zero_add, add_zero])
  (by
    intro x
    apply Extension.ext
    · exact inv_mul_cancel _
    · change -x.phase - u.c x.base⁻¹ x.base + x.phase +
          u.c x.base⁻¹ x.base = 0
      abel)

def projection : Extension u →* KleinGroup where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

def liftA : Extension u := ⟨a, 0⟩
def liftB : Extension u := ⟨b, 0⟩

theorem inverse_symmetric (g : KleinGroup) : u.c g⁻¹ g = u.c g g⁻¹ := by
  have h := u.law g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, u.left_one, u.right_one, zero_add, add_zero] at h
  exact h.symm

theorem generator_relation_of_defect_zero (h : defect u = 0) :
    liftA u * liftB u * (liftA u)⁻¹ = (liftB u)⁻¹ := by
  have hab : liftA u * liftB u = (liftB u)⁻¹ * liftA u := by
    apply Extension.ext
    · exact ab_eq
    · change 0 + 0 + u.c a b = -0 - u.c b⁻¹ b + 0 + u.c b⁻¹ a
      rw [inverse_symmetric]
      unfold defect at h
      linear_combination h
  rw [hab]
  simp [mul_assoc]

end Extension

/-- Two homomorphisms out of the presented group agree on both generators. -/
theorem hom_ext_generators {H : Type*} [Group H] (f g : KleinGroup →* H)
    (ha : f a = g a) (hb : f b = g b) : f = g := by
  have h : f.comp toKlein = g.comp toKlein := by
    apply FreeGroup.ext_hom
    intro x
    cases x
    · exact ha
    · exact hb
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective KleinNormal x
  exact DFunLike.congr_fun h y

/-- The vanishing relator constructs a global primitive via a splitting of
the actual central extension and the universal property of the presentation. -/
theorem primitive_of_defect_zero (u : Multiplier) (h : defect u = 0) :
    ∃ f : KleinGroup → F₂, ∀ g j, f j - f (g * j) + f g = u.c g j := by
  let s := kleinRep (Extension.liftA u) (Extension.liftB u)
    (Extension.generator_relation_of_defect_zero u h)
  have hs := kleinRep_relator_relation (Extension.liftA u) (Extension.liftB u)
    (Extension.generator_relation_of_defect_zero u h)
  have hp : (Extension.projection u).comp s = MonoidHom.id KleinGroup := by
    apply hom_ext_generators
    · change (s a).base = a
      rw [hs.1]
      rfl
    · change (s b).base = b
      rw [hs.2]
      rfl
  have hp' (g : KleinGroup) : (s g).base = g := DFunLike.congr_fun hp g
  refine ⟨fun g => -(s g).phase, ?_⟩
  intro g j
  have eq := congrArg (Extension.phase (u := u)) (map_mul s g j)
  change (s (g * j)).phase = (s g).phase + (s j).phase + u.c (s g).base (s j).base at eq
  rw [hp', hp'] at eq
  linear_combination eq

theorem comparison_primitive (u : Multiplier) :
    ∃ f : KleinGroup → F₂, ∀ g h,
      f h - f (g * h) + f g = u.c g h - cup (defect u) g h := by
  apply primitive_of_defect_zero (subtract u (canonical (defect u)))
  change (u.c a b - cup (defect u) a b) +
    (u.c b b⁻¹ - cup (defect u) b b⁻¹) -
    (u.c b⁻¹ a - cup (defect u) b⁻¹ a) = 0
  rw [cup_a_b, cup, alpha_b, mul_zero, zero_mul, cup, beta_a, mul_zero]
  unfold defect
  ring

def nativeCocycle (u : Multiplier) : cocycles₂ Coeff :=
  ⟨fun p => u.c p.1 p.2, (mem_cocycles₂_iff _).2 (by
    intro g h j
    exact u.law g h j)⟩

/-- Full comparison for every normalized binary multiplier. -/
theorem comparison_class (u : Multiplier) :
    H2π Coeff (nativeCocycle u) = kleinClass (defect u) := by
  change H2π Coeff (nativeCocycle u) = H2π Coeff (kleinCocycle (defect u))
  rw [H2π_eq_iff]
  obtain ⟨f, hf⟩ := comparison_primitive u
  refine ⟨f, ?_⟩
  funext p
  exact hf p.1 p.2

theorem class_zero_iff (u : Multiplier) :
    H2π Coeff (nativeCocycle u) = 0 ↔ defect u = 0 := by
  rw [comparison_class, kleinClass_eq_zero_iff]

end InfoGeometry.Canonical.KleinPinMultiplierComparison
