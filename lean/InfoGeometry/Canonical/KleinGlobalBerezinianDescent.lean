/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinPinMultiplierComparison
import InfoGeometry.Canonical.KleinEquivariantMaurerCartan
import Mathlib.GroupTheory.GroupAction.Defs

noncomputable section
namespace InfoGeometry.Canonical.KleinGlobalBerezinianDescent

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison

variable {X : Type*} [MulAction KleinGroup X]

/-- Supplied nonvanishing projective line factors over an actual base action. -/
structure ProjectiveFactor (X : Type*) [MulAction KleinGroup X] (u : Multiplier) where
  factor : KleinGroup → X → ℝ
  nonzero : ∀ g x, factor g x ≠ 0
  identity : ∀ x, factor 1 x = 1
  product : ∀ g h x,
    factor g (h • x) * factor h x = sign (u.c g h) * factor (g * h) x

/-- The diagonal determinant-line Berezinian transition factor. -/
def berFactor {u v : Multiplier} (E : ProjectiveFactor X u) (O : ProjectiveFactor X v) :
    ProjectiveFactor X (subtract u v) where
  factor g x := Berezinian.ber (E.factor g x) (O.factor g x) (O.nonzero g x)
  nonzero g x := div_ne_zero (E.nonzero g x) (O.nonzero g x)
  identity x := by simp [Berezinian.ber, E.identity, O.identity]
  product g h x := by
    change (E.factor g (h • x) / O.factor g (h • x)) *
      (E.factor h x / O.factor h x) =
        sign (u.c g h - v.c g h) * (E.factor (g * h) x / O.factor (g * h) x)
    rw [div_mul_div_comm, E.product, O.product, mul_div_mul_comm]
    rw [← ber_sign_sub (u.c g h) (v.c g h)]
    rfl

theorem defect_subtract (u v : Multiplier) : defect (subtract u v) = defect u - defect v := by
  unfold defect subtract
  ring

/-- Real signs distinguish the two binary coefficients. -/
theorem sign_injective : Function.Injective sign := by
  intro x y h
  have hh := ber_sign_sub x y
  rw [h, Berezinian.ber_eq_one _ (sign_ne_zero y)] at hh
  exact sub_eq_zero.mp ((sign_eq_one_iff _).1 hh.symm)

/-- Only constant binary rephasings are considered here. -/
def corrected {u : Multiplier} (T : ProjectiveFactor X u) (f : KleinGroup → F₂)
    (g : KleinGroup) (x : X) : ℝ := sign (-f g) * T.factor g x

theorem corrected_product_iff [Nonempty X] {u : Multiplier} (T : ProjectiveFactor X u)
    (f : KleinGroup → F₂) :
    (∀ g h x, corrected T f g (h • x) * corrected T f h x =
      corrected T f (g * h) x) ↔
    (∀ g h, f h - f (g * h) + f g = u.c g h) := by
  have hcalc (g h : KleinGroup) (x : X) :
      corrected T f g (h • x) * corrected T f h x =
        sign (-f g + -f h + u.c g h) * T.factor (g * h) x := by
    unfold corrected
    calc
      (sign (-f g) * T.factor g (h • x)) * (sign (-f h) * T.factor h x) =
          (sign (-f g) * sign (-f h)) * (T.factor g (h • x) * T.factor h x) := by ring
      _ = _ := by rw [T.product, ← mul_assoc, ← sign_add, ← sign_add]
  constructor
  · intro hm g h
    let x : X := Classical.choice inferInstance
    have hh := hm g h x
    rw [hcalc] at hh
    change sign (-f g + -f h + u.c g h) * T.factor (g * h) x =
      sign (-f (g * h)) * T.factor (g * h) x at hh
    have he := sign_injective (mul_right_cancel₀ (T.nonzero (g * h) x) hh)
    linear_combination -he
  · intro hf g h x
    rw [hcalc]
    have he : -f g + -f h + u.c g h = -f (g * h) := by
      linear_combination -(hf g h)
    rw [he]
    rfl

/-- An honest real-line descent datum. -/
structure StrictFactor (X : Type*) [MulAction KleinGroup X] where
  factor : KleinGroup → X → ℝ
  nonzero : ∀ g x, factor g x ≠ 0
  identity : ∀ x, factor 1 x = 1
  product : ∀ g h x, factor g (h • x) * factor h x = factor (g * h) x

def strictOfPrimitive {u : Multiplier} (T : ProjectiveFactor X u)
    (f : KleinGroup → F₂) (hf : ∀ g h, f h - f (g * h) + f g = u.c g h) :
    StrictFactor X where
  factor := corrected T f
  nonzero g x := mul_ne_zero (sign_ne_zero _) (T.nonzero g x)
  identity x := by
    have h := hf 1 1
    rw [one_mul, sub_self, zero_add, u.left_one] at h
    simp [corrected, h, sign, T.identity]
  product g h x := by
    let _ : Nonempty X := ⟨x⟩
    exact (corrected_product_iff T f).2 hf g h x

theorem defect_zero_of_primitive (u : Multiplier) (f : KleinGroup → F₂)
    (hf : ∀ g h, f h - f (g * h) + f g = u.c g h) : defect u = 0 := by
  apply (class_zero_iff u).1
  rw [H2π_eq_zero_iff]
  refine ⟨f, ?_⟩
  funext p
  exact hf p.1 p.2

/-- Existence of an honest Berezinian factor by binary rephasing exactly
matches equality of the two measured full-relator signs. -/
theorem ber_rephase_iff [Nonempty X] {u v : Multiplier}
    (E : ProjectiveFactor X u) (O : ProjectiveFactor X v) :
    (∃ f : KleinGroup → F₂, ∀ g h x,
      corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
      corrected (berFactor E O) f (g * h) x) ↔ defect u = defect v := by
  constructor
  · rintro ⟨f, hf⟩
    have h := defect_zero_of_primitive (subtract u v) f
      ((corrected_product_iff (berFactor E O) f).1 hf)
    rwa [defect_subtract, sub_eq_zero] at h
  · intro h
    have hz : defect (subtract u v) = 0 := by rw [defect_subtract, h, sub_self]
    obtain ⟨f, hf⟩ := primitive_of_defect_zero (subtract u v) hz
    exact ⟨f, (corrected_product_iff (berFactor E O) f).2 hf⟩

namespace StrictFactor
variable (T : StrictFactor X)

/-- The actual total carrier of the descended set-level real line. -/
@[ext] structure Total (T : StrictFactor X) where
  point : X
  value : ℝ

instance : MulAction KleinGroup T.Total where
  smul g y := ⟨g • y.point, T.factor g y.point * y.value⟩
  one_smul y := by
    apply Total.ext
    · exact one_smul _ _
    · change T.factor 1 y.point * y.value = y.value
      rw [T.identity, one_mul]
  mul_smul g h y := by
    apply Total.ext
    · exact mul_smul _ _ _
    · change T.factor (g * h) y.point * y.value =
        T.factor g (h • y.point) * (T.factor h y.point * y.value)
      rw [← mul_assoc, T.product]

abbrev BaseQuot := Quotient (MulAction.orbitRel KleinGroup X)
abbrev LineQuot := Quotient (MulAction.orbitRel KleinGroup T.Total)

/-- Actual global quotient projection. -/
def projection : T.LineQuot → (BaseQuot (X := X)) :=
  Quotient.map Total.point (by
    intro x y h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    exact MulAction.mem_orbit_iff.mpr ⟨g, congrArg Total.point hg⟩)

def fiber (x : X) := {q : T.LineQuot // T.projection q = Quotient.mk _ x}

def inFiber (x : X) (r : ℝ) : T.fiber x :=
  ⟨Quotient.mk _ (⟨x, r⟩ : T.Total), rfl⟩

/-- Over a free base action, every orbit fibre is actually in bijection
with the real line. No freeness is silently inferred from orientation. -/
theorem fiber_bijective (free : ∀ (g : KleinGroup) (x : X), g • x = x → g = 1)
    (x : X) : Function.Bijective (T.inFiber x) := by
  constructor
  · intro r s h
    have hh := Quotient.exact (congrArg Subtype.val h)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hh
    have hg1 : g = 1 := free g x (congrArg Total.point hg)
    rw [hg1, one_smul] at hg
    exact (congrArg Total.value hg).symm
  · intro y
    obtain ⟨q, hq⟩ := y
    induction q using Quotient.inductionOn with
    | _ p =>
      have hh : Quotient.mk (MulAction.orbitRel KleinGroup X) p.point =
          Quotient.mk _ x := hq
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hh)
      let r := p.value / T.factor g x
      refine ⟨r, Subtype.ext ?_⟩
      change Quotient.mk _ (⟨x,r⟩ : T.Total) = Quotient.mk _ p
      symm
      apply Quotient.sound
      refine MulAction.mem_orbit_iff.mpr ⟨g, ?_⟩
      apply Total.ext
      · exact hg
      · change T.factor g x * r = p.value
        dsimp [r]
        field_simp [T.nonzero g x]

def fiberEquiv (free : ∀ (g : KleinGroup) (x : X), g • x = x → g = 1)
    (x : X) : ℝ ≃ T.fiber x :=
  Equiv.ofBijective (T.inFiber x) (T.fiber_bijective free x)

/-- Global sections as a native real submodule of equivariant functions. -/
def sections : Submodule ℝ (X → ℝ) where
  carrier := {s | ∀ g x, s (g • x) = T.factor g x * s x}
  zero_mem' := by intro g x; simp
  add_mem' {s t} hs ht := by
    intro g x
    change s (g • x) + t (g • x) = T.factor g x * (s x + t x)
    rw [hs g x, ht g x, mul_add]
  smul_mem' r {s} hs := by
    intro g x
    change r * s (g • x) = T.factor g x * (r * s x)
    rw [hs g x]
    ring

/-- Pull by a base symmetry, with no derivative assumptions. -/
def pull (g : KleinGroup) (s : X → ℝ) : X → ℝ := fun x => s (g • x)

/-- Connection on the real line, D + gamma, with native linearity. -/
def lineConnection (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (gamma : X → ℝ) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun s := D s + gamma * s
  map_add' s t := by simp only [map_add, mul_add]; abel
  map_smul' r s := by
    ext x
    simp only [map_smul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Descends the connection, deriving preservation from the seam gauge law
and a direction-preserving pullback. This is a global section operator. -/
theorem connection_preserves (D : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hD : KleinEquivariantMaurerCartan.Leibniz D) (gamma : X → ℝ)
    (hpull : ∀ g s, D (pull g s) = pull g (D s))
    (hseam : ∀ g x, D (T.factor g) x + gamma (g • x) * T.factor g x =
       T.factor g x * gamma x)
    (s : X → ℝ) (hs : s ∈ T.sections) :
    lineConnection D gamma s ∈ T.sections := by
  intro g x
  have he : pull g s = T.factor g * s := funext (hs g)
  have hh := congrFun (congrArg D he) x
  rw [hpull, hD] at hh
  change D s (g • x) = D (T.factor g) x * s x + T.factor g x * D s x at hh
  change D s (g • x) + gamma (g • x) * s (g • x) =
    T.factor g x * (D s x + gamma x * s x)
  rw [hh, hs g x]
  linear_combination (hseam g x) * s x

def descendedConnection (D : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hD : KleinEquivariantMaurerCartan.Leibniz D) (gamma : X → ℝ)
    (hpull : ∀ g s, D (pull g s) = pull g (D s))
    (hseam : ∀ g x, D (T.factor g) x + gamma (g • x) * T.factor g x =
       T.factor g x * gamma x) : T.sections →ₗ[ℝ] T.sections :=
  (lineConnection D gamma).restrict (fun s hs => T.connection_preserves D hD gamma hpull hseam s hs)

/-- A genuine pure-gauge frame on the cover yields the seam law, rather than
assuming compatibility of the connection itself. -/
theorem maurerCartan_seam_of_frame (D : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hD : KleinEquivariantMaurerCartan.Leibniz D) (u : (X → ℝ)ˣ)
    (hpull : ∀ g s, D (pull g s) = pull g (D s))
    (hframe : ∀ g x, T.factor g x * (↑u : X → ℝ) (g • x) = (↑u : X → ℝ) x)
    (g : KleinGroup) (x : X) :
    D (T.factor g) x + KleinEquivariantMaurerCartan.theta D u (g • x) * T.factor g x =
       T.factor g x * KleinEquivariantMaurerCartan.theta D u x := by
  have hunit (p : X) : (↑u⁻¹ : X → ℝ) p * (↑u : X → ℝ) p = 1 :=
    congrFun (Units.inv_mul u) p
  have hn : (↑u : X → ℝ) (g • x) ≠ 0 := by
    intro hz
    have hh := hunit (g • x)
    rw [hz, mul_zero] at hh
    exact zero_ne_one hh
  have htheta (p : X) :
      KleinEquivariantMaurerCartan.theta D u p * (↑u : X → ℝ) p = D ↑u p := by
    change ((↑u⁻¹ : X → ℝ) p * D ↑u p) * (↑u : X → ℝ) p = D ↑u p
    rw [mul_right_comm, hunit, one_mul]
  have hfun : T.factor g * pull g (↑u : X → ℝ) = (↑u : X → ℝ) := funext (hframe g)
  have he := congrFun (congrArg D hfun) x
  rw [hD, hpull] at he
  change D (T.factor g) x * (↑u : X → ℝ) (g • x) +
    T.factor g x * D ↑u (g • x) = D ↑u x at he
  apply mul_right_cancel₀ hn
  calc
    (D (T.factor g) x + KleinEquivariantMaurerCartan.theta D u (g • x) * T.factor g x) *
        (↑u : X → ℝ) (g • x) =
        D (T.factor g) x * (↑u : X → ℝ) (g • x) +
          T.factor g x * (KleinEquivariantMaurerCartan.theta D u (g • x) *
            (↑u : X → ℝ) (g • x)) := by ring
    _ = D ↑u x := by rw [htheta, he]
    _ = T.factor g x * KleinEquivariantMaurerCartan.theta D u x *
          (↑u : X → ℝ) (g • x) := by
      rw [← htheta x, ← hframe g x]
      ring

/-- Global equivariant Maurer–Cartan line connection obtained from the frame. -/
def descendedMaurerCartan (D : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hD : KleinEquivariantMaurerCartan.Leibniz D) (u : (X → ℝ)ˣ)
    (hpull : ∀ g s, D (pull g s) = pull g (D s))
    (hframe : ∀ g x, T.factor g x * (↑u : X → ℝ) (g • x) = (↑u : X → ℝ) x) :
    T.sections →ₗ[ℝ] T.sections :=
  T.descendedConnection D hD (KleinEquivariantMaurerCartan.theta D u) hpull
    (T.maurerCartan_seam_of_frame D hD u hpull hframe)

end StrictFactor
end InfoGeometry.Canonical.KleinGlobalBerezinianDescent
