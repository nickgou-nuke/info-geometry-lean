/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Order.PFilter
import Mathlib.Topology.Separation.Hausdorff
import InfoGeometry.OperatorAlgebra.CartanWeylGroupoid
import InfoGeometry.Categorical.GroupoidLayerSeparation
import InfoGeometry.Categorical.ProjectionLatticeAndDye

/-! # Inverse Semigroups, Natural Partial Orders, and Filter/Germ Groupoids (`A2.5`)
`[algebraic star-ring / direct limit]` foundations: `InverseSemigroup`, `SemilatticeInf (Idempotent S)`, scoped `PartialOrder S`, `RestrictedObj S`, `FilterGermObj S` (`T2Space`, clopen domains, ultrafilter invariance), `PIN_B(A)` instantiation, positivity collapse, `M₂(ℂ)` counterexamples.
**`[open debt (BUCKET 3)]`:** Étale arrow topology, Stone duality, `C*_r(G_tight)` remain open. -/
set_option autoImplicit false
noncomputable section
namespace InfoGeometry.OperatorAlgebra.InverseSemigroupGroupoid
open CategoryTheory InfoGeometry.OperatorAlgebra.CartanWeylGroupoid InfoGeometry.Categorical

/-! ## 1. Abstract Inverse Semigroups and Generalized Inverse Laws -/
class InverseSemigroup (S : Type*) extends Semigroup S, Star S where
  mul_star_mul : ∀ x : S, x * star x * x = x
  star_mul_star : ∀ x : S, star x * x * star x = star x
  idempotent_comm : ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e
instance : InverseSemigroup Unit where
  mul _ _ := (); mul_assoc _ _ _ := rfl; star _ := ()
  mul_star_mul _ := rfl; star_mul_star _ := rfl; idempotent_comm _ _ _ _ := rfl
section InverseLaws
variable {S : Type*} [InverseSemigroup S]
private lemma idem_l {x y : S} (h : x * y * x = x) : IsIdempotentElem (x * y) := by change (x * y) * (x * y) = x * y; rw [← mul_assoc, h]
private lemma idem_r {x y : S} (h : x * y * x = x) : IsIdempotentElem (y * x) := by change (y * x) * (y * x) = y * x; rw [mul_assoc y x (y * x), ← mul_assoc x y x, h]
theorem isIdempotentElem_mul_star (x : S) : IsIdempotentElem (x * star x) := idem_l (InverseSemigroup.mul_star_mul x)
theorem isIdempotentElem_star_mul (x : S) : IsIdempotentElem (star x * x) := idem_r (InverseSemigroup.mul_star_mul x)
theorem inverse_unique {x y z : S} (hxy : x * y * x = x) (hyx : y * x * y = y)
    (hxz : x * z * x = x) (hzx : z * x * z = z) : y = z := by
  have h1 := InverseSemigroup.idempotent_comm _ _ (idem_l hxy) (idem_l hxz)
  have h2 := InverseSemigroup.idempotent_comm _ _ (idem_r hxy) (idem_r hxz)
  have hL : x * y = x * z := by conv_lhs => rw [← hxz]; rw [mul_assoc (x * z) x y, h1.symm, ← mul_assoc (x * y) x z, hxy]
  have hR : y * x = z * x := by conv_lhs => rw [← hxz]; rw [mul_assoc x z x, ← mul_assoc y x (z * x), h2, mul_assoc z x (y * x), ← mul_assoc x y x, hxy]
  conv_lhs => rw [← hyx]; rw [hR, mul_assoc z x y, hL, ← mul_assoc z x z, hzx]
theorem star_eq_of_inverse {x y : S} (hxy : x * y * x = x) (hyx : y * x * y = y) : y = star x :=
  inverse_unique hxy hyx (InverseSemigroup.mul_star_mul x) (InverseSemigroup.star_mul_star x)
@[simp] theorem InverseSemigroup.star_star (x : S) : star (star x) = x :=
  (star_eq_of_inverse (InverseSemigroup.star_mul_star x) (InverseSemigroup.mul_star_mul x)).symm
@[simp] theorem InverseSemigroup.star_mul (x y : S) : star (x * y) = star y * star x := by
  have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul x) (isIdempotentElem_mul_star y)
  symm; refine star_eq_of_inverse ?_ ?_
  · calc (x * y) * (star y * star x) * (x * y) = x * ((y * star y) * (star x * x)) * y := by simp only [mul_assoc]
      _ = x * ((star x * x) * (y * star y)) * y := by rw [← hc]
      _ = (x * star x * x) * (y * star y * y) := by simp only [mul_assoc]
      _ = x * y := by rw [InverseSemigroup.mul_star_mul, InverseSemigroup.mul_star_mul]
  · calc (star y * star x) * (x * y) * (star y * star x) = star y * ((star x * x) * (y * star y)) * star x := by simp only [mul_assoc]
      _ = star y * ((y * star y) * (star x * x)) * star x := by rw [hc]
      _ = (star y * y * star y) * (star x * x * star x) := by simp only [mul_assoc]
      _ = star y * star x := by rw [InverseSemigroup.star_mul_star, InverseSemigroup.star_mul_star]
theorem star_idempotent {e : S} (he : IsIdempotentElem e) : star e = e :=
  (star_eq_of_inverse (by rw [he.eq, he.eq]) (by rw [he.eq, he.eq])).symm
theorem conj_idempotent (s : S) {e : S} (he : IsIdempotentElem e) : IsIdempotentElem (s * e * star s) := by
  have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul s) he
  change (s * e * star s) * (s * e * star s) = s * e * star s
  calc (s * e * star s) * (s * e * star s) = s * (e * (star s * s)) * e * star s := by simp only [mul_assoc]
    _ = (s * star s * s) * (e * e) * star s := by rw [← hc]; simp only [mul_assoc]
    _ = s * e * star s := by rw [InverseSemigroup.mul_star_mul, he.eq]
theorem isIdempotentElem_iff_exists_mul_star {e : S} : IsIdempotentElem e ↔ ∃ x : S, e = x * star x :=
  ⟨fun he => ⟨e, by rw [star_idempotent he, he.eq]⟩, fun ⟨x, hx⟩ => hx ▸ isIdempotentElem_mul_star x⟩
end InverseLaws

/-! ## 2. Idempotent Semilattice `E(S)` and Natural Partial Order -/

@[ext] structure Idempotent (S : Type*) [InverseSemigroup S] where
  val : S
  idem : IsIdempotentElem val
instance : Inhabited (Idempotent Unit) := ⟨⟨(), rfl⟩⟩

section IdempotentSemilattice
variable {S : Type*} [InverseSemigroup S]
def sourceIdem (x : S) : Idempotent S := ⟨star x * x, isIdempotentElem_star_mul x⟩
def rangeIdem (x : S) : Idempotent S := ⟨x * star x, isIdempotentElem_mul_star x⟩
@[simp] theorem sourceIdem_star (x : S) : sourceIdem (star x) = rangeIdem x := by ext; simp [sourceIdem, rangeIdem]
@[simp] theorem rangeIdem_star (x : S) : rangeIdem (star x) = sourceIdem x := by ext; simp [sourceIdem, rangeIdem]
def Idempotent.conj (s : S) (e : Idempotent S) : Idempotent S := ⟨s * e.val * star s, conj_idempotent s e.idem⟩
theorem Idempotent.mul_idem (e f : Idempotent S) : IsIdempotentElem (e.val * f.val) := by
  have hc := InverseSemigroup.idempotent_comm _ _ e.idem f.idem; change (e.val * f.val) * (e.val * f.val) = e.val * f.val
  calc (e.val * f.val) * (e.val * f.val) = (e.val * (f.val * e.val)) * f.val := by simp only [mul_assoc]
    _ = (e.val * e.val) * (f.val * f.val) := by rw [← hc]; simp only [mul_assoc]
    _ = e.val * f.val := by rw [e.idem.eq, f.idem.eq]
instance : SemilatticeInf (Idempotent S) where
  le e f := e.val * f.val = e.val; le_refl e := e.idem.eq; le_trans _ _ _ hab hbc := by rw [← hab, mul_assoc, hbc]
  le_antisymm a b hab hba := by ext; rw [← hab, InverseSemigroup.idempotent_comm _ _ a.idem b.idem, hba]
  inf e f := ⟨e.val * f.val, Idempotent.mul_idem e f⟩
  inf_le_left e f := by change (e.val * f.val) * e.val = e.val * f.val; rw [InverseSemigroup.idempotent_comm _ _ e.idem f.idem, mul_assoc, e.idem.eq, InverseSemigroup.idempotent_comm _ _ f.idem e.idem]
  inf_le_right e f := by change (e.val * f.val) * f.val = e.val * f.val; rw [mul_assoc, f.idem.eq]
  le_inf _ _ _ hab hac := by change _ * (_ * _) = _; rw [← mul_assoc, hab, hac]
@[simp] theorem Idempotent.inf_val (e f : Idempotent S) : (e ⊓ f).val = e.val * f.val := rfl
theorem Idempotent.le_iff {e f : Idempotent S} : e ≤ f ↔ e.val * f.val = e.val := Iff.rfl
theorem Idempotent.conj_mono (s : S) {e f : Idempotent S} (h : e ≤ f) : e.conj s ≤ f.conj s := by
  have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul s) f.idem
  change (s * e.val * star s) * (s * f.val * star s) = s * e.val * star s
  calc (s * e.val * star s) * (s * f.val * star s) = s * e.val * ((star s * s) * f.val) * star s := by simp only [mul_assoc]
    _ = s * (e.val * f.val) * (star s * s * star s) := by rw [hc]; simp only [mul_assoc]
    _ = s * e.val * star s := by rw [h, InverseSemigroup.star_mul_star]
theorem Idempotent.conj_inf (s : S) (e f : Idempotent S) : (e ⊓ f).conj s = e.conj s ⊓ f.conj s := by
  ext; have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul s) e.idem
  change s * (e.val * f.val) * star s = (s * e.val * star s) * (s * f.val * star s)
  calc s * (e.val * f.val) * star s = (s * star s * s) * e.val * f.val * star s := by rw [InverseSemigroup.mul_star_mul]; simp only [mul_assoc]
    _ = s * ((star s * s) * e.val) * f.val * star s := by simp only [mul_assoc]
    _ = (s * e.val * star s) * (s * f.val * star s) := by rw [hc]; simp only [mul_assoc]
private lemma conj_rangeIdem (s : S) : (rangeIdem s).conj (star s) = sourceIdem s := by
  ext; change star s * (s * star s) * star (star s) = star s * s; rw [InverseSemigroup.star_star, ← mul_assoc, InverseSemigroup.star_mul_star]
private lemma conj_star_conj (s : S) (e : Idempotent S) : (e.conj s).conj (star s) = sourceIdem s ⊓ e := by
  ext; have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul s) e.idem
  change star s * (s * e.val * star s) * star (star s) = (star s * s) * e.val; rw [InverseSemigroup.star_star]
  calc star s * (s * e.val * star s) * s = ((star s * s) * e.val) * (star s * s) := by simp only [mul_assoc]
    _ = (e.val * (star s * s)) * (star s * s) := by rw [hc]
    _ = (star s * s) * e.val := by rw [mul_assoc, (isIdempotentElem_star_mul s).eq, hc.symm]
private lemma conj_conj_star (s : S) (e : Idempotent S) : (e.conj (star s)).conj s = rangeIdem s ⊓ e := by simpa using conj_star_conj (star s) e
private lemma conj_conj (t s : S) (e : Idempotent S) : (e.conj (star t)).conj (star s) = e.conj (star (t * s)) := by
  ext; change star s * (star t * e.val * star (star t)) * star (star s) = star (t * s) * e.val * star (star (t * s)); simp only [InverseSemigroup.star_star, InverseSemigroup.star_mul, mul_assoc]
private lemma sourceIdem_mul (t s : S) : sourceIdem (t * s) = (sourceIdem t).conj (star s) := by
  ext; change star (t * s) * (t * s) = star s * (star t * t) * star (star s); simp only [InverseSemigroup.star_star, InverseSemigroup.star_mul, mul_assoc]

def naturalLe (x y : S) : Prop := x = y * star x * x
theorem naturalLe_iff_star_mul (x y : S) : naturalLe x y ↔ x = x * star x * y := by
  constructor
  · intro h; have hf := isIdempotentElem_star_mul x; have hc := InverseSemigroup.idempotent_comm _ _ hf (isIdempotentElem_star_mul y)
    have h' : x = y * (star x * x) := (calc x = y * star x * x := h
      _ = y * (star x * x) := mul_assoc _ _ _)
    have hs := congrArg star h'; rw [InverseSemigroup.star_mul, star_idempotent hf] at hs
    have hxx : x * star x = y * (star x * x) * star y := calc
      x * star x = (y * (star x * x)) * (star x * x * star y) := by rw [← h', ← hs]
      _ = y * ((star x * x) * (star x * x)) * star y := by simp only [mul_assoc]
      _ = y * (star x * x) * star y := by rw [hf.eq]
    calc x = y * (star x * x) := h'
      _ = (y * star y * y) * (star x * x) := by rw [InverseSemigroup.mul_star_mul]
      _ = y * ((star y * y) * (star x * x)) := by simp only [mul_assoc]
      _ = y * ((star x * x) * (star y * y)) := by rw [hc]
      _ = (y * (star x * x) * star y) * y := by simp only [mul_assoc]
      _ = x * star x * y := by rw [← hxx]
  · intro h; have he := isIdempotentElem_mul_star x; have hc := InverseSemigroup.idempotent_comm _ _ he (isIdempotentElem_mul_star y)
    have hs := congrArg star h; rw [InverseSemigroup.star_mul, star_idempotent he] at hs
    have hxx : star x * x = star y * (x * star x) * y := calc
      star x * x = (star y * (x * star x)) * (x * star x * y) := by rw [← hs, ← h]
      _ = star y * ((x * star x) * (x * star x)) * y := by simp only [mul_assoc]
      _ = star y * (x * star x) * y := by rw [he.eq]
    calc x = (x * star x) * y := h
      _ = (x * star x) * (y * star y * y) := by rw [InverseSemigroup.mul_star_mul]
      _ = ((x * star x) * (y * star y)) * y := by simp only [mul_assoc]
      _ = ((y * star y) * (x * star x)) * y := by rw [hc]
      _ = y * (star y * (x * star x) * y) := by simp only [mul_assoc]
      _ = y * star x * x := by rw [← hxx, ← mul_assoc]

theorem naturalLe_iff_exists_right_idem (x y : S) : naturalLe x y ↔ ∃ f : Idempotent S, x = y * f.val := by
  refine ⟨fun h => ⟨sourceIdem x, by dsimp [naturalLe] at h; simpa [sourceIdem, mul_assoc] using h⟩, ?_⟩
  rintro ⟨f, rfl⟩; have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul y) f.idem
  have hstar : star (y * f.val) = f.val * star y := by rw [InverseSemigroup.star_mul, star_idempotent f.idem]
  calc y * f.val = (y * star y * y) * (f.val * f.val) := by rw [InverseSemigroup.mul_star_mul, f.idem.eq]
    _ = y * ((star y * y) * f.val) * f.val := by simp only [mul_assoc]
    _ = y * (f.val * star y) * (y * f.val) := by rw [hc]; simp only [mul_assoc]
    _ = y * star (y * f.val) * (y * f.val) := by rw [← hstar]
theorem naturalLe_iff_exists_left_idem (x y : S) : naturalLe x y ↔ ∃ e : Idempotent S, x = e.val * y := by
  rw [naturalLe_iff_star_mul]; refine ⟨fun h => ⟨rangeIdem x, by dsimp [rangeIdem]; exact h⟩, ?_⟩
  rintro ⟨e, rfl⟩; have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star y) e.idem
  have hstar : star (e.val * y) = star y * e.val := by rw [InverseSemigroup.star_mul, star_idempotent e.idem]
  calc e.val * y = (e.val * e.val) * (y * star y * y) := by rw [e.idem.eq, InverseSemigroup.mul_star_mul]
    _ = e.val * (e.val * (y * star y)) * y := by simp only [mul_assoc]
    _ = e.val * ((y * star y) * e.val) * y := by rw [← hc]
    _ = (e.val * y) * (star y * e.val) * y := by simp only [mul_assoc]
    _ = (e.val * y) * star (e.val * y) * y := by rw [← hstar]
private lemma rangeIdem_le_of_naturalLe {x y : S} (h : naturalLe x y) : x * star x = (x * star x) * (y * star y) := by
  have hx := (naturalLe_iff_star_mul x y).mp h
  have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star x) (isIdempotentElem_mul_star y)
  have hs := congrArg star hx; rw [InverseSemigroup.star_mul, star_idempotent (isIdempotentElem_mul_star x)] at hs
  calc x * star x = (x * star x * y) * (star y * (x * star x)) := by rw [← hx, ← hs]
    _ = (x * star x) * ((y * star y) * (x * star x)) := by simp only [mul_assoc]
    _ = (x * star x) * ((x * star x) * (y * star y)) := by rw [hc]
    _ = (x * star x) * (y * star y) := by rw [← mul_assoc, (isIdempotentElem_mul_star x).eq]
namespace InverseSemigroupOrder
scoped instance naturalPartialOrder (S : Type*) [InverseSemigroup S] : PartialOrder S where
  le := naturalLe; le_refl x := (InverseSemigroup.mul_star_mul x).symm
  le_trans _ _ _ hxy hyz := by rw [naturalLe_iff_exists_right_idem] at hxy hyz ⊢; rcases hxy with ⟨f, rfl⟩; rcases hyz with ⟨g, rfl⟩; exact ⟨g ⊓ f, by simp [mul_assoc]⟩
  le_antisymm x y hxy hyx := by
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star x) (isIdempotentElem_mul_star y)
    have hidem : x * star x = y * star y := by rw [rangeIdem_le_of_naturalLe hxy, hc, ← rangeIdem_le_of_naturalLe hyx]
    calc x = (x * star x) * y := (naturalLe_iff_star_mul x y).mp hxy
      _ = y := by rw [hidem, InverseSemigroup.mul_star_mul]
end InverseSemigroupOrder
theorem naturalLe_mul {x₁ x₂ y₁ y₂ : S} (hx : naturalLe x₁ x₂) (hy : naturalLe y₁ y₂) : naturalLe (x₁ * y₁) (x₂ * y₂) := by
  rw [naturalLe_iff_exists_right_idem] at hx hy ⊢; rcases hx with ⟨f, rfl⟩; rcases hy with ⟨g, rfl⟩; refine ⟨f.conj (star y₂) ⊓ g, ?_⟩
  have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star y₂) f.idem
  calc (x₂ * f.val) * (y₂ * g.val) = x₂ * (f.val * (y₂ * star y₂)) * y₂ * g.val := by nth_rw 1 [← InverseSemigroup.mul_star_mul y₂]; simp only [mul_assoc]
    _ = x₂ * ((y₂ * star y₂) * f.val) * y₂ * g.val := by rw [← hc]
    _ = (x₂ * y₂) * (f.conj (star y₂) ⊓ g).val := by simp [Idempotent.conj, mul_assoc]
theorem naturalLe_star {x y : S} (h : naturalLe x y) : naturalLe (star x) (star y) := by
  rw [naturalLe_iff_exists_right_idem] at h; rw [naturalLe_iff_exists_left_idem]; rcases h with ⟨f, rfl⟩
  exact ⟨f, by rw [InverseSemigroup.star_mul, star_idempotent f.idem]⟩
theorem compatible_inf (s t : S) (h2 : IsIdempotentElem (s * star t)) :
    naturalLe (s * star t * t) s ∧ naturalLe (s * star t * t) t :=
  ⟨(naturalLe_iff_exists_right_idem _ _).mpr ⟨sourceIdem t, by simp [sourceIdem, mul_assoc]⟩,
   (naturalLe_iff_exists_left_idem _ _).mpr ⟨⟨s * star t, h2⟩, rfl⟩⟩
end IdempotentSemilattice
/-! ## 3. Restricted Groupoid and Exel/Lawson Filter-Germ Groupoid -/
structure RestrictedObj (S : Type*) [InverseSemigroup S] where idem : Idempotent S
instance : Inhabited (RestrictedObj Unit) := ⟨⟨default⟩⟩
@[ext] structure RestrictedHom {S : Type*} [InverseSemigroup S] (e f : RestrictedObj S) where
  val : S
  source_eq : sourceIdem val = e.idem
  range_eq : rangeIdem val = f.idem
instance : Inhabited (RestrictedHom (default : RestrictedObj Unit) default) := ⟨⟨(), rfl, rfl⟩⟩
section RestrictedGroupoid
variable {S : Type*} [InverseSemigroup S]
instance : CategoryTheory.Groupoid (RestrictedObj S) where
  Hom := RestrictedHom
  id e := ⟨e.idem.val, by ext; change star e.idem.val * e.idem.val = e.idem.val; rw [star_idempotent e.idem.idem, e.idem.idem.eq],
    by ext; change e.idem.val * star e.idem.val = e.idem.val; rw [star_idempotent e.idem.idem, e.idem.idem.eq]⟩
  comp u v := ⟨v.val * u.val, by
      ext; have h1 : star v.val * v.val = u.val * star u.val := by simpa [sourceIdem, rangeIdem] using congrArg Idempotent.val (v.source_eq.trans u.range_eq.symm)
      calc star (v.val * u.val) * (v.val * u.val) = star u.val * (star v.val * v.val) * u.val := by simp only [InverseSemigroup.star_mul, mul_assoc]
        _ = star u.val * (u.val * star u.val * u.val) := by rw [h1]; simp only [mul_assoc]
        _ = _ := by rw [InverseSemigroup.mul_star_mul]; exact congrArg Idempotent.val u.source_eq,
    by
      ext; have h1 : u.val * star u.val = star v.val * v.val := by simpa [sourceIdem, rangeIdem] using congrArg Idempotent.val (u.range_eq.trans v.source_eq.symm)
      calc (v.val * u.val) * star (v.val * u.val) = v.val * (u.val * star u.val) * star v.val := by simp only [InverseSemigroup.star_mul, mul_assoc]
        _ = (v.val * star v.val * v.val) * star v.val := by rw [h1]; simp only [mul_assoc]
        _ = _ := by rw [InverseSemigroup.mul_star_mul]; exact congrArg Idempotent.val v.range_eq⟩
  id_comp {e _} u := by ext; change u.val * e.idem.val = u.val; rw [← congrArg Idempotent.val u.source_eq]; simp [sourceIdem, ← mul_assoc, InverseSemigroup.mul_star_mul]
  comp_id {_ f} u := by ext; change f.idem.val * u.val = u.val; rw [← congrArg Idempotent.val u.range_eq]; simp [rangeIdem, InverseSemigroup.mul_star_mul]
  assoc u v w := by ext; exact (mul_assoc w.val v.val u.val).symm
  inv u := ⟨star u.val, by rw [sourceIdem_star, u.range_eq], by rw [rangeIdem_star, u.source_eq]⟩
  inv_comp u := by ext; exact congrArg Idempotent.val u.range_eq
  comp_inv u := by ext; exact congrArg Idempotent.val u.source_eq
end RestrictedGroupoid
section FilterGermGroupoid
variable {S : Type*} [InverseSemigroup S]
def actFilter (s : S) (F : Order.PFilter (Idempotent S)) (hdom : sourceIdem s ∈ F) : Order.PFilter (Idempotent S) :=
  Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def (F := { e : Idempotent S | e.conj (star s) ∈ F })
    ⟨rangeIdem s, by simpa [conj_rangeIdem] using hdom⟩
    (fun e he f hf => ⟨e ⊓ f, by change (e ⊓ f).conj (star s) ∈ F; rw [Idempotent.conj_inf]; exact Order.PFilter.inf_mem he hf, inf_le_left, inf_le_right⟩)
    (fun hef he => F.mem_of_le (Idempotent.conj_mono (star s) hef) he)
@[simp] theorem mem_actFilter_iff {s : S} {F : Order.PFilter (Idempotent S)} {hdom : sourceIdem s ∈ F} {e : Idempotent S} :
    e ∈ actFilter s F hdom ↔ e.conj (star s) ∈ F := Iff.rfl
theorem rangeIdem_mem_actFilter (s : S) (F : Order.PFilter (Idempotent S)) (hdom : sourceIdem s ∈ F) :
    rangeIdem s ∈ actFilter s F hdom := by simp only [mem_actFilter_iff, conj_rangeIdem]; exact hdom
theorem actFilter_star_actFilter (s : S) (F : Order.PFilter (Idempotent S)) (hdom : sourceIdem s ∈ F) :
    actFilter (star s) (actFilter s F hdom) (by simpa [sourceIdem_star] using rangeIdem_mem_actFilter s F hdom) = F := by
  ext e; simp only [SetLike.mem_coe, mem_actFilter_iff, conj_conj_star, Order.PFilter.inf_mem_iff, rangeIdem_star]; exact ⟨fun h => h.2, fun h => ⟨hdom, h⟩⟩
theorem actFilter_mul (t s : S) (F : Order.PFilter (Idempotent S)) (hdom_s : sourceIdem s ∈ F) (hdom_t : sourceIdem t ∈ actFilter s F hdom_s) :
    actFilter t (actFilter s F hdom_s) hdom_t = actFilter (t * s) F (by simpa [sourceIdem_mul] using hdom_t) := by
  ext e; simp only [SetLike.mem_coe, mem_actFilter_iff, conj_conj]

@[ext] structure FilterGermObj (S : Type*) [InverseSemigroup S] where filter : Order.PFilter (Idempotent S)
instance : Inhabited (FilterGermObj Unit) := ⟨⟨Order.PFilter.principal default⟩⟩
structure FilterGermRep {S : Type*} [InverseSemigroup S] (F G : FilterGermObj S) where
  val : S
  source_mem : sourceIdem val ∈ F.filter
  act_eq : actFilter val F.filter source_mem = G.filter
instance : Inhabited (FilterGermRep (default : FilterGermObj Unit) default) :=
  ⟨⟨(), Order.PFilter.mem_principal.mpr le_rfl, by ext k; simp [mem_actFilter_iff, Idempotent.conj]⟩⟩
local instance filterGermSetoid (F G : FilterGermObj S) : Setoid (FilterGermRep F G) where
  r r₁ r₂ := ∃ e ∈ F.filter, r₁.val * e.val = r₂.val * e.val
  iseqv :=
    { refl := fun r => ⟨sourceIdem r.val, r.source_mem, rfl⟩
      symm := fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩
      trans := fun {r₁ _ r₃} ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩ => ⟨e₁ ⊓ e₂, Order.PFilter.inf_mem he₁ he₂, by
        have hc := InverseSemigroup.idempotent_comm _ _ e₁.idem e₂.idem; change r₁.val * (e₁.val * e₂.val) = r₃.val * (e₁.val * e₂.val)
        conv_lhs => rw [← mul_assoc, h₁, mul_assoc, hc, ← mul_assoc, h₂, mul_assoc, ← hc]⟩ }
abbrev FilterGermHom (F G : FilterGermObj S) : Type _ := Quotient (filterGermSetoid F G)

private def filterGermRepId (F : FilterGermObj S) : FilterGermRep F F :=
  let e := Classical.choose F.filter.nonempty
  have he : e ∈ F.filter := Classical.choose_spec F.filter.nonempty
  { val := e.val
    source_mem := by
      have hs : sourceIdem e.val = e := by ext; change star e.val * e.val = e.val; rw [star_idempotent e.idem, e.idem.eq]
      simpa [hs] using he
    act_eq := by
      ext k; simp only [SetLike.mem_coe, mem_actFilter_iff]
      have hconj : k.conj (star e.val) = e ⊓ k := by
        ext; have hc := InverseSemigroup.idempotent_comm _ _ e.idem k.idem
        change star e.val * k.val * star (star e.val) = e.val * k.val
        rw [InverseSemigroup.star_star, star_idempotent e.idem, hc, mul_assoc, e.idem.eq, hc.symm]
      rw [hconj, Order.PFilter.inf_mem_iff]; exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩ }

private def filterGermRepComp {F G H : FilterGermObj S} (f : FilterGermRep F G) (g : FilterGermRep G H) : FilterGermRep F H where
  val := g.val * f.val
  source_mem := by rw [sourceIdem_mul]; change sourceIdem g.val ∈ actFilter f.val F.filter f.source_mem; rw [f.act_eq]; exact g.source_mem
  act_eq := by rw [← actFilter_mul g.val f.val F.filter f.source_mem (by rw [f.act_eq]; exact g.source_mem)]; simp_rw [f.act_eq, g.act_eq]

private lemma filterGermRepComp_wd {F G H : FilterGermObj S} {f₁ f₂ : FilterGermRep F G} {g₁ g₂ : FilterGermRep G H}
    (hf : f₁ ≈ f₂) (hg : g₁ ≈ g₂) : filterGermRepComp f₁ g₁ ≈ filterGermRepComp f₂ g₂ := by
  rcases hf with ⟨e, heF, he⟩; rcases hg with ⟨k, hkG, hk⟩
  have hk1 : k.conj (star f₁.val) ∈ F.filter := by rw [← f₁.act_eq] at hkG; exact hkG
  have hse := star_idempotent e.idem
  have hconj_eq : e ⊓ k.conj (star f₁.val) = e ⊓ k.conj (star f₂.val) := by
    ext; have haux : ∀ r : S, (e ⊓ k.conj (star r)).val = star (r * e.val) * k.val * (r * e.val) := fun r => by
      have hc := InverseSemigroup.idempotent_comm _ _ e.idem (conj_idempotent (star r) k.idem)
      calc e.val * (star r * k.val * star (star r)) = (e.val * e.val) * (star r * k.val * star (star r)) := by rw [e.idem.eq]
        _ = e.val * ((star r * k.val * star (star r)) * e.val) := by rw [mul_assoc, ← hc]
        _ = star (r * e.val) * k.val * (r * e.val) := by rw [InverseSemigroup.star_star, InverseSemigroup.star_mul, hse]; simp only [mul_assoc]
    change (e ⊓ k.conj (star f₁.val)).val = (e ⊓ k.conj (star f₂.val)).val; rw [haux, haux, he]
  refine ⟨e ⊓ k.conj (star f₁.val), Order.PFilter.inf_mem heF hk1, ?_⟩
  have hshift : ∀ (r : S) (m : Idempotent S), r * (m.conj (star r)).val = m.val * r := fun r m => by
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star r) m.idem
    calc r * (star r * m.val * star (star r)) = (r * star r) * m.val * r := by rw [InverseSemigroup.star_star]; simp only [mul_assoc]
      _ = m.val * (r * star r * r) := by rw [hc]; simp only [mul_assoc]
      _ = m.val * r := by rw [InverseSemigroup.mul_star_mul]
  have hc1 := InverseSemigroup.idempotent_comm _ _ e.idem (k.conj (star f₁.val)).idem
  have hc2 := InverseSemigroup.idempotent_comm _ _ e.idem (k.conj (star f₂.val)).idem
  calc (g₁.val * f₁.val) * (e ⊓ k.conj (star f₁.val)).val = g₁.val * (f₁.val * (k.conj (star f₁.val)).val) * e.val := by change _ * (e.val * (k.conj (star f₁.val)).val) = _; rw [hc1]; simp only [mul_assoc]
    _ = (g₁.val * k.val) * (f₁.val * e.val) := by rw [hshift]; simp only [mul_assoc]
    _ = g₂.val * (k.val * f₂.val) * e.val := by rw [hk, he]; simp only [mul_assoc]
    _ = g₂.val * (f₂.val * (k.conj (star f₂.val)).val) * e.val := by rw [← hshift f₂.val k]
    _ = (g₂.val * f₂.val) * (e ⊓ k.conj (star f₂.val)).val := by change _ = (g₂.val * f₂.val) * (e.val * (k.conj (star f₂.val)).val); rw [hc2]; simp only [mul_assoc]
    _ = (g₂.val * f₂.val) * (e ⊓ k.conj (star f₁.val)).val := by rw [← hconj_eq]
private def filterGermRepInv {F G : FilterGermObj S} (r : FilterGermRep F G) : FilterGermRep G F where
  val := star r.val
  source_mem := by rw [sourceIdem_star, ← r.act_eq]; exact rangeIdem_mem_actFilter _ _ r.source_mem
  act_eq := by convert actFilter_star_actFilter r.val F.filter r.source_mem using 2; exact r.act_eq.symm
private lemma filterGermRepInv_wd {F G : FilterGermObj S} {r₁ r₂ : FilterGermRep F G} (hr : r₁ ≈ r₂) : filterGermRepInv r₁ ≈ filterGermRepInv r₂ := by
  rcases hr with ⟨e, heF, he⟩
  have hf_mem : e.conj r₁.val ∈ G.filter := by rw [← r₁.act_eq, mem_actFilter_iff, conj_star_conj]; exact Order.PFilter.inf_mem r₁.source_mem heF
  have hse := star_idempotent e.idem
  have hf_eq : (e.conj r₁.val).val = (e.conj r₂.val).val := by
    have haux : ∀ r : S, (e.conj r).val = (r * e.val) * star (r * e.val) := fun r => by
      calc r * e.val * star r = r * (e.val * e.val) * star r := by rw [e.idem.eq]
        _ = (r * e.val) * star (r * e.val) := by rw [InverseSemigroup.star_mul, hse]; simp only [mul_assoc]
    rw [haux, haux, he]
  refine ⟨e.conj r₁.val, hf_mem, ?_⟩
  have hmul : ∀ r : S, star r * (e.conj r).val = star (r * e.val) := fun r => by
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul r) e.idem
    calc star r * (r * e.val * star r) = ((star r * r) * e.val) * star r := by simp only [mul_assoc]
      _ = (e.val * (star r * r)) * star r := by rw [hc]
      _ = star e.val * star r := by rw [mul_assoc, InverseSemigroup.star_mul_star, hse]
      _ = star (r * e.val) := (InverseSemigroup.star_mul _ _).symm
  change star r₁.val * (e.conj r₁.val).val = star r₂.val * (e.conj r₁.val).val; rw [hmul, hf_eq, hmul, he]
private lemma idem_left_inf_absorp (a b : Idempotent S) : a.val * (a.val * b.val) = b.val * (a.val * b.val) := by
  calc a.val * (a.val * b.val) = a.val * b.val := by rw [← mul_assoc, a.idem.eq]
    _ = b.val * a.val := InverseSemigroup.idempotent_comm _ _ a.idem b.idem
    _ = b.val * (b.val * a.val) := by rw [← mul_assoc, b.idem.eq]
    _ = b.val * (a.val * b.val) := by rw [InverseSemigroup.idempotent_comm _ _ b.idem a.idem]
instance instGroupoidFilterGermObj : CategoryTheory.Groupoid (FilterGermObj S) where
  Hom := FilterGermHom; id F := Quotient.mk' (filterGermRepId F)
  comp := Quotient.map₂ filterGermRepComp (fun _ _ hf _ _ hg => filterGermRepComp_wd hf hg)
  id_comp {F _} f := Quotient.inductionOn f fun r => Quotient.sound <| by
    let e := Classical.choose F.filter.nonempty
    refine ⟨sourceIdem r.val ⊓ e, Order.PFilter.inf_mem r.source_mem (Classical.choose_spec F.filter.nonempty), ?_⟩
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_star_mul r.val) e.idem
    change (r.val * e.val) * ((star r.val * r.val) * e.val) = r.val * ((star r.val * r.val) * e.val)
    calc (r.val * e.val) * ((star r.val * r.val) * e.val) = r.val * (e.val * (star r.val * r.val)) * e.val := by simp only [mul_assoc]
      _ = r.val * ((star r.val * r.val) * e.val) * e.val := by rw [hc]
      _ = r.val * (star r.val * r.val) * (e.val * e.val) := by simp only [mul_assoc]
      _ = r.val * ((star r.val * r.val) * e.val) := by rw [e.idem.eq, mul_assoc]
  comp_id {F G} f := Quotient.inductionOn f fun r => Quotient.sound <| by
    let e := Classical.choose G.filter.nonempty
    have heF : e.conj (star r.val) ∈ F.filter := by
      have he : e ∈ G.filter := Classical.choose_spec G.filter.nonempty
      rw [← r.act_eq] at he; exact mem_actFilter_iff.mp he
    refine ⟨e.conj (star r.val), heF, ?_⟩
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star r.val) e.idem
    change (e.val * r.val) * (star r.val * e.val * star (star r.val)) = r.val * (star r.val * e.val * star (star r.val))
    rw [InverseSemigroup.star_star]
    calc (e.val * r.val) * (star r.val * e.val * r.val) = (e.val * ((r.val * star r.val) * e.val)) * r.val := by simp only [mul_assoc]
      _ = ((e.val * e.val) * (r.val * star r.val)) * r.val := by rw [hc]; simp only [mul_assoc]
      _ = ((r.val * star r.val) * e.val) * r.val := by rw [e.idem.eq, ← hc]
      _ = r.val * (star r.val * e.val * r.val) := by simp only [mul_assoc]
  assoc f g h := Quotient.inductionOn₃ f g h fun r₁ r₂ r₃ => Quotient.sound
    ⟨sourceIdem ((r₃.val * r₂.val) * r₁.val), (filterGermRepComp r₁ (filterGermRepComp r₂ r₃)).source_mem,
      by change (r₃.val * (r₂.val * r₁.val)) * _ = ((r₃.val * r₂.val) * r₁.val) * _; simp only [mul_assoc]⟩
  inv := Quotient.map filterGermRepInv (fun _ _ => filterGermRepInv_wd)
  inv_comp {_ G} f := Quotient.inductionOn f fun r => Quotient.sound <| by
    have hrng : rangeIdem r.val ∈ G.filter := by rw [← r.act_eq]; exact rangeIdem_mem_actFilter _ _ r.source_mem
    exact ⟨rangeIdem r.val ⊓ Classical.choose G.filter.nonempty, Order.PFilter.inf_mem hrng (Classical.choose_spec G.filter.nonempty),
      idem_left_inf_absorp (rangeIdem r.val) (Classical.choose G.filter.nonempty)⟩
  comp_inv {F _} f := Quotient.inductionOn f fun r => Quotient.sound <|
    ⟨sourceIdem r.val ⊓ Classical.choose F.filter.nonempty, Order.PFilter.inf_mem r.source_mem (Classical.choose_spec F.filter.nonempty),
      idem_left_inf_absorp (sourceIdem r.val) (Classical.choose F.filter.nonempty)⟩
open Classical in
def charMap (F : FilterGermObj S) (e : Idempotent S) : Bool := decide (e ∈ F.filter)
instance instTopologicalSpaceFilterGermObj : TopologicalSpace (FilterGermObj S) := TopologicalSpace.induced charMap inferInstance
theorem charMap_injective : Function.Injective (charMap (S := S)) := fun _ _ h => by ext e; simpa [charMap] using congrArg (fun φ => φ e) h
theorem t2Space_filterGermObj : T2Space (FilterGermObj S) := Topology.IsEmbedding.t2Space (f := charMap (S := S)) ⟨⟨rfl⟩, charMap_injective⟩
def domainSet (e : Idempotent S) : Set (FilterGermObj S) := { F | e ∈ F.filter }
theorem isClopen_domainSet (e : Idempotent S) : IsClopen (domainSet (S := S) e) := by
  have heq : domainSet (S := S) e = charMap ⁻¹' { φ | φ e = true } := by ext F; simp [domainSet, charMap]
  rw [heq]; have hcl : IsClopen ({ φ : Idempotent S → Bool | φ e = true }) := (isClopen_discrete {true}).preimage (continuous_apply e)
  exact ⟨hcl.1.preimage continuous_induced_dom, hcl.2.preimage continuous_induced_dom⟩
end FilterGermGroupoid
class InverseSemigroupWithZero (S : Type*) extends InverseSemigroup S, Zero S where
  zero_mul : ∀ x : S, 0 * x = 0
  mul_zero : ∀ x : S, x * 0 = 0
attribute [simp] InverseSemigroupWithZero.zero_mul InverseSemigroupWithZero.mul_zero
instance : InverseSemigroupWithZero Unit where zero := (); zero_mul _ := rfl; mul_zero _ := rfl
section WithZero
variable {S : Type*} [InverseSemigroupWithZero S]
def IsProperFilter (F : FilterGermObj S) : Prop := (⟨0, by simp [IsIdempotentElem]⟩ : Idempotent S) ∉ F.filter
def IsUltrafilter (F : FilterGermObj S) : Prop :=
  IsProperFilter F ∧ ∀ e : Idempotent S, (∀ f ∈ F.filter, (e ⊓ f).val ≠ 0) → e ∈ F.filter
theorem isUltrafilter_actFilter {s : S} {F : FilterGermObj S} (hdom : sourceIdem s ∈ F.filter) (hF : IsUltrafilter F) :
    IsUltrafilter ⟨actFilter s F.filter hdom⟩ := by
  refine ⟨fun h0 => hF.1 (by simpa [Idempotent.conj] using h0), fun e he => ?_⟩
  simp only [mem_actFilter_iff]; apply hF.2; intro g hg hzero
  apply he (g.conj s) (by simp only [mem_actFilter_iff, conj_star_conj]; exact Order.PFilter.inf_mem hdom hg)
  have hconj0 : s * (e.conj (star s) ⊓ g).val * star s = (e ⊓ g.conj s).val := by
    have hc := InverseSemigroup.idempotent_comm _ _ (isIdempotentElem_mul_star s) e.idem
    change s * ((star s * e.val * star (star s)) * g.val) * star s = (e ⊓ g.conj s).val; rw [InverseSemigroup.star_star]
    calc s * ((star s * e.val * s) * g.val) * star s = ((s * star s) * e.val) * (s * g.val * star s) := by simp only [mul_assoc]
      _ = (e.val * (s * star s * s)) * (g.val * star s) := by rw [hc]; simp only [mul_assoc]
      _ = (e ⊓ g.conj s).val := by rw [InverseSemigroup.mul_star_mul]; simp only [Idempotent.inf_val, Idempotent.conj, mul_assoc]
  rw [← hconj0, hzero, InverseSemigroupWithZero.mul_zero, InverseSemigroupWithZero.zero_mul]
end WithZero
/-! ## 4. `CartanWeylGroupoid` and Partial-Isometry Instantiations -/
section Instantiations
theorem pin_idempotent_eq_mul_star {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (hAb : IsAbelianStarSubalgebra A) {e : NormalizerInverseSemigroup B A hAb} (he : IsIdempotentElem e) : e = e * star e := by
  have hev : e.val * e.val = e.val := congrArg NormalizerInverseSemigroup.val he
  let p : B := star e.val * e.val; let q : B := e.val * star e.val
  have hpq : p * q = q * p := hAb p e.pin.2.1 q e.pin.2.2.1
  have hpe : p * e.val = p := by dsimp [p]; rw [mul_assoc, hev]
  have heq_r : e.val * q = q := by dsimp [q]; rw [← mul_assoc, hev]
  have hp_eq : p = q * p := by
    calc p = p * (q * e.val) := by rw [e.pin.1, hpe]
      _ = q * p := by rw [← mul_assoc, hpq, mul_assoc, hpe]
  have hq_eq : q = q * p := by
    have hep : e.val * p = e.val := by simpa [p, mul_assoc] using e.pin.1
    calc q = (e.val * p) * q := by rw [hep, heq_r]
      _ = q * p := by rw [mul_assoc, hpq, ← mul_assoc, heq_r]
  have hpq_eq : p = q := hp_eq.trans hq_eq.symm
  ext
  calc e.val = q * e.val := e.pin.1.symm
    _ = q := by rw [← hpq_eq, hpe, hpq_eq]
theorem pin_idempotent_mem_subalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (hAb : IsAbelianStarSubalgebra A) {e : NormalizerInverseSemigroup B A hAb} (he : IsIdempotentElem e) : e.val ∈ A := by
  have h := congrArg NormalizerInverseSemigroup.val (pin_idempotent_eq_mul_star hAb he)
  change e.val = e.val * star e.val at h; rw [h]; exact e.pin.2.2.1
instance instInverseSemigroupNormalizer {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (hAb : IsAbelianStarSubalgebra A) : InverseSemigroup (NormalizerInverseSemigroup B A hAb) where
  toSemigroup := inferInstance; toStar := inferInstance
  mul_star_mul := NormalizerInverseSemigroup.mul_star_mul; star_mul_star := NormalizerInverseSemigroup.star_mul_star
  idempotent_comm _ _ he hf := NormalizerInverseSemigroup.ext (hAb _ (pin_idempotent_mem_subalgebra hAb he) _ (pin_idempotent_mem_subalgebra hAb hf))
def normalizerRestrictedToPartialIsometry {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (hAb : IsAbelianStarSubalgebra A) :
    RestrictedObj (NormalizerInverseSemigroup B A hAb) ⥤ PartialIsometryGroupoid.Projection B where
  obj e := ⟨e.idem.val.val, by
    have h := congrArg NormalizerInverseSemigroup.val (pin_idempotent_eq_mul_star hAb e.idem.idem)
    change e.idem.val.val = e.idem.val.val * star e.idem.val.val at h; rw [h]; exact isStarProjection_range_of_pin e.idem.val.pin⟩
  map f := ⟨f.val.val, f.val.pin.1, congrArg (fun x : Idempotent (NormalizerInverseSemigroup B A hAb) => x.val.val) f.source_eq,
    congrArg (fun x : Idempotent (NormalizerInverseSemigroup B A hAb) => x.val.val) f.range_eq⟩
  map_id _ := rfl; map_comp _ _ := rfl
instance normalizerRestrictedToPartialIsometry_faithful {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (hAb : IsAbelianStarSubalgebra A) : (normalizerRestrictedToPartialIsometry A hAb).Faithful where
  map_injective {X Y a₁ a₂} h := by
    have h' : a₁.val.val = a₂.val.val := congrArg PartialIsometryGroupoid.Arrow.val h
    exact RestrictedHom.ext (NormalizerInverseSemigroup.ext h')
def normalizerIdempotentOrderEmbedding {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (hAb : IsAbelianStarSubalgebra A) :
    Idempotent (NormalizerInverseSemigroup B A hAb) ↪o PartialIsometryGroupoid.Projection B where
  toFun e := (normalizerRestrictedToPartialIsometry A hAb).obj ⟨e⟩
  inj' e₁ e₂ h := by
    have h' : e₁.val.val = e₂.val.val := by simpa [normalizerRestrictedToPartialIsometry] using congrArg Subtype.val h
    exact Idempotent.ext (NormalizerInverseSemigroup.ext h')
  map_rel_iff' := fun {e₁ e₂} => ⟨fun h => NormalizerInverseSemigroup.ext h, fun h => congrArg NormalizerInverseSemigroup.val h⟩
@[ext] structure CommPartialIsometry (A : Type*) [CommRing A] [StarRing A] where
  val : A
  partial_isometry : val * star val * val = val
instance {A : Type*} [CommRing A] [StarRing A] : InverseSemigroup (CommPartialIsometry A) where
  mul w v := ⟨w.val * v.val, by calc (w.val * v.val) * star (w.val * v.val) * (w.val * v.val) = (w.val * star w.val * w.val) * (v.val * star v.val * v.val) := by rw [StarMul.star_mul]; ring
    _ = w.val * v.val := by rw [w.partial_isometry, v.partial_isometry]⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  star v := ⟨star v.val, by simpa [StarMul.star_mul, mul_assoc] using congrArg star v.partial_isometry⟩
  mul_star_mul v := by ext; exact v.partial_isometry
  star_mul_star v := by
    ext; change star v.val * v.val * star v.val = star v.val
    simpa [StarMul.star_mul, mul_assoc] using congrArg star v.partial_isometry
  idempotent_comm _ _ _ _ := by ext; exact mul_comm _ _
instance {A : Type*} [CommRing A] [StarRing A] : Inhabited (CommPartialIsometry A) := ⟨⟨0, by simp⟩⟩
def complexZeroCommPartialIsometry : CommPartialIsometry ℂ := ⟨0, by simp⟩
theorem isStarProjection_of_idempotent_partial_isometry {A : Type*} [Ring A] [StarRing A]
    (hpos : ∀ x : A, star x * x = 0 → x = 0) {e : A} (hpi : e * star e * e = e) (hidem : IsIdempotentElem e) : IsStarProjection e := by
  have hzero : star (e - star e * e) * (e - star e * e) = 0 := by
    have hs : star (star e * e) = star e * e := by simp
    have hse : star e * star e = star e := by rw [← StarMul.star_mul, hidem.eq]
    have hi : (star e * e) * (star e * e) = star e * e := by rw [mul_assoc, ← mul_assoc e, hpi]
    calc star (e - star e * e) * (e - star e * e) = star e * e - (star e * star e) * e - star e * (e * e) + (star e * e) * (star e * e) := by rw [star_sub, hs]; noncomm_ring
      _ = 0 := by rw [hse, hidem.eq, hi]; abel
  have he_eq : e = star e * e := sub_eq_zero.mp (hpos _ hzero)
  refine ⟨hidem, ?_⟩; change star e = e; calc star e = star (star e * e) := by rw [← he_eq]
    _ = e := by rw [StarMul.star_mul, star_star]; exact he_eq.symm
theorem m2_idempotent_partialIsometries_not_commute :
    (ProjectionLatticeAndDye.m2RPlus : Matrix (Fin 2) (Fin 2) ℂ) * ProjectionLatticeAndDye.m2E00 ≠ ProjectionLatticeAndDye.m2E00 * ProjectionLatticeAndDye.m2RPlus := by
  intro h; have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [ProjectionLatticeAndDye.m2RPlus, ProjectionLatticeAndDye.m2E00, Matrix.mul_apply, Fin.sum_univ_two] at h10
theorem m2_partialIsometries_not_mul_closed :
    let v : Matrix (Fin 2) (Fin 2) ℂ := ProjectionLatticeAndDye.m2RPlus * ProjectionLatticeAndDye.m2E00
    v * star v * v ≠ v := by
  intro v h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp only [v, ProjectionLatticeAndDye.m2RPlus, ProjectionLatticeAndDye.m2E00, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
  norm_num at h00
end Instantiations
end InfoGeometry.OperatorAlgebra.InverseSemigroupGroupoid
