/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.GeneralizedWeilBilinear
import InfoGeometry.Canonical.EquivariantPolarizedPositivity

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ReflectionWeilPolarization
open InfoGeometry.Physics.GeneralizedWeilBilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Reflection-twisted bilinear form, before symmetrization. -/
def raw (G : Form V) (T : V →ₗ[ℝ] V) : Form V where
  toFun x := (G x).comp T
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

def transpose (G : Form V) : Form V where
  toFun x :=
    { toFun := fun y => G y x
      map_add' := by intro y z; simp
      map_smul' := by intro a y; simp }
  map_add' x y := by ext z; change G z (x+y)=G z x+G z y; simp
  map_smul' a x := by ext z; change G z (a • x)=a • G z x; simp

def symmetric (G : Form V) (T : V →ₗ[ℝ] V) : Form V :=
  (1/2 : ℝ) • (raw G T + transpose (raw G T))

def skew (G : Form V) (T : V →ₗ[ℝ] V) : Form V :=
  (1/2 : ℝ) • (raw G T - transpose (raw G T))

theorem symmetric_apply (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    symmetric G T x y = (G x (T y)+G y (T x))/2 := by
  change (1/2 : ℝ)*(G x (T y)+G y (T x))=_
  ring

theorem skew_apply (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    skew G T x y = (G x (T y)-G y (T x))/2 := by
  change (1/2 : ℝ)*(G x (T y)-G y (T x))=_
  ring

theorem symmetric_comm (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    symmetric G T x y = symmetric G T y x := by
  simp only [symmetric_apply]; ring

theorem skew_comm (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    skew G T x y = -skew G T y x := by
  simp only [skew_apply]; ring

theorem skew_diagonal (G : Form V) (T : V →ₗ[ℝ] V) (x : V) :
    skew G T x x = 0 := by simp [skew_apply]

theorem symmetric_diagonal (G : Form V) (T : V →ₗ[ℝ] V) (x : V) :
    symmetric G T x x = G x (T x) := by rw [symmetric_apply]; ring

theorem raw_split (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    G x (T y) = symmetric G T x y + skew G T x y := by
  simp only [symmetric_apply,skew_apply]; ring

/-- The diagonal Weil functional determines precisely the symmetric part,
not the skew response. -/
theorem quadratic_polarization (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    symmetric G T x y =
      (G (x+y) (T (x+y))-G (x-y) (T (x-y)))/4 := by
  simp only [symmetric_apply,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  ring

def even (T : V →ₗ[ℝ] V) (x : V) : V := (1/2 : ℝ) • (x+T x)
def odd (T : V →ₗ[ℝ] V) (x : V) : V := (1/2 : ℝ) • (x-T x)

theorem even_fixed (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x : V) :
    T (even T x)=even T x := by
  unfold even
  rw [map_smul,map_add,hT,add_comm (T x) x]

theorem odd_fixed (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x : V) :
    T (odd T x)= -odd T x := by
  unfold odd
  rw [map_smul, map_sub, hT, ← neg_sub x (T x), smul_neg]

theorem even_of_fixed (T : V →ₗ[ℝ] V) (x : V) (hx : T x=x) :
    even T x=x := by
  rw [even,hx,← two_smul ℝ x,smul_smul]
  norm_num

theorem odd_of_anti (T : V →ₗ[ℝ] V) (x : V) (hx : T x= -x) :
    odd T x=x := by
  rw [odd,hx,sub_neg_eq_add,← two_smul ℝ x,smul_smul]
  norm_num

theorem even_of_anti (T : V →ₗ[ℝ] V) (x : V) (hx : T x= -x) :
    even T x=0 := by simp [even,hx]

theorem odd_of_fixed (T : V →ₗ[ℝ] V) (x : V) (hx : T x=x) :
    odd T x=0 := by simp [odd,hx]

theorem reconstruct (T : V →ₗ[ℝ] V) (x : V) :
    even T x+odd T x=x := by
  unfold even odd
  rw [← smul_add]
  have h : (x+T x)+(x-T x)=x+x := by abel
  rw [h,← two_smul ℝ x,smul_smul]
  norm_num

/-- The full signed polarization. No reflection-isometry hypothesis. -/
theorem signed_bilinear (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (x y : V) :
    symmetric G T x y = G (even T x) (even T y)-G (odd T x) (odd T y) := by
  simp only [symmetric_apply,even,odd,map_smul,map_add,map_sub,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs y (T x)]
  ring

theorem skew_cross (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (x y : V) :
    skew G T x y = G (odd T x) (even T y)-G (even T x) (odd T y) := by
  simp only [skew_apply,even,odd,map_smul,map_add,map_sub,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs y (T x)]
  ring

theorem casimir_reciprocity (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x y : V) :
    G (T x) (T (T y)) = G y (T x) := by rw [hT,hs (T x) y]

theorem symmetric_parity (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x y : V) :
    symmetric G T (T x) (T y)=symmetric G T x y := by
  simp only [symmetric_apply,hT,hs (T x) y,hs (T y) x]
  ring

theorem skew_parity (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x y : V) :
    skew G T (T x) (T y)= -skew G T x y := by
  simp only [skew_apply,hT,hs (T x) y,hs (T y) x]
  ring

theorem mixed_symmetric_zero (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (x y : V) (hx : T x=x) (hy : T y= -y) :
    symmetric G T x y=0 := by
  rw [symmetric_apply,hx,hy,map_neg,hs y x]; ring

theorem raw_symmetric_iff_isometry (G : Form V) (hs : ∀ x y,G x y=G y x)
    (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) :
    (∀ x y,G x (T y)=G y (T x)) ↔ (∀ x y,G (T x) (T y)=G x y) := by
  constructor
  · intro h x y
    have hh := h x (T y)
    rw [hT] at hh
    exact (hs (T x) (T y)).trans hh.symm
  · intro h x y
    have hh := h x (T y)
    rw [hT] at hh
    exact hh.symm.trans (hs (T x) y)

/-- For PSD G, positivity of the symmetrized reflection form is exactly
invisibility of the odd sector in the full Gram radical. -/
theorem positive_iff_odd_radical (G : Form V) (hs : ∀ x y,G x y=G y x)
    (hp : ∀ x,0≤G x x) (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) :
    (∀ x, 0 ≤ symmetric G T x x) ↔ ∀ x y, G x (y - T y) = 0 := by
  simp only [symmetric_diagonal]
  exact twisted_psd_iff_radical G hs hp T hT

theorem symmetric_radical_iff (G : Form V) (hs : ∀ x y,G x y=G y x)
    (hp : ∀ x,0≤G x x) (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x : V) :
    (∀ y,symmetric G T x y=0) ↔
      G (even T x) (even T x)=0 ∧ G (odd T x) (odd T x)=0 := by
  constructor
  · intro h
    have he := h (even T x)
    rw [signed_bilinear G hs,even_of_fixed T _ (even_fixed T hT x),
      odd_of_fixed T _ (even_fixed T hT x),map_zero,sub_zero] at he
    have ho := h (odd T x)
    rw [signed_bilinear G hs,even_of_anti T _ (odd_fixed T hT x),
      odd_of_anti T _ (odd_fixed T hT x),map_zero,zero_sub,neg_eq_zero] at ho
    exact ⟨he,ho⟩
  · rintro ⟨he,ho⟩ y
    rw [signed_bilinear G hs,hs (even T x) (even T y),hs (odd T x) (odd T y),
      psd_null_in_radical G hs hp _ he _,psd_null_in_radical G hs hp _ ho _,sub_zero]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def pullback (B : Form W) (S : V →ₗ[ℝ] W) : Form V where
  toFun x := (B (S x)).comp S
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

theorem pullback_apply (B : Form W) (S : V →ₗ[ℝ] W) (x y : V) :
    pullback B S x y=B (S x) (S y) := rfl

theorem pullback_symm (B : Form W) (hs : ∀ x y,B x y=B y x)
    (S : V →ₗ[ℝ] W) (x y : V) :
    pullback B S x y=pullback B S y x := hs _ _

/-- A rank-deficient synthesis may have more null directions than the
radical of the symmetric Weil form: both reflected components must vanish. -/
theorem synthesis_radical_iff (B : Form W) (hs : ∀ x y,B x y=B y x)
    (hp : ∀ w,w≠0 → 0<B w w) (S : V →ₗ[ℝ] W)
    (T : V →ₗ[ℝ] V) (hT : ∀ x,T (T x)=x) (x : V) :
    (∀ y,symmetric (pullback B S) T x y=0) ↔ S (even T x)=0 ∧ S (odd T x)=0 := by
  have hn : ∀ w,0≤B w w := by
    intro w
    by_cases hw : w=0
    · simp [hw]
    · exact (hp w hw).le
  rw [symmetric_radical_iff _ (pullback_symm B hs S) (fun v => hn (S v)) T hT x]
  simp only [pullback_apply]
  have hz (w : W) : B w w=0 ↔ w=0 := by
    constructor
    · intro h
      by_contra hne
      exact (ne_of_gt (hp w hne)) h
    · rintro rfl
      simp
  rw [hz,hz]

end InfoGeometry.Canonical.ReflectionWeilPolarization
