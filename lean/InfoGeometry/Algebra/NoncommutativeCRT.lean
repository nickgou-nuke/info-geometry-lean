/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Chinese remainders for two-sided ideals in an arbitrary ring

The raw right-weighted reconstruction is `a*v + b*u`, for a supplied partition
`u + v = 1`, `u ∈ I`, `v ∈ J`. Its quotient inverse is defined by quotient
recursion, without choosing representatives. No commutativity of the ambient
ring is assumed. The intersection is the sum of the two ordered products.

The finite-family theorem reuses Mathlib's canonical quotient homomorphism.
Only its inverse is noncomputable, through `RingEquiv.ofBijective`; the explicit
binary reconstruction and its quotient inverse are computable constructions.
-/

namespace InfoGeometry.Algebra.NoncommutativeCRT

variable {R : Type*} [Ring R]

/-- Right-weighted Bézout reconstruction from representatives. -/
def rightGlue (u v a b : R) : R := a * v + b * u

/-- Left-weighted Bézout reconstruction from representatives. -/
def leftGlue (u v a b : R) : R := v * a + u * b

/-- A raw multiplicativity defect visible on the two coordinate units. -/
theorem rightGlue_cross_multiplicative_defect (u v : R) :
    rightGlue u v 1 0 * rightGlue u v 0 1 - rightGlue u v 0 0 = v * u := by
  simp [rightGlue]

variable {u v : R}

theorem rightGlue_sub_left (h : u + v = 1) (a b : R) :
    rightGlue u v a b - a = (b - a) * u := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  rw [rightGlue, hv]
  noncomm_ring

theorem rightGlue_sub_right (h : u + v = 1) (a b : R) :
    rightGlue u v a b - b = (a - b) * v := by
  have hu : u = 1 - v := eq_sub_of_add_eq h
  rw [rightGlue, hu]
  noncomm_ring

theorem leftGlue_sub_left (h : u + v = 1) (a b : R) :
    leftGlue u v a b - a = u * (b - a) := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  rw [leftGlue, hv]
  noncomm_ring

theorem leftGlue_sub_right (h : u + v = 1) (a b : R) :
    leftGlue u v a b - b = v * (a - b) := by
  have hu : u = 1 - v := eq_sub_of_add_eq h
  rw [leftGlue, hu]
  noncomm_ring

/-- The two raw sections differ by an ordered commutator. It need not be nonzero. -/
theorem rightGlue_sub_leftGlue (h : u + v = 1) (a b : R) :
    rightGlue u v a b - leftGlue u v a b =
      (b - a) * u - u * (b - a) := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  rw [rightGlue, leftGlue, hv]
  noncomm_ring

/-- Complementary Bézout weights commute even when the ring does not. -/
theorem bezout_weights_commute (h : u + v = 1) : Commute u v := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  change u * v = v * u
  rw [hv]
  noncomm_ring

theorem bezout_defect (h : u + v = 1) : u * u - u = -(u * v) := by
  have hv : v = 1 - u := eq_sub_of_add_eq' h
  rw [hv]
  noncomm_ring

/-- Right-weighted representative independence already holds for left ideals.
The Bézout identity supplies the right multiplication closure needed for these
particular weights; it does not supply quotient ring structures. -/
theorem rightGlue_sub_mem_inf_left_ideals (I J : Ideal R)
    (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1)
    {a a' b b' : R} (ha : a - a' ∈ I) (hb : b - b' ∈ J) :
    rightGlue u v a b - rightGlue u v a' b' ∈ I ⊓ J := by
  have hav : (a - a') * v ∈ I := by
    have heq : (a - a') * v = (a - a') - (a - a') * u := by
      rw [eq_sub_of_add_eq' h]
      noncomm_ring
    rw [heq]
    exact I.sub_mem ha (I.mul_mem_left _ hu)
  have hbu : (b - b') * u ∈ J := by
    have heq : (b - b') * u = (b - b') - (b - b') * v := by
      rw [eq_sub_of_add_eq h]
      noncomm_ring
    rw [heq]
    exact J.sub_mem hb (J.mul_mem_left _ hv)
  have heq : rightGlue u v a b - rightGlue u v a' b' =
      (a - a') * v + (b - b') * u := by
    unfold rightGlue
    noncomm_ring
  rw [heq]
  exact ⟨I.add_mem hav (I.mul_mem_left _ hu), J.add_mem (J.mul_mem_left _ hv) hbu⟩

variable (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]

/-- The intersection of two two-sided ideals is two-sided. -/
instance (priority := low) infIsTwoSided : (I ⊓ J).IsTwoSided where
  mul_mem_of_left b ha := ⟨I.mul_mem_right b ha.1, J.mul_mem_right b ha.2⟩

omit [I.IsTwoSided] [J.IsTwoSided] in
/-- Both prescribed quotient classes are attained by the right-weighted glue. -/
theorem rightGlue_sub_mem (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1)
    (a b : R) : rightGlue u v a b - a ∈ I ∧ rightGlue u v a b - b ∈ J := by
  rw [rightGlue_sub_left h, rightGlue_sub_right h]
  exact ⟨I.mul_mem_left _ hu, J.mul_mem_left _ hv⟩

/-- The left-weighted formula gives the same prescribed classes for two-sided ideals. -/
theorem leftGlue_sub_mem (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1)
    (a b : R) : leftGlue u v a b - a ∈ I ∧ leftGlue u v a b - b ∈ J := by
  rw [leftGlue_sub_left h, leftGlue_sub_right h]
  exact ⟨I.mul_mem_right _ hu, J.mul_mem_right _ hv⟩

/-- Sided reconstruction agrees after reduction modulo the intersection. -/
theorem rightGlue_sub_leftGlue_mem_inf (hu : u ∈ I) (hv : v ∈ J)
    (h : u + v = 1) (a b : R) :
    rightGlue u v a b - leftGlue u v a b ∈ I ⊓ J := by
  obtain ⟨hI, hJ⟩ := rightGlue_sub_mem I J hu hv h a b
  obtain ⟨hI', hJ'⟩ := leftGlue_sub_mem I J hu hv h a b
  change _ ∈ I ∧ _ ∈ J
  constructor
  · rw [show rightGlue u v a b - leftGlue u v a b =
        (rightGlue u v a b - a) - (leftGlue u v a b - a) by abel]
    exact I.sub_mem hI hI'
  · rw [show rightGlue u v a b - leftGlue u v a b =
        (rightGlue u v a b - b) - (leftGlue u v a b - b) by abel]
    exact J.sub_mem hJ hJ'

/-- Comaximal two-sided ideals have intersection equal to the sum of ordered products. -/
theorem inf_eq_mul_sup_mul (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1) :
    I ⊓ J = I * J ⊔ J * I := by
  apply le_antisymm
  · intro x hx
    have hxu : x * u ∈ J * I := Ideal.mul_mem_mul hx.2 hu
    have hxv : x * v ∈ I * J := Ideal.mul_mem_mul hx.1 hv
    have hm : x * u + x * v ∈ I * J ⊔ J * I :=
      Submodule.mem_sup.mpr ⟨x * v, hxv, x * u, hxu, add_comm _ _⟩
    simpa only [← mul_add, h, mul_one] using hm
  · exact sup_le Ideal.mul_le_inf (by simpa only [inf_comm] using
      (Ideal.mul_le_inf : J * I ≤ J ⊓ I))

/-- Changing representatives does not change the glued intersection quotient class. -/
theorem rightGlue_sub_mem_inf (hu : u ∈ I) (hv : v ∈ J)
    {a a' b b' : R} (ha : a - a' ∈ I) (hb : b - b' ∈ J) :
    rightGlue u v a b - rightGlue u v a' b' ∈ I ⊓ J := by
  have heq : rightGlue u v a b - rightGlue u v a' b' =
      (a - a') * v + (b - b') * u := by
    unfold rightGlue
    noncomm_ring
  rw [heq]
  exact ⟨I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hu),
    J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_right _ hb)⟩

/-- The raw glue's multiplicativity defect vanishes modulo the intersection. -/
theorem rightGlue_mul_sub_mem_inf (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1)
    (a b c d : R) :
    rightGlue u v a b * rightGlue u v c d - rightGlue u v (a * c) (b * d) ∈ I ⊓ J := by
  obtain ⟨hI₁, hJ₁⟩ := rightGlue_sub_mem I J hu hv h a b
  obtain ⟨hI₂, hJ₂⟩ := rightGlue_sub_mem I J hu hv h c d
  obtain ⟨hI₃, hJ₃⟩ := rightGlue_sub_mem I J hu hv h (a * c) (b * d)
  change _ ∈ I ∧ _ ∈ J
  constructor
  · rw [show rightGlue u v a b * rightGlue u v c d - rightGlue u v (a * c) (b * d) =
        (rightGlue u v a b * rightGlue u v c d - a * c) -
          (rightGlue u v (a * c) (b * d) - a * c) by abel]
    exact I.sub_mem (I.mul_sub_mul_mem hI₁ hI₂) hI₃
  · rw [show rightGlue u v a b * rightGlue u v c d - rightGlue u v (a * c) (b * d) =
        (rightGlue u v a b * rightGlue u v c d - b * d) -
          (rightGlue u v (a * c) (b * d) - b * d) by abel]
    exact J.sub_mem (J.mul_sub_mul_mem hJ₁ hJ₂) hJ₃

/-- Congruent elements have congruent idempotency defects. -/
theorem sq_sub_congr {x y : R} (h : x - y ∈ I) :
    (x * x - x) - (y * y - y) ∈ I := by
  rw [show (x * x - x) - (y * y - y) = (x * x - y * y) - (x - y) by abel]
  exact I.sub_mem (I.mul_sub_mul_mem h h) h

/-- Modular idempotents glue to an idempotent modulo the intersection. -/
theorem rightGlue_sq_sub_mem_inf (hu : u ∈ I) (hv : v ∈ J)
    (h : u + v = 1) {a b : R} (ha : a * a - a ∈ I) (hb : b * b - b ∈ J) :
    rightGlue u v a b * rightGlue u v a b - rightGlue u v a b ∈ I ⊓ J := by
  obtain ⟨hI, hJ⟩ := rightGlue_sub_mem I J hu hv h a b
  change _ ∈ I ∧ _ ∈ J
  constructor
  · simpa only [sub_add_cancel] using I.add_mem (sq_sub_congr I hI) ha
  · simpa only [sub_add_cancel] using J.add_mem (sq_sub_congr J hJ) hb

/-- The canonical ring map from the intersection quotient to the two factors. -/
def quotientMap : R ⧸ I ⊓ J →+* (R ⧸ I) × R ⧸ J :=
  (Ideal.Quotient.factor inf_le_left).prod (Ideal.Quotient.factor inf_le_right)

@[simp]
theorem quotientMap_mk (x : R) :
    quotientMap I J (Ideal.Quotient.mk (I ⊓ J) x) =
      (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x) := rfl

/-- The quotient inverse is induced by the explicit Bézout polynomial. -/
def quotientGlue (hu : u ∈ I) (hv : v ∈ J) (q : (R ⧸ I) × R ⧸ J) :
    R ⧸ I ⊓ J :=
  Quotient.liftOn₂' q.1 q.2
    (fun a b => Ideal.Quotient.mk (I ⊓ J) (rightGlue u v a b)) (by
      intro a b a' b' ha hb
      apply Ideal.Quotient.eq.mpr
      rw [Submodule.quotientRel_def] at ha hb
      exact rightGlue_sub_mem_inf I J hu hv ha hb)

/-- Constructive binary noncommutative CRT with supplied Bézout weights. -/
def quotientEquiv (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1) :
    R ⧸ I ⊓ J ≃+* (R ⧸ I) × R ⧸ J where
  toFun := quotientMap I J
  invFun := quotientGlue I J hu hv
  left_inv q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (I ⊓ J) (rightGlue u v r r) =
      Ideal.Quotient.mk (I ⊓ J) r
    congr 1
    simp only [rightGlue, ← mul_add, add_comm v u, h, mul_one]
  right_inv q := by
    obtain ⟨a, b⟩ := q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨hI, hJ⟩ := rightGlue_sub_mem I J hu hv h a b
    apply Prod.ext
    · exact Ideal.Quotient.eq.mpr hI
    · exact Ideal.Quotient.eq.mpr hJ
  map_mul' := (quotientMap I J).map_mul
  map_add' := (quotientMap I J).map_add

@[simp]
theorem quotientEquiv_apply_mk (hu : u ∈ I) (hv : v ∈ J) (h : u + v = 1) (x : R) :
    quotientEquiv I J hu hv h (Ideal.Quotient.mk (I ⊓ J) x) =
      (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x) := rfl

@[simp]
theorem quotientEquiv_symm_apply_mk (hu : u ∈ I) (hv : v ∈ J)
    (h : u + v = 1) (a b : R) :
    (quotientEquiv I J hu hv h).symm (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I ⊓ J) (rightGlue u v a b) := rfl

/-- Quotient commutation is tested independently in both factors. -/
theorem quotient_commute_iff (x y : R) :
    Commute (Ideal.Quotient.mk (I ⊓ J) x) (Ideal.Quotient.mk (I ⊓ J) y) ↔
      Commute (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y) ∧
      Commute (Ideal.Quotient.mk J x) (Ideal.Quotient.mk J y) := by
  change Ideal.Quotient.mk (I ⊓ J) (x * y) =
      Ideal.Quotient.mk (I ⊓ J) (y * x) ↔
    Ideal.Quotient.mk I (x * y) = Ideal.Quotient.mk I (y * x) ∧
      Ideal.Quotient.mk J (x * y) = Ideal.Quotient.mk J (y * x)
  simp only [Ideal.Quotient.eq, Submodule.mem_inf]

/-- Quotient idempotency is a componentwise test, independently of comaximality. -/
theorem quotient_idempotent_iff (x : R) :
    Ideal.Quotient.mk (I ⊓ J) x * Ideal.Quotient.mk (I ⊓ J) x =
        Ideal.Quotient.mk (I ⊓ J) x ↔
      Ideal.Quotient.mk I x * Ideal.Quotient.mk I x = Ideal.Quotient.mk I x ∧
      Ideal.Quotient.mk J x * Ideal.Quotient.mk J x = Ideal.Quotient.mk J x := by
  change Ideal.Quotient.mk (I ⊓ J) (x * x) = Ideal.Quotient.mk (I ⊓ J) x ↔
    Ideal.Quotient.mk I (x * x) = Ideal.Quotient.mk I x ∧
      Ideal.Quotient.mk J (x * x) = Ideal.Quotient.mk J x
  simp only [Ideal.Quotient.eq, Submodule.mem_inf]

/-- Explicit Bézout composition for intersection induction. -/
theorem bezout_intersection (K : Ideal R) [K.IsTwoSided]
    {u₂ v₂ u₃ v₃ : R} (hu₂ : u₂ ∈ I) (hv₂ : v₂ ∈ J)
    (h₂ : u₂ + v₂ = 1) (hu₃ : u₃ ∈ I) (hv₃ : v₃ ∈ K) (h₃ : u₃ + v₃ = 1) :
    u₂ * u₃ + u₂ * v₃ + v₂ * u₃ ∈ I ∧
      v₂ * v₃ ∈ J ⊓ K ∧
      (u₂ * u₃ + u₂ * v₃ + v₂ * u₃) + v₂ * v₃ = 1 := by
  refine ⟨I.add_mem (I.add_mem (I.mul_mem_left _ hu₃) (I.mul_mem_right _ hu₂))
    (I.mul_mem_left _ hu₃), ⟨J.mul_mem_right _ hv₂, K.mul_mem_left _ hv₃⟩, ?_⟩
  calc
    (u₂ * u₃ + u₂ * v₃ + v₂ * u₃) + v₂ * v₃ =
        (u₂ + v₂) * (u₃ + v₃) := by noncomm_ring
    _ = 1 := by rw [h₂, h₃, one_mul]

section Finite

variable {ι : Type*} [Finite ι] (F : ι → Ideal R) [∀ i, (F i).IsTwoSided]

/-- Surjectivity of Mathlib's canonical CRT map for finitely many comaximal
 two-sided ideals in an arbitrary ring. -/
theorem quotientInfToPiQuotient_surjective
    (hF : Pairwise fun i j => F i ⊔ F j = ⊤) :
    Function.Surjective (Ideal.quotientInfToPiQuotient F) := by
  classical
  cases nonempty_fintype ι
  intro g
  choose a ha using fun i => Ideal.Quotient.mk_surjective (g i)
  have key : ∀ i, ∃ e : R, Ideal.Quotient.mk (F i) e = 1 ∧
      ∀ j, j ≠ i → Ideal.Quotient.mk (F j) e = 0 := by
    intro i
    have htop : F i ⊔ ⨅ j ∈ ({i} : Finset ι)ᶜ, F j = ⊤ :=
      Ideal.sup_iInf_eq_top (fun j hj => hF (by simpa [ne_comm] using hj))
    obtain ⟨u, hu, e, he, hue⟩ :=
      Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
    have he' : ∀ j, j ≠ i → e ∈ F j := by simpa using he
    refine ⟨e, ?_, ?_⟩
    · have heq : e = 1 - u := eq_sub_of_add_eq' hue
      simp only [heq, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hu, sub_zero]
    · exact fun j hj => Ideal.Quotient.eq_zero_iff_mem.mpr (he' j hj)
  choose e he using key
  refine ⟨Ideal.Quotient.mk _ (∑ i, a i * e i), ?_⟩
  funext i
  rw [Ideal.quotientInfToPiQuotient_mk', map_sum,
    Finset.sum_eq_single i]
  · simp [(he i).1, ha]
  · intro j hj hji
    simp [(he j).2 i hji.symm]
  · simp

/-- Finite noncommutative CRT. The forward map is Mathlib's canonical map;
`ofBijective` chooses an inverse, while binary Bézout reconstruction is explicit above. -/
noncomputable def finiteQuotientEquiv
    (hF : Pairwise fun i j => F i ⊔ F j = ⊤) :
    (R ⧸ ⨅ i, F i) ≃+* ∀ i, R ⧸ F i :=
  RingEquiv.ofBijective (Ideal.quotientInfToPiQuotient F)
    ⟨Ideal.quotientInfToPiQuotient_inj F, quotientInfToPiQuotient_surjective F hF⟩

@[simp]
theorem finiteQuotientEquiv_apply_mk
    (hF : Pairwise fun i j => F i ⊔ F j = ⊤) (x : R) (i : ι) :
    finiteQuotientEquiv F hF (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk (F i) x := rfl

end Finite
end InfoGeometry.Algebra.NoncommutativeCRT
