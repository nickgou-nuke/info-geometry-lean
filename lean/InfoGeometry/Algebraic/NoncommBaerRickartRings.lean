/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence

/-!
# Annihilator Galois Connections, Kaplansky's Baer *-Rings, and Orthomodular Projection Posets

Formalizes the noncommutative annihilator theory, Baer/Rickart rings, and Baer *-ring projection
geometry over arbitrary noncommutative rings (`[Ring A]` and `[Ring A] [StarRing A]`):

1. **Left & Right Annihilator Galois Connection (`[Ring A]`)**:
   - `rightAnn S := {x : A | ∀ s ∈ S, s * x = 0}` and `leftAnn S := {x : A | ∀ s ∈ S, x * s = 0}`,
   - right/left ideal closure properties (`zero_mem_*`, `add_mem_*`, `neg_mem_*`, `mul_right_mem_rightAnn`,
     `mul_left_mem_leftAnn`),
   - antitonicity, double-annihilator embeddings `subset_leftAnn_rightAnn`,
     `subset_rightAnn_leftAnn`, and triple-annihilator identities `rightAnn_leftAnn_rightAnn`,
     `leftAnn_rightAnn_leftAnn`,
   - idempotent principal annihilators `rightAnn_singleton_idem` and `leftAnn_singleton_idem`.
2. **Rickart Rings & Kaplansky's Baer Left-Right Symmetry (`[Ring A]`)**:
   - `IsRightRickartRing A` and `IsBaerRing A`,
   - `isRightRickartRing_of_isBaerRing`,
   - `isBaerRing_left_of_right`: every right-Baer ring is automatically left-Baer.
3. **Proper Involutions, Baer *-Rings & Projection Uniqueness (`[Ring A] [StarRing A]`)**:
   - `HasProperInvolution A`, `IsStarProj p`, and `IsBaerStarRing A`,
   - `starProj_eq_of_rightPrincipal_eq`: uniqueness of generating self-adjoint projections for
     right principal ideals `{x | p * x = x}`,
   - `rightAnn_star_eq_leftAnn` and `hasProperInvolution_cornerRing` (inheritance of proper
     involution on Peirce corner rings `p A p`).
4. **Orthomodular-Style Projection Poset (`[Ring A] [StarRing A]`)**:
   - `ProjLe p q := p * q = p`,
   - symmetry `projLe_iff_mul_left`, reflexivity, antisymmetry, transitivity,
   - orthocomplementation `isStarProj_one_sub`, `projLe_one_sub`,
   - projection difference `isStarProj_sub_of_projLe` and orthogonality `mul_sub_of_projLe`.
-/

namespace InfoGeometry.Algebraic.NoncommBaerRickartRings

open InfoGeometry.Algebraic.NoncommMoritaPeirce

section Annihilators

variable {A : Type*} [Ring A]

/-- Right annihilator `{x : A | ∀ s ∈ S, s * x = 0}` of a subset `S ⊆ A`. -/
def rightAnn (S : Set A) : Set A :=
  {x : A | ∀ s ∈ S, s * x = 0}

/-- Left annihilator `{x : A | ∀ s ∈ S, x * s = 0}` of a subset `S ⊆ A`. -/
def leftAnn (S : Set A) : Set A :=
  {x : A | ∀ s ∈ S, x * s = 0}

theorem mem_rightAnn_iff {S : Set A} {x : A} :
    x ∈ rightAnn S ↔ ∀ s ∈ S, s * x = 0 :=
  Iff.rfl

theorem mem_leftAnn_iff {S : Set A} {x : A} :
    x ∈ leftAnn S ↔ ∀ s ∈ S, x * s = 0 :=
  Iff.rfl

theorem zero_mem_rightAnn (S : Set A) : (0 : A) ∈ rightAnn S := fun s _ => mul_zero s

theorem zero_mem_leftAnn (S : Set A) : (0 : A) ∈ leftAnn S := fun s _ => zero_mul s

theorem add_mem_rightAnn {S : Set A} {x y : A} (hx : x ∈ rightAnn S) (hy : y ∈ rightAnn S) :
    x + y ∈ rightAnn S := fun s hs => by
  rw [mul_add, hx s hs, hy s hs, add_zero]

theorem add_mem_leftAnn {S : Set A} {x y : A} (hx : x ∈ leftAnn S) (hy : y ∈ leftAnn S) :
    x + y ∈ leftAnn S := fun s hs => by
  rw [add_mul, hx s hs, hy s hs, add_zero]

theorem neg_mem_rightAnn {S : Set A} {x : A} (hx : x ∈ rightAnn S) :
    -x ∈ rightAnn S := fun s hs => by
  rw [mul_neg, hx s hs, neg_zero]

theorem neg_mem_leftAnn {S : Set A} {x : A} (hx : x ∈ leftAnn S) :
    -x ∈ leftAnn S := fun s hs => by
  rw [neg_mul, hx s hs, neg_zero]

theorem mul_right_mem_rightAnn {S : Set A} {x : A} (hx : x ∈ rightAnn S) (a : A) :
    x * a ∈ rightAnn S := fun s hs => by
  rw [← mul_assoc, hx s hs, zero_mul]

theorem mul_left_mem_leftAnn {S : Set A} {x : A} (hx : x ∈ leftAnn S) (a : A) :
    a * x ∈ leftAnn S := fun s hs => by
  rw [mul_assoc, hx s hs, mul_zero]

theorem rightAnn_anti {S T : Set A} (h : S ⊆ T) : rightAnn T ⊆ rightAnn S :=
  fun _ hx s hs => hx s (h hs)

theorem leftAnn_anti {S T : Set A} (h : S ⊆ T) : leftAnn T ⊆ leftAnn S :=
  fun _ hx s hs => hx s (h hs)

theorem subset_leftAnn_rightAnn (S : Set A) : S ⊆ leftAnn (rightAnn S) :=
  fun s hs _ hy => hy s hs

theorem subset_rightAnn_leftAnn (S : Set A) : S ⊆ rightAnn (leftAnn S) :=
  fun s hs _ hy => hy s hs

/-- **Triple right-annihilator identity**: `r(l(r(S))) = r(S)`. -/
theorem rightAnn_leftAnn_rightAnn (S : Set A) :
    rightAnn (leftAnn (rightAnn S)) = rightAnn S :=
  Set.Subset.antisymm
    (rightAnn_anti (subset_leftAnn_rightAnn S))
    (subset_rightAnn_leftAnn (rightAnn S))

/-- **Triple left-annihilator identity**: `l(r(l(S))) = l(S)`. -/
theorem leftAnn_rightAnn_leftAnn (S : Set A) :
    leftAnn (rightAnn (leftAnn S)) = leftAnn S :=
  Set.Subset.antisymm
    (leftAnn_anti (subset_rightAnn_leftAnn S))
    (subset_leftAnn_rightAnn (leftAnn S))

theorem rightAnn_singleton_idem {e : A} (he : e * e = e) :
    rightAnn ({e} : Set A) = {x : A | (1 - e) * x = x} := by
  ext x
  constructor
  · intro hx
    have h0 : e * x = 0 := hx e rfl
    calc
      (1 - e) * x = x - e * x := by noncomm_ring
      _ = x := by rw [h0, sub_zero]
  · intro hx s hs
    rw [Set.mem_singleton_iff.mp hs]
    have hx' : (1 - e) * x = x := hx
    calc
      e * x = e * ((1 - e) * x) := by rw [hx']
      _ = (e - e * e) * x := by noncomm_ring
      _ = 0 := by rw [he, sub_self, zero_mul]

theorem leftAnn_singleton_idem {e : A} (he : e * e = e) :
    leftAnn ({e} : Set A) = {x : A | x * (1 - e) = x} := by
  ext x
  constructor
  · intro hx
    have h0 : x * e = 0 := hx e rfl
    calc
      x * (1 - e) = x - x * e := by noncomm_ring
      _ = x := by rw [h0, sub_zero]
  · intro hx s hs
    rw [Set.mem_singleton_iff.mp hs]
    have hx' : x * (1 - e) = x := hx
    calc
      x * e = (x * (1 - e)) * e := by rw [hx']
      _ = x * (e - e * e) := by noncomm_ring
      _ = 0 := by rw [he, sub_self, mul_zero]

end Annihilators

section RickartAndBaer

variable {A : Type*} [Ring A]

/-- A ring `A` is right Rickart if every principal right annihilator `rightAnn {a}` is generated
by an idempotent `e`. -/
def IsRightRickartRing (A : Type*) [Ring A] : Prop :=
  ∀ a : A, ∃ e : A, e * e = e ∧ rightAnn ({a} : Set A) = {x : A | e * x = x}

/-- A ring `A` is Baer if every right annihilator `rightAnn S` is generated by an idempotent `e`. -/
def IsBaerRing (A : Type*) [Ring A] : Prop :=
  ∀ S : Set A, ∃ e : A, e * e = e ∧ rightAnn S = {x : A | e * x = x}

theorem isRightRickartRing_of_isBaerRing (h : IsBaerRing A) : IsRightRickartRing A :=
  fun a => h ({a} : Set A)

/-- **Kaplansky's Left–Right Symmetry Theorem for Baer Rings**: every right-Baer ring is also
left-Baer. -/
theorem isBaerRing_left_of_right (h : IsBaerRing A) :
    ∀ S : Set A, ∃ f : A, f * f = f ∧ leftAnn S = {x : A | x * f = x} := by
  intro S
  rcases h (leftAnn S) with ⟨e, he, hR⟩
  have hf_idem : (1 - e) * (1 - e) = 1 - e := by
    calc
      (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [he]; noncomm_ring
  refine ⟨1 - e, hf_idem, ?_⟩
  rw [← leftAnn_rightAnn_leftAnn S, hR]
  have hleft_eq : leftAnn {x : A | e * x = x} = leftAnn ({e} : Set A) := by
    ext x
    constructor
    · intro hx s hs
      rw [Set.mem_singleton_iff.mp hs]
      exact hx e he
    · intro hx y hy
      have hy' : e * y = y := hy
      calc
        x * y = x * (e * y) := by rw [hy']
        _ = (x * e) * y := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hx e rfl, zero_mul]
  rw [hleft_eq, leftAnn_singleton_idem he]

end RickartAndBaer

section BaerStarRings

variable {A : Type*} [Ring A] [StarRing A]

/-- An involution `star` is proper if `star x * x = 0 → x = 0`. -/
def HasProperInvolution (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x : A, star x * x = 0 → x = 0

/-- Self-adjoint projection predicate `p * p = p ∧ star p = p`. -/
def IsStarProj (p : A) : Prop :=
  p * p = p ∧ star p = p

/-- A *-ring is a Baer *-ring if every right annihilator is generated by a self-adjoint projection. -/
def IsBaerStarRing (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ S : Set A, ∃ p : A, IsStarProj p ∧ rightAnn S = {x : A | p * x = x}

theorem isBaerRing_of_isBaerStarRing (h : IsBaerStarRing A) : IsBaerRing A :=
  fun S => let ⟨p, hp, hR⟩ := h S; ⟨p, hp.1, hR⟩

/-- **Uniqueness of Generating Projections**: if two self-adjoint projections generate the same
right ideal `{x | p * x = x} = {x | q * x = x}`, then `p = q`. -/
theorem starProj_eq_of_rightPrincipal_eq {p q : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (heq : {x : A | p * x = x} = {x : A | q * x = x}) : p = q := by
  have hp_in : p ∈ {x : A | q * x = x} := heq ▸ hp.1
  have hq_in : q ∈ {x : A | p * x = x} := heq.symm ▸ hq.1
  have hqp : q * p = p := hp_in
  have hpq : p * q = q := hq_in
  have hpq' : p * q = p := by
    have hstar := congrArg star hqp
    simpa [star_mul, hp.2, hq.2] using hstar
  exact hpq'.symm.trans hpq

theorem star_mul_eq_zero_iff (hprop : HasProperInvolution A) (a : A) :
    star a * a = 0 ↔ a = 0 :=
  ⟨hprop a, fun ha => by rw [ha, star_zero, mul_zero]⟩

theorem rightAnn_star_eq_leftAnn (S : Set A) :
    rightAnn (star '' S) = star '' leftAnn S := by
  ext x
  constructor
  · intro hx
    refine ⟨star x, ?_, star_star x⟩
    intro s hs
    have h1 : star s * x = 0 := hx (star s) ⟨s, hs, rfl⟩
    have h2 := congrArg star h1
    simpa [star_mul] using h2
  · rintro ⟨y, hy, rfl⟩ t ⟨s, hs, rfl⟩
    have h1 : y * s = 0 := hy s hs
    have h2 := congrArg star h1
    simpa [star_mul] using h2

/-- A proper involution passes to every Peirce corner ring `p A p` of a projection `p`. -/
theorem hasProperInvolution_cornerRing (hprop : HasProperInvolution A) {p : A}
    (hp : IsStarProj p) :
    ∀ x : CornerRing p hp.1, star x.val * x.val = 0 → x = 0 := by
  intro x hx
  exact CornerRing.ext (hprop x.val hx)

/-- If `IsStarProj p`, then `star x.val` stays inside the corner `p A p`. -/
theorem cornerRing_star_mem {p : A} (hp : IsStarProj p) (x : CornerRing p hp.1) :
    p * star x.val * p = star x.val := by
  calc
    p * star x.val * p = star (p * x.val * p) := by simp [star_mul, hp.2, mul_assoc]
    _ = star x.val := by rw [x.left_idem, x.right_idem]

end BaerStarRings

section ProjectionPoset

variable {A : Type*} [Ring A] [StarRing A]

/-- Orthomodular-style projection ordering `p ≤ q` defined by `p * q = p`. -/
def ProjLe (p q : A) : Prop :=
  p * q = p

theorem projLe_iff_mul_left {p q : A} (hp : IsStarProj p) (hq : IsStarProj q) :
    ProjLe p q ↔ q * p = p := by
  constructor
  · intro h
    have hstar := congrArg star h
    simpa [ProjLe, star_mul, hp.2, hq.2] using hstar
  · intro h
    have hstar := congrArg star h
    simpa [ProjLe, star_mul, hp.2, hq.2] using hstar

theorem projLe_refl {p : A} (hp : IsStarProj p) : ProjLe p p :=
  hp.1

theorem projLe_antisymm {p q : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (h1 : ProjLe p q) (h2 : ProjLe q p) : p = q := by
  have h1' : q * p = p := (projLe_iff_mul_left hp hq).mp h1
  exact h1'.symm.trans h2

omit [StarRing A] in
theorem projLe_trans {p q r : A} (h1 : ProjLe p q) (h2 : ProjLe q r) : ProjLe p r := by
  calc
    p * r = (p * q) * r := by rw [h1]
    _ = p * (q * r) := mul_assoc _ _ _
    _ = p * q := by rw [h2]
    _ = p := h1

theorem isStarProj_one_sub {p : A} (hp : IsStarProj p) : IsStarProj (1 - p) := by
  refine ⟨?_, ?_⟩
  · calc
      (1 - p) * (1 - p) = 1 - p - p + p * p := by noncomm_ring
      _ = 1 - p := by rw [hp.1]; noncomm_ring
  · simp [hp.2]

theorem projLe_one_sub {p q : A} (hp : IsStarProj p) (hq : IsStarProj q) (h : ProjLe p q) :
    ProjLe (1 - q) (1 - p) := by
  have hqp : q * p = p := (projLe_iff_mul_left hp hq).mp h
  calc
    (1 - q) * (1 - p) = 1 - p - q + q * p := by noncomm_ring
    _ = 1 - q := by rw [hqp]; noncomm_ring

theorem isStarProj_sub_of_projLe {p q : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (h : ProjLe p q) : IsStarProj (q - p) := by
  have hqp : q * p = p := (projLe_iff_mul_left hp hq).mp h
  refine ⟨?_, ?_⟩
  · calc
      (q - p) * (q - p) = q * q - q * p - p * q + p * p := by noncomm_ring
      _ = q - p := by rw [hq.1, hqp, h, hp.1]; noncomm_ring
  · simp [hp.2, hq.2]

theorem mul_sub_of_projLe {p q : A} (hp : IsStarProj p) (hq : IsStarProj q) (h : ProjLe p q) :
    p * (q - p) = 0 ∧ (q - p) * p = 0 := by
  have hqp : q * p = p := (projLe_iff_mul_left hp hq).mp h
  constructor
  · calc
      p * (q - p) = p * q - p * p := by noncomm_ring
      _ = 0 := by rw [h, hp.1, sub_self]
  · calc
      (q - p) * p = q * p - p * p := by noncomm_ring
      _ = 0 := by rw [hqp, hp.1, sub_self]

end ProjectionPoset

end InfoGeometry.Algebraic.NoncommBaerRickartRings
