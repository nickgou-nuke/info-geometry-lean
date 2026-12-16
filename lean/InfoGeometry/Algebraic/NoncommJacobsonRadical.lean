/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence
import InfoGeometry.Topology.NoncommHullKernelTopology

/-!
# The Jacobson Radical of an Arbitrary Noncommutative Ring

This file develops the genuine noncommutative theory of the Jacobson radical over an arbitrary
unital associative ring `[Ring A]`, without any commutativity, scalar, or diagonal assumptions:

1. **Circle (quasiregular) groupoid/monoid law**: `circleOp a b = a + b - a * b`,
   `IsLeftQuasiregular`, `IsQuasiregular`, and Jacobson's symmetry lemma
   `isUnit_one_sub_mul_comm : IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)`.
2. **Two-sided ideal `jacobsonRadical A : TwoSidedIdeal A`** with left, right, and two-sided
   quasiregular characterizations (`mem_jacobsonRadical_iff_isUnit_left`,
   `mem_jacobsonRadical_iff_isUnit_right`, `mem_jacobsonRadical_iff_isUnit_twoSided`),
   absence of nonzero idempotents, and containment of nilpotent elements/two-sided ideals.
3. **Maximal left ideal characterization**:
   `mem_jacobsonRadical_iff_forall_isMaximal_leftIdeal`.
4. **Maximal two-sided ideal & hull-kernel closed-point bridge**:
   `jacobsonRadical_le_of_isMaximal_twoSided` and `jacobsonRadical_le_ker_closedPoints`.
5. **Peirce corner ring theorem**:
   `mem_jacobsonRadical_cornerRing_iff : x ∈ jacobsonRadical (CornerRing e he) ↔ x.val ∈ jacobsonRadical A`.
6. **Semiprimitivity of the quotient**:
   `jacobsonRadical_quotient_eq_bot : jacobsonRadical (jacobsonRadical A).ringCon.Quotient = ⊥`.
-/

namespace InfoGeometry.Algebraic.NoncommJacobson

open InfoGeometry.Algebraic.NoncommMoritaPeirce
open InfoGeometry.Topology.NoncommHullKernel

section CircleOperation

variable {A : Type*} [Ring A]

/-- The circle (Perlis–Jacobson quasiregular) operation `a ∘ b = a + b - a * b` on a ring. -/
def circleOp (a b : A) : A := a + b - a * b

lemma circleOp_assoc (a b c : A) :
    circleOp (circleOp a b) c = circleOp a (circleOp b c) := by
  simp only [circleOp]
  noncomm_ring

@[simp]
lemma circleOp_zero (a : A) : circleOp a 0 = a := by
  simp [circleOp]

@[simp]
lemma zero_circleOp (a : A) : circleOp 0 a = a := by
  simp [circleOp]

lemma one_sub_circleOp (a b : A) :
    (1 : A) - circleOp a b = (1 - a) * (1 - b) := by
  simp only [circleOp]
  noncomm_ring

/-- An element `a : A` is left quasiregular if there exists `b` with `circleOp b a = 0`. -/
def IsLeftQuasiregular (a : A) : Prop :=
  ∃ b : A, circleOp b a = 0

/-- An element `a : A` is two-sided quasiregular if it has a two-sided circle inverse. -/
def IsQuasiregular (a : A) : Prop :=
  ∃ b : A, circleOp b a = 0 ∧ circleOp a b = 0

lemma isLeftQuasiregular_iff_exists_left_inv (a : A) :
    IsLeftQuasiregular a ↔ ∃ y : A, y * (1 - a) = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1 - b, ?_⟩
    rw [← one_sub_circleOp, hb, sub_zero]
  · rintro ⟨y, hy⟩
    refine ⟨1 - y, ?_⟩
    calc circleOp (1 - y) a
        = 1 - (1 - circleOp (1 - y) a) := by noncomm_ring
      _ = 1 - y * (1 - a) := by rw [one_sub_circleOp, sub_sub_cancel]
      _ = 0 := by rw [hy, sub_self]

theorem isQuasiregular_iff_isUnit (a : A) :
    IsQuasiregular a ↔ IsUnit (1 - a) := by
  constructor
  · rintro ⟨b, hba, hab⟩
    refine ⟨⟨1 - a, 1 - b, ?_, ?_⟩, rfl⟩
    · rw [← one_sub_circleOp, hab, sub_zero]
    · rw [← one_sub_circleOp, hba, sub_zero]
  · rintro ⟨u, hu⟩
    refine ⟨1 - (u⁻¹ : Aˣ), ?_, ?_⟩
    · calc circleOp (1 - ((u⁻¹ : Aˣ) : A)) a
          = 1 - (1 - circleOp (1 - ((u⁻¹ : Aˣ) : A)) a) := by noncomm_ring
        _ = 1 - ((u⁻¹ : Aˣ) : A) * (1 - a) := by rw [one_sub_circleOp, sub_sub_cancel]
        _ = 1 - ((u⁻¹ : Aˣ) : A) * (u : A) := by rw [← hu]
        _ = 0 := by rw [Units.inv_mul, sub_self]
    · calc circleOp a (1 - ((u⁻¹ : Aˣ) : A))
          = 1 - (1 - circleOp a (1 - ((u⁻¹ : Aˣ) : A))) := by noncomm_ring
        _ = 1 - (1 - a) * ((u⁻¹ : Aˣ) : A) := by rw [one_sub_circleOp, sub_sub_cancel]
        _ = 1 - (u : A) * ((u⁻¹ : Aˣ) : A) := by rw [← hu]
        _ = 0 := by rw [Units.mul_inv, sub_self]

/-- **Jacobson's symmetry lemma**: in any noncommutative ring, `1 - a * b` is a unit iff
`1 - b * a` is a unit, with explicit inverse `1 + b * (1 - a * b)⁻¹ * a`. -/
theorem isUnit_one_sub_mul_comm (a b : A) :
    IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) := by
  suffices h : ∀ x y : A, IsUnit (1 - x * y) → IsUnit (1 - y * x) from
    ⟨h a b, h b a⟩
  rintro x y ⟨u, hu⟩
  let w : A := 1 + y * (u⁻¹ : Aˣ) * x
  have hwu : (1 - x * y) * (u⁻¹ : Aˣ) = 1 := by rw [← hu, Units.mul_inv]
  have huw : (u⁻¹ : Aˣ) * (1 - x * y) = 1 := by rw [← hu, Units.inv_mul]
  have h1 : (1 - y * x) * w = 1 := by
    calc (1 - y * x) * (1 + y * (u⁻¹ : Aˣ) * x)
        = 1 - y * x + y * ((1 - x * y) * (u⁻¹ : Aˣ)) * x := by noncomm_ring
      _ = 1 - y * x + y * 1 * x := by rw [hwu]
      _ = 1 := by noncomm_ring
  have h2 : w * (1 - y * x) = 1 := by
    calc (1 + y * (u⁻¹ : Aˣ) * x) * (1 - y * x)
        = 1 - y * x + y * ((u⁻¹ : Aˣ) * (1 - x * y)) * x := by noncomm_ring
      _ = 1 - y * x + y * 1 * x := by rw [huw]
      _ = 1 := by noncomm_ring
  exact ⟨⟨1 - y * x, w, h1, h2⟩, rfl⟩

theorem isQuasiregular_mul_comm (a b : A) :
    IsQuasiregular (a * b) ↔ IsQuasiregular (b * a) := by
  rw [isQuasiregular_iff_isUnit, isQuasiregular_iff_isUnit, isUnit_one_sub_mul_comm]

end CircleOperation

section JacobsonRadicalDef

variable {A : Type*} [Ring A]

/-- Helper: if `1 - r * x` has a left inverse for every `r : A`, then `1 - r * x` is a
two-sided unit for every `r : A`. -/
private lemma isUnit_one_sub_mul_of_forall_left_inv {x : A}
    (h : ∀ r : A, ∃ y : A, y * (1 - r * x) = 1) (r : A) :
    IsUnit (1 - r * x) := by
  obtain ⟨y, hy⟩ := h r
  have hy_sub : y = 1 + y * r * x := by
    calc y = y * (1 - r * x) + y * r * x := by noncomm_ring
      _ = 1 + y * r * x := by rw [hy]
  obtain ⟨z, hz⟩ := h (-y * r)
  have hzy : z * y = 1 := by
    have h_eq : 1 - (-y * r) * x = y := by
      calc 1 - (-y * r) * x = 1 + y * r * x := by noncomm_ring
        _ = y := hy_sub.symm
    rw [← h_eq]
    exact hz
  have hxy : (1 - r * x) * y = 1 := by
    calc (1 - r * x) * y = (z * y) * ((1 - r * x) * y) := by rw [hzy, one_mul]
      _ = z * (y * (1 - r * x)) * y := by noncomm_ring
      _ = z * 1 * y := by rw [hy]
      _ = z * y := by noncomm_ring
      _ = 1 := hzy
  exact ⟨⟨1 - r * x, y, hxy, hy⟩, rfl⟩

/-- **The Jacobson radical** `jacobsonRadical A` as a genuine `TwoSidedIdeal A`,
characterized by `x ∈ jacobsonRadical A ↔ ∀ r : A, ∃ y : A, y * (1 - r * x) = 1`. -/
def jacobsonRadical (A : Type*) [Ring A] : TwoSidedIdeal A :=
  TwoSidedIdeal.mk'
    {x : A | ∀ r : A, ∃ y : A, y * (1 - r * x) = 1}
    (fun r => ⟨1, by simp⟩)
    (fun {x₁ x₂} hx₁ hx₂ r => by
      have hu₁ : IsUnit (1 - r * x₁) := isUnit_one_sub_mul_of_forall_left_inv hx₁ r
      rcases hu₁ with ⟨u, hu⟩
      have hu_inv : (u⁻¹ : Aˣ) * (1 - r * x₁) = 1 := by rw [← hu, Units.inv_mul]
      have hu_rinv : (1 - r * x₁) * (u⁻¹ : Aˣ) = 1 := by rw [← hu, Units.mul_inv]
      obtain ⟨v, hv⟩ := hx₂ ((u⁻¹ : Aˣ) * r)
      refine ⟨v * (u⁻¹ : Aˣ), ?_⟩
      calc v * (u⁻¹ : Aˣ) * (1 - r * (x₁ + x₂))
          = v * ((u⁻¹ : Aˣ) * (1 - r * x₁) - ((u⁻¹ : Aˣ) * r) * x₂) := by noncomm_ring
        _ = v * (1 - ((u⁻¹ : Aˣ) * r) * x₂) := by rw [hu_inv]
        _ = 1 := hv)
    (fun {x} hx r => by
      obtain ⟨y, hy⟩ := hx (-r)
      refine ⟨y, ?_⟩
      calc y * (1 - r * (-x)) = y * (1 - (-r) * x) := by noncomm_ring
        _ = 1 := hy)
    (fun a {x} hx r => by
      obtain ⟨y, hy⟩ := hx (r * a)
      refine ⟨y, ?_⟩
      calc y * (1 - r * (a * x)) = y * (1 - (r * a) * x) := by noncomm_ring
        _ = 1 := hy)
    (fun {x} b hx r => by
      have hu : IsUnit (1 - (b * r) * x) := isUnit_one_sub_mul_of_forall_left_inv hx (b * r)
      have huv : IsUnit (1 - r * (x * b)) := by
        rw [show (1 : A) - r * (x * b) = 1 - (r * x) * b by noncomm_ring,
          isUnit_one_sub_mul_comm]
        rw [show (1 : A) - b * (r * x) = 1 - (b * r) * x by noncomm_ring]
        exact hu
      rcases huv with ⟨u, hu'⟩
      exact ⟨(u⁻¹ : Aˣ), by rw [← hu', Units.inv_mul]⟩)

lemma mem_jacobsonRadical_iff_forall_left_inv {x : A} :
    x ∈ jacobsonRadical A ↔ ∀ r : A, ∃ y : A, y * (1 - r * x) = 1 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem mem_jacobsonRadical_iff_isUnit_left {x : A} :
    x ∈ jacobsonRadical A ↔ ∀ r : A, IsUnit (1 - r * x) := by
  rw [mem_jacobsonRadical_iff_forall_left_inv]
  constructor
  · intro h r
    exact isUnit_one_sub_mul_of_forall_left_inv h r
  · intro h r
    rcases h r with ⟨u, hu⟩
    exact ⟨(u⁻¹ : Aˣ), by rw [← hu, Units.inv_mul]⟩

theorem mem_jacobsonRadical_iff_isUnit_right {x : A} :
    x ∈ jacobsonRadical A ↔ ∀ r : A, IsUnit (1 - x * r) := by
  rw [mem_jacobsonRadical_iff_isUnit_left]
  exact forall_congr' fun r => (isUnit_one_sub_mul_comm r x)

theorem mem_jacobsonRadical_iff_isUnit_twoSided {x : A} :
    x ∈ jacobsonRadical A ↔ ∀ r s : A, IsUnit (1 - r * x * s) := by
  rw [mem_jacobsonRadical_iff_isUnit_left]
  constructor
  · intro h r s
    have hrs : IsUnit (1 - (s * r) * x) := h (s * r)
    rw [show (1 : A) - r * x * s = 1 - (r * x) * s by noncomm_ring, isUnit_one_sub_mul_comm,
      show (1 : A) - s * (r * x) = 1 - (s * r) * x by noncomm_ring]
    exact hrs
  · intro h r
    simpa [mul_one] using h r 1

theorem isUnit_one_sub_of_mem_jacobsonRadical {x : A} (hx : x ∈ jacobsonRadical A) :
    IsUnit (1 - x) := by
  simpa using (mem_jacobsonRadical_iff_isUnit_left.mp hx) 1

theorem isQuasiregular_of_mem_jacobsonRadical {x : A} (hx : x ∈ jacobsonRadical A) :
    IsQuasiregular x :=
  (isQuasiregular_iff_isUnit x).mpr (isUnit_one_sub_of_mem_jacobsonRadical hx)

/-- Any two-sided ideal whose elements are all left quasiregular lies in `jacobsonRadical A`. -/
theorem le_jacobsonRadical_of_quasiregular (I : TwoSidedIdeal A)
    (hI : ∀ x ∈ I, IsLeftQuasiregular x) : I ≤ jacobsonRadical A := by
  intro x hx
  rw [mem_jacobsonRadical_iff_forall_left_inv]
  intro r
  exact (isLeftQuasiregular_iff_exists_left_inv (r * x)).mp (hI (r * x) (I.mul_mem_left r x hx))

/-- The Jacobson radical contains no nonzero idempotents. -/
theorem eq_zero_of_isIdempotent_mem_jacobsonRadical {e : A}
    (he : e * e = e) (hx : e ∈ jacobsonRadical A) : e = 0 := by
  rcases isUnit_one_sub_of_mem_jacobsonRadical hx with ⟨u, hu⟩
  have hmul : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [he, sub_self]
  calc e = 1 * e := (one_mul e).symm
    _ = ((u⁻¹ : Aˣ) * (1 - e)) * e := by rw [← hu, Units.inv_mul]
    _ = (u⁻¹ : Aˣ) * ((1 - e) * e) := by noncomm_ring
    _ = (u⁻¹ : Aˣ) * 0 := by rw [hmul]
    _ = 0 := mul_zero _

/-- Every nilpotent element `x` generating a nil two-sided ideal `TwoSidedIdeal.span {x}` —
in particular every element satisfying `∀ r, IsNilpotent (r * x)` — lies in `jacobsonRadical A`. -/
theorem mem_jacobsonRadical_of_forall_isNilpotent {x : A}
    (hx : ∀ r : A, IsNilpotent (r * x)) : x ∈ jacobsonRadical A := by
  rw [mem_jacobsonRadical_iff_isUnit_left]
  intro r
  exact IsNilpotent.isUnit_one_sub (hx r)

/-- Every nil two-sided ideal lies inside the Jacobson radical. -/
theorem le_jacobsonRadical_of_nil (I : TwoSidedIdeal A)
    (hI : ∀ x ∈ I, IsNilpotent x) : I ≤ jacobsonRadical A := by
  intro x hx
  exact mem_jacobsonRadical_of_forall_isNilpotent fun r => hI (r * x) (I.mul_mem_left r x hx)

end JacobsonRadicalDef

section MaximalIdealsBridge

variable {A : Type*} [Ring A]

/-- **Maximal left ideal characterization of the Jacobson radical** in any noncommutative ring:
`x ∈ jacobsonRadical A` iff `x` belongs to every maximal left ideal `L : Ideal A`. -/
theorem mem_jacobsonRadical_iff_forall_isMaximal_leftIdeal {x : A} :
    x ∈ jacobsonRadical A ↔ ∀ L : Ideal A, L.IsMaximal → x ∈ L := by
  rw [mem_jacobsonRadical_iff_forall_left_inv]
  constructor
  · intro hx L hL
    by_contra hxL
    have htop : Ideal.span ({x} : Set A) ⊔ L = ⊤ := by
      by_contra hne
      have heq : L = Ideal.span ({x} : Set A) ⊔ L := hL.eq_of_le hne le_sup_right
      have hx_in_sup : x ∈ Ideal.span ({x} : Set A) ⊔ L :=
        (le_sup_left : Ideal.span ({x} : Set A) ≤ _) (Ideal.mem_span_singleton_self x)
      exact hxL (heq ▸ hx_in_sup)
    have h1 : (1 : A) ∈ Ideal.span ({x} : Set A) ⊔ L := htop ▸ Submodule.mem_top
    obtain ⟨r, b, hbL, hrb⟩ := Ideal.mem_span_singleton_sup.mp h1
    obtain ⟨y, hy⟩ := hx r
    have h1_sub : 1 - r * x ∈ L := by
      have : 1 - r * x = b := by
        calc 1 - r * x = (r * x + b) - r * x := by rw [hrb]
          _ = b := by noncomm_ring
      rw [this]
      exact hbL
    have h1L : (1 : A) ∈ L := by
      rw [← hy]
      exact L.smul_mem y h1_sub
    exact hL.ne_top ((Ideal.eq_top_iff_one L).mpr h1L)
  · intro hx r
    by_contra hno
    have hspan_ne_top : Ideal.span ({1 - r * x} : Set A) ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ Ideal.span ({1 - r * x} : Set A) := htop ▸ Submodule.mem_top
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
      exact hno ⟨y, hy⟩
    obtain ⟨L, hLmax, hLle⟩ := Ideal.exists_le_maximal _ hspan_ne_top
    have h1subL : 1 - r * x ∈ L := hLle (Ideal.mem_span_singleton_self (1 - r * x))
    have hxL : x ∈ L := hx L hLmax
    have hrxL : r * x ∈ L := L.smul_mem r hxL
    have h1_eq : (1 : A) = (1 - r * x) + r * x := by noncomm_ring
    have h1L : (1 : A) ∈ L := h1_eq ▸ L.add_mem h1subL hrxL
    exact hLmax.ne_top ((Ideal.eq_top_iff_one L).mpr h1L)

/-- Every maximal proper two-sided ideal of `A` contains `jacobsonRadical A`. -/
theorem jacobsonRadical_le_of_isMaximal_twoSided {M : TwoSidedIdeal A}
    (hmax : Maximal (· ≠ (⊤ : TwoSidedIdeal A)) M) : jacobsonRadical A ≤ M := by
  intro x hx
  by_contra hxM
  have htop : M ⊔ TwoSidedIdeal.span ({x} : Set A) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    exact hxM (heq ▸ TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span (Set.mem_singleton x)))
  have h1 : (1 : A) ∈ M ⊔ TwoSidedIdeal.span ({x} : Set A) := htop ▸ TwoSidedIdeal.mem_top A
  rw [TwoSidedIdeal.mem_sup] at h1
  rcases h1 with ⟨m, hm, s, hs, hms⟩
  have hspan_le : TwoSidedIdeal.span ({x} : Set A) ≤ jacobsonRadical A :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hsJ : s ∈ jacobsonRadical A := hspan_le hs
  have hu : IsUnit m := by
    have hm_eq : m = 1 - s := by
      calc m = (m + s) - s := by noncomm_ring
        _ = 1 - s := by rw [hms]
    rw [hm_eq]
    exact isUnit_one_sub_of_mem_jacobsonRadical hsJ
  rcases hu with ⟨u, hu'⟩
  have h1M : (1 : A) ∈ M := by
    have h1_eq : (1 : A) = (u⁻¹ : Aˣ) * m := by
      rw [← hu', Units.inv_mul]
    rw [h1_eq]
    exact M.mul_mem_left _ m hm
  exact hmax.prop ((TwoSidedIdeal.one_mem_iff M).mp h1M)

/-- In `NoncommSpec A`, the hull-kernel intersection (kernel) of all closed points contains
the Jacobson radical. -/
theorem jacobsonRadical_le_ker_closedPoints :
    jacobsonRadical A ≤
      InfoGeometry.Topology.NoncommHullKernel.ker
        {P : NoncommSpec A | IsClosed ({P} : Set (NoncommSpec A))} := by
  intro x hx
  rw [InfoGeometry.Topology.NoncommHullKernel.mem_ker]
  intro P hP
  have hmax : Maximal (· ≠ (⊤ : TwoSidedIdeal A)) P.asIdeal :=
    (isClosed_singleton_iff_maximal P).mp hP
  exact jacobsonRadical_le_of_isMaximal_twoSided hmax hx

end MaximalIdealsBridge

section CornerAndQuotient

variable {A : Type*} [Ring A]

/-- **Peirce–Jacobson corner theorem**: for any idempotent `e` in an arbitrary noncommutative
ring `A`, `J(e A e) = e J(A) e = J(A) ∩ CornerRing e he`. -/
theorem mem_jacobsonRadical_cornerRing_iff (e : A) (he : e * e = e) (x : CornerRing e he) :
    x ∈ jacobsonRadical (CornerRing e he) ↔ x.val ∈ jacobsonRadical A := by
  rw [mem_jacobsonRadical_iff_forall_left_inv, mem_jacobsonRadical_iff_forall_left_inv]
  constructor
  · intro hx r
    let r₀ : CornerRing e he := ⟨e * r * e, by
      calc e * (e * r * e) * e = (e * e) * r * (e * e) := by noncomm_ring
        _ = e * r * e := by rw [he]⟩
    obtain ⟨y, hy⟩ := hx r₀
    have hy_val : y.val * (1 - r * x.val) = e := by
      have hy_eq : y.val * (e - (e * r * e) * x.val) = e := congrArg CornerRing.val hy
      calc y.val * (1 - r * x.val)
          = y.val - y.val * r * x.val := by noncomm_ring
        _ = y.val * e - (y.val * e) * r * (e * x.val) := by
              rw [y.right_idem, x.left_idem]
        _ = y.val * (e - (e * r * e) * x.val) := by noncomm_ring
        _ = e := hy_eq
    refine ⟨(1 - e) + y.val + (1 - e) * r * x.val * y.val, ?_⟩
    calc ((1 - e) + y.val + (1 - e) * r * x.val * y.val) * (1 - r * x.val)
        = (1 - e) * (1 - r * x.val) + y.val * (1 - r * x.val) +
            (1 - e) * r * x.val * (y.val * (1 - r * x.val)) := by noncomm_ring
      _ = (1 - e) * (1 - r * x.val) + e + (1 - e) * r * x.val * e := by rw [hy_val]
      _ = (1 - e) - (1 - e) * r * x.val + e + (1 - e) * r * (x.val * e) := by noncomm_ring
      _ = (1 - e) - (1 - e) * r * x.val + e + (1 - e) * r * x.val := by rw [x.right_idem]
      _ = 1 := by noncomm_ring
  · intro hx r
    have hu : IsUnit (1 - r.val * x.val) :=
      isUnit_one_sub_mul_of_forall_left_inv hx r.val
    rcases hu with ⟨u, hu'⟩
    have hu_inv : (u⁻¹ : Aˣ) * (1 - r.val * x.val) = 1 := by rw [← hu', Units.inv_mul]
    have hcomm_e : e * (1 - r.val * x.val) = (1 - r.val * x.val) * e := by
      calc e * (1 - r.val * x.val) = e - (e * r.val) * x.val := by noncomm_ring
        _ = e - r.val * x.val := by rw [r.left_idem]
        _ = e - r.val * (x.val * e) := by rw [x.right_idem]
        _ = (1 - r.val * x.val) * e := by noncomm_ring
    let y : CornerRing e he := ⟨e * (u⁻¹ : Aˣ) * e, by
      calc e * (e * (u⁻¹ : Aˣ) * e) * e = (e * e) * (u⁻¹ : Aˣ) * (e * e) := by noncomm_ring
        _ = e * (u⁻¹ : Aˣ) * e := by rw [he]⟩
    refine ⟨y, ?_⟩
    ext
    change (e * (u⁻¹ : Aˣ) * e) * (e - r.val * x.val) = e
    calc (e * (u⁻¹ : Aˣ) * e) * (e - r.val * x.val)
        = e * (u⁻¹ : Aˣ) * ((e * e) - e * r.val * x.val) := by noncomm_ring
      _ = e * (u⁻¹ : Aˣ) * (e * 1 - (e * r.val) * x.val) := by rw [he, mul_one, r.left_idem]
      _ = e * (u⁻¹ : Aˣ) * (e * (1 - r.val * x.val)) := by noncomm_ring
      _ = e * (u⁻¹ : Aˣ) * ((1 - r.val * x.val) * e) := by rw [hcomm_e]
      _ = e * ((u⁻¹ : Aˣ) * (1 - r.val * x.val)) * e := by noncomm_ring
      _ = e * 1 * e := by rw [hu_inv]
      _ = e := by rw [mul_one, he]

/-- **Semiprimitivity of `A / J(A)`**: the Jacobson radical of the quotient ring
`A ⧸ jacobsonRadical A` is zero (`⊥`). -/
theorem jacobsonRadical_quotient_eq_bot (A : Type*) [Ring A] :
    jacobsonRadical (jacobsonRadical A).ringCon.Quotient = ⊥ := by
  rw [eq_bot_iff]
  intro qbar hqbar
  obtain ⟨x, rfl⟩ := show ∃ x : A, (jacobsonRadical A).ringCon.mk' x = qbar from
    Quotient.exists_rep qbar
  rw [TwoSidedIdeal.mem_bot]
  suffices hxJ : x ∈ jacobsonRadical A by
    rw [← TwoSidedIdeal.ker_ringCon_mk' (jacobsonRadical A), TwoSidedIdeal.mem_ker] at hxJ
    exact hxJ
  rw [mem_jacobsonRadical_iff_forall_left_inv]
  intro r
  rw [mem_jacobsonRadical_iff_forall_left_inv] at hqbar
  obtain ⟨ybar, hybar⟩ := hqbar ((jacobsonRadical A).ringCon.mk' r)
  obtain ⟨y, rfl⟩ := show ∃ y : A, (jacobsonRadical A).ringCon.mk' y = ybar from
    Quotient.exists_rep ybar
  have hker : 1 - y * (1 - r * x) ∈ jacobsonRadical A := by
    rw [← TwoSidedIdeal.ker_ringCon_mk' (jacobsonRadical A), TwoSidedIdeal.mem_ker,
      map_sub, map_one, map_mul, map_sub, map_one, map_mul]
    have hy_eq : ((jacobsonRadical A).ringCon.mk' y) *
        (1 - (jacobsonRadical A).ringCon.mk' r * (jacobsonRadical A).ringCon.mk' x) = 1 := hybar
    rw [hy_eq, sub_self]
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_mem_jacobsonRadical hker
  have hwinv : (w⁻¹ : Aˣ) * (1 - (1 - y * (1 - r * x))) = 1 := by
    rw [← hw, Units.inv_mul]
  refine ⟨(w⁻¹ : Aˣ) * y, ?_⟩
  calc ((w⁻¹ : Aˣ) * y) * (1 - r * x)
      = (w⁻¹ : Aˣ) * (1 - (1 - y * (1 - r * x))) := by noncomm_ring
    _ = 1 := hwinv

end CornerAndQuotient

end InfoGeometry.Algebraic.NoncommJacobson
