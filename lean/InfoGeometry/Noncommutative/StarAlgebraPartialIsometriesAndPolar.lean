/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative *-Algebra Partial Isometries, Projection Order, and Cayley Transform

This module extends `IdempotentEquivalenceKTheory` (which defines `IsProj` and `MvNEquiv`)
to **partial isometries, projection lattices, Halmos commutator laws, and the unitary
Cayley transform** over an arbitrary noncommutative `*-ring` `[Ring A] [StarRing A]`:

1. **Partial Isometries, Isometries, Coisometries, and Unitaries**:
   - `IsPartialIsometry v : Prop := v * star v * v = v`
   - Equivalence under involution (`isPartialIsometry_star_iff`), construction of range
     and source star-projections (`rangeProj_isProj`, `sourceProj_isProj`), and the standard
     criterion `IsPartialIsometry v ↔ IsProj (star v * v) ∧ v * (star v * v) = v`.
   - Equivalence `v` realizes `MvNEquiv (star v * v) (v * star v)`.
2. **Projection Partial Order (`ProjLe p q`) & Orthogonal Decomposition**:
   - `ProjLe p q` (`IsProj p ∧ IsProj q ∧ p * q = p`), symmetry `p * q = p ↔ q * p = p`,
     reflexivity, antisymmetry, transitivity.
   - Projection difference `q - p` is a star-projection (`proj_sub_isProj`) orthogonal to `p`,
     and orthogonal sum `p * q = 0 → IsProj (p + q)`.
3. **Halmos Two-Projection Commutator Identities**:
   - For any two star-projections `p, q`, `(p - q)^2` commutes with both `p` and `q`, and
     `(1 - p - q)^2` commutes with both `p` and `q`.
4. **Noncommutative Unitary Cayley Transform**:
   - For any skew-adjoint element `star x = -x` with `IsUnit (1 - x)`, its Cayley
     transform `(1 + x) * (1 - x)⁻¹` is two-sided unitary (`cayleyTransform_isUnitary`).
-/

namespace InfoGeometry.Noncommutative.StarAlgebraPartialIsometriesAndPolar

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory

section PartialIsometries

variable {A : Type*} [Ring A] [StarRing A]

/-- A partial isometry `v` in a noncommutative `*-ring`: `v * v* * v = v`. -/
def IsPartialIsometry (v : A) : Prop :=
  v * star v * v = v

/-- An isometry `v` satisfies `v* * v = 1`. -/
def IsIsometry (v : A) : Prop :=
  star v * v = 1

/-- A coisometry `v` satisfies `v * v* = 1`. -/
def IsCoisometry (v : A) : Prop :=
  v * star v = 1

/-- A unitary `u` satisfies `u* * u = 1 ∧ u * u* = 1`. -/
def IsStarUnitary (u : A) : Prop :=
  star u * u = 1 ∧ u * star u = 1

theorem isPartialIsometry_star_iff (v : A) :
    IsPartialIsometry v ↔ IsPartialIsometry (star v) := by
  unfold IsPartialIsometry
  constructor
  · intro h
    calc
      star v * star (star v) * star v = star (v * star v * v) := by
        simp [star_mul, mul_assoc]
      _ = star v := by rw [h]
  · intro h
    have h1 : star (star v * star (star v) * star v) = star (star v) := by rw [h]
    simpa [star_mul, star_star, mul_assoc] using h1

theorem sourceProj_isProj {v : A} (hv : IsPartialIsometry v) :
    IsProj (star v * v) := by
  refine ⟨?_, ?_⟩
  · calc
      (star v * v) * (star v * v) = star v * (v * star v * v) := by noncomm_ring
      _ = star v * v := by rw [hv]
  · simp [star_mul, star_star]

theorem rangeProj_isProj {v : A} (hv : IsPartialIsometry v) :
    IsProj (v * star v) := by
  refine ⟨?_, ?_⟩
  · calc
      (v * star v) * (v * star v) = (v * star v * v) * star v := by noncomm_ring
      _ = v * star v := by rw [hv]
  · simp [star_mul, star_star]

/-- Characterization of partial isometries via their source projection and right support. -/
theorem isPartialIsometry_iff_sourceProj_mul (v : A) :
    IsPartialIsometry v ↔ IsProj (star v * v) ∧ v * (star v * v) = v := by
  constructor
  · intro hv
    refine ⟨sourceProj_isProj hv, ?_⟩
    exact (mul_assoc v (star v) v).symm.trans hv
  · rintro ⟨_, hmul⟩
    unfold IsPartialIsometry
    rw [mul_assoc, hmul]

theorem isPartialIsometry_source_mvnEquiv_range {v : A} (hv : IsPartialIsometry v) :
    MvNEquiv (star v * v) (v * star v) := by
  refine ⟨v, rfl, rfl, ?_⟩
  calc
    (v * star v) * v * (star v * v) = (v * star v * v) * (star v * v) := by noncomm_ring
    _ = v * (star v * v) := by rw [hv]
    _ = v * star v * v := (mul_assoc _ _ _).symm
    _ = v := hv

theorem isIsometry_isPartialIsometry {v : A} (hv : IsIsometry v) :
    IsPartialIsometry v := by
  unfold IsPartialIsometry
  rw [mul_assoc, hv, mul_one]

theorem isCoisometry_isPartialIsometry {v : A} (hv : IsCoisometry v) :
    IsPartialIsometry v := by
  unfold IsPartialIsometry
  rw [hv, one_mul]

theorem isStarUnitary_mul {u₁ u₂ : A}
    (h₁ : IsStarUnitary u₁) (h₂ : IsStarUnitary u₂) :
    IsStarUnitary (u₁ * u₂) := by
  refine ⟨?_, ?_⟩
  · calc
      star (u₁ * u₂) * (u₁ * u₂) = star u₂ * (star u₁ * u₁) * u₂ := by
        rw [star_mul]; noncomm_ring
      _ = star u₂ * u₂ := by rw [h₁.1]; noncomm_ring
      _ = 1 := h₂.1
  · calc
      (u₁ * u₂) * star (u₁ * u₂) = u₁ * (u₂ * star u₂) * star u₁ := by
        rw [star_mul]; noncomm_ring
      _ = u₁ * star u₁ := by rw [h₂.2]; noncomm_ring
      _ = 1 := h₁.2

theorem isStarUnitary_star {u : A} (hu : IsStarUnitary u) : IsStarUnitary (star u) :=
  ⟨by simpa [star_star] using hu.2, by simpa [star_star] using hu.1⟩

theorem isPartialIsometry_conj_unitary {v u : A}
    (hv : IsPartialIsometry v) (hu : IsStarUnitary u) :
    IsPartialIsometry (u * v * star u) := by
  unfold IsPartialIsometry at hv ⊢
  calc
    (u * v * star u) * star (u * v * star u) * (u * v * star u)
        = (u * v * star u) * (star (star u) * star v * star u) * (u * v * star u) := by
            simp [star_mul, mul_assoc]
    _ = u * v * (star u * u) * star v * (star u * u) * v * star u := by
            rw [star_star]; noncomm_ring
    _ = u * (v * star v * v) * star u := by rw [hu.1]; noncomm_ring
    _ = u * v * star u := by rw [hv]

end PartialIsometries

section ProjectionOrderAndHalmos

variable {A : Type*} [Ring A] [StarRing A]

/-- Partial order on star-projections: `p ≤ q` iff `p` and `q` are projections and `p * q = p`. -/
def ProjLe (p q : A) : Prop :=
  IsProj p ∧ IsProj q ∧ p * q = p

theorem proj_mul_eq_iff_symm {p q : A} (hp : IsProj p) (hq : IsProj q) :
    p * q = p ↔ q * p = p := by
  constructor
  · intro h
    calc
      q * p = star q * star p := by rw [hp.2, hq.2]
      _ = star (p * q) := (star_mul p q).symm
      _ = star p := by rw [h]
      _ = p := hp.2
  · intro h
    calc
      p * q = star p * star q := by rw [hp.2, hq.2]
      _ = star (q * p) := (star_mul q p).symm
      _ = star p := by rw [h]
      _ = p := hp.2

theorem projLe_refl {p : A} (hp : IsProj p) : ProjLe p p :=
  ⟨hp, hp, hp.1⟩

theorem projLe_antisymm {p q : A} (hpq : ProjLe p q) (hqp : ProjLe q p) : p = q := by
  have h1 : q * p = p := (proj_mul_eq_iff_symm hpq.1 hpq.2.1).mp hpq.2.2
  calc
    p = q * p := h1.symm
    _ = q := hqp.2.2

theorem projLe_trans {p q r : A} (hpq : ProjLe p q) (hqr : ProjLe q r) : ProjLe p r := by
  refine ⟨hpq.1, hqr.2.1, ?_⟩
  calc
    p * r = (p * q) * r := by rw [hpq.2.2]
    _ = p * (q * r) := mul_assoc _ _ _
    _ = p * q := by rw [hqr.2.2]
    _ = p := hpq.2.2

theorem proj_sub_isProj {p q : A} (hle : ProjLe p q) : IsProj (q - p) := by
  rcases hle with ⟨hp, hq, hpq⟩
  have hqp : q * p = p := (proj_mul_eq_iff_symm hp hq).mp hpq
  refine ⟨?_, ?_⟩
  · calc
      (q - p) * (q - p) = q * q - q * p - p * q + p * p := by noncomm_ring
      _ = q - p - p + p := by rw [hq.1, hqp, hpq, hp.1]
      _ = q - p := by noncomm_ring
  · rw [star_sub, hq.2, hp.2]

theorem proj_sub_mul_left {p q : A} (hle : ProjLe p q) : p * (q - p) = 0 := by
  rw [mul_sub, hle.2.2, hle.1.1, sub_self]

theorem proj_sub_mul_right {p q : A} (hle : ProjLe p q) : (q - p) * p = 0 := by
  have hqp : q * p = p := (proj_mul_eq_iff_symm hle.1 hle.2.1).mp hle.2.2
  rw [sub_mul, hqp, hle.1.1, sub_self]

theorem proj_add_isProj_of_mul_zero {p q : A}
    (hp : IsProj p) (hq : IsProj q) (horth : p * q = 0) :
    IsProj (p + q) := by
  have hqp : q * p = 0 := by
    calc
      q * p = star q * star p := by rw [hp.2, hq.2]
      _ = star (p * q) := (star_mul p q).symm
      _ = 0 := by rw [horth, star_zero]
  refine ⟨?_, ?_⟩
  · calc
      (p + q) * (p + q) = p * p + p * q + q * p + q * q := by noncomm_ring
      _ = p + 0 + 0 + q := by rw [hp.1, horth, hqp, hq.1]
      _ = p + q := by rw [add_zero, add_zero]
  · rw [star_add, hp.2, hq.2]

theorem projLe_one {p : A} (hp : IsProj p) : ProjLe p 1 :=
  ⟨hp, ⟨one_mul 1, star_one A⟩, mul_one p⟩

theorem zero_projLe {p : A} (hp : IsProj p) : ProjLe 0 p :=
  ⟨⟨zero_mul 0, star_zero A⟩, hp, zero_mul p⟩

end ProjectionOrderAndHalmos

section HalmosIdempotentLaws

variable {A : Type*} [Ring A]

/-- **Halmos Two-Projection Commutator Law**: `(p - q)²` commutes with `p` for any
two idempotents `p, q`. -/
theorem proj_sub_sq_comm_left {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    (p - q) ^ 2 * p = p * (p - q) ^ 2 := by
  rw [sq]
  calc
    (p - q) * (p - q) * p = (p * p - p * q - q * p + q * q) * p := by noncomm_ring
    _ = (p - p * q - q * p + q) * p := by rw [hp, hq]
    _ = p * p - p * q * p - q * (p * p) + q * p := by noncomm_ring
    _ = p - p * q * p := by rw [hp]; noncomm_ring
    _ = p * p - p * q * p - (p * p) * q + p * q := by rw [hp]; noncomm_ring
    _ = p * (p - p * q - q * p + q) := by noncomm_ring
    _ = p * ((p * p - p * q - q * p + q * q)) := by rw [hp, hq]
    _ = p * ((p - q) * (p - q)) := by noncomm_ring

theorem proj_sub_sq_comm_right {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    (p - q) ^ 2 * q = q * (p - q) ^ 2 := by
  have h := proj_sub_sq_comm_left hq hp
  have heq : (q - p) ^ 2 = (p - q) ^ 2 := by
    rw [sq, sq]; noncomm_ring
  rw [heq] at h
  exact h

/-- Complementary Halmos law: `(1 - p - q)²` commutes with both `p` and `q`. -/
theorem proj_one_sub_add_sq_comm_left {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    (1 - p - q) ^ 2 * p = p * (1 - p - q) ^ 2 := by
  have hleft : (1 - p - q) * p = -(q * p) := by
    calc
      (1 - p - q) * p = p - p * p - q * p := by noncomm_ring
      _ = -(q * p) := by rw [hp]; noncomm_ring
  have hright : p * (1 - p - q) = -(p * q) := by
    calc
      p * (1 - p - q) = p - p * p - p * q := by noncomm_ring
      _ = -(p * q) := by rw [hp]; noncomm_ring
  rw [sq]
  calc
    (1 - p - q) * (1 - p - q) * p
        = (1 - p - q) * ((1 - p - q) * p) := mul_assoc _ _ _
    _ = (1 - p - q) * (-(q * p)) := by rw [hleft]
    _ = -(q * p) + p * q * p + q * q * p := by noncomm_ring
    _ = p * q * p := by rw [hq]; noncomm_ring
    _ = -(p * q) + p * q * p + p * (q * q) := by rw [hq]; noncomm_ring
    _ = (-(p * q)) * (1 - p - q) := by noncomm_ring
    _ = (p * (1 - p - q)) * (1 - p - q) := by rw [hright]
    _ = p * ((1 - p - q) * (1 - p - q)) := mul_assoc _ _ _

end HalmosIdempotentLaws

section UnitaryCayleyTransform

variable {A : Type*} [Ring A] [StarRing A]

/-- **Noncommutative Cayley Transform**: for any skew-adjoint element `star x = -x` such
that `1 - x` is a unit (`u : Aˣ`, `(u : A) = 1 - x`), `(1 + x) * u⁻¹` is a two-sided
unitary in `A`. -/
theorem cayleyTransform_isStarUnitary {x : A} (hx : star x = -x)
    {u : Aˣ} (hu : (u : A) = 1 - x) :
    IsStarUnitary ((1 + x) * (↑u⁻¹ : A)) := by
  have h1x_comm_uinv : (1 + x) * (↑u⁻¹ : A) = (↑u⁻¹ : A) * (1 + x) := by
    have h1 : (1 + x) * (1 - x) = (1 - x) * (1 + x) := by noncomm_ring
    calc
      (1 + x) * (↑u⁻¹ : A)
          = ((↑u⁻¹ : A) * (u : A)) * ((1 + x) * (↑u⁻¹ : A)) := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * ((1 - x) * (1 + x)) * (↑u⁻¹ : A) := by rw [hu]; noncomm_ring
      _ = (↑u⁻¹ : A) * ((1 + x) * (1 - x)) * (↑u⁻¹ : A) := by rw [← h1]
      _ = (↑u⁻¹ : A) * (1 + x) * ((u : A) * (↑u⁻¹ : A)) := by rw [← hu]; noncomm_ring
      _ = (↑u⁻¹ : A) * (1 + x) := by rw [u.mul_inv, mul_one]
  have hustar : star (u : A) = 1 + x := by
    rw [hu, star_sub, star_one, hx, sub_neg_eq_add]
  have hstar_uinv : star (↑u⁻¹ : A) * (1 + x) = 1 := by
    calc
      star (↑u⁻¹ : A) * (1 + x) = star (↑u⁻¹ : A) * star (u : A) := by rw [hustar]
      _ = star ((u : A) * (↑u⁻¹ : A)) := (star_mul _ _).symm
      _ = 1 := by rw [u.mul_inv, star_one]
  have hstar_uinv_right : (1 + x) * star (↑u⁻¹ : A) = 1 := by
    calc
      (1 + x) * star (↑u⁻¹ : A) = star (u : A) * star (↑u⁻¹ : A) := by rw [hustar]
      _ = star ((↑u⁻¹ : A) * (u : A)) := (star_mul _ _).symm
      _ = 1 := by rw [u.inv_mul, star_one]
  have hstar_one_add : star (1 + x) = (u : A) := by
    rw [star_add, star_one, hx, hu, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · calc
      star ((1 + x) * (↑u⁻¹ : A)) * ((1 + x) * (↑u⁻¹ : A))
          = (star (↑u⁻¹ : A) * star (1 + x)) * ((1 + x) * (↑u⁻¹ : A)) := by rw [star_mul]
      _ = (star (↑u⁻¹ : A) * (u : A)) * ((↑u⁻¹ : A) * (1 + x)) := by
            rw [hstar_one_add, h1x_comm_uinv]
      _ = star (↑u⁻¹ : A) * ((u : A) * (↑u⁻¹ : A)) * (1 + x) := by noncomm_ring
      _ = star (↑u⁻¹ : A) * (1 + x) := by rw [u.mul_inv, mul_one]
      _ = 1 := hstar_uinv
  · have hcomm : (1 + x) * (u : A) = (u : A) * (1 + x) := by
      rw [hu]; noncomm_ring
    calc
      ((1 + x) * (↑u⁻¹ : A)) * star ((1 + x) * (↑u⁻¹ : A))
          = ((↑u⁻¹ : A) * (1 + x)) * star ((↑u⁻¹ : A) * (1 + x)) := by
              rw [h1x_comm_uinv]
      _ = ((↑u⁻¹ : A) * (1 + x)) * (star (1 + x) * star (↑u⁻¹ : A)) := by
              rw [star_mul]
      _ = (↑u⁻¹ : A) * ((1 + x) * (u : A)) * star (↑u⁻¹ : A) := by
              rw [hstar_one_add]; noncomm_ring
      _ = (↑u⁻¹ : A) * ((u : A) * (1 + x)) * star (↑u⁻¹ : A) := by
              rw [hcomm]
      _ = ((↑u⁻¹ : A) * (u : A)) * ((1 + x) * star (↑u⁻¹ : A)) := by
              noncomm_ring
      _ = 1 := by rw [u.inv_mul, one_mul, hstar_uinv_right]

end UnitaryCayleyTransform

end InfoGeometry.Noncommutative.StarAlgebraPartialIsometriesAndPolar
