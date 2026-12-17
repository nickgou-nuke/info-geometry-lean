/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# A separating family of torsion fibers rules out tangent derivations

A derivation preserving one principal divisor through a torsion point has
zero normal velocity at this point in characteristic zero. If every section
there is congruent to a polynomial in the coordinate, the entire derivation
vanishes at the point. With separating evaluations this forces global
vanishing. The proof uses no continuity of the derivation.

For the integral Habiro ring the external input is evaluation injectivity
(Habiro, Cyclotomic completions of polynomial rings, Theorem 6.3).
-/

noncomputable section

namespace InfoGeometry.Arithmetic.CyclotomicTangency

open Polynomial

variable {A K I : Type*} [CommRing A] [CommRing K]

/-- Divisibility along separating zero loci cannot hide a nonzero section. -/
theorem intersection_zero (a : I → A) (e : I → A →+* K)
    (hsep : ∀ z : A, (∀ i, e i z = 0) → z = 0)
    (he : ∀ i, e i (a i) = 0) {z : A} (hz : ∀ i, a i ∣ z) : z = 0 := by
  apply hsep
  intro i
  obtain ⟨w, hw⟩ := hz i
  rw [hw, map_mul, he, zero_mul]

/-- Tangency to a principal ideal propagates to all its multiples. -/
theorem tangent_multiple (a z : A) (D : Derivation ℤ A A)
    (ht : a ∣ D a) (hz : a ∣ z) : a ∣ D z := by
  obtain ⟨w, rfl⟩ := hz
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ht _)

variable [IsDomain K] [CharZero K]

theorem coordinate_zero (q a : A) (n : ℕ) (e : A →+* K)
    (hpos : 0 < n) (he : e a = 0) (hdiv : a ∣ q ^ n - 1)
    (D : Derivation ℤ A A) (ht : a ∣ D a) : e (D q) = 0 := by
  have hvan (x : A) (hx : a ∣ x) : e x = 0 := by
    obtain ⟨v, rfl⟩ := hx
    rw [map_mul, he, zero_mul]
  have hq : e q ^ n = 1 := by
    have h := hvan _ hdiv
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at h
  have hq0 : e q ≠ 0 := by
    intro hz
    rw [hz, zero_pow hpos.ne'] at hq
    exact zero_ne_one hq
  have hd := hvan _ (tangent_multiple a _ D ht hdiv)
  rw [map_sub, D.map_one_eq_zero, sub_zero, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_mul, map_natCast, map_mul, map_pow] at hd
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
    (Nat.cast_ne_zero.mpr hpos.ne'))).resolve_left (pow_ne_zero _ hq0)

/-- Only the residue of a section needs a polynomial representative. -/
theorem tangent_zero (q : A) (a : I → A) (n : I → ℕ) (e : I → A →+* K)
    (hsep : ∀ z : A, (∀ i, e i z = 0) → z = 0) (hpos : ∀ i, 0 < n i)
    (he : ∀ i, e i (a i) = 0) (hdiv : ∀ i, a i ∣ q ^ n i - 1)
    (hpoly : ∀ i (z : A), ∃ g : ℤ[X], a i ∣ z - aeval q g)
    (D : Derivation ℤ A A) (ht : ∀ i, a i ∣ D (a i)) : D = 0 := by
  have hq : D q = 0 := hsep _ fun i =>
    coordinate_zero q _ _ _ (hpos i) (he i) (hdiv i) D (ht i)
  apply Derivation.ext
  intro z
  change D z = 0
  apply intersection_zero a e hsep he
  intro i
  obtain ⟨g, hg⟩ := hpoly i z
  have h := tangent_multiple (a i) _ D (ht i) hg
  rwa [map_sub, D.map_aeval, hq, smul_zero, sub_zero] at h

end InfoGeometry.Arithmetic.CyclotomicTangency
