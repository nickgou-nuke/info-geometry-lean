/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-!
# Finite and universal cyclotomic tangency

A derivation is tangent to the zero locus of a polynomial when it preserves
the principal ideal of that polynomial. Every finite collection of cyclotomic
polynomials admits a nonzero tangent derivation. A derivation tangent to the
prime-square cyclotomic polynomials for every prime must vanish.

The universal proof uses separability after mapping to the rationals. A
single prime exceeding the degree of the coefficient of the derivation
suffices for the contradiction.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.CyclotomicTangency

open Polynomial
open scoped BigOperators

abbrev Poly := Polynomial ℤ
abbrev Der := Derivation ℤ Poly Poly

/-- Tangency to a principal ideal. -/
def Tangent (D : Der) (f : Poly) : Prop := f ∣ D f

/-- Divisibility at the generator is equivalent to stability of the principal ideal. -/
theorem tangent_iff_preserves (D : Der) (f : Poly) :
    Tangent D f ↔ ∀ g : Poly, f ∣ g → f ∣ D g := by
  constructor
  · intro h g hg
    obtain ⟨k, rfl⟩ := hg
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_right f (D k)) (dvd_mul_of_dvd_right h k)
  · intro h
    exact h f dvd_rfl

/-- The value at X is the coefficient of the polynomial vector field. -/
theorem apply_eq (D : Der) (f : Poly) : D f = derivative f * D X := by
  have he : mkDerivation ℤ (D X) = D := derivation_ext (by simp)
  simpa only [mkDerivation_apply, smul_eq_mul] using
    (congrArg (fun E : Der => E f) he).symm

/-- A product vanishing on every divisor in the prescribed finite family. -/
def finiteCoefficient (S : Finset ℕ) : Poly := ∏ p ∈ S, cyclotomic (p ^ 2) ℤ

theorem finiteCoefficient_ne_zero (S : Finset ℕ) : finiteCoefficient S ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun p _ => cyclotomic_ne_zero (p ^ 2) ℤ)

theorem finiteCoefficient_degree (S : Finset ℕ) :
    (finiteCoefficient S).natDegree = ∑ p ∈ S, Nat.totient (p ^ 2) := by
  unfold finiteCoefficient
  rw [natDegree_prod_of_monic S (f := fun p : ℕ => cyclotomic (p ^ 2) ℤ)
    (fun p _ => cyclotomic.monic (p ^ 2) ℤ)]
  simp only [natDegree_cyclotomic]

/-- The vector field with the finite product as its coefficient. -/
def finiteDerivation (S : Finset ℕ) : Der := mkDerivation ℤ (finiteCoefficient S)

@[simp] theorem finiteDerivation_X (S : Finset ℕ) :
    finiteDerivation S X = finiteCoefficient S := by
  simp [finiteDerivation]

theorem finiteDerivation_ne_zero (S : Finset ℕ) : finiteDerivation S ≠ 0 := by
  intro h
  have hx := congrArg (fun D : Der => D X) h
  exact finiteCoefficient_ne_zero S (by simpa using hx)

/-- Each selected factor divides the derivative of every input polynomial. -/
theorem selected_factor_divides (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (f : Poly) :
    cyclotomic (p ^ 2) ℤ ∣ finiteDerivation S f := by
  have h : cyclotomic (p ^ 2) ℤ ∣ finiteCoefficient S := Finset.dvd_prod_of_mem _ hp
  change cyclotomic (p ^ 2) ℤ ∣ derivative f * finiteCoefficient S
  exact dvd_mul_of_dvd_right h _

/-- The finite statement holds for every finite set of indices. -/
theorem finite_tangency (S : Finset ℕ) :
    ∃ D : Der, D ≠ 0 ∧ ∀ p ∈ S, Tangent D (cyclotomic (p ^ 2) ℤ) :=
  ⟨finiteDerivation S, finiteDerivation_ne_zero S,
    fun _p hp => selected_factor_divides S hp _⟩

/-- Separability turns tangency into divisibility of the coefficient. -/
theorem rational_factor (D : Der) (n : ℕ) [NeZero (n : ℚ)]
    (h : Tangent D (cyclotomic n ℤ)) :
    cyclotomic n ℚ ∣ (D X).map (Int.castRingHom ℚ) := by
  change cyclotomic n ℤ ∣ D (cyclotomic n ℤ) at h
  rw [apply_eq D (cyclotomic n ℤ)] at h
  have hm : cyclotomic n ℚ ∣ derivative (cyclotomic n ℚ) *
      (D X).map (Int.castRingHom ℚ) := by
    simpa only [Polynomial.map_mul, ← derivative_map, map_cyclotomic] using
      map_dvd (Int.castRingHom ℚ) h
  exact ((separable_def _).mp (separable_cyclotomic n ℚ)).dvd_of_dvd_mul_left hm

/-- Every prime tangency consumes at least p(p - 1) degrees. -/
theorem tangency_degree_bound (D : Der) (hD : D ≠ 0) {p : ℕ} (hp : p.Prime)
    (h : Tangent D (cyclotomic (p ^ 2) ℤ)) :
    p * (p - 1) ≤ ((D X).map (Int.castRingHom ℚ)).natDegree := by
  have hx : D X ≠ 0 := by
    intro hx
    apply hD
    exact derivation_ext (by simpa using hx)
  have hm : (D X).map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hx
  let : NeZero ((p ^ 2 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne_zero)⟩
  have hb := Polynomial.natDegree_le_of_dvd (rational_factor D (p ^ 2) h) hm
  simpa only [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp 1, pow_one] using hb

/-- The complete prime family forces the polynomial vector field to vanish. -/
theorem universal_tangency_eq_zero (D : Der)
    (h : ∀ p : ℕ, p.Prime → Tangent D (cyclotomic (p ^ 2) ℤ)) : D = 0 := by
  by_contra hD
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes
    (((D X).map (Int.castRingHom ℚ)).natDegree + 2)
  have hb := tangency_degree_bound D hD hp (h p hp)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hm : p ≤ p * (p - 1) := by
    simpa using Nat.mul_le_mul_left p hp1
  omega

/-- A nonzero derivation can satisfy the prime-square condition only finitely often. -/
theorem finitely_many_prime_tangencies (D : Der) (hD : D ≠ 0) :
    {p : ℕ | p.Prime ∧ Tangent D (cyclotomic (p ^ 2) ℤ)}.Finite := by
  refine (Set.finite_Iic (((D X).map (Int.castRingHom ℚ)).natDegree)).subset ?_
  intro p hp
  have hb := tangency_degree_bound D hD hp.1 hp.2
  have hp1 : 1 ≤ p - 1 := by have := hp.1.two_le; omega
  have hm : p ≤ p * (p - 1) := by
    simpa using Nat.mul_le_mul_left p hp1
  exact hm.trans hb

end InfoGeometry.Arithmetic.CyclotomicTangency
