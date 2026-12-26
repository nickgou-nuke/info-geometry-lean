/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.DrazinCyclicModule
open Polynomial
open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Evaluation of a polynomial on the right of a curvature seed.
The ambient algebra need not be commutative. -/
def synthesis (W N : A) : Polynomial K →ₗ[K] A where
  toFun p := W * aeval N p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' a p := by
    change W * aeval N (a • p) = a • (W * aeval N p)
    rw [map_smul, mul_smul_comm]

@[simp] theorem synthesis_apply (W N : A) (p : Polynomial K) :
    synthesis W N p = W * aeval N p := rfl

theorem synthesis_monomial (W N : A) (j : ℕ) (a : K) :
    synthesis W N (monomial j a) = a • (W * N ^ j) := by
  rw [synthesis_apply, aeval_monomial, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, mul_smul_comm]

theorem synthesis_X_mul (W N : A) (p : Polynomial K) :
    synthesis W N (X * p) = synthesis (W * N) N p := by
  simp [mul_assoc]

/-- Right polynomial evaluation preserves the relative annihilator ideal.
It is an ideal because the evaluated polynomials commute with one another,
not because the operator algebra is commutative. -/
def annihilator (W N : A) : Ideal (Polynomial K) where
  carrier := {p | synthesis W N p = 0}
  zero_mem' := map_zero (synthesis (K := K) W N)
  add_mem' hp hq := by
    change synthesis W N _ = 0 at hp hq
    change synthesis W N (_ + _) = 0
    rw [map_add, hp, hq, add_zero]
  smul_mem' a p hp := by
    change W * aeval N (a * p) = 0
    change W * aeval N p = 0 at hp
    rw [mul_comm a p, map_mul, ← mul_assoc, hp, zero_mul]

@[simp] theorem mem_annihilator (W N : A) (p : Polynomial K) :
    p ∈ annihilator (K := K) W N ↔ synthesis W N p = 0 := Iff.rfl

/-- Relative nilpotence order, including the zero seed at order zero. -/
def ExactOrder (W N : A) (r : ℕ) : Prop :=
  W * N ^ r = 0 ∧ ∀ j < r, W * N ^ j ≠ 0

theorem exactOrder_exists (W N : A) (k : ℕ) (h : W * N ^ k = 0) :
    ∃ r ≤ k, ExactOrder W N r := by
  classical
  let r := Nat.find (show ∃ r, W * N ^ r = 0 from ⟨k, h⟩)
  have he : W * N ^ r = 0 := Nat.find_spec (show ∃ r, W * N ^ r = 0 from ⟨k, h⟩)
  refine ⟨r, Nat.find_min' (show ∃ r, W * N ^ r = 0 from ⟨k, h⟩) h, he, ?_⟩
  intro j hj hz
  have hh : r ≤ j := Nat.find_min' (show ∃ r, W * N ^ r = 0 from ⟨k, h⟩) hz
  omega

theorem exactOrder_unique (W N : A) {r s : ℕ}
    (hr : ExactOrder W N r) (hs : ExactOrder W N s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact False.elim (hs.2 r h hr.1)
  · exact h
  · exact False.elim (hr.2 s h hs.1)

/-- The relative annihilator is exactly `(X^r)`. The proof removes the
constant term by multiplication by `N^(r-1)`, then inducts on the seed `W*N`.
No diagonalization, self-adjointness, or genericity assumption is used. -/
theorem annihilator_divisibility (W N : A) (r : ℕ)
    (hr : ExactOrder W N r) (p : Polynomial K) :
    synthesis W N p = 0 ↔ (X ^ r : Polynomial K) ∣ p := by
  induction r generalizing W p with
  | zero =>
    have hw : W = 0 := by simpa using hr.1
    simp [hw]
  | succ r ih =>
    constructor
    · intro hz
      have hnext : ExactOrder (W * N) N r := by
        constructor
        · rw [mul_assoc, ← pow_succ']
          exact hr.1
        · intro j hj
          rw [mul_assoc, ← pow_succ']
          exact hr.2 (j + 1) (by omega)
      have hd : W * aeval N p =
          (W * N) * aeval N p.divX + p.coeff 0 • W := by
        calc
          _ = W * aeval N (X * p.divX + C (p.coeff 0)) :=
            congrArg (fun q : Polynomial K => W * aeval N q) (X_mul_divX_add p).symm
          _ = _ := by
            rw [map_add, map_mul, aeval_X, aeval_C, mul_add, ← mul_assoc,
              Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have hcomm : aeval N p.divX * N ^ r = N ^ r * aeval N p.divX := by
        simpa only [map_mul, map_pow, aeval_X] using
          congrArg (fun q : Polynomial K => aeval N q) (mul_comm p.divX (X ^ r))
      have hvan : ((W * N) * aeval N p.divX) * N ^ r = 0 := by
        calc
          _ = W * N * (aeval N p.divX * N ^ r) := by noncomm_ring
          _ = W * N * (N ^ r * aeval N p.divX) := by rw [hcomm]
          _ = W * (N * N ^ r) * aeval N p.divX := by noncomm_ring
          _ = 0 := by rw [← pow_succ', hr.1, zero_mul]
      have hh := congrArg (fun Z : A => Z * N ^ r) hd
      change W * aeval N p = 0 at hz
      rw [hz, zero_mul, add_mul, hvan, zero_add, smul_mul_assoc] at hh
      have hc : p.coeff 0 = 0 :=
        (smul_eq_zero.mp hh.symm).resolve_right (hr.2 r (by omega))
      have he : synthesis (W * N) N p.divX = 0 := by
        rw [hz, hc, zero_smul, add_zero] at hd
        exact hd.symm
      obtain ⟨q, hq⟩ := (ih (W * N) hnext p.divX).mp he
      refine ⟨q, ?_⟩
      calc
        p = X * p.divX + C (p.coeff 0) := (X_mul_divX_add p).symm
        _ = X ^ (r + 1) * q := by rw [hq, hc, map_zero, add_zero, pow_succ']; ring
    · rintro ⟨q, rfl⟩
      rw [synthesis_apply, map_mul, map_pow, aeval_X, ← mul_assoc, hr.1, zero_mul]

theorem annihilator_eq_power (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    annihilator (K := K) W N = Ideal.span {(X ^ r : Polynomial K)} := by
  ext p
  rw [mem_annihilator, Ideal.mem_span_singleton]
  exact annihilator_divisibility W N r hr p

/-- Native finite coefficient synthesis and its exact polynomial realization. -/
def coefficientPolynomial (k : ℕ) (v : Fin k → K) : Polynomial K :=
  ∑ j : Fin k, monomial (j : ℕ) (v j)

theorem synthesis_coefficients (W N : A) (k : ℕ) (v : Fin k → K) :
    synthesis W N (coefficientPolynomial k v) = ∑ j : Fin k, v j • (W * N ^ (j : ℕ)) := by
  simp only [coefficientPolynomial, map_sum, synthesis_monomial]

theorem coeff_coefficientPolynomial (k : ℕ) (v : Fin k → K) (j : Fin k) :
    (coefficientPolynomial k v).coeff j = v j := by
  classical
  change (lcoeff K (j : ℕ)) (∑ b : Fin k, monomial (b : ℕ) (v b)) = v j
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have hh : (b : ℕ) ≠ (j : ℕ) := fun h => hb (Fin.ext h)
    simp [lcoeff_apply, coeff_monomial, Ne.symm hh]
  · simp

theorem minimal_coefficients_injective (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    Function.Injective (fun v : Fin r → K => synthesis W N (coefficientPolynomial r v)) := by
  intro v w h
  dsimp only at h
  have hz : synthesis W N (coefficientPolynomial r v - coefficientPolynomial r w) = 0 := by
    rw [map_sub, h, sub_self]
  have hd := (annihilator_divisibility W N r hr _).mp hz
  funext j
  have hj := (X_pow_dvd_iff.mp hd) (j : ℕ) j.isLt
  rw [coeff_sub, coeff_coefficientPolynomial, coeff_coefficientPolynomial] at hj
  exact sub_eq_zero.mp hj

end InfoGeometry.Canonical.DrazinCyclicModule
