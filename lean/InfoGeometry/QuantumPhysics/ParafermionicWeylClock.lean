/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.Quantum.QBinomial
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases

/-!
# Finite parafermionic shift and clock operators

The truncated shift is nilpotent of exact index `k`; the diagonal clock
q-commutes with it.  The q-binomial and root-of-unity cancellation results
are reused from `InfoGeometry.Algebra.Quantum.QBinomial`.
-/

noncomputable section

namespace InfoGeometry.QuantumPhysics.ParafermionicWeylClock

open Matrix

/-- The one-step truncated shift on the `k`-dimensional carrier. -/
def paraCreation (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- The `r`-th power shifts a basis vector by `r`, with truncation at the end. -/
theorem paraCreation_pow (k r : ℕ) :
    (paraCreation k) ^ r =
      Matrix.of fun i j : Fin k => if (i : ℕ) + r = (j : ℕ) then 1 else 0 := by
  induction r with
  | zero =>
      ext i j
      simp [paraCreation, Matrix.one_apply, Fin.ext_iff]
  | succ r ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, paraCreation, Matrix.of_apply]
      by_cases h : (i : ℕ) + r < k
      · let m : Fin k := ⟨(i : ℕ) + r, h⟩
        rw [Finset.sum_eq_single m]
        · simp [m, Nat.add_assoc]
        · intro x _ hxm
          have hx : (i : ℕ) + r ≠ (x : ℕ) := by
            intro heq
            apply hxm
            exact Fin.ext (by simpa [m] using heq.symm)
          simp [hx]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      · have hzero : ∑ x : Fin k,
            (if (i : ℕ) + r = (x : ℕ) then (1 : ℂ) else 0) *
              (if (x : ℕ) + 1 = (j : ℕ) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hx : (i : ℕ) + r ≠ (x : ℕ) := by have := x.isLt; omega
          simp [hx]
        have hrhs : (i : ℕ) + (r + 1) ≠ (j : ℕ) := by
          have := j.isLt
          omega
        rw [hzero]
        simp [hrhs]

/-- The truncated shift is nilpotent by the dimension of its carrier. -/
theorem paraCreation_nilpotent (k : ℕ) : (paraCreation k) ^ k = 0 := by
  rw [paraCreation_pow]
  ext i j
  have hij : (i : ℕ) + k ≠ (j : ℕ) := by have := j.isLt; omega
  simp [hij]

/-- For positive dimension the nilpotency index is exactly `k`. -/
theorem paraCreation_order_exact (k : ℕ) (hk : 0 < k) :
    (paraCreation k) ^ (k - 1) ≠ 0 := by
  intro hzero
  rw [paraCreation_pow] at hzero
  have hentry := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ =>
    M ⟨0, hk⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) hzero
  have hval : (1 : ℂ) = 0 := by simpa using hentry
  exact one_ne_zero hval

/-- The diagonal clock with phase `ζ`. -/
def paraClock (ζ : ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i : Fin k => ζ ^ (i : ℕ)

/-- A `k`-th root phase gives a clock whose `k`-th power is the identity. -/
theorem paraClock_pow_eq_one {ζ : ℂ} {k : ℕ} (hζ : ζ ^ k = 1) :
    (paraClock ζ k) ^ k = 1 := by
  have hpow : ∀ m : ℕ, (paraClock ζ k) ^ m =
      Matrix.diagonal fun i : Fin k => (ζ ^ (i : ℕ)) ^ m := by
    intro m
    induction m with
    | zero => simp [paraClock]
    | succ m ih =>
        rw [pow_succ, ih, paraClock, Matrix.diagonal_mul_diagonal]
        congr 1
  rw [hpow k]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply]
    rw [if_pos rfl]
    calc (ζ ^ (i : ℕ)) ^ k = (ζ ^ k) ^ (i : ℕ) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 1 := by rw [hζ]; simp
  · simp [hij]

/-- The truncated shift and clock satisfy the Weyl q-commutation relation. -/
theorem paraCreation_mul_paraClock (ζ : ℂ) (k : ℕ) :
    paraCreation k * paraClock ζ k = ζ • (paraClock ζ k * paraCreation k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, paraCreation,
    paraClock, Matrix.of_apply, Matrix.diagonal_apply]
  have hL : (∑ x : Fin k,
      (if (i : ℕ) + 1 = (x : ℕ) then (1 : ℂ) else 0) *
        (if x = j then ζ ^ (x : ℕ) else 0)) =
      if (i : ℕ) + 1 = (j : ℕ) then ζ ^ (j : ℕ) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj
      simp [hxj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hR : (∑ x : Fin k,
      (if i = x then ζ ^ (i : ℕ) else 0) *
        (if (x : ℕ) + 1 = (j : ℕ) then (1 : ℂ) else 0)) =
      if (i : ℕ) + 1 = (j : ℕ) then ζ ^ (i : ℕ) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hL, hR]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · simp [hij]
    rw [hij.symm, pow_succ]
    ring
  · simp [hij]

/-- Root-of-unity q-binomial cancellation, specialized to the shift-clock pair:
the `k`-th power of their sum is the identity. -/
theorem paraCreation_add_paraClock_pow_eq_one {ζ : ℂ} {k : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hk : 2 ≤ k) :
    (paraClock ζ k + paraCreation k) ^ k = 1 := by
  have hcomm : paraCreation k * paraClock ζ k =
      ζ • (paraClock ζ k * paraCreation k) := paraCreation_mul_paraClock ζ k
  have hcomm' : paraCreation k * paraClock ζ k =
      algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) ζ * (paraClock ζ k * paraCreation k) := by
    calc paraCreation k * paraClock ζ k = ζ • (paraClock ζ k * paraCreation k) := hcomm
      _ = algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) ζ *
            (paraClock ζ k * paraCreation k) := by rw [Algebra.smul_def]
  have hbinom := InfoGeometry.Algebra.Quantum.q_comm_power ζ k (by omega) hζ
    (paraClock ζ k) (paraCreation k) hcomm'
  rw [hbinom, paraClock_pow_eq_one hζ.pow_eq_one,
    paraCreation_nilpotent, add_zero]

/-- Ordered parafermionic generators at a primitive `k`-th root have a
power-sum identity. The coefficients `x` are central scalars, and the
pairwise q-commutation direction is stated explicitly. -/
theorem parafermion_sum_pow {R A : Type*} [Field R]
    [Ring A] [Algebra R A] {ζ : R} {k : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hk : 2 ≤ k) :
    ∀ (n : ℕ) (γ : Fin n → A),
      (∀ μ ν : Fin n, μ < ν → γ ν * γ μ = ζ • (γ μ * γ ν)) →
      ∀ (x : Fin n → R),
        (∑ μ : Fin n, x μ • γ μ) ^ k =
          ∑ μ : Fin n, (x μ) ^ k • (γ μ) ^ k := by
  intro n
  induction n with
  | zero =>
      intro γ hγ x
      have hkpos : 0 < k := by omega
      simp [Nat.ne_of_gt hkpos]
  | succ n ih =>
      intro γ hγ x
      let a : A := ∑ μ : Fin n, x μ.castSucc • γ μ.castSucc
      let b : A := x (Fin.last n) • γ (Fin.last n)
      have hsum : (∑ μ : Fin (n + 1), x μ • γ μ) = a + b := by
        rw [Fin.sum_univ_castSucc]
      have hsumPow :
          (∑ μ : Fin (n + 1), (x μ) ^ k • (γ μ) ^ k) =
            (∑ μ : Fin n, (x μ.castSucc) ^ k • (γ μ.castSucc) ^ k) +
              (x (Fin.last n)) ^ k • (γ (Fin.last n)) ^ k := by
        rw [Fin.sum_univ_castSucc]
      have hba : b * a = ζ • (a * b) := by
        dsimp [a, b]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          hγ μ.castSucc (Fin.last n) (Fin.castSucc_lt_last μ),
          mul_comm, mul_left_comm]
      have htail : ∀ μ ν : Fin n, μ < ν →
          γ ν.castSucc * γ μ.castSucc = ζ •
            (γ μ.castSucc * γ ν.castSucc) := by
        intro μ ν hμν
        exact hγ μ.castSucc ν.castSucc (by simpa using hμν)
      have hbinom : (a + b) ^ k = a ^ k + b ^ k := by
        have hba' : b * a = algebraMap R A ζ * (a * b) := by
          calc b * a = ζ • (a * b) := hba
            _ = algebraMap R A ζ * (a * b) := by rw [Algebra.smul_def]
        exact InfoGeometry.Algebra.Quantum.q_comm_power ζ k (by omega) hζ a b hba'
      rw [hsum, hbinom, ih (fun μ => γ μ.castSucc) htail
        (fun μ => x μ.castSucc), hsumPow]
      change _ + (x (Fin.last n) • γ (Fin.last n)) ^ k =
        _ + (x (Fin.last n)) ^ k • (γ (Fin.last n)) ^ k
      rw [smul_pow]

/-- Four-component parafermionic specialization: the `k`-th power of the
weighted four-vector is the sum of the `k`-th-power component weights when
each generator's `k`-th power is scalar. -/
theorem parafermion_fourVector_pow {R A : Type*} [Field R]
    [Ring A] [Algebra R A] {ζ : R} {k : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hk : 2 ≤ k)
    (γ : Fin 4 → A)
    (hγ : ∀ μ ν : Fin 4, μ < ν → γ ν * γ μ = ζ • (γ μ * γ ν))
    (η : Fin 4 → R) (hpow : ∀ μ : Fin 4, (γ μ) ^ k = (η μ) • (1 : A))
    (x : Fin 4 → R) :
    (∑ μ : Fin 4, x μ • γ μ) ^ k =
      (∑ μ : Fin 4, η μ * (x μ) ^ k) • (1 : A) := by
  rw [parafermion_sum_pow hζ hk 4 γ hγ x, Finset.sum_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hpow μ, smul_smul, mul_comm (η μ)]

/-- Multiplication by a unit modulo `k` permutes the primitive `k`-th
root characters by sending `ζ` to `ζ^u`. -/
theorem parafermion_galois_character_action {R : Type*} [CommRing R]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (u : (ZMod k)ˣ) :
    IsPrimitiveRoot (ζ ^ (u : ZMod k).val) k := by
  have hcop : ((u : ZMod k).val).Coprime k := ZMod.val_coe_unit_coprime u
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro l hl
    rw [← pow_mul] at hl
    have hdvd : k ∣ (u : ZMod k).val * l := hζ.dvd_of_pow_eq_one _ hl
    exact hcop.symm.dvd_of_dvd_mul_left hdvd

/-- Composition of the cyclotomic character maps follows multiplication of
the residue-class units (with the displayed order of composition). -/
theorem parafermion_galois_character_mul {R : Type*} [CommRing R]
    {ζ : R} {k : ℕ} (_hk : 0 < k) (hζ : IsPrimitiveRoot ζ k)
    (u v : (ZMod k)ˣ) :
    ζ ^ ((u * v : (ZMod k)ˣ) : ZMod k).val =
      (ζ ^ (v : ZMod k).val) ^ (u : ZMod k).val := by
  letI : NeZero k := ⟨_hk.ne'⟩
  have hmod : ((u * v : (ZMod k)ˣ) : ZMod k).val =
      ((u : ZMod k).val * (v : ZMod k).val) % k := by
    simp [Units.val_mul, ZMod.val_mul]
  rw [hmod]
  have hdiv := Nat.mod_add_div ((u : ZMod k).val * (v : ZMod k).val) k
  calc ζ ^ (((u : ZMod k).val * (v : ZMod k).val) % k) =
        ζ ^ (((u : ZMod k).val * (v : ZMod k).val) % k) *
          (ζ ^ k) ^ (((u : ZMod k).val * (v : ZMod k).val) / k) := by
            rw [hζ.pow_eq_one, one_pow, mul_one]
    _ = ζ ^ (k * (((u : ZMod k).val * (v : ZMod k).val) / k) +
          ((u : ZMod k).val * (v : ZMod k).val) % k) := by
            rw [pow_add, pow_mul, mul_comm (ζ ^ _)]
    _ = ζ ^ ((u : ZMod k).val * (v : ZMod k).val) := by
          rw [Nat.add_comm, hdiv]
    _ = ζ ^ ((v : ZMod k).val * (u : ZMod k).val) := by rw [Nat.mul_comm]
    _ = (ζ ^ (v : ZMod k).val) ^ (u : ZMod k).val := by rw [pow_mul]

end InfoGeometry.QuantumPhysics.ParafermionicWeylClock

#print axioms InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_pow
#print axioms InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_add_paraClock_pow_eq_one
#print axioms InfoGeometry.QuantumPhysics.ParafermionicWeylClock.parafermion_fourVector_pow
#print axioms InfoGeometry.QuantumPhysics.ParafermionicWeylClock.parafermion_galois_character_mul
