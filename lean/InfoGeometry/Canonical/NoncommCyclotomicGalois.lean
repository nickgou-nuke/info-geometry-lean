/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Clifford.SplitAtomDoubling.Basic

set_option autoImplicit false

/-!
# Noncommutative Roots of Identity, Roots of Zero, Cyclotomic Position-Order Grids,
and Weyl–Heisenberg Galois Character Contractions

Formalization over an arbitrary ring `A` (resp. star ring in the final section):

- Node 0 (F13/F14): Noncommuting square roots of `1` whose gap is a root of `0` and whose
  product has infinite-order unipotent powers `1 + k N`; anticommuting roots of `±1` producing
  dual roots of `0` whose order-dependent products split `1` into Peirce projectors; asymmetric
  zero divisors (`N_b * P₊ = 0` while `P₊ * N_b = N_b`).
- Node 1 (F14): Exact noncommutative cyclotomic factorization defects for `n = 2` and `n = 3`:
  `(x - 1)(x - ω)(x - ω²) = (x³ - 1) - (x - 1)[ω, x]`, with order reversal shifting the defect.
- Node 2 (F15): General `n`-th cyclotomic projectors `e_k(g)` over any noncommutative ring `A`,
  orthogonality & completeness, the position-order-dependent bimodule grid `A_{k, m}(g)`,
  strict selection rules, proof that EVERY off-diagonal sector `A_{k, m}` (`k ≢ m (mod n)`)
  consists purely of square roots of zero (`x² = 0`), and the Galois character
  `Ad_g = ζ^(k - m)` on `A_{k, m}(g)`.
- Node 3 (F16/F17): Weyl–Heisenberg cyclotomic pair `g h = ζ h g`, cyclic Galois projector
  shift `h e_k(g) h⁻¹ = e_{k+1}(g)`, exact Jones / MUB / Temperley–Lieb contraction
  `e_k(g) e_m(h) e_k(g) = n⁻¹ e_k(g)`, and the exact non-zero idempotent aporia
  `(e_k(g) e_m(h))² - e_k(g) e_m(h) = (n⁻¹ - 1) e_k(g) e_m(h)`.
- Node 4: Star position-order transposition `A_{k, m} ↦ A_{m, k}`, exact Galois conjugation
  law `σ ∘ Ad_g ∘ σ⁻¹ = Ad_{σ g}`, and master synthesis.

At `n = 2` (`ζ = -1`, `g = gradeEps`, `h = sheetSwap`) the grid is the Peirce decomposition:
diagonal sectors are the even/odd projections and off-diagonal sectors are the Dirac bras/kets,
all square roots of zero. No `sorry`/`admit`/`native_decide`.
-/

namespace InfoGeometry.Canonical.NoncommCyclotomicGalois

open Matrix Finset
open InfoGeometry.Clifford.SplitAtomDoubling

/-- Idempotent aporia `x² - x`. -/
def aporiaIdem {A : Type*} [Ring A] (x : A) : A := x * x - x

/-! ## Node 0: Roots of Identity Generating Roots of Zero & Order-Dependent Splitting -/

section RootsOfIdentityAndZero

variable {A : Type*} [Ring A]

/-- Two square roots of Identity in `Block2 A` whose difference is a square root of Zero
and whose product is a unipotent shear `1 + N_b` with `(E₁ E₂)^k = 1 + k N_b`. -/
def invEps : Block2 A := !![(1 : A), 0; 0, -1]
def invShear (b : A) : Block2 A := !![(1 : A), b; 0, -1]
def nilpUpper (b : A) : Block2 A := !![(0 : A), b; 0, 0]
def projPlus : Block2 A := !![(1 : A), 0; 0, 0]

theorem roots_of_one_gap_is_root_of_zero (b : A) :
    (invEps : Block2 A) * invEps = 1 ∧
    invShear b * invShear b = 1 ∧
    invShear b - invEps = nilpUpper b ∧
    nilpUpper b * nilpUpper b = 0 ∧
    (∀ k : ℕ, (invEps * invShear b) ^ k = !![(1 : A), (k : A) * b; 0, 1]) ∧
    (invShear b * invEps) * (invEps * invShear b) = 1 := by
  have h1 : (invEps : Block2 A) * invEps = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invEps, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : invShear b * invShear b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hgap : invShear b - invEps = nilpUpper b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [invShear, invEps, nilpUpper]
  have hnil : nilpUpper b * nilpUpper b = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : invEps * invShear b = !![(1 : A), b; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invEps, invShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, (invEps * invShear b) ^ k = !![(1 : A), (k : A) * b; 0, 1] := by
    intro k
    induction k with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih, hprod]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ, add_mul,
          one_mul, mul_one]; abel
  have hrev : (invShear b * invEps) * (invEps * invShear b) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invEps, invShear, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1, h2, hgap, hnil, hpow, hrev⟩

/-- Position-order asymmetry of zero divisors: `N_b * P₊ = 0`, while `P₊ * N_b = N_b`. -/
theorem asymmetric_zero_divisor (b : A) :
    nilpUpper b * projPlus = 0 ∧ projPlus * nilpUpper b = nilpUpper b := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, projPlus, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, projPlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommuting roots of `+1` and `-1` (`E² = 1`, `I² = -1`, `E I = -I E`) produce two dual
square roots of Zero (`N₊ = E + I`, `N₋ = E - I`) whose order-dependent products split Identity
into the two Peirce sectors `2(1 ∓ E I)`. -/
theorem anticomm_roots_to_dual_nilpotents {E I : A}
    (hE : E * E = 1) (hI : I * I = -1) (hanti : E * I = -(I * E)) :
    (E + I) * (E + I) = 0 ∧
    (E - I) * (E - I) = 0 ∧
    (E + I) * (E - I) = (2 : A) * (1 - E * I) ∧
    (E - I) * (E + I) = (2 : A) * (1 + E * I) ∧
    (E + I) * (E - I) + (E - I) * (E + I) = (4 : A) ∧
    (E - I) * (E + I) - (E + I) * (E - I) = (4 : A) * (E * I) ∧
    (E * I) * (E * I) = 1 := by
  have hIE : I * E = -(E * I) := by rw [hanti, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (E + I) * (E + I) = E * E + E * I + I * E + I * I := by noncomm_ring
      _ = 1 + E * I + -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel
  · calc
      (E - I) * (E - I) = E * E - E * I - I * E + I * I := by noncomm_ring
      _ = 1 - E * I - -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel
  · calc
      (E + I) * (E - I) = E * E - E * I + I * E - I * I := by noncomm_ring
      _ = 1 - E * I + -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 - E * I) := by noncomm_ring
  · calc
      (E - I) * (E + I) = E * E + E * I - I * E - I * I := by noncomm_ring
      _ = 1 + E * I - -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 + E * I) := by noncomm_ring
  · calc
      (E + I) * (E - I) + (E - I) * (E + I) = (2 : A) * (E * E) - (2 : A) * (I * I) := by
        noncomm_ring
      _ = (2 : A) * 1 - (2 : A) * (-1) := by rw [hE, hI]
      _ = (4 : A) := by norm_num
  · calc
      (E - I) * (E + I) - (E + I) * (E - I) = (2 : A) * (E * I) - (2 : A) * (I * E) := by
        noncomm_ring
      _ = (2 : A) * (E * I) - (2 : A) * (-(E * I))   := by rw [hIE]
      _ = (4 : A) * (E * I) := by noncomm_ring
  · calc
      (E * I) * (E * I) = E * (I * E) * I := by noncomm_ring
      _ = E * (-(E * I)) * I := by rw [hIE]
      _ = -((E * E) * (I * I)) := by noncomm_ring
      _ = -(1 * (-1)) := by rw [hE, hI]
      _ = 1 := by simp

end RootsOfIdentityAndZero

/-! ## Node 1: Noncommutative Cyclotomic Factorization Order Defects -/

section CyclotomicDefects

variable {A : Type*} [Ring A]

/-- Degree-2 noncommutative factorization order defect: `(x - y)(x + y)` vs `(x + y)(x - y)`. -/
theorem noncomm_cyclotomic2_order_defect (x y : A) :
    (x - y) * (x + y) - (x * x - y * y) = x * y - y * x ∧
    (x + y) * (x - y) - (x * x - y * y) = -(x * y - y * x) := by
  constructor <;> noncomm_ring

/-- Degree-3 noncommutative cyclotomic factorization order defect for ANY cube root of unity
`ω` (`ω³ = 1`, `1 + ω + ω² = 0`) and noncommuting `x`:
reversing `(x - ω)(x - ω²)` to `(x - ω²)(x - ω)` shifts the defect from `-(x-1)[ω, x]`
to `-(x-1)[ω², x]`. -/
theorem noncomm_cyclotomic3_order_defect {ω : A} (hω3 : ω ^ 3 = 1) (hcyc : 1 + ω + ω ^ 2 = 0)
    (x : A) :
    (x - 1) * (x - ω) * (x - ω ^ 2) = (x ^ 3 - 1) - (x - 1) * (ω * x - x * ω) ∧
    (x - 1) * (x - ω ^ 2) * (x - ω) = (x ^ 3 - 1) - (x - 1) * (ω ^ 2 * x - x * ω ^ 2) ∧
    (x - 1) * (x - ω) * (x - ω ^ 2) - (x - 1) * (x - ω ^ 2) * (x - ω) =
      (x - 1) * ((ω ^ 2 - ω) * x - x * (ω ^ 2 - ω)) := by
  have hsum : ω + ω ^ 2 = -1 := eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hcyc)
  have hω_sq_mul : ω * ω ^ 2 = 1 := by rw [← pow_succ', hω3]
  have hω_mul_sq : ω ^ 2 * ω = 1 := by rw [← pow_succ, hω3]
  have h1 : (x - ω) * (x - ω ^ 2) = x ^ 2 + x + 1 - (ω * x - x * ω) := by
    calc
      (x - ω) * (x - ω ^ 2)
          = x ^ 2 - x * (ω + ω ^ 2) + ω * ω ^ 2 - (ω * x - x * ω) := by
              simp only [pow_two]; noncomm_ring
      _ = x ^ 2 - x * (-1) + 1 - (ω * x - x * ω) := by rw [hsum, hω_sq_mul]
      _ = x ^ 2 + x + 1 - (ω * x - x * ω) := by noncomm_ring
  have h2 : (x - ω ^ 2) * (x - ω) = x ^ 2 + x + 1 - (ω ^ 2 * x - x * ω ^ 2) := by
    calc
      (x - ω ^ 2) * (x - ω)
          = x ^ 2 - x * (ω + ω ^ 2) + ω ^ 2 * ω - (ω ^ 2 * x - x * ω ^ 2) := by
              simp only [pow_two]; noncomm_ring
      _ = x ^ 2 - x * (-1) + 1 - (ω ^ 2 * x - x * ω ^ 2) := by rw [hsum, hω_mul_sq]
      _ = x ^ 2 + x + 1 - (ω ^ 2 * x - x * ω ^ 2) := by noncomm_ring
  have hcube : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by
    simp only [pow_succ, pow_zero, one_mul]; noncomm_ring
  have heq1 : (x - 1) * (x - ω) * (x - ω ^ 2) = (x ^ 3 - 1) - (x - 1) * (ω * x - x * ω) := by
    rw [mul_assoc, h1, mul_sub, hcube]
  have heq2 : (x - 1) * (x - ω ^ 2) * (x - ω) = (x ^ 3 - 1) - (x - 1) * (ω ^ 2 * x - x * ω ^ 2) := by
    rw [mul_assoc, h2, mul_sub, hcube]
  refine ⟨heq1, heq2, ?_⟩
  rw [heq1, heq2]; noncomm_ring

end CyclotomicDefects

/-! ## Node 2: General `n`-th Cyclotomic Projectors & Position-Order Bimodule Grid `A_{k, m}` -/

/-- Primitive central `n`-th cyclotomic root data inside an arbitrary noncommutative ring `A`. -/
def CyclotomicData (A : Type*) [Ring A] (n : ℕ) : Type _ :=
  { p : Aˣ × Aˣ //
    0 < n ∧
    (p.1 : A) = (n : A) ∧
    (∀ a : A, (p.2 : A) * a = a * (p.2 : A)) ∧
    p.2 ^ n = 1 ∧
    (∀ r : ℕ, 0 < r → r < n → ∑ j ∈ Finset.range n, ((p.2 : A) ^ r) ^ j = 0) }

def CyclotomicData.nU {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) : Aˣ := C.1.1
def CyclotomicData.ζ {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) : Aˣ := C.1.2
theorem CyclotomicData.hn {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) : 0 < n := C.2.1
theorem CyclotomicData.hnU {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) :
    (C.nU : A) = (n : A) := C.2.2.1
theorem CyclotomicData.hζ_central {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) (a : A) :
    (C.ζ : A) * a = a * (C.ζ : A) := C.2.2.2.1 a
theorem CyclotomicData.hζ_pow {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n) :
    C.ζ ^ n = 1 := C.2.2.2.2.1
theorem CyclotomicData.hζ_sum {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n)
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) :
    ∑ j ∈ Finset.range n, ((C.ζ : A) ^ r) ^ j = 0 := C.2.2.2.2.2 r hr0 hrn

/-- A concrete non-degenerate order-two cyclotomic model over `ZMod 3`.
Both normalization and root are the nonzero class `2`; the geometric sum is `1 + 2 = 0`. -/
def zmod3CyclotomicData2 : CyclotomicData (ZMod 3) 2 :=
  ⟨⟨Units.mk0 2 (by decide), Units.mk0 2 (by decide)⟩,
    by norm_num,
    by norm_num,
    fun _ => mul_comm _ _,
    by apply Units.ext; decide,
    fun r hr0 hrn => by
      have hr : r = 1 := by omega
      subst r
      decide⟩

instance : Inhabited (CyclotomicData (ZMod 3) 2) := ⟨zmod3CyclotomicData2⟩

namespace CyclotomicData

variable {A : Type*} [Ring A] {n : ℕ} (C : CyclotomicData A n)

theorem ζ_pow_val : (C.ζ : A) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, C.hζ_pow, Units.val_one]

theorem ζ_inv_central (a : A) : ((C.ζ⁻¹ : Aˣ) : A) * a = a * ((C.ζ⁻¹ : Aˣ) : A) := by
  have h := congr_arg (fun t => ((C.ζ⁻¹ : Aˣ) : A) * t * ((C.ζ⁻¹ : Aˣ) : A)) (C.hζ_central a)
  simpa [mul_assoc] using h.symm

theorem ζ_inv_pow_val : ((C.ζ⁻¹ : Aˣ) : A) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, inv_pow, C.hζ_pow, inv_one, Units.val_one]

theorem nU_inv_central (a : A) : ((C.nU⁻¹ : Aˣ) : A) * a = a * ((C.nU⁻¹ : Aˣ) : A) := by
  have hc : (C.nU : A) * a = a * (C.nU : A) := by rw [C.hnU, Nat.cast_comm]
  have h := congr_arg (fun t => ((C.nU⁻¹ : Aˣ) : A) * t * ((C.nU⁻¹ : Aˣ) : A)) hc
  simpa [mul_assoc] using h.symm

theorem ζ_pow_central (m : ℕ) (a : A) : (C.ζ : A) ^ m * a = a * (C.ζ : A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, C.hζ_central, ← mul_assoc, ih, mul_assoc]

theorem ζ_inv_pow_central (m : ℕ) (a : A) :
    ((C.ζ⁻¹ : Aˣ) : A) ^ m * a = a * ((C.ζ⁻¹ : Aˣ) : A) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, C.ζ_inv_central, ← mul_assoc, ih, mul_assoc]

theorem ζ_pow_mod (k : ℕ) : (C.ζ : A) ^ k = (C.ζ : A) ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, C.ζ_pow_val, one_pow, one_mul]

theorem ζ_inv_pow_mod (k : ℕ) : ((C.ζ⁻¹ : Aˣ) : A) ^ k = ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, C.ζ_inv_pow_val, one_pow, one_mul]

theorem ζ_inv_pow_eq_pos {r : ℕ} (hrn : r < n) :
    ((C.ζ⁻¹ : Aˣ) : A) ^ r = (C.ζ : A) ^ (n - r) := by
  have hmul : ((C.ζ⁻¹ : Aˣ) : A) ^ r * (C.ζ : A) ^ r = (C.ζ : A) ^ (n - r) * (C.ζ : A) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrn), C.ζ_pow_val]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, inv_mul_cancel, Units.val_one]
  have h := congr_arg (· * ((C.ζ⁻¹ : Aˣ) : A) ^ r) hmul
  have hcancel : (C.ζ : A) ^ r * ((C.ζ⁻¹ : Aˣ) : A) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, mul_inv_cancel, Units.val_one]
  simpa [mul_assoc, hcancel] using h

theorem ζ_inv_sum {r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    ∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ r) ^ j = 0 := by
  rw [C.ζ_inv_pow_eq_pos hrn]
  exact C.hζ_sum (n - r) (Nat.sub_pos_of_lt hrn) (Nat.sub_lt C.hn hr0)

theorem ζ_ratio_sum_zero {k m : ℕ} (hne : k % n ≠ m % n) :
    ∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m) ^ j = 0 := by
  rw [C.ζ_inv_pow_mod k, C.ζ_pow_mod m]
  have hk : k % n < n := Nat.mod_lt k C.hn
  have hm : m % n < n := Nat.mod_lt m C.hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n) * (C.ζ : A) ^ (m % n) = (C.ζ : A) ^ (m % n - k % n) := by
      have h1 : (C.ζ : A) ^ (m % n) = (C.ζ : A) ^ (k % n) * (C.ζ : A) ^ (m % n - k % n) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      rw [h1, ← mul_assoc]
      have hcancel : ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n) * (C.ζ : A) ^ (k % n) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      rw [hcancel, one_mul]
    rw [heq]
    exact C.hζ_sum (m % n - k % n) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le _ _) hm)
  · have heq : ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n) * (C.ζ : A) ^ (m % n) =
        ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n - m % n) := by
      have h1 : ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n) =
          ((C.ζ⁻¹ : Aˣ) : A) ^ (k % n - m % n) * ((C.ζ⁻¹ : Aˣ) : A) ^ (m % n) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      rw [h1, mul_assoc]
      have hcancel : ((C.ζ⁻¹ : Aˣ) : A) ^ (m % n) * (C.ζ : A) ^ (m % n) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      rw [hcancel, mul_one]
    rw [heq]
    exact C.ζ_inv_sum (Nat.sub_pos_of_lt hgt) (lt_of_le_of_lt (Nat.sub_le _ _) hk)

/-- The `k`-th cyclotomic Fourier character projector `e_k(g) = n⁻¹ ∑_{j=0}^{n-1} ζ^{-jk} g^j`. -/
def charProj (g : Aˣ) (k : ℕ) : A :=
  ((C.nU⁻¹ : Aˣ) : A) * ∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) * ((g : A) ^ j)

theorem charProj_mod (g : Aˣ) (k : ℕ) : C.charProj g (k % n) = C.charProj g k := by
  unfold charProj
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h : j * (k % n) % n = j * k % n := by
    rw [Nat.mul_mod j (k % n), Nat.mul_mod j k, Nat.mod_mod]
  rw [C.ζ_inv_pow_mod (j * (k % n)), C.ζ_inv_pow_mod (j * k), h]

/-- Cyclic index shift lemma for finite sums of period `n`. -/
private theorem sum_range_shift {f : ℕ → A} (hf : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j := by
  have h1 := Finset.sum_range_succ f n
  have h2 := Finset.sum_range_succ' f n
  rw [hf] at h1
  exact add_right_cancel (h2.symm.trans h1)

/-- Left and right eigenprojector equations for an `n`-th root of identity `g^n = 1`:
`g * e_k(g) = ζ^k * e_k(g) = e_k(g) * g`. -/
theorem mul_charProj_left {g : Aˣ} (hg : g ^ n = 1) (k : ℕ) :
    (g : A) * C.charProj g k = (C.ζ : A) ^ k * C.charProj g k := by
  have hgn : (g : A) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hg, Units.val_one]
  unfold charProj
  rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, Finset.mul_sum]
  rw [← mul_assoc, C.ζ_pow_central, mul_assoc, Finset.mul_sum]
  have hterm : ∀ j, (g : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) =
      (C.ζ : A) ^ k * (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k) * (g : A) ^ (j + 1)) := by
    intro j
    have h1 : (C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ k = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow, mul_inv_cancel, Units.val_one]
    have hscalar : (C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k) =
        ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) := by
      have hswap : ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((C.ζ⁻¹ : Aˣ) : A) ^ k =
          ((C.ζ⁻¹ : Aˣ) : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) :=
        (C.ζ_inv_pow_central k (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k))).symm
      rw [add_mul, one_mul, pow_add, hswap, ← mul_assoc, h1, one_mul]
    calc (g : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j)
        = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ (j + 1) := by
          rw [← mul_assoc, ← C.ζ_inv_pow_central (j * k) (g : A), mul_assoc, ← pow_succ']
      _ = (C.ζ : A) ^ k * (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k) * (g : A) ^ (j + 1)) := by
          rw [← mul_assoc ((C.ζ : A) ^ k) (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k)) ((g : A) ^ (j + 1)),
            hscalar]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine congrArg (fun t => ((C.nU⁻¹ : Aˣ) : A) * (((C.ζ : A) ^ k) * t)) ?_
  refine sum_range_shift (f := fun j => ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) ?_
  simp [pow_mul, C.ζ_inv_pow_val, hgn]

theorem mul_charProj_right {g : Aˣ} (hg : g ^ n = 1) (k : ℕ) :
    C.charProj g k * (g : A) = (C.ζ : A) ^ k * C.charProj g k := by
  have hcomm : C.charProj g k * (g : A) = (g : A) * C.charProj g k := by
    unfold charProj
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) ((g : A) ^ j) (g : A), ← pow_succ (g : A) j,
      ← mul_assoc (g : A) ((C.nU⁻¹ : Aˣ) : A) (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j),
      ← C.nU_inv_central (g : A),
      mul_assoc ((C.nU⁻¹ : Aˣ) : A) (g : A) (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j),
      ← mul_assoc (g : A) (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) ((g : A) ^ j),
      ← C.ζ_inv_pow_central (j * k) (g : A),
      mul_assoc (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) (g : A) ((g : A) ^ j),
      ← pow_succ' (g : A) j]
  rw [hcomm, C.mul_charProj_left hg k]

theorem pow_mul_charProj {g : Aˣ} (hg : g ^ n = 1) (j k : ℕ) :
    (g : A) ^ j * C.charProj g k = ((C.ζ : A) ^ k) ^ j * C.charProj g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (g : A) j, mul_assoc, C.mul_charProj_left hg k, ← mul_assoc,
      ← C.ζ_pow_central k ((g : A) ^ j), mul_assoc, ih, ← mul_assoc,
      ← pow_succ' ((C.ζ : A) ^ k) j]

/-- Orthogonality and Idempotency of Cyclotomic Character Projectors:
`e_k(g) * e_m(g) = e_k(g)` if `k ≡ m (mod n)`, and `0` otherwise. -/
theorem charProj_mul_charProj {g : Aˣ} (hg : g ^ n = 1) (k m : ℕ) :
    C.charProj g k * C.charProj g m = if k % n = m % n then C.charProj g m else 0 := by
  have hcalc : C.charProj g k * C.charProj g m =
      ((C.nU⁻¹ : Aˣ) : A) * ((∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m) ^ j) *
        C.charProj g m) := by
    show (((C.nU⁻¹ : Aˣ) : A) * ∑ j ∈ Finset.range n, ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) *
      C.charProj g m = _
    rw [mul_assoc, Finset.sum_mul, Finset.sum_mul]
    refine congrArg (fun t => ((C.nU⁻¹ : Aˣ) : A) * t) (Finset.sum_congr rfl ?_)
    intro j _
    rw [mul_assoc, C.pow_mul_charProj hg j m, ← mul_assoc]
    congr 1
    have hcm : Commute (((C.ζ⁻¹ : Aˣ) : A) ^ k) ((C.ζ : A) ^ m) :=
      C.ζ_inv_pow_central k ((C.ζ : A) ^ m)
    rw [hcm.mul_pow, ← pow_mul ((C.ζ⁻¹ : Aˣ) : A) k j, mul_comm k j]
  rw [hcalc]
  split_ifs with hmod
  · have h1 : ((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m = 1 := by
      rw [C.ζ_inv_pow_mod k, C.ζ_pow_mod m, hmod]
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow, inv_mul_cancel, Units.val_one]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← C.hnU,
      ← mul_assoc, Units.inv_mul, one_mul]
  · rw [C.ζ_ratio_sum_zero hmod, zero_mul, mul_zero]

/-- Completeness of Cyclotomic Character Projectors: `∑_{k=0}^{n-1} e_k(g) = 1`. -/
theorem sum_charProj_eq_one {g : Aˣ} :
    ∑ k ∈ Finset.range n, C.charProj g k = 1 := by
  unfold charProj
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range n,
      (∑ k ∈ Finset.range n, ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) =
        if j = 0 then (n : A) else 0 := by
    intro j hj
    rw [← Finset.sum_mul]
    have hpow : ∀ k, ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) = (((C.ζ⁻¹ : Aˣ) : A) ^ j) ^ k :=
      fun k => pow_mul _ j k
    simp_rw [hpow]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · rw [ite_eq_right hj0]
      have hsum0 := C.ζ_inv_sum (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
      rw [hsum0, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr C.hn
  rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => (n : A)), ite_eq_left h0mem, ← C.hnU,
    Units.inv_mul]

/-- Position-Order-Dependent Bimodule Character Grid `A_{k, m}(g) = e_k(g) A e_m(g)`. -/
def InSector (g : Aˣ) (k m : ℕ) (x : A) : Prop :=
  C.charProj g k * x = x ∧ x * C.charProj g m = x

/-- Strict Position-Order Multiplication Selection Rule:
`A_{k, m} * A_{m', ℓ} = 0` whenever `m ≢ m' (mod n)`. -/
theorem sector_mul_eq_zero_of_ne {g : Aˣ} (hg : g ^ n = 1) {k m m' ℓ : ℕ} {x y : A}
    (hx : C.InSector g k m x) (hy : C.InSector g m' ℓ y) (hne : m % n ≠ m' % n) :
    x * y = 0 := by
  calc
    x * y = (x * C.charProj g m) * (C.charProj g m' * y) := by rw [hx.2, hy.1]
    _ = x * (C.charProj g m * C.charProj g m') * y := by noncomm_ring
    _ = 0 := by rw [C.charProj_mul_charProj hg m m', ite_eq_right hne, mul_zero, zero_mul]

/-- Off-Diagonal Theorem: EVERY element of EVERY non-diagonal cyclotomic character sector
`A_{k, m}(g)` (`k ≢ m (mod n)`) is automatically a **square root of Zero** (`x * x = 0`). -/
theorem offDiag_sector_sq_zero {g : Aˣ} (hg : g ^ n = 1) {k m : ℕ} {x : A}
    (hx : C.InSector g k m x) (hne : k % n ≠ m % n) :
    x * x = 0 :=
  C.sector_mul_eq_zero_of_ne hg hx hx (Ne.symm hne)

/-- Galois Adjoint Character = Position Difference:
on `A_{k, m}(g)`, inner conjugation `g x g⁻¹` scales by `ζ^k * ζ^{-m}`. -/
theorem ad_on_sector {g : Aˣ} (hg : g ^ n = 1) {k m : ℕ} {x : A}
    (hx : C.InSector g k m x) :
    (g : A) * x * ((g⁻¹ : Aˣ) : A) = ((C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ m) * x := by
  have hleft : (g : A) * x = (C.ζ : A) ^ k * x := by
    calc
      (g : A) * x = (g : A) * (C.charProj g k * x) := by rw [hx.1]
      _ = ((g : A) * C.charProj g k) * x := by rw [mul_assoc]
      _ = (C.ζ : A) ^ k * (C.charProj g k * x) := by rw [C.mul_charProj_left hg k, mul_assoc]
      _ = (C.ζ : A) ^ k * x := by rw [hx.1]
  have hright_g : x * (g : A) = (C.ζ : A) ^ m * x := by
    calc
      x * (g : A) = (x * C.charProj g m) * (g : A) := by rw [hx.2]
      _ = x * (C.charProj g m * (g : A)) := by rw [mul_assoc]
      _ = x * ((C.ζ : A) ^ m * C.charProj g m) := by rw [C.mul_charProj_right hg m]
      _ = (C.ζ : A) ^ m * (x * C.charProj g m) := by rw [← mul_assoc, ← C.ζ_pow_central, mul_assoc]
      _ = (C.ζ : A) ^ m * x := by rw [hx.2]
  have hright : x * ((g⁻¹ : Aˣ) : A) = ((C.ζ⁻¹ : Aˣ) : A) ^ m * x := by
    have hmul := congr_arg (fun t => ((C.ζ⁻¹ : Aˣ) : A) ^ m * t * ((g⁻¹ : Aˣ) : A)) hright_g
    have hcancel : ((C.ζ⁻¹ : Aˣ) : A) ^ m * (C.ζ : A) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow, inv_mul_cancel, Units.val_one]
    have hl : ((C.ζ⁻¹ : Aˣ) : A) ^ m * (x * (g : A)) * ((g⁻¹ : Aˣ) : A) =
        ((C.ζ⁻¹ : Aˣ) : A) ^ m * x := by
      simp [mul_assoc]
    have hr : ((C.ζ⁻¹ : Aˣ) : A) ^ m * ((C.ζ : A) ^ m * x) * ((g⁻¹ : Aˣ) : A) =
        x * ((g⁻¹ : Aˣ) : A) := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hl, hr] at hmul
    exact hmul.symm
  rw [hleft, mul_assoc, hright, ← mul_assoc]

/-! ## Node 3: Weyl–Heisenberg Pair (`g h = ζ h g`) & Temperley–Lieb / MUB Contraction -/

/-- Cyclic Galois Shift of Cyclotomic Projectors:
if `g h = ζ h g`, then conjugating `e_k(g)` by `h` shifts `k ↦ k + 1`. -/
theorem weyl_conj_charProj {g h : Aˣ}
    (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A)) (k : ℕ) :
    (h : A) * C.charProj g k * ((h⁻¹ : Aˣ) : A) = C.charProj g (k + 1) := by
  have hstep : (h : A) * (g : A) * ((h⁻¹ : Aˣ) : A) = ((C.ζ⁻¹ : Aˣ) : A) * (g : A) := by
    have h1 := congr_arg (fun t => ((C.ζ⁻¹ : Aˣ) : A) * t * ((h⁻¹ : Aˣ) : A)) hweyl
    simpa [mul_assoc] using h1.symm
  have hpow : ∀ j : ℕ, (h : A) * (g : A) ^ j * ((h⁻¹ : Aˣ) : A) =
      ((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (h : A) * (g : A) ^ (j + 1) * ((h⁻¹ : Aˣ) : A)
            = ((h : A) * (g : A) ^ j * ((h⁻¹ : Aˣ) : A)) *
                ((h : A) * (g : A) * ((h⁻¹ : Aˣ) : A)) := by
                  have hc : ((h⁻¹ : Aˣ) : A) * (h : A) = 1 := by
                    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
                  rw [pow_succ (g : A) j,
                    mul_assoc ((h : A) * (g : A) ^ j) ((h⁻¹ : Aˣ) : A)
                      (((h : A) * (g : A)) * ((h⁻¹ : Aˣ) : A)),
                    ← mul_assoc ((h⁻¹ : Aˣ) : A) ((h : A) * (g : A)) ((h⁻¹ : Aˣ) : A),
                    ← mul_assoc ((h⁻¹ : Aˣ) : A) (h : A) (g : A), hc, one_mul,
                    ← mul_assoc ((h : A) * (g : A) ^ j) (g : A) ((h⁻¹ : Aˣ) : A),
                    mul_assoc (h : A) ((g : A) ^ j) (g : A)]
        _ = (((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j) * (((C.ζ⁻¹ : Aˣ) : A) * (g : A)) := by
              rw [ih, hstep]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j + 1) * (g : A) ^ (j + 1) := by
              rw [← mul_assoc, ← C.ζ_inv_central (((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j),
                ← mul_assoc, ← pow_succ' ((C.ζ⁻¹ : Aˣ) : A) j, mul_assoc,
                ← pow_succ (g : A) j]
  unfold charProj
  rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine congrArg (fun t => ((C.nU⁻¹ : Aˣ) : A) * t) (Finset.sum_congr rfl ?_)
  intro j _
  rw [← mul_assoc]
  rw [mul_assoc (h : A) (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) ((h⁻¹ : Aˣ) : A),
    mul_assoc (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) ((g : A) ^ j) ((h⁻¹ : Aˣ) : A),
    ← mul_assoc (h : A) (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) ((g : A) ^ j * ((h⁻¹ : Aˣ) : A)),
    ← C.ζ_inv_pow_central (j * k) (h : A),
    mul_assoc (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) (h : A) ((g : A) ^ j * ((h⁻¹ : Aˣ) : A)),
    ← mul_assoc (h : A) ((g : A) ^ j) ((h⁻¹ : Aˣ) : A), hpow j, ← mul_assoc, ← pow_add,
    mul_add, mul_one]

theorem weyl_pow_mul_charProj {g h : Aˣ}
    (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A)) (j k : ℕ) :
    (h : A) ^ j * C.charProj g k = C.charProj g (k + j) * (h : A) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (h : A) * C.charProj g (k + j) = C.charProj g (k + j + 1) * (h : A) := by
      have hc := congr_arg (· * (h : A)) (C.weyl_conj_charProj hweyl (k + j))
      simpa [mul_assoc] using hc
    calc
      (h : A) ^ (j + 1) * C.charProj g k
          = (h : A) * ((h : A) ^ j * C.charProj g k) := by rw [pow_succ', mul_assoc]
      _ = (h : A) * (C.charProj g (k + j) * (h : A) ^ j) := by rw [ih]
      _ = ((h : A) * C.charProj g (k + j)) * (h : A) ^ j := by rw [← mul_assoc]
      _ = C.charProj g (k + (j + 1)) * (h : A) ^ (j + 1) := by
            rw [h1, mul_assoc, ← pow_succ', Nat.add_assoc]

/-- Exact Temperley–Lieb / Jones / MUB Contraction for Noncommuting Character Decompositions:
`e_k(g) * e_m(h) * e_k(g) = n⁻¹ * e_k(g)`, yielding the exact non-zero idempotent aporia
`(e_k(g) e_m(h))² - e_k(g) e_m(h) = (n⁻¹ - 1) * e_k(g) e_m(h)`. -/
theorem weyl_charProj_contraction_and_aporia {g h : Aˣ} (hg : g ^ n = 1)
    (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A)) (k m : ℕ) :
    C.charProj g k * C.charProj h m * C.charProj g k =
      ((C.nU⁻¹ : Aˣ) : A) * C.charProj g k ∧
    aporiaIdem (C.charProj g k * C.charProj h m) =
      (((C.nU⁻¹ : Aˣ) : A) - 1) * (C.charProj g k * C.charProj h m) := by
  have hcontr : C.charProj g k * C.charProj h m * C.charProj g k =
      ((C.nU⁻¹ : Aˣ) : A) * C.charProj g k := by
    have hdist : C.charProj g k * C.charProj h m * C.charProj g k =
        ((C.nU⁻¹ : Aˣ) : A) * ∑ j ∈ Finset.range n,
          C.charProj g k * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j * C.charProj g k) := by
      show (C.charProj g k * (((C.nU⁻¹ : Aˣ) : A) *
        ∑ j ∈ Finset.range n, ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j)) * C.charProj g k = _
      rw [mul_assoc,
        mul_assoc (((C.nU⁻¹ : Aˣ) : A))
          (∑ j ∈ Finset.range n, ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j) (C.charProj g k),
        Finset.sum_mul, ← mul_assoc, ← C.nU_inv_central (C.charProj g k), mul_assoc,
        Finset.mul_sum]
    rw [hdist]
    have hterm : ∀ j ∈ Finset.range n,
        C.charProj g k * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j * C.charProj g k) =
          if j = 0 then C.charProj g k else 0 := by
      intro j hj
      calc
        C.charProj g k * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j * C.charProj g k)
            = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) *
                (C.charProj g k * ((h : A) ^ j * C.charProj g k)) := by
                  rw [mul_assoc, ← mul_assoc, ← C.ζ_inv_pow_central (j * m) (C.charProj g k),
                    mul_assoc]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) *
              ((C.charProj g k * C.charProj g (k + j)) * (h : A) ^ j) := by
                rw [C.weyl_pow_mul_charProj hweyl j k,
                  ← mul_assoc (C.charProj g k) (C.charProj g (k + j)) ((h : A) ^ j)]
        _ = if j = 0 then C.charProj g k else 0 := by
              by_cases hj0 : j = 0
              · subst hj0
                rw [ite_eq_left rfl]
                simp only [Nat.zero_mul, pow_zero, Nat.add_zero, one_mul, mul_one]
                rw [C.charProj_mul_charProj hg k k, ite_eq_left rfl]
              · rw [ite_eq_right hj0, C.charProj_mul_charProj hg k (k + j)]
                have hne : k % n ≠ (k + j) % n := by
                  intro hEq
                  have hjlt : j < n := Finset.mem_range.mp hj
                  have hdiv : n ∣ j := by
                    have hkn : k % n < n := Nat.mod_lt _ C.hn
                    have hjn : j % n < n := Nat.mod_lt _ C.hn
                    have h1 : (k % n + j % n) % n = k % n := by
                      rw [← Nat.add_mod]; exact hEq.symm
                    rcases Nat.lt_or_ge (k % n + j % n) n with hlt | hge
                    · rw [Nat.mod_eq_of_lt hlt] at h1
                      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
                    · have hlt2 : k % n + j % n - n < n := by omega
                      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h1
                      omega
                  exact hj0 (Nat.eq_zero_of_dvd_of_lt hdiv hjlt)
                rw [ite_eq_right hne, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr C.hn
    rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => C.charProj g k), ite_eq_left h0mem]
  refine ⟨hcontr, ?_⟩
  unfold aporiaIdem
  calc
    (C.charProj g k * C.charProj h m) * (C.charProj g k * C.charProj h m) -
        C.charProj g k * C.charProj h m
        = (C.charProj g k * C.charProj h m * C.charProj g k) * C.charProj h m -
            C.charProj g k * C.charProj h m := by noncomm_ring
    _ = (((C.nU⁻¹ : Aˣ) : A) * C.charProj g k) * C.charProj h m -
          C.charProj g k * C.charProj h m := by rw [hcontr]
    _ = (((C.nU⁻¹ : Aˣ) : A) - 1) * (C.charProj g k * C.charProj h m) := by noncomm_ring

end CyclotomicData

/-! ## Node 4: Star Position-Order Swap, Galois Conjugation & Master Synthesis -/

section StarAndGaloisSynthesis

variable {A : Type*} [Ring A] [StarRing A]

/-- When `g` is unitary (`g* = g⁻¹`) and `ζ* = ζ⁻¹`, every cyclotomic projector is self-adjoint,
so `star` transposes the position-order grid `A_{k, m}(g) ↦ A_{m, k}(g)`. -/
theorem charProj_star_and_sector_swap {n : ℕ} (C : CyclotomicData A n)
    (hζ_star : star (C.ζ : A) = ((C.ζ⁻¹ : Aˣ) : A))
    {g : Aˣ} (hg : g ^ n = 1) (hg_star : star (g : A) = ((g⁻¹ : Aˣ) : A))
    (k m : ℕ) (x : A) (hx : C.InSector g k m x) :
    IsSelfAdjoint (C.charProj g k) ∧ C.InSector g m k (star x) := by
  have hζinv_star : star ((C.ζ⁻¹ : Aˣ) : A) = (C.ζ : A) := by rw [← hζ_star, star_star]
  have hnU_sa : IsSelfAdjoint (C.nU : A) := by
    show star (C.nU : A) = (C.nU : A)
    rw [C.hnU, star_natCast]
  have hnUinv_star : star ((C.nU⁻¹ : Aˣ) : A) = ((C.nU⁻¹ : Aˣ) : A) := by
    have h1 : star ((C.nU⁻¹ : Aˣ) : A) * (C.nU : A) = 1 := by
      calc
        star ((C.nU⁻¹ : Aˣ) : A) * (C.nU : A)
            = star ((C.nU⁻¹ : Aˣ) : A) * star (C.nU : A) := by rw [hnU_sa.star_eq]
        _ = star ((C.nU : A) * ((C.nU⁻¹ : Aˣ) : A)) := by rw [← star_mul]
        _ = 1 := by simp
    simpa [mul_assoc] using congr_arg (· * ((C.nU⁻¹ : Aˣ) : A)) h1
  have hproj_sa : ∀ r : ℕ, IsSelfAdjoint (C.charProj g r) := by
    intro r
    show star (C.charProj g r) = C.charProj g r
    unfold CyclotomicData.charProj
    rw [star_mul, star_sum, hnUinv_star, C.nU_inv_central]
    congr 1
    have hgn : (g : A) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hg, Units.val_one]
    have hginv_pow : ∀ j : ℕ, j < n → ((g⁻¹ : Aˣ) : A) ^ j = (g : A) ^ (n - j) := by
      intro j hj
      have hmul : ((g⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j = (g : A) ^ (n - j) * (g : A) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj), hgn]
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      have hcancel : (g : A) ^ j * ((g⁻¹ : Aˣ) : A) ^ j = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, mul_inv_cancel, Units.val_one]
      simpa [mul_assoc, hcancel] using congr_arg (· * ((g⁻¹ : Aˣ) : A) ^ j) hmul
    have hsplit : ∀ f : ℕ → A,
        ∑ j ∈ Finset.range n, f j = f 0 + ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
      intro f
      cases n with
      | zero => exact absurd C.hn (Nat.lt_irrefl 0)
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ', add_comm]
    rw [hsplit, hsplit]
    congr 1
    · simp
    · rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      have hj1_lt : j + 1 < n := by omega
      have hidx : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
      rw [hidx]
      have h1 : star (((C.ζ⁻¹ : Aˣ) : A) ^ ((n - (j + 1)) * r) * (g : A) ^ (n - (j + 1))) =
          (g : A) ^ (j + 1) * (C.ζ : A) ^ ((n - (j + 1)) * r) := by
        rw [star_mul, star_pow, star_pow, hg_star, hζinv_star,
          hginv_pow (n - (j + 1)) (by omega), Nat.sub_sub_self (Nat.le_of_lt hj1_lt)]
      have h2 : (C.ζ : A) ^ ((n - (j + 1)) * r) = ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r) := by
        have hmul : (C.ζ : A) ^ ((n - (j + 1)) * r) * (C.ζ : A) ^ ((j + 1) * r) = 1 := by
          rw [← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hj1_lt), pow_mul,
            C.ζ_pow_val, one_pow]
        have hcancel : ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r) * (C.ζ : A) ^ ((j + 1) * r) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, inv_mul_cancel, Units.val_one]
        have h := congr_arg (· * ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r)) hmul
        rw [mul_assoc, C.ζ_pow_central ((j + 1) * r) (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r)),
          hcancel, mul_one, one_mul] at h
        exact h
      rw [h1, h2]
      exact (C.ζ_inv_pow_central ((j + 1) * r) ((g : A) ^ (j + 1))).symm
  refine ⟨hproj_sa k, ?_, ?_⟩
  · calc
      C.charProj g m * star x = star (C.charProj g m) * star x := by rw [(hproj_sa m).star_eq]
      _ = star (x * C.charProj g m) := by rw [← star_mul]
      _ = star x := by rw [hx.2]
  · calc
      star x * C.charProj g k = star x * star (C.charProj g k) := by rw [(hproj_sa k).star_eq]
      _ = star (C.charProj g k * x) := by rw [← star_mul]
      _ = star x := by rw [hx.1]

omit [StarRing A] in
/-- Exact Galois conjugation law on inner automorphisms: `σ ∘ Ad_g ∘ σ⁻¹ = Ad_{σ g}`. -/
theorem galois_conj_inner (σ : A ≃+* A) (g : Aˣ) (x : A) :
    σ ((g : A) * σ.symm x * ((g⁻¹ : Aˣ) : A)) =
      σ (g : A) * x * σ ((g⁻¹ : Aˣ) : A) := by
  simp [map_mul]

/-- Master Synthesis coagulating:
1. Roots of identity generating roots of zero (`(invShear b - invEps)² = 0`) and infinite shears.
2. Exact degree-3 noncommutative cyclotomic order defect.
3. Completeness, off-diagonal root-of-zero collapse (`x² = 0` on `A_{k, m}`, `k ≢ m`), and Galois
   difference character `Ad_g = ζ^{k-m}` on `A_{k, m}(g)`.
4. Star position-order transposition `A_{k, m} ↦ A_{m, k}`.
5. Exact Weyl–Heisenberg Temperley–Lieb/MUB contraction `e_k(g) e_m(h) e_k(g) = n⁻¹ e_k(g)` and
   non-zero idempotent aporia of sequential character filtering. -/
theorem master_noncomm_cyclotomic_galois_synthesis {n : ℕ} (C : CyclotomicData A n)
    (hζ_star : star (C.ζ : A) = ((C.ζ⁻¹ : Aˣ) : A))
    {g h : Aˣ} (hg : g ^ n = 1) (hg_star : star (g : A) = ((g⁻¹ : Aˣ) : A))
    (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A))
    {k m : ℕ} (hne : k % n ≠ m % n) (x : A) (hx : C.InSector g k m x) (b : A) :
    ((invShear b - invEps) * (invShear b - invEps) = 0 ∧
      nilpUpper b * projPlus = 0 ∧ projPlus * nilpUpper b = nilpUpper b) ∧
    (∑ r ∈ Finset.range n, C.charProj g r = 1 ∧ x * x = 0) ∧
    ((g : A) * x * ((g⁻¹ : Aˣ) : A) = ((C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ m) * x ∧
      C.InSector g m k (star x)) ∧
    (C.charProj g k * C.charProj h m * C.charProj g k = ((C.nU⁻¹ : Aˣ) : A) * C.charProj g k ∧
      aporiaIdem (C.charProj g k * C.charProj h m) =
        (((C.nU⁻¹ : Aˣ) : A) - 1) * (C.charProj g k * C.charProj h m)) := by
  have hroot := roots_of_one_gap_is_root_of_zero b
  have hasym := asymmetric_zero_divisor b
  have hstar := charProj_star_and_sector_swap C hζ_star hg hg_star k m x hx
  have hweyl_c := C.weyl_charProj_contraction_and_aporia hg hweyl k m
  exact ⟨⟨by rw [hroot.2.2.1]; exact hroot.2.2.2.1, hasym.1, hasym.2⟩,
    ⟨C.sum_charProj_eq_one, C.offDiag_sector_sq_zero hg hx hne⟩,
    ⟨C.ad_on_sector hg hx, hstar.2⟩,
    hweyl_c⟩

end StarAndGaloisSynthesis

end InfoGeometry.Canonical.NoncommCyclotomicGalois
