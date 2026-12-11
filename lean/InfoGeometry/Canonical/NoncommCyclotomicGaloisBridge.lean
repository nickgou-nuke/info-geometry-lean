/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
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

set_option autoImplicit false

/-!
# Noncommutative Cyclotomic Galois, Position-Order Grids, & Weyl–Heisenberg Contractions (F13–F17)

This module formalizes F13–F17 while deduplicating shared primitives against
`SplitAtomDoubling.Basic` (`Block2`, `repeated`, `twisted`),
`ChiralKreinCayleyDicksonBridge` (`projPlus`, `projMinus`, `sheetSwap`, `leftCol`),
`TomitaMobiusKreinR3Bridge` (`gradeEps`),
`OpCDCayleyDicksonCocycle` (`OpCD`, `OpCD.galoisZ2Equiv`, `mat2C_noncomm_witness`), and
`AlbertCayleyDickson` (`cdGaloisZ2`, `OpCyclotomic3`, `zornGaloisZ3`):

1. **F13–F14 (Roots of Identity Generating Roots of Zero & Order-Dependent Cyclotomic Defects)**:
   - `aporiaIdem`, `invEps`, `invShear`, `nilpUpper`, `roots_of_one_gap_is_root_of_zero`,
     `asymmetric_zero_divisor`, `anticomm_roots_to_dual_nilpotents`.
   - `noncomm_cyclotomic2_order_defect`, `noncomm_cyclotomic3_order_defect`.
2. **F15–F17 (`CyclotomicData`, Position-Order Grid `A_{k,m}`, Weyl–Heisenberg Contraction, & Star Swap)**:
   - `structure CyclotomicData` with closed T17 witness `cyclotomicDataInhabitedWitness` and
     `instInhabitedCyclotomicData1`.
   - `charProj`, `charProj_mod`, `mul_charProj_left`, `mul_charProj_right`, `pow_mul_charProj`,
     `charProj_mul_charProj`, `sum_charProj_eq_one`, `InSector`, `sector_mul_eq_zero_of_ne`,
     `offDiag_sector_sq_zero`, `ad_on_sector`.
   - `weyl_conj_charProj`, `weyl_pow_mul_charProj`, `weyl_charProj_contraction_and_aporia`
     (Temperley–Lieb / MUB contraction `e_k(g) e_m(h) e_k(g) = n⁻¹ e_k(g)` and idempotent aporia).
   - `charProj_star_and_sector_swap`, `galois_conj_inner`, `master_noncomm_cyclotomic_galois_synthesis`.
3. **Concrete `n = 2` & `n = 3` Repository Bridges**:
   - `n = 2` on `Block2 A` (`block2CyclotomicData2`, `invEpsUnit`, `sheetSwapUnit`,
     `charProj invEpsUnit 0 = projPlus`, `charProj invEpsUnit 1 = projMinus`,
     `nilpUpper b ∈ A_{0,1}`, `!![0, 0; q, 0] ∈ A_{1,0}`, MUB contraction `P_g P_h P_g = (2⁻¹) P_g`,
     and `OpCD.galoisZ2Equiv` / `cdGaloisZ2` compatibility).
   - `n = 3` on `OpCyclotomic3 A` (`scoped instance instRingOpCyclotomic3` reusing existing
     operations without diamond, `opCyclotomic3CyclotomicData3`, `noncomm_cyclotomic3_order_defect`)
     and `zornGaloisZ3` `Z₃`-orbit projection on `OpZornMatrix A`
     (`opZornMatrix_cyclotomic_galois_automorphism_group`).
-/

noncomputable section

namespace InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge

open Matrix Finset
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion

/-! ## T16 Non-Commutativity Witness on `Mat2C` -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (InfoGeometry.Algebra.FiniteSpin.J_plus : Matrix (Fin 2) (Fin 2) ℂ) *
        InfoGeometry.Algebra.FiniteSpin.J_minus ≠
      InfoGeometry.Algebra.FiniteSpin.J_minus *
        InfoGeometry.Algebra.FiniteSpin.J_plus :=
  InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.mat2C_noncomm_witness

/-! ## Node 1 (F13–F14): Roots of Identity, Roots of Zero, & Cyclotomic Defects -/

/-- Idempotent aporia defect `x * x - x`. -/
def aporiaIdem {A : Type*} [Ring A] (x : A) : A := x * x - x

section RootsOfIdentityAndZero

variable {A : Type*} [Ring A]

/-- Diagonal grading involution `diag(1, -1)` on `Block2 A`, reusing `TomitaMobiusKreinR3Bridge.gradeEps`. -/
def invEps : Block2 A := gradeEps

@[simp] theorem invEps_eq_gradeEps : (invEps : Block2 A) = gradeEps := rfl

@[simp] theorem invEps_eq_twisted : (invEps : Block2 A) = twisted (1 : A) := rfl

@[simp] theorem invEps_eq_kreinMetric_neg_one : (invEps : Block2 A) = kreinMetric (-1 : A) := rfl

/-- Upper-triangular shear involution `!![1, b; 0, -1]` on `Block2 A`. -/
def invShear (b : A) : Block2 A := !![(1 : A), b; 0, -1]

/-- Strictly upper-triangular nilpotent `!![0, b; 0, 0]` on `Block2 A`. -/
def nilpUpper (b : A) : Block2 A := !![(0 : A), b; 0, 0]

/-- **F13**: Difference of two involutions (`invShear b` and `invEps`) is a square root of zero
(`nilpUpper b`), while their product generates infinite unipotent shears `(invEps * invShear b)^k`. -/
theorem roots_of_one_gap_is_root_of_zero (b : A) :
    (invEps : Block2 A) * invEps = 1 ∧
    invShear b * invShear b = 1 ∧
    invShear b - invEps = nilpUpper b ∧
    nilpUpper b * nilpUpper b = 0 ∧
    (∀ k : ℕ, (invEps * invShear b) ^ k = !![(1 : A), (k : A) * b; 0, 1]) ∧
    (invShear b * invEps) * (invEps * invShear b) = 1 := by
  have h1 : (invEps : Block2 A) * invEps = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invEps, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : invShear b * invShear b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hgap : invShear b - invEps = nilpUpper b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invShear, invEps, gradeEps, twisted, nilpUpper]
  have hnil : nilpUpper b * nilpUpper b = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : invEps * invShear b = !![(1 : A), b; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invEps, gradeEps, twisted, invShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, (invEps * invShear b) ^ k = !![(1 : A), (k : A) * b; 0, 1] := by
    intro k
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih, hprod]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ, add_mul]; try abel)
  have hrev : (invShear b * invEps) * (invEps * invShear b) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invEps, gradeEps, twisted, invShear, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1, h2, hgap, hnil, hpow, hrev⟩

/-- **F13**: Asymmetric zero-divisor action of `projPlus` on `nilpUpper b`. -/
theorem asymmetric_zero_divisor (b : A) :
    nilpUpper b * projPlus = 0 ∧ projPlus * nilpUpper b = nilpUpper b := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, projPlus, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, projPlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- **F13**: Anticommuting roots `E^2 = 1`, `I^2 = -1`, `E * I = -(I * E)` generate dual
nilpotents `E ± I` whose ordered products separate the Peirce sectors of `E * I`. -/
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
      _ = (4 : A) := by
        have h4 : (4 : A) = 4 • (1 : A) := (nsmul_one 4).symm
        rw [h4]
        noncomm_ring
  · calc
      (E - I) * (E + I) - (E + I) * (E - I) = (2 : A) * (E * I) - (2 : A) * (I * E) := by
        noncomm_ring
      _ = (2 : A) * (E * I) - (2 : A) * (-(E * I)) := by rw [hIE]
      _ = (4 : A) * (E * I) := by noncomm_ring
  · calc
      (E * I) * (E * I) = E * (I * E) * I := by noncomm_ring
      _ = E * (-(E * I)) * I := by rw [hIE]
      _ = -((E * E) * (I * I)) := by noncomm_ring
      _ = -(1 * (-1)) := by rw [hE, hI]
      _ = 1 := by simp

end RootsOfIdentityAndZero

section CyclotomicDefects

variable {A : Type*} [Ring A]

/-- **F14**: Noncommutative degree-2 cyclotomic factor-order commutator defect. -/
theorem noncomm_cyclotomic2_order_defect (x y : A) :
    (x - y) * (x + y) - (x * x - y * y) = x * y - y * x ∧
    (x + y) * (x - y) - (x * x - y * y) = -(x * y - y * x) := by
  constructor <;> noncomm_ring

/-- **F14**: Noncommutative degree-3 cyclotomic factor-order defect for `ω^3 = 1`, `1 + ω + ω^2 = 0`. -/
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

/-! ## Node 2 (F15–F16): `CyclotomicData`, Position-Order Grid `A_{k,m}`, & Weyl–Heisenberg Contractions -/

/-- Cyclotomic Fourier-projector data of order `n > 0` in a noncommutative ring `A`:
invertible normalization `nU = (n : A)` and central primitive `n`-th root `ζ : Aˣ`. -/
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

/-- Closed T17 constructive inhabitant witness for `CyclotomicData` at `(ℤ, 1)`. -/
def cyclotomicDataInhabitedWitness : CyclotomicData ℤ 1 :=
  ⟨⟨1, 1⟩, Nat.one_pos, by simp, fun a => by simp, by simp, fun r hr0 hrn => by omega⟩

/-- Closed T17 `Inhabited` instance for `CyclotomicData ℤ 1`. -/
instance instInhabitedCyclotomicData1 : Inhabited (CyclotomicData ℤ 1) :=
  ⟨cyclotomicDataInhabitedWitness⟩

/-- A non-degenerate order-two model: in `ZMod 3`, the class `2` is both an
invertible normalization and a central square root of one, and `1 + 2 = 0`. -/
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

/-- The cyclotomic data carrier has a concrete non-degenerate inhabitant at order two. -/
instance instInhabitedCyclotomicDataZMod3 : Inhabited (CyclotomicData (ZMod 3) 2) :=
  ⟨zmod3CyclotomicData2⟩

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

/-- Cyclotomic character projector `e_k(g) = n⁻¹ ∑_{j=0}^{n-1} ζ^{-jk} g^j`. -/
def charProj (g : Aˣ) (k : ℕ) : A :=
  ((C.nU⁻¹ : Aˣ) : A) * ∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) * ((g : A) ^ j)

theorem charProj_mod (g : Aˣ) (k : ℕ) : C.charProj g (k % n) = C.charProj g k := by
  unfold charProj
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_comm j (k % n), Nat.mul_comm j k, pow_mul, pow_mul, C.ζ_inv_pow_mod k]

private theorem sum_range_shift {f : ℕ → A} (hf : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j := by
  have h1 := Finset.sum_range_succ f n
  have h2 := Finset.sum_range_succ' f n
  rw [hf] at h1
  exact add_right_cancel (h2.symm.trans h1)

theorem mul_charProj_left {g : Aˣ} (hg : g ^ n = 1) (k : ℕ) :
    (g : A) * C.charProj g k = (C.ζ : A) ^ k * C.charProj g k := by
  have hgn : (g : A) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hg, Units.val_one]
  unfold charProj
  conv_lhs => rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, Finset.mul_sum]
  conv_rhs => rw [← mul_assoc, C.ζ_pow_central, mul_assoc, Finset.mul_sum]
  have hterm : ∀ j, (g : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) =
      (C.ζ : A) ^ k * (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k) * (g : A) ^ (j + 1)) := by
    intro j
    have hcancel : (C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((C.ζ⁻¹ : Aˣ) : A) ^ k =
        ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) := by
      rw [C.ζ_pow_central, mul_assoc]
      have h1 : (C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ k = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, mul_inv_cancel, Units.val_one]
      rw [h1, mul_one]
    calc
      (g : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j)
          = ((g : A) * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) * (g : A) ^ j := by rw [mul_assoc]
      _ = (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A)) * (g : A) ^ j := by rw [C.ζ_inv_pow_central]
      _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ (j + 1) := by rw [mul_assoc, ← pow_succ']
      _ = ((C.ζ : A) ^ k * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((C.ζ⁻¹ : Aˣ) : A) ^ k) *
            (g : A) ^ (j + 1) := by rw [hcancel]
      _ = (C.ζ : A) ^ k * (((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * k) * (g : A) ^ (j + 1)) := by
            rw [Nat.succ_mul, pow_add _ (j * k) k]
            simp only [mul_assoc]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  apply sum_range_shift (f := fun i => ((C.ζ⁻¹ : Aˣ) : A) ^ (i * k) * (g : A) ^ i)
  simp [pow_mul, C.ζ_inv_pow_val, hgn]

theorem mul_charProj_right {g : Aˣ} (hg : g ^ n = 1) (k : ℕ) :
    C.charProj g k * (g : A) = (C.ζ : A) ^ k * C.charProj g k := by
  have hcomm : C.charProj g k * (g : A) = (g : A) * C.charProj g k := by
    unfold charProj
    rw [mul_assoc, Finset.sum_mul]
    conv_rhs => rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    calc
      (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) * (g : A)
          = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ (j + 1) := by rw [mul_assoc, ← pow_succ]
      _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((g : A) * (g : A) ^ j) := by rw [← pow_succ']
      _ = (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A)) * (g : A) ^ j := by rw [← mul_assoc]
      _ = ((g : A) * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k)) * (g : A) ^ j := by rw [C.ζ_inv_pow_central]
      _ = (g : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) := by rw [mul_assoc]
  rw [hcomm, C.mul_charProj_left hg k]

theorem pow_mul_charProj {g : Aˣ} (hg : g ^ n = 1) (j k : ℕ) :
    (g : A) ^ j * C.charProj g k = ((C.ζ : A) ^ k) ^ j * C.charProj g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (g : A) ^ (j + 1) * C.charProj g k
          = (g : A) * ((g : A) ^ j * C.charProj g k) := by rw [pow_succ', mul_assoc]
      _ = (g : A) * (((C.ζ : A) ^ k) ^ j * C.charProj g k) := by rw [ih]
      _ = ((g : A) * ((C.ζ : A) ^ k) ^ j) * C.charProj g k := by rw [← mul_assoc]
      _ = (((C.ζ : A) ^ k) ^ j * (g : A)) * C.charProj g k := by
            rw [← pow_mul, C.ζ_pow_central, pow_mul]
      _ = ((C.ζ : A) ^ k) ^ j * ((g : A) * C.charProj g k) := by rw [mul_assoc]
      _ = ((C.ζ : A) ^ k) ^ (j + 1) * C.charProj g k := by
            rw [C.mul_charProj_left hg k, ← mul_assoc, ← pow_succ]

theorem charProj_mul_charProj {g : Aˣ} (hg : g ^ n = 1) (k m : ℕ) :
    C.charProj g k * C.charProj g m = if k % n = m % n then C.charProj g m else 0 := by
  have hcalc : C.charProj g k * C.charProj g m =
      ((C.nU⁻¹ : Aˣ) : A) *
        (∑ j ∈ Finset.range n, (((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m) ^ j) *
        C.charProj g m := by
    conv_lhs => arg 1; unfold charProj
    rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hpow_comm : (((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m) ^ j =
        ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((C.ζ : A) ^ m) ^ j := by
      have hcm : Commute (((C.ζ⁻¹ : Aˣ) : A) ^ k) ((C.ζ : A) ^ m) :=
        C.ζ_inv_pow_central k ((C.ζ : A) ^ m)
      rw [hcm.mul_pow, ← pow_mul, mul_comm k j]
    rw [mul_assoc, C.pow_mul_charProj hg j m, ← mul_assoc, ← hpow_comm]
  rw [hcalc]
  split_ifs with hmod
  · have h1 : ((C.ζ⁻¹ : Aˣ) : A) ^ k * (C.ζ : A) ^ m = 1 := by
      rw [C.ζ_inv_pow_mod k, C.ζ_pow_mod m, hmod]
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow, inv_mul_cancel, Units.val_one]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← C.hnU,
      Units.inv_mul, one_mul]
  · rw [C.ζ_ratio_sum_zero hmod, mul_zero, zero_mul]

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
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj0)]
      have hsum0 := C.ζ_inv_sum (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
      rw [hsum0, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr C.hn
  rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => (n : A)),
    ite_eq_left_iff.mpr (fun h => absurd h0mem h), ← C.hnU, Units.inv_mul]

/-- Position-order Peirce sector `A_{k,m}(g) = e_k(g) A e_m(g)`. -/
def InSector (g : Aˣ) (k m : ℕ) (x : A) : Prop :=
  C.charProj g k * x = x ∧ x * C.charProj g m = x

theorem sector_mul_eq_zero_of_ne {g : Aˣ} (hg : g ^ n = 1) {k m m' ℓ : ℕ} {x y : A}
    (hx : C.InSector g k m x) (hy : C.InSector g m' ℓ y) (hne : m % n ≠ m' % n) :
    x * y = 0 := by
  calc
    x * y = (x * C.charProj g m) * (C.charProj g m' * y) := by rw [hx.2, hy.1]
    _ = x * (C.charProj g m * C.charProj g m') * y := by noncomm_ring
    _ = 0 := by
      rw [C.charProj_mul_charProj hg m m', ite_eq_right_iff.mpr (fun h => absurd h hne),
        mul_zero, zero_mul]

theorem offDiag_sector_sq_zero {g : Aˣ} (hg : g ^ n = 1) {k m : ℕ} {x : A}
    (hx : C.InSector g k m x) (hne : k % n ≠ m % n) :
    x * x = 0 :=
  C.sector_mul_eq_zero_of_ne hg hx hx (Ne.symm hne)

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

/-! ## Node 3 (F17): Weyl–Heisenberg Pair (`g h = ζ h g`) & Temperley–Lieb / MUB Contraction -/

/-- Cyclic Galois shift of cyclotomic projectors:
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
                  simp [pow_succ, mul_assoc]
        _ = (((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j) * (((C.ζ⁻¹ : Aˣ) : A) * (g : A)) := by
              rw [ih, hstep]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j + 1) * (g : A) ^ (j + 1) := by
              calc
                (((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j) * (((C.ζ⁻¹ : Aˣ) : A) * (g : A))
                    = ((C.ζ⁻¹ : Aˣ) : A) ^ j * (((g : A) ^ j * ((C.ζ⁻¹ : Aˣ) : A)) * (g : A)) := by
                        simp only [mul_assoc]
                _ = ((C.ζ⁻¹ : Aˣ) : A) ^ j * ((((C.ζ⁻¹ : Aˣ) : A) * (g : A) ^ j) * (g : A)) := by
                      rw [C.ζ_inv_central]
                _ = (((C.ζ⁻¹ : Aˣ) : A) ^ j * ((C.ζ⁻¹ : Aˣ) : A)) * ((g : A) ^ j * (g : A)) := by
                      simp only [mul_assoc]
                _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j + 1) * (g : A) ^ (j + 1) := by
                      rw [← pow_succ, ← pow_succ]
  unfold charProj
  conv_lhs =>
    rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, mul_assoc]
    arg 2
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  calc
    (h : A) * (((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (g : A) ^ j) * ((h⁻¹ : Aˣ) : A)
        = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * ((h : A) * (g : A) ^ j * ((h⁻¹ : Aˣ) : A)) := by
            rw [← mul_assoc, ← C.ζ_inv_pow_central]
            simp only [mul_assoc]
    _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * k) * (((C.ζ⁻¹ : Aˣ) : A) ^ j * (g : A) ^ j) := by
          rw [hpow j]
    _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * (k + 1)) * (g : A) ^ j := by
          rw [← mul_assoc, ← pow_add, Nat.mul_succ]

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

/-- **F17 Exact Temperley–Lieb / Jones / MUB Contraction**:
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
    conv_lhs =>
      arg 1; arg 2; unfold charProj
    conv_lhs =>
      rw [← mul_assoc, ← C.nU_inv_central, mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range n,
        C.charProj g k * ((((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j) * C.charProj g k) =
          if j = 0 then C.charProj g k else 0 := by
      intro j hj
      calc
        C.charProj g k * ((((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) * (h : A) ^ j) * C.charProj g k)
            = (C.charProj g k * ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m)) *
                ((h : A) ^ j * C.charProj g k) := by
                  simp only [mul_assoc]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) *
                (C.charProj g k * ((h : A) ^ j * C.charProj g k)) := by
                  rw [← C.ζ_inv_pow_central, mul_assoc]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) *
              (C.charProj g k * (C.charProj g (k + j) * (h : A) ^ j)) := by
                rw [C.weyl_pow_mul_charProj hweyl j k]
        _ = ((C.ζ⁻¹ : Aˣ) : A) ^ (j * m) *
              ((C.charProj g k * C.charProj g (k + j)) * (h : A) ^ j) := by
                simp only [mul_assoc]
        _ = if j = 0 then C.charProj g k else 0 := by
              by_cases hj0 : j = 0
              · subst hj0
                rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Nat.add_zero,
                  C.charProj_mul_charProj hg k k, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                simp
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hj0)]
                have hne : k % n ≠ (k + j) % n := by
                  intro hEq
                  have hjlt : j < n := Finset.mem_range.mp hj
                  have hdiv : n ∣ j := by
                    have hmod : (k + 0) % n = (k + j) % n := by simpa using hEq
                    have := (Nat.modEq_iff_dvd' (Nat.zero_le j)).mp
                      (Nat.ModEq.add_left_cancel' k hmod)
                    simpa using this
                  exact hj0 (Nat.eq_zero_of_dvd_of_lt hdiv hjlt)
                rw [C.charProj_mul_charProj hg k (k + j),
                  ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr C.hn
    rw [Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => C.charProj g k),
      ite_eq_left_iff.mpr (fun h => absurd h0mem h)]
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
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel C.hn
      conv_lhs => rw [← hsucc, Finset.sum_range_succ']
      rw [add_comm]
    rw [hsplit, hsplit]
    congr 1
    · simp
    · rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      have hj1_lt : j + 1 < n := by omega
      have hidx : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
      rw [hidx, star_mul, star_pow, star_pow, hζinv_star, hg_star]
      have hpow_g : ((g⁻¹ : Aˣ) : A) ^ (n - (j + 1)) = (g : A) ^ (j + 1) := by
        rw [hginv_pow (n - (j + 1)) (by omega)]
        congr 1
        omega
      have hpow_z : (C.ζ : A) ^ ((n - (j + 1)) * r) = ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r) := by
        have hmul : (C.ζ : A) ^ ((n - (j + 1)) * r) * (C.ζ : A) ^ ((j + 1) * r) =
            ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r) * (C.ζ : A) ^ ((j + 1) * r) := by
          rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hj1_lt),
            pow_mul, C.ζ_pow_val, one_pow]
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, inv_mul_cancel, Units.val_one]
        have hcancel : (C.ζ : A) ^ ((j + 1) * r) * ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, mul_inv_cancel, Units.val_one]
        simpa [mul_assoc, hcancel] using
          congr_arg (· * ((C.ζ⁻¹ : Aˣ) : A) ^ ((j + 1) * r)) hmul
      rw [hpow_g, hpow_z]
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

/-- Master Synthesis coagulating F13–F17:
1. Roots of identity generating roots of zero (`(invShear b - invEps)² = 0`) and asymmetric zero divisors.
2. Completeness and off-diagonal root-of-zero collapse (`x² = 0` on `A_{k, m}`, `k ≢ m`).
3. Galois adjoint character `Ad_g = ζ^{k-m}` on `A_{k, m}(g)` and star position-order swap `A_{k, m} ↦ A_{m, k}`.
4. Weyl–Heisenberg Temperley–Lieb/MUB contraction `e_k(g) e_m(h) e_k(g) = n⁻¹ e_k(g)` and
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

/-- Exact Galois conjugation law on inner automorphisms: `σ ∘ Ad_g ∘ σ⁻¹ = Ad_{σ g}`. -/
theorem galois_conj_inner {A : Type*} [Ring A] (σ : A ≃+* A) (g : Aˣ) (x : A) :
    σ ((g : A) * σ.symm x * ((g⁻¹ : Aˣ) : A)) =
      σ (g : A) * x * σ ((g⁻¹ : Aˣ) : A) := by
  simp [map_mul]

/-! ## Concrete `n = 2` Bridge on `Block2 A` & `cdGaloisZ2` / `OpCD.galoisZ2Equiv` -/

section ConcreteN2Block2

variable {A : Type*} [Ring A]

/-- Grading involution `invEps` as a unit in `(Block2 A)ˣ`. -/
def invEpsUnit : (Block2 A)ˣ where
  val := invEps
  inv := invEps
  val_inv := (roots_of_one_gap_is_root_of_zero (0 : A)).1
  inv_val := (roots_of_one_gap_is_root_of_zero (0 : A)).1

/-- Sheet-exchange involution `sheetSwap` as a unit in `(Block2 A)ˣ`. -/
def sheetSwapUnit : (Block2 A)ˣ where
  val := sheetSwap
  inv := sheetSwap
  val_inv := sheetSwap_sq
  inv_val := sheetSwap_sq

/-- Scalar diagonal unit `repeated u = !![u, 0; 0, u]` in `(Block2 A)ˣ`. -/
def repeatedUnit (u : Aˣ) : (Block2 A)ˣ where
  val := repeated (u : A)
  inv := repeated (↑u⁻¹ : A)
  val_inv := by
    change repeatedHom (u : A) * repeatedHom (↑u⁻¹ : A) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  inv_val := by
    change repeatedHom (↑u⁻¹ : A) * repeatedHom (u : A) = 1
    rw [← map_mul, Units.inv_mul, map_one]

@[simp] theorem invEpsUnit_val : ((invEpsUnit : (Block2 A)ˣ) : Block2 A) = invEps := rfl

@[simp] theorem invEpsUnit_inv_val : ((invEpsUnit⁻¹ : (Block2 A)ˣ) : Block2 A) = invEps := rfl

@[simp] theorem sheetSwapUnit_val : ((sheetSwapUnit : (Block2 A)ˣ) : Block2 A) = sheetSwap := rfl

@[simp] theorem sheetSwapUnit_inv_val : ((sheetSwapUnit⁻¹ : (Block2 A)ˣ) : Block2 A) = sheetSwap := rfl

@[simp] theorem repeatedUnit_val (u : Aˣ) : (repeatedUnit u : Block2 A) = repeated (u : A) := rfl

@[simp] theorem repeatedUnit_inv_val (u : Aˣ) :
    ((↑(repeatedUnit u)⁻¹ : Block2 A)) = repeated (↑u⁻¹ : A) := rfl

theorem invEpsUnit_sq : (invEpsUnit : (Block2 A)ˣ) ^ 2 = 1 :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
    exact (roots_of_one_gap_is_root_of_zero (0 : A)).1)

theorem sheetSwapUnit_sq : (sheetSwapUnit : (Block2 A)ˣ) ^ 2 = 1 :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
    exact sheetSwap_sq)

/-- Concrete `n = 2` cyclotomic data on `Block2 A` whenever `2` is a unit `two : Aˣ`
(`nU = repeated two`, `ζ = -1`). -/
def block2CyclotomicData2 (two : Aˣ) (htwo : (two : A) = 2) : CyclotomicData (Block2 A) 2 :=
  ⟨⟨repeatedUnit two, -1⟩,
    by omega,
    by
      have h2 : ((2 : ℕ) : Block2 A) = 1 + 1 := by
        rw [Nat.cast_two, ← one_add_one_eq_two]
      have h2A : (2 : A) = 1 + 1 := (one_add_one_eq_two (R := A)).symm
      rw [h2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [repeatedUnit, repeated, htwo, h2A],
    fun M => by simp,
    by simp,
    fun r hr0 hrn => by
      have hr1 : r = 1 := by omega
      subst hr1
      simp [Finset.sum_range_succ]⟩

theorem invEps_sheetSwap_weyl (two : Aˣ) (htwo : (two : A) = 2) :
    ((invEpsUnit : (Block2 A)ˣ) : Block2 A) * ((sheetSwapUnit : (Block2 A)ˣ) : Block2 A) =
      ((block2CyclotomicData2 two htwo).ζ : Block2 A) *
        ((sheetSwapUnit : (Block2 A)ˣ) : Block2 A) * ((invEpsUnit : (Block2 A)ˣ) : Block2 A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CyclotomicData.ζ, block2CyclotomicData2, invEpsUnit, sheetSwapUnit, invEps, gradeEps, twisted,
      sheetSwap, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem block2_charProj_zero (two : Aˣ) (htwo : (two : A) = 2) :
    (block2CyclotomicData2 two htwo).charProj invEpsUnit 0 = projPlus := by
  have h2inv : (↑two⁻¹ : A) * (1 + 1) = 1 := by
    rw [one_add_one_eq_two, ← htwo, Units.inv_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CyclotomicData.charProj, CyclotomicData.nU, CyclotomicData.ζ, block2CyclotomicData2,
      repeatedUnit, repeated, invEpsUnit, invEps, gradeEps, twisted, projPlus,
      Finset.sum_range_succ, Matrix.mul_apply, Fin.sum_univ_two, h2inv]

@[simp] theorem block2_charProj_one (two : Aˣ) (htwo : (two : A) = 2) :
    (block2CyclotomicData2 two htwo).charProj invEpsUnit 1 = projMinus := by
  have h2inv : (↑two⁻¹ : A) * (1 + 1) = 1 := by
    rw [one_add_one_eq_two, ← htwo, Units.inv_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CyclotomicData.charProj, CyclotomicData.nU, CyclotomicData.ζ, block2CyclotomicData2,
      repeatedUnit, repeated, invEpsUnit, invEps, gradeEps, twisted, projMinus,
      Finset.sum_range_succ, Matrix.mul_apply, Fin.sum_univ_two, h2inv]

theorem block2_nilpUpper_inSector (two : Aˣ) (htwo : (two : A) = 2) (b : A) :
    (block2CyclotomicData2 two htwo).InSector invEpsUnit 0 1 (nilpUpper b) := by
  refine ⟨?_, ?_⟩
  · rw [block2_charProj_zero two htwo]
    exact (asymmetric_zero_divisor b).2
  · rw [block2_charProj_one two htwo]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, projMinus, Matrix.mul_apply, Fin.sum_univ_two]

theorem block2_nilpLower_inSector (two : Aˣ) (htwo : (two : A) = 2) (q : A) :
    (block2CyclotomicData2 two htwo).InSector invEpsUnit 1 0 !![(0 : A), 0; q, 0] := by
  refine ⟨?_, ?_⟩
  · rw [block2_charProj_one two htwo]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projMinus, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [block2_charProj_zero two htwo]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projPlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Concrete `n = 2` MUB / Temperley–Lieb Contraction on `Block2 A`**:
`charProj invEpsUnit k * charProj sheetSwapUnit m * charProj invEpsUnit k = repeated two⁻¹ * charProj invEpsUnit k`,
specializing at `(k, m) = (0, 0)` to `projPlus * P_h * projPlus = repeated two⁻¹ * projPlus`. -/
theorem block2_n2_mub_contraction_and_sectors (two : Aˣ) (htwo : (two : A) = 2)
    (k m : ℕ) (b q : A) :
    let C := block2CyclotomicData2 two htwo
    (C.charProj invEpsUnit k * C.charProj sheetSwapUnit m * C.charProj invEpsUnit k =
        repeated (↑two⁻¹ : A) * C.charProj invEpsUnit k ∧
      aporiaIdem (C.charProj invEpsUnit k * C.charProj sheetSwapUnit m) =
        (repeated (↑two⁻¹ : A) - 1) * (C.charProj invEpsUnit k * C.charProj sheetSwapUnit m)) ∧
    (projPlus * C.charProj sheetSwapUnit 0 * projPlus =
      repeated (↑two⁻¹ : A) * projPlus) ∧
    (C.InSector invEpsUnit 0 1 (nilpUpper b) ∧
      C.InSector invEpsUnit 1 0 !![(0 : A), 0; q, 0] ∧
      nilpUpper b * nilpUpper b = 0 ∧
      !![(0 : A), 0; q, 0] * !![(0 : A), 0; q, 0] = 0) := by
  intro C
  have hmub := C.weyl_charProj_contraction_and_aporia invEpsUnit_sq
    (invEps_sheetSwap_weyl two htwo) k m
  have hmub00 := (C.weyl_charProj_contraction_and_aporia invEpsUnit_sq
    (invEps_sheetSwap_weyl two htwo) 0 0).1
  rw [block2_charProj_zero two htwo] at hmub00
  have hup := block2_nilpUpper_inSector two htwo b
  have hlo := block2_nilpLower_inSector two htwo q
  refine ⟨?_, ?_, hup, hlo,
    C.offDiag_sector_sq_zero invEpsUnit_sq hup (by decide),
    C.offDiag_sector_sq_zero invEpsUnit_sq hlo (by decide)⟩
  · simpa [C, CyclotomicData.nU, block2CyclotomicData2, repeatedUnit] using hmub
  · simpa [C, CyclotomicData.nU, block2CyclotomicData2, repeatedUnit] using hmub00

/-- Compatibility of the `n = 2` involution `invEps` on `Block2 A` with `OpCD.galoisZ2Equiv`
via `leftCol` and `AlbertCayleyDickson.cdGaloisZ2` via `OpCD.equivOpCayleyDickson`. -/
theorem block2_n2_galoisZ2_bridge [StarRing A] (Ω : A) (M : Block2 A)
    (z : OpCD A Ω) (Z W : OpCayleyDickson A) :
    leftCol Ω (invEps * M * invEps) = OpCD.galoisZ2Equiv Ω (leftCol Ω M) ∧
    OpCD.galoisZ2Equiv Ω (OpCD.galoisZ2Equiv Ω z) = z ∧
    z + OpCD.galoisZ2Equiv Ω z = OpCD.emb (z.p + z.p) ∧
    OpCD.equivOpCayleyDickson Ω (OpCD.galoisZ2Equiv Ω z) =
      cdGaloisZ2 (OpCD.equivOpCayleyDickson Ω z) ∧
    cdGaloisZ2 (cdGaloisZ2 Z) = Z ∧
    cdGaloisZ2 (cdMul Ω Z W) = cdMul Ω (cdGaloisZ2 Z) (cdGaloisZ2 W) ∧
    Z + cdGaloisZ2 Z = cdEmbed (Z.x + Z.x) := by
  have hcd := cdGaloisZ2_automorphism_and_cyclotomic_degree_doubling Ω Z W
  refine ⟨?_, ?_, ?_, OpCD.equivOpCayleyDickson_galoisZ2 Ω z,
    hcd.1, hcd.2.1, hcd.2.2.1⟩
  · ext
    · simp only [leftCol, invEps, gradeEps, twisted, OpCD.galoisZ2Equiv_apply, OpCD.grading,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    · simp only [leftCol, invEps, gradeEps, twisted, OpCD.galoisZ2Equiv_apply, OpCD.grading,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
        neg_mul, neg_zero]
  · ext <;> simp [OpCD.galoisZ2Equiv_apply]
  · ext <;> simp [OpCD.galoisZ2Equiv_apply, OpCD.emb]

end ConcreteN2Block2

/-! ## Concrete `n = 3` Bridge on `OpCyclotomic3 A` & `zornGaloisZ3` -/

section ConcreteN3Bridges

variable {A : Type*} [Ring A]

/-- Diamond-free `scoped` associative `Ring` instance on `OpCyclotomic3 A`,
explicitly reusing `AlbertCayleyDickson`'s `instZero`, `instOne`, `instAdd`,
`instNeg`, `instSub`, and `instMul` alongside `opCyclotomic3_ring_laws_and_galois_automorphism`. -/
scoped instance instRingOpCyclotomic3 : Ring (OpCyclotomic3 A) where
  add := OpCyclotomic3.instAdd.add
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero := OpCyclotomic3.instZero.zero
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp [add_comm]
  neg := OpCyclotomic3.instNeg.neg
  sub := OpCyclotomic3.instSub.sub
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul := OpCyclotomic3.instMul.mul
  left_distrib x y z := by
    ext <;> (simp [OpCyclotomic3.mul_c0, OpCyclotomic3.mul_c1]; noncomm_ring)
  right_distrib x y z := by
    ext <;> (simp [OpCyclotomic3.mul_c0, OpCyclotomic3.mul_c1]; noncomm_ring)
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by
    ext <;> (simp [OpCyclotomic3.mul_c0, OpCyclotomic3.mul_c1]; noncomm_ring)
  one := OpCyclotomic3.instOne.one
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  npow := npowRec

/-- Primitive cube root `OpCyclotomic3.omega` as a unit in `(OpCyclotomic3 A)ˣ`. -/
def opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ where
  val := OpCyclotomic3.omega
  inv := OpCyclotomic3.omega * OpCyclotomic3.omega
  val_inv := by ext <;> simp [OpCyclotomic3.omega]
  inv_val := by ext <;> simp [OpCyclotomic3.omega]

/-- Embedded unit `OpCyclotomic3.embed u` in `(OpCyclotomic3 A)ˣ`. -/
def opCyclotomic3EmbedUnit (u : Aˣ) : (OpCyclotomic3 A)ˣ where
  val := OpCyclotomic3.embed (u : A)
  inv := OpCyclotomic3.embed (↑u⁻¹ : A)
  val_inv := by ext <;> simp [OpCyclotomic3.embed]
  inv_val := by ext <;> simp [OpCyclotomic3.embed]

@[simp] theorem opCyclotomic3OmegaUnit_val :
    ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) = OpCyclotomic3.omega := rfl

@[simp] theorem opCyclotomic3EmbedUnit_val (u : Aˣ) :
    ((opCyclotomic3EmbedUnit u : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) =
      OpCyclotomic3.embed (u : A) := rfl

theorem opCyclotomic3_omega_central (x : OpCyclotomic3 A) :
    (OpCyclotomic3.omega : OpCyclotomic3 A) * x = x * OpCyclotomic3.omega := by
  ext <;> (simp [OpCyclotomic3.omega]; try abel)

theorem opCyclotomic3_omega_pow3 :
    (OpCyclotomic3.omega : OpCyclotomic3 A) ^ 3 = 1 := by
  ext <;> simp [OpCyclotomic3.omega, pow_succ, pow_zero]

theorem opCyclotomic3_omega_cyc :
    (1 : OpCyclotomic3 A) + OpCyclotomic3.omega + OpCyclotomic3.omega ^ 2 = 0 := by
  ext <;> (simp [OpCyclotomic3.omega, sq]; try abel)

/-- Bridge to `AlbertCayleyDickson.opCyclotomic3_ring_laws_and_galois_automorphism` when `[StarRing A]`. -/
theorem opCyclotomic3_ring_laws_bridge [StarRing A] (x y z : OpCyclotomic3 A) (a b : A) :
    (x * y) * z = x * (y * z) ∧ 1 * x = x ∧ x * 1 = x ∧
    (OpCyclotomic3.omega : OpCyclotomic3 A) * OpCyclotomic3.omega = (⟨-1, -1⟩ : OpCyclotomic3 A) ∧
    (OpCyclotomic3.omega : OpCyclotomic3 A) * OpCyclotomic3.omega + OpCyclotomic3.omega + 1 = 0 ∧
    ((OpCyclotomic3.omega : OpCyclotomic3 A) * OpCyclotomic3.omega) * OpCyclotomic3.omega = 1 := by
  have h := opCyclotomic3_ring_laws_and_galois_automorphism x y z a b
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- General `n = 3` cyclotomic data over any noncommutative ring `A` equipped with
invertible `3` and a central primitive cube root `ω` (`ω^3 = 1`, `1 + ω + ω^2 = 0`). -/
def cyclotomicData3OfRoot (three : Aˣ) (hthree : (three : A) = 3)
    (ω : Aˣ) (hω_central : ∀ a : A, (ω : A) * a = a * (ω : A))
    (hω3 : ω ^ 3 = 1) (hcyc : 1 + (ω : A) + (ω : A) ^ 2 = 0) :
    CyclotomicData A 3 :=
  ⟨⟨three, ω⟩,
    by omega,
    hthree,
    hω_central,
    hω3,
    fun r hr0 hrn => by
      have hω_sq : (ω : A) ^ 3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hω3, Units.val_one]
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_zero, pow_one]
        exact hcyc
      · have h4 : ((ω : A) ^ 2) ^ 2 = (ω : A) := by
          calc
            ((ω : A) ^ 2) ^ 2 = (ω : A) ^ 3 * (ω : A) := by
              simp only [pow_succ, pow_zero, one_mul]; noncomm_ring
            _ = (ω : A) := by rw [hω_sq, one_mul]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, pow_zero, pow_one, h4]
        calc
          1 + (ω : A) ^ 2 + (ω : A) = 1 + (ω : A) + (ω : A) ^ 2 := by abel
          _ = 0 := hcyc⟩

/-- Concrete `n = 3` cyclotomic data on `OpCyclotomic3 A` over any noncommutative ring `A`
with `3 ∈ Aˣ` (such as `Mat2C` or `ℂ`). -/
def opCyclotomic3CyclotomicData3 (three : Aˣ) (hthree : (three : A) = 3) :
    CyclotomicData (OpCyclotomic3 A) 3 :=
  cyclotomicData3OfRoot (opCyclotomic3EmbedUnit three)
    (by
      have h3 : (3 : OpCyclotomic3 A) = 1 + 1 + 1 := by
        rw [← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 1 + 1 + 1 from rfl,
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have h3A : (3 : A) = 1 + 1 + 1 := by
        rw [← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 1 + 1 + 1 from rfl,
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [h3]
      ext <;> simp [opCyclotomic3EmbedUnit, OpCyclotomic3.embed, hthree, h3A])
    opCyclotomic3OmegaUnit
    opCyclotomic3_omega_central
    (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, opCyclotomic3OmegaUnit_val]
      exact opCyclotomic3_omega_pow3))
    opCyclotomic3_omega_cyc

/-- Concrete `Mat2C` unit for `3` (`!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℂ`), inhabiting
`CyclotomicData (OpCyclotomic3 Mat2C) 3` over a noncommutative matrix ring. -/
def mat2CThreeUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![(3 : ℂ), 0; 0, (3 : ℂ)]
  inv := !![(3⁻¹ : ℂ), 0; 0, (3⁻¹ : ℂ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2CThreeUnit_val_eq :
    (mat2CThreeUnit : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
  have h3 : (3 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + 1 + 1 := by
    rw [← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 1 + 1 + 1 from rfl,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [mat2CThreeUnit]; try norm_num)

def mat2COpCyclotomic3Data3 : CyclotomicData (OpCyclotomic3 (Matrix (Fin 2) (Fin 2) ℂ)) 3 :=
  opCyclotomic3CyclotomicData3 mat2CThreeUnit mat2CThreeUnit_val_eq

/-- `OpCyclotomic3 A` instantiates `noncomm_cyclotomic3_order_defect` directly at `ω = OpCyclotomic3.omega`
while providing the `n = 3` cyclotomic projectors `charProj` when `3 ∈ Aˣ`. -/
theorem opCyclotomic3_cyclotomic_defect_and_projectors (three : Aˣ) (hthree : (three : A) = 3)
    (x : OpCyclotomic3 A) :
    (x - 1) * (x - OpCyclotomic3.omega) * (x - OpCyclotomic3.omega ^ 2) =
      (x ^ 3 - 1) - (x - 1) * (OpCyclotomic3.omega * x - x * OpCyclotomic3.omega) ∧
    (x - 1) * (x - OpCyclotomic3.omega ^ 2) * (x - OpCyclotomic3.omega) =
      (x ^ 3 - 1) - (x - 1) * (OpCyclotomic3.omega ^ 2 * x - x * OpCyclotomic3.omega ^ 2) ∧
    ∑ k ∈ Finset.range 3, (opCyclotomic3CyclotomicData3 three hthree).charProj
      opCyclotomic3OmegaUnit k = 1 := by
  have hdef := noncomm_cyclotomic3_order_defect opCyclotomic3_omega_pow3 opCyclotomic3_omega_cyc x
  exact ⟨hdef.1, hdef.2.1, (opCyclotomic3CyclotomicData3 three hthree).sum_charProj_eq_one⟩

/-- The `Z₃`-orbit sum `X + zornGaloisZ3 X + zornGaloisZ3 (zornGaloisZ3 X)` on `OpZornMatrix A`. -/
def zornZ3OrbitSum (X : OpZornMatrix A) : OpZornMatrix A :=
  X + zornGaloisZ3 X + zornGaloisZ3 (zornGaloisZ3 X)

/-- Normalized `Z₃`-orbit projection on `OpZornMatrix A` when `3 ∈ Aˣ`. -/
def zornZ3OrbitProj (three : Aˣ) (X : OpZornMatrix A) : OpZornMatrix A :=
  ⟨(↑three⁻¹ : A), 0, 0, (↑three⁻¹ : A)⟩ * zornZ3OrbitSum X

/-- Connection to `AlbertCayleyDickson.zornGaloisZ3` and
`opZornMatrix_cyclotomic_galois_automorphism_group`: `zornGaloisZ3` has order 3, is a
non-associative ring automorphism on `OpZornMatrix A`, fixes `zornZ3OrbitSum X`, and
fixes the normalized `Z₃`-orbit projector `zornZ3OrbitProj three X` (which is idempotent). -/
theorem zornGaloisZ3_orbit_projection_bridge [StarRing A] (three : Aˣ) (hthree : (three : A) = 3)
    (X Y : OpZornMatrix A) :
    zornGaloisZ3 (zornGaloisZ3 (zornGaloisZ3 X)) = X ∧
    zornGaloisZ3 (X * Y) = zornGaloisZ3 X * zornGaloisZ3 Y ∧
    zornGaloisZ3 (zornZ3OrbitSum X) = zornZ3OrbitSum X ∧
    zornGaloisZ3 (zornZ3OrbitProj three X) = zornZ3OrbitProj three X ∧
    zornZ3OrbitProj three (zornZ3OrbitProj three X) = zornZ3OrbitProj three X := by
  have h := opZornMatrix_cyclotomic_galois_automorphism_group X Y 0 0
  rcases h with ⟨_, _, _, h3, _, _, _, hmul, horbit, _, _⟩
  have hscale_fix : ∀ c : A,
      zornGaloisZ3 (⟨c, 0, 0, c⟩ : OpZornMatrix A) = ⟨c, 0, 0, c⟩ := by
    intro c
    ext <;> simp [zornGaloisZ3, OpVec3.trialityPerm]
  have hproj_fix : zornGaloisZ3 (zornZ3OrbitProj three X) = zornZ3OrbitProj three X := by
    unfold zornZ3OrbitProj
    have horbit' : zornGaloisZ3 (zornZ3OrbitSum X) = zornZ3OrbitSum X := horbit
    have hmul_c := (opZornMatrix_cyclotomic_galois_automorphism_group
      ⟨(↑three⁻¹ : A), 0, 0, (↑three⁻¹ : A)⟩ (zornZ3OrbitSum X) 0 0).2.2.2.2.2.2.2.1
    rw [hmul_c, hscale_fix, horbit']
  have hidem_of_fixed : ∀ Z : OpZornMatrix A, zornGaloisZ3 Z = Z →
      zornZ3OrbitProj three Z = Z := by
    intro Z hZ
    have hsum : zornZ3OrbitSum Z = Z + Z + Z := by
      simp [zornZ3OrbitSum, hZ]
    have h3A : (1 : A) + 1 + 1 = (three : A) := by
      rw [hthree, ← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 1 + 1 + 1 from rfl,
        Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hleft_id : ∀ t : A, (↑three⁻¹ : A) * (t + t + t) = t := by
      intro t
      calc
        (↑three⁻¹ : A) * (t + t + t) = (↑three⁻¹ : A) * ((1 + 1 + 1) * t) := by noncomm_ring
        _ = ((↑three⁻¹ : A) * (three : A)) * t := by rw [h3A, mul_assoc]
        _ = t := by simp
    have hright_id : ∀ t : A, (t + t + t) * (↑three⁻¹ : A) = t := by
      intro t
      calc
        (t + t + t) * (↑three⁻¹ : A) = (t * (1 + 1 + 1)) * (↑three⁻¹ : A) := by noncomm_ring
        _ = t * ((three : A) * (↑three⁻¹ : A)) := by rw [h3A, mul_assoc]
        _ = t := by simp
    unfold zornZ3OrbitProj
    rw [hsum]
    ext <;> (simp [OpVec3.dot, OpVec3.leftScale, OpVec3.rightScale, OpVec3.skewCross,
      OpVec3.naiveCross]; try exact hleft_id _; try exact hright_id _)
  exact ⟨h3, hmul, horbit, hproj_fix, hidem_of_fixed (zornZ3OrbitProj three X) hproj_fix⟩

end ConcreteN3Bridges

end InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge

end
