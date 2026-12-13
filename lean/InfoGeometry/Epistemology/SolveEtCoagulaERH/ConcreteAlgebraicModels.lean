/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import InfoGeometry.Canonical.VandermondeExclusionBridge
import InfoGeometry.Potential.Thermo

/-!
# Concrete Algebraic & Finite Models for *Solve et Coagula* ERH Epistemic Compilation

This module provides concrete, unconditional Lean 4 algebraic and finite witnesses
corresponding to Milestone 2 of the *Solve et Coagula* ERH epistemic compilation:

1. **`x ↦ x * y` Multivariable Polynomial Splitting**:
   In `MvPolynomial (Fin 2) ℤ`, `filteredPoly p` separates the mixed `x^2 y` coefficient
   (`p^2`) from the unfiltered `y ↦ 1` polynomial `(1 + p x + x^2)^2` whose `x^2`
   coefficient is `p^2 + 2` (`p^2 ≠ p^2 + 2`).
2. **Vandermonde Squaring Cancellation**:
   Reuses `InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness`
   to establish pairwise separation under squaring, collision vanishing, and exact
   determinant collapse on symmetric pairs `![a, -a]` after squaring (`0`) vs.
   nonvanishing unsquared determinant (`-2 * a` when `2 * a ≠ 0`).
3. **Non-Commutativity of Coefficient vs. Label Reduction & Masked Digit Uniformity**:
   Constructs concrete `Matrix (Fin 2) (Fin 2) ℤ` and `ZMod q` witnesses showing that
   diagonal masking, coefficient-slot projection, matrix multiplication, and swap
   conjugation fail to commute, alongside one-time-pad `v - b` uniformity over `ZMod q`.
4. **Thermodynamic Pressure Convexity & Legendre Duality**:
   Defines the finite two-point pressure and tropical max-linear envelope, proves
   log-sum-exp sandwich bounds and midpoint convexity via Cauchy–Schwarz, instantiates
   `InfoGeometry.LogPotential.LegendreModel`, and derives asymptotic slope contradictions.
-/

set_option autoImplicit false

namespace InfoGeometry.Epistemology.SolveEtCoagulaERH

open InfoGeometry.Canonical.VandermondeExclusionBridge
open InfoGeometry.LogPotential

/-! ## Section 1: `x ↦ x * y` Multivariable Polynomial Splitting -/

section PolynomialSplitting

/-- Slope-filtered bivariate polynomial `(1 + p * x * y + (x * y)^2) * (1 + p * x + x^2)`
in `MvPolynomial (Fin 2) ℤ` with `x = X 0` and `y = X 1`. -/
noncomputable def filteredPoly (p : ℤ) : MvPolynomial (Fin 2) ℤ :=
  (1 + MvPolynomial.C p * MvPolynomial.X 0 * MvPolynomial.X 1 +
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2) *
    (1 + MvPolynomial.C p * MvPolynomial.X 0 + (MvPolynomial.X 0) ^ 2)

/-- Unfiltered univariate specialization (`y ↦ 1`) `(1 + p * x + x^2)^2` in `Polynomial ℤ`. -/
noncomputable def unfilteredPoly (p : ℤ) : Polynomial ℤ :=
  (1 + Polynomial.C p * Polynomial.X + Polynomial.X ^ 2) ^ 2

private lemma mv_monomial_term (c : ℤ) (a b : ℕ) :
    MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  have hx0 : MvPolynomial.X (0 : Fin 2) ^ a =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) (1 : ℤ) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hx1 : MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) (1 : ℤ) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hx0, hx1, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]

private lemma mv_coeff_single_pair (c : ℤ) (a b : ℕ) :
    (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b)).coeff
        (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) =
      if a = 2 ∧ b = 1 then c else 0 := by
  rw [mv_monomial_term, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
    have h0' := DFunLike.congr_fun h1 0
    have h1' := DFunLike.congr_fun h1 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h10, add_zero, zero_add] at h0' h1'
    exact h2 ⟨h0', h1'⟩
  · exfalso
    rcases h3 with ⟨rfl, rfl⟩
    exact h1 rfl
  · rfl

/-- Evaluating `filteredPoly p` at `y ↦ 1` recovers `unfilteredPoly p`. -/
theorem filteredPoly_eval_y_one (p : ℤ) :
    MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (1 : Polynomial ℤ)] (filteredPoly p) =
      unfilteredPoly p := by
  unfold filteredPoly unfilteredPoly
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  ring

/-- The mixed `x^2 y` coefficient of `filteredPoly p` equals `p^2`. -/
theorem filteredPoly_coeff_x2y1 (p : ℤ) :
    (filteredPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = p ^ 2 := by
  have hexpand : filteredPoly p =
      MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0) +
      MvPolynomial.C p * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0) +
      MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0) +
      MvPolynomial.C p * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1) +
      MvPolynomial.C (p ^ 2) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1) +
      MvPolynomial.C p * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 1) +
      MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C p * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C (1 : ℤ) * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2) := by
    unfold filteredPoly
    rw [map_pow, MvPolynomial.C_1]
    ring
  rw [hexpand]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mv_coeff_single_pair]
  norm_num

/-- The `x^2` coefficient of the unfiltered specialization `unfilteredPoly p` equals `p^2 + 2`. -/
theorem unfilteredPoly_coeff_2 (p : ℤ) :
    (unfilteredPoly p).coeff 2 = p ^ 2 + 2 := by
  have hexpand : unfilteredPoly p =
      Polynomial.C (1 : ℤ) * Polynomial.X ^ 0 +
      Polynomial.C (2 * p) * Polynomial.X ^ 1 +
      Polynomial.C (p ^ 2 + 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * p) * Polynomial.X ^ 3 +
      Polynomial.C (1 : ℤ) * Polynomial.X ^ 4 := by
    unfold unfilteredPoly
    simp only [map_mul, map_add, map_pow, map_one, Polynomial.C_ofNat]
    ring
  rw [hexpand]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- Strict splitting between the filtered `x^2 y` coefficient and the unfiltered `x^2` coefficient. -/
theorem filtered_vs_unfiltered_xy_splitting (p : ℤ) :
    (filteredPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) ≠
      (unfilteredPoly p).coeff 2 := by
  rw [filteredPoly_coeff_x2y1, unfilteredPoly_coeff_2]
  omega

/-- Direct integer separation `p^2 ≠ p^2 + 2` connecting the two evaluated coefficients. -/
theorem filtered_vs_unfiltered_xy_splitting_value (p : ℤ) : (p ^ 2 : ℤ) ≠ p ^ 2 + 2 := by
  omega

end PolynomialSplitting

/-! ## Section 2: Vandermonde Squaring Cancellation -/

section VandermondeCancellation

/-- Squaring nodes factors the Vandermonde determinant into `(W j - W i) * (W j + W i)`. -/
theorem vandermonde_pair_separation_sq {R : Type*} [CommRing R] {n : ℕ} (W : Fin n → R) :
    FiniteVandermondeExclusionWitness.determinant (fun i => (W i) ^ 2) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (W j - W i) * (W j + W i) := by
  rw [FiniteVandermondeExclusionWitness.determinant_eq_pairwise_separation]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma finset_Ioi_fin2_zero : Finset.Ioi (0 : Fin 2) = {1} := by
  ext x
  fin_cases x
  · simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.lt_def, Fin.val_zero,
      Nat.lt_irrefl, false_iff]
    exact Fin.zero_ne_one
  · simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.lt_def, Fin.val_zero,
      Nat.zero_lt_one, true_iff]
    rfl

private lemma finset_Ioi_fin2_one : Finset.Ioi (1 : Fin 2) = ∅ := by
  ext x
  fin_cases x <;>
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
  · exact Fin.zero_le 1
  · exact le_rfl

/-- Explicit 2-node Vandermonde determinant under squaring. -/
theorem vandermonde_two_point_sq {R : Type*} [CommRing R] (W : Fin 2 → R) :
    FiniteVandermondeExclusionWitness.determinant (fun i => (W i) ^ 2) =
      (W 1 - W 0) * (W 1 + W 0) := by
  rw [vandermonde_pair_separation_sq, Fin.prod_univ_two, finset_Ioi_fin2_zero,
    finset_Ioi_fin2_one, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Any node collision forces the Vandermonde determinant to vanish. -/
theorem vandermonde_collision_vanishes {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (W : Fin n → R) {i j : Fin n} (hij : i ≠ j) (hEq : W i = W j) :
    FiniteVandermondeExclusionWitness.determinant W = 0 :=
  FiniteVandermondeExclusionWitness.collision_forces_determinant_zero W hij hEq

/-- Symmetric pairs `![a, -a]` suffer exact Vandermonde collapse under squaring. -/
theorem vandermonde_symmetric_squaring_cancels {R : Type*} [CommRing R] (a : R) :
    FiniteVandermondeExclusionWitness.determinant (fun i => (![a, -a] i) ^ 2) = 0 := by
  rw [vandermonde_two_point_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Before squaring, the Vandermonde determinant of `![a, -a]` equals `-2 * a`. -/
theorem vandermonde_symmetric_unsquared {R : Type*} [CommRing R] (a : R) :
    FiniteVandermondeExclusionWitness.determinant ![a, -a] = -2 * a := by
  rw [FiniteVandermondeExclusionWitness.determinant_eq_pairwise_separation, Fin.prod_univ_two,
    finset_Ioi_fin2_zero, finset_Ioi_fin2_one, Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Whenever `2 * a ≠ 0`, the unsquared symmetric pair has nonvanishing Vandermonde determinant
even though its squared Vandermonde determinant vanishes identically. -/
theorem vandermonde_symmetric_unsquared_ne_zero {R : Type*} [CommRing R] (a : R)
    (h2a : 2 * a ≠ 0) :
    FiniteVandermondeExclusionWitness.determinant ![a, -a] ≠ 0 := by
  rw [vandermonde_symmetric_unsquared]
  intro h
  apply h2a
  have hneg : -(2 * a) = 0 := by
    calc
      -(2 * a) = -2 * a := by ring
      _ = 0 := h
  exact neg_eq_zero.mp hneg

end VandermondeCancellation

/-! ## Section 3: Non-Commutativity of Coefficient vs. Label Reduction -/

section NoncommutativeReduction

/-- Diagonal mask `diag(1, 0)` on `Fin 2`. -/
def diagMask2 {R : Type*} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, 0]

/-- Swap-label permutation matrix `!![0, 1; 1, 0]`. -/
def swapMat2 {R : Type*} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

/-- Elementary coefficient-projection witness `!![0, 1; 0, 0]`. -/
def coeffProjMat2 {R : Type*} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 0, 0]

/-- Basis-swap conjugation `A ↦ swapMat2 * A * swapMat2`. -/
def swapConj {R : Type*} [Mul R] [AddCommMonoid R] [One R]
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  swapMat2 (R := R) * A * swapMat2 (R := R)

/-- Row/column diagonal mask projection `A ↦ diagMask2 * A * diagMask2`. -/
def coeffSlotProj {R : Type*} [Mul R] [AddCommMonoid R] [One R]
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  diagMask2 (R := R) * A * diagMask2 (R := R)

/-- Entry-wise coefficient reduction `Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod q)`. -/
def reduceMatZMod (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod q) :=
  (Int.castRingHom (ZMod q)).mapMatrix

private lemma mul_entry_01 {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_entry_00 {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal masking and matrix multiplication fail to commute in any nontrivial ring. -/
theorem mask_mul_noncommutative_ring {R : Type*} [Ring R] [Nontrivial R] :
    diagMask2 (R := R) * swapMat2 (R := R) ≠ swapMat2 (R := R) * diagMask2 (R := R) := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
  rw [mul_entry_01, mul_entry_01] at h01
  change (1 : R) * 1 + 0 * 0 = 0 * 0 + 1 * 0 at h01
  simp only [mul_one, mul_zero, add_zero] at h01
  exact one_ne_zero h01

/-- Diagonal mask `diag(1, 0)` and swap matrix fail to commute over `ℤ`. -/
theorem mask_mul_noncommutative :
    diagMask2 (R := ℤ) * swapMat2 (R := ℤ) ≠ swapMat2 (R := ℤ) * diagMask2 (R := ℤ) :=
  mask_mul_noncommutative_ring

/-- Explicit carrier-typed matrix non-commutativity over any nontrivial ring `R`. -/
theorem diagMask2_mul_swapMat2_ne_ring {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A :=
  ⟨diagMask2, swapMat2, mask_mul_noncommutative_ring⟩

/-- Explicit carrier-typed matrix non-commutativity over `ℤ`. -/
theorem diagMask2_mul_swapMat2_ne_int :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  ⟨diagMask2, swapMat2, mask_mul_noncommutative⟩

/-- Explicit carrier-typed matrix non-commutativity over `ZMod q` for `1 < q`. -/
theorem diagMask2_mul_swapMat2_ne_zmod {q : ℕ} [Fact (1 < q)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod q), A * B ≠ B * A :=
  ⟨diagMask2, swapMat2, mask_mul_noncommutative_ring⟩

private lemma coeff_proj_mul_swap_00 {R : Type*} [Ring R] :
    (coeffProjMat2 (R := R) * swapMat2 (R := R)) 0 0 = 1 := by
  rw [mul_entry_00]
  change (0 : R) * 0 + 1 * 1 = 1
  simp only [zero_mul, mul_one, zero_add]

private lemma swap_mul_coeff_proj_00 {R : Type*} [Ring R] :
    (swapMat2 (R := R) * coeffProjMat2 (R := R)) 0 0 = 0 := by
  rw [mul_entry_00]
  change (0 : R) * 0 + 1 * 0 = 0
  simp only [mul_zero, add_zero]

/-- Coefficient projection (`coeffProjMat2`, `coeffSlotProj`) and label/basis swap
(`swapMat2`, `swapConj`) fail to commute over `ℤ`. -/
theorem coeff_vs_label_reduction_noncommutative :
    coeffProjMat2 (R := ℤ) * swapMat2 (R := ℤ) ≠ swapMat2 (R := ℤ) * coeffProjMat2 (R := ℤ) ∧
      coeffSlotProj (swapConj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) ≠
        swapConj (coeffSlotProj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    rw [coeff_proj_mul_swap_00, swap_mul_coeff_proj_00] at h00
    exact one_ne_zero h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    norm_num [coeffSlotProj, swapConj, diagMask2, swapMat2, Matrix.mul_apply, Fin.sum_univ_two] at h00

private lemma zmod_one_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  exact one_ne_zero

/-- The non-commutativity witness survives entry-wise modular reduction `ℤ →+* ZMod q`
for every modulus `q > 1`. -/
theorem coeff_vs_label_reduction_noncommutative_zmod (q : ℕ) (hq : 1 < q) :
    reduceMatZMod q (coeffProjMat2 (R := ℤ) * swapMat2 (R := ℤ)) ≠
        reduceMatZMod q (swapMat2 (R := ℤ) * coeffProjMat2 (R := ℤ)) ∧
      reduceMatZMod q (coeffSlotProj (swapConj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ))) ≠
        reduceMatZMod q (swapConj (coeffSlotProj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ))) := by
  have h10 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero_of_one_lt hq
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M 0 0) h
    simp only [reduceMatZMod, RingHom.mapMatrix_apply, Matrix.map_apply] at h00
    rw [coeff_proj_mul_swap_00, swap_mul_coeff_proj_00, map_one, map_zero] at h00
    exact h10 h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M 0 0) h
    have hL : coeffSlotProj (swapConj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = 1 := by
      norm_num [coeffSlotProj, swapConj, diagMask2, swapMat2, Matrix.mul_apply, Fin.sum_univ_two]
    have hR : swapConj (coeffSlotProj (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = 0 := by
      norm_num [coeffSlotProj, swapConj, diagMask2, swapMat2, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [reduceMatZMod, RingHom.mapMatrix_apply, Matrix.map_apply] at h00
    rw [hL, hR, map_one, map_zero] at h00
    exact h10 h00

/-- One-time-pad digit-masking equivalence `v ↦ v - b` on `ZMod q`. -/
def maskedDigitEquiv (q : ℕ) (b : ZMod q) : ZMod q ≃ ZMod q :=
  Equiv.subRight b

/-- One-time-pad mask-varying equivalence `b ↦ v - b` on `ZMod q`. -/
def maskedDigitMaskEquiv (q : ℕ) (v : ZMod q) : ZMod q ≃ ZMod q :=
  Equiv.subLeft v

/-- Masked digit map `v ↦ v - b` is a bijection on `ZMod q`. -/
theorem masked_digit_bijection (q : ℕ) (b : ZMod q) :
    Function.Bijective (fun v : ZMod q => v - b) :=
  (maskedDigitEquiv q b).bijective

/-- Varying the mask `b ↦ v - b` is a bijection on `ZMod q`. -/
theorem masked_digit_mask_bijection (q : ℕ) (v : ZMod q) :
    Function.Bijective (fun b : ZMod q => v - b) :=
  (maskedDigitMaskEquiv q v).bijective

/-- Sum invariance under one-time-pad digit masking `v ↦ v - b` over `ZMod q`. -/
theorem masked_digit_sum_invariant {α : Type*} [AddCommMonoid α]
    (q : ℕ) [NeZero q] (b : ZMod q) (f : ZMod q → α) :
    (∑ v : ZMod q, f (v - b)) = ∑ u : ZMod q, f u :=
  Fintype.sum_equiv (maskedDigitEquiv q b) _ _ (fun _ => rfl)

/-- Sum invariance when averaging over the one-time-pad mask `b ↦ v - b` in `ZMod q`. -/
theorem masked_digit_mask_sum_invariant {α : Type*} [AddCommMonoid α]
    (q : ℕ) [NeZero q] (v : ZMod q) (f : ZMod q → α) :
    (∑ b : ZMod q, f (v - b)) = ∑ u : ZMod q, f u :=
  Fintype.sum_equiv (maskedDigitMaskEquiv q v) _ _ (fun _ => rfl)

end NoncommutativeReduction

/-! ## Section 4: Thermodynamic Pressure Convexity & Legendre Duality -/

section ThermodynamicPressure

/-- Finite two-point thermodynamic pressure `log (exp (c₀ + β * a₀) + exp (c₁ + β * a₁))`. -/
noncomputable def twoPointPressure (c₀ c₁ a₀ a₁ β : ℝ) : ℝ :=
  Real.log (Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁))

/-- Tropical max-linear envelope `max (c₀ + β * a₀) (c₁ + β * a₁)`. -/
def twoPointTropical (c₀ c₁ a₀ a₁ β : ℝ) : ℝ :=
  max (c₀ + β * a₀) (c₁ + β * a₁)

/-- Lower tropical sandwich bound: `twoPointTropical ≤ twoPointPressure`. -/
theorem twoPointTropical_le_twoPointPressure (c₀ c₁ a₀ a₁ β : ℝ) :
    twoPointTropical c₀ c₁ a₀ a₁ β ≤ twoPointPressure c₀ c₁ a₀ a₁ β := by
  unfold twoPointTropical twoPointPressure
  have hpos0 : 0 < Real.exp (c₀ + β * a₀) := Real.exp_pos _
  have hpos1 : 0 < Real.exp (c₁ + β * a₁) := Real.exp_pos _
  have hexp_le :
      Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁)) ≤
        Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁) := by
    rcases le_total (c₀ + β * a₀) (c₁ + β * a₁) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  calc
    max (c₀ + β * a₀) (c₁ + β * a₁)
      = Real.log (Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁))) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁)) :=
        Real.log_le_log (Real.exp_pos _) hexp_le

/-- Upper tropical sandwich bound: `twoPointPressure ≤ twoPointTropical + log 2`. -/
theorem twoPointPressure_le_twoPointTropical_add_log_two (c₀ c₁ a₀ a₁ β : ℝ) :
    twoPointPressure c₀ c₁ a₀ a₁ β ≤ twoPointTropical c₀ c₁ a₀ a₁ β + Real.log 2 := by
  unfold twoPointPressure twoPointTropical
  have h0 : Real.exp (c₀ + β * a₀) ≤ Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁)) :=
    Real.exp_le_exp.mpr (le_max_left _ _)
  have h1 : Real.exp (c₁ + β * a₁) ≤ Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁)) :=
    Real.exp_le_exp.mpr (le_max_right _ _)
  have hsum :
      Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁) ≤
        2 * Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁)) := by
    linarith
  have hpos : 0 < Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  calc
    Real.log (Real.exp (c₀ + β * a₀) + Real.exp (c₁ + β * a₁))
      ≤ Real.log (2 * Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁))) :=
        Real.log_le_log hpos hsum
    _ = Real.log 2 + Real.log (Real.exp (max (c₀ + β * a₀) (c₁ + β * a₁))) :=
        Real.log_mul (by norm_num) (Real.exp_pos _).ne'
    _ = max (c₀ + β * a₀) (c₁ + β * a₁) + Real.log 2 := by
        rw [Real.log_exp, add_comm]

/-- Two-term Cauchy–Schwarz inequality `(√(u₀ v₀) + √(u₁ v₁))^2 ≤ (u₀ + u₁)(v₀ + v₁)`. -/
theorem cauchy_schwarz_two_nonneg {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (Real.sqrt (u₀ * v₀) + Real.sqrt (u₁ * v₁)) ^ 2 ≤ (u₀ + u₁) * (v₀ + v₁) := by
  have huv0 : 0 ≤ u₀ * v₀ := mul_nonneg hu₀ hv₀
  have huv1 : 0 ≤ u₁ * v₁ := mul_nonneg hu₁ hv₁
  have huv01 : 0 ≤ u₀ * v₁ := mul_nonneg hu₀ hv₁
  have huv10 : 0 ≤ u₁ * v₀ := mul_nonneg hu₁ hv₀
  have hdiff :
      (u₀ + u₁) * (v₀ + v₁) - (Real.sqrt (u₀ * v₀) + Real.sqrt (u₁ * v₁)) ^ 2 =
        (Real.sqrt (u₀ * v₁) - Real.sqrt (u₁ * v₀)) ^ 2 := by
    have hsq0 : Real.sqrt (u₀ * v₀) ^ 2 = u₀ * v₀ := Real.sq_sqrt huv0
    have hsq1 : Real.sqrt (u₁ * v₁) ^ 2 = u₁ * v₁ := Real.sq_sqrt huv1
    have hsq01 : Real.sqrt (u₀ * v₁) ^ 2 = u₀ * v₁ := Real.sq_sqrt huv01
    have hsq10 : Real.sqrt (u₁ * v₀) ^ 2 = u₁ * v₀ := Real.sq_sqrt huv10
    have hmulA : Real.sqrt (u₀ * v₀) * Real.sqrt (u₁ * v₁) =
        Real.sqrt (u₀ * v₀ * (u₁ * v₁)) := (Real.sqrt_mul huv0 _).symm
    have hmulB : Real.sqrt (u₀ * v₁) * Real.sqrt (u₁ * v₀) =
        Real.sqrt (u₀ * v₁ * (u₁ * v₀)) := (Real.sqrt_mul huv01 _).symm
    have hprod : u₀ * v₀ * (u₁ * v₁) = u₀ * v₁ * (u₁ * v₀) := by ring
    calc
      (u₀ + u₁) * (v₀ + v₁) - (Real.sqrt (u₀ * v₀) + Real.sqrt (u₁ * v₁)) ^ 2
        = u₀ * v₀ + u₁ * v₁ + u₀ * v₁ + u₁ * v₀ -
            (Real.sqrt (u₀ * v₀) ^ 2 + 2 * (Real.sqrt (u₀ * v₀) * Real.sqrt (u₁ * v₁)) +
              Real.sqrt (u₁ * v₁) ^ 2) := by ring
      _ = u₀ * v₀ + u₁ * v₁ + u₀ * v₁ + u₁ * v₀ -
            (u₀ * v₀ + 2 * Real.sqrt (u₀ * v₀ * (u₁ * v₁)) + u₁ * v₁) := by
            rw [hsq0, hsq1, hmulA]
      _ = u₀ * v₁ + u₁ * v₀ - 2 * Real.sqrt (u₀ * v₁ * (u₁ * v₀)) := by
            rw [hprod]; ring
      _ = Real.sqrt (u₀ * v₁) ^ 2 - 2 * (Real.sqrt (u₀ * v₁) * Real.sqrt (u₁ * v₀)) +
            Real.sqrt (u₁ * v₀) ^ 2 := by
            rw [hsq01, hsq10, hmulB]; ring
      _ = (Real.sqrt (u₀ * v₁) - Real.sqrt (u₁ * v₀)) ^ 2 := by ring
  have hnonneg : 0 ≤ (Real.sqrt (u₀ * v₁) - Real.sqrt (u₁ * v₀)) ^ 2 := sq_nonneg _
  linarith

/-- Midpoint convexity of `twoPointPressure` in `β`. -/
theorem twoPointPressure_midpoint_convex (c₀ c₁ a₀ a₁ β₀ β₁ : ℝ) :
    twoPointPressure c₀ c₁ a₀ a₁ ((β₀ + β₁) / 2) ≤
      (twoPointPressure c₀ c₁ a₀ a₁ β₀ + twoPointPressure c₀ c₁ a₀ a₁ β₁) / 2 := by
  unfold twoPointPressure
  set u₀ := Real.exp (c₀ + β₀ * a₀)
  set u₁ := Real.exp (c₁ + β₀ * a₁)
  set v₀ := Real.exp (c₀ + β₁ * a₀)
  set v₁ := Real.exp (c₁ + β₁ * a₁)
  set w₀ := Real.exp (c₀ + ((β₀ + β₁) / 2) * a₀)
  set w₁ := Real.exp (c₁ + ((β₀ + β₁) / 2) * a₁)
  have hu₀ : 0 ≤ u₀ := (Real.exp_pos _).le
  have hu₁ : 0 ≤ u₁ := (Real.exp_pos _).le
  have hv₀ : 0 ≤ v₀ := (Real.exp_pos _).le
  have hv₁ : 0 ≤ v₁ := (Real.exp_pos _).le
  have hw₀ : w₀ = Real.sqrt (u₀ * v₀) := by
    have hsq : w₀ ^ 2 = u₀ * v₀ := by
      dsimp [w₀, u₀, v₀]
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hw₁ : w₁ = Real.sqrt (u₁ * v₁) := by
    have hsq : w₁ ^ 2 = u₁ * v₁ := by
      dsimp [w₁, u₁, v₁]
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hcs : (w₀ + w₁) ^ 2 ≤ (u₀ + u₁) * (v₀ + v₁) := by
    rw [hw₀, hw₁]
    exact cauchy_schwarz_two_nonneg hu₀ hu₁ hv₀ hv₁
  have hwpos : 0 < w₀ + w₁ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hupos : 0 < u₀ + u₁ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hvpos : 0 < v₀ + v₁ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog :
      Real.log ((w₀ + w₁) ^ 2) ≤ Real.log ((u₀ + u₁) * (v₀ + v₁)) :=
    Real.log_le_log (sq_pos_of_pos hwpos) hcs
  rw [Real.log_pow, Real.log_mul hupos.ne' hvpos.ne'] at hlog
  push_cast at hlog
  linarith

/-- Concrete quadratic-regularized Legendre model with drift parameter `m` and offset `c`,
instantiating `InfoGeometry.LogPotential.LegendreModel`. -/
noncomputable def constantSlopeLegendreModel (m c : ℝ) : LegendreModel where
  L := ⟨fun θ => (1 / 2 : ℝ) * θ ^ 2 + m * θ + c⟩
  grad := fun θ => θ + m
  φ := fun η => (1 / 2 : ℝ) * (η - m) ^ 2 - c
  fenchel_ineq := fun θ η => by
    have hsq : 0 ≤ (1 / 2 : ℝ) * (θ + m - η) ^ 2 := by positivity
    linarith
  contact := fun θ => by
    ring

/-- Explicit Fenchel gap formula for `constantSlopeLegendreModel`. -/
theorem constantSlopeLegendreModel_fenchelGap_eq (m c θ η : ℝ) :
    (constantSlopeLegendreModel m c).fenchelGap θ η = (1 / 2 : ℝ) * (θ + m - η) ^ 2 := by
  unfold LegendreModel.fenchelGap LegendreModel.massieu constantSlopeLegendreModel
  ring

/-- Nonnegativity of the Fenchel gap for `constantSlopeLegendreModel` via `LegendreModel.fenchelGap_nonneg`. -/
theorem constantSlopeLegendreModel_fenchelGap_nonneg (m c θ η : ℝ) :
    0 ≤ (constantSlopeLegendreModel m c).fenchelGap θ η :=
  (constantSlopeLegendreModel m c).fenchelGap_nonneg θ η

/-- A strictly linear potential `θ ↦ m * θ + c` admits no global real-valued `LegendreModel`. -/
theorem no_purely_linear_legendreModel (m c : ℝ) :
    ¬ ∃ M : LegendreModel, ∀ θ, M.massieu θ = m * θ + c := by
  rintro ⟨M, hM⟩
  set θ := c + M.φ (m + 1) + 1
  have hgap := M.fenchelGap_nonneg θ (m + 1)
  rw [LegendreModel.fenchelGap, hM θ] at hgap
  dsimp [θ] at hgap
  linarith

/-- Asymptotic slope contradiction: no real function `P` can satisfy both `P β ≤ κ_upper * β + C_upper`
and `κ_lower * β + C_lower ≤ P β` for all `β ≥ β₀` when `κ_upper < κ_lower`. -/
theorem asymptotic_slope_contradiction
    {P : ℝ → ℝ} {β₀ κ_upper κ_lower C_upper C_lower : ℝ}
    (hUpper : ∀ β, β₀ ≤ β → P β ≤ κ_upper * β + C_upper)
    (hLower : ∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ P β)
    (hSlope : κ_upper < κ_lower) :
    False := by
  have hdiff : 0 < κ_lower - κ_upper := sub_pos.mpr hSlope
  set β := max β₀ ((C_upper - C_lower + 1) / (κ_lower - κ_upper))
  have hβ0 : β₀ ≤ β := le_max_left _ _
  have hβ1 : (C_upper - C_lower + 1) / (κ_lower - κ_upper) ≤ β := le_max_right _ _
  have hU := hUpper β hβ0
  have hL := hLower β hβ0
  have hmul : C_upper - C_lower + 1 ≤ (κ_lower - κ_upper) * β :=
    (div_le_iff₀' hdiff).mp hβ1
  linarith

/-- Any `LegendreModel` contradicts a sublinear asymptotic upper bound via `fenchelGap_nonneg`. -/
theorem legendreModel_asymptotic_slope_contradiction
    (M : LegendreModel) {β₀ κ_upper C_upper : ℝ}
    (hUpper : ∀ β, β₀ ≤ β → M.massieu β ≤ κ_upper * β + C_upper) :
    False := by
  have hLower : ∀ β, β₀ ≤ β → (κ_upper + 1) * β + (-M.φ (κ_upper + 1)) ≤ M.massieu β := by
    intro β _
    have hgap := M.fenchelGap_nonneg β (κ_upper + 1)
    unfold LegendreModel.fenchelGap at hgap
    linarith
  exact asymptotic_slope_contradiction hUpper hLower (by linarith : κ_upper < κ_upper + 1)

/-- The finite two-point pressure contradicts any asymptotic upper slope strictly below `max a₀ a₁`. -/
theorem twoPointPressure_asymptotic_slope_contradiction
    {c₀ c₁ a₀ a₁ β₀ κ_upper C_upper : ℝ}
    (hUpper : ∀ β, β₀ ≤ β → twoPointPressure c₀ c₁ a₀ a₁ β ≤ κ_upper * β + C_upper)
    (hSlope : κ_upper < max a₀ a₁) :
    False := by
  rcases le_total a₀ a₁ with h | h
  · have hmax : max a₀ a₁ = a₁ := max_eq_right h
    rw [hmax] at hSlope
    have hLower : ∀ β, β₀ ≤ β → a₁ * β + c₁ ≤ twoPointPressure c₀ c₁ a₀ a₁ β := by
      intro β _
      have ht := twoPointTropical_le_twoPointPressure c₀ c₁ a₀ a₁ β
      have hle : c₁ + β * a₁ ≤ twoPointTropical c₀ c₁ a₀ a₁ β := le_max_right _ _
      linarith
    exact asymptotic_slope_contradiction hUpper hLower hSlope
  · have hmax : max a₀ a₁ = a₀ := max_eq_left h
    rw [hmax] at hSlope
    have hLower : ∀ β, β₀ ≤ β → a₀ * β + c₀ ≤ twoPointPressure c₀ c₁ a₀ a₁ β := by
      intro β _
      have ht := twoPointTropical_le_twoPointPressure c₀ c₁ a₀ a₁ β
      have hle : c₀ + β * a₀ ≤ twoPointTropical c₀ c₁ a₀ a₁ β := le_max_left _ _
      linarith
    exact asymptotic_slope_contradiction hUpper hLower hSlope

end ThermodynamicPressure

end InfoGeometry.Epistemology.SolveEtCoagulaERH
