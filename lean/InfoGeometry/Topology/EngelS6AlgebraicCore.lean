/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

/-!
# Algebraic computations associated with Engel, *Complex structures on S⁶*

This file formalizes two finite algebraic fragments only:
* the group-presentation calculation in §6, including a sharp converse for the
  abstract presentation;
* the actual rank-four local monodromy matrices and basis change from §5.

It does not formalize the complex threefold construction, its van Kampen
identification, the Leray spectral sequence, or the diffeomorphism to `S⁶`.
-/

namespace InfoGeometry.Topology.EngelS6

/-! ## The abstract group presentation from §6 -/

/-- The displayed relations from Engel §6, interpreted in any group. -/
def Pi1Relations {G : Type*} [Group G] (m n : ℤ) (c x₀ x₁ : G) : Prop :=
  c * x₀ = x₀ * c ∧
  x₀ * x₁ = 1 ∧
  x₀ ^ (3 : ℤ) = c ^ m ∧
  x₁ ^ (4 : ℤ) = c ^ n

/-- If the determinant parameter is a unit, every realization of the displayed
presentation kills its three named generators. -/
theorem pi1_generators_trivial_of_det_eq_unit {G : Type*} [Group G]
    {m n : ℤ} (hdet : 4 * m + 3 * n = 1 ∨ 4 * m + 3 * n = -1)
    {c x₀ x₁ : G} (hrel : Pi1Relations m n c x₀ x₁) :
    c = 1 ∧ x₀ = 1 ∧ x₁ = 1 := by
  rcases hrel with ⟨_, hx01, h3, h4⟩
  have hx1 : x₁ = x₀⁻¹ := eq_inv_of_mul_eq_one_right hx01
  have h12_pos : x₀ ^ (12 : ℤ) = c ^ (4 * m) := by
    calc
      x₀ ^ (12 : ℤ) = (x₀ ^ (3 : ℤ)) ^ (4 : ℤ) := by rw [← zpow_mul]; rfl
      _ = (c ^ m) ^ (4 : ℤ) := by rw [h3]
      _ = c ^ (4 * m) := by rw [← zpow_mul, mul_comm]
  have h12_neg : x₀ ^ (-12 : ℤ) = c ^ (3 * n) := by
    calc
      x₀ ^ (-12 : ℤ) = (x₀⁻¹ ^ (4 : ℤ)) ^ (3 : ℤ) := by
        rw [inv_zpow, ← zpow_neg, ← zpow_mul]; rfl
      _ = (x₁ ^ (4 : ℤ)) ^ (3 : ℤ) := by rw [hx1]
      _ = (c ^ n) ^ (3 : ℤ) := by rw [h4]
      _ = c ^ (3 * n) := by rw [← zpow_mul, mul_comm]
  have hc_pow : c ^ (4 * m + 3 * n) = 1 := by
    calc
      c ^ (4 * m + 3 * n) = c ^ (4 * m) * c ^ (3 * n) := zpow_add c _ _
      _ = x₀ ^ (12 : ℤ) * x₀ ^ (-12 : ℤ) := by rw [← h12_pos, ← h12_neg]
      _ = x₀ ^ ((12 : ℤ) + (-12 : ℤ)) := (zpow_add x₀ _ _).symm
      _ = 1 := by simp
  have hc : c = 1 := by
    rcases hdet with h | h
    · rw [h, zpow_one] at hc_pow
      exact hc_pow
    · rw [h, zpow_neg_one, inv_eq_one] at hc_pow
      exact hc_pow
  rw [hc, one_zpow] at h3 h4
  have hx0_neg4 : x₀ ^ (-4 : ℤ) = 1 := by
    rw [hx1, inv_zpow, ← zpow_neg] at h4
    exact h4
  have hx0 : x₀ = 1 := by
    calc
      x₀ = x₀ ^ ((4 : ℤ) + (-3 : ℤ)) := by simp
      _ = x₀ ^ (4 : ℤ) * x₀ ^ (-3 : ℤ) := zpow_add x₀ _ _
      _ = (x₀ ^ (-4 : ℤ))⁻¹ * (x₀ ^ (3 : ℤ))⁻¹ := by
        rw [zpow_neg, zpow_neg, inv_inv]
      _ = 1 := by rw [hx0_neg4, h3, inv_one, one_mul]
  exact ⟨hc, hx0, by rw [hx1, hx0, inv_one]⟩

/-- If the determinant parameter is not a unit, the presentation has a model
with `c ≠ 1`; hence the unit condition is necessary for triviality. -/
theorem pi1_has_nontrivial_model_of_det_ne_unit {m n : ℤ}
    (h1 : 4 * m + 3 * n ≠ 1) (hm1 : 4 * m + 3 * n ≠ -1) :
    ∃ (G : Type) (_ : Group G) (c x₀ x₁ : G),
      Pi1Relations m n c x₀ x₁ ∧ c ≠ 1 := by
  by_cases h0 : 4 * m + 3 * n = 0
  · refine ⟨Multiplicative ℤ, inferInstance,
      Multiplicative.ofAdd (3 : ℤ),
      Multiplicative.ofAdd m,
      Multiplicative.ofAdd (-m), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← ofAdd_add, ← ofAdd_add]
        congr 1
        ring
      · rw [← ofAdd_add, add_neg_cancel]; rfl
      · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        congr 1
        push_cast
        ring
      · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        congr 1
        push_cast
        linarith
    · intro h
      have h' : (3 : ℤ) = 0 := Multiplicative.ofAdd.injective h
      norm_num at h'
  · let k : ℕ := (4 * m + 3 * n).natAbs
    have hk0 : k ≠ 0 := by
      dsimp [k]
      exact Int.natAbs_ne_zero.mpr h0
    have hk1 : k ≠ 1 := by
      intro hk
      have habs := Int.natAbs_eq_iff.mp (show (4 * m + 3 * n).natAbs = 1 by
        simpa [k] using hk)
      rcases habs with habs | habs
      · exact h1 habs
      · exact hm1 habs
    obtain ⟨q, hqprime, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hq_dvd_int : (q : ℤ) ∣ 4 * m + 3 * n := by
      apply Int.natCast_dvd.mpr
      simpa [k] using hqk
    have hlin_q : ((4 * m + 3 * n : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq_dvd_int
    push_cast at hlin_q
    by_cases h3q : (3 : ZMod q) = 0
    · have h4q : (4 : ZMod q) = 1 := by
        calc
          (4 : ZMod q) = 3 + 1 := by norm_num
          _ = 1 := by rw [h3q, zero_add]
      have hm0 : (m : ZMod q) = 0 := by
        rw [h4q, h3q, one_mul, zero_mul, add_zero] at hlin_q
        exact hlin_q
      refine ⟨Multiplicative (ZMod q), inferInstance,
        Multiplicative.ofAdd (-4 : ZMod q),
        Multiplicative.ofAdd (n : ZMod q),
        Multiplicative.ofAdd (-(n : ZMod q)), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← ofAdd_add, ← ofAdd_add]
          congr 1
          ring
        · rw [← ofAdd_add, add_neg_cancel]; rfl
        · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          simp [h3q, hm0]
        · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          push_cast
          ring
      · intro h
        have hneg4 : (-4 : ZMod q) = 0 := Multiplicative.ofAdd.injective h
        have hneg1 : -(1 : ZMod q) = 0 := by
          calc
            -(1 : ZMod q) = (-4 : ZMod q) := by rw [h4q]
            _ = 0 := hneg4
        have hone : (1 : ZMod q) ≠ 0 := by
          intro hone
          exact hqprime.ne_one ((ZMod.one_eq_zero_iff).mp hone)
        exact hone (neg_eq_zero.mp hneg1)
    · refine ⟨Multiplicative (ZMod q), inferInstance,
        Multiplicative.ofAdd (3 : ZMod q),
        Multiplicative.ofAdd (m : ZMod q),
        Multiplicative.ofAdd (-(m : ZMod q)), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← ofAdd_add, ← ofAdd_add]
          congr 1
          ring
        · rw [← ofAdd_add, add_neg_cancel]; rfl
        · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          push_cast
          ring
        · rw [← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          have hrelQ : -((4 : ZMod q) * (m : ZMod q)) = (n : ZMod q) * 3 := by
            linear_combination -hlin_q
          simpa [mul_neg] using hrelQ
      · intro h
        exact h3q (Multiplicative.ofAdd.injective h)

/-! ## The actual rank-four monodromy data from §5 -/

open Matrix

def T0 : Matrix (Fin 4) (Fin 4) ℤ := !![
  0, -1, -1, 0;
  1, -1,  0, 0;
  0,  0,  1, 0;
  0,  0,  0, 1]

def T1Local : Matrix (Fin 4) (Fin 4) ℤ := !![
   0, 1,  0, 0;
  -1, 0, -1, 0;
   0, 0,  1, 0;
   0, 0,  0, 1]

def C : Matrix (Fin 4) (Fin 4) ℤ := !![
  1, 1,  0, 1;
  0, 1,  0, 0;
  0,-1,  1, 0;
  0, 0,  0, 1]

def T1Common : Matrix (Fin 4) (Fin 4) ℤ := !![
  -1, 1, -1,  2;
  -1, 0, -1,  1;
   1, 1,  2, -1;
   0, 0,  0,  1]

def Tinf : Matrix (Fin 4) (Fin 4) ℤ := !![
   2,  1, 1,  0;
   0,  1, 0, -1;
  -1, -1, 0,  1;
   0,  0, 0,  1]

theorem monodromy_noncomm_witness : T0 * C ≠ C * T0 := by
  decide

/-- The §5 change-of-basis matrix is unimodular and the two local monodromies
have the expected finite orders. -/
theorem local_monodromy_orders_and_unimodularity :
    Matrix.det C = 1 ∧ Matrix.det T0 = 1 ∧ Matrix.det T1Local = 1 ∧
    T0 ^ 3 = 1 ∧ T1Local ^ 4 = 1 := by
  decide

/-- In the common basis, the second local monodromy has the matrix printed in
Engel §6. -/
theorem change_of_basis_intertwines : C * T1Local = T1Common * C := by
  decide

theorem infinity_monodromy_laws :
    T0 * T1Common * Tinf = 1 ∧ (Tinf - 1) ^ 2 = 0 ∧
    Matrix.det Tinf = 1 := by
  decide

/-- The columns of `T∞ - I` are the two vanishing cycles `e₁-e₃` and
`e₃-e₂`, with the first repeated. -/
theorem infinity_vanishing_cycle_columns :
    (Tinf - 1) = !![
      1, 1, 1, 0;
      0, 0, 0,-1;
     -1,-1,-1, 1;
      0, 0, 0, 0] := by
  decide

/-! ### The separate rank-two elliptic-surface monodromy example

This rank-two triple is distinct from Engel's rank-four torus-fibration
monodromy above. Its product relation holds because `A0 * A1 = Ainf⁻¹`. -/

def ellipticA0 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, 0]
def ellipticA1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
def ellipticAinf : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem elliptic_monodromy_product :
    ellipticA0 * ellipticA1 = !![1, -1; 0, 1] ∧
    ellipticA0 * ellipticA1 * ellipticAinf = 1 := by
  decide

theorem elliptic_monodromy_orders_and_indices :
    Matrix.det ellipticA0 = 1 ∧ Matrix.det ellipticA1 = 1 ∧
    Matrix.det ellipticAinf = 1 ∧ ellipticA0 ^ 3 = 1 ∧
    ellipticA1 ^ 2 = -1 ∧ ellipticA1 ^ 4 = 1 ∧
    (ellipticAinf - 1) ^ 2 = 0 ∧
    Matrix.det (ellipticA0 - 1) = 3 ∧ Matrix.det (ellipticA1 - 1) = 2 := by
  decide

theorem ellipticA0_sub_one_mulVec_injective (v : Fin 2 → ℤ)
    (hv : (ellipticA0 - 1).mulVec v = 0) : v = 0 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [ellipticA0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv0 : v 0 = 0 := by nlinarith [h0, h1]
  have hv1 : v 1 = 0 := by nlinarith [h0, h1]
  funext i
  fin_cases i <;> assumption

theorem ellipticA1_sub_one_mulVec_injective (v : Fin 2 → ℤ)
    (hv : (ellipticA1 - 1).mulVec v = 0) : v = 0 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [ellipticA1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv0 : v 0 = 0 := by nlinarith [h0, h1]
  have hv1 : v 1 = 0 := by nlinarith [h0, h1]
  funext i
  fin_cases i <;> assumption

/-- The two integral image lattices together generate all of `ℤ²`. -/
theorem elliptic_monodromy_coinvariants_vanish (w : Fin 2 → ℤ) :
    ∃ u v : Fin 2 → ℤ,
      (ellipticA0 - 1).mulVec u + (ellipticA1 - 1).mulVec v = w := by
  refine ⟨![-(w 0 + w 1), 0], ![0, -(w 0 + 2 * w 1)], ?_⟩
  ext i
  fin_cases i <;>
    simp [ellipticA0, ellipticA1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem elliptic_noncomm_witness : ellipticA0 * ellipticA1 ≠ ellipticA1 * ellipticA0 := by
  decide

end InfoGeometry.Topology.EngelS6
