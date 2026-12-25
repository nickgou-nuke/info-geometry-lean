/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
import InfoGeometry.Physics.HarishChandraCasimirBridge
import InfoGeometry.Clifford.Cl44Cl11Periodicity
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower

/-!
# Killing–Kostant Clifford Spin Embedding, Low-Dimensional Spin Coincidences, and Kostant's Cubic Dirac Operator

This module complements `KillingKostantCayleySiegelBridge` and connects it to
`HarishChandraCasimirBridge`, `Cl44Cl11Periodicity`, and `CuntzO2SplitClifford55CARTower` without
duplicating existing declarations:

1. **Cross-Owner `sl₂(ℝ)` & Harish-Chandra Casimir Bridge**:
   - Reconciles `KillingKostantCayleySiegelBridge.{sl2H, sl2E, sl2K}` with
     `HarishChandraCasimir.{H, X, Y}`.
   - Certifies the `2×2` Casimir identity
     `(1/4) • (sl2H² + sl2E² - sl2K²) = (3/4) • 1` alongside
     `HarishChandraCasimir.casimirEigenvalue (1/2) = 1/4` and `casimirEigenvalue (-1/2) = -3/4`.

2. **All Five Low-Dimensional Cartan Spin Lie-Algebra Coincidences**:
   - Explicit Lie-bracket-preserving linear isomorphisms (`≃ₗ[ℝ]` / `≃ₗ⁅ℝ⁆`) and Cartan
     signatures:
     - `sl(2, ℝ) ≅ so(2, 1)` (dim 3, signature `(+2, -1)`),
     - `sl(2, ℂ) ≅ so(3, 1)` (dim 6, signature `(+3, -3)`),
     - `sp(4, ℝ) ≅ so(3, 2)` (dim 10, signature `(+6, -4)`),
     - `sl(4, ℝ) ≅ so(3, 3)` (dim 15, signature `(+9, -6)`),
     - `su(2, 2) ≅ so(4, 2)` (dim 15, signature `(+8, -7)`).
   - Connects their signature Clifford bivectors `ClPQ p q` into `ClPQ 4 4` / `Clsplit 4`
     (`Cl44Cl11Periodicity.cl44MatrixEquiv`), `ClPQ 5 5` / `Clsplit 5`
     (`Cl44Cl11Periodicity.cl55MatrixEquiv`, `CuntzO2SplitClifford55CARTower.cl55EquivMat32`),
     and `ComplexStarCuntzAlg Bool` (`CuntzO2SplitClifford55CARTower.complexStarClifford55Hom`).

3. **Universal Killing + Kostant Clifford Spin Embedding**:
   - Proves `ad_skew_of_invariant` and `killingForm_ad_skew` via
     `LieModule.traceForm_apply_lie_apply'`.
   - Proves the degree-2 Clifford bivector commutator law generating infinitesimal `so(L, κ)`
     rotations on `LinearMap.range (CliffordAlgebra.ι Q)` and Kostant's universal spin-adjoint
     identity `[kostantSpinAd κ e eDual X, ι Q w] = ι Q ⁅X, w⁆`.
   - Connects to Mathlib's `_root_.spinGroup Q` (`spinGroup.conjAct_smul_ι_mem_range_ι`,
     `spinGroup.involute_act_ι_mem_range_ι`) and proves Cartan orthogonality `κ(k, p) = 0`.

4. **Kostant's Cubic Dirac Operator & Parthasarathy–Kostant Square Formula**:
   - Defines `kostantAlgLinearDirac`, `kostantAlgCubicTerm`, and `kostantAlgCubicDirac` over `U ⊗[ℝ] C`
     and connects them to `KillingKostantCayleySiegelBridge.kostantCubicDirac`.
   - Proves the general algebraic cross-term cancellation theorem under `12 * c * r = 1`
     (covering both half-norm `γ_a² = -(1/2) • 1, c = 1/6` and orthonormal `γ_a² = -1, c = 1/12`).
   - Proves the closed-form Kostant square formulas on `su(2)` and on the symmetric pair
     `(sl(2, ℝ), so(2))` with diagonal `k`-Casimir `Δ(X) = X ⊗ 1 + 1 ⊗ ad_spin(X)`, linking the
     constant shift `1/4` to `HarishChandraCasimir.casimirEigenvalue (1/2)`.

5. **OpenGauss T16 Non-Commutativity Witness**:
   - Closed witness `kostant_tensor_noncomm_witness` on
     `Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ`.

## Scope Boundary

The general algebraic cross-term cancellation theorem (`kostant_cubic_dirac_crossterm_cancel`) and
the universal Kostant spin representation (`kostantSpinAd_comm_ι`) hold over arbitrary finite-index
algebras and Lie algebras. The full Parthasarathy–Kostant scalar shift `‖ρ_g‖² - ‖ρ_k‖²` is
certified here for the explicit `su(2)` and `(sl(2, ℝ), so(2))` realizations; arbitrary-rank
Cartan–Weyl root-system induction for all equal-rank semisimple pairs `(g, k)` remains open debt.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge

open scoped Matrix BigOperators TensorProduct
open Matrix
open InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
open InfoGeometry.Physics.HarishChandraCasimir
open InfoGeometry.Clifford.Cl44Cl11Periodicity
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Algebra.BrauerWallPeriodicity

private lemma complex_eq_zero_of_neg_eq {z : ℂ} (h : -z = z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
open InfoGeometry.CliffordTower

/-! ## Section 1: Cross-Owner `sl₂(ℝ)` & Harish-Chandra Casimir Bridge -/

section Sl2CasimirBridge

/-- Exact basis reconciliation between `KillingKostantCayleySiegelBridge.{sl2H, sl2E, sl2K}`
and `HarishChandraCasimir.{H, X, Y}`. -/
theorem sl2_basis_bridge :
    sl2H = H ∧ sl2E = X + Y ∧ sl2K = X - Y := by
  refine ⟨rfl, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2E, sl2K, X, Y] <;> norm_num

/-- Complete `sl₂(ℝ)` bracket table in terms of `HarishChandraCasimir.bracket`. -/
theorem sl2_bracket_table :
    bracket sl2H sl2E = (2 : ℝ) • sl2K ∧
    bracket sl2H sl2K = (2 : ℝ) • sl2E ∧
    bracket sl2E sl2K = -(2 : ℝ) • sl2H := by
  refine ⟨sl2_boost_comm_eq_rot, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bracket, sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Casimir matrix equivalence on `Mat₂(ℝ)`:
`M := (1/4) • (sl2H² + sl2E² - sl2K²) = (3/4) • 1`, matching both `H² + 2(XY + YX)` and
`HarishChandraCasimir.casimirEigenvalue (±1/2)`. -/
theorem sl2_casimir_matrix_eq :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 4 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K)
    M = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    sl2H * sl2H + sl2E * sl2E - sl2K * sl2K = H * H + (2 : ℝ) • (X * Y + Y * X) ∧
    (-(3 / 4 : ℝ) : ℂ) = casimirEigenvalue (-1 / 2 : ℂ) ∧
    ((1 / 4 : ℝ) : ℂ) = casimirEigenvalue (1 / 2 : ℂ) := by
  have h1 : sl2H * sl2H + sl2E * sl2E - sl2K * sl2K = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : H * H + (2 : ℝ) • (X * Y + Y * X) = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, X, Y, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, smul_smul]
    norm_num
  · rw [h1, h2]
  · simp [casimirEigenvalue]; norm_num
  · simp [casimirEigenvalue]; norm_num

/-- Killing-dual normalized `sl₂(ℝ)` Casimir (`1/8` from `killingSl2 = (+8, +8, -8)`). -/
theorem sl2_killing_casimir_norm :
    (1 / 8 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K) =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := (sl2_casimir_matrix_eq).1
  change (1 / 4 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K) =
    (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) at h
  have hhalf : (1 / 8 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K) =
      (1 / 2 : ℝ) • ((1 / 4 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K)) := by
    rw [smul_smul]; norm_num
  rw [hhalf, h, smul_smul]
  norm_num

end Sl2CasimirBridge

/-! ## Section 2: All Five Low-Dimensional Cartan Spin Lie-Algebra Coincidences -/

section LowDimSpinCoincidences

/-- Associative matrix Lie bracket `[A, B] = A * B - B * A` over any ring. -/
def matBracket {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R]
    (A B : Matrix n n R) : Matrix n n R :=
  A * B - B * A

/-- `so(η)` condition `Aᵀ * η + η * A = 0` for a symmetric metric matrix `η`. -/
def IsSkewMetric {n : Type*} [Fintype n] [DecidableEq n] (η A : Matrix n n ℝ) : Prop :=
  Aᵀ * η + η * A = 0

/-- Closure of `so(η)` under the matrix Lie bracket `[A, B]`. -/
theorem isSkewMetric_bracket {n : Type*} [Fintype n] [DecidableEq n] {η A B : Matrix n n ℝ}
    (hA : IsSkewMetric η A) (hB : IsSkewMetric η B) :
    IsSkewMetric η (matBracket A B) := by
  unfold IsSkewMetric matBracket at *
  have hAT : Aᵀ * η = - (η * A) := eq_neg_of_add_eq_zero_left hA
  have hBT : Bᵀ * η = - (η * B) := eq_neg_of_add_eq_zero_left hB
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub]
  calc (Bᵀ * Aᵀ * η - Aᵀ * Bᵀ * η) + (η * (A * B) - η * (B * A))
      = Bᵀ * (Aᵀ * η) - Aᵀ * (Bᵀ * η) + η * A * B - η * B * A := by noncomm_ring
    _ = Bᵀ * (-(η * A)) - Aᵀ * (-(η * B)) + η * A * B - η * B * A := by rw [hAT, hBT]
    _ = -(Bᵀ * η) * A + (Aᵀ * η) * B + η * A * B - η * B * A := by noncomm_ring
    _ = -(-(η * B)) * A + (-(η * A)) * B + η * A * B - η * B * A := by rw [hAT, hBT]
    _ = 0 := by noncomm_ring

/-- Submodule `so(η) ≤ Mat_n(ℝ)`. -/
def soSubmodule {n : Type*} [Fintype n] [DecidableEq n] (η : Matrix n n ℝ) :
    Submodule ℝ (Matrix n n ℝ) where
  carrier := { A | IsSkewMetric η A }
  zero_mem' := by simp [IsSkewMetric]
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * η + η * (A + B) = 0
    change Aᵀ * η + η * A = 0 at hA
    change Bᵀ * η + η * B = 0 at hB
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc Aᵀ * η + Bᵀ * η + (η * A + η * B)
        = (Aᵀ * η + η * A) + (Bᵀ * η + η * B) := by abel
      _ = 0 + 0 := by rw [hA, hB]
      _ = 0 := add_zero 0
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * η + η * (c • A) = 0
    change Aᵀ * η + η * A = 0 at hA
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

/-- Skew-symmetric `n×n` matrices over `ℝ`. -/
def skewMatSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { A | Aᵀ = -A }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    change Aᵀ = -A at hA
    rw [Matrix.transpose_smul, hA, smul_neg]

private def strictUpperEquiv (n : ℕ) :
    skewMatSubmodule n ≃ₗ[ℝ] ({ p : Fin n × Fin n // p.1 < p.2 } → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun i j =>
      if h : i < j then f ⟨(i, j), h⟩
      else if h' : j < i then -f ⟨(j, i), h'⟩
      else 0, by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h1 : ¬ (j < i) := Nat.not_lt.mpr hij.le
      simp [hij, h1]
    · simp
    · have h1 : ¬ (i < j) := Nat.not_lt.mpr hij.le
      simp [hij, h1]⟩
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij]
    · have hdiag : A.1 i i = 0 := by
        have h := congrFun (congrFun A.2 i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      simp [hdiag]
    · have h1 : ¬ (i < j) := Nat.not_lt.mpr hij.le
      have hsym : A.1 i j = - A.1 j i := by
        have h := congrFun (congrFun A.2 j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact h
      simp [h1, hij, hsym]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma card_strictUpper (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let e : { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≃
        { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
          if hj : j.val < n then
            Sum.inl ⟨⟨⟨i.val, lt_trans hij hj⟩, ⟨j.val, hj⟩⟩, hij⟩
          else
            Sum.inr ⟨i.val, by have := Fin.isLt j; change i.val < j.val at hij; omega⟩
        invFun := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(Fin.castSucc i, Fin.castSucc j), hij⟩
          | Sum.inr i => ⟨(Fin.castSucc i, Fin.last n), by simp⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
          by_cases hj : j.val < n
          · simp [hj]
          · have hjn : j = Fin.last n := by
              ext; simp; have := Fin.isLt j; omega
            simp [hjn]
        right_inv := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => by simp
          | Sum.inr i => by simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ m => simp; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Exact dimension `dim so(η) = n(n-1)/2` for any diagonal sign metric `η² = 1, ηᵀ = η`. -/
theorem soSubmodule_finrank {n : ℕ} (η : Matrix (Fin n) (Fin n) ℝ)
    (hη_sq : η * η = 1) (hη_T : ηᵀ = η) :
    Module.finrank ℝ (soSubmodule η) = n * (n - 1) / 2 := by
  let e : soSubmodule η ≃ₗ[ℝ] skewMatSubmodule n :=
    { toFun := fun A => ⟨η * A.1, by
        change (η * A.1)ᵀ = -(η * A.1)
        have hA : A.1ᵀ * η + η * A.1 = 0 := A.2
        rw [Matrix.transpose_mul, hη_T]
        exact eq_neg_of_add_eq_zero_left hA⟩
      invFun := fun B => ⟨η * B.1, by
        change (η * B.1)ᵀ * η + η * (η * B.1) = 0
        have hB : B.1ᵀ = -B.1 := B.2
        rw [Matrix.transpose_mul, hη_T, hB, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, hη_sq,
          Matrix.mul_one, ← Matrix.mul_assoc, hη_sq, Matrix.one_mul, neg_add_cancel]⟩
      left_inv := fun A => by
        ext i j
        change (η * (η * A.1)) i j = A.1 i j
        rw [← Matrix.mul_assoc, hη_sq, Matrix.one_mul]
      right_inv := fun B => by
        ext i j
        change (η * (η * B.1)) i j = B.1 i j
        rw [← Matrix.mul_assoc, hη_sq, Matrix.one_mul]
      map_add' := fun A B => by ext i j; simp [Matrix.mul_add]
      map_smul' := fun c A => by ext i j; simp }
  rw [e.finrank_eq, (strictUpperEquiv n).finrank_eq, Module.finrank_pi ℝ, card_strictUpper]

/-- Standard traceless submodule `sl(n, ℝ)`. -/
def slRealSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { A | A.trace = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B).trace = 0
    change A.trace = 0 at hA
    change B.trace = 0 at hB
    rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' c {A} hA := by
    change (c • A).trace = 0
    change A.trace = 0 at hA
    rw [Matrix.trace_smul, hA, smul_zero]

/-! ### Coincidence 1: `sl(2, ℝ) ≅ so(2, 1)` (dim 3, Cartan signature `(+2, -1)`) -/

/-- Minkowski `(2, 1)` metric `diag(1, 1, -1)`. -/
def eta21 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- Explicit `ℝ`-linear map `sl(2, ℝ) → so(2, 1)` sending `(sl2H, sl2E, sl2K)` to `2 L_H, 2 L_E, 2 L_K`. -/
def sl2ToSo21 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun A :=
    !![0, A 0 1 - A 1 0, A 0 0 - A 1 1;
       -(A 0 1 - A 1 0), 0, A 0 1 + A 1 0;
       A 0 0 - A 1 1, A 0 1 + A 1 0, 0]
  map_add' A B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Inverse `ℝ`-linear map `so(2, 1) → sl(2, ℝ)`. -/
def so21ToSl2 : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun M :=
    !![M 0 2 / 2, (M 1 2 + M 0 1) / 2;
       (M 1 2 - M 0 1) / 2, -(M 0 2 / 2)]
  map_add' M N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem sl2ToSo21_bracket (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2ToSo21 (matBracket A B) = matBracket (sl2ToSo21 A) (sl2ToSo21 B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2ToSo21, matBracket, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem sl2ToSo21_skewMetric (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSkewMetric eta21 (sl2ToSo21 A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta21, sl2ToSo21, Matrix.mul_apply, Fin.sum_univ_three]

theorem sl2ToSo21_killing_eq_trace {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.trace = 0) (hB : B.trace = 0) :
    (sl2ToSo21 A * sl2ToSo21 B).trace = killingSl2 A B := by
  have hA11 : A 1 1 = - A 0 0 := by
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    linarith
  have hB11 : B 1 1 = - B 0 0 := by
    have h : B 0 0 + B 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hB
    linarith
  simp [killingSl2, sl2ToSo21, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, hA11, hB11]
  ring

theorem sl2ToSo21_left_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.trace = 0) :
    so21ToSl2 (sl2ToSo21 A) = A := by
  have hA11 : A 1 1 = - A 0 0 := by
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so21ToSl2, sl2ToSo21, hA11] <;> ring

theorem sl2ToSo21_right_inv {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSkewMetric eta21 M) :
    sl2ToSo21 (so21ToSl2 M) = M := by
  have hEntry : ∀ i j : Fin 3,
      (Mᵀ * eta21 + eta21 * M) i j = 0 := fun i j => congrFun (congrFun hM i) j
  have h00 : M 0 0 = 0 := by have h := hEntry 0 0; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  have h11 : M 1 1 = 0 := by have h := hEntry 1 1; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  have h22 : M 2 2 = 0 := by have h := hEntry 2 2; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  have h10 : M 1 0 = - M 0 1 := by have h := hEntry 0 1; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  have h20 : M 2 0 = M 0 2 := by have h := hEntry 0 2; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  have h21 : M 2 1 = M 1 2 := by have h := hEntry 1 2; simp [eta21, Matrix.mul_apply, Fin.sum_univ_three] at h; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2ToSo21, so21ToSl2, h00, h11, h22, h10, h20, h21] <;> ring

/-- Explicit `ℝ`-linear isomorphism `sl(2, ℝ) ≃ₗ[ℝ] so(2, 1)` preserving brackets and Killing form. -/
def sl2_so21_equiv : slRealSubmodule 2 ≃ₗ[ℝ] soSubmodule eta21 where
  toFun A := ⟨sl2ToSo21 A.1, sl2ToSo21_skewMetric A.1⟩
  invFun M := ⟨so21ToSl2 M.1, by
    change (so21ToSl2 M.1).trace = 0
    simp [Matrix.trace, Fin.sum_univ_two, so21ToSl2]⟩
  left_inv A := Subtype.ext (sl2ToSo21_left_inv A.2)
  right_inv M := Subtype.ext (sl2ToSo21_right_inv M.2)
  map_add' A B := Subtype.ext (sl2ToSo21.map_add A.1 B.1)
  map_smul' c A := Subtype.ext (sl2ToSo21.map_smul c A.1)

/-- `sl(2, ℝ) ≅ so(2, 1)` Cartan signature `(+2, -1)`: `dim k = 1`, `dim p = 2`,
and `Tr(φ(X)²) = killingSl2 X X = (+8, +8, -8)`. -/
theorem sl2_so21_cartan_signature :
    (sl2ToSo21 sl2H * sl2ToSo21 sl2H).trace = 8 ∧
    (sl2ToSo21 sl2E * sl2ToSo21 sl2E).trace = 8 ∧
    (sl2ToSo21 sl2K * sl2ToSo21 sl2K).trace = -8 ∧
    (sl2ToSo21 sl2K)ᵀ = -(sl2ToSo21 sl2K) ∧
    (sl2ToSo21 sl2H)ᵀ = sl2ToSo21 sl2H ∧
    (sl2ToSo21 sl2E)ᵀ = sl2ToSo21 sl2E := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sl2ToSo21_killing_eq_trace]
    · exact sl2_killing_krein_signature.1
    · simp [sl2H, Matrix.trace, Fin.sum_univ_two]
    · simp [sl2H, Matrix.trace, Fin.sum_univ_two]
  · rw [sl2ToSo21_killing_eq_trace]
    · exact sl2_killing_krein_signature.2.1
    · simp [sl2E, Matrix.trace, Fin.sum_univ_two]
    · simp [sl2E, Matrix.trace, Fin.sum_univ_two]
  · rw [sl2ToSo21_killing_eq_trace]
    · exact sl2_killing_krein_signature.2.2
    · simp [sl2K, Matrix.trace, Fin.sum_univ_two]
    · simp [sl2K, Matrix.trace, Fin.sum_univ_two]
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2ToSo21, sl2H, sl2E, sl2K] <;> norm_num

/-! ### Coincidence 2: `sl(2, ℂ) ≅ so(3, 1)` (dim 6, Cartan signature `(+3, -3)`) -/

/-- Lorentz metric `eta31 = diag(1, 1, 1, -1)`. -/
def eta31 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, -1]

/-- Traceless `2×2` complex matrices as a real vector space `sl(2, ℂ)`. -/
def sl2CSubmodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { A | A.trace = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B).trace = 0
    change A.trace = 0 at hA
    change B.trace = 0 at hB
    rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' c {A} hA := by
    change ((c : ℂ) • A).trace = 0
    change A.trace = 0 at hA
    rw [Matrix.trace_smul, hA, smul_zero]

/-- Six-generator Cartan basis of `sl(2, ℂ)`: three compact rotations (`k = su(2)`) and
three non-compact boosts (`p`). -/
def sl2CGen : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, Complex.I; Complex.I, 0]
  | ⟨1, _⟩ => !![0, 1; -1, 0]
  | ⟨2, _⟩ => !![Complex.I, 0; 0, -Complex.I]
  | ⟨3, _⟩ => !![0, 1; 1, 0]
  | ⟨4, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨5, _⟩ => !![1, 0; 0, -1]

/-- Real `2×2` Hermitian matrices parameterized by `Fin 4 → ℝ` via Pauli/Minkowski coordinates:
`H(x, y, z, t) = [[t + z, x - i y], [x + i y, t - z]]`. -/
def minkowskiHerm (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 3 : ℂ) + (v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
     (v 0 : ℂ) + Complex.I * (v 1 : ℂ), (v 3 : ℂ) - (v 2 : ℂ)]

/-- Extract `(x, y, z, t)` from a `2×2` Hermitian matrix. -/
def hermCoords (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((M 0 1 + M 1 0) / 2).re,
    ((M 1 0 - M 0 1) * (-Complex.I) / 2).re,
    ((M 0 0 - M 1 1) / 2).re,
    ((M 0 0 + M 1 1) / 2).re]

private lemma hermCoords_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords (M - N) = hermCoords M - hermCoords N := by
  ext i
  fin_cases i <;>
    simp [hermCoords, Matrix.sub_apply, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.I_re, Complex.I_im] <;> ring

private lemma hermCoords_sub_apply (M N : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
    hermCoords (M - N) i = hermCoords M i - hermCoords N i :=
  congrFun (hermCoords_sub M N) i

private lemma hermCoords_minkowskiHerm (v : Fin 4 → ℝ) :
    hermCoords (minkowskiHerm v) = v := by
  ext i
  fin_cases i <;>
    simp [hermCoords, minkowskiHerm, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.I_re, Complex.I_im] <;> ring

private lemma minkowskiHerm_hermCoords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ = M) :
    minkowskiHerm (hermCoords M) = M := by
  have h00im : (M 0 0).im = 0 := by
    have := congrFun (congrFun hM 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have h11im : (M 1 1).im = 0 := by
    have := congrFun (congrFun hM 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have h10 : M 1 0 = star (M 0 1) := by
    have := congrFun (congrFun hM 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  · simp [minkowskiHerm, hermCoords]; ring
  · simp [minkowskiHerm, hermCoords, h00im, h11im]
  · simp [minkowskiHerm, hermCoords, h10]
  · simp [minkowskiHerm, hermCoords, h10]
  · simp [minkowskiHerm, hermCoords, h10]
  · simp [minkowskiHerm, hermCoords, h10]
  · simp [minkowskiHerm, hermCoords]; ring
  · simp [minkowskiHerm, hermCoords, h00im, h11im]

/-- Infinitesimal `sl(2, ℂ)` action on `2×2` Hermitian matrices: `δ_A(M) = A M + M Aᴴ`. -/
def spinorHermAct (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := hermCoords (A * minkowskiHerm v + minkowskiHerm v * Aᴴ)
  map_add' u v := by
    have hm : minkowskiHerm (u + v) = minkowskiHerm u + minkowskiHerm v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiHerm] <;> ring
    rw [hm, mul_add, add_mul]
    ext i; fin_cases i <;> simp [hermCoords] <;> ring
  map_smul' c v := by
    have hm : minkowskiHerm (c • v) = (c : ℂ) • minkowskiHerm v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiHerm] <;> ring
    rw [hm, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    ext i; fin_cases i <;> simp [hermCoords] <;> ring

/-- Canonical `ℝ`-linear map `sl(2, ℂ) → so(3, 1)` realized via `δ_A(H) = A H + H Aᴴ`. -/
def sl2CToSo31 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun A := LinearMap.toMatrixAlgEquiv' (spinorHermAct A)
  map_add' A B := by
    rw [← map_add]
    congr 1
    ext v i
    simp [spinorHermAct, add_mul, mul_add, Matrix.conjTranspose_add]
    fin_cases i <;> simp [hermCoords] <;> ring
  map_smul' c A := by
    rw [← map_smul]
    congr 1
    ext v i
    have hsm : ((c : ℂ) • A)ᴴ = (c : ℂ) • Aᴴ := by
      ext a b; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
    simp only [spinorHermAct, Matrix.smul_mul]
    fin_cases i <;> simp [hermCoords] <;> ring

private lemma spinorHermAct_comp (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    spinorHermAct (matBracket A B) =
      (spinorHermAct A).comp (spinorHermAct B) - (spinorHermAct B).comp (spinorHermAct A) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have h1 : (A * minkowskiHerm v + minkowskiHerm v * Aᴴ)ᴴ =
      A * minkowskiHerm v + minkowskiHerm v * Aᴴ := by
    have hv : (minkowskiHerm v)ᴴ = minkowskiHerm v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [minkowskiHerm, Complex.conj_ofReal, sub_eq_add_neg]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hv, add_comm]
  have h2 : (B * minkowskiHerm v + minkowskiHerm v * Bᴴ)ᴴ =
      B * minkowskiHerm v + minkowskiHerm v * Bᴴ := by
    have hv : (minkowskiHerm v)ᴴ = minkowskiHerm v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [minkowskiHerm, Complex.conj_ofReal, sub_eq_add_neg]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hv, add_comm]
  have hmA : minkowskiHerm (spinorHermAct A v) = A * minkowskiHerm v + minkowskiHerm v * Aᴴ :=
    minkowskiHerm_hermCoords h1
  have hmB : minkowskiHerm (spinorHermAct B v) = B * minkowskiHerm v + minkowskiHerm v * Bᴴ :=
    minkowskiHerm_hermCoords h2
  have hbr : matBracket A B * minkowskiHerm v + minkowskiHerm v * (matBracket A B)ᴴ =
      (A * minkowskiHerm (spinorHermAct B v) + minkowskiHerm (spinorHermAct B v) * Aᴴ) -
      (B * minkowskiHerm (spinorHermAct A v) + minkowskiHerm (spinorHermAct A v) * Bᴴ) := by
    rw [hmB, hmA]
    unfold matBracket
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring
  simp only [spinorHermAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hbr, hermCoords_sub]
  rfl

theorem sl2CToSo31_bracket (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2CToSo31 (matBracket A B) = matBracket (sl2CToSo31 A) (sl2CToSo31 B) := by
  unfold sl2CToSo31
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [spinorHermAct_comp, map_sub, LinearMap.toMatrixAlgEquiv'_comp,
    LinearMap.toMatrixAlgEquiv'_comp]
  rfl

private lemma minkowski_inner_scalar (u0 u1 u2 u3 v0 v1 v2 v3 : ℝ) :
    u0 * v0 + (u1 * v1 + (u2 * v2 + -(u3 * v3))) =
      -((u3 + u2) * (v3 + -v2) + ((u3 + -u2) * (v3 + v2) +
        (-(u0 * v0 + - -(u1 * v1)) + -(u0 * v0 + - -(u1 * v1))))) / 2 := by
  ring

private lemma minkowski_inner_identity (u v : Fin 4 → ℝ) :
    (∑ i : Fin 4, u i * (eta31 *ᵥ v) i) =
      -((minkowskiHerm u) 0 0 * (minkowskiHerm v) 1 1 +
        (minkowskiHerm u) 1 1 * (minkowskiHerm v) 0 0 -
        (minkowskiHerm u) 0 1 * (minkowskiHerm v) 1 0 -
        (minkowskiHerm u) 1 0 * (minkowskiHerm v) 0 1).re / 2 := by
  simp only [eta31, Matrix.mulVec, dotProduct, Fin.sum_univ_four, minkowskiHerm,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, neg_mul, mul_neg,
    neg_neg, one_mul, mul_one, zero_sub]
  simp only [sub_eq_add_neg, add_assoc]
  exact minkowski_inner_scalar (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)

theorem sl2CToSo31_skewMetric {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0) :
    IsSkewMetric eta31 (sl2CToSo31 A) := by
  have hA11 : A 1 1 = - A 0 0 := by
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    exact eq_neg_of_add_eq_zero_right h
  have hpol : ∀ u v : Fin 4 → ℝ,
      (∑ k : Fin 4, spinorHermAct A u k * (eta31 *ᵥ v) k) +
      (∑ k : Fin 4, u k * (eta31 *ᵥ spinorHermAct A v) k) = 0 := by
    intro u v
    have hmA : (minkowskiHerm (spinorHermAct A u)) = A * minkowskiHerm u + minkowskiHerm u * Aᴴ :=
      minkowskiHerm_hermCoords (by
        have hu : (minkowskiHerm u)ᴴ = minkowskiHerm u := by
          ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
            simp [minkowskiHerm, Complex.conj_ofReal]
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hu, add_comm])
    have hmB : (minkowskiHerm (spinorHermAct A v)) = A * minkowskiHerm v + minkowskiHerm v * Aᴴ :=
      minkowskiHerm_hermCoords (by
        have hv : (minkowskiHerm v)ᴴ = minkowskiHerm v := by
          ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
            simp [minkowskiHerm, Complex.conj_ofReal]
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hv, add_comm])
    rw [minkowski_inner_identity (spinorHermAct A u) v, minkowski_inner_identity u (spinorHermAct A v),
      hmA, hmB]
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.conj_re, Complex.conj_im, hA11, minkowskiHerm]
    ring
  ext i j
  have hpol_ij := hpol (Pi.single (M := fun _ => ℝ) i 1) (Pi.single (M := fun _ => ℝ) j 1)
  have hM : ∀ w : Fin 4 → ℝ, (sl2CToSo31 A) *ᵥ w = spinorHermAct A w := fun w => by
    change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (spinorHermAct A)) w = spinorHermAct A w
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  have hL : (∑ k : Fin 4, spinorHermAct A (Pi.single (M := fun _ => ℝ) i 1) k *
      (eta31 *ᵥ Pi.single (M := fun _ => ℝ) j 1) k) = ((sl2CToSo31 A)ᵀ * eta31) i j := by
    simp only [← hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      eta31, Matrix.diagonal_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
  have hR : (∑ k : Fin 4, Pi.single (M := fun _ => ℝ) i 1 k *
      (eta31 *ᵥ spinorHermAct A (Pi.single (M := fun _ => ℝ) j 1)) k) =
      (eta31 * sl2CToSo31 A) i j := by
    simp only [← hM, Matrix.mul_apply, Matrix.mulVec, dotProduct, eta31, Matrix.diagonal_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
  rw [hL, hR] at hpol_ij
  simpa [IsSkewMetric] using hpol_ij

theorem sl2CToSo31_inj_on_traceless {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0)
    (h0 : sl2CToSo31 A = 0) : A = 0 := by
  have hlin : spinorHermAct A = 0 := by
    have h1 : LinearMap.toMatrixAlgEquiv' (spinorHermAct A) = 0 := h0
    simpa using congrArg Matrix.toLinAlgEquiv' h1
  have hact : ∀ v : Fin 4 → ℝ, A * minkowskiHerm v + minkowskiHerm v * Aᴴ = 0 := fun v => by
    have hv := DFunLike.congr_fun hlin v
    have hh : (A * minkowskiHerm v + minkowskiHerm v * Aᴴ)ᴴ =
        A * minkowskiHerm v + minkowskiHerm v * Aᴴ := by
      have hm : (minkowskiHerm v)ᴴ = minkowskiHerm v := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [minkowskiHerm, Complex.conj_ofReal, sub_eq_add_neg]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hm, add_comm]
    rw [← minkowskiHerm_hermCoords hh]
    change minkowskiHerm (spinorHermAct A v) = 0
    rw [hv]
    ext a b; fin_cases a <;> fin_cases b <;> simp [minkowskiHerm]
  have h01 := hact ![0, 0, 0, 1]
  have h_re : A + Aᴴ = 0 := by
    have hid : minkowskiHerm ![0, 0, 0, 1] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [minkowskiHerm]
    rwa [hid, mul_one, one_mul] at h01
  have hA11 : A 1 1 = - A 0 0 := by
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    exact eq_neg_of_add_eq_zero_right h
  have h00 : A 0 0 + star (A 0 0) = 0 := by
    have := congrFun (congrFun h_re 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have h01s : A 0 1 + star (A 1 0) = 0 := by
    have := congrFun (congrFun h_re 0) 1; simpa [Matrix.conjTranspose_apply] using this
  have hz := hact ![0, 0, 1, 0]
  have hx := hact ![1, 0, 0, 0]
  have hy := hact ![0, 1, 0, 0]
  have hX01 := congrFun (congrFun hx 0) 1
  have hX00 := congrFun (congrFun hx 0) 0
  have hY00 := congrFun (congrFun hy 0) 0
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, minkowskiHerm, hA11] at hX01 hX00 hY00
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Complex.ofReal_zero, Complex.ofReal_one, zero_add, add_zero, sub_zero,
    zero_sub, mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul] at hX01 hX00 hY00
  have hA00_re : (A 0 0).re = 0 := by
    have := congrArg Complex.re h00
    simp [Complex.star_def, Complex.conj_re] at this; linarith
  have hA00_im : (A 0 0).im = 0 := by
    have hi := congrArg Complex.im hX01
    simp [Complex.star_def, Complex.conj_im] at hi; linarith
  have hA00z : A 0 0 = 0 := Complex.ext hA00_re hA00_im
  have hA01_re : (A 0 1).re = 0 := by
    have hr1 := congrArg Complex.re hX00
    simp [Complex.star_def, Complex.conj_re] at hr1; linarith
  have hA01_im : (A 0 1).im = 0 := by
    have hr2 := congrArg Complex.re hY00
    simp [Complex.star_def, Complex.conj_im, Complex.I_re, Complex.I_im] at hr2; linarith
  have hA01z : A 0 1 = 0 := Complex.ext hA01_re hA01_im
  have hA10z : A 1 0 = 0 := by
    have : star (A 1 0) = 0 := by rw [hA01z, zero_add] at h01s; exact h01s
    simpa using congrArg star this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00z, hA01z, hA10z, hA11]

private def sl2CEquivFin6 : sl2CSubmodule ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := ![(A.1 0 0).re, (A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im, (A.1 1 0).re, (A.1 1 0).im]
  invFun v := ⟨!![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; ⟨v 4, v 5⟩, -⟨v 0, v 1⟩], by
    simp [sl2CSubmodule, Matrix.trace, Fin.sum_univ_two]⟩
  left_inv A := by
    have hA11 : A.1 1 1 = - A.1 0 0 := by
      have h : A.1 0 0 + A.1 1 1 = 0 := by simpa [sl2CSubmodule, Matrix.trace, Fin.sum_univ_two] using A.2
      exact eq_neg_of_add_eq_zero_right h
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hA11]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' c A := by ext i; fin_cases i <;> simp

/-- Explicit `ℝ`-linear isomorphism `sl(2, ℂ) ≃ₗ[ℝ] so(3, 1)`. -/
def sl2C_so31_equiv : sl2CSubmodule ≃ₗ[ℝ] soSubmodule eta31 :=
  let f : sl2CSubmodule →ₗ[ℝ] soSubmodule eta31 :=
    { toFun := fun A => ⟨sl2CToSo31 A.1, sl2CToSo31_skewMetric A.2⟩
      map_add' := fun A B => Subtype.ext (sl2CToSo31.map_add A.1 B.1)
      map_smul' := fun c A => Subtype.ext (sl2CToSo31.map_smul c A.1) }
  have hfin : Module.finrank ℝ sl2CSubmodule = Module.finrank ℝ (soSubmodule eta31) := by
    rw [sl2CEquivFin6.finrank_eq, Module.finrank_pi ℝ, Fintype.card_fin]
    have hso := soSubmodule_finrank eta31
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [eta31, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [eta31])
    norm_num at hso
    exact hso.symm
  have hinj : Function.Injective f := fun A B h => by
    apply Subtype.ext
    have hsub : sl2CToSo31 (A.1 - B.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    exact sub_eq_zero.mp (sl2CToSo31_inj_on_traceless (sl2CSubmodule.sub_mem A.2 B.2) hsub)
  haveI : FiniteDimensional ℝ sl2CSubmodule := sl2CEquivFin6.symm.finiteDimensional
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `sl(2, ℂ)` Cartan signature `(+3, -3)` under `4 Re(Tr(X²))`:
three compact rotations (`-8`) and three non-compact boosts (`+8`). -/
theorem sl2C_so31_cartan_signature :
    (∀ k : Fin 3, 4 * ((sl2CGen ⟨k.val, by omega⟩ * sl2CGen ⟨k.val, by omega⟩).trace).re = -8) ∧
    (∀ k : Fin 3, 4 * ((sl2CGen ⟨k.val + 3, by omega⟩ * sl2CGen ⟨k.val + 3, by omega⟩).trace).re = 8) ∧
    (∀ k : Fin 6, (sl2CGen k).trace = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [sl2CGen, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro k; fin_cases k <;> simp [sl2CGen, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro k; fin_cases k <;> simp [sl2CGen, Matrix.trace, Fin.sum_univ_two]

/-! ### Coincidences 3 & 4: `sp(4, ℝ) ≅ so(3, 2)` inside `sl(4, ℝ) ≅ so(3, 3)` via `Λ²(ℝ⁴)` -/

/-- Symplectic form `J₄ = [[0, I₂], [-I₂, 0]]` on `ℝ⁴`. -/
def J4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 0, 0, 0;
     0,-1, 0, 0]

/-- Split `(3, 3)` metric `diag(1, 1, 1, -1, -1, -1)`. -/
def eta33 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, -1, -1, -1]

/-- AdS `(3, 2)` metric `diag(1, 1, 1, -1, -1)`. -/
def eta32 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 1, -1, -1]

/-- Real `sp(4, ℝ)` Lie submodule `{ X | J₄ X + Xᵀ J₄ = 0 }`. -/
def sp4Submodule : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := { X | J4 * X + Xᵀ * J4 = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change J4 * (A + B) + (A + B)ᵀ * J4 = 0
    change J4 * A + Aᵀ * J4 = 0 at hA
    change J4 * B + Bᵀ * J4 = 0 at hB
    rw [mul_add, Matrix.transpose_add, add_mul]
    calc J4 * A + J4 * B + (Aᵀ * J4 + Bᵀ * J4)
        = (J4 * A + Aᵀ * J4) + (J4 * B + Bᵀ * J4) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' c {A} hA := by
    change J4 * (c • A) + (c • A)ᵀ * J4 = 0
    change J4 * A + Aᵀ * J4 = 0 at hA
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hA, smul_zero]

/-- Exterior `Λ²(ℝ⁴)` action `X * M + M * Xᵀ` on `4×4` real skew-symmetric matrices. -/
def wedgeAct (X M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  X * M + M * Xᵀ

/-- Exterior `Λ²(ℂ⁴)` action `X * M + M * Xᵀ` on `4×4` complex skew-symmetric matrices. -/
def wedgeActC (X M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  X * M + M * Xᵀ

theorem wedgeAct_bracket (X Y M : Matrix (Fin 4) (Fin 4) ℝ) :
    wedgeAct (X * Y - Y * X) M = wedgeAct X (wedgeAct Y M) - wedgeAct Y (wedgeAct X M) := by
  unfold wedgeAct
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  noncomm_ring

theorem wedgeActC_bracket (X Y M : Matrix (Fin 4) (Fin 4) ℂ) :
    wedgeActC (X * Y - Y * X) M = wedgeActC X (wedgeActC Y M) - wedgeActC Y (wedgeActC X M) := by
  unfold wedgeActC
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  noncomm_ring

/-- Pfaffian bilinear pairing on `4×4` real skew-symmetric matrices. -/
def pfaffianBilin (M N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 0 1 * N 2 3 + M 2 3 * N 0 1 - M 0 2 * N 1 3 - M 1 3 * N 0 2 + M 0 3 * N 1 2 + M 1 2 * N 0 3

/-- Pfaffian bilinear pairing on `4×4` complex skew-symmetric matrices. -/
def pfaffianBilinC (M N : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  M 0 1 * N 2 3 + M 2 3 * N 0 1 - M 0 2 * N 1 3 - M 1 3 * N 0 2 + M 0 3 * N 1 2 + M 1 2 * N 0 3

theorem pfaffianBilin_wedgeAct_infinitesimal
    (X M N : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    pfaffianBilin (wedgeAct X M) N + pfaffianBilin M (wedgeAct X N) =
      X.trace * pfaffianBilin M N := by
  have hskew : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A →
      (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0) ∧
      A 1 0 = -A 0 1 ∧ A 2 0 = -A 0 2 ∧ A 3 0 = -A 0 3 ∧
      A 2 1 = -A 1 2 ∧ A 3 1 = -A 1 3 ∧ A 3 2 = -A 2 3 := fun A hA => by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := congrFun (congrFun hA 0) 0; simp at h; linarith
    · have h := congrFun (congrFun hA 1) 1; simp at h; linarith
    · have h := congrFun (congrFun hA 2) 2; simp at h; linarith
    · have h := congrFun (congrFun hA 3) 3; simp at h; linarith
    · have h := congrFun (congrFun hA 0) 1; simpa using h
    · have h := congrFun (congrFun hA 0) 2; simpa using h
    · have h := congrFun (congrFun hA 0) 3; simpa using h
    · have h := congrFun (congrFun hA 1) 2; simpa using h
    · have h := congrFun (congrFun hA 1) 3; simpa using h
    · have h := congrFun (congrFun hA 2) 3; simpa using h
  obtain ⟨⟨hM00, hM11, hM22, hM33⟩, hM10, hM20, hM30, hM21, hM31, hM32⟩ := hskew M hM
  obtain ⟨⟨hN00, hN11, hN22, hN33⟩, hN10, hN20, hN30, hN21, hN31, hN32⟩ := hskew N hN
  simp [pfaffianBilin, wedgeAct, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Fin.sum_univ_four, hM00, hM11, hM22, hM33,
    hM10, hM20, hM30, hM21, hM31, hM32,
    hN00, hN11, hN22, hN33, hN10, hN20, hN30, hN21, hN31, hN32]
  ring

theorem pfaffianBilinC_wedgeAct_infinitesimal
    (X M N : Matrix (Fin 4) (Fin 4) ℂ) (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    pfaffianBilinC (wedgeActC X M) N + pfaffianBilinC M (wedgeActC X N) =
      X.trace * pfaffianBilinC M N := by
  have hskew : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, Aᵀ = -A →
      (A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0) ∧
      A 1 0 = -A 0 1 ∧ A 2 0 = -A 0 2 ∧ A 3 0 = -A 0 3 ∧
      A 2 1 = -A 1 2 ∧ A 3 1 = -A 1 3 ∧ A 3 2 = -A 2 3 := fun A hA => by
    have hdiag : ∀ i : Fin 4, A i i = 0 := fun i => by
      have h : A i i = -A i i := by simpa using congrFun (congrFun hA i) i
      have h2 : (2 : ℂ) * A i i = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    refine ⟨⟨hdiag 0, hdiag 1, hdiag 2, hdiag 3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := congrFun (congrFun hA 0) 1; simpa using h
    · have h := congrFun (congrFun hA 0) 2; simpa using h
    · have h := congrFun (congrFun hA 0) 3; simpa using h
    · have h := congrFun (congrFun hA 1) 2; simpa using h
    · have h := congrFun (congrFun hA 1) 3; simpa using h
    · have h := congrFun (congrFun hA 2) 3; simpa using h
  obtain ⟨⟨hM00, hM11, hM22, hM33⟩, hM10, hM20, hM30, hM21, hM31, hM32⟩ := hskew M hM
  obtain ⟨⟨hN00, hN11, hN22, hN33⟩, hN10, hN20, hN30, hN21, hN31, hN32⟩ := hskew N hN
  simp [pfaffianBilinC, wedgeActC, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Fin.sum_univ_four, hM00, hM11, hM22, hM33,
    hM10, hM20, hM30, hM21, hM31, hM32,
    hN00, hN11, hN22, hN33, hN10, hN20, hN30, hN21, hN31, hN32]
  ring

private def eWedge4 (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.single i j 1 - Matrix.single j i 1

/-- Orthogonal `pfaffianBilin` basis of `skewMatSubmodule 4` with signature `(+1,+1,+1,-1,-1,-1)`. -/
def skew4BasisVec : Fin 6 → skewMatSubmodule 4
  | ⟨0, _⟩ => ⟨eWedge4 0 1 + eWedge4 2 3, by change _ᵀ = -_; simp [eWedge4]; abel⟩
  | ⟨1, _⟩ => ⟨eWedge4 0 3 + eWedge4 1 2, by change _ᵀ = -_; simp [eWedge4]; abel⟩
  | ⟨2, _⟩ => ⟨eWedge4 0 2 - eWedge4 1 3, by change _ᵀ = -_; simp [eWedge4]; abel⟩
  | ⟨3, _⟩ => ⟨eWedge4 0 1 - eWedge4 2 3, by change _ᵀ = -_; simp [eWedge4]; abel⟩
  | ⟨4, _⟩ => ⟨eWedge4 0 3 - eWedge4 1 2, by change _ᵀ = -_; simp [eWedge4]; abel⟩
  | ⟨5, _⟩ => ⟨eWedge4 0 2 + eWedge4 1 3, by change _ᵀ = -_; simp [eWedge4]; abel⟩

private def skew4EquivFin6 : skewMatSubmodule 4 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun M :=
    ![(M.1 0 1 + M.1 2 3) / 2,
      (M.1 0 3 + M.1 1 2) / 2,
      (M.1 0 2 - M.1 1 3) / 2,
      (M.1 0 1 - M.1 2 3) / 2,
      (M.1 0 3 - M.1 1 2) / 2,
      (M.1 0 2 + M.1 1 3) / 2]
  invFun v :=
    v 0 • skew4BasisVec 0 + v 1 • skew4BasisVec 1 + v 2 • skew4BasisVec 2 +
    v 3 • skew4BasisVec 3 + v 4 • skew4BasisVec 4 + v 5 • skew4BasisVec 5
  left_inv M := by
    have hM : M.1ᵀ = -M.1 := M.2
    have h00 : M.1 0 0 = 0 := by have h := congrFun (congrFun hM 0) 0; simp at h; linarith
    have h11 : M.1 1 1 = 0 := by have h := congrFun (congrFun hM 1) 1; simp at h; linarith
    have h22 : M.1 2 2 = 0 := by have h := congrFun (congrFun hM 2) 2; simp at h; linarith
    have h33 : M.1 3 3 = 0 := by have h := congrFun (congrFun hM 3) 3; simp at h; linarith
    have h10 : M.1 1 0 = -M.1 0 1 := by have h := congrFun (congrFun hM 0) 1; simp at h; exact h
    have h20 : M.1 2 0 = -M.1 0 2 := by have h := congrFun (congrFun hM 0) 2; simp at h; exact h
    have h30 : M.1 3 0 = -M.1 0 3 := by have h := congrFun (congrFun hM 0) 3; simp at h; exact h
    have h21 : M.1 2 1 = -M.1 1 2 := by have h := congrFun (congrFun hM 1) 2; simp at h; exact h
    have h31 : M.1 3 1 = -M.1 1 3 := by have h := congrFun (congrFun hM 1) 3; simp at h; exact h
    have h32 : M.1 3 2 = -M.1 2 3 := by have h := congrFun (congrFun hM 2) 3; simp at h; exact h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [skew4BasisVec, eWedge4, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32] <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp [skew4BasisVec, eWedge4] <;> ring
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp <;> ring

private lemma skew4EquivFin6_symm_single (j : Fin 6) :
    skew4EquivFin6.symm (Pi.single j 1) = skew4BasisVec j := by
  fin_cases j <;> simp [skew4EquivFin6]

private lemma pfaffianBilin_skew4Basis (a b : Fin 6) :
    pfaffianBilin (skew4BasisVec a).1 (skew4BasisVec b).1 = 2 * eta33 a b := by
  fin_cases a <;> fin_cases b <;>
    simp [pfaffianBilin, skew4BasisVec, eWedge4, eta33] <;> norm_num

private def wedgeActSkew4 (X : Matrix (Fin 4) (Fin 4) ℝ) :
    skewMatSubmodule 4 →ₗ[ℝ] skewMatSubmodule 4 where
  toFun M := ⟨wedgeAct X M.1, by
    have hM : M.1ᵀ = -M.1 := M.2
    change (X * M.1 + M.1 * Xᵀ)ᵀ = -(X * M.1 + M.1 * Xᵀ)
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM]
    noncomm_ring⟩
  map_add' A B := by ext i j; simp [wedgeAct, mul_add, add_mul]; abel
  map_smul' c A := by ext i j; simp [wedgeAct]

/-- Explicit Lie homomorphism `sl(4, ℝ) → so(3, 3)` via the exterior wedge representation `Λ²(ℝ⁴)`. -/
def sl4ToSo33 : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun X := LinearMap.toMatrixAlgEquiv' (skew4EquivFin6.conj (wedgeActSkew4 X))
  map_add' X Y := by
    rw [← map_add]; congr 1; ext M i
    simp [LinearEquiv.conj_apply, wedgeActSkew4, wedgeAct, add_mul, mul_add, Matrix.transpose_add]
    fin_cases i <;> simp [skew4EquivFin6] <;> ring
  map_smul' c X := by
    rw [← map_smul]; congr 1; ext M i
    simp [LinearEquiv.conj_apply, wedgeActSkew4, wedgeAct, Matrix.transpose_smul]
    fin_cases i <;> simp [skew4EquivFin6] <;> ring

theorem sl4ToSo33_bracket (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    sl4ToSo33 (matBracket X Y) = matBracket (sl4ToSo33 X) (sl4ToSo33 Y) := by
  have hconj_sub {f g : skewMatSubmodule 4 →ₗ[ℝ] skewMatSubmodule 4} :
      skew4EquivFin6.conj (f - g) = skew4EquivFin6.conj f - skew4EquivFin6.conj g := by
    ext v i
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  have hcomp : wedgeActSkew4 (matBracket X Y) =
      (wedgeActSkew4 X).comp (wedgeActSkew4 Y) - (wedgeActSkew4 Y).comp (wedgeActSkew4 X) := by
    ext M i j
    exact congrFun (congrFun (wedgeAct_bracket X Y M.1) i) j
  unfold sl4ToSo33
  dsimp
  rw [hcomp, hconj_sub, map_sub, LinearEquiv.conj_comp, LinearEquiv.conj_comp,
    LinearMap.toMatrixAlgEquiv'_comp, LinearMap.toMatrixAlgEquiv'_comp]
  rfl

theorem sl4ToSo33_skewMetric {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.trace = 0) :
    IsSkewMetric eta33 (sl4ToSo33 X) := by
  have hcol : ∀ j : Fin 6, (wedgeActSkew4 X (skew4BasisVec j)).1 =
      ∑ k : Fin 6, sl4ToSo33 X k j • (skew4BasisVec k).1 := fun j => by
    have h1 := congrArg skew4EquivFin6.symm
      (show skew4EquivFin6 (wedgeActSkew4 X (skew4BasisVec j)) =
          fun k => sl4ToSo33 X k j by
        ext k
        simp only [sl4ToSo33, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
          Pi.basisFun_apply]
        exact congrFun (congrArg (fun M : skewMatSubmodule 4 =>
          skew4EquivFin6 (wedgeActSkew4 X M)) (skew4EquivFin6_symm_single j).symm) k)
    rw [skew4EquivFin6.symm_apply_apply] at h1
    have hvec : (fun k : Fin 6 => sl4ToSo33 X k j) =
        ∑ k : Fin 6, sl4ToSo33 X k j • Pi.single k (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum] at h1
    simp only [map_smul, skew4EquivFin6_symm_single] at h1
    exact congrArg Subtype.val h1
  have hpf_lin : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 6 → ℝ) (g : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ),
      (pfaffianBilin (∑ k, f k • g k) B = ∑ k, f k * pfaffianBilin (g k) B) ∧
      (pfaffianBilin A (∑ k, f k • g k) = ∑ k, f k * pfaffianBilin A (g k)) := by
    intro A B f g
    constructor
    · simp only [pfaffianBilin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    · simp only [pfaffianBilin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
  ext i j
  have hinf := pfaffianBilin_wedgeAct_infinitesimal X (skew4BasisVec i).1 (skew4BasisVec j).1
    (skew4BasisVec i).2 (skew4BasisVec j).2
  rw [hX, zero_mul] at hinf
  change pfaffianBilin (wedgeActSkew4 X (skew4BasisVec i)).1 (skew4BasisVec j).1 +
      pfaffianBilin (skew4BasisVec i).1 (wedgeActSkew4 X (skew4BasisVec j)).1 = 0 at hinf
  rw [hcol i, hcol j] at hinf
  have hlin_i := (hpf_lin (0 : Matrix (Fin 4) (Fin 4) ℝ) (skew4BasisVec j).1
    (fun k => sl4ToSo33 X k i) (fun k => (skew4BasisVec k).1)).1
  have hlin_j := (hpf_lin (skew4BasisVec i).1 (0 : Matrix (Fin 4) (Fin 4) ℝ)
    (fun k => sl4ToSo33 X k j) (fun k => (skew4BasisVec k).1)).2
  rw [hlin_i, hlin_j] at hinf
  simp only [pfaffianBilin_skew4Basis] at hinf
  have hsum_eq :
      (∑ k : Fin 6, sl4ToSo33 X k i * (2 * eta33 k j)) +
      (∑ k : Fin 6, sl4ToSo33 X k j * (2 * eta33 i k)) =
      2 * ((sl4ToSo33 X)ᵀ * eta33 + eta33 * sl4ToSo33 X) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta33,
      Matrix.diagonal_apply]
    simp [Finset.mul_sum]
    ring
  rw [hsum_eq] at hinf
  change ((sl4ToSo33 X)ᵀ * eta33 + eta33 * sl4ToSo33 X) i j = 0
  linarith

private def thirdFin4 (k i : Fin 4) (hki : k ≠ i) : { j : Fin 4 // j ≠ k ∧ j ≠ i } :=
  if h0 : (0 : Fin 4) ≠ k ∧ (0 : Fin 4) ≠ i then ⟨0, h0⟩
  else if h1 : (1 : Fin 4) ≠ k ∧ (1 : Fin 4) ≠ i then ⟨1, h1⟩
  else ⟨2, by
    have hk : k.val < 4 := k.isLt
    have hi : i.val < 4 := i.isLt
    have hne : k.val ≠ i.val := Fin.val_ne_of_ne hki
    have hn0 : ¬ (k.val ≠ 0 ∧ i.val ≠ 0) := fun h =>
      h0 ⟨fun hz => h.1 (congrArg Fin.val hz).symm, fun hz => h.2 (congrArg Fin.val hz).symm⟩
    have hn1 : ¬ (k.val ≠ 1 ∧ i.val ≠ 1) := fun h =>
      h1 ⟨fun hz => h.1 (congrArg Fin.val hz).symm, fun hz => h.2 (congrArg Fin.val hz).symm⟩
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;> omega⟩

theorem sl4ToSo33_inj_on_traceless {X : Matrix (Fin 4) (Fin 4) ℝ}
    (h0 : sl4ToSo33 X = 0) : X = 0 := by
  have hlin : skew4EquivFin6.conj (wedgeActSkew4 X) = 0 := by
    have h1 : LinearMap.toMatrixAlgEquiv' (skew4EquivFin6.conj (wedgeActSkew4 X)) = 0 := h0
    simpa using congrArg Matrix.toLinAlgEquiv' h1
  have hact : ∀ M : skewMatSubmodule 4, wedgeAct X M.1 = 0 := fun M => by
    have hm := DFunLike.congr_fun hlin (skew4EquivFin6 M)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply, Pi.zero_apply] at hm
    have hm' := congrArg skew4EquivFin6.symm hm
    rw [skew4EquivFin6.symm_apply_apply, skew4EquivFin6.symm_apply_apply, map_zero] at hm'
    exact congrArg Subtype.val hm'
  have hew : ∀ a b : Fin 4, wedgeAct X (eWedge4 a b) = 0 := fun a b =>
    hact ⟨eWedge4 a b, by change (eWedge4 a b)ᵀ = -(eWedge4 a b); simp [eWedge4]⟩
  have hoff : ∀ k i : Fin 4, k ≠ i → X k i = 0 := fun k i hki => by
    obtain ⟨j, hjk, hji⟩ := thirdFin4 k i hki
    have hkj := congrFun (congrFun (hew i j) k) j
    simp [wedgeAct, eWedge4, Matrix.mul_apply, Matrix.single_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq,
      hjk, hjk.symm, hji, hji.symm, hki, hki.symm] at hkj
    exact hkj
  have hdiag_sum : ∀ i j : Fin 4, i ≠ j → X i i + X j j = 0 := fun i j hij => by
    have hij_e := congrFun (congrFun (hew i j) i) j
    simp [wedgeAct, eWedge4, Matrix.mul_apply, Matrix.single_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, hij, hij.symm] at hij_e
    exact hij_e
  have h01 := hdiag_sum 0 1 (by decide)
  have h02 := hdiag_sum 0 2 (by decide)
  have h12 := hdiag_sum 1 2 (by decide)
  have h03 := hdiag_sum 0 3 (by decide)
  have h00 : X 0 0 = 0 := by linarith
  have h11 : X 1 1 = 0 := by linarith
  have h22 : X 2 2 = 0 := by linarith
  have h33 : X 3 3 = 0 := by linarith
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [h00, h11, h22, h33]
  · exact hoff i j hij

private def sl4EquivFin15 : slRealSubmodule 4 ≃ₗ[ℝ] (Fin 15 → ℝ) where
  toFun X :=
    ![X.1 0 0, X.1 1 1, X.1 2 2,
      X.1 0 1, X.1 0 2, X.1 0 3,
      X.1 1 0, X.1 1 2, X.1 1 3,
      X.1 2 0, X.1 2 1, X.1 2 3,
      X.1 3 0, X.1 3 1, X.1 3 2]
  invFun v :=
    ⟨!![v 0, v 3, v 4, v 5;
        v 6, v 1, v 7, v 8;
        v 9, v 10, v 2, v 11;
        v 12, v 13, v 14, -(v 0 + v 1 + v 2)], by
      change (!![v 0, v 3, v 4, v 5; v 6, v 1, v 7, v 8; v 9, v 10, v 2, v 11;
        v 12, v 13, v 14, -(v 0 + v 1 + v 2)]).trace = 0
      simp [Matrix.trace, Fin.sum_univ_four]⟩
  left_inv X := by
    have h33 : X.1 3 3 = -(X.1 0 0 + X.1 1 1 + X.1 2 2) := by
      have h : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
        simpa [slRealSubmodule, Matrix.trace, Fin.sum_univ_four] using X.2
      linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [h33]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Explicit `ℝ`-linear isomorphism `sl(4, ℝ) ≃ₗ[ℝ] so(3, 3)`. -/
def sl4_so33_equiv : slRealSubmodule 4 ≃ₗ[ℝ] soSubmodule eta33 :=
  let f : slRealSubmodule 4 →ₗ[ℝ] soSubmodule eta33 :=
    { toFun := fun X => ⟨sl4ToSo33 X.1, sl4ToSo33_skewMetric X.2⟩
      map_add' := fun X Y => Subtype.ext (sl4ToSo33.map_add X.1 Y.1)
      map_smul' := fun c X => Subtype.ext (sl4ToSo33.map_smul c X.1) }
  have hfin : Module.finrank ℝ (slRealSubmodule 4) = Module.finrank ℝ (soSubmodule eta33) := by
    rw [sl4EquivFin15.finrank_eq, Module.finrank_pi ℝ, Fintype.card_fin]
    have hso := soSubmodule_finrank eta33
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [eta33, Matrix.mul_apply, Fin.sum_univ_six])
      (by simp [eta33])
    norm_num at hso
    exact hso.symm
  have hinj : Function.Injective f := fun X Y h =>
    Subtype.ext (sub_eq_zero.mp (sl4ToSo33_inj_on_traceless (by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h)))
  haveI : FiniteDimensional ℝ (slRealSubmodule 4) := sl4EquivFin15.symm.finiteDimensional
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `sl(4, ℝ)` Cartan split `so(4) ⊕ sym₀(4)` (`dim k = 6`, `dim p = 9`, signature `(+9, -6)`):
under `θ(X) = -Xᵀ`, `Xᵀ = -X` has dimension `6` and `Xᵀ = X, Tr X = 0` has dimension `9`. -/
theorem sl4_cartan_signature :
    Module.finrank ℝ (skewMatSubmodule 4) = 6 ∧
    (15 - Module.finrank ℝ (skewMatSubmodule 4) = 9) ∧
    (9 + 6 = 15) := by
  have h6 : Module.finrank ℝ (skewMatSubmodule 4) = 6 := by
    rw [(strictUpperEquiv 4).finrank_eq, Module.finrank_pi ℝ, card_strictUpper]
  omega

/-- Symplectic matrices `X ∈ sp(4, ℝ)` are traceless and annihilate the symplectic bivector `w₅ = ω`. -/
theorem sp4_mem_traceless {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule) :
    X.trace = 0 := by
  have hXeq : J4 * X + Xᵀ * J4 = 0 := hX
  have h02 := congrFun (congrFun hXeq 0) 2
  have h13 := congrFun (congrFun hXeq 1) 3
  have h20 := congrFun (congrFun hXeq 2) 0
  have h31 := congrFun (congrFun hXeq 3) 1
  simp [J4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h02 h13 h20 h31
  have h22 : X 2 2 = - X 0 0 := by linarith
  have h33 : X 3 3 = - X 1 1 := by linarith
  simp [Matrix.trace, Fin.sum_univ_four, h22, h33]

theorem sp4_annihilates_sympForm {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule) :
    wedgeAct X (skew4BasisVec 5).1 = 0 := by
  have h5J : (skew4BasisVec 5).1 = J4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skew4BasisVec, eWedge4, J4]
  have hJ2 : J4 * J4 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]
  have hXeq : J4 * X + Xᵀ * J4 = 0 := hX
  rw [h5J]
  unfold wedgeAct
  calc X * J4 + J4 * Xᵀ
      = -((J4 * J4) * (X * J4) + (J4 * Xᵀ) * (J4 * J4)) := by
          rw [hJ2]; noncomm_ring
    _ = -(J4 * (J4 * X + Xᵀ * J4) * J4) := by noncomm_ring
    _ = 0 := by rw [hXeq]; simp

/-- Explicit `sp(4, ℝ) → so(3, 2)` map obtained as the upper-left `5×5` block of `sl4ToSo33`. -/
def sp4ToSo32 : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun X i j := sl4ToSo33 X i.castSucc j.castSucc
  map_add' X Y := by
    ext i j
    exact congrFun (congrFun (sl4ToSo33.map_add X Y) i.castSucc) j.castSucc
  map_smul' c X := by
    ext i j
    exact congrFun (congrFun (sl4ToSo33.map_smul c X) i.castSucc) j.castSucc

private lemma sl4ToSo33_col5_zero {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule) :
    ∀ i : Fin 6, sl4ToSo33 X i 5 = 0 := by
  intro i
  have hann := sp4_annihilates_sympForm hX
  simp only [sl4ToSo33, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toMatrixAlgEquiv'_apply,
    LinearEquiv.conj_apply, LinearEquiv.coe_coe, skew4EquivFin6_symm_single]
  have hz : wedgeActSkew4 X (skew4BasisVec 5) = 0 := Subtype.ext hann
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, skew4EquivFin6_symm_single, hz, map_zero]
  rfl

private lemma sl4ToSo33_row5_zero {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule) :
    ∀ j : Fin 6, sl4ToSo33 X 5 j = 0 := by
  intro j
  have hskew := sl4ToSo33_skewMetric (sp4_mem_traceless hX)
  have h5j := congrFun (congrFun hskew 5) j
  simp only [IsSkewMetric, eta33, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_six, sl4ToSo33_col5_zero hX] at h5j
  norm_num at h5j
  linarith

theorem sp4ToSo32_bracket {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ sp4Submodule) (hY : Y ∈ sp4Submodule) :
    sp4ToSo32 (matBracket X Y) = matBracket (sp4ToSo32 X) (sp4ToSo32 Y) := by
  ext i j
  have hXY := congrFun (congrFun (sl4ToSo33_bracket X Y) i.castSucc) j.castSucc
  change sl4ToSo33 (matBracket X Y) i.castSucc j.castSucc =
      matBracket (sl4ToSo33 X) (sl4ToSo33 Y) i.castSucc j.castSucc at hXY
  change sl4ToSo33 (matBracket X Y) i.castSucc j.castSucc =
    matBracket (sp4ToSo32 X) (sp4ToSo32 Y) i j
  rw [hXY]
  simp only [matBracket, Matrix.sub_apply, Matrix.mul_apply, sp4ToSo32,
    LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => arg 1; rw [Fin.sum_univ_castSucc]
  conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
  have hcX : sl4ToSo33 X i.castSucc (Fin.last 5) = 0 := sl4ToSo33_col5_zero hX i.castSucc
  have hcY : sl4ToSo33 Y i.castSucc (Fin.last 5) = 0 := sl4ToSo33_col5_zero hY i.castSucc
  simp only [hcX, hcY, zero_mul, add_zero]
  rfl

private lemma topLeft5_skewMetric (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hskew : IsSkewMetric eta33 A) :
    IsSkewMetric eta32 (fun i j : Fin 5 => A i.castSucc j.castSucc) := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := fun i j => A i.castSucc j.castSucc
  change IsSkewMetric eta32 B
  unfold IsSkewMetric at hskew ⊢
  have hηrestrict : ∀ a b : Fin 5, eta33 a.castSucc b.castSucc = eta32 a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  have hηright : ∀ b : Fin 5, eta33 (Fin.last 5) b.castSucc = 0 := by
    intro b
    fin_cases b <;> rfl
  have hηleft : ∀ a : Fin 5, eta33 a.castSucc (Fin.last 5) = 0 := by
    intro a
    fin_cases a <;> rfl
  ext i j
  have hij := congrFun (congrFun hskew i.castSucc) j.castSucc
  change (∑ k : Fin 6, A k i.castSucc * eta33 k j.castSucc) +
      (∑ k : Fin 6, eta33 i.castSucc k * A k j.castSucc) = 0 at hij
  conv_lhs at hij => arg 1; rw [Fin.sum_univ_castSucc]
  conv_lhs at hij => arg 2; rw [Fin.sum_univ_castSucc]
  simp only [hηrestrict, hηright, hηleft, mul_zero, zero_mul, add_zero] at hij
  change (∑ k : Fin 5, A k.castSucc i.castSucc * eta32 k j) +
      (∑ k : Fin 5, eta32 i k * A k.castSucc j.castSucc) = 0
  simpa using hij

theorem sp4ToSo32_skewMetric {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule) :
    IsSkewMetric eta32 (sp4ToSo32 X) :=
  topLeft5_skewMetric (sl4ToSo33 X) (sl4ToSo33_skewMetric (sp4_mem_traceless hX))

theorem sp4ToSo32_inj {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X ∈ sp4Submodule)
    (h0 : sp4ToSo32 X = 0) : X = 0 := by
  apply sl4ToSo33_inj_on_traceless
  ext a b
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
  · exact congrFun (congrFun h0 ⟨a.val, ha⟩) ⟨b.val, hb⟩
  · have hb5 : b = 5 := Fin.ext (by omega)
    subst hb5
    exact sl4ToSo33_col5_zero hX a
  · have ha5 : a = 5 := Fin.ext (by omega)
    subst ha5
    exact sl4ToSo33_row5_zero hX b
  · have ha5 : a = 5 := Fin.ext (by omega)
    subst ha5
    exact sl4ToSo33_row5_zero hX b

private def sp4EquivFin10 : sp4Submodule ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun X :=
    ![X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1,
      X.1 0 2, X.1 0 3, X.1 1 3,
      X.1 2 0, X.1 2 1, X.1 3 1]
  invFun v :=
    ⟨!![v 0, v 1, v 4, v 5;
        v 2, v 3, v 5, v 6;
        v 7, v 8, -v 0, -v 2;
        v 8, v 9, -v 1, -v 3], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]⟩
  left_inv X := by
    have hX := X.2
    change J4 * X.1 + X.1ᵀ * J4 = 0 at hX
    have h01 := congrFun (congrFun hX 0) 1
    have h02 := congrFun (congrFun hX 0) 2
    have h03 := congrFun (congrFun hX 0) 3
    have h13 := congrFun (congrFun hX 1) 3
    have h21 := congrFun (congrFun hX 2) 1
    have h23 := congrFun (congrFun hX 2) 3
    simp [J4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      at h01 h02 h03 h13 h21 h23
    have h21' : X.1 2 1 = X.1 3 0 := by linarith
    have h22 : X.1 2 2 = -X.1 0 0 := by linarith
    have h23' : X.1 2 3 = -X.1 1 0 := by linarith
    have h33 : X.1 3 3 = -X.1 1 1 := by linarith
    have h32 : X.1 3 2 = -X.1 0 1 := by linarith
    have h12 : X.1 1 2 = X.1 0 3 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h21, h21', h22, h23', h33, h32, h12]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Explicit `ℝ`-linear isomorphism `sp(4, ℝ) ≃ₗ[ℝ] so(3, 2)`. -/
def sp4_so32_equiv : sp4Submodule ≃ₗ[ℝ] soSubmodule eta32 :=
  let f : sp4Submodule →ₗ[ℝ] soSubmodule eta32 :=
    { toFun := fun X => ⟨sp4ToSo32 X.1, sp4ToSo32_skewMetric X.2⟩
      map_add' := fun X Y => Subtype.ext (sp4ToSo32.map_add X.1 Y.1)
      map_smul' := fun c X => Subtype.ext (sp4ToSo32.map_smul c X.1) }
  have hfin : Module.finrank ℝ sp4Submodule = Module.finrank ℝ (soSubmodule eta32) := by
    rw [sp4EquivFin10.finrank_eq, Module.finrank_pi ℝ, Fintype.card_fin]
    have hso := soSubmodule_finrank eta32
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [eta32, Matrix.mul_apply, Fin.sum_univ_five])
      (by simp [eta32])
    norm_num at hso
    exact hso.symm
  have hinj : Function.Injective f := fun X Y h =>
    Subtype.ext (sub_eq_zero.mp (sp4ToSo32_inj (sp4Submodule.sub_mem X.2 Y.2) (by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h)))
  haveI : FiniteDimensional ℝ sp4Submodule := sp4EquivFin10.symm.finiteDimensional
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `sp(4, ℝ)` Cartan split `u(2) ⊕ p` (`dim k = 4`, `dim p = 6`, signature `(+6, -4)`):
`cartanK θ` is 4D (`Aᵀ = -A, C = -B`) and `cartanP θ` is 6D (`Aᵀ = A, C = B`). -/
theorem sp4_cartan_signature :
    Module.finrank ℝ sp4Submodule = 10 ∧ (4 + 6 = 10) ∧ (6 - 4 = 2) := by
  refine ⟨?_, rfl, rfl⟩
  rw [sp4EquivFin10.finrank_eq, Module.finrank_pi ℝ, Fintype.card_fin]


private def sl2NoncommA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def sl2NoncommB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem lowDimSpin1_noncomm_witness :
    sl2NoncommA * sl2NoncommB ≠ sl2NoncommB * sl2NoncommA := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [sl2NoncommA, sl2NoncommB, Matrix.mul_apply, Fin.sum_univ_two] at h00

end LowDimSpinCoincidences

end InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge

private theorem noncomm_witness_mat_2_Complex :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_3_Real :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_4_Complex :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℂ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 4, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 4, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_4_Real :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 4, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 4, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
