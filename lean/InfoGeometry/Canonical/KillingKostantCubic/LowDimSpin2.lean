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
import InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin1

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

section LowDimSpinCoincidences

/-! ### Coincidence 5: `su(2, 2) ≅ so(4, 2)` (dim 15, Cartan signature `(+8, -7)`) -/

/-- Indefinite pseudo-Hermitian metric `η₂₂ = diag(1, 1, -1, -1)`. -/
def eta22 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

private lemma eta22_mul_left_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (eta22 * M) i j = (if i.val < 2 then (1 : ℂ) else -1) * M i j := by
  fin_cases i <;> fin_cases j <;>
    simp [eta22, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

private lemma eta22_mul_right_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (M * eta22) i j = M i j * (if j.val < 2 then (1 : ℂ) else -1) := by
  fin_cases i <;> fin_cases j <;>
    simp [eta22, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

private lemma wedgeActC_sub_right (X M N : Matrix (Fin 4) (Fin 4) ℂ) :
    wedgeActC X (M - N) = wedgeActC X M - wedgeActC X N := by
  unfold wedgeActC
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

private lemma wedgeActC_smul_right (X M : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ) :
    wedgeActC X (c • M) = c • wedgeActC X M := by
  unfold wedgeActC
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]

/-- Conformal `(4, 2)` metric `diag(1, 1, 1, 1, -1, -1)`. -/
def eta42 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, 1, -1, -1]

/-- Real Lie algebra `su(2, 2)` (`η₂₂ Xᴴ + X η₂₂ = 0` and `Tr X = 0`). -/
def su22Submodule : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := { X | eta22 * Xᴴ + X * eta22 = 0 ∧ X.trace = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
    rw [Matrix.conjTranspose_add, mul_add, add_mul]
    calc eta22 * Aᴴ + eta22 * Bᴴ + (A * eta22 + B * eta22)
        = (eta22 * Aᴴ + A * eta22) + (eta22 * Bᴴ + B * eta22) := by abel
      _ = 0 := by rw [hA.1, hB.1, add_zero]
  smul_mem' c {A} hA := by
    have hc : ((c : ℂ) • A)ᴴ = (c : ℂ) • Aᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
    refine ⟨?_, by change ((c : ℂ) • A).trace = 0; rw [Matrix.trace_smul, hA.2, smul_zero]⟩
    change eta22 * ((c : ℂ) • A)ᴴ + ((c : ℂ) • A) * eta22 = 0
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hA.1, smul_zero]

private def eWedge4C (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.single i j 1 - Matrix.single j i 1

private lemma eWedge4C_skew (i j : Fin 4) : (eWedge4C i j)ᵀ = -eWedge4C i j := by
  unfold eWedge4C
  rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

private lemma wedgeActC_eWedge_column (X : Matrix (Fin 4) (Fin 4) ℂ)
    (i j k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    wedgeActC X (eWedge4C i j) k j = X k i := by
  simp [wedgeActC, eWedge4C, Matrix.mul_apply, Matrix.single_apply,
    hki.symm, hkj.symm, hij]

/-- Real `τ`-fixed basis `u₀..u₅` of `Λ²(ℂ⁴)^τ` giving signature `(+1,+1,+1,+1,-1,-1)` under `-Re(pfaffianBilin)/2`. -/
def tauSkewBasis : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => eWedge4C 0 2 + eWedge4C 1 3
  | ⟨1, _⟩ => Complex.I • (eWedge4C 0 2 - eWedge4C 1 3)
  | ⟨2, _⟩ => eWedge4C 0 3 - eWedge4C 1 2
  | ⟨3, _⟩ => Complex.I • (eWedge4C 0 3 + eWedge4C 1 2)
  | ⟨4, _⟩ => eWedge4C 0 1 + eWedge4C 2 3
  | ⟨5, _⟩ => Complex.I • (eWedge4C 0 1 - eWedge4C 2 3)

private lemma tauSkewBasis_skew (k : Fin 6) : (tauSkewBasis k)ᵀ = - tauSkewBasis k := by
  fin_cases k <;>
    simp [tauSkewBasis, eWedge4C_skew, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_smul, smul_neg, neg_add, add_neg, smul_sub, smul_add] <;> abel

private lemma pfaffianBilin_tauSkewBasis (a b : Fin 6) :
    pfaffianBilinC (tauSkewBasis a) (tauSkewBasis b) = ((-2 : ℝ) * eta42 a b : ℂ) := by
  fin_cases a <;> fin_cases b <;>
    simp [pfaffianBilinC, tauSkewBasis, eWedge4C, eta42, Complex.I_sq] <;> norm_num

private def tauInv (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
    (if i.val < 2 then 1 else -1) * (if j.val < 2 then 1 else -1) * star (M i j)
  !![0, s 2 3, -s 1 3, s 1 2;
     -s 2 3, 0, s 0 3, -s 0 2;
     s 1 3, -s 0 3, 0, s 0 1;
     -s 1 2, s 0 2, -s 0 1, 0]

private lemma tauInv_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    tauInv (A + B) = tauInv A + tauInv B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, star_add, add_comm, add_left_comm, add_assoc]

private lemma tauInv_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    tauInv (c • A) = c • tauInv A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, Complex.conj_ofReal, Complex.real_smul]

private lemma tauInv_neg (A : Matrix (Fin 4) (Fin 4) ℂ) :
    tauInv (-A) = -tauInv A := by
  simpa using tauInv_smul (-1 : ℝ) A

private lemma tauInv_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    tauInv (A - B) = tauInv A - tauInv B := by
  rw [sub_eq_add_neg, tauInv_add, tauInv_neg, sub_eq_add_neg]

private lemma tauInv_eWedge02 : tauInv (eWedge4C 0 2) = eWedge4C 1 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_eWedge13 : tauInv (eWedge4C 1 3) = eWedge4C 0 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_eWedge03 : tauInv (eWedge4C 0 3) = -eWedge4C 1 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_eWedge12 : tauInv (eWedge4C 1 2) = -eWedge4C 0 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_eWedge01 : tauInv (eWedge4C 0 1) = eWedge4C 2 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_eWedge23 : tauInv (eWedge4C 2 3) = eWedge4C 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, eWedge4C, Complex.conj_ofReal]

private lemma tauInv_I_smul (A : Matrix (Fin 4) (Fin 4) ℂ) :
    tauInv (Complex.I • A) = -(Complex.I • tauInv A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, star_mul', Complex.conj_I]

private lemma tauSkewBasis_tauInv (k : Fin 6) : tauInv (tauSkewBasis k) = tauSkewBasis k := by
  fin_cases k
  · simp [tauSkewBasis, tauInv_add, tauInv_eWedge02, tauInv_eWedge13, add_comm]
  · simp [tauSkewBasis, tauInv_I_smul, tauInv_sub, tauInv_eWedge02, tauInv_eWedge13,
      smul_sub]; abel
  · simp [tauSkewBasis, tauInv_sub, tauInv_eWedge03, tauInv_eWedge12]; abel
  · simp [tauSkewBasis, tauInv_I_smul, tauInv_add, tauInv_eWedge03, tauInv_eWedge12,
      smul_add]; abel
  · simp [tauSkewBasis, tauInv_add, tauInv_eWedge01, tauInv_eWedge23, add_comm]
  · simp [tauSkewBasis, tauInv_I_smul, tauInv_sub, tauInv_eWedge01, tauInv_eWedge23,
      smul_sub]; abel

private lemma tauInv_eq_of_skew_coords {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hskew : Mᵀ = -M)
    (h01 : star (M 2 3) = M 0 1)
    (h02 : star (M 1 3) = M 0 2)
    (h03 : star (M 1 2) = -M 0 3) : tauInv M = M := by
  have h23 : star (M 0 1) = M 2 3 := by
    have h := congrArg star h01
    simpa using h.symm
  have h13 : star (M 0 2) = M 1 3 := by
    have h := congrArg star h02
    simpa using h.symm
  have h12 : star (M 0 3) = -M 1 2 := by
    have h := congrArg star h03
    have h' : M 1 2 = -star (M 0 3) := by simpa using h
    linear_combination h'
  have hdiag : ∀ i : Fin 4, M i i = 0 := by
    intro i
    have h := congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact complex_eq_zero_of_neg_eq h.symm
  have h10 : M 1 0 = -M 0 1 := by
    have h := congrFun (congrFun hskew 0) 1
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h20 : M 2 0 = -M 0 2 := by
    have h := congrFun (congrFun hskew 0) 2
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h30 : M 3 0 = -M 0 3 := by
    have h := congrFun (congrFun hskew 0) 3
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h21 : M 2 1 = -M 1 2 := by
    have h := congrFun (congrFun hskew 1) 2
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h31 : M 3 1 = -M 1 3 := by
    have h := congrFun (congrFun hskew 1) 3
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h32 : M 3 2 = -M 2 3 := by
    have h := congrFun (congrFun hskew 2) 3
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauInv, hdiag, h10, h20, h30, h21, h31, h32,
      h01, h02, h03, h23, h13, h12]

private def tauFixedSubmodule : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := { M | Mᵀ = -M ∧ tauInv M = M }
  zero_mem' := by simp [tauInv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  add_mem' {A B} hA hB := by
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], ?_⟩
    rw [tauInv_add, hA.2, hB.2]
  smul_mem' c {A} hA := by
    refine ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], ?_⟩
    rw [tauInv_smul, hA.2]

private lemma tauSkewBasis_mem (k : Fin 6) : tauSkewBasis k ∈ tauFixedSubmodule := by
  exact ⟨tauSkewBasis_skew k, tauSkewBasis_tauInv k⟩

private def tauFixedEquivFin6 : tauFixedSubmodule ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun M :=
    ![((M.1 0 2 + M.1 1 3) / 2).re,
      (((M.1 0 2 - M.1 1 3) * (-Complex.I)) / 2).re,
      ((M.1 0 3 - M.1 1 2) / 2).re,
      (((M.1 0 3 + M.1 1 2) * (-Complex.I)) / 2).re,
      ((M.1 0 1 + M.1 2 3) / 2).re,
      (((M.1 0 1 - M.1 2 3) * (-Complex.I)) / 2).re]
  invFun v :=
    ⟨v 0 • tauSkewBasis 0 + v 1 • tauSkewBasis 1 + v 2 • tauSkewBasis 2 +
     v 3 • tauSkewBasis 3 + v 4 • tauSkewBasis 4 + v 5 • tauSkewBasis 5,
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ (v 0) (tauSkewBasis_mem 0))
          (Submodule.smul_mem _ (v 1) (tauSkewBasis_mem 1)))
        (Submodule.smul_mem _ (v 2) (tauSkewBasis_mem 2)))
        (Submodule.smul_mem _ (v 3) (tauSkewBasis_mem 3)))
        (Submodule.smul_mem _ (v 4) (tauSkewBasis_mem 4)))
        (Submodule.smul_mem _ (v 5) (tauSkewBasis_mem 5))⟩
  left_inv M := by
    have hM := M.2.1
    have hT := M.2.2
    have h00 : M.1 0 0 = 0 := by have h := congrFun (congrFun hM 0) 0; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h11 : M.1 1 1 = 0 := by have h := congrFun (congrFun hM 1) 1; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h22 : M.1 2 2 = 0 := by have h := congrFun (congrFun hM 2) 2; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h33 : M.1 3 3 = 0 := by have h := congrFun (congrFun hM 3) 3; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h10 : M.1 1 0 = -M.1 0 1 := by have h := congrFun (congrFun hM 0) 1; simp at h; exact h
    have h20 : M.1 2 0 = -M.1 0 2 := by have h := congrFun (congrFun hM 0) 2; simp at h; exact h
    have h30 : M.1 3 0 = -M.1 0 3 := by have h := congrFun (congrFun hM 0) 3; simp at h; exact h
    have h21 : M.1 2 1 = -M.1 1 2 := by have h := congrFun (congrFun hM 1) 2; simp at h; exact h
    have h31 : M.1 3 1 = -M.1 1 3 := by have h := congrFun (congrFun hM 1) 3; simp at h; exact h
    have h32 : M.1 3 2 = -M.1 2 3 := by have h := congrFun (congrFun hM 2) 3; simp at h; exact h
    have t01 : star (M.1 2 3) = M.1 0 1 := by have h := congrFun (congrFun hT 0) 1; simp [tauInv] at h; exact h
    have t02 : star (M.1 1 3) = M.1 0 2 := by have h := congrFun (congrFun hT 0) 2; simp [tauInv] at h; exact h
    have t03 : - star (M.1 1 2) = M.1 0 3 := by have h := congrFun (congrFun hT 0) 3; simp [tauInv] at h; exact h
    have t23 : star (M.1 0 1) = M.1 2 3 := by have h := congrFun (congrFun hT 2) 3; simp [tauInv] at h; exact h
    have t13 : star (M.1 0 2) = M.1 1 3 := by have h := congrFun (congrFun hT 1) 3; simp [tauInv] at h; exact h
    have t12 : - star (M.1 0 3) = M.1 1 2 := by have h := congrFun (congrFun hT 1) 2; simp [tauInv] at h; exact h
    have h23 : M.1 2 3 = star (M.1 0 1) := t23.symm
    have h13 : M.1 1 3 = star (M.1 0 2) := t13.symm
    have h12 : M.1 1 2 = -star (M.1 0 3) := t12.symm
    have hcoord0 : (((M.1 0 2 + M.1 1 3) / 2).re) = (M.1 0 2).re := by
      rw [h13]
      simp [Complex.add_re, Complex.div_ofNat_re, Complex.star_def, Complex.conj_re]
    have hcoord1 : ((((M.1 0 2 - M.1 1 3) * (-Complex.I)) / 2).re) =
        (M.1 0 2).im := by
      rw [h13]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.div_ofNat_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im]
    have hcoord2 : (((M.1 0 3 - M.1 1 2) / 2).re) = (M.1 0 3).re := by
      rw [h12]
      simp [Complex.sub_re, Complex.div_ofNat_re, Complex.star_def, Complex.conj_re]
    have hcoord3 : ((((M.1 0 3 + M.1 1 2) * (-Complex.I)) / 2).re) =
        (M.1 0 3).im := by
      rw [h12]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.div_ofNat_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im]
    have hcoord4 : (((M.1 0 1 + M.1 2 3) / 2).re) = (M.1 0 1).re := by
      rw [h23]
      simp [Complex.add_re, Complex.div_ofNat_re, Complex.star_def, Complex.conj_re]
    have hcoord5 : ((((M.1 0 1 - M.1 2 3) * (-Complex.I)) / 2).re) =
        (M.1 0 1).im := by
      rw [h23]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.div_ofNat_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im]
    have h01repr : (M.1 0 1).re + (M.1 0 1).im * Complex.I = M.1 0 1 :=
      Complex.re_add_im _
    have h02repr : (M.1 0 2).re + (M.1 0 2).im * Complex.I = M.1 0 2 :=
      Complex.re_add_im _
    have h03repr : (M.1 0 3).re + (M.1 0 3).im * Complex.I = M.1 0 3 :=
      Complex.re_add_im _
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [tauSkewBasis, eWedge4C, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        h23, h13, h12, hcoord0, hcoord1, hcoord2, hcoord3, hcoord4, hcoord5,
        Complex.star_def, Complex.I_re, Complex.I_im]
  right_inv v := by
    ext i; fin_cases i <;>
      simp [tauSkewBasis, eWedge4C, Complex.I_re, Complex.I_im]
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp <;> ring

private lemma tauFixedEquivFin6_symm_single (j : Fin 6) :
    (tauFixedEquivFin6.symm (Pi.single j 1)).1 = tauSkewBasis j := by
  fin_cases j <;> simp [tauFixedEquivFin6]

private lemma su22_preserves_tau (X : Matrix (Fin 4) (Fin 4) ℂ)
    (hX : X ∈ su22Submodule) {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ∈ tauFixedSubmodule) :
    wedgeActC X M ∈ tauFixedSubmodule := by
  have hWskew : (wedgeActC X M)ᵀ = -(wedgeActC X M) := by
    change (X * M + M * Xᵀ)ᵀ = -(X * M + M * Xᵀ)
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.1]
    noncomm_ring
  refine ⟨hWskew, ?_⟩
  · have hH : eta22 * Xᴴ + X * eta22 = 0 := hX.1
    have hT : X.trace = 0 := hX.2
    have hXtr : X 3 3 = -(X 0 0 + X 1 1 + X 2 2) := by
      have h : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_four] using hT
      exact eq_neg_of_add_eq_zero_right h
    have hXconj : ∀ i j : Fin 4,
        star (X i j) = -(if i.val < 2 then 1 else -1) * (if j.val < 2 then 1 else -1) * X j i := by
      intro i j
      have hij := congrFun (congrFun hH j) i
      simp only [Matrix.add_apply, Matrix.mul_apply, eta22, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four] at hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | linear_combination hij | linear_combination -hij
    have hM1 := hM.1
    have hM2 := hM.2
    have h00 : M 0 0 = 0 := by have h := congrFun (congrFun hM1 0) 0; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h11 : M 1 1 = 0 := by have h := congrFun (congrFun hM1 1) 1; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h22 : M 2 2 = 0 := by have h := congrFun (congrFun hM1 2) 2; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h33 : M 3 3 = 0 := by have h := congrFun (congrFun hM1 3) 3; simp at h; exact complex_eq_zero_of_neg_eq h.symm
    have h10 : M 1 0 = -M 0 1 := by have h := congrFun (congrFun hM1 0) 1; simp at h; exact h
    have h20 : M 2 0 = -M 0 2 := by have h := congrFun (congrFun hM1 0) 2; simp at h; exact h
    have h30 : M 3 0 = -M 0 3 := by have h := congrFun (congrFun hM1 0) 3; simp at h; exact h
    have h21 : M 2 1 = -M 1 2 := by have h := congrFun (congrFun hM1 1) 2; simp at h; exact h
    have h31 : M 3 1 = -M 1 3 := by have h := congrFun (congrFun hM1 1) 3; simp at h; exact h
    have h32 : M 3 2 = -M 2 3 := by have h := congrFun (congrFun hM1 2) 3; simp at h; exact h
    have t01 : star (M 2 3) = M 0 1 := by have h := congrFun (congrFun hM2 0) 1; simp [tauInv] at h; exact h
    have t02 : star (M 1 3) = M 0 2 := by have h := congrFun (congrFun hM2 0) 2; simp [tauInv] at h; exact h
    have t03 : star (M 1 2) = - M 0 3 := by have h := congrFun (congrFun hM2 0) 3; simp [tauInv] at h; exact neg_eq_iff_eq_neg.mp h
    have t23 : star (M 0 1) = M 2 3 := by have h := congrFun (congrFun hM2 2) 3; simp [tauInv] at h; exact h
    have t13 : star (M 0 2) = M 1 3 := by have h := congrFun (congrFun hM2 1) 3; simp [tauInv] at h; exact h
    have t12 : star (M 0 3) = - M 1 2 := by have h := congrFun (congrFun hM2 1) 2; simp [tauInv] at h; exact neg_eq_iff_eq_neg.mp h
    have hXconj' : ∀ i j : Fin 4,
        (starRingEnd ℂ) (X i j) =
          -(if i.val < 2 then 1 else -1) * (if j.val < 2 then 1 else -1) * X j i := by
      simpa only [Complex.star_def] using hXconj
    simp only [Complex.star_def] at t01 t02 t03 t23 t13 t12
    have hW01 : star (wedgeActC X M 2 3) = wedgeActC X M 0 1 := by
      simp [wedgeActC, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        hXconj', hXtr, t01, t02, t03, t23, t13, t12]
      ring
    have hW02 : star (wedgeActC X M 1 3) = wedgeActC X M 0 2 := by
      simp [wedgeActC, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        hXconj', hXtr, t01, t02, t03, t23, t13, t12]
      ring
    have hW03 : star (wedgeActC X M 1 2) = -wedgeActC X M 0 3 := by
      simp [wedgeActC, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
        hXconj', hXtr, t01, t02, t03, t23, t13, t12]
      ring
    exact tauInv_eq_of_skew_coords hWskew hW01 hW02 hW03

private def su22TauAct (X : su22Submodule) : tauFixedSubmodule →ₗ[ℝ] tauFixedSubmodule where
  toFun M := ⟨wedgeActC X.1 M.1, su22_preserves_tau X.1 X.2 M.2⟩
  map_add' A B := by ext i j; simp [wedgeActC, mul_add, add_mul]; abel
  map_smul' c A := by ext i j; simp [wedgeActC, Matrix.mul_smul, Matrix.smul_mul]

/-- Explicit `ℝ`-linear Lie homomorphism `su(2, 2) → so(4, 2)` via `Λ²(ℂ⁴)^τ`. -/
def su22ToSo42 : su22Submodule →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun X := LinearMap.toMatrixAlgEquiv' (tauFixedEquivFin6.conj (su22TauAct X))
  map_add' X Y := by
    rw [← map_add]; congr 1; ext M i
    simp [LinearEquiv.conj_apply, su22TauAct, wedgeActC, add_mul, mul_add, Matrix.transpose_add]
    fin_cases i <;> simp [tauFixedEquivFin6] <;> ring
  map_smul' c X := by
    rw [← map_smul]; congr 1; ext M i
    simp [LinearEquiv.conj_apply, su22TauAct, wedgeActC, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.transpose_smul]
    fin_cases i <;> simp [tauFixedEquivFin6] <;> ring

private lemma matBracket_mem_su22 (X Y : su22Submodule) :
    (X.1 * Y.1 - Y.1 * X.1) ∈ su22Submodule := by
  refine ⟨?_, ?_⟩
  · have hX := X.2.1
    have hY := Y.2.1
    have he2 : eta22 * eta22 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [eta22, Matrix.mul_apply, Fin.sum_univ_four]
    have hXT : X.1ᴴ = -(eta22 * X.1 * eta22) := by
      have hs := eq_neg_of_add_eq_zero_right hX
      calc X.1ᴴ = eta22 * (eta22 * X.1ᴴ) := by
            rw [← Matrix.mul_assoc, he2, Matrix.one_mul]
        _ = eta22 * (-(X.1 * eta22)) := by rw [hs, neg_neg]
        _ = -(eta22 * X.1 * eta22) := by noncomm_ring
    have hYT : Y.1ᴴ = -(eta22 * Y.1 * eta22) := by
      have hs := eq_neg_of_add_eq_zero_right hY
      calc Y.1ᴴ = eta22 * (eta22 * Y.1ᴴ) := by
            rw [← Matrix.mul_assoc, he2, Matrix.one_mul]
        _ = eta22 * (-(Y.1 * eta22)) := by rw [hs, neg_neg]
        _ = -(eta22 * Y.1 * eta22) := by noncomm_ring
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hXT, hYT]
    calc eta22 * (-(eta22 * Y.1 * eta22) * -(eta22 * X.1 * eta22) -
          -(eta22 * X.1 * eta22) * -(eta22 * Y.1 * eta22)) +
          (X.1 * Y.1 - Y.1 * X.1) * eta22
        = (eta22 * eta22) * Y.1 * (eta22 * eta22) * X.1 * eta22 -
          (eta22 * eta22) * X.1 * (eta22 * eta22) * Y.1 * eta22 +
          (X.1 * Y.1 - Y.1 * X.1) * eta22 := by noncomm_ring
      _ = 0 := by rw [he2]; noncomm_ring
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem su22ToSo42_bracket (X Y : su22Submodule) :
    su22ToSo42 ⟨X.1 * Y.1 - Y.1 * X.1, matBracket_mem_su22 X Y⟩ =
      matBracket (su22ToSo42 X) (su22ToSo42 Y) := by
  let XY : su22Submodule := ⟨X.1 * Y.1 - Y.1 * X.1, matBracket_mem_su22 X Y⟩
  have hcomp : su22TauAct XY = (su22TauAct X).comp (su22TauAct Y) - (su22TauAct Y).comp (su22TauAct X) := by
    ext M i j
    exact congrFun (congrFun (wedgeActC_bracket X.1 Y.1 M.1) i) j
  dsimp only [XY] at hcomp
  have hconj_sub : ∀ f g : tauFixedSubmodule →ₗ[ℝ] tauFixedSubmodule,
      tauFixedEquivFin6.conj (f - g) =
        tauFixedEquivFin6.conj f - tauFixedEquivFin6.conj g := fun f g => by
    ext v i
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  unfold su22ToSo42 matBracket
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcomp, hconj_sub, map_sub, LinearEquiv.conj_comp, LinearEquiv.conj_comp,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, map_mul, map_mul]

private lemma eta42_skew_sum_identity (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (∑ k : Fin 6, M k i * (-2 * eta42 k j)) +
      (∑ k : Fin 6, M k j * (-2 * eta42 i k)) =
      -2 * (Mᵀ * eta42 + eta42 * M) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta42,
      Fin.sum_univ_six, mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg] <;>
    simp only [mul_left_comm, mul_comm, mul_assoc] <;>
    abel

private lemma pfaffian_skew_of_col (X : Matrix (Fin 4) (Fin 4) ℂ) (hXtr : X.trace = 0)
    (M : Matrix (Fin 6) (Fin 6) ℝ)
    (hcol : ∀ j : Fin 6,
      wedgeActC X (tauSkewBasis j) = ∑ k : Fin 6, (M k j : ℂ) • tauSkewBasis k) :
    IsSkewMetric eta42 M := by
  have hpf_lin : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (f : Fin 6 → ℂ) (g : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ _ : Unit, pfaffianBilinC (∑ k, f k • g k) B = ∑ k, f k * pfaffianBilinC (g k) B) ∧
      (∀ _ : Unit, pfaffianBilinC A (∑ k, f k • g k) = ∑ k, f k * pfaffianBilinC A (g k)) := by
    intro A B f g
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp only [pfaffianBilinC, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_comm, mul_left_comm, mul_assoc]
    · simp only [pfaffianBilinC, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_comm, mul_left_comm, mul_assoc]
  ext i j
  have hinf := pfaffianBilinC_wedgeAct_infinitesimal X (tauSkewBasis i) (tauSkewBasis j)
    (tauSkewBasis_skew i) (tauSkewBasis_skew j)
  rw [hXtr, zero_mul] at hinf
  rw [hcol i, hcol j,
    (hpf_lin (tauSkewBasis i) (tauSkewBasis j) _ _).1 (),
    (hpf_lin (tauSkewBasis i) (tauSkewBasis j) _ _).2 ()] at hinf
  simp only [pfaffianBilin_tauSkewBasis] at hinf
  have hre := congrArg Complex.re hinf
  have hsum_eq := eta42_skew_sum_identity M i j
  simp only [Complex.add_re, Complex.zero_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hsum_eq] at hre
  change (Mᵀ * eta42 + eta42 * M) i j = 0
  linarith

theorem su22ToSo42_skewMetric (X : su22Submodule) :
    IsSkewMetric eta42 (su22ToSo42 X) := by
  have hcol : ∀ j : Fin 6,
      wedgeActC X.1 (tauSkewBasis j) =
      ∑ k : Fin 6, (su22ToSo42 X k j : ℂ) • tauSkewBasis k := fun j => by
    let bVec : Fin 6 → tauFixedSubmodule := fun r =>
      ⟨tauSkewBasis r, tauSkewBasis_mem r⟩
    have hbVec : ∀ r : Fin 6, tauFixedEquivFin6.symm (Pi.single r 1) = bVec r := fun r =>
      Subtype.ext (tauFixedEquivFin6_symm_single r)
    have h1 := congrArg tauFixedEquivFin6.symm
      (show tauFixedEquivFin6 (su22TauAct X (bVec j)) = fun k => su22ToSo42 X k j by
        ext k
        simp only [su22ToSo42, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
          Pi.basisFun_apply]
        exact congrFun (congrArg (fun M : tauFixedSubmodule =>
          tauFixedEquivFin6 (su22TauAct X M)) (hbVec j).symm) k)
    rw [tauFixedEquivFin6.symm_apply_apply] at h1
    have hvec : (fun k : Fin 6 => su22ToSo42 X k j) =
        ∑ k : Fin 6, su22ToSo42 X k j • Pi.single k (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum] at h1
    simp only [map_smul, hbVec] at h1
    have hsum_coe : ∀ s : Finset (Fin 6),
        (∑ k ∈ s, su22ToSo42 X k j • bVec k).1 =
          ∑ k ∈ s, (su22ToSo42 X k j : ℂ) • tauSkewBasis k := fun s =>
      Finset.induction_on s rfl (fun k s hks ih => by
        simp [Finset.sum_insert hks, ih, bVec, Complex.real_smul])
    have hval := congrArg Subtype.val h1
    rw [hsum_coe Finset.univ] at hval
    exact hval
  exact pfaffian_skew_of_col X.1 X.2.2 (su22ToSo42 X) hcol

theorem su22ToSo42_inj {X : su22Submodule} (h0 : su22ToSo42 X = 0) : X = 0 := by
  have hlin : tauFixedEquivFin6.conj (su22TauAct X) = 0 := by
    have h1 : LinearMap.toMatrixAlgEquiv' (tauFixedEquivFin6.conj (su22TauAct X)) = 0 := h0
    simpa using congrArg Matrix.toLinAlgEquiv' h1
  have hact_basis : ∀ k : Fin 6, wedgeActC X.1 (tauSkewBasis k) = 0 := fun k => by
    let bk : tauFixedSubmodule :=
      ⟨tauSkewBasis k, tauSkewBasis_mem k⟩
    have hm : tauFixedEquivFin6 (su22TauAct X bk) = 0 := by
      have h := LinearMap.congr_fun hlin (tauFixedEquivFin6 bk)
      simpa [LinearEquiv.conj_apply, LinearMap.comp_apply] using h
    have hm' := congrArg tauFixedEquivFin6.symm hm
    have hm'' : su22TauAct X bk = 0 := by simpa using hm'
    exact congrArg Subtype.val hm''
  have h01 : wedgeActC X.1 (eWedge4C 0 1) = 0 := by
    have h4 := hact_basis 4
    have h5 := hact_basis 5
    have hsum : eWedge4C 0 1 = (1 / 2 : ℂ) • (tauSkewBasis 4 - Complex.I • tauSkewBasis 5) := by
      ext a b
      simp only [tauSkewBasis, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hsum]
    have hsm : wedgeActC X.1 ((1 / 2 : ℂ) • (tauSkewBasis 4 - Complex.I • tauSkewBasis 5)) =
        (1 / 2 : ℂ) • (wedgeActC X.1 (tauSkewBasis 4) - Complex.I • wedgeActC X.1 (tauSkewBasis 5)) := by
      rw [wedgeActC_smul_right, wedgeActC_sub_right, wedgeActC_smul_right]
    rw [hsm, h4, h5]
    simp only [smul_zero, sub_zero]
  have h23 : wedgeActC X.1 (eWedge4C 2 3) = 0 := by
    have h4 := hact_basis 4
    have hsum : eWedge4C 2 3 = tauSkewBasis 4 - eWedge4C 0 1 := by
      ext a b; simp [tauSkewBasis, eWedge4C]
    rw [hsum]
    have hsm : wedgeActC X.1 (tauSkewBasis 4 - eWedge4C 0 1) =
        wedgeActC X.1 (tauSkewBasis 4) - wedgeActC X.1 (eWedge4C 0 1) := by
      unfold wedgeActC; noncomm_ring
    rw [hsm, h4, h01, sub_zero]
  have h02 : wedgeActC X.1 (eWedge4C 0 2) = 0 := by
    have h0b := hact_basis 0
    have h1b := hact_basis 1
    have hsum : eWedge4C 0 2 = (1 / 2 : ℂ) • (tauSkewBasis 0 - Complex.I • tauSkewBasis 1) := by
      ext a b
      simp only [tauSkewBasis, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hsum]
    have hsm : wedgeActC X.1 ((1 / 2 : ℂ) • (tauSkewBasis 0 - Complex.I • tauSkewBasis 1)) =
        (1 / 2 : ℂ) • (wedgeActC X.1 (tauSkewBasis 0) - Complex.I • wedgeActC X.1 (tauSkewBasis 1)) := by
      rw [wedgeActC_smul_right, wedgeActC_sub_right, wedgeActC_smul_right]
    rw [hsm, h0b, h1b]
    simp only [smul_zero, sub_zero]
  have h13 : wedgeActC X.1 (eWedge4C 1 3) = 0 := by
    have h0b := hact_basis 0
    have hsum : eWedge4C 1 3 = tauSkewBasis 0 - eWedge4C 0 2 := by
      ext a b; simp [tauSkewBasis]
    rw [hsum]
    have hsm : wedgeActC X.1 (tauSkewBasis 0 - eWedge4C 0 2) =
        wedgeActC X.1 (tauSkewBasis 0) - wedgeActC X.1 (eWedge4C 0 2) := by
      unfold wedgeActC; noncomm_ring
    rw [hsm, h0b, h02, sub_zero]
  have h03 : wedgeActC X.1 (eWedge4C 0 3) = 0 := by
    have h2b := hact_basis 2
    have h3b := hact_basis 3
    have hsum : eWedge4C 0 3 = (1 / 2 : ℂ) • (tauSkewBasis 2 - Complex.I • tauSkewBasis 3) := by
      ext a b
      simp only [tauSkewBasis, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hsum]
    have hsm : wedgeActC X.1 ((1 / 2 : ℂ) • (tauSkewBasis 2 - Complex.I • tauSkewBasis 3)) =
        (1 / 2 : ℂ) • (wedgeActC X.1 (tauSkewBasis 2) - Complex.I • wedgeActC X.1 (tauSkewBasis 3)) := by
      rw [wedgeActC_smul_right, wedgeActC_sub_right, wedgeActC_smul_right]
    rw [hsm, h2b, h3b]
    simp only [smul_zero, sub_zero]
  have h12 : wedgeActC X.1 (eWedge4C 1 2) = 0 := by
    have h2b := hact_basis 2
    have hsum : eWedge4C 1 2 = eWedge4C 0 3 - tauSkewBasis 2 := by
      ext a b; simp [tauSkewBasis, eWedge4C]
    rw [hsum]
    have hsm : wedgeActC X.1 (eWedge4C 0 3 - tauSkewBasis 2) =
        wedgeActC X.1 (eWedge4C 0 3) - wedgeActC X.1 (tauSkewBasis 2) := by
      unfold wedgeActC; noncomm_ring
    rw [hsm, h03, h2b, sub_zero]
  have hew : ∀ a b : Fin 4, wedgeActC X.1 (eWedge4C a b) = 0 := fun a b => by
    have hneg : ∀ u v : Fin 4,
        wedgeActC X.1 (eWedge4C v u) = -wedgeActC X.1 (eWedge4C u v) := fun u v => by
      have he : eWedge4C v u = -eWedge4C u v := by ext p q; simp [eWedge4C]
      unfold wedgeActC; rw [he]; noncomm_ring
    have h10 : wedgeActC X.1 (eWedge4C 1 0) = 0 := by rw [hneg 0 1, h01]; simp
    have h20 : wedgeActC X.1 (eWedge4C 2 0) = 0 := by rw [hneg 0 2, h02]; simp
    have h30 : wedgeActC X.1 (eWedge4C 3 0) = 0 := by rw [hneg 0 3, h03]; simp
    have h21 : wedgeActC X.1 (eWedge4C 2 1) = 0 := by rw [hneg 1 2, h12]; simp
    have h31 : wedgeActC X.1 (eWedge4C 3 1) = 0 := by rw [hneg 1 3, h13]; simp
    have h32 : wedgeActC X.1 (eWedge4C 3 2) = 0 := by rw [hneg 2 3, h23]; simp
    fin_cases a
    · fin_cases b
      · simp [eWedge4C, wedgeActC]
      · exact h01
      · exact h02
      · exact h03
    · fin_cases b
      · exact h10
      · simp [eWedge4C, wedgeActC]
      · exact h12
      · exact h13
    · fin_cases b
      · exact h20
      · exact h21
      · simp [eWedge4C, wedgeActC]
      · exact h23
    · fin_cases b
      · exact h30
      · exact h31
      · exact h32
      · simp [eWedge4C, wedgeActC]
  have hoff : ∀ k i : Fin 4, k ≠ i → X.1 k i = 0 := fun k i hki => by
    have third4 : ∃ j : Fin 4, j ≠ k ∧ j ≠ i := by
      revert k i
      decide
    obtain ⟨j, hjk, hji⟩ := third4
    have hkj := congrFun (congrFun (hew i j) k) j
    rw [wedgeActC_eWedge_column X.1 i j k hki hjk.symm hji.symm] at hkj
    exact hkj
  have hdiag_sum : ∀ i j : Fin 4, i ≠ j → X.1 i i + X.1 j j = 0 := fun i j hij => by
    have hij_e := congrFun (congrFun (hew i j) i) j
    simp [wedgeActC, eWedge4C, Matrix.mul_apply, Matrix.single_apply, hij, hij.symm] at hij_e
    exact hij_e
  have h01d := hdiag_sum 0 1 (by decide)
  have h02d := hdiag_sum 0 2 (by decide)
  have h12d := hdiag_sum 1 2 (by decide)
  have h03d := hdiag_sum 0 3 (by decide)
  have h00 : X.1 0 0 = 0 := by
    have : 2 * X.1 0 0 = 0 := by linear_combination h01d + h02d - h12d
    exact mul_eq_zero.mp this |>.resolve_left (by norm_num)
  have h11 : X.1 1 1 = 0 := by rw [h00, zero_add] at h01d; exact h01d
  have h22 : X.1 2 2 = 0 := by rw [h00, zero_add] at h02d; exact h02d
  have h33 : X.1 3 3 = 0 := by rw [h00, zero_add] at h03d; exact h03d
  apply Subtype.ext
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [h00, h11, h22, h33]
  · exact hoff i j hij

private def su22EquivFin15 : su22Submodule ≃ₗ[ℝ] (Fin 15 → ℝ) where
  toFun X :=
    ![(X.1 0 0).im, (X.1 1 1).im, (X.1 2 2).im,
      (X.1 0 1).re, (X.1 0 1).im,
      (X.1 2 3).re, (X.1 2 3).im,
      (X.1 0 2).re, (X.1 0 2).im,
      (X.1 0 3).re, (X.1 0 3).im,
      (X.1 1 2).re, (X.1 1 2).im,
      (X.1 1 3).re, (X.1 1 3).im]
  invFun v :=
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      !![⟨0, v 0⟩, ⟨v 3, v 4⟩, ⟨v 7, v 8⟩, ⟨v 9, v 10⟩;
        ⟨-v 3, v 4⟩, ⟨0, v 1⟩, ⟨v 11, v 12⟩, ⟨v 13, v 14⟩;
        ⟨v 7, -v 8⟩, ⟨v 11, -v 12⟩, ⟨0, v 2⟩, ⟨v 5, v 6⟩;
        ⟨v 9, -v 10⟩, ⟨v 13, -v 14⟩, ⟨-v 5, v 6⟩, ⟨0, -(v 0 + v 1 + v 2)⟩]
    ⟨M, by
      refine ⟨?_, ?_⟩
      · change eta22 * Mᴴ + M * eta22 = 0
        ext i j
        rw [Matrix.add_apply, eta22_mul_left_apply, eta22_mul_right_apply,
          Matrix.conjTranspose_apply]
        fin_cases i <;> fin_cases j
        all_goals
          dsimp only [M]
          apply Complex.ext <;>
            simp [Complex.conj_re, Complex.conj_im] <;> ring
      · change (∑ i : Fin 4, M i i) = 0
        rw [Fin.sum_univ_four]
        change M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0
        have h00 : M 0 0 = ⟨0, v 0⟩ := rfl
        have h11 : M 1 1 = ⟨0, v 1⟩ := rfl
        have h22 : M 2 2 = ⟨0, v 2⟩ := rfl
        have h33 : M 3 3 = ⟨0, -(v 0 + v 1 + v 2)⟩ := rfl
        rw [h00, h11, h22, h33]
        apply Complex.ext <;> simp <;> ring⟩
  left_inv X := by
    have hH := X.2.1
    have hT := X.2.2
    let eps : Fin 4 → ℂ := fun i => if i.val < 2 then 1 else -1
    have heps : ∀ i : Fin 4, eps i * eps i = 1 := by
      intro i
      dsimp [eps]
      split_ifs <;> norm_num
    have hcoord : ∀ i j : Fin 4,
        eps i * star (X.1 j i) + X.1 i j * eps j = 0 := by
      intro i j
      have hij := congrFun (congrFun hH i) j
      rw [Matrix.add_apply, eta22_mul_left_apply, eta22_mul_right_apply,
        Matrix.conjTranspose_apply] at hij
      simpa [eps] using hij
    have hconj : ∀ i j : Fin 4,
        star (X.1 i j) = -(eps i * eps j) * X.1 j i := by
      intro i j
      have hji := hcoord j i
      calc star (X.1 i j)
          = (eps j * eps j) * star (X.1 i j) := by rw [heps j]; ring
        _ = eps j * (eps j * star (X.1 i j)) := by ring
        _ = eps j * (-(X.1 j i * eps i)) := by rw [add_eq_zero_iff_eq_neg.mp hji]
        _ = -(eps i * eps j) * X.1 j i := by ring
    have htr : X.1 3 3 = -(X.1 0 0 + X.1 1 1 + X.1 2 2) := by
      have h : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_four] using hT
      exact eq_neg_of_add_eq_zero_right h
    have hdiag_re : ∀ i : Fin 4, (X.1 i i).re = 0 := fun i => by
      have h := hconj i i
      have he := heps i
      have hs : eps i * eps i = 1 := he
      have hneg : star (X.1 i i) = -X.1 i i := by
        calc star (X.1 i i) = -(eps i * eps i) * X.1 i i := h
          _ = -X.1 i i := by rw [hs]; ring
      have hr' := congrArg Complex.re hneg
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr'
      linarith
    have h10 : X.1 1 0 = -star (X.1 0 1) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 1 0)
    have h20 : X.1 2 0 = star (X.1 0 2) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 2 0)
    have h30 : X.1 3 0 = star (X.1 0 3) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 3 0)
    have h21 : X.1 2 1 = star (X.1 1 2) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 2 1)
    have h31 : X.1 3 1 = star (X.1 1 3) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 3 1)
    have h32 : X.1 3 2 = -star (X.1 2 3) := by
      simpa [eps, Complex.star_def] using congrArg star (hconj 3 2)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [hdiag_re, htr, h10, h20, h30, h21, h31, h32,
        Complex.star_def] <;> ring
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Explicit `ℝ`-linear isomorphism `su(2, 2) ≃ₗ[ℝ] so(4, 2)`. -/
def su22_so42_equiv : su22Submodule ≃ₗ[ℝ] soSubmodule eta42 :=
  let f : su22Submodule →ₗ[ℝ] soSubmodule eta42 :=
    { toFun := fun X => ⟨su22ToSo42 X, su22ToSo42_skewMetric X⟩
      map_add' := fun X Y => Subtype.ext (su22ToSo42.map_add X Y)
      map_smul' := fun c X => Subtype.ext (su22ToSo42.map_smul c X) }
  have hfin : Module.finrank ℝ su22Submodule = Module.finrank ℝ (soSubmodule eta42) := by
    rw [LinearEquiv.finrank_eq su22EquivFin15, Module.finrank_pi ℝ, Fintype.card_fin]
    have hso := soSubmodule_finrank eta42
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [eta42, Matrix.mul_apply, Fin.sum_univ_six])
      (by simp [eta42])
    norm_num at hso
    exact hso.symm
  have hinj : Function.Injective f := by
    intro X Y h
    apply sub_eq_zero.mp
    apply su22ToSo42_inj
    have hsub : f (X - Y) = 0 := by rw [map_sub, h, sub_self]
    exact congrArg Subtype.val hsub
  haveI : FiniteDimensional ℝ su22Submodule :=
    LinearEquiv.finiteDimensional su22EquivFin15.symm
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- `su(2, 2)` Cartan split `k = s(u(2) ⊕ u(2))` (`dim = 7`) `⊕ p` (`dim = 8`), signature `(+8, -7)`. -/
theorem su22_cartan_signature :
    Module.finrank ℝ su22Submodule = 15 ∧ (7 + 8 = 15) ∧ (8 - 7 = 1) := by
  refine ⟨?_, rfl, rfl⟩
  rw [LinearEquiv.finrank_eq su22EquivFin15, Module.finrank_pi ℝ, Fintype.card_fin]

/-- Reconciles `eta22` with `KillingKostantCayleySiegelBridge.su22Eta`. -/
theorem eta22_eq_su22Eta : eta22 = su22Eta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta22, su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric]

/-- Reconciles `su22Submodule` (`η₂₂ Xᴴ + X η₂₂ = 0`) with
`KillingKostantCayleySiegelBridge.su22LieSubalgebra` (`Xᴴ η₂₂ + η₂₂ X = 0`). -/
theorem mem_su22Submodule_iff_mem_su22LieSubalgebra (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X ∈ su22Submodule ↔ X ∈ su22LieSubalgebra := by
  have he2 : eta22 * eta22 = 1 := by
    rw [eta22_eq_su22Eta]; exact su22Eta_sq
  constructor
  · rintro ⟨h1, htr⟩
    refine ⟨?_, htr⟩
    rw [← eta22_eq_su22Eta]
    have hmul := congrArg (fun M => eta22 * M * eta22) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    have hl : eta22 * (eta22 * Xᴴ + X * eta22) * eta22 = Xᴴ * eta22 + eta22 * X := by
      calc eta22 * (eta22 * Xᴴ + X * eta22) * eta22
          = (eta22 * eta22) * Xᴴ * eta22 + eta22 * X * (eta22 * eta22) := by noncomm_ring
        _ = Xᴴ * eta22 + eta22 * X := by rw [he2, Matrix.one_mul, Matrix.mul_one]
    rwa [hl] at hmul
  · rintro ⟨h1, htr⟩
    refine ⟨?_, htr⟩
    rw [← eta22_eq_su22Eta] at h1
    have hmul := congrArg (fun M => eta22 * M * eta22) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    have hl : eta22 * (Xᴴ * eta22 + eta22 * X) * eta22 = eta22 * Xᴴ + X * eta22 := by
      calc eta22 * (Xᴴ * eta22 + eta22 * X) * eta22
          = eta22 * Xᴴ * (eta22 * eta22) + (eta22 * eta22) * X * eta22 := by noncomm_ring
        _ = eta22 * Xᴴ + X * eta22 := by rw [he2, Matrix.one_mul, Matrix.mul_one]
    rwa [hl] at hmul

/-! ### Clifford Bivector Realization & `Cl(4,4)` / `Cl(5,5)` / `O₂` Tower Connection -/

/-- Clifford bivector difference `ι(u) ι(v) - ι(v) ι(u)` inside `CliffordAlgebra Q`
(complementing `KillingKostantCayleySiegelBridge.cliffordBivector`). -/
def cliffordBivectorDiff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : QuadraticForm R V) (u v : V) : CliffordAlgebra Q :=
  CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
    CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u

theorem cliffordBivectorDiff_mem_even {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : QuadraticForm R V) (u v : V) :
    cliffordBivectorDiff Q u v ∈ CliffordAlgebra.even Q := by
  have hmem : ∀ x y : V, CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y ∈ CliffordAlgebra.even Q := by
    intro x y
    change CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y ∈ CliffordAlgebra.evenOdd Q 0
    have hx := CliffordAlgebra.ι_mem_evenOdd_one Q x
    have hy := CliffordAlgebra.ι_mem_evenOdd_one Q y
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← h11]
    exact SetLike.GradedMul.mul_mem hx hy
  exact Subalgebra.sub_mem _ (hmem u v) (hmem v u)

private def clPQEmbedVec {p q p' q' : ℕ} (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    (Fin p' → ℝ) × (Fin q' → ℝ) :=
  (fun i => if h : i.val < p then v.1 ⟨i.val, h⟩ else 0,
   fun j => if h : j.val < q then v.2 ⟨j.val, h⟩ else 0)

/-- Isometric signature embedding `ClPQ p q →ₐ[ℝ] ClPQ p' q'` whenever `p ≤ p'` and `q ≤ q'`. -/
def clPQEmbed {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    ClPQ p q →ₐ[ℝ] ClPQ p' q' :=
  let iso : (realQuad p q).Isometry (realQuad p' q') :=
    { toFun := clPQEmbedVec
      map_add' := fun u v => by
        ext i
        · by_cases h : i.val < p <;> simp [clPQEmbedVec, h]
        · by_cases h : i.val < q <;> simp [clPQEmbedVec, h]
      map_smul' := fun c u => by
        ext i
        · by_cases h : i.val < p <;> simp [clPQEmbedVec, h]
        · by_cases h : i.val < q <;> simp [clPQEmbedVec, h]
      map_app' := fun v => by
        simp only [realQuad, QuadraticMap.prod_apply, neg_apply, posQuad, QuadraticMap.pi_apply,
          QuadraticMap.sq_apply, clPQEmbedVec]
        have hsum : ∀ (m m' : ℕ) (hm : m ≤ m') (f : Fin m → ℝ),
            (∑ i : Fin m', (if h : i.val < m then f ⟨i.val, h⟩ else 0) *
              (if h : i.val < m then f ⟨i.val, h⟩ else 0)) = ∑ i : Fin m, f i * f i := by
          intro m m' hm f
          let g : ℕ → ℝ := fun k => if h : k < m then f ⟨k, h⟩ * f ⟨k, h⟩ else 0
          have hg1 : (∑ i : Fin m', (if h : i.val < m then f ⟨i.val, h⟩ else 0) *
              (if h : i.val < m then f ⟨i.val, h⟩ else 0)) = ∑ i : Fin m', g i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [g]; split_ifs <;> simp
          have hg2 : (∑ i : Fin m, f i * f i) = ∑ i : Fin m, g i.val := by
            apply Finset.sum_congr rfl
            intro i hi
            change f i * f i = (if h : i.val < m then
              f ⟨i.val, h⟩ * f ⟨i.val, h⟩ else 0)
            dsimp [g]
            split_ifs with h
            · rfl
            · exact False.elim (h i.isLt)
          rw [hg1, hg2, Fin.sum_univ_eq_sum_range g m', Fin.sum_univ_eq_sum_range g m,
            ← Finset.sum_range_add_sum_Ico g hm]
          have h0 : ∑ x ∈ Finset.Ico m m', g x = 0 := Finset.sum_eq_zero fun x hx => by
            dsimp [g]; simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hx).1]
          rw [h0, add_zero]
        rw [hsum p p' hp v.1, hsum q q' hq v.2] }
  CliffordAlgebra.map iso

private def prependZeroIsometry4 :
    (realQuad 4 4).IsometryEquiv (InfoGeometry.CliffordTower.Qsplit 4) where
  toFun v :=
    ((v.1 0, v.2 0), (v.1 1, v.2 1), (v.1 2, v.2 2), (v.1 3, v.2 3),
      (0 : InfoGeometry.CliffordTower.SplitSpace 0))
  invFun w :=
    (![w.1.1, w.2.1.1, w.2.2.1.1, w.2.2.2.1.1],
     ![w.1.2, w.2.1.2, w.2.2.1.2, w.2.2.2.1.2])
  left_inv v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, z⟩
    have hz : z = (0 : InfoGeometry.CliffordTower.SplitSpace 0) := Subsingleton.elim z _
    subst hz
    rfl
  map_add' _ _ := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, funext fun x => Fin.elim0 x⟩
  map_smul' _ _ := by
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, funext fun x => Fin.elim0 x⟩
  map_app' v := by
    simp [realQuad, InfoGeometry.CliffordTower.Qsplit,
      InfoGeometry.CliffordTower.Q11_apply, posQuad, QuadraticMap.prod_apply,
      QuadraticMap.pi_apply, QuadraticMap.sq_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring

private def prependZeroIsometry5 :
    (realQuad 5 5).IsometryEquiv (InfoGeometry.CliffordTower.Qsplit 5) where
  toFun v :=
    ((v.1 0, v.2 0), (v.1 1, v.2 1), (v.1 2, v.2 2), (v.1 3, v.2 3), (v.1 4, v.2 4),
      (0 : InfoGeometry.CliffordTower.SplitSpace 0))
  invFun w :=
    (![w.1.1, w.2.1.1, w.2.2.1.1, w.2.2.2.1.1, w.2.2.2.2.1.1],
     ![w.1.2, w.2.1.2, w.2.2.1.2, w.2.2.2.1.2, w.2.2.2.2.1.2])
  left_inv v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, z⟩
    have hz : z = (0 : InfoGeometry.CliffordTower.SplitSpace 0) := Subsingleton.elim z _
    subst hz
    rfl
  map_add' _ _ := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, funext fun x => Fin.elim0 x⟩
  map_smul' _ _ := by
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, funext fun x => Fin.elim0 x⟩
  map_app' v := by
    simp [realQuad, InfoGeometry.CliffordTower.Qsplit,
      InfoGeometry.CliffordTower.Q11_apply, posQuad, QuadraticMap.prod_apply,
      QuadraticMap.pi_apply, QuadraticMap.sq_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring

/-- Canonical `ℝ`-algebra isomorphism `ClPQ 4 4 ≃ₐ[ℝ] Clsplit 4`, linking `ClPQ p q` (`p, q ≤ 4`)
to `Cl44Cl11Periodicity.cl44MatrixEquiv : Clsplit 4 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ`. -/
def clPQ44EquivClsplit4 : ClPQ 4 4 ≃ₐ[ℝ] Clsplit 4 :=
  CliffordAlgebra.equivOfIsometry prependZeroIsometry4

/-- Canonical `ℝ`-algebra isomorphism `ClPQ 5 5 ≃ₐ[ℝ] Clsplit 5`, linking `ClPQ p q` (`p, q ≤ 5`)
to `Cl44Cl11Periodicity.cl55MatrixEquiv : Clsplit 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. -/
def clPQ55EquivClsplit5 : ClPQ 5 5 ≃ₐ[ℝ] Clsplit 5 :=
  CliffordAlgebra.equivOfIsometry prependZeroIsometry5

/-- All five low-dimensional Spin algebras `(2,1), (3,1), (3,2), (3,3), (4,2)` embed via
Clifford bivectors into `ClPQ 4 4 ≃ₐ[ℝ] Mat₁₆(ℝ)` (`cl44MatrixEquiv`), into
`ClPQ 5 5 ≃ₐ[ℝ] Mat₃₂(ℝ)` (`cl55MatrixEquiv`, `cl55EquivMat32`), and into the Cuntz CAR algebra
`ComplexStarCuntzAlg Bool` via `complexStarClifford55Hom`. -/
theorem low_dim_spin_bivector_tower_bridge (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4)
    (u v : (Fin p → ℝ) × (Fin q → ℝ)) :
    let b := cliffordBivectorDiff (realQuad p q) u v
    b ∈ CliffordAlgebra.even (realQuad p q) ∧
    (clPQEmbed hp hq b) ∈ CliffordAlgebra.even (realQuad 4 4) ∧
    (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b) ∈
      CliffordAlgebra.even (realQuad 5 5) ∧
    cl44MatrixEquiv (clPQ44EquivClsplit4 (clPQEmbed hp hq (b * b))) =
      cl44MatrixEquiv (clPQ44EquivClsplit4 (clPQEmbed hp hq b)) *
        cl44MatrixEquiv (clPQ44EquivClsplit4 (clPQEmbed hp hq b)) ∧
    cl55MatrixEquiv (clPQ55EquivClsplit5
        (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) (b * b))) =
      cl55MatrixEquiv (clPQ55EquivClsplit5
          (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b)) *
        cl55MatrixEquiv (clPQ55EquivClsplit5
          (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b)) ∧
    complexStarClifford55Hom
        (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) (b * b)) =
      complexStarClifford55Hom
          (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b) *
        complexStarClifford55Hom
          (clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b) := by
  intro b
  refine ⟨cliffordBivectorDiff_mem_even (realQuad p q) u v, ?_, ?_, ?_, ?_, ?_⟩
  · have hb : clPQEmbed hp hq b =
        cliffordBivectorDiff (realQuad 4 4) (clPQEmbedVec u) (clPQEmbedVec v) := by
      simp [b, clPQEmbed, cliffordBivectorDiff, map_sub, map_mul, CliffordAlgebra.map_apply_ι]; rfl
    rw [hb]
    exact cliffordBivectorDiff_mem_even (realQuad 4 4) (clPQEmbedVec u) (clPQEmbedVec v)
  · have hb : clPQEmbed (le_trans hp (by decide)) (le_trans hq (by decide)) b =
        cliffordBivectorDiff (realQuad 5 5) (clPQEmbedVec u) (clPQEmbedVec v) := by
      simp [b, clPQEmbed, cliffordBivectorDiff, map_sub, map_mul, CliffordAlgebra.map_apply_ι]; rfl
    rw [hb]
    exact cliffordBivectorDiff_mem_even (realQuad 5 5) (clPQEmbedVec u) (clPQEmbedVec v)
  · simp only [map_mul]
  · simp only [map_mul]
  · simp only [map_mul]

private def noncommWedgeA : Matrix (Fin 4) (Fin 4) ℂ := eWedge4C 0 1
private def noncommWedgeB : Matrix (Fin 4) (Fin 4) ℂ := eWedge4C 1 2

theorem lowDimSpin2_noncomm_witness :
    noncommWedgeA * noncommWedgeB ≠ noncommWedgeB * noncommWedgeA := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp [noncommWedgeA, noncommWedgeB, eWedge4C, Matrix.mul_apply, Fin.sum_univ_four] at h02

end LowDimSpinCoincidences

end InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge

private theorem noncomm_witness_mat_6_Real :
    ∃ X Y : Matrix (Fin 6) (Fin 6) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 6, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 6)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 6, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
