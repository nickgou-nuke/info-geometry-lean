/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Nuclear.FiveGradedTransferSumRules
import InfoGeometry.Nuclear.TripotentTransferSelectionBridge
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Nuclear.DoubleBetaGamowTellerTripotentBridge

open scoped BigOperators Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Nuclear.FiveGradedTransferSumRules
open InfoGeometry.Nuclear.TripotentTransferSelectionBridge

/-!
# Double-Beta Decay (`2νββ` & `0νββ`) in `⁷⁶Ge → ⁷⁶As → ⁷⁶Se` via 5-Graded `TripotentFrame`

1. **5-Graded Charge-Exchange Chain (`gradeP1 * gradeP1 = gradeP2` & dual `gradeM1 * gradeM1 = gradeM2`)**:
   Sequential `⁷⁶Ge(0⁺ᵢ) → ⁷⁶As(1⁺ₘ) → ⁷⁶Se(0⁺_f)` resolvent composition, `[F.J, gradeP1] = gradeP1`,
   `[F.J, gradeP2] = 2 * gradeP2`, grade orthogonality, explicit eigenbasis resolvent sum,
   closure collapse via `gradeP1_mul_gradeP1_eq_gradeP2_closure`, and exact closure remainder.
2. **Genuine Projector-Derived Ikeda Sum Rule (`S_β⁻ - S_β⁺ = 3(N - Z)`)**:
   Derived from `IsospinLadder` spin-isospin projectors `P_n = τ_bp * τ_bm`, `P_p = τ_bm * τ_bp`
   without tautological hypotheses, plus Pauli-blocked orbital sum over `Finset` and
   instantiations for `⁷⁶Ge`, `⁷⁶As`, `⁷⁶Se`, `⁶⁴Ge`, and Q-value chain additivity.
3. **`2νββ` & `0νββ` NME Decomposition (`M_GT`, `M_F`, `M_T`) & Half-Life Relation**:
   Unified `O_0nu` / `totalNME`, `0νββ` rate factorization `invHalfLife0nu`, two-spin tensor
   `S₁₂` & singlet/triplet projectors on `Matrix (Fin 4) (Fin 4) ℝ` (bridged to
   `SpinIsospinExchange`), two-step isospin suppression `zero_fermi_2nu_of_isospin_symmetry`,
   and Majorana lepton-number selection.
4. **Constructive Matrix Witnesses & Non-Commutativity (`Fin 2`, `Fin 3`, `Fin 4`)**.
5. **Spectral `2νββ` NME (`twoNuNME`), Neutrino-Potential Split & Rank-2 Tensor `S₁₂`, and Closure-Energy Bounds**:
   Microscopic spectral sum `twoNuNME` vs. closure approximation `twoNuClosureApprox`,
   `zeroNuNME` & `neutrinoPotentialSplit` (`gradeP2` equivariance, `g_A`-quenching shift,
   norm bounds), abstract Clifford/Pauli `tensorS12` (tracelessness & singlet annihilation),
   and spectral-gap / two-sided closure-energy denominator bounds (`norm_twoNuNME_le_sum_div`,
   `norm_twoNuNME_sub_closure_le`, `twoNuNME_real_enclosure`, `norm_twoNuBB_tripotent_resolvent_le`).
-/

section DoubleBetaTripotentChaining

variable {A : Type*} [Ring A]

/--
**`2νββ` Sequential Gamow–Teller Resolvent Law (`⁷⁶Ge → ⁷⁶As(1⁺ₘ) → ⁷⁶Se`):**
Two consecutive `gradeP1` single-`β⁻` transitions mediated by the intermediate
`1⁺` Green's function `F.P0 * R_mid * F.P0` collapse identically to the `gradeP2`
double-beta operator `F.gradeP2 (GT2 * (F.P0 * R_mid * F.P0) * GT1)`.
-/
theorem twoNuBB_resolvent_eq_gradeP2_two (F : TripotentFrame A) (GT2 GT1 R_mid : A) :
    F.gradeP1 GT2 * (F.P0 * R_mid * F.P0) * F.gradeP1 GT1 =
      F.gradeP2 (GT2 * (F.P0 * R_mid * F.P0) * GT1) := by
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
  calc (F.Pp * GT2 * F.P0 + F.P0 * GT2 * F.Pm) * (F.P0 * R_mid * F.P0) *
          (F.Pp * GT1 * F.P0 + F.P0 * GT1 * F.Pm)
      = F.Pp * GT2 * (F.P0 * F.P0) * R_mid * (F.P0 * F.Pp) * GT1 * F.P0 +
        F.Pp * GT2 * (F.P0 * F.P0) * R_mid * (F.P0 * F.P0) * GT1 * F.Pm +
        F.P0 * GT2 * (F.Pm * F.P0) * R_mid * (F.P0 * F.Pp) * GT1 * F.P0 +
        F.P0 * GT2 * (F.Pm * F.P0) * R_mid * (F.P0 * F.P0) * GT1 * F.Pm := by noncomm_ring
    _ = F.Pp * (GT2 * (F.P0 * R_mid * F.P0) * GT1) * F.Pm := by
        rw [F.P0_idem, F.P0_Pp, F.Pm_P0]; noncomm_ring

/--
**`2νββ` Sequential Gamow–Teller Resolvent Law (`⁷⁶Ge → ⁷⁶As → ⁷⁶Se`):**
Two consecutive `gradeP1` single-`β⁻` transitions mediated by the intermediate
`1⁺` Green's function `F.P0 * R_mid * F.P0` collapse identically to the `gradeP2`
double-beta operator `F.gradeP2 (GT * (F.P0 * R_mid * F.P0) * GT)`.
-/
theorem twoNuBB_resolvent_eq_gradeP2 (F : TripotentFrame A) (GT R_mid : A) :
    F.gradeP1 GT * (F.P0 * R_mid * F.P0) * F.gradeP1 GT =
      F.gradeP2 (GT * (F.P0 * R_mid * F.P0) * GT) :=
  twoNuBB_resolvent_eq_gradeP2_two F GT GT R_mid

/-- **`0νββ` Closure Specialization (`R_mid = 1`, Two-Operator Form):**
In the closure approximation, sequential `gradeP1` transitions reduce directly
to `F.gradeP2 (GT2 * F.P0 * GT1)`. -/
theorem zeroNuBB_closure_eq_gradeP2_two (F : TripotentFrame A) (GT2 GT1 : A) :
    F.gradeP1 GT2 * F.P0 * F.gradeP1 GT1 = F.gradeP2 (GT2 * F.P0 * GT1) := by
  have h := twoNuBB_resolvent_eq_gradeP2_two F GT2 GT1 1
  simpa [mul_one, F.P0_idem, ← mul_assoc] using h

/-- **`0νββ` Closure Specialization (`R_mid = 1`):**
In the closure approximation, sequential `gradeP1` transitions reduce directly
to `F.gradeP2 (GT * F.P0 * GT)`. -/
theorem zeroNuBB_closure_eq_gradeP2 (F : TripotentFrame A) (GT : A) :
    F.gradeP1 GT * F.P0 * F.gradeP1 GT = F.gradeP2 (GT * F.P0 * GT) :=
  zeroNuBB_closure_eq_gradeP2_two F GT GT

/-- Uniform closure-energy specialization `R_mid = E_bar_inv • 1` over an `R`-algebra. -/
theorem zeroNuBB_uniform_closure_eq_gradeP2 {R : Type*} [CommRing R] [Algebra R A]
    (F : TripotentFrame A) (GT2 GT1 : A) (E_bar_inv : R) :
    F.gradeP1 GT2 * (F.P0 * (E_bar_inv • (1 : A)) * F.P0) * F.gradeP1 GT1 =
      E_bar_inv • F.gradeP2 (GT2 * F.P0 * GT1) := by
  rw [twoNuBB_resolvent_eq_gradeP2_two]
  unfold TripotentFrame.gradeP2
  rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, F.P0_idem]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- **`ΔZ = +1` / `ΔZ = +2` Charge-Grading Eigenvalues and Orthogonality:**
`[F.J, gradeP1 X] = gradeP1 X`, `[F.J, gradeP2 X] = 2 * gradeP2 X`, and `gradeP2`
annihilates `gradeP1` from both sides. -/
theorem gradeP2_orthogonality_and_adJ (F : TripotentFrame A) (X Y : A) :
    (F.J * F.gradeP1 X - F.gradeP1 X * F.J = F.gradeP1 X) ∧
    (F.J * F.gradeP2 X - F.gradeP2 X * F.J = 2 * F.gradeP2 X) ∧
    (F.gradeP2 X * F.gradeP1 Y = 0) ∧
    (F.gradeP1 X * F.gradeP2 Y = 0) :=
  ⟨(F.adJ_eigenvalues X).2.1,
   (F.adJ_eigenvalues X).1,
   (F.five_grade_multiplication_laws X Y).2.2.1,
   F.gradeP1_mul_gradeP2 X Y⟩

/-- **Dual Grade `-1 → -2` (`gradeM1 * gradeM1 = gradeM2`) Resolvent Composition:**
Opposite charge-changing (`β⁺/EC`) two-step transitions mediated by `P0 * R_mid * P0`
collapse to `F.gradeM2`. -/
theorem twoNuBB_dual_gradeM1_resolvent_eq_gradeM2 (F : TripotentFrame A) (GT2 GT1 R_mid : A) :
    F.gradeM1 GT2 * (F.P0 * R_mid * F.P0) * F.gradeM1 GT1 =
      F.gradeM2 (GT2 * (F.P0 * R_mid * F.P0) * GT1) := by
  unfold TripotentFrame.gradeM1 TripotentFrame.gradeM2
  calc (F.P0 * GT2 * F.Pp + F.Pm * GT2 * F.P0) * (F.P0 * R_mid * F.P0) *
          (F.P0 * GT1 * F.Pp + F.Pm * GT1 * F.P0)
      = F.P0 * GT2 * (F.Pp * F.P0) * R_mid * (F.P0 * F.P0) * GT1 * F.Pp +
        F.P0 * GT2 * (F.Pp * F.P0) * R_mid * (F.P0 * F.Pm) * GT1 * F.P0 +
        F.Pm * GT2 * (F.P0 * F.P0) * R_mid * (F.P0 * F.P0) * GT1 * F.Pp +
        F.Pm * GT2 * (F.P0 * F.P0) * R_mid * (F.P0 * F.Pm) * GT1 * F.P0 := by noncomm_ring
    _ = F.Pm * (GT2 * (F.P0 * R_mid * F.P0) * GT1) * F.Pp := by
        rw [F.Pp_P0, F.P0_Pm, F.P0_idem]; noncomm_ring

/-- Dual `R_mid = 1` closure specialization for `gradeM1 * gradeM1 = gradeM2`. -/
theorem zeroNuBB_dual_gradeM1_closure_eq_gradeM2 (F : TripotentFrame A) (GT2 GT1 : A) :
    F.gradeM1 GT2 * F.P0 * F.gradeM1 GT1 = F.gradeM2 (GT2 * F.P0 * GT1) := by
  have h := twoNuBB_dual_gradeM1_resolvent_eq_gradeM2 F GT2 GT1 1
  simpa [mul_one, F.P0_idem, ← mul_assoc] using h

/-- Corner-projection invariance for `gradeP2`: `Pp * gradeP2 X * Pm = gradeP2 X`. -/
theorem gradeP2_corner_invariance (F : TripotentFrame A) (X : A) :
    F.Pp * F.gradeP2 X * F.Pm = F.gradeP2 X := by
  unfold TripotentFrame.gradeP2
  calc F.Pp * (F.Pp * X * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = F.Pp * X * F.Pm := by rw [F.hpp, F.hmm]

/-- Corner-projection invariance for `gradeM2`: `Pm * gradeM2 X * Pp = gradeM2 X`. -/
theorem gradeM2_corner_invariance (F : TripotentFrame A) (X : A) :
    F.Pm * F.gradeM2 X * F.Pp = F.gradeM2 X := by
  unfold TripotentFrame.gradeM2
  calc F.Pm * (F.Pm * X * F.Pp) * F.Pp
      = (F.Pm * F.Pm) * X * (F.Pp * F.Pp) := by noncomm_ring
    _ = F.Pm * X * F.Pp := by rw [F.hmm, F.hpp]

/-- Equivalence characterizing pure `gradeM2` operators via `Pm/Pp` corner projection. -/
theorem gradeM2_eq_self_iff (F : TripotentFrame A) (M : A) :
    F.gradeM2 M = M ↔ F.Pm * M * F.Pp = M := by
  unfold TripotentFrame.gradeM2
  exact Iff.rfl

end DoubleBetaTripotentChaining

section MatrixResolventAndClosureRemainder

/-- Intermediate-state `2νββ` energy denominator weights `(E_m - E_i + Q_ββ / 2)⁻¹`. -/
noncomputable def twoNuEnergyWeight {m1 : ℕ} (E : Fin m1 → ℝ) (E_i Q_bb : ℝ) : Fin m1 → ℝ :=
  fun m => (E m - E_i + Q_bb / 2)⁻¹

/--
**Explicit `2νββ` Intermediate-State Matrix Resolvent Factorization:**
Associativity bridges the intermediate `⁷⁶As(1⁺ₘ)` eigenbasis product `(U2ᵀ * T2 * U1) * diag(w) * (U1ᵀ * T1)`
and the dressed resolvent `U2ᵀ * (T2 * (U1 * diag(w) * U1ᵀ) * T1)` for arbitrary weights `w`.
-/
theorem twoNuBB_matrix_resolvent_sum
    {m0 m1 m2 : ℕ}
    (U1 : Matrix (Fin m1) (Fin m1) ℝ)
    (U2 : Matrix (Fin m2) (Fin m2) ℝ)
    (T1 : Matrix (Fin m1) (Fin m0) ℝ)
    (T2 : Matrix (Fin m2) (Fin m1) ℝ)
    (w : Fin m1 → ℝ) :
    (U2ᵀ * T2 * U1) * Matrix.diagonal w * (U1ᵀ * T1) =
      U2ᵀ * (T2 * (U1 * Matrix.diagonal w * U1ᵀ) * T1) := by
  simp only [Matrix.mul_assoc]

/-- Entrywise expansion of a `diag(w)`-weighted intermediate sum over `m : Fin m1`. -/
theorem matrix_mul_diagonal_mul_apply
    {m0 m1 m2 : ℕ}
    (A : Matrix (Fin m2) (Fin m1) ℝ)
    (w : Fin m1 → ℝ)
    (B : Matrix (Fin m1) (Fin m0) ℝ)
    (f : Fin m2) (i : Fin m0) :
    (A * Matrix.diagonal w * B) f i = ∑ m : Fin m1, A f m * w m * B m i := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdiag : (∑ k : Fin m1, (if m = k then w m else 0) * B k i) = w m * B m i := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdiag, mul_assoc]

/--
**Exact `2νββ → 0νββ` Closure Collapse (`∑_m |1⁺ₘ⟩⟨1⁺ₘ| = U1 * U1ᵀ = 1`):**
When the energy denominator is replaced by the uniform closure scale `E_bar⁻¹`, completeness
`hU1 : U1 * U1ᵀ = 1` collapses the intermediate sum via `gradeP1_mul_gradeP1_eq_gradeP2_closure`.
-/
theorem twoNuBB_matrix_closure_collapse
    {m0 m1 m2 : ℕ}
    (U1 : Matrix (Fin m1) (Fin m1) ℝ) (hU1 : U1 * U1ᵀ = 1)
    (U2 : Matrix (Fin m2) (Fin m2) ℝ)
    (T1 : Matrix (Fin m1) (Fin m0) ℝ)
    (T2 : Matrix (Fin m2) (Fin m1) ℝ)
    (E_bar : ℝ) :
    (U2ᵀ * T2 * U1) * Matrix.diagonal (fun _ : Fin m1 => E_bar⁻¹) * (U1ᵀ * T1) =
      E_bar⁻¹ • (U2ᵀ * (T2 * T1)) := by
  have hdiag :
      Matrix.diagonal (fun _ : Fin m1 => E_bar⁻¹) = E_bar⁻¹ • (1 : Matrix (Fin m1) (Fin m1) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.smul_apply, h]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [InfoGeometry.Nuclear.FiveGradedTransferSumRules.gradeP1_mul_gradeP1_eq_gradeP2_closure U1 hU1 U2 T1 T2]

/--
**Exact `2νββ` Closure Remainder Identity:**
Splitting `ΔE m := E m - E_i + Q_bb / 2 = E_bar + δ m`, the difference between the exact
`2νββ` sum and the uniform closure approximation `∑ A m / E_bar` is `-∑ (δ m / (E_bar * (E_bar + δ m))) * A m`.
-/
theorem twoNuBB_closure_remainder {m1 : ℕ}
    (E : Fin m1 → ℝ) (E_i Q_bb E_bar : ℝ) (A : Fin m1 → ℝ)
    (hEbar : E_bar ≠ 0)
    (hΔE : ∀ m : Fin m1, (E m - E_i + Q_bb / 2) ≠ 0) :
    let δ : Fin m1 → ℝ := fun m => (E m - E_i + Q_bb / 2) - E_bar
    (∑ m : Fin m1, A m / (E_bar + δ m)) - (∑ m : Fin m1, A m) / E_bar =
      - ∑ m : Fin m1, (δ m / (E_bar * (E_bar + δ m))) * A m := by
  intro δ
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : E_bar + δ m ≠ 0 := by
    dsimp [δ]
    have hEq : E_bar + (E m - E_i + Q_bb / 2 - E_bar) = E m - E_i + Q_bb / 2 := by ring
    rw [hEq]
    exact hΔE m
  field_simp [hEbar, hm]
  ring

end MatrixResolventAndClosureRemainder

section IkedaSumRule

/--
Single-nucleon spin-isospin ladder algebra `(τ_bm, τ_bp = star τ_bm)`:
`τ_bm` mediates `β⁻` (`n → p`), `τ_bp` mediates `β⁺` (`p → n`), with nilpotency `τ_bm^2 = 0`
and completeness `P_n + P_p = 1` for `P_n := τ_bp * τ_bm` and `P_p := τ_bm * τ_bp`.
-/
structure IsospinLadder (A : Type*) [Ring A] [StarRing A] where
  τ_bm : A
  h_bm_sq : τ_bm * τ_bm = 0
  h_completeness : star τ_bm * τ_bm + τ_bm * star τ_bm = 1

namespace IsospinLadder

variable {A : Type*} [Ring A] [StarRing A] (L : IsospinLadder A)

def τ_bp : A := star L.τ_bm
def P_n  : A := L.τ_bp * L.τ_bm
def P_p  : A := L.τ_bm * L.τ_bp

lemma τ_bp_sq : L.τ_bp * L.τ_bp = 0 := by
  unfold τ_bp
  rw [← star_mul, L.h_bm_sq, star_zero]

lemma P_n_add_P_p : L.P_n + L.P_p = 1 :=
  L.h_completeness

lemma P_n_mul_P_p : L.P_n * L.P_p = 0 := by
  unfold P_n P_p
  calc (L.τ_bp * L.τ_bm) * (L.τ_bm * L.τ_bp)
      = L.τ_bp * (L.τ_bm * L.τ_bm) * L.τ_bp := by noncomm_ring
    _ = 0 := by rw [L.h_bm_sq]; noncomm_ring

lemma P_p_mul_P_n : L.P_p * L.P_n = 0 := by
  unfold P_n P_p
  calc (L.τ_bm * L.τ_bp) * (L.τ_bp * L.τ_bm)
      = L.τ_bm * (L.τ_bp * L.τ_bp) * L.τ_bm := by noncomm_ring
    _ = 0 := by rw [L.τ_bp_sq]; noncomm_ring

lemma P_n_idem : L.P_n * L.P_n = L.P_n := by
  calc L.P_n * L.P_n = L.P_n * (L.P_n + L.P_p) - L.P_n * L.P_p := by noncomm_ring
    _ = L.P_n * 1 - 0 := by rw [L.P_n_add_P_p, L.P_n_mul_P_p]
    _ = L.P_n := by noncomm_ring

lemma P_p_idem : L.P_p * L.P_p = L.P_p := by
  calc L.P_p * L.P_p = L.P_p * (L.P_n + L.P_p) - L.P_p * L.P_n := by noncomm_ring
    _ = L.P_p * 1 - 0 := by rw [L.P_n_add_P_p, L.P_p_mul_P_n]
    _ = L.P_p := by noncomm_ring

lemma commutator_τ_bp_bm : L.τ_bp * L.τ_bm - L.τ_bm * L.τ_bp = L.P_n - L.P_p := rfl

end IsospinLadder

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `IsospinLadder` (`|n⟩ = e₀`, `|p⟩ = e₁`). -/
def isospinMatrix2x2 : IsospinLadder (Matrix (Fin 2) (Fin 2) ℝ) where
  τ_bm := !![0, 0; 1, 0]
  h_bm_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_completeness := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

instance : Inhabited (IsospinLadder (Matrix (Fin 2) (Fin 2) ℝ)) := ⟨isospinMatrix2x2⟩

/-- Non-degeneracy of `isospinMatrix2x2`: `P_n ≠ P_p` and `[τ_bp, τ_bm] ≠ 0`. -/
theorem isospinMatrix2x2_nontrivial :
    isospinMatrix2x2.P_n ≠ isospinMatrix2x2.P_p ∧
    isospinMatrix2x2.τ_bp * isospinMatrix2x2.τ_bm ≠ isospinMatrix2x2.τ_bm * isospinMatrix2x2.τ_bp := by
  have hneq : isospinMatrix2x2.P_n ≠ isospinMatrix2x2.P_p := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [IsospinLadder.P_n, IsospinLadder.P_p, IsospinLadder.τ_bp,
      isospinMatrix2x2, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  exact ⟨hneq, hneq⟩

/--
**Algebraic Ikeda Commutator Identity (Single Spin Component):**
If `[τ₊, τ₋] = τ₃` and spin `σ` (`σ² = 1`) commutes with `τ₊, τ₋`, then
`[σ τ₊, σ τ₋] = τ₃`.
-/
theorem ikeda_single_component {A : Type*} [Ring A] (σ τp τm τ3 : A)
    (hσ_sq : σ * σ = 1)
    (h_ikeda : τp * τm - τm * τp = τ3)
    (hσp : σ * τp = τp * σ) (hσm : σ * τm = τm * σ) :
    (σ * τp) * (σ * τm) - (σ * τm) * (σ * τp) = τ3 := by
  calc (σ * τp) * (σ * τm) - (σ * τm) * (σ * τp)
      = (σ * (τp * σ)) * τm - (σ * (τm * σ)) * τp := by noncomm_ring
    _ = (σ * σ) * (τp * τm - τm * τp) := by rw [← hσp, ← hσm]; noncomm_ring
    _ = τ3 := by rw [hσ_sq, h_ikeda, one_mul]

/--
**Exact 3D Ikeda Sum Rule (`S_GT(β⁻) - S_GT(β⁺) = 3(N - Z)`):**
Summing `[σᵢ τ₊, σᵢ τ₋]` over the three spatial spin directions `i ∈ Fin 3`
yields `3 * τ₃`.
-/
theorem ikeda_three_axis_sum_rule {A : Type*} [Ring A]
    (σ : Fin 3 → A) (τp τm τ3 : A)
    (hσ_sq : ∀ i : Fin 3, σ i * σ i = 1)
    (h_ikeda : τp * τm - τm * τp = τ3)
    (hσp : ∀ i : Fin 3, σ i * τp = τp * σ i)
    (hσm : ∀ i : Fin 3, σ i * τm = τm * σ i) :
    (∑ i : Fin 3, ((σ i * τp) * (σ i * τm) - (σ i * τm) * (σ i * τp))) = 3 * τ3 := by
  have hterm : ∀ i : Fin 3,
      (σ i * τp) * (σ i * τm) - (σ i * τm) * (σ i * τp) = τ3 :=
    fun i => ikeda_single_component (σ i) τp τm τ3 (hσ_sq i) h_ikeda (hσp i) (hσm i)
  simp [hterm]

/--
**Projector-Derived Single-Axis Ikeda Commutator (`[σ τ_bp, σ τ_bm] = P_n - P_p`):**
Derived directly from `σ^2 = 1`, `[σ, τ_bm] = 0`, `[σ, τ_bp] = 0`, and `P_n := τ_bp * τ_bm`,
`P_p := τ_bm * τ_bp` without assuming the commutator as a hypothesis.
-/
theorem ikeda_axis_commutator_of_projectors {A : Type*} [Ring A]
    (σ τ_bm τ_bp : A)
    (hσ_sq : σ * σ = 1)
    (hσ_bm : σ * τ_bm = τ_bm * σ)
    (hσ_bp : σ * τ_bp = τ_bp * σ) :
    let P_n := τ_bp * τ_bm
    let P_p := τ_bm * τ_bp
    (σ * τ_bp) * (σ * τ_bm) - (σ * τ_bm) * (σ * τ_bp) = P_n - P_p := by
  dsimp only
  calc (σ * τ_bp) * (σ * τ_bm) - (σ * τ_bm) * (σ * τ_bp)
      = (σ * (τ_bp * σ)) * τ_bm - (σ * (τ_bm * σ)) * τ_bp := by noncomm_ring
    _ = (σ * σ) * (τ_bp * τ_bm - τ_bm * τ_bp) := by rw [← hσ_bp, ← hσ_bm]; noncomm_ring
    _ = τ_bp * τ_bm - τ_bm * τ_bp := by rw [hσ_sq, one_mul]

/--
**3D Projector-Derived Ikeda Sum Rule (`∑ᵢ [σᵢ τ_bp, σᵢ τ_bm] = 3 * (P_n - P_p)`):**
Proved directly from spin involutions `σ i * σ i = 1` and spin-isospin factorization.
-/
theorem ikeda_three_axis_projector_sum {A : Type*} [Ring A]
    (σ : Fin 3 → A) (τ_bm τ_bp : A)
    (hσ_sq : ∀ i : Fin 3, σ i * σ i = 1)
    (hσ_bm : ∀ i : Fin 3, σ i * τ_bm = τ_bm * σ i)
    (hσ_bp : ∀ i : Fin 3, σ i * τ_bp = τ_bp * σ i) :
    let P_n := τ_bp * τ_bm
    let P_p := τ_bm * τ_bp
    (∑ i : Fin 3, ((σ i * τ_bp) * (σ i * τ_bm) - (σ i * τ_bm) * (σ i * τ_bp))) =
      3 * (P_n - P_p) := by
  intro P_n P_p
  have hterm : ∀ i : Fin 3,
      (σ i * τ_bp) * (σ i * τ_bm) - (σ i * τ_bm) * (σ i * τ_bp) = P_n - P_p :=
    fun i => ikeda_axis_commutator_of_projectors (σ i) τ_bm τ_bp (hσ_sq i) (hσ_bm i) (hσ_bp i)
  simp only [hterm, Fin.sum_univ_three]
  noncomm_ring

/--
**Adjoint Ikeda Strength Difference `(Y_i^-)† Y_i^- - (Y_i^+)† Y_i^+ = P_n - P_p`:**
Inside `IsospinLadder A` with Hermitian `σ i` (`star (σ i) = σ i`), the three-axis
strength difference `∑_i ((σ_i τ_bm)† (σ_i τ_bm) - (σ_i τ_bp)† (σ_i τ_bp))` equals `3 * (P_n - P_p)`.
-/
theorem ikeda_three_axis_adjoint_sum {A : Type*} [Ring A] [StarRing A]
    (L : IsospinLadder A) (σ : Fin 3 → A)
    (hσ_sq : ∀ i : Fin 3, σ i * σ i = 1)
    (hσ_star : ∀ i : Fin 3, star (σ i) = σ i) :
    (∑ i : Fin 3,
      (star (σ i * L.τ_bm) * (σ i * L.τ_bm) - star (σ i * L.τ_bp) * (σ i * L.τ_bp))) =
      3 * (L.P_n - L.P_p) := by
  have hterm : ∀ i : Fin 3,
      star (σ i * L.τ_bm) * (σ i * L.τ_bm) - star (σ i * L.τ_bp) * (σ i * L.τ_bp) =
        L.P_n - L.P_p := by
    intro i
    have hbp : star L.τ_bp = L.τ_bm := by unfold IsospinLadder.τ_bp; exact star_star L.τ_bm
    have hbm_term : star (σ i * L.τ_bm) * (σ i * L.τ_bm) = L.P_n := by
      rw [star_mul, hσ_star i]
      calc (star L.τ_bm * σ i) * (σ i * L.τ_bm)
          = L.τ_bp * (σ i * σ i) * L.τ_bm := by unfold IsospinLadder.τ_bp; noncomm_ring
        _ = L.τ_bp * L.τ_bm := by rw [hσ_sq i]; noncomm_ring
        _ = L.P_n := rfl
    have hbp_term : star (σ i * L.τ_bp) * (σ i * L.τ_bp) = L.P_p := by
      rw [star_mul, hσ_star i, hbp]
      calc (L.τ_bm * σ i) * (σ i * L.τ_bp)
          = L.τ_bm * (σ i * σ i) * L.τ_bp := by noncomm_ring
        _ = L.τ_bm * L.τ_bp := by rw [hσ_sq i]; noncomm_ring
        _ = L.P_p := rfl
    rw [hbm_term, hbp_term]
  simp only [hterm, Fin.sum_univ_three]
  noncomm_ring

/-- Pauli-blocked `β⁻` Gamow–Teller strength summed over spatial-spin orbitals `Ω`. -/
def pauliBlockedSbm {ι : Type*} [DecidableEq ι] (N_occ Z_occ Ω : Finset ι) : ℤ :=
  3 * ∑ k ∈ Ω, (if k ∈ N_occ then (1 : ℤ) else 0) * (1 - if k ∈ Z_occ then (1 : ℤ) else 0)

/-- Pauli-blocked `β⁺` Gamow–Teller strength summed over spatial-spin orbitals `Ω`. -/
def pauliBlockedSbp {ι : Type*} [DecidableEq ι] (N_occ Z_occ Ω : Finset ι) : ℤ :=
  3 * ∑ k ∈ Ω, (if k ∈ Z_occ then (1 : ℤ) else 0) * (1 - if k ∈ N_occ then (1 : ℤ) else 0)

/--
**Multi-Orbital Pauli-Blocked Ikeda Sum Rule (`S_β⁻ - S_β⁺ = 3(N - Z)` over `ℤ`):**
Doubly-occupied `(n, p)` orbitals cancel identically (`n_k(1 - p_k) - p_k(1 - n_k) = n_k - p_k`),
leaving `3 * ((N_occ.card : ℤ) - (Z_occ.card : ℤ))`.
-/
theorem ikeda_pauli_blocked_orbital_sum_int {ι : Type*} [DecidableEq ι]
    (N_occ Z_occ Ω : Finset ι) (hN : N_occ ⊆ Ω) (hZ : Z_occ ⊆ Ω) :
    pauliBlockedSbm N_occ Z_occ Ω - pauliBlockedSbp N_occ Z_occ Ω =
      3 * ((N_occ.card : ℤ) - (Z_occ.card : ℤ)) := by
  unfold pauliBlockedSbm pauliBlockedSbp
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hcancel :
      (∑ k ∈ Ω,
        ((if k ∈ N_occ then (1 : ℤ) else 0) * (1 - if k ∈ Z_occ then (1 : ℤ) else 0) -
         (if k ∈ Z_occ then (1 : ℤ) else 0) * (1 - if k ∈ N_occ then (1 : ℤ) else 0))) =
      ∑ k ∈ Ω, ((if k ∈ N_occ then (1 : ℤ) else 0) - (if k ∈ Z_occ then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsumN : (∑ k ∈ Ω, if k ∈ N_occ then (1 : ℤ) else 0) = (N_occ.card : ℤ) := by
    rw [← Finset.sum_subset hN (fun k _ hk => by simp [hk])]
    have h1 : (∑ k ∈ N_occ, if k ∈ N_occ then (1 : ℤ) else 0) = ∑ _k ∈ N_occ, (1 : ℤ) :=
      Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [h1]
    simp
  have hsumZ : (∑ k ∈ Ω, if k ∈ Z_occ then (1 : ℤ) else 0) = (Z_occ.card : ℤ) := by
    rw [← Finset.sum_subset hZ (fun k _ hk => by simp [hk])]
    have h1 : (∑ k ∈ Z_occ, if k ∈ Z_occ then (1 : ℤ) else 0) = ∑ _k ∈ Z_occ, (1 : ℤ) :=
      Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [h1]
    simp
  rw [hcancel, Finset.sum_sub_distrib, hsumN, hsumZ]

/-- Real-valued Pauli-blocked orbital Ikeda sum rule `S_β⁻ - S_β⁺ = 3 * ((N : ℝ) - (Z : ℝ))`. -/
theorem ikeda_pauli_blocked_orbital_sum_real {ι : Type*} [DecidableEq ι]
    (N_occ Z_occ Ω : Finset ι) (hN : N_occ ⊆ Ω) (hZ : Z_occ ⊆ Ω) :
    (pauliBlockedSbm N_occ Z_occ Ω : ℝ) - (pauliBlockedSbp N_occ Z_occ Ω : ℝ) =
      3 * ((N_occ.card : ℝ) - (Z_occ.card : ℝ)) := by
  have hZ := ikeda_pauli_blocked_orbital_sum_int N_occ Z_occ Ω hN hZ
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  push_cast at hR
  exact hR

/--
**Density-Matrix Trace Ikeda Sum Rule on `Matrix (Fin 2) (Fin 2) ℝ`:**
Summing `3 • (P_n - P_p)` expectation traces over `m` single-particle density matrices `ρ k`
with `Tr(P_n ρ_k) = occ_n k` and `Tr(P_p ρ_k) = occ_p k` gives `3 * (∑ occ_n - ∑ occ_p)`.
-/
theorem ikeda_matrix_trace_sum {m : ℕ}
    (ρ : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (occ_n occ_p : Fin m → ℝ)
    (hn : ∀ k : Fin m, Matrix.trace (isospinMatrix2x2.P_n * ρ k) = occ_n k)
    (hp : ∀ k : Fin m, Matrix.trace (isospinMatrix2x2.P_p * ρ k) = occ_p k) :
    (∑ k : Fin m,
      Matrix.trace (((3 : ℝ) • (isospinMatrix2x2.τ_bp * isospinMatrix2x2.τ_bm -
        isospinMatrix2x2.τ_bm * isospinMatrix2x2.τ_bp)) * ρ k)) =
      3 * ((∑ k : Fin m, occ_n k) - (∑ k : Fin m, occ_p k)) := by
  have hterm : ∀ k : Fin m,
      Matrix.trace (((3 : ℝ) • (isospinMatrix2x2.τ_bp * isospinMatrix2x2.τ_bm -
        isospinMatrix2x2.τ_bm * isospinMatrix2x2.τ_bp)) * ρ k) = 3 * (occ_n k - occ_p k) := by
    intro k
    change Matrix.trace (((3 : ℝ) • (isospinMatrix2x2.P_n - isospinMatrix2x2.P_p)) * ρ k) =
      3 * (occ_n k - occ_p k)
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul, hn k, hp k]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Parametric orbital instantiation of the Pauli-blocked Ikeda sum rule for `N ≤ M` and `Z ≤ M`. -/
theorem ikeda_range_orbital_instantiation (N Z M : ℕ) (hNM : N ≤ M) (hZM : Z ≤ M) :
    pauliBlockedSbm (Finset.range N) (Finset.range Z) (Finset.range M) -
      pauliBlockedSbp (Finset.range N) (Finset.range Z) (Finset.range M) =
      3 * ((N : ℤ) - (Z : ℤ)) := by
  have h := ikeda_pauli_blocked_orbital_sum_int
    (Finset.range N) (Finset.range Z) (Finset.range M)
    (Finset.range_mono hNM) (Finset.range_mono hZM)
  simpa [Finset.card_range] using h

/-- `⁷⁶Ge` (`Z = 32, N = 44`): `S_β⁻ - S_β⁺ = 36`. -/
theorem ikeda_Ge76 :
    pauliBlockedSbm (Finset.range 44) (Finset.range 32) (Finset.range 76) -
      pauliBlockedSbp (Finset.range 44) (Finset.range 32) (Finset.range 76) = 36 := by
  rw [ikeda_range_orbital_instantiation 44 32 76 (by norm_num) (by norm_num)]
  norm_num

/-- `⁷⁶As` (`Z = 33, N = 43`): `S_β⁻ - S_β⁺ = 30`. -/
theorem ikeda_As76 :
    pauliBlockedSbm (Finset.range 43) (Finset.range 33) (Finset.range 76) -
      pauliBlockedSbp (Finset.range 43) (Finset.range 33) (Finset.range 76) = 30 := by
  rw [ikeda_range_orbital_instantiation 43 33 76 (by norm_num) (by norm_num)]
  norm_num

/-- `⁷⁶Se` (`Z = 34, N = 42`): `S_β⁻ - S_β⁺ = 24`. -/
theorem ikeda_Se76 :
    pauliBlockedSbm (Finset.range 42) (Finset.range 34) (Finset.range 76) -
      pauliBlockedSbp (Finset.range 42) (Finset.range 34) (Finset.range 76) = 24 := by
  rw [ikeda_range_orbital_instantiation 42 34 76 (by norm_num) (by norm_num)]
  norm_num

/-- `⁶⁴Ge` (`Z = 32, N = 32`): `S_β⁻ - S_β⁺ = 0`. -/
theorem ikeda_Ge64 :
    pauliBlockedSbm (Finset.range 32) (Finset.range 32) (Finset.range 64) -
      pauliBlockedSbp (Finset.range 32) (Finset.range 32) (Finset.range 64) = 0 := by
  rw [ikeda_range_orbital_instantiation 32 32 64 (by norm_num) (by norm_num)]
  norm_num

/-- Parametric Q-value additivity across the two-step double-beta decay chain. -/
theorem q_value_chain_additivity {R : Type*} [CommRing R] (E_i E_m E_f : R) :
    (E_i - E_m) + (E_m - E_f) = E_i - E_f := by
  ring

end IkedaSumRule

section NuclearMatrixElementAndHalfLife

/-- `0νββ` transition operator `O^{0ν} = O_GT - (g_V^2 / g_A^2) • O_F + O_T`. -/
noncomputable def O_0nu {A : Type*} [Ring A] [Module ℝ A] (gA gV : ℝ) (O_GT O_F O_T : A) : A :=
  O_GT - (gV ^ 2 / gA ^ 2) • O_F + O_T

/-- Linearity of `F.gradeP2` across the `M_GT`, `M_F`, `M_T` decomposition of `O_0nu`. -/
theorem gradeP2_O_0nu {A : Type*} [Ring A] [Algebra ℝ A]
    (F : TripotentFrame A) (gA gV : ℝ) (O_GT O_F O_T : A) :
    F.gradeP2 (O_0nu gA gV O_GT O_F O_T) =
      F.gradeP2 O_GT - (gV ^ 2 / gA ^ 2) • F.gradeP2 O_F + F.gradeP2 O_T := by
  unfold O_0nu TripotentFrame.gradeP2
  simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Linearity of `F.gradeM2` across the `M_GT`, `M_F`, `M_T` decomposition of `O_0nu`. -/
theorem gradeM2_O_0nu {A : Type*} [Ring A] [Algebra ℝ A]
    (F : TripotentFrame A) (gA gV : ℝ) (O_GT O_F O_T : A) :
    F.gradeM2 (O_0nu gA gV O_GT O_F O_T) =
      F.gradeM2 O_GT - (gV ^ 2 / gA ^ 2) • F.gradeM2 O_F + F.gradeM2 O_T := by
  unfold O_0nu TripotentFrame.gradeM2
  simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Unified double-beta nuclear matrix element `M = M_GT - (g_V^2 / g_A^2) * M_F + M_T`. -/
noncomputable def totalNME (gA gV M_GT M_F M_T : ℝ) : ℝ :=
  M_GT - (gV ^ 2 / gA ^ 2) * M_F + M_T

/-- In the `2νββ` isospin-symmetric long-wavelength limit (`M_F = 0, M_T = 0`), `M^{2ν} = M_{GT}^{2ν}`. -/
theorem totalNME_2nu_limit (gA gV M_GT_2nu M_F_2nu M_T_2nu : ℝ)
    (hF : M_F_2nu = 0) (hT : M_T_2nu = 0) :
    totalNME gA gV M_GT_2nu M_F_2nu M_T_2nu = M_GT_2nu := by
  unfold totalNME
  rw [hF, hT]
  ring

/-- Rescaling identity relating `g_A^2 * M^{0ν}` to `(g_A^2 (M_GT + M_T) - g_V^2 M_F)` for `g_A ≠ 0`. -/
theorem gA_sq_mul_totalNME (gA gV M_GT M_F M_T : ℝ) (hgA : gA ≠ 0) :
    gA ^ 2 * totalNME gA gV M_GT M_F M_T = gA ^ 2 * (M_GT + M_T) - gV ^ 2 * M_F := by
  unfold totalNME
  field_simp [hgA]
  ring

/-- Inverse `0νββ` half-life `1 / T_{1/2}^{0ν} = G_{0ν} g_A^4 (M^{0ν})^2 (m_{ββ} / m_e)^2`. -/
noncomputable def invHalfLife0nu (G0nu gA m_bb m_e M_GT M_F M_T gV : ℝ) : ℝ :=
  G0nu * gA ^ 4 * (M_GT - (gV ^ 2 / gA ^ 2) * M_F + M_T) ^ 2 * (m_bb / m_e) ^ 2

/-- Algebraic factorization of `invHalfLife0nu` into `g_A^2 (M_GT + M_T) - g_V^2 M_F`. -/
theorem invHalfLife0nu_factorization (G0nu gA m_bb m_e M_GT M_F M_T gV : ℝ) (hgA : gA ≠ 0) :
    invHalfLife0nu G0nu gA m_bb m_e M_GT M_F M_T gV =
      G0nu * (gA ^ 2 * (M_GT + M_T) - gV ^ 2 * M_F) ^ 2 * (m_bb / m_e) ^ 2 := by
  unfold invHalfLife0nu
  have hNME : gA ^ 2 * (M_GT - gV ^ 2 / gA ^ 2 * M_F + M_T) =
      gA ^ 2 * (M_GT + M_T) - gV ^ 2 * M_F :=
    gA_sq_mul_totalNME gA gV M_GT M_F M_T hgA
  calc G0nu * gA ^ 4 * (M_GT - gV ^ 2 / gA ^ 2 * M_F + M_T) ^ 2 * (m_bb / m_e) ^ 2
      = G0nu * (gA ^ 2 * (M_GT - gV ^ 2 / gA ^ 2 * M_F + M_T)) ^ 2 * (m_bb / m_e) ^ 2 := by ring
    _ = G0nu * (gA ^ 2 * (M_GT + M_T) - gV ^ 2 * M_F) ^ 2 * (m_bb / m_e) ^ 2 := by rw [hNME]

/-- Vanishing `0νββ` rate in the Dirac neutrino limit `m_{ββ} = 0`. -/
theorem invHalfLife0nu_vanishes_dirac_limit (G0nu gA m_e M_GT M_F M_T gV : ℝ) :
    invHalfLife0nu G0nu gA 0 m_e M_GT M_F M_T gV = 0 := by
  unfold invHalfLife0nu
  ring

/-- Vanishing `0νββ` rate when total NME vanishes (`M^{0ν} = 0`). -/
theorem invHalfLife0nu_vanishes_zero_NME (G0nu gA m_bb m_e M_GT M_F M_T gV : ℝ)
    (hM : totalNME gA gV M_GT M_F M_T = 0) :
    invHalfLife0nu G0nu gA m_bb m_e M_GT M_F M_T gV = 0 := by
  unfold invHalfLife0nu
  unfold totalNME at hM
  rw [hM]
  ring

end NuclearMatrixElementAndHalfLife

section TwoSpinTensorAndSingletTriplet

/-- Pauli matrix `σ₁x = σ_x ⊗ I₂` on two-spin space `ℂ² ⊗ ℂ²` (`Matrix (Fin 4) (Fin 4) ℝ`). -/
def σ₁x : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Pauli matrix `σ₂x = I₂ ⊗ σ_x` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def σ₂x : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Pauli matrix `σ₁z = σ_z ⊗ I₂` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def σ₁z : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,  0,  0;
     0, 1,  0,  0;
     0, 0, -1,  0;
     0, 0,  0, -1]

/-- Pauli matrix `σ₂z = I₂ ⊗ σ_z` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def σ₂z : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,  0, 0,  0;
     0, -1, 0,  0;
     0,  0, 1,  0;
     0,  0, 0, -1]

/-- Real matrix `σ₁y ⊗ σ₂y` on two-spin space `Matrix (Fin 4) (Fin 4) ℝ`. -/
def σ_yy : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, 0, 0, -1;
      0, 0, 1,  0;
      0, 1, 0,  0;
     -1, 0, 0,  0]

/-- Two-spin scalar product `σ₁ · σ₂ = σ₁x σ₂x + σ₁y σ₂y + σ₁z σ₂z`. -/
def σDotσ : Matrix (Fin 4) (Fin 4) ℝ :=
  σ₁x * σ₂x + σ_yy + σ₁z * σ₂z

/-- Explicit entries of `σ₁ · σ₂`. -/
theorem σDotσ_eq :
    σDotσ = !![1, 0, 0, 0; 0, -1, 2, 0; 0, 2, -1, 0; 0, 0, 0, 1] := by
  unfold σDotσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁x, σ₂x, σ_yy, σ₁z, σ₂z] <;> norm_num

/-- Spin-singlet (`S = 0`) projector `P_S0 = |0,0⟩⟨0,0|`. -/
noncomputable def P_S0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,  0,     0,    0;
     0,  1 / 2, -1 / 2, 0;
     0, -1 / 2,  1 / 2, 0;
     0,  0,     0,    0]

/-- Spin-triplet (`S = 1`) projector `P_S1`. -/
noncomputable def P_S1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,     0,     0;
     0, 1 / 2, 1 / 2, 0;
     0, 1 / 2, 1 / 2, 0;
     0, 0,     0,     1]

theorem P_S0_eq_projector : P_S0 = (1 / 4 : ℝ) • (1 - σDotσ) := by
  rw [σDotσ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_S0] <;> norm_num

theorem P_S1_eq_projector : P_S1 = (1 / 4 : ℝ) • ((3 : ℝ) • 1 + σDotσ) := by
  rw [σDotσ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_S1] <;> norm_num

theorem P_S0_add_P_S1 : P_S0 + P_S1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_S0, P_S1] <;> norm_num

theorem P_S0_mul_P_S1 : P_S0 * P_S1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S0, P_S1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem P_S1_mul_P_S0 : P_S1 * P_S0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S0, P_S1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem P_S0_idem : P_S0 * P_S0 = P_S0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem P_S1_idem : P_S1 * P_S1 = P_S1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem σDotσ_mul_P_S0 : σDotσ * P_S0 = (-3 : ℝ) • P_S0 := by
  rw [σDotσ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem σDotσ_mul_P_S1 : σDotσ * P_S1 = P_S1 := by
  rw [σDotσ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_S1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Bridge to `SpinIsospinExchange` (`Pσ = P_S1 - P_S0`, `Pτ = 1` for identical-nucleon `T = 1` pairs). -/
noncomputable def twoNucleonSpinExchange : SpinIsospinExchange (Matrix (Fin 4) (Fin 4) ℝ) where
  Pσ := P_S1 - P_S0
  Pτ := 1
  hσ_sq := by
    calc (P_S1 - P_S0) * (P_S1 - P_S0)
        = P_S1 * P_S1 - P_S1 * P_S0 - P_S0 * P_S1 + P_S0 * P_S0 := by noncomm_ring
      _ = P_S1 - 0 - 0 + P_S0 := by rw [P_S1_idem, P_S1_mul_P_S0, P_S0_mul_P_S1, P_S0_idem]
      _ = P_S0 + P_S1 := by noncomm_ring
      _ = 1 := P_S0_add_P_S1
  hτ_sq := Matrix.one_mul 1
  h_comm := by rw [Matrix.mul_one, Matrix.one_mul]

/-- A spin-singlet (`S = 0`), isospin-triplet (`T = 1`) pair is space-exchange even (`P_M * P_S0 = P_S0`). -/
theorem twoNucleonSpinExchange_singlet_space_even :
    twoNucleonSpinExchange.PM * P_S0 = P_S0 := by
  refine twoNucleonSpinExchange.PM_singlet_channel ?_ (Matrix.one_mul P_S0)
  calc (P_S1 - P_S0) * P_S0 = P_S1 * P_S0 - P_S0 * P_S0 := by noncomm_ring
    _ = -P_S0 := by rw [P_S1_mul_P_S0, P_S0_idem, zero_sub]

/-- Directional spin operator `σ₁ · r̂` for an `xz`-plane unit vector `r̂ = (n_x, 0, n_z)`. -/
def σ₁r (nx nz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := nx • σ₁x + nz • σ₁z

/-- Directional spin operator `σ₂ · r̂` for an `xz`-plane unit vector `r̂ = (n_x, 0, n_z)`. -/
def σ₂r (nx nz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := nx • σ₂x + nz • σ₂z

/-- Two-nucleon tensor operator `S₁₂(r̂) = 3 (σ₁ · r̂)(σ₂ · r̂) - (σ₁ · σ₂)` in the `xz`-plane. -/
def S₁₂ (nx nz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (3 : ℝ) • (σ₁r nx nz * σ₂r nx nz) - σDotσ

private lemma σ₁x_sq : σ₁x * σ₁x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁x, Matrix.mul_apply, Fin.sum_univ_four]

private lemma σ₁z_sq : σ₁z * σ₁z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁z, Matrix.mul_apply, Fin.sum_univ_four]

private lemma σ₁x_σ₁z_anticomm : σ₁x * σ₁z + σ₁z * σ₁x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁x, σ₁z]

private lemma σ₁x_add_σ₂x_singlet : (σ₁x + σ₂x) * P_S0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁x, σ₂x, P_S0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma σ₁z_add_σ₂z_singlet : (σ₁z + σ₂z) * P_S0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ₁z, σ₂z, P_S0, Matrix.mul_apply, Fin.sum_univ_four]

private lemma trace_σ₁x_σ₂x : Matrix.trace (σ₁x * σ₂x) = 0 := by
  simp [Matrix.trace, σ₁x, σ₂x, Fin.sum_univ_four]

private lemma trace_σ₁x_σ₂z : Matrix.trace (σ₁x * σ₂z) = 0 := by
  simp [Matrix.trace, σ₁x, σ₂z, Fin.sum_univ_four]

private lemma trace_σ₁z_σ₂x : Matrix.trace (σ₁z * σ₂x) = 0 := by
  simp [Matrix.trace, σ₁z, σ₂x, Fin.sum_univ_four]

private lemma trace_σ₁z_σ₂z : Matrix.trace (σ₁z * σ₂z) = 0 := by
  simp [Matrix.trace, σ₁z, σ₂z, Fin.sum_univ_four]

private lemma trace_σDotσ : Matrix.trace σDotσ = 0 := by
  rw [σDotσ_eq]
  simp [Matrix.trace, Fin.sum_univ_four]

/-- `S₁₂(r̂)` is identically traceless for every `xz`-plane direction `r̂ = (n_x, 0, n_z)`. -/
theorem S₁₂_trace_zero (nx nz : ℝ) : Matrix.trace (S₁₂ nx nz) = 0 := by
  unfold S₁₂ σ₁r σ₂r
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_σDotσ, sub_zero, smul_eq_mul]
  have hprod :
      (nx • σ₁x + nz • σ₁z) * (nx • σ₂x + nz • σ₂z) =
        (nx * nx) • (σ₁x * σ₂x) + (nx * nz) • (σ₁x * σ₂z) +
        (nz * nx) • (σ₁z * σ₂x) + (nz * nz) • (σ₁z * σ₂z) := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_assoc]
    rw [mul_comm nz nx]
    abel
  rw [hprod]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_σ₁x_σ₂x, trace_σ₁x_σ₂z, trace_σ₁z_σ₂x, trace_σ₁z_σ₂z, mul_zero, add_zero]

/-- Spin-singlet antisymmetry `(σ₁ · r̂ + σ₂ · r̂) * P_S0 = 0` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem σ₁r_add_σ₂r_singlet_zero (nx nz : ℝ) : (σ₁r nx nz + σ₂r nx nz) * P_S0 = 0 := by
  unfold σ₁r σ₂r
  calc (nx • σ₁x + nz • σ₁z + (nx • σ₂x + nz • σ₂z)) * P_S0
      = nx • ((σ₁x + σ₂x) * P_S0) + nz • ((σ₁z + σ₂z) * P_S0) := by
          simp only [add_mul, Matrix.smul_mul, smul_add]; abel
    _ = 0 := by rw [σ₁x_add_σ₂x_singlet, σ₁z_add_σ₂z_singlet, smul_zero, smul_zero, add_zero]

/-- `(σ₁ · r̂)^2 = 1` for every unit vector `n_x^2 + n_z^2 = 1` in the `xz`-plane. -/
theorem σ₁r_sq_one {nx nz : ℝ} (hunit : nx ^ 2 + nz ^ 2 = 1) :
    σ₁r nx nz * σ₁r nx nz = 1 := by
  unfold σ₁r
  have hanti : σ₁z * σ₁x = -(σ₁x * σ₁z) := by
    calc σ₁z * σ₁x = (σ₁x * σ₁z + σ₁z * σ₁x) - σ₁x * σ₁z := by abel
      _ = -(σ₁x * σ₁z) := by rw [σ₁x_σ₁z_anticomm, zero_sub]
  calc (nx • σ₁x + nz • σ₁z) * (nx • σ₁x + nz • σ₁z)
      = (nx ^ 2) • (σ₁x * σ₁x) + (nx * nz) • (σ₁x * σ₁z) +
        (nz * nx) • (σ₁z * σ₁x) + (nz ^ 2) • (σ₁z * σ₁z) := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, add_assoc]
          rw [mul_comm nz nx]
          abel
    _ = (nx ^ 2 + nz ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [σ₁x_sq, σ₁z_sq, hanti, smul_neg, mul_comm nz nx, add_smul]
          abel
    _ = 1 := by rw [hunit, one_smul]

/-- **Tensor Annihilation on the Spin-Singlet Sector (`S₁₂(r̂) * P_S0 = 0`):**
For any `xz`-plane unit vector `r̂ = (n_x, 0, n_z)`, `S₁₂(r̂) * P_S0 = 0`. -/
theorem S₁₂_mul_P_S0 {nx nz : ℝ} (hunit : nx ^ 2 + nz ^ 2 = 1) :
    S₁₂ nx nz * P_S0 = 0 := by
  unfold S₁₂
  have h_anti : σ₂r nx nz * P_S0 = -(σ₁r nx nz * P_S0) := by
    have h0 := σ₁r_add_σ₂r_singlet_zero nx nz
    rw [add_mul] at h0
    calc σ₂r nx nz * P_S0
        = (σ₁r nx nz * P_S0 + σ₂r nx nz * P_S0) - σ₁r nx nz * P_S0 := by abel
      _ = -(σ₁r nx nz * P_S0) := by rw [h0, zero_sub]
  calc ((3 : ℝ) • (σ₁r nx nz * σ₂r nx nz) - σDotσ) * P_S0
      = (3 : ℝ) • (σ₁r nx nz * (σ₂r nx nz * P_S0)) - σDotσ * P_S0 := by
          rw [sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (3 : ℝ) • (-((σ₁r nx nz * σ₁r nx nz) * P_S0)) - (-3 : ℝ) • P_S0 := by
          rw [h_anti, Matrix.mul_neg, ← Matrix.mul_assoc, σDotσ_mul_P_S0]
    _ = (3 : ℝ) • (-P_S0) - (-3 : ℝ) • P_S0 := by
          rw [σ₁r_sq_one hunit, Matrix.one_mul]
    _ = 0 := by rw [smul_neg, neg_smul, sub_self]

/-- **Abstract Ring Version of Tensor Singlet Annihilation:**
Over any `[Ring A]`, given `σ₁r^2 = 1`, `σ₂r^2 = 1`, `[σ₁r, σ₂r] = 0`, singlet antisymmetry
`(σ₁r + σ₂r) * P_S0 = 0`, and `σDotσ * P_S0 = -(3 * P_S0)`, both `(3 * (σ₁r * σ₂r) - σDotσ) * P_S0 = 0`
and `(σ₁r - σ₂r) * (σ₁r - σ₂r) * P_S0 = 4 * P_S0` hold. -/
theorem tensor_singlet_annihilation_abstract {A : Type*} [Ring A]
    (σ₁r σ₂r σDotσ P_S0 : A)
    (hσ₁_sq : σ₁r * σ₁r = 1)
    (hσ₂_sq : σ₂r * σ₂r = 1)
    (h_comm : σ₁r * σ₂r = σ₂r * σ₁r)
    (h_anti : (σ₁r + σ₂r) * P_S0 = 0)
    (h_dot  : σDotσ * P_S0 = -(3 * P_S0)) :
    (3 * (σ₁r * σ₂r) - σDotσ) * P_S0 = 0 ∧
    (σ₁r - σ₂r) * (σ₁r - σ₂r) * P_S0 = 4 * P_S0 := by
  have hswap : σ₂r * P_S0 = -(σ₁r * P_S0) := by
    calc σ₂r * P_S0 = (σ₁r + σ₂r) * P_S0 - σ₁r * P_S0 := by noncomm_ring
      _ = -(σ₁r * P_S0) := by rw [h_anti, zero_sub]
  have hprod : (σ₁r * σ₂r) * P_S0 = -P_S0 := by
    calc (σ₁r * σ₂r) * P_S0 = σ₁r * (σ₂r * P_S0) := by noncomm_ring
      _ = -(σ₁r * σ₁r * P_S0) := by rw [hswap]; noncomm_ring
      _ = -P_S0 := by rw [hσ₁_sq, one_mul]
  refine ⟨?_, ?_⟩
  · calc (3 * (σ₁r * σ₂r) - σDotσ) * P_S0
        = 3 * ((σ₁r * σ₂r) * P_S0) - σDotσ * P_S0 := by noncomm_ring
      _ = 3 * (-P_S0) - (-(3 * P_S0)) := by rw [hprod, h_dot]
      _ = 0 := by noncomm_ring
  · calc (σ₁r - σ₂r) * (σ₁r - σ₂r) * P_S0
        = (σ₁r * σ₁r - σ₁r * σ₂r - σ₂r * σ₁r + σ₂r * σ₂r) * P_S0 := by noncomm_ring
      _ = (1 - 2 * (σ₁r * σ₂r) + 1) * P_S0 := by rw [hσ₁_sq, hσ₂_sq, ← h_comm]; noncomm_ring
      _ = 2 * P_S0 - 2 * ((σ₁r * σ₂r) * P_S0) := by noncomm_ring
      _ = 4 * P_S0 := by rw [hprod]; noncomm_ring

end TwoSpinTensorAndSingletTriplet

section FermiSuppressionAndLeptonSelection

/--
**Two-Step Isospin Symmetry Suppression of `M_F^{2ν}`:**
If `T_sq` commutes with both `T_minus` and the intermediate Green's function `R_mid`, while
`v_i` and `w_f` belong to distinct isospin Casimir eigenvalues `λ_i ≠ λ_f` (`T_i(T_i+1) ≠ T_f(T_f+1)`),
then the two-step double-Fermi transition `w_f * (T_minus * R_mid * T_minus) * v_i` vanishes identically.
-/
theorem zero_fermi_2nu_of_isospin_symmetry {A : Type*} [Ring A] [Algebra ℝ A]
    (T_sq T_minus R_mid w_f v_i : A) (lam_i lam_f : ℝ)
    (hT_minus : T_sq * T_minus = T_minus * T_sq)
    (hT_Rmid : T_sq * R_mid = R_mid * T_sq)
    (h_vi : T_sq * v_i = lam_i • v_i)
    (h_wf : w_f * T_sq = lam_f • w_f)
    (h_diff : lam_f ≠ lam_i) :
    w_f * (T_minus * R_mid * T_minus) * v_i = 0 := by
  set X : A := w_f * (T_minus * R_mid * T_minus) * v_i
  have hleft : w_f * T_sq * (T_minus * R_mid * T_minus) * v_i = lam_f • X := by
    rw [h_wf]
    simp only [X, Algebra.smul_mul_assoc]
  have hright : w_f * T_sq * (T_minus * R_mid * T_minus) * v_i = lam_i • X := by
    calc w_f * T_sq * (T_minus * R_mid * T_minus) * v_i
        = w_f * ((T_sq * T_minus) * R_mid * T_minus) * v_i := by noncomm_ring
      _ = w_f * (T_minus * (T_sq * R_mid) * T_minus) * v_i := by rw [hT_minus]; noncomm_ring
      _ = w_f * (T_minus * R_mid * (T_sq * T_minus)) * v_i := by rw [hT_Rmid]; noncomm_ring
      _ = w_f * (T_minus * R_mid * T_minus) * (T_sq * v_i) := by rw [hT_minus]; noncomm_ring
      _ = lam_i • X := by rw [h_vi]; simp only [X, Algebra.mul_smul_comm]
  have hzero : (lam_f - lam_i) • X = 0 := by
    rw [sub_smul, ← hleft, ← hright, sub_self]
  have hne : lam_f - lam_i ≠ 0 := sub_ne_zero.mpr h_diff
  calc X = (1 : ℝ) • X := (one_smul ℝ X).symm
    _ = ((lam_f - lam_i)⁻¹ * (lam_f - lam_i)) • X := by rw [inv_mul_cancel₀ hne]
    _ = (lam_f - lam_i)⁻¹ • ((lam_f - lam_i) • X) := by rw [mul_smul]
    _ = 0 := by rw [hzero, smul_zero]

/-- Specialization to `⁷⁶Ge(T_i = 6) → ⁷⁶Se(T_f = 4)` (`λ_i = 42`, `λ_f = 20`) + `M_T^{2ν} = 0` ⇒ `M^{2ν} = M_{GT}^{2ν}`. -/
theorem ge76_2nu_fermi_vanishes_and_totalNME_eq_GT {A : Type*} [Ring A] [Algebra ℝ A]
    (T_sq T_minus R_mid w_f v_i : A)
    (hT_minus : T_sq * T_minus = T_minus * T_sq)
    (hT_Rmid : T_sq * R_mid = R_mid * T_sq)
    (h_vi : T_sq * v_i = ((6 : ℝ) * (6 + 1)) • v_i)
    (h_wf : w_f * T_sq = ((4 : ℝ) * (4 + 1)) • w_f)
    (gA gV M_GT_2nu M_F_2nu : ℝ)
    (hF_val : M_F_2nu = 0) :
    w_f * (T_minus * R_mid * T_minus) * v_i = 0 ∧
    totalNME gA gV M_GT_2nu M_F_2nu 0 = M_GT_2nu :=
  ⟨zero_fermi_2nu_of_isospin_symmetry T_sq T_minus R_mid w_f v_i
      ((6 : ℝ) * (6 + 1)) ((4 : ℝ) * (4 + 1)) hT_minus hT_Rmid h_vi h_wf (by norm_num),
   totalNME_2nu_limit gA gV M_GT_2nu M_F_2nu 0 hF_val rfl⟩

/--
**Dirac vs. Majorana `0νββ` Selection Rule:**
If a state/amplitude `M` carries lepton-number charge `2` (`L_op * M - M * L_op = 2 * M`)
while lepton number is conserved (`L_op * M = M * L_op`), then `2 * M = 0`.
-/
theorem zeroNuBB_forbidden_of_lepton_conservation {A : Type*} [Ring A] (L_op M : A)
    (h_charge : L_op * M - M * L_op = 2 * M)
    (h_cons : L_op * M = M * L_op) :
    2 * M = 0 := by
  calc 2 * M = L_op * M - M * L_op := h_charge.symm
    _ = 0 := by rw [h_cons, sub_self]

/-- Non-zero `Matrix (Fin 2) (Fin 2) ℝ` witness of a `ΔL = 2` operator (`[L_op, M] = 2 * M ≠ 0`). -/
theorem lepton_number_majorana_matrix_witness :
    ∃ L_op M : Matrix (Fin 2) (Fin 2) ℝ,
      L_op * M - M * L_op = 2 * M ∧ 2 * M ≠ 0 ∧ L_op * M ≠ M * L_op := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 0, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.ofNat_apply]; norm_num
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [Matrix.mul_apply, Matrix.ofNat_apply] at h01
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

end FermiSuppressionAndLeptonSelection

section ConstructiveMatrixWitnesses

/-- Concrete 3-sector `TripotentFrame` modeling `⁷⁶Ge (Pm) → ⁷⁶As (P0) → ⁷⁶Se (Pp)`. -/
def geAsSeTripotentFrame : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-trivial `gradeP1 * P0 * gradeP1 = gradeP2 ≠ 0` & non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem tripotent_3x3_noncomm_witness :
    let GT : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    geAsSeTripotentFrame.gradeP1 GT * geAsSeTripotentFrame.P0 * geAsSeTripotentFrame.gradeP1 GT ≠ 0 ∧
    geAsSeTripotentFrame.gradeP1 GT * geAsSeTripotentFrame.gradeM1 GTᵀ ≠
      geAsSeTripotentFrame.gradeM1 GTᵀ * geAsSeTripotentFrame.gradeP1 GT := by
  intro GT
  refine ⟨?_, ?_⟩
  · intro h
    have h02 := congr_fun (congr_fun h 0) 2
    simp [geAsSeTripotentFrame, TripotentFrame.gradeP1, TripotentFrame.P0,
      GT, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply, Fin.sum_univ_three] at h02
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [geAsSeTripotentFrame, TripotentFrame.gradeP1, TripotentFrame.gradeM1,
      TripotentFrame.P0, GT, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply,
      Fin.sum_univ_three] at h00

/-- Existential non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem tripotent_3x3_matrix_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  let GT : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  exact ⟨geAsSeTripotentFrame.gradeP1 GT, geAsSeTripotentFrame.gradeM1 GTᵀ,
    tripotent_3x3_noncomm_witness.2⟩

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (`[τ_bp, τ_bm] ≠ 0`). -/
theorem isospin_2x2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨isospinMatrix2x2.τ_bp, isospinMatrix2x2.τ_bm, isospinMatrix2x2_nontrivial.2⟩

/-- Non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ` (`σ₁x * σ₁z ≠ σ₁z * σ₁x`). -/
theorem two_spin_4x4_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨σ₁x, σ₁z, ?_⟩
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  simp [σ₁x, σ₁z, Matrix.mul_apply, Fin.sum_univ_four] at h02
  norm_num at h02

end ConstructiveMatrixWitnesses

section SpectralTwoNuNME

private lemma gradeP2_add {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    F.gradeP2 (X + Y) = F.gradeP2 X + F.gradeP2 Y := by
  unfold TripotentFrame.gradeP2
  noncomm_ring

private lemma gradeP2_sub {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    F.gradeP2 (X - Y) = F.gradeP2 X - F.gradeP2 Y := by
  unfold TripotentFrame.gradeP2
  noncomm_ring

private lemma gradeP2_smul {A : Type*} [Ring A] [Algebra ℝ A]
    (F : TripotentFrame A) (r : ℝ) (X : A) :
    F.gradeP2 (r • X) = r • F.gradeP2 X := by
  unfold TripotentFrame.gradeP2
  rw [mul_smul_comm, smul_mul_assoc]

private lemma gradeP2_sum {ι : Type*} {A : Type*} [Ring A]
    (F : TripotentFrame A) (s : Finset ι) (f : ι → A) :
    F.gradeP2 (∑ n ∈ s, f n) = ∑ n ∈ s, F.gradeP2 (f n) := by
  unfold TripotentFrame.gradeP2
  rw [Finset.mul_sum, Finset.sum_mul]

/--
**Asymmetric `2νββ` Resolvent Chaining (`gradeP1 * (P0 R_mid P0) * gradeP1 = gradeP2`):**
Generalizes `twoNuBB_resolvent_eq_gradeP2` to distinct left/right transition operators `GT_L, GT_R`.
-/
theorem twoNuBB_asym_resolvent_eq_gradeP2 {A : Type*} [Ring A]
    (F : TripotentFrame A) (GT_L R_mid GT_R : A) :
    F.gradeP1 GT_L * (F.P0 * R_mid * F.P0) * F.gradeP1 GT_R =
      F.gradeP2 (GT_L * (F.P0 * R_mid * F.P0) * GT_R) := by
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
  calc (F.Pp * GT_L * F.P0 + F.P0 * GT_L * F.Pm) * (F.P0 * R_mid * F.P0) *
          (F.Pp * GT_R * F.P0 + F.P0 * GT_R * F.Pm)
      = F.Pp * GT_L * (F.P0 * F.P0) * R_mid * (F.P0 * F.Pp) * GT_R * F.P0 +
        F.Pp * GT_L * (F.P0 * F.P0) * R_mid * (F.P0 * F.P0) * GT_R * F.Pm +
        F.P0 * GT_L * (F.Pm * F.P0) * R_mid * (F.P0 * F.Pp) * GT_R * F.P0 +
        F.P0 * GT_L * (F.Pm * F.P0) * R_mid * (F.P0 * F.P0) * GT_R * F.Pm := by noncomm_ring
    _ = F.Pp * (GT_L * (F.P0 * R_mid * F.P0) * GT_R) * F.Pm := by
        rw [F.P0_idem, F.P0_Pp, F.Pm_P0]; noncomm_ring

/--
**Microscopic `2νββ` Spectral-Sum Nuclear Matrix Element (`M^{2ν}`):**
Weighted sum `∑ n ∈ s, (ΔE n)⁻¹ • M n` over intermediate `1⁺` states `n ∈ s`.
-/
noncomputable def twoNuNME {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (ΔE : ι → ℝ) (M : ι → E) : E :=
  ∑ n ∈ s, (ΔE n)⁻¹ • M n

/--
**Closure-Approximated `M^{2ν}` (`(ΔE_bar)⁻¹ ∑ n ∈ s, M n`):**
Replaces state-dependent energy denominators `ΔE n` by a uniform closure energy `ΔE_bar`.
-/
noncomputable def twoNuClosureApprox {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (ΔE_bar : ℝ) (M : ι → E) : E :=
  ΔE_bar⁻¹ • ∑ n ∈ s, M n

/--
**`twoNuNME` Spectral `gradeP2` Collapse:**
Termwise `gradeP1 * P_n * gradeP1` weighted by `(ΔE n)⁻¹` over intermediate `P0`-sector
projectors `P_n n` equals `F.gradeP2` applied to the microscopic `twoNuNME` sum.
-/
theorem twoNuBB_spectral_twoNuNME_eq_gradeP2 {ι : Type*} {A : Type*}
    [Ring A] [Algebra ℝ A] (F : TripotentFrame A) (GT_L GT_R : A)
    (s : Finset ι) (ΔE : ι → ℝ) (P_n : ι → A)
    (hP_mid : ∀ n ∈ s, F.P0 * P_n n * F.P0 = P_n n) :
    twoNuNME s ΔE (fun n => F.gradeP1 GT_L * P_n n * F.gradeP1 GT_R) =
      F.gradeP2 (twoNuNME s ΔE (fun n => GT_L * P_n n * GT_R)) := by
  unfold twoNuNME
  rw [gradeP2_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [gradeP2_smul]
  congr 1
  calc F.gradeP1 GT_L * P_n n * F.gradeP1 GT_R
      = F.gradeP1 GT_L * (F.P0 * P_n n * F.P0) * F.gradeP1 GT_R := by rw [hP_mid n hn]
    _ = F.gradeP2 (GT_L * (F.P0 * P_n n * F.P0) * GT_R) :=
        twoNuBB_asym_resolvent_eq_gradeP2 F GT_L (P_n n) GT_R
    _ = F.gradeP2 (GT_L * P_n n * GT_R) := by rw [hP_mid n hn]

/--
**Spectral Resolvent `2νββ` Chaining (`R_mid = ∑ n, (ΔE n)⁻¹ • P_n`):**
Two `gradeP1` Gamow–Teller transitions sandwiching the spectral Green's function
`∑ n ∈ s, (ΔE n)⁻¹ • P_n n` collapse to `F.gradeP2 (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R))`.
-/
theorem twoNuBB_spectral_resolvent_eq_gradeP2 {ι : Type*} {A : Type*}
    [Ring A] [Algebra ℝ A] (F : TripotentFrame A) (GT_L GT_R : A)
    (s : Finset ι) (ΔE : ι → ℝ) (P_n : ι → A)
    (hP_mid : ∀ n ∈ s, F.P0 * P_n n * F.P0 = P_n n) :
    F.gradeP1 GT_L * (∑ n ∈ s, (ΔE n)⁻¹ • P_n n) * F.gradeP1 GT_R =
      F.gradeP2 (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)) := by
  calc F.gradeP1 GT_L * (∑ n ∈ s, (ΔE n)⁻¹ • P_n n) * F.gradeP1 GT_R
      = ∑ n ∈ s, (ΔE n)⁻¹ • (F.gradeP1 GT_L * P_n n * F.gradeP1 GT_R) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro n _
          rw [mul_smul_comm, smul_mul_assoc]
    _ = F.gradeP2 (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)) :=
          twoNuBB_spectral_twoNuNME_eq_gradeP2 F GT_L GT_R s ΔE P_n hP_mid

/--
**Exact `M^{2ν}` vs. Closure-Approximation Difference Identity:**
For nonzero `ΔE n` (`n ∈ s`) and `ΔE_bar ≠ 0`,
`twoNuNME s ΔE M - twoNuClosureApprox s ΔE_bar M = ∑ n ∈ s, ((ΔE_bar - ΔE n) / (ΔE n * ΔE_bar)) • M n`.
-/
theorem twoNuNME_sub_closure_eq {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (ΔE : ι → ℝ) (ΔE_bar : ℝ) (M : ι → E)
    (hΔE : ∀ n ∈ s, ΔE n ≠ 0) (hbar : ΔE_bar ≠ 0) :
    twoNuNME s ΔE M - twoNuClosureApprox s ΔE_bar M =
      ∑ n ∈ s, ((ΔE_bar - ΔE n) / (ΔE n * ΔE_bar)) • M n := by
  unfold twoNuNME twoNuClosureApprox
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [← sub_smul]
  congr 1
  have hne : ΔE n ≠ 0 := hΔE n hn
  field_simp [hne, hbar]

end SpectralTwoNuNME

section ZeroNuNMEAndNeutrinoPotential

/--
**Neutrinoless Double-Beta Nuclear Matrix Element (`M^{0ν}`):**
Standard decomposition `M^{0ν} = M_{GT} - (g_V / g_A)² M_F + M_T` over any `ℝ`-module `E`.
-/
noncomputable def zeroNuNME {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gV gA : ℝ) (M_GT M_F M_T : E) : E :=
  M_GT - ((gV / gA) ^ 2) • M_F + M_T

/--
**Neutrino-Potential Fermi + Gamow–Teller + Tensor Split:**
Decomposes the two-body `0νββ` transition operator into `H_F + H_GT + H_T`.
-/
def neutrinoPotentialSplit {E : Type*} [AddCommGroup E] (H_F H_GT H_T : E) : E :=
  H_F + H_GT + H_T

/-- **`TripotentFrame.gradeP2` Equivariance of `M^{0ν}`:** -/
theorem zeroNuNME_gradeP2 {A : Type*} [Ring A] [Algebra ℝ A]
    (F : TripotentFrame A) (gV gA : ℝ) (M_GT M_F M_T : A) :
    F.gradeP2 (zeroNuNME gV gA M_GT M_F M_T) =
      zeroNuNME gV gA (F.gradeP2 M_GT) (F.gradeP2 M_F) (F.gradeP2 M_T) := by
  unfold zeroNuNME
  rw [gradeP2_add, gradeP2_sub, gradeP2_smul]

/-- **`TripotentFrame.gradeP2` Additivity on the Neutrino-Potential `F + GT + T` Split:** -/
theorem neutrinoPotentialSplit_gradeP2 {A : Type*} [Ring A]
    (F : TripotentFrame A) (H_F H_GT H_T : A) :
    F.gradeP2 (neutrinoPotentialSplit H_F H_GT H_T) =
      F.gradeP2 H_F + F.gradeP2 H_GT + F.gradeP2 H_T := by
  unfold neutrinoPotentialSplit
  rw [gradeP2_add, gradeP2_add]

/--
**`g_A`-Quenching Shift Identity for `M^{0ν}`:**
Changing the axial-vector coupling from `gA₁` to `gA₂` shifts `zeroNuNME` purely along `M_F`.
-/
theorem zeroNuNME_gA_quenching_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gV gA₁ gA₂ : ℝ) (M_GT M_F M_T : E) :
    zeroNuNME gV gA₁ M_GT M_F M_T - zeroNuNME gV gA₂ M_GT M_F M_T =
      ((gV / gA₂) ^ 2 - (gV / gA₁) ^ 2) • M_F := by
  unfold zeroNuNME
  calc M_GT - ((gV / gA₁) ^ 2) • M_F + M_T - (M_GT - ((gV / gA₂) ^ 2) • M_F + M_T)
      = ((gV / gA₂) ^ 2) • M_F - ((gV / gA₁) ^ 2) • M_F := by abel
    _ = ((gV / gA₂) ^ 2 - (gV / gA₁) ^ 2) • M_F := (sub_smul _ _ _).symm

/-- **Norm Triangle Bound for `M^{0ν}`:** -/
theorem norm_zeroNuNME_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gV gA : ℝ) (M_GT M_F M_T : E) :
    ‖zeroNuNME gV gA M_GT M_F M_T‖ ≤ ‖M_GT‖ + (gV / gA) ^ 2 * ‖M_F‖ + ‖M_T‖ := by
  unfold zeroNuNME
  have h1 : ‖M_GT - ((gV / gA) ^ 2) • M_F + M_T‖ ≤
      ‖M_GT - ((gV / gA) ^ 2) • M_F‖ + ‖M_T‖ := norm_add_le _ _
  have h2 : ‖M_GT - ((gV / gA) ^ 2) • M_F‖ ≤
      ‖M_GT‖ + ‖((gV / gA) ^ 2) • M_F‖ := norm_sub_le _ _
  have h3 : ‖((gV / gA) ^ 2) • M_F‖ = (gV / gA) ^ 2 * ‖M_F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

/-- **Norm Triangle Bound for the Neutrino-Potential `F + GT + T` Split:** -/
theorem norm_neutrinoPotentialSplit_le {E : Type*} [NormedAddCommGroup E]
    (H_F H_GT H_T : E) :
    ‖neutrinoPotentialSplit H_F H_GT H_T‖ ≤ ‖H_F‖ + ‖H_GT‖ + ‖H_T‖ := by
  unfold neutrinoPotentialSplit
  have h1 : ‖H_F + H_GT + H_T‖ ≤ ‖H_F + H_GT‖ + ‖H_T‖ := norm_add_le _ _
  have h2 : ‖H_F + H_GT‖ ≤ ‖H_F‖ + ‖H_GT‖ := norm_add_le _ _
  linarith

/-- **Directional Spin Operator `σ · r̂`:** -/
def dirSpin {A : Type*} [Ring A] [Algebra ℝ A] (σ : Fin 3 → A) (rhat : Fin 3 → ℝ) : A :=
  ∑ i : Fin 3, rhat i • σ i

/-- **Two-Nucleon Spin Dot Product `σ₁ · σ₂`:** -/
def spinDot {A : Type*} [Ring A] (σ₁ σ₂ : Fin 3 → A) : A :=
  ∑ i : Fin 3, σ₁ i * σ₂ i

/-- **Rank-2 Two-Nucleon Tensor Operator `S₁₂ = 3 (σ₁·r̂)(σ₂·r̂) - (σ₁·σ₂)`:** -/
def tensorS12 {A : Type*} [Ring A] [Algebra ℝ A]
    (σ₁ σ₂ : Fin 3 → A) (rhat : Fin 3 → ℝ) : A :=
  3 * (dirSpin σ₁ rhat * dirSpin σ₂ rhat) - spinDot σ₁ σ₂

private lemma pauli_sq_eq_one {A : Type*} [Ring A] [Algebra ℝ A]
    (σ : Fin 3 → A)
    (hσ : ∀ i j : Fin 3, σ i * σ j + σ j * σ i = if i = j then 2 else 0)
    (i : Fin 3) : σ i * σ i = 1 := by
  have h2 : (2 : ℝ) • (σ i * σ i) = (2 : ℝ) • (1 : A) := by
    have hii := hσ i i
    simp only [↓reduceIte] at hii
    calc (2 : ℝ) • (σ i * σ i) = σ i * σ i + σ i * σ i := two_smul ℝ (σ i * σ i)
      _ = 2 := hii
      _ = 1 + 1 := one_add_one_eq_two.symm
      _ = (2 : ℝ) • (1 : A) := (two_smul ℝ (1 : A)).symm
  have h := congrArg (fun x : A => (2 : ℝ)⁻¹ • x) h2
  simpa [smul_smul] using h

private lemma pauli_anticomm {A : Type*} [Ring A]
    (σ : Fin 3 → A)
    (hσ : ∀ i j : Fin 3, σ i * σ j + σ j * σ i = if i = j then 2 else 0)
    {i j : Fin 3} (hij : i ≠ j) : σ j * σ i = -(σ i * σ j) := by
  have h := hσ i j
  simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma smul_mul_smul_eq {A : Type*} [Ring A] [Algebra ℝ A]
    (a b : ℝ) (x y : A) : (a • x) * (b • y) = (a * b) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/--
**Directional Pauli Identity `(σ · r̂)² = 1`:**
For Clifford/Pauli generators satisfying `{σᵢ, σⱼ} = 2 δ_{ij}` and unit vector `∑ i, r̂ᵢ² = 1`,
`(σ · r̂)² = 1`.
-/
theorem dirSpin_sq_eq_one {A : Type*} [Ring A] [Algebra ℝ A]
    (σ : Fin 3 → A) (rhat : Fin 3 → ℝ)
    (hσ : ∀ i j : Fin 3, σ i * σ j + σ j * σ i = if i = j then 2 else 0)
    (hrhat : ∑ i : Fin 3, (rhat i) ^ 2 = 1) :
    dirSpin σ rhat * dirSpin σ rhat = 1 := by
  have h0 : σ 0 * σ 0 = 1 := pauli_sq_eq_one σ hσ 0
  have h1 : σ 1 * σ 1 = 1 := pauli_sq_eq_one σ hσ 1
  have h2 : σ 2 * σ 2 = 1 := pauli_sq_eq_one σ hσ 2
  have h10 : σ 1 * σ 0 = -(σ 0 * σ 1) := pauli_anticomm σ hσ (by decide : (0 : Fin 3) ≠ 1)
  have h20 : σ 2 * σ 0 = -(σ 0 * σ 2) := pauli_anticomm σ hσ (by decide : (0 : Fin 3) ≠ 2)
  have h21 : σ 2 * σ 1 = -(σ 1 * σ 2) := pauli_anticomm σ hσ (by decide : (1 : Fin 3) ≠ 2)
  have hr : rhat 0 * rhat 0 + rhat 1 * rhat 1 + rhat 2 * rhat 2 = 1 := by
    simpa [Fin.sum_univ_three, sq, add_assoc] using hrhat
  unfold dirSpin
  rw [Fin.sum_univ_three]
  calc (rhat 0 • σ 0 + rhat 1 • σ 1 + rhat 2 • σ 2) *
          (rhat 0 • σ 0 + rhat 1 • σ 1 + rhat 2 • σ 2)
      = (rhat 0 * rhat 0) • (σ 0 * σ 0) + (rhat 0 * rhat 1) • (σ 0 * σ 1) +
          (rhat 0 * rhat 2) • (σ 0 * σ 2) +
        ((rhat 1 * rhat 0) • (σ 1 * σ 0) + (rhat 1 * rhat 1) • (σ 1 * σ 1) +
          (rhat 1 * rhat 2) • (σ 1 * σ 2)) +
        ((rhat 2 * rhat 0) • (σ 2 * σ 0) + (rhat 2 * rhat 1) • (σ 2 * σ 1) +
          (rhat 2 * rhat 2) • (σ 2 * σ 2)) := by
          simp only [add_mul, mul_add, smul_mul_smul_eq, add_assoc]
          abel
    _ = (rhat 0 * rhat 0) • (1 : A) + (rhat 1 * rhat 1) • (1 : A) +
          (rhat 2 * rhat 2) • (1 : A) := by
          rw [h0, h1, h2, h10, h20, h21]
          simp only [smul_neg, mul_comm (rhat 1) (rhat 0), mul_comm (rhat 2) (rhat 0),
            mul_comm (rhat 2) (rhat 1)]
          abel
    _ = (rhat 0 * rhat 0 + rhat 1 * rhat 1 + rhat 2 * rhat 2) • (1 : A) := by
          rw [← add_smul, ← add_smul]
    _ = 1 := by rw [hr, one_smul]

/--
**Isotropic Rank-2 Tracelessness of `S₁₂`:**
Averaging `3 (σ₁ k)(σ₂ k) - (σ₁ · σ₂)` over the three spatial axes `k : Fin 3` vanishes identically.
-/
theorem tensorS12_isotropic_average_zero {A : Type*} [Ring A] (σ₁ σ₂ : Fin 3 → A) :
    (∑ k : Fin 3, (3 * (σ₁ k * σ₂ k) - spinDot σ₁ σ₂)) = 0 := by
  have h1 : (∑ k : Fin 3, 3 * (σ₁ k * σ₂ k)) = 3 * spinDot σ₁ σ₂ := by
    rw [← Finset.mul_sum]
    rfl
  have h2 : (∑ _k : Fin 3, spinDot σ₁ σ₂) = 3 * spinDot σ₁ σ₂ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_cast
  rw [Finset.sum_sub_distrib, h1, h2, sub_self]

/--
**Spin-Singlet Annihilation by the Tensor Operator `S₁₂`:**
Any state/operator `ψ` in the spin-singlet sector (`(σ₁ i + σ₂ i) * ψ = 0` for all `i`)
is annihilated by `tensorS12 σ₁ σ₂ rhat`.
-/
theorem tensorS12_annihilates_singlet {A : Type*} [Ring A] [Algebra ℝ A]
    (σ₁ σ₂ : Fin 3 → A) (rhat : Fin 3 → ℝ) (ψ : A)
    (hσ₁_anticomm : ∀ i j : Fin 3, σ₁ i * σ₁ j + σ₁ j * σ₁ i = if i = j then 2 else 0)
    (hσ₂_anticomm : ∀ i j : Fin 3, σ₂ i * σ₂ j + σ₂ j * σ₂ i = if i = j then 2 else 0)
    (hcomm : ∀ i j : Fin 3, σ₁ i * σ₂ j = σ₂ j * σ₁ i)
    (hrhat : ∑ i : Fin 3, (rhat i) ^ 2 = 1)
    (h_singlet : ∀ i : Fin 3, (σ₁ i + σ₂ i) * ψ = 0) :
    tensorS12 σ₁ σ₂ rhat * ψ = 0 := by
  have h1_psi : ∀ i : Fin 3, σ₁ i * ψ = -(σ₂ i * ψ) := fun i => by
    have h := h_singlet i
    rw [add_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2_psi : ∀ i : Fin 3, σ₂ i * ψ = -(σ₁ i * ψ) := fun i => by
    have h := h_singlet i
    rw [add_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  have h_dir_comm : dirSpin σ₁ rhat * dirSpin σ₂ rhat = dirSpin σ₂ rhat * dirSpin σ₁ rhat := by
    unfold dirSpin
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_smul_eq, smul_mul_smul_eq, mul_comm (rhat i) (rhat j), hcomm i j]
  have h_dir1_psi : dirSpin σ₁ rhat * ψ = -(dirSpin σ₂ rhat * ψ) := by
    unfold dirSpin
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_mul_assoc, smul_mul_assoc, h1_psi i, smul_neg]
  have h_dir_prod : (dirSpin σ₁ rhat * dirSpin σ₂ rhat) * ψ = -ψ := by
    calc (dirSpin σ₁ rhat * dirSpin σ₂ rhat) * ψ
        = (dirSpin σ₂ rhat * dirSpin σ₁ rhat) * ψ := by rw [h_dir_comm]
      _ = dirSpin σ₂ rhat * (dirSpin σ₁ rhat * ψ) := mul_assoc _ _ _
      _ = dirSpin σ₂ rhat * (-(dirSpin σ₂ rhat * ψ)) := by rw [h_dir1_psi]
      _ = -((dirSpin σ₂ rhat * dirSpin σ₂ rhat) * ψ) := by noncomm_ring
      _ = -(1 * ψ) := by rw [dirSpin_sq_eq_one σ₂ rhat hσ₂_anticomm hrhat]
      _ = -ψ := by rw [one_mul]
  have h_dot : spinDot σ₁ σ₂ * ψ = -(3 * ψ) := by
    calc spinDot σ₁ σ₂ * ψ
        = ∑ i : Fin 3, σ₁ i * (σ₂ i * ψ) := by
            unfold spinDot
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            exact mul_assoc _ _ _
      _ = ∑ i : Fin 3, -((σ₁ i * σ₁ i) * ψ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [h2_psi i]
            noncomm_ring
      _ = ∑ _i : Fin 3, -ψ := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [pauli_sq_eq_one σ₁ hσ₁_anticomm i, one_mul]
      _ = -(3 * ψ) := by
            simp only [Fin.sum_univ_three]
            noncomm_ring
  unfold tensorS12
  rw [sub_mul, mul_assoc 3 _ ψ, h_dir_prod, h_dot]
  noncomm_ring

end ZeroNuNMEAndNeutrinoPotential

section ClosureEnergyBounds

/--
**Spectral-Gap Norm Bound for `M^{2ν}`:**
If `0 < ΔE_min ≤ ΔE n` for every `n ∈ s`, then `‖twoNuNME s ΔE M‖ ≤ (∑ n ∈ s, ‖M n‖) / ΔE_min`.
-/
theorem norm_twoNuNME_le_sum_div {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (ΔE : ι → ℝ) (M : ι → E) (ΔE_min : ℝ)
    (hmin_pos : 0 < ΔE_min) (hΔE : ∀ n ∈ s, ΔE_min ≤ ΔE n) :
    ‖twoNuNME s ΔE M‖ ≤ (∑ n ∈ s, ‖M n‖) / ΔE_min := by
  unfold twoNuNME
  calc ‖∑ n ∈ s, (ΔE n)⁻¹ • M n‖
      ≤ ∑ n ∈ s, ‖(ΔE n)⁻¹ • M n‖ := norm_sum_le s _
    _ ≤ ∑ n ∈ s, ΔE_min⁻¹ * ‖M n‖ := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hΔEn_le : ΔE_min ≤ ΔE n := hΔE n hn
        have hΔEn_pos : 0 < ΔE n := lt_of_lt_of_le hmin_pos hΔEn_le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hΔEn_pos.le)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos hΔEn_le) (norm_nonneg (M n))
    _ = (∑ n ∈ s, ‖M n‖) / ΔE_min := by
        rw [← Finset.mul_sum, div_eq_inv_mul]

/--
**Closure-Approximation Error Bound for `M^{2ν}`:**
If `0 < ΔE_min ≤ ΔE n`, `0 < ΔE_bar`, and `|ΔE n - ΔE_bar| ≤ δ` for all `n ∈ s`, then
`‖twoNuNME s ΔE M - twoNuClosureApprox s ΔE_bar M‖ ≤ (δ / (ΔE_min * ΔE_bar)) * ∑ n ∈ s, ‖M n‖`.
-/
theorem norm_twoNuNME_sub_closure_le {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (ΔE : ι → ℝ) (ΔE_bar ΔE_min δ : ℝ) (M : ι → E)
    (hmin_pos : 0 < ΔE_min) (hbar_pos : 0 < ΔE_bar)
    (hΔE : ∀ n ∈ s, ΔE_min ≤ ΔE n) (hδ : ∀ n ∈ s, |ΔE n - ΔE_bar| ≤ δ) :
    ‖twoNuNME s ΔE M - twoNuClosureApprox s ΔE_bar M‖ ≤
      (δ / (ΔE_min * ΔE_bar)) * ∑ n ∈ s, ‖M n‖ := by
  have hΔE_ne : ∀ n ∈ s, ΔE n ≠ 0 := fun n hn => (lt_of_lt_of_le hmin_pos (hΔE n hn)).ne'
  rw [twoNuNME_sub_closure_eq s ΔE ΔE_bar M hΔE_ne hbar_pos.ne']
  calc ‖∑ n ∈ s, ((ΔE_bar - ΔE n) / (ΔE n * ΔE_bar)) • M n‖
      ≤ ∑ n ∈ s, ‖((ΔE_bar - ΔE n) / (ΔE n * ΔE_bar)) • M n‖ := norm_sum_le s _
    _ ≤ ∑ n ∈ s, (δ / (ΔE_min * ΔE_bar)) * ‖M n‖ := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hΔEn_le : ΔE_min ≤ ΔE n := hΔE n hn
        have hΔEn_pos : 0 < ΔE n := lt_of_lt_of_le hmin_pos hΔEn_le
        have h_den_pos : 0 < ΔE n * ΔE_bar := mul_pos hΔEn_pos hbar_pos
        have h_min_den_pos : 0 < ΔE_min * ΔE_bar := mul_pos hmin_pos hbar_pos
        have h_abs : |ΔE_bar - ΔE n| ≤ δ := by
          rw [abs_sub_comm]
          exact hδ n hn
        have h_δ_nonneg : 0 ≤ δ := (abs_nonneg _).trans h_abs
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h_den_pos]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ h_δ_nonneg h_abs h_min_den_pos
            (mul_le_mul_of_nonneg_right hΔEn_le hbar_pos.le))
          (norm_nonneg (M n))
    _ = (δ / (ΔE_min * ΔE_bar)) * ∑ n ∈ s, ‖M n‖ := by
        rw [← Finset.mul_sum]

/--
**Two-Sided Closure-Energy Enclosure for Nonnegative Spectral Weights:**
If `0 ≤ w n` and `0 < ΔE_min ≤ ΔE n ≤ ΔE_max` for all `n ∈ s`, then
`(∑ n ∈ s, w n) / ΔE_max ≤ ∑ n ∈ s, w n / ΔE n ≤ (∑ n ∈ s, w n) / ΔE_min`.
-/
theorem twoNuNME_real_enclosure {ι : Type*} (s : Finset ι)
    (ΔE : ι → ℝ) (w : ι → ℝ) (ΔE_min ΔE_max : ℝ)
    (hmin_pos : 0 < ΔE_min)
    (h_bounds : ∀ n ∈ s, ΔE_min ≤ ΔE n ∧ ΔE n ≤ ΔE_max)
    (hw : ∀ n ∈ s, 0 ≤ w n) :
    (∑ n ∈ s, w n) / ΔE_max ≤ (∑ n ∈ s, w n / ΔE n) ∧
      (∑ n ∈ s, w n / ΔE n) ≤ (∑ n ∈ s, w n) / ΔE_min := by
  constructor
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hΔEn_pos : 0 < ΔE n := lt_of_lt_of_le hmin_pos (h_bounds n hn).1
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hw n hn) hΔEn_pos (h_bounds n hn).2
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hw n hn) hmin_pos (h_bounds n hn).1

/--
**Normed-Ring `TripotentFrame` Resolvent Bound for `M^{2ν}`:**
Combines `twoNuBB_spectral_resolvent_eq_gradeP2` with Banach-algebra submultiplicativity
and the spectral-gap norm bound.
-/
theorem norm_twoNuBB_tripotent_resolvent_le {ι : Type*} {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] (F : TripotentFrame A)
    (GT_L GT_R : A) (s : Finset ι) (ΔE : ι → ℝ) (P_n : ι → A) (ΔE_min : ℝ)
    (hmin_pos : 0 < ΔE_min) (hΔE : ∀ n ∈ s, ΔE_min ≤ ΔE n)
    (hP_mid : ∀ n ∈ s, F.P0 * P_n n * F.P0 = P_n n) :
    ‖F.gradeP1 GT_L * (∑ n ∈ s, (ΔE n)⁻¹ • P_n n) * F.gradeP1 GT_R‖ ≤
      (‖F.Pp‖ * ‖F.Pm‖ * (∑ n ∈ s, ‖GT_L * P_n n * GT_R‖)) / ΔE_min := by
  rw [twoNuBB_spectral_resolvent_eq_gradeP2 F GT_L GT_R s ΔE P_n hP_mid]
  unfold TripotentFrame.gradeP2
  have h_mul : ‖F.Pp * (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)) * F.Pm‖ ≤
      ‖F.Pp‖ * ‖F.Pm‖ * ‖twoNuNME s ΔE (fun n => GT_L * P_n n * GT_R)‖ := by
    calc ‖F.Pp * (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)) * F.Pm‖
        ≤ ‖F.Pp * (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R))‖ * ‖F.Pm‖ := norm_mul_le _ _
      _ ≤ (‖F.Pp‖ * ‖∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)‖) * ‖F.Pm‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg F.Pm)
      _ = ‖F.Pp‖ * ‖F.Pm‖ * ‖twoNuNME s ΔE (fun n => GT_L * P_n n * GT_R)‖ := by
          unfold twoNuNME; ring
  have h_sum := norm_twoNuNME_le_sum_div s ΔE (fun n => GT_L * P_n n * GT_R) ΔE_min hmin_pos hΔE
  have h_nonneg : 0 ≤ ‖F.Pp‖ * ‖F.Pm‖ := mul_nonneg (norm_nonneg F.Pp) (norm_nonneg F.Pm)
  calc ‖F.Pp * (∑ n ∈ s, (ΔE n)⁻¹ • (GT_L * P_n n * GT_R)) * F.Pm‖
      ≤ ‖F.Pp‖ * ‖F.Pm‖ * ‖twoNuNME s ΔE (fun n => GT_L * P_n n * GT_R)‖ := h_mul
    _ ≤ ‖F.Pp‖ * ‖F.Pm‖ * ((∑ n ∈ s, ‖GT_L * P_n n * GT_R‖) / ΔE_min) :=
        mul_le_mul_of_nonneg_left h_sum h_nonneg
    _ = (‖F.Pp‖ * ‖F.Pm‖ * (∑ n ∈ s, ‖GT_L * P_n n * GT_R‖)) / ΔE_min := by
        rw [mul_div_assoc']

end ClosureEnergyBounds

end InfoGeometry.Nuclear.DoubleBetaGamowTellerTripotentBridge
