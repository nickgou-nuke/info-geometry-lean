/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.DrazinCommutant
import InfoGeometry.PureMath.LangerDefinitizableIndexBound
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Langer Definitizability, Emergent Core Bivector, and Rotor-Shear Decomposition

Pure-mathematics formalization of:
1. Real Langer definitizability for an `ω`-skew endomorphism `A_dyn` and `B := -(A_dyn ^ 2)`
   without scalar `i`:
   - `realLangerPolyForm` and `real_langer_poly_form_symm`;
   - Order-1 definitizability (`p~(u) = 1`): `ω (A_dyn x) x ≥ 0` implies
     `ker(A_dyn ^ 3) = ker(A_dyn ^ 2)` and `B ^ 2 x = 0 → B x = 0`;
   - Gapped quadratic definitizability (`p~(u) = Ω_gap ^ 2 - u`):
     `ω (A_dyn ((Ω_gap ^ 2 • 1 + A_dyn ^ 2) x)) x ≥ 0` with `Ω_gap ≠ 0` preserves
     `ker(A_dyn ^ 3) = ker(A_dyn ^ 2)` and bounds oscillatory eigenvalues `μ ^ 2 ≤ Ω_gap ^ 2`;
   - Concrete `2 × 2` and `4 × 4` real matrix witnesses for both `p~(u) = 1` and `p~(u) = Ω_gap ^ 2 - u`.
2. Emergent real internal bivector `coreBivector aDyn sD := aDyn * sD`, core modulus
   `coreModulus aDyn sD := -(coreBivector aDyn sD * aDyn)`, and radical shear
   `radShear aDyn pCore := aDyn * (1 - pCore)`:
   - Signed power laws (`I_dyn ^ 2 = -pCore`, `I_dyn ^ 3 = -I_dyn`, `I_dyn ^ 4 = pCore`,
     `I_dyn ^ 5 = I_dyn`), core/radical annihilation, and `[aDyn, I_dyn] = 0`;
   - Core-modulus and radical-shear decoupling (`aDyn * pCore = I_dyn * |A_core|`,
     `[|A_core|, I_dyn] = 0`, `|A_core| * pCore = |A_core|`, `|A_core| * N_rad = 0`,
     `N_rad * |A_core| = 0`, `N_rad ^ 2 = 0` at index `≤ 1`).
3. Purely real rotor + parabolic shear exponential decomposition in any complete real normed algebra,
   with a `4 × 4` real matrix witness combining a `2 × 2` rotation block and a `2 × 2` index-2
   nilpotent shear block.
4. Real quadratic `S`-resolvent identity (`realQuadSResolvent`) for both `i0 = 1` and core-projected
   `i0 = pCore`.
5. Closed T16 non-commutativity witnesses on `Matrix (Fin 2) (Fin 2) ℝ` and
   `Matrix (Fin 4) (Fin 4) ℝ`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.RealLangerCoreBivector

open scoped Matrix Polynomial
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.DrazinCommutant
open InfoGeometry.PureMath.LangerDefinitizableIndexBound

-- ============================================================================
-- Section 1: Real Langer Definitizability for ω-Skew Generators
-- ============================================================================

section RealLangerSkew

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If `ω` is skew-symmetric and `A` is `ω`-skew, then `(x, y) ↦ ω (A x) y` is symmetric. -/
theorem skew_form_apply_symm
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (x y : V) : ω (A x) y = ω (A y) x := by
  calc
    ω (A x) y = -ω x (A y) := h_A_skew x y
    _ = -(-ω (A y) x) := by rw [h_skew x (A y)]
    _ = ω (A y) x := neg_neg _

/-- If `A` is `ω`-skew, then `B := -(A ^ 2)` is `ω`-self-adjoint. -/
theorem skew_neg_sq_self_adjoint
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (x y : V) : ω ((-(A ^ 2)) x) y = ω x ((-(A ^ 2)) y) := by
  calc
    ω ((-(A ^ 2)) x) y = ω (-(A (A x))) y := rfl
    _ = -ω (A (A x)) y := by simp
    _ = -(-ω (A x) (A y)) := by rw [h_A_skew (A x) y]
    _ = ω (A x) (A y) := neg_neg _
    _ = -ω x (A (A y)) := h_A_skew x (A y)
    _ = ω x (-(A (A y))) := by simp
    _ = ω x ((-(A ^ 2)) y) := rfl

/-- Powers of `-(A ^ 2)` remain `ω`-self-adjoint when `A` is `ω`-skew. -/
theorem skew_neg_sq_pow_self_adjoint
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y)) :
    ∀ (n : ℕ) (x y : V), ω (((-(A ^ 2)) ^ n) x) y = ω x (((-(A ^ 2)) ^ n) y) :=
  self_adjoint_pow ω (-(A ^ 2)) (skew_neg_sq_self_adjoint ω A h_A_skew)

/-- Any polynomial `p (-(A ^ 2))` is `ω`-self-adjoint when `A` is `ω`-skew. -/
theorem skew_poly_neg_sq_self_adjoint
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (p : ℝ[X]) (x y : V) :
    ω (Polynomial.aeval (-(A ^ 2)) p x) y = ω x (Polynomial.aeval (-(A ^ 2)) p y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply]
      rw [hp, hq]
  | monomial n a =>
      have hmon : ∀ z : V,
          Polynomial.aeval (-(A ^ 2)) (Polynomial.monomial n a) z =
            a • (((-(A ^ 2)) ^ n) z) := by
        intro z
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rfl
      rw [hmon x, hmon y]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [skew_neg_sq_pow_self_adjoint ω A h_A_skew n x y]

/-- `A` commutes with any polynomial `p (-(A ^ 2))`. -/
theorem end_comm_poly_neg_sq (A : V →ₗ[ℝ] V) (p : ℝ[X]) :
    A ∘ₗ Polynomial.aeval (-(A ^ 2)) p = Polynomial.aeval (-(A ^ 2)) p ∘ₗ A := by
  have hB : A * (-(A ^ 2)) = (-(A ^ 2)) * A := by
    rw [mul_neg, neg_mul, pow_two]
    simp only [mul_assoc]
  have hpow : ∀ n : ℕ, A * (-(A ^ 2)) ^ n = (-(A ^ 2)) ^ n * A :=
    fun n => ((show Commute A (-(A ^ 2)) from hB).pow_right n).eq
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
      rw [hp, hq]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
      show A * (a • (-(A ^ 2)) ^ n) = (a • (-(A ^ 2)) ^ n) * A
      rw [mul_smul_comm, smul_mul_assoc, hpow n]

/-- Real Langer polynomial bilinear form `(x, y) ↦ ω (A (p (-(A ^ 2)) x)) y`. -/
noncomputable def realLangerPolyForm
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V) (p : ℝ[X]) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ω.comp (A ∘ₗ Polynomial.aeval (-(A ^ 2)) p)

@[simp]
theorem real_langer_poly_form_apply
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V) (p : ℝ[X]) (x y : V) :
    realLangerPolyForm ω A p x y = ω (A (Polynomial.aeval (-(A ^ 2)) p x)) y :=
  rfl

/-- Symmetry of `realLangerPolyForm` for any skew form `ω` and `ω`-skew `A`. -/
theorem real_langer_poly_form_symm
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (p : ℝ[X]) (x y : V) :
    realLangerPolyForm ω A p x y = realLangerPolyForm ω A p y x := by
  rw [real_langer_poly_form_apply, real_langer_poly_form_apply]
  have hcomm := congrArg (fun T : V →ₗ[ℝ] V => T x) (end_comm_poly_neg_sq A p)
  calc
    ω (A (Polynomial.aeval (-(A ^ 2)) p x)) y
        = ω (Polynomial.aeval (-(A ^ 2)) p (A x)) y := by
            simpa [LinearMap.comp_apply] using congrArg (fun z => ω z y) hcomm
    _ = ω (A x) (Polynomial.aeval (-(A ^ 2)) p y) :=
          skew_poly_neg_sq_self_adjoint ω A h_A_skew p (A x) y
    _ = ω (A (Polynomial.aeval (-(A ^ 2)) p y)) x :=
          skew_form_apply_symm ω h_skew A h_A_skew x (Polynomial.aeval (-(A ^ 2)) p y)

/-- Direct evaluation of `realLangerPolyForm` for the order-1 polynomial `p~(u) = 1`. -/
theorem real_langer_order_one_form_nonneg
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V)
    (h_pos : ∀ x, 0 ≤ ω (A x) x) (x : V) :
    0 ≤ realLangerPolyForm ω A 1 x x := by
  simpa [realLangerPolyForm] using h_pos x

/-- Order-1 real Langer definitizability (`p~(u) = 1`):
    for a non-degenerate skew form `ω` and `ω`-skew `A` satisfying `∀ x, 0 ≤ ω (A x) x`,
    `ker(A ^ 3) ⊆ ker(A ^ 2)` and `B := -(A ^ 2)` has index `≤ 1` (`B ^ 2 x = 0 → B x = 0`),
    without requiring invertibility of `A`. -/
theorem real_langer_order_one_ker_stabilizes
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (h_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (h_pos : ∀ x, 0 ≤ ω (A x) x) :
    (∀ x, (A ^ 3) x = 0 → (A ^ 2) x = 0) ∧
      (∀ x, (((-(A ^ 2)) ^ 2) x = 0 → (-(A ^ 2)) x = 0)) := by
  have hA2_def : ∀ z : V, (A ^ 2) z = A (A z) := fun z => rfl
  have hA3_def : ∀ z : V, (A ^ 3) z = A (A (A z)) := fun z => rfl
  have h_ker3 : ∀ x, (A ^ 3) x = 0 → (A ^ 2) x = 0 := by
    intro x hx
    let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := ω.comp A
    have hQ_sym : ∀ u v, Q u v = Q v u := skew_form_apply_symm ω h_skew A h_A_skew
    have hA3 : A (A (A x)) = 0 := by
      rw [← hA3_def x]
      exact hx
    have hQ_zero : Q (A x) (A x) = 0 := by
      change ω (A (A x)) (A x) = 0
      have hAA_eq : ω (A (A x)) (A x) = -ω (A (A (A x))) x := by
        linarith [h_A_skew (A (A x)) x]
      rw [hAA_eq, hA3, map_zero, LinearMap.zero_apply, neg_zero]
    have hrad := psd_bilinear_radical_of_zero Q hQ_sym h_pos hQ_zero
    refine h_nondeg ((A ^ 2) x) ?_
    intro y
    rw [hA2_def x]
    exact hrad y
  refine ⟨h_ker3, ?_⟩
  intro x hx
  have hA4 : (A ^ 4) x = 0 := by
    have hpow : (-(A ^ 2)) ^ 2 = A ^ 4 := by
      rw [pow_two, neg_mul_neg, ← pow_add]
    simpa [hpow] using hx
  have hA3_Ax : (A ^ 3) (A x) = 0 := by
    have hpow : (A ^ 3) (A x) = (A ^ 4) x := rfl
    rw [hpow]
    exact hA4
  have hA2_Ax : (A ^ 2) (A x) = 0 := h_ker3 (A x) hA3_Ax
  have hA3_x : (A ^ 3) x = 0 := by
    have hpow : (A ^ 2) (A x) = (A ^ 3) x := rfl
    exact hpow.symm.trans hA2_Ax
  have hA2_x : (A ^ 2) x = 0 := h_ker3 x hA3_x
  change -((A ^ 2) x) = 0
  rw [hA2_x, neg_zero]

/-- Evaluation formula for `realLangerPolyForm` at `p~(u) = Ω_gap ^ 2 - u`. -/
theorem real_langer_gapped_quad_form_eq
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V) (Ω_gap : ℝ) (x y : V) :
    realLangerPolyForm ω A (Polynomial.C (Ω_gap ^ 2) - Polynomial.X) x y =
      ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) x)) y := by
  simp only [realLangerPolyForm, LinearMap.comp_apply, map_sub, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, sub_neg_eq_add,
    LinearMap.add_apply]

/-- Gapped quadratic real Langer definitizability (`p~(u) = Ω_gap ^ 2 - u`):
    when `Ω_gap ≠ 0` and `∀ x, 0 ≤ ω (A ((Ω_gap ^ 2 • 1 + A ^ 2) x)) x`, the kernel chain still
    stabilizes at index `2` (`ker(A ^ 3) ⊆ ker(A ^ 2)`). -/
theorem real_langer_gapped_quad_ker_stabilizes
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (h_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (A : V →ₗ[ℝ] V)
    (h_A_skew : ∀ x y, ω (A x) y = -ω x (A y))
    (Ω_gap : ℝ) (hΩ : Ω_gap ≠ 0)
    (h_pos : ∀ x, 0 ≤ ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) x)) x)
    {x : V} (hx : (A ^ 3) x = 0) : (A ^ 2) x = 0 := by
  let p : ℝ[X] := Polynomial.C (Ω_gap ^ 2) - Polynomial.X
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := realLangerPolyForm ω A p
  have hQ_sym : ∀ u v, Q u v = Q v u := real_langer_poly_form_symm ω h_skew A h_A_skew p
  have hQ_pos : ∀ z, 0 ≤ Q z z := by
    intro z
    rw [show Q z z = ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) z)) z from
      real_langer_gapped_quad_form_eq ω A Ω_gap z z]
    exact h_pos z
  have hA2_def : ∀ z : V, (A ^ 2) z = A (A z) := fun z => rfl
  have hA3_def : ∀ z : V, (A ^ 3) z = A (A (A z)) := fun z => rfl
  have hA3 : A ((A ^ 2) x) = 0 := by
    rw [hA2_def x, ← hA3_def x]
    exact hx
  have hp_Ax : (Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) (A x) = Ω_gap ^ 2 • A x := by
    have hA2_Ax : (A ^ 2) (A x) = 0 := by
      rw [hA2_def (A x), ← hA3_def x]
      exact hx
    simp [hA2_Ax]
  have hQ_zero : Q (A x) (A x) = 0 := by
    rw [show Q (A x) (A x) = ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) (A x))) (A x) from
      real_langer_gapped_quad_form_eq ω A Ω_gap (A x) (A x)]
    rw [hp_Ax, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hAA : ω (A (A x)) (A x) = 0 := by
      have hAA_eq : ω (A (A x)) (A x) = -ω (A (A (A x))) x := by
        linarith [h_A_skew (A (A x)) x]
      rw [hAA_eq, ← hA2_def x, hA3, map_zero, LinearMap.zero_apply, neg_zero]
    rw [hAA, mul_zero]
  have hrad := psd_bilinear_radical_of_zero Q hQ_sym hQ_pos hQ_zero
  refine h_nondeg ((A ^ 2) x) ?_
  intro y
  have hy := hrad y
  rw [show Q (A x) y = ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) (A x))) y from
    real_langer_gapped_quad_form_eq ω A Ω_gap (A x) y] at hy
  rw [hp_Ax, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hy
  have hΩ2 : Ω_gap ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  rw [hA2_def x]
  exact (mul_eq_zero.mp hy).resolve_left hΩ2

/-- Gapped quadratic spectral bound: any oscillatory mode `(A ^ 2) v = -(μ ^ 2) • v` with
    positive signature `0 < ω (A v) v` satisfies `μ ^ 2 ≤ Ω_gap ^ 2`. -/
theorem real_langer_gapped_quad_spectral_bound
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (Ω_gap μ : ℝ)
    (h_pos : ∀ x, 0 ≤ ω (A ((Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) x)) x)
    {v : V} (hv_eig : (A ^ 2) v = -(μ ^ 2) • v) (hv_pos : 0 < ω (A v) v) :
    μ ^ 2 ≤ Ω_gap ^ 2 := by
  have h := h_pos v
  have h_eval : (Ω_gap ^ 2 • (1 : V →ₗ[ℝ] V) + A ^ 2) v = (Ω_gap ^ 2 - μ ^ 2) • v := by
    have h1 : (1 : V →ₗ[ℝ] V) v = v := rfl
    rw [LinearMap.add_apply, LinearMap.smul_apply, h1, hv_eig, neg_smul,
      ← sub_eq_add_neg, sub_smul]
  rw [h_eval, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hnonneg : 0 ≤ Ω_gap ^ 2 - μ ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hneg : (Ω_gap ^ 2 - μ ^ 2) * ω (A v) v < 0 := mul_neg_of_neg_of_pos hlt hv_pos
    linarith
  linarith

end RealLangerSkew

-- ============================================================================
-- Section 2: Concrete 2×2 and 4×4 Real Matrix Witnesses for Real Langer
-- ============================================================================

section RealLangerWitnesses

/-- Canonical `2 × 2` skew-symmetric matrix `[[0, -1], [1, 0]]`. -/
def omegaMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Canonical `2 × 2` oscillatory skew generator `[[0, -1], [1, 0]]`. -/
def oscMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Canonical `2 × 2` index-2 nilpotent skew generator `[[0, -1], [0, 0]]`. -/
def shearMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 0]

/-- Canonical `4 × 4` block-diagonal skew form `diag(omegaMat2, omegaMat2)`. -/
def omegaMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     1,  0, 0, 0;
     0,  0, 0, -1;
     0,  0, 1,  0]

/-- Canonical `4 × 4` block-diagonal generator combining `oscMat2` and `shearMat2`. -/
def aMixedMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0,  0;
     1,  0, 0,  0;
     0,  0, 0, -1;
     0,  0, 0,  0]

/-- Indefinite-signature `4 × 4` skew form `diag(omegaMat2, -omegaMat2)`. -/
def omegaIndefMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1,  0, 0;
     1,  0,  0, 0;
     0,  0,  0, 1;
     0,  0, -1, 0]

/-- Two-frequency `4 × 4` oscillatory generator with eigenvalues `±i` and `±3i`. -/
def aGappedMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0,  0;
     1,  0, 0,  0;
     0,  0, 0, -3;
     0,  0, 3,  0]

/-- `2 × 2` witness for both order-1 (`p~(u) = 1`) and gapped quadratic (`p~(u) = Ω_gap^2 - u`,
    `Ω_gap = 2`) real Langer definitizability. -/
theorem real_langer_mat2_witness (x : Fin 2 → ℝ) :
    omegaMat2.transpose = -omegaMat2 ∧
    (∀ u v : Fin 2 → ℝ,
      dotProduct (oscMat2 *ᵥ u) (omegaMat2 *ᵥ v) =
        -dotProduct u (omegaMat2 *ᵥ (oscMat2 *ᵥ v))) ∧
    0 ≤ dotProduct (oscMat2 *ᵥ x) (omegaMat2 *ᵥ x) ∧
    0 ≤ dotProduct (((((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + oscMat2 ^ 2) *ᵥ
      (oscMat2 *ᵥ x))) (omegaMat2 *ᵥ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [omegaMat2]
  · intro u v
    simp [omegaMat2, oscMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · have h : dotProduct (oscMat2 *ᵥ x) (omegaMat2 *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [omegaMat2, oscMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [h]
    positivity
  · have h :
        dotProduct (((((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + oscMat2 ^ 2) *ᵥ
          (oscMat2 *ᵥ x))) (omegaMat2 *ᵥ x) = 3 * ((x 0) ^ 2 + (x 1) ^ 2) := by
      simp [omegaMat2, oscMat2, pow_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [h]
    positivity

/-- `4 × 4` order-1 real Langer witness (`p~(u) = 1`) with non-invertible generator `aMixedMat4`
    (oscillatory core block + index-2 nilpotent shear block), verifying `ω (A x) x ≥ 0`,
    `ker(A^3) = ker(A^2)`, and `A^2 ≠ 0`. -/
theorem real_langer_order_one_mat4_witness (x : Fin 4 → ℝ) :
    omegaMat4.transpose = -omegaMat4 ∧
    (∀ u v : Fin 4 → ℝ,
      dotProduct (aMixedMat4 *ᵥ u) (omegaMat4 *ᵥ v) =
        -dotProduct u (omegaMat4 *ᵥ (aMixedMat4 *ᵥ v))) ∧
    0 ≤ dotProduct (aMixedMat4 *ᵥ x) (omegaMat4 *ᵥ x) ∧
    ((aMixedMat4 ^ 3) *ᵥ x = 0 → (aMixedMat4 ^ 2) *ᵥ x = 0) ∧
    aMixedMat4 ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [omegaMat4]
  · intro u v
    simp [omegaMat4, aMixedMat4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  · have h : dotProduct (aMixedMat4 *ᵥ x) (omegaMat4 *ᵥ x) =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 3) ^ 2 := by
      simp [omegaMat4, aMixedMat4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [h]
    positivity
  · intro hx
    have h0 : (aMixedMat4 ^ 3 *ᵥ x) 0 = 0 := congrFun hx 0
    have h1 : (aMixedMat4 ^ 3 *ᵥ x) 1 = 0 := congrFun hx 1
    simp [aMixedMat4, pow_succ, pow_zero, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_four] at h0 h1
    ext i
    fin_cases i
    · simp [aMixedMat4, pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four]
      linarith
    · simp [aMixedMat4, pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four]
      linarith
    · simp [aMixedMat4, pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four]
    · simp [aMixedMat4, pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
    norm_num [aMixedMat4, pow_two, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- `4 × 4` gapped quadratic real Langer witness (`p~(u) = 2 ^ 2 - u`):
    the second `2 × 2` block has negative `ω`-signature (`-3 < 0` on `e₂`) so it is NOT order-1
    definitizable, yet `p~(u) = 2 ^ 2 - u` restores positivity `15 (x₂² + x₃²) ≥ 0`. -/
theorem real_langer_gapped_quad_mat4_witness (x : Fin 4 → ℝ) :
    omegaIndefMat4.transpose = -omegaIndefMat4 ∧
    (∀ u v : Fin 4 → ℝ,
      dotProduct (aGappedMat4 *ᵥ u) (omegaIndefMat4 *ᵥ v) =
        -dotProduct u (omegaIndefMat4 *ᵥ (aGappedMat4 *ᵥ v))) ∧
    dotProduct (aGappedMat4 *ᵥ ![0, 0, 1, 0]) (omegaIndefMat4 *ᵥ ![0, 0, 1, 0]) < 0 ∧
    0 ≤ dotProduct
      ((aGappedMat4 * ((2 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + aGappedMat4 ^ 2)) *ᵥ x)
      (omegaIndefMat4 *ᵥ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [omegaIndefMat4]
  · intro u v
    simp [omegaIndefMat4, aGappedMat4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  · norm_num [omegaIndefMat4, aGappedMat4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  · have h :
        dotProduct
          ((aGappedMat4 * ((2 : ℝ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + aGappedMat4 ^ 2)) *ᵥ x)
          (omegaIndefMat4 *ᵥ x) =
          3 * ((x 0) ^ 2 + (x 1) ^ 2) + 15 * ((x 2) ^ 2 + (x 3) ^ 2) := by
      simp [omegaIndefMat4, aGappedMat4, pow_two, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fin.sum_univ_four]
      ring
    rw [h]
    positivity

end RealLangerWitnesses

-- ============================================================================
-- Section 3: Emergent Real Internal Bivector I_dyn and Core Modulus |A_core|
-- ============================================================================

section EmergentCoreBivector

variable {A : Type*} [Ring A]

/-- Positive square sign gives the tripotent cubic law. -/
theorem cube_eq_self_of_square_eq_one (x : A) (h : x * x = 1) : x ^ 3 = x := by
  rw [pow_succ, pow_two, h, one_mul]

/-- Negative square sign gives the antitripotent cubic law. -/
theorem cube_eq_neg_self_of_square_eq_neg_one (x : A) (h : x * x = -1) : x ^ 3 = -x := by
  rw [pow_succ, pow_two, h, neg_one_mul]

/-- Either square sign, `x² = ±1`, gives the same fourth-power identity. -/
theorem fourth_eq_one_of_square_eq_one_or_neg_one (x : A)
    (h : x * x = 1 ∨ x * x = -1) : x ^ 4 = 1 := by
  calc
    x ^ 4 = (x * x) * (x * x) := by noncomm_ring
    _ = 1 := by
      rcases h with h | h
      · rw [h]
        simp
      · rw [h]
        simp

/-- An operator whose square is `+1` or `-1` returns at its fifth power. -/
theorem fifth_eq_self_of_square_eq_one_or_neg_one (x : A)
    (h : x * x = 1 ∨ x * x = -1) : x ^ 5 = x := by
  calc
    x ^ 5 = x ^ 4 * x := by rw [pow_succ]
    _ = 1 * x := by rw [fourth_eq_one_of_square_eq_one_or_neg_one x h]
    _ = x := one_mul _

/-- Emergent real internal bivector `I_dyn := A_dyn * S_D`. -/
def coreBivector (aDyn sD : A) : A := aDyn * sD

/-- Core modulus `|A_core| := -I_dyn * A_dyn`. -/
def coreModulus (aDyn sD : A) : A := -(coreBivector aDyn sD * aDyn)

/-- Radical shear component `N_rad := A_dyn * (1 - P_core)`. -/
def radShear (aDyn pCore : A) : A := aDyn * (1 - pCore)

private theorem drazin_b_comm_s_d {aDyn bD sD : A} {k : ℕ}
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    bD * sD = sD * bD := by
  have hB_comm : (-(aDyn * aDyn)) * sD = sD * (-(aDyn * aDyn)) := by
    calc
      (-(aDyn * aDyn)) * sD = -(aDyn * (aDyn * sD)) := by noncomm_ring
      _ = -(aDyn * (sD * aDyn)) := by rw [hcomm_sD]
      _ = -((aDyn * sD) * aDyn) := by noncomm_ring
      _ = -((sD * aDyn) * aDyn) := by rw [hcomm_sD]
      _ = sD * (-(aDyn * aDyn)) := by noncomm_ring
  exact inverse_commutes_of_commutes hD sD hB_comm

private theorem drazin_p_core_comm_s_d {aDyn bD sD : A} {k : ℕ}
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    ((-(aDyn * aDyn)) * bD) * sD = sD * ((-(aDyn * aDyn)) * bD) := by
  have hbD_comm := drazin_b_comm_s_d hD hcomm_sD
  calc
    ((-(aDyn * aDyn)) * bD) * sD = (-(aDyn * aDyn)) * (bD * sD) := by rw [mul_assoc]
    _ = (-(aDyn * aDyn)) * (sD * bD) := by rw [hbD_comm]
    _ = -(aDyn * (aDyn * sD) * bD) := by simp only [neg_mul, mul_assoc]
    _ = -(aDyn * (sD * aDyn) * bD) := by rw [hcomm_sD]
    _ = -(((aDyn * sD) * aDyn) * bD) := by simp only [mul_assoc]
    _ = -(((sD * aDyn) * aDyn) * bD) := by rw [hcomm_sD]
    _ = sD * ((-(aDyn * aDyn)) * bD) := by simp only [mul_neg, neg_mul, mul_assoc]

private theorem drazin_p_core_mul_s_d {aDyn bD sD : A} {k : ℕ}
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    ((-(aDyn * aDyn)) * bD) * sD = sD ∧
      sD * ((-(aDyn * aDyn)) * bD) = sD ∧
      (1 - (-(aDyn * aDyn)) * bD) * sD = 0 := by
  have hsD_p : sD * ((-(aDyn * aDyn)) * bD) = sD := by
    rw [mul_sub, mul_one] at hsD_qRad
    exact (sub_eq_zero.mp hsD_qRad).symm
  have hp_sD : ((-(aDyn * aDyn)) * bD) * sD = sD :=
    (drazin_p_core_comm_s_d hD hcomm_sD).trans hsD_p
  have hq_sD : (1 - (-(aDyn * aDyn)) * bD) * sD = 0 := by
    rw [sub_mul, one_mul, hp_sD, sub_self]
  exact ⟨hp_sD, hsD_p, hq_sD⟩

private theorem drazin_a_dyn_comm_p_core {aDyn bD : A} {k : ℕ}
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k) :
    aDyn * ((-(aDyn * aDyn)) * bD) = ((-(aDyn * aDyn)) * bD) * aDyn := by
  have hB_comm : (-(aDyn * aDyn)) * aDyn = aDyn * (-(aDyn * aDyn)) := by noncomm_ring
  have haD := inverse_commutes_of_commutes hD aDyn hB_comm
  calc
    aDyn * ((-(aDyn * aDyn)) * bD) = (-(aDyn * aDyn)) * (aDyn * bD) := by noncomm_ring
    _ = (-(aDyn * aDyn)) * (bD * aDyn) := by rw [haD.symm]
    _ = ((-(aDyn * aDyn)) * bD) * aDyn := by noncomm_ring

/-- `I_dyn ^ 2 = -P_core`. -/
theorem core_bivector_sq (aDyn bD sD : A)
    (hsD_sq : sD * sD = bD)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    coreBivector aDyn sD ^ 2 = -((-(aDyn * aDyn)) * bD) := by
  unfold coreBivector
  rw [pow_two]
  calc
    (aDyn * sD) * (aDyn * sD) = aDyn * (sD * aDyn) * sD := by noncomm_ring
    _ = aDyn * (aDyn * sD) * sD := by rw [hcomm_sD]
    _ = (aDyn * aDyn) * (sD * sD) := by noncomm_ring
    _ = (aDyn * aDyn) * bD := by rw [hsD_sq]
    _ = -((-(aDyn * aDyn)) * bD) := by noncomm_ring

/-- Orthogonality of `I_dyn` and the radical projector `Q_rad = 1 - P_core`. -/
theorem core_bivector_mul_q_rad {k : ℕ} (aDyn bD sD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    coreBivector aDyn sD * (1 - (-(aDyn * aDyn)) * bD) = 0 ∧
      (1 - (-(aDyn * aDyn)) * bD) * coreBivector aDyn sD = 0 := by
  have hq_sD := (drazin_p_core_mul_s_d hD hsD_qRad hcomm_sD).2.2
  have ha_comm_p := drazin_a_dyn_comm_p_core hD
  have ha_comm_q : (1 - (-(aDyn * aDyn)) * bD) * aDyn = aDyn * (1 - (-(aDyn * aDyn)) * bD) := by
    calc
      (1 - (-(aDyn * aDyn)) * bD) * aDyn = aDyn - ((-(aDyn * aDyn)) * bD) * aDyn := by
        rw [sub_mul, one_mul]
      _ = aDyn - aDyn * ((-(aDyn * aDyn)) * bD) := by rw [ha_comm_p]
      _ = aDyn * (1 - (-(aDyn * aDyn)) * bD) := by rw [mul_sub, mul_one]
  refine ⟨?_, ?_⟩
  · unfold coreBivector
    rw [mul_assoc, hsD_qRad, mul_zero]
  · unfold coreBivector
    rw [← mul_assoc, ha_comm_q, mul_assoc, hq_sD, mul_zero]

/-- Anti-tripotent law `I_dyn ^ 3 = -I_dyn`. -/
theorem core_bivector_cube {k : ℕ} (aDyn bD sD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_sq : sD * sD = bD)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    coreBivector aDyn sD ^ 3 = -coreBivector aDyn sD := by
  have hp_sD := (drazin_p_core_mul_s_d hD hsD_qRad hcomm_sD).1
  have ha_comm_p := drazin_a_dyn_comm_p_core hD
  have hsq := core_bivector_sq aDyn bD sD hsD_sq hcomm_sD
  calc
    coreBivector aDyn sD ^ 3 = coreBivector aDyn sD ^ 2 * coreBivector aDyn sD := by
      rw [pow_succ]
    _ = -((-(aDyn * aDyn)) * bD) * (aDyn * sD) := by rw [hsq]; rfl
    _ = -((((-(aDyn * aDyn)) * bD) * aDyn) * sD) := by noncomm_ring
    _ = -((aDyn * ((-(aDyn * aDyn)) * bD)) * sD) := by rw [ha_comm_p]
    _ = -(aDyn * (((-(aDyn * aDyn)) * bD) * sD)) := by noncomm_ring
    _ = -(aDyn * sD) := by rw [hp_sD]
    _ = -coreBivector aDyn sD := rfl

/-- The fourth power of the emergent core bivector is the Drazin core projector.
    Thus it is a fourth root of the identity on the core, and globally a fourth
    root of `1` only when the Drazin projector is `1`. -/
theorem core_bivector_fourth {k : ℕ} (aDyn bD sD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_sq : sD * sD = bD)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    coreBivector aDyn sD ^ 4 = (-(aDyn * aDyn)) * bD := by
  let iDyn := coreBivector aDyn sD
  let pCore := (-(aDyn * aDyn)) * bD
  have hsq : iDyn ^ 2 = -pCore := by
    exact core_bivector_sq aDyn bD sD hsD_sq hcomm_sD
  have hcube : iDyn ^ 3 = -iDyn := by
    exact core_bivector_cube aDyn bD sD hD hsD_sq hsD_qRad hcomm_sD
  calc
    coreBivector aDyn sD ^ 4 = iDyn ^ 3 * iDyn := by
      dsimp [iDyn]
      rw [pow_succ]
    _ = (-iDyn) * iDyn := by rw [hcube]
    _ = -(iDyn * iDyn) := by noncomm_ring
    _ = -(iDyn ^ 2) := by rw [pow_two]
    _ = pCore := by rw [hsq]; simp

/-- The fifth power of the core bivector returns the bivector on the Drazin core.
    The proof uses annihilation by the complementary radical projector. -/
theorem core_bivector_fifth {k : ℕ} (aDyn bD sD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_sq : sD * sD = bD)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    coreBivector aDyn sD ^ 5 = coreBivector aDyn sD := by
  let iDyn := coreBivector aDyn sD
  let pCore := (-(aDyn * aDyn)) * bD
  have hfour : iDyn ^ 4 = pCore := by
    exact core_bivector_fourth aDyn bD sD hD hsD_sq hsD_qRad hcomm_sD
  have hqI : (1 - pCore) * iDyn = 0 := by
    exact (core_bivector_mul_q_rad aDyn bD sD hD hsD_qRad hcomm_sD).2
  have hpI : pCore * iDyn = iDyn := by
    have hp : 1 - (1 - pCore) = pCore := by abel
    calc
      pCore * iDyn = (1 - (1 - pCore)) * iDyn := by rw [sub_sub_cancel]
      _ = iDyn - (1 - pCore) * iDyn := by rw [sub_mul, one_mul]
      _ = iDyn := by rw [hqI, sub_zero]
  calc
    coreBivector aDyn sD ^ 5 = iDyn ^ 4 * iDyn := by
      dsimp [iDyn]
      rw [pow_succ]
    _ = pCore * iDyn := by rw [hfour]
    _ = iDyn := hpI

/-- `I_dyn` commutes with the generator `aDyn`. -/
theorem core_bivector_comm_generator (aDyn sD : A)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    aDyn * coreBivector aDyn sD = coreBivector aDyn sD * aDyn := by
  unfold coreBivector
  calc
    aDyn * (aDyn * sD) = aDyn * (sD * aDyn) := by rw [hcomm_sD]
    _ = (aDyn * sD) * aDyn := by rw [mul_assoc]

/-- Core-modulus and radical-shear algebraic decoupling identities:
    1. `aDyn * pCore = I_dyn * |A_core|`
    2. `|A_core| * I_dyn = I_dyn * |A_core|`
    3. `|A_core| * pCore = |A_core| ∧ pCore * |A_core| = |A_core|`
    4. `|A_core| * N_rad = 0 ∧ N_rad * |A_core| = 0`
    5. `|A_core| ^ 2 = (-(aDyn * aDyn)) * pCore` -/
theorem core_modulus_identities {k : ℕ} (aDyn bD sD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_sq : sD * sD = bD)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn) :
    let pCore := (-(aDyn * aDyn)) * bD
    let iDyn := coreBivector aDyn sD
    let aMod := coreModulus aDyn sD
    let nRad := radShear aDyn pCore
    aDyn * pCore = iDyn * aMod ∧
      aMod * iDyn = iDyn * aMod ∧
      (aMod * pCore = aMod ∧ pCore * aMod = aMod) ∧
      (aMod * nRad = 0 ∧ nRad * aMod = 0) ∧
      aMod ^ 2 = (-(aDyn * aDyn)) * pCore := by
  intro pCore iDyn aMod nRad
  have hp_sD := (drazin_p_core_mul_s_d hD hsD_qRad hcomm_sD).1
  have hsD_p := (drazin_p_core_mul_s_d hD hsD_qRad hcomm_sD).2.1
  have ha_comm_p : aDyn * pCore = pCore * aDyn := drazin_a_dyn_comm_p_core hD
  have ha_comm_i : aDyn * iDyn = iDyn * aDyn := core_bivector_comm_generator aDyn sD hcomm_sD
  have hi_sq : iDyn * iDyn = -pCore := by
    have h := core_bivector_sq aDyn bD sD hsD_sq hcomm_sD
    rw [pow_two] at h
    exact h
  have hMod_p : aMod * pCore = aMod := by
    dsimp [aMod, coreModulus, iDyn, coreBivector]
    calc
      -(aDyn * sD * aDyn) * pCore = -(aDyn * sD * (aDyn * pCore)) := by noncomm_ring
      _ = -(aDyn * sD * (pCore * aDyn)) := by rw [ha_comm_p]
      _ = -(aDyn * (sD * pCore) * aDyn) := by noncomm_ring
      _ = -(aDyn * sD * aDyn) := by rw [hsD_p]
  have hp_Mod : pCore * aMod = aMod := by
    dsimp [aMod, coreModulus, iDyn, coreBivector]
    calc
      pCore * (-(aDyn * sD * aDyn)) = -((pCore * aDyn) * sD * aDyn) := by noncomm_ring
      _ = -((aDyn * pCore) * sD * aDyn) := by rw [ha_comm_p]
      _ = -(aDyn * (pCore * sD) * aDyn) := by noncomm_ring
      _ = -(aDyn * sD * aDyn) := by rw [hp_sD]
  have hp_q : pCore * (1 - pCore) = 0 :=
    IsDrazinInverse.projection_mul_complementaryProjection hD
  have hq_p : (1 - pCore) * pCore = 0 :=
    IsDrazinInverse.complementaryProjection_mul_projection hD
  refine ⟨?_, ?_, ⟨hMod_p, hp_Mod⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp [aMod, coreModulus]
    calc
      aDyn * pCore = pCore * aDyn := ha_comm_p
      _ = -(-pCore) * aDyn := by rw [neg_neg]
      _ = -(iDyn * iDyn) * aDyn := by rw [hi_sq]
      _ = iDyn * (-(iDyn * aDyn)) := by noncomm_ring
  · dsimp [aMod, coreModulus]
    calc
      (-(iDyn * aDyn)) * iDyn = -(iDyn * (aDyn * iDyn)) := by noncomm_ring
      _ = -(iDyn * (iDyn * aDyn)) := by rw [ha_comm_i]
      _ = iDyn * (-(iDyn * aDyn)) := by noncomm_ring
  · dsimp [nRad, radShear]
    calc
      aMod * (aDyn * (1 - pCore)) = (aMod * pCore) * (aDyn * (1 - pCore)) := by rw [hMod_p]
      _ = aMod * (pCore * aDyn) * (1 - pCore) := by noncomm_ring
      _ = aMod * (aDyn * pCore) * (1 - pCore) := by rw [ha_comm_p]
      _ = aMod * aDyn * (pCore * (1 - pCore)) := by noncomm_ring
      _ = 0 := by rw [hp_q, mul_zero]
  · dsimp [nRad, radShear]
    calc
      (aDyn * (1 - pCore)) * aMod = (aDyn * (1 - pCore)) * (pCore * aMod) := by rw [hp_Mod]
      _ = aDyn * ((1 - pCore) * pCore) * aMod := by noncomm_ring
      _ = 0 := by rw [hq_p, mul_zero, zero_mul]
  · dsimp [aMod, coreModulus]
    rw [pow_two]
    have hB_comm_p : (-(aDyn * aDyn)) * pCore = pCore * (-(aDyn * aDyn)) :=
      (IsDrazinInverse.projection_comm_self hD).symm
    calc
      (-(iDyn * aDyn)) * (-(iDyn * aDyn)) = iDyn * (aDyn * iDyn) * aDyn := by noncomm_ring
      _ = iDyn * (iDyn * aDyn) * aDyn := by rw [ha_comm_i]
      _ = (iDyn * iDyn) * (aDyn * aDyn) := by noncomm_ring
      _ = (-pCore) * (aDyn * aDyn) := by rw [hi_sq]
      _ = pCore * (-(aDyn * aDyn)) := by noncomm_ring
      _ = (-(aDyn * aDyn)) * pCore := hB_comm_p.symm

/-- Radical shear `N_rad = aDyn * (1 - P_core)` squares to zero whenever `-(aDyn * aDyn)`
    annihilates `1 - P_core` (which holds automatically at Drazin index `≤ 1`). -/
theorem rad_shear_sq_zero_of_b_qrad_zero {k : ℕ} (aDyn bD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hB_qrad : (-(aDyn * aDyn)) * (1 - (-(aDyn * aDyn)) * bD) = 0) :
    radShear aDyn ((-(aDyn * aDyn)) * bD) ^ 2 = 0 := by
  let pCore := (-(aDyn * aDyn)) * bD
  let qRad := 1 - pCore
  have hq_idem : qRad * qRad = qRad :=
    IsDrazinInverse.complementaryProjection_is_idempotent hD
  have ha_comm_p := drazin_a_dyn_comm_p_core hD
  have ha_comm_q : qRad * aDyn = aDyn * qRad := by
    dsimp [qRad]
    calc
      (1 - pCore) * aDyn = aDyn - pCore * aDyn := by rw [sub_mul, one_mul]
      _ = aDyn - aDyn * pCore := by rw [ha_comm_p]
      _ = aDyn * (1 - pCore) := by rw [mul_sub, mul_one]
  unfold radShear
  change (aDyn * qRad) ^ 2 = 0
  rw [pow_two]
  calc
    (aDyn * qRad) * (aDyn * qRad) = aDyn * (qRad * aDyn) * qRad := by noncomm_ring
    _ = aDyn * (aDyn * qRad) * qRad := by rw [ha_comm_q]
    _ = (aDyn * aDyn) * (qRad * qRad) := by noncomm_ring
    _ = (aDyn * aDyn) * qRad := by rw [hq_idem]
    _ = -((-(aDyn * aDyn)) * qRad) := by noncomm_ring
    _ = 0 := by rw [hB_qrad, neg_zero]

/-- Automatic `N_rad ^ 2 = 0` when `-(aDyn * aDyn)` has Drazin index `1`. -/
theorem rad_shear_sq_zero_of_index_one (aDyn bD : A)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD 1) :
    radShear aDyn ((-(aDyn * aDyn)) * bD) ^ 2 = 0 := by
  refine rad_shear_sq_zero_of_b_qrad_zero aDyn bD hD ?_
  have hpow := IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  rw [pow_one] at hpow
  exact hpow

end EmergentCoreBivector

-- ============================================================================
-- Section 4: Purely Real Rotor + Parabolic Shear Exponential Decomposition
-- ============================================================================

section RotorShearExponential

open NormedSpace

private theorem idempotent_pow_ge_one {A : Type*} [Ring A] {p : A} (hp : p * p = p) :
    ∀ k : ℕ, 1 ≤ k → p ^ k = p := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, pow_add, ih (Nat.le_add_right 1 m), pow_one]
      exact hp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Operator cosine power series `∑' n, ((-1)^n / (2n)!) • x^(2n)`. -/
noncomputable def cosOp (x : A) : A :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • x ^ (2 * n)

/-- Operator sine power series `∑' n, ((-1)^n / (2n+1)!) • x^(2n+1)`. -/
noncomputable def sinOp (x : A) : A :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • x ^ (2 * n + 1)

/-- Summability of the operator cosine power series in any complete real normed algebra. -/
theorem cos_op_summable (x : A) :
    Summable (fun n : ℕ => ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • x ^ (2 * n)) := by
  have heven : Summable (fun n : ℕ => ‖(((2 * n).factorial : ℝ)⁻¹) • x ^ (2 * n)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).comp_injective
      (mul_right_injective₀ (two_ne_zero' ℕ))
  refine Summable.of_norm_bounded heven ?_
  intro n
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, abs_inv, one_div]

/-- Summability of the operator sine power series in any complete real normed algebra. -/
theorem sin_op_summable (x : A) :
    Summable (fun n : ℕ => ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • x ^ (2 * n + 1)) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd : Summable (fun n : ℕ => ‖(((2 * n + 1).factorial : ℝ)⁻¹) • x ^ (2 * n + 1)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).comp_injective hinj
  refine Summable.of_norm_bounded hodd ?_
  intro n
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, abs_inv, one_div]

private theorem rad_exp_part_of_sq_zero
    {k : ℕ} (aDyn bD : A) (t : ℝ)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hB_qrad : (-(aDyn * aDyn)) * (1 - (-(aDyn * aDyn)) * bD) = 0) :
    NormedSpace.exp (t • aDyn) * (1 - (-(aDyn * aDyn)) * bD) =
      (1 - (-(aDyn * aDyn)) * bD) + t • radShear aDyn ((-(aDyn * aDyn)) * bD) := by
  let pCore := (-(aDyn * aDyn)) * bD
  let qRad := 1 - pCore
  have hq_idem : qRad * qRad = qRad :=
    IsDrazinInverse.complementaryProjection_is_idempotent hD
  have ha_comm_p := drazin_a_dyn_comm_p_core hD
  have ha_comm_q : qRad * aDyn = aDyn * qRad := by
    dsimp [qRad]
    calc
      (1 - pCore) * aDyn = aDyn - pCore * aDyn := by rw [sub_mul, one_mul]
      _ = aDyn - aDyn * pCore := by rw [ha_comm_p]
      _ = aDyn * (1 - pCore) := by rw [mul_sub, mul_one]
  have hnil : (aDyn * qRad) ^ 2 = 0 :=
    rad_shear_sq_zero_of_b_qrad_zero aDyn bD hD hB_qrad
  have hpow_rad : ∀ m : ℕ, 2 ≤ m → aDyn ^ m * qRad = 0 := by
    intro m hm
    have hcommQ : Commute aDyn qRad := ha_comm_q.symm
    have hq1 : qRad ^ m = qRad := idempotent_pow_ge_one hq_idem m (by omega)
    rw [← hq1, ← hcommQ.mul_pow m]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, hnil, zero_mul]
  let mulQ : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip qRad
  have hsum : Summable fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (t • aDyn) ^ m :=
    NormedSpace.expSeries_summable' (t • aDyn)
  change mulQ (NormedSpace.exp (t • aDyn)) = qRad + t • (aDyn * qRad)
  rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ), mulQ.map_tsum hsum]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one]
    change (1 : A) * qRad + (t • aDyn) * qRad = qRad + t • (aDyn * qRad)
    rw [one_mul, smul_mul_assoc]
  · intro m hm
    have hm2 : 2 ≤ m := by
      simp only [Finset.mem_range, not_lt] at hm
      exact hm
    change ((m.factorial : ℝ)⁻¹ • (t • aDyn) ^ m) * qRad = 0
    rw [smul_mul_assoc, smul_pow, smul_mul_assoc, hpow_rad m hm2, smul_zero, smul_zero]

private theorem core_exp_part_of_data
    (aDyn pCore iDyn aMod : A) (t : ℝ)
    (ha_pow_even : ∀ n : ℕ,
      aDyn ^ (2 * n) * pCore = (-1 : ℝ) ^ n • aMod ^ (2 * n) * pCore)
    (ha_pow_odd : ∀ n : ℕ,
      aDyn ^ (2 * n + 1) * pCore = (-1 : ℝ) ^ n • aMod ^ (2 * n + 1) * iDyn) :
    NormedSpace.exp (t • aDyn) * pCore = cosOp (t • aMod) * pCore + sinOp (t • aMod) * iDyn := by
  have hsum_exp : Summable fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (t • aDyn) ^ m :=
    NormedSpace.expSeries_summable' (t • aDyn)
  have hsum_P : Summable fun m : ℕ => (((m.factorial : ℝ)⁻¹) • (t • aDyn) ^ m) * pCore :=
    hsum_exp.mul_right pCore
  have hsum_even :
      Summable fun n : ℕ => (((2 * n).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n)) * pCore :=
    hsum_P.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hsum_odd :
      Summable fun n : ℕ => (((2 * n + 1).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n + 1)) * pCore :=
    hsum_P.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have h_even_term : ∀ n : ℕ,
      (((2 * n).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n)) * pCore =
        (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • aMod) ^ (2 * n)) * pCore := by
    intro n
    calc
      (((2 * n).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n)) * pCore
          = (((2 * n).factorial : ℝ)⁻¹ * t ^ (2 * n)) • (aDyn ^ (2 * n) * pCore) := by
              rw [smul_mul_assoc, smul_pow, smul_mul_assoc, smul_smul]
      _ = (((2 * n).factorial : ℝ)⁻¹ * t ^ (2 * n)) •
            ((-1 : ℝ) ^ n • (aMod ^ (2 * n) * pCore)) := by
              rw [ha_pow_even n, smul_mul_assoc]
      _ = ((((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) * t ^ (2 * n))) •
            (aMod ^ (2 * n) * pCore) := by
              rw [smul_smul]
              congr 1
              ring
      _ = (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • aMod) ^ (2 * n)) * pCore := by
              rw [smul_mul_assoc, smul_pow, smul_mul_assoc, smul_smul]
  have h_odd_term : ∀ n : ℕ,
      (((2 * n + 1).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n + 1)) * pCore =
        (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • aMod) ^ (2 * n + 1)) * iDyn := by
    intro n
    calc
      (((2 * n + 1).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n + 1)) * pCore
          = (((2 * n + 1).factorial : ℝ)⁻¹ * t ^ (2 * n + 1)) • (aDyn ^ (2 * n + 1) * pCore) := by
              rw [smul_mul_assoc, smul_pow, smul_mul_assoc, smul_smul]
      _ = (((2 * n + 1).factorial : ℝ)⁻¹ * t ^ (2 * n + 1)) •
            ((-1 : ℝ) ^ n • (aMod ^ (2 * n + 1) * iDyn)) := by
              rw [ha_pow_odd n, smul_mul_assoc]
      _ = ((((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) * t ^ (2 * n + 1))) •
            (aMod ^ (2 * n + 1) * iDyn) := by
              rw [smul_smul]
              congr 1
              ring
      _ = (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • aMod) ^ (2 * n + 1)) * iDyn := by
              rw [smul_mul_assoc, smul_pow, smul_mul_assoc, smul_smul]
  have hlhs :
      NormedSpace.exp (t • aDyn) * pCore =
        (∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n)) * pCore) +
          (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹ • (t • aDyn) ^ (2 * n + 1)) * pCore) := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ), ← hsum_exp.tsum_mul_right pCore]
    exact (tsum_even_add_odd hsum_even hsum_odd).symm
  have hrhs1 :
      cosOp (t • aMod) * pCore =
        ∑' n : ℕ, (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • aMod) ^ (2 * n)) * pCore := by
    rw [cosOp]
    exact ((cos_op_summable (t • aMod)).tsum_mul_right pCore).symm
  have hrhs2 :
      sinOp (t • aMod) * iDyn =
        ∑' n : ℕ, (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • aMod) ^ (2 * n + 1)) * iDyn := by
    rw [sinOp]
    exact ((sin_op_summable (t • aMod)).tsum_mul_right iDyn).symm
  rw [hlhs, hrhs1, hrhs2, tsum_congr h_even_term, tsum_congr h_odd_term]

/-- Purely real rotor + parabolic shear exponential decomposition in any complete real normed algebra:
    `exp (t • aDyn) = cosOp (t • |A_core|) * P_core + sinOp (t • |A_core|) * I_dyn + (Q_rad + t • N_rad)`.
    Requires `-(aDyn * aDyn)` to have radical nilpotency index `≤ 1` (`-(aDyn * aDyn) * Q_rad = 0`). -/
theorem exp_rotor_shear_decomposition {k : ℕ} (aDyn bD sD : A) (t : ℝ)
    (hD : IsDrazinInverse (-(aDyn * aDyn)) bD k)
    (hsD_sq : sD * sD = bD)
    (hsD_qRad : sD * (1 - (-(aDyn * aDyn)) * bD) = 0)
    (hcomm_sD : aDyn * sD = sD * aDyn)
    (hB_qrad : (-(aDyn * aDyn)) * (1 - (-(aDyn * aDyn)) * bD) = 0) :
    let pCore := (-(aDyn * aDyn)) * bD
    let qRad := 1 - pCore
    let iDyn := coreBivector aDyn sD
    let aMod := coreModulus aDyn sD
    let nRad := radShear aDyn pCore
    NormedSpace.exp (t • aDyn) =
      cosOp (t • aMod) * pCore + sinOp (t • aMod) * iDyn + (qRad + t • nRad) := by
  intro pCore qRad iDyn aMod nRad
  have hmod := core_modulus_identities aDyn bD sD hD hsD_sq hsD_qRad hcomm_sD
  rcases hmod with ⟨ha_p_eq, hMod_comm_i, ⟨hMod_p, hp_Mod⟩, _, _⟩
  have hp_idem : pCore * pCore = pCore :=
    IsDrazinInverse.projection_is_idempotent hD
  have hi_sq : iDyn * iDyn = -pCore := by
    have h := core_bivector_sq aDyn bD sD hsD_sq hcomm_sD
    rw [pow_two] at h
    exact h
  have ha_comm_p : aDyn * pCore = pCore * aDyn := drazin_a_dyn_comm_p_core hD
  have hp_iDyn : pCore * iDyn = iDyn := by
    have hp_sD := (drazin_p_core_mul_s_d hD hsD_qRad hcomm_sD).1
    dsimp [iDyn, coreBivector]
    calc
      pCore * (aDyn * sD) = (pCore * aDyn) * sD := by noncomm_ring
      _ = (aDyn * pCore) * sD := by rw [← ha_comm_p]
      _ = aDyn * (pCore * sD) := by noncomm_ring
      _ = aDyn * sD := by rw [hp_sD]
  have hi_pow_even : ∀ n : ℕ, 1 ≤ n → iDyn ^ (2 * n) = (-1 : ℝ) ^ n • pCore := by
    intro n hn
    rw [pow_mul, pow_two, hi_sq]
    have hneg : (-pCore) ^ n = (-1 : ℝ) ^ n • pCore ^ n := by
      have : -pCore = (-1 : ℝ) • pCore := by simp
      rw [this, smul_pow]
    rw [hneg, idempotent_pow_ge_one hp_idem n hn]
  have hi_pow_odd : ∀ n : ℕ, iDyn ^ (2 * n + 1) = (-1 : ℝ) ^ n • iDyn := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
        rw [pow_succ, hi_pow_even (m + 1) (by omega), smul_mul_assoc, hp_iDyn]
  have ha_pow_even : ∀ n : ℕ,
      aDyn ^ (2 * n) * pCore = (-1 : ℝ) ^ n • aMod ^ (2 * n) * pCore := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
        have hcomm_ap : Commute aDyn pCore := ha_comm_p
        have hcomm_im : Commute iDyn aMod := hMod_comm_i.symm
        have hp_pow : pCore ^ (2 * (m + 1)) = pCore :=
          idempotent_pow_ge_one hp_idem (2 * (m + 1)) (by omega)
        have hcomm_mp : Commute aMod pCore := hMod_p.trans hp_Mod.symm
        calc
          aDyn ^ (2 * (m + 1)) * pCore
              = aDyn ^ (2 * (m + 1)) * pCore ^ (2 * (m + 1)) := by rw [hp_pow]
          _ = (aDyn * pCore) ^ (2 * (m + 1)) := (hcomm_ap.mul_pow (2 * (m + 1))).symm
          _ = (iDyn * aMod) ^ (2 * (m + 1)) := by rw [ha_p_eq]
          _ = iDyn ^ (2 * (m + 1)) * aMod ^ (2 * (m + 1)) :=
                hcomm_im.mul_pow (2 * (m + 1))
          _ = ((-1 : ℝ) ^ (m + 1) • pCore) * aMod ^ (2 * (m + 1)) := by
                rw [hi_pow_even (m + 1) (by omega)]
          _ = (-1 : ℝ) ^ (m + 1) • (pCore * aMod ^ (2 * (m + 1))) := by rw [smul_mul_assoc]
          _ = (-1 : ℝ) ^ (m + 1) • (aMod ^ (2 * (m + 1)) * pCore) := by
                rw [(hcomm_mp.pow_left (2 * (m + 1))).eq]
          _ = (-1 : ℝ) ^ (m + 1) • aMod ^ (2 * (m + 1)) * pCore := by rw [smul_mul_assoc]
  have ha_pow_odd : ∀ n : ℕ,
      aDyn ^ (2 * n + 1) * pCore = (-1 : ℝ) ^ n • aMod ^ (2 * n + 1) * iDyn := by
    intro n
    have hcomm_ap : Commute aDyn pCore := ha_comm_p
    have hcomm_im : Commute iDyn aMod := hMod_comm_i.symm
    have hp_pow : pCore ^ (2 * n + 1) = pCore :=
      idempotent_pow_ge_one hp_idem (2 * n + 1) (by omega)
    calc
      aDyn ^ (2 * n + 1) * pCore
          = aDyn ^ (2 * n + 1) * pCore ^ (2 * n + 1) := by rw [hp_pow]
      _ = (aDyn * pCore) ^ (2 * n + 1) := (hcomm_ap.mul_pow (2 * n + 1)).symm
      _ = (iDyn * aMod) ^ (2 * n + 1) := by rw [ha_p_eq]
      _ = iDyn ^ (2 * n + 1) * aMod ^ (2 * n + 1) := hcomm_im.mul_pow (2 * n + 1)
      _ = ((-1 : ℝ) ^ n • iDyn) * aMod ^ (2 * n + 1) := by rw [hi_pow_odd n]
      _ = (-1 : ℝ) ^ n • (iDyn * aMod ^ (2 * n + 1)) := by rw [smul_mul_assoc]
      _ = (-1 : ℝ) ^ n • (aMod ^ (2 * n + 1) * iDyn) := by
            rw [(hcomm_im.pow_right (2 * n + 1)).eq]
      _ = (-1 : ℝ) ^ n • aMod ^ (2 * n + 1) * iDyn := by rw [smul_mul_assoc]
  have h_core_exp :
      NormedSpace.exp (t • aDyn) * pCore = cosOp (t • aMod) * pCore + sinOp (t • aMod) * iDyn :=
    core_exp_part_of_data aDyn pCore iDyn aMod t ha_pow_even ha_pow_odd
  have h_rad_exp : NormedSpace.exp (t • aDyn) * qRad = qRad + t • nRad :=
    rad_exp_part_of_sq_zero aDyn bD t hD hB_qrad
  calc
    NormedSpace.exp (t • aDyn) = NormedSpace.exp (t • aDyn) * (pCore + qRad) := by
      have hpq : pCore + qRad = 1 := by dsimp [qRad]; abel
      rw [hpq, mul_one]
    _ = NormedSpace.exp (t • aDyn) * pCore + NormedSpace.exp (t • aDyn) * qRad := by rw [mul_add]
    _ = cosOp (t • aMod) * pCore + sinOp (t • aMod) * iDyn + (qRad + t • nRad) := by
        rw [h_core_exp, h_rad_exp]

end RotorShearExponential

section MatrixWitness

open scoped Matrix.Norms.Operator

/-- Concrete `Matrix (Fin 4) (Fin 4) ℝ` witness of the purely real rotor + parabolic shear
    exponential decomposition for `aMixedMat4` (`2 × 2` rotation + `2 × 2` index-2 shear). -/
theorem mat4_core_bivector_exp_witness (t : ℝ) :
    let b4 : Matrix (Fin 4) (Fin 4) ℝ := -(aMixedMat4 * aMixedMat4)
    let p4 : Matrix (Fin 4) (Fin 4) ℝ := b4 * b4
    let q4 : Matrix (Fin 4) (Fin 4) ℝ := 1 - p4
    let i4 : Matrix (Fin 4) (Fin 4) ℝ := coreBivector aMixedMat4 b4
    let m4 : Matrix (Fin 4) (Fin 4) ℝ := coreModulus aMixedMat4 b4
    let n4 : Matrix (Fin 4) (Fin 4) ℝ := radShear aMixedMat4 p4
    IsDrazinInverse b4 b4 1 ∧
    b4 * b4 = b4 ∧
    b4 * q4 = 0 ∧
    i4 ^ 2 = -p4 ∧
    i4 ^ 3 = -i4 ∧
    n4 ^ 2 = 0 ∧
    NormedSpace.exp (t • aMixedMat4) =
      cosOp (t • m4) * p4 + sinOp (t • m4) * i4 + (q4 + t • n4) ∧
    NormedSpace.exp (t • aMixedMat4) =
      !![Real.cos t, -Real.sin t, 0, 0;
         Real.sin t,  Real.cos t, 0, 0;
         0,           0,          1, -t;
         0,           0,          0, 1] := by
  intro b4 p4 q4 i4 m4 n4
  have hb4_eq : b4 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [b4, aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hb4_idem : b4 * b4 = b4 := by
    rw [hb4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  have hD : IsDrazinInverse b4 b4 1 := IsDrazinInverse.of_idempotent hb4_idem
  have hcomm_b4 : aMixedMat4 * b4 = b4 * aMixedMat4 := by
    rw [hb4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hb4_q4 : b4 * q4 = 0 := by
    dsimp [q4, p4]
    rw [hb4_idem, mul_sub, mul_one, hb4_idem, sub_self]
  have hb4_q4_raw : -(aMixedMat4 * aMixedMat4) * (1 - -(aMixedMat4 * aMixedMat4) * b4) = 0 :=
    hb4_q4
  have h_decomp :=
    exp_rotor_shear_decomposition aMixedMat4 b4 b4 t hD hb4_idem hb4_q4_raw hcomm_b4 hb4_q4_raw
  have hp4_eq : p4 = b4 := hb4_idem
  have hm4_eq : m4 = p4 := by
    dsimp [m4, coreModulus, coreBivector, p4]
    rw [hb4_idem, hb4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hcos_eval : cosOp (t • p4) * p4 = (Real.cos t) • p4 := by
    rw [cosOp]
    let mulP : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℝ)).flip p4
    change mulP (∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • p4) ^ (2 * n)) =
      (Real.cos t) • p4
    rw [mulP.map_tsum (cos_op_summable (t • p4))]
    have hterm :
        (fun n : ℕ =>
          mulP (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • p4) ^ (2 * n))) =
        (fun n : ℕ => ((-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)) • p4) := by
      funext n
      change (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (t • p4) ^ (2 * n)) * p4 = _
      rw [smul_mul_assoc, smul_pow, smul_mul_assoc]
      have hp_pow : p4 ^ (2 * n) * p4 = p4 := by
        rw [← pow_succ]
        exact idempotent_pow_ge_one (by rw [hp4_eq]; exact hb4_idem) (2 * n + 1) (by omega)
      rw [hp_pow, smul_smul]
      congr 1
      ring
    rw [hterm]
    have hsum_real : Summable (fun n : ℕ => (-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
      have h1 := (Real.summable_pow_div_factorial |t|).comp_injective
        (mul_right_injective₀ (two_ne_zero' ℕ))
      refine Summable.of_norm_bounded h1 ?_
      intro n
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, Nat.abs_cast]
    have hmap :
        (∑' n : ℕ, ((-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)) • p4) =
          (∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)) • p4 := by
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight p4).map_tsum hsum_real |>.symm
    rw [hmap, ← Real.cos_eq_tsum]
  have hsin_eval : sinOp (t • p4) * i4 = (Real.sin t) • i4 := by
    rw [sinOp]
    let mulI : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℝ)).flip i4
    change mulI (∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • p4) ^ (2 * n + 1)) =
      (Real.sin t) • i4
    rw [mulI.map_tsum (sin_op_summable (t • p4))]
    have hp4_i4 : p4 * i4 = i4 := by
      rw [hp4_eq]
      dsimp [i4, coreBivector]
      rw [hb4_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
    have hterm :
        (fun n : ℕ =>
          mulI (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • p4) ^ (2 * n + 1))) =
        (fun n : ℕ => ((-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) • i4) := by
      funext n
      change (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (t • p4) ^ (2 * n + 1)) * i4 = _
      rw [smul_mul_assoc, smul_pow, smul_mul_assoc]
      have hp_pow : p4 ^ (2 * n + 1) = p4 :=
        idempotent_pow_ge_one (by rw [hp4_eq]; exact hb4_idem) (2 * n + 1) (by omega)
      rw [hp_pow, hp4_i4, smul_smul]
      congr 1
      ring
    rw [hterm]
    have hsum_real :
        Summable (fun n : ℕ => (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
      have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) :=
        (add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ))
      have h1 := (Real.summable_pow_div_factorial |t|).comp_injective hinj
      refine Summable.of_norm_bounded h1 ?_
      intro n
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, Nat.abs_cast]
    have hmap :
        (∑' n : ℕ, ((-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) • i4) =
          (∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) • i4 := by
      exact ((ContinuousLinearMap.id ℝ ℝ).smulRight i4).map_tsum hsum_real |>.symm
    rw [hmap, ← Real.sin_eq_tsum]
  refine ⟨hD, hb4_idem, hb4_q4, ?_, ?_, ?_, h_decomp, ?_⟩
  · exact core_bivector_sq aMixedMat4 b4 b4 hb4_idem hcomm_b4
  · exact core_bivector_cube aMixedMat4 b4 b4 hD hb4_idem hb4_q4_raw hcomm_b4
  · exact rad_shear_sq_zero_of_index_one aMixedMat4 b4 hD
  · refine h_decomp.trans ?_
    change cosOp (t • m4) * p4 + sinOp (t • m4) * i4 + (q4 + t • n4) = _
    have hi4_eq : i4 = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
      dsimp [i4, coreBivector]
      rw [hb4_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
    have hn4_eq : n4 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] := by
      dsimp [n4, radShear, p4]
      rw [hb4_idem, hb4_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four]
    have hq4_eq : q4 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      dsimp [q4, p4]
      rw [hb4_idem, hb4_eq]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hm4_eq, hcos_eval, hsin_eval, hp4_eq, hb4_eq, hi4_eq, hn4_eq, hq4_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end MatrixWitness

-- ============================================================================
-- Section 5: Real Quadratic S-Resolvent Formula
-- ============================================================================

section RealQuadraticSResolvent

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma quad_factor_add_sub (β : R) (L I i0 : A)
    (hLI : L * I = I * L) (hI_sq : I * I = -i0) :
    (L + β • I) * (L - β • I) = L ^ 2 + β ^ 2 • i0 := by
  calc
    (L + β • I) * (L - β • I)
        = (L * L - L * (β • I)) + ((β • I) * L - (β • I) * (β • I)) := by
            rw [add_mul, mul_sub, mul_sub]
    _ = L ^ 2 - β • (L * I) + β • (I * L) - (β * β) • (I * I) := by
            rw [pow_two, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
            abel
    _ = L ^ 2 - β ^ 2 • (-i0) := by
            rw [hLI, sub_add_cancel, ← pow_two β, hI_sq]
    _ = L ^ 2 + β ^ 2 • i0 := by
            rw [smul_neg, sub_neg_eq_add]

private lemma quad_factor_sub_add (β : R) (L I i0 : A)
    (hLI : L * I = I * L) (hI_sq : I * I = -i0) :
    (L - β • I) * (L + β • I) = L ^ 2 + β ^ 2 • i0 := by
  calc
    (L - β • I) * (L + β • I)
        = (L * L + L * (β • I)) - ((β • I) * L + (β • I) * (β • I)) := by
            rw [sub_mul, mul_add, mul_add]
    _ = L ^ 2 + β • (L * I) - β • (I * L) - (β * β) • (I * I) := by
            rw [sub_add_eq_sub_sub, pow_two, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
              mul_smul_comm, smul_smul]
    _ = L ^ 2 - β ^ 2 • (-i0) := by
            rw [hLI, add_sub_cancel_right, ← pow_two β, hI_sq]
    _ = L ^ 2 + β ^ 2 • i0 := by
            rw [smul_neg, sub_neg_eq_add]

/-- Real quadratic `S`-resolvent `R_I(α, β; M) := qInv * ((α • i0 - M) - β • I)`. -/
def realQuadSResolvent (α β : R) (i0 M I qInv : A) : A :=
  qInv * ((α • i0 - M) - β • I)

/-- Unital real quadratic `S`-resolvent identity (`i0 = 1`):
    if `I^2 = -1`, `M * I = I * M`, and `qInv` is the two-sided inverse of
    `(α • 1 - M) ^ 2 + β ^ 2 • 1`, then `realQuadSResolvent α β 1 M I qInv` is the
    two-sided inverse of `(α • 1 - M) + β • I`. -/
theorem real_quad_s_resolvent_identity
    (α β : R) (M I qInv : A)
    (hI_sq : I * I = -1)
    (hMI : M * I = I * M)
    (hq_left : qInv * ((α • (1 : A) - M) ^ 2 + β ^ 2 • (1 : A)) = 1)
    (hq_right : ((α • (1 : A) - M) ^ 2 + β ^ 2 • (1 : A)) * qInv = 1) :
    ((α • (1 : A) - M) + β • I) * realQuadSResolvent α β 1 M I qInv = 1 ∧
      realQuadSResolvent α β 1 M I qInv * ((α • (1 : A) - M) + β • I) = 1 := by
  let L : A := α • (1 : A) - M
  let D : A := L ^ 2 + β ^ 2 • (1 : A)
  change qInv * D = 1 at hq_left
  change D * qInv = 1 at hq_right
  have hLI : L * I = I * L := by
    dsimp [L]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hMI]
  have hprod : (L + β • I) * (L - β • I) = D :=
    quad_factor_add_sub β L I 1 hLI hI_sq
  have hprod' : (L - β • I) * (L + β • I) = D :=
    quad_factor_sub_add β L I 1 hLI hI_sq
  have hLD : L * D = D * L := by
    dsimp [D]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, pow_two, mul_assoc]
  have hID : I * D = D * I := by
    dsimp [D]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, pow_two]
    calc
      I * (L * L) + β ^ 2 • I = (I * L) * L + β ^ 2 • I := by rw [mul_assoc]
      _ = (L * I) * L + β ^ 2 • I := by rw [← hLI]
      _ = L * (I * L) + β ^ 2 • I := by rw [mul_assoc]
      _ = L * (L * I) + β ^ 2 • I := by rw [← hLI]
      _ = (L * L) * I + β ^ 2 • I := by rw [mul_assoc]
  have hLq : L * qInv = qInv * L := by
    calc
      L * qInv = (1 * L) * qInv := by rw [one_mul]
      _ = ((qInv * D) * L) * qInv := by rw [← hq_left]
      _ = qInv * (D * L) * qInv := by noncomm_ring
      _ = qInv * (L * D) * qInv := by rw [hLD]
      _ = qInv * L * (D * qInv) := by noncomm_ring
      _ = qInv * L := by rw [hq_right, mul_one]
  have hIq : I * qInv = qInv * I := by
    calc
      I * qInv = (1 * I) * qInv := by rw [one_mul]
      _ = ((qInv * D) * I) * qInv := by rw [← hq_left]
      _ = qInv * (D * I) * qInv := by noncomm_ring
      _ = qInv * (I * D) * qInv := by rw [hID]
      _ = qInv * I * (D * qInv) := by noncomm_ring
      _ = qInv * I := by rw [hq_right, mul_one]
  have hcomm_q : (L + β • I) * qInv = qInv * (L + β • I) := by
    rw [add_mul, mul_add, hLq, smul_mul_assoc, mul_smul_comm, hIq]
  refine ⟨?_, ?_⟩
  · unfold realQuadSResolvent
    change (L + β • I) * (qInv * (L - β • I)) = 1
    rw [← mul_assoc, hcomm_q, mul_assoc, hprod]
    exact hq_left
  · unfold realQuadSResolvent
    change qInv * (L - β • I) * (L + β • I) = 1
    rw [mul_assoc, hprod']
    exact hq_left

/-- Core-projected real quadratic `S`-resolvent identity (`i0 = pCore`):
    under core isolation (`M`, `I`, and `qInv` supported on `pCore`), `realQuadSResolvent`
    is supported on `pCore` and is the two-sided inverse of `(α • pCore - M) + β • I`
    on the Peirce corner `pCore * A * pCore`. -/
theorem real_quad_s_resolvent_core_identity
    (α β : R) (pCore M I qInv : A)
    (hp_idem : pCore * pCore = pCore)
    (hMp : M * pCore = M ∧ pCore * M = M)
    (hIp : I * pCore = I ∧ pCore * I = I)
    (hI_sq : I * I = -pCore)
    (hMI : M * I = I * M)
    (hqp : pCore * qInv = qInv ∧ qInv * pCore = qInv)
    (hq_left : qInv * ((α • pCore - M) ^ 2 + β ^ 2 • pCore) = pCore)
    (hq_right : ((α • pCore - M) ^ 2 + β ^ 2 • pCore) * qInv = pCore) :
    ((α • pCore - M) + β • I) * realQuadSResolvent α β pCore M I qInv = pCore ∧
      realQuadSResolvent α β pCore M I qInv * ((α • pCore - M) + β • I) = pCore ∧
      pCore * realQuadSResolvent α β pCore M I qInv = realQuadSResolvent α β pCore M I qInv ∧
      realQuadSResolvent α β pCore M I qInv * pCore = realQuadSResolvent α β pCore M I qInv := by
  let L : A := α • pCore - M
  let D : A := L ^ 2 + β ^ 2 • pCore
  change qInv * D = pCore at hq_left
  change D * qInv = pCore at hq_right
  have hLp : L * pCore = L ∧ pCore * L = L := by
    refine ⟨?_, ?_⟩
    · dsimp [L]
      rw [sub_mul, smul_mul_assoc, hp_idem, hMp.1]
    · dsimp [L]
      rw [mul_sub, mul_smul_comm, hp_idem, hMp.2]
  have hLI : L * I = I * L := by
    dsimp [L]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hIp.2, hIp.1, hMI]
  have hprod : (L + β • I) * (L - β • I) = D :=
    quad_factor_add_sub β L I pCore hLI hI_sq
  have hprod' : (L - β • I) * (L + β • I) = D :=
    quad_factor_sub_add β L I pCore hLI hI_sq
  have hLD : L * D = D * L := by
    dsimp [D]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hLp.1, hLp.2, pow_two, mul_assoc]
  have hID : I * D = D * I := by
    dsimp [D]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hIp.1, hIp.2, pow_two]
    calc
      I * (L * L) + β ^ 2 • I = (I * L) * L + β ^ 2 • I := by rw [mul_assoc]
      _ = (L * I) * L + β ^ 2 • I := by rw [← hLI]
      _ = L * (I * L) + β ^ 2 • I := by rw [mul_assoc]
      _ = L * (L * I) + β ^ 2 • I := by rw [← hLI]
      _ = (L * L) * I + β ^ 2 • I := by rw [mul_assoc]
  have hLq : L * qInv = qInv * L := by
    calc
      L * qInv = (L * pCore) * qInv := by rw [hLp.1]
      _ = (pCore * L) * qInv := by rw [hLp.1, hLp.2]
      _ = ((qInv * D) * L) * qInv := by rw [hq_left]
      _ = qInv * (D * L) * qInv := by noncomm_ring
      _ = qInv * (L * D) * qInv := by rw [hLD]
      _ = qInv * L * (D * qInv) := by noncomm_ring
      _ = qInv * (L * pCore) := by rw [hq_right, mul_assoc]
      _ = qInv * L := by rw [hLp.1]
  have hIq : I * qInv = qInv * I := by
    calc
      I * qInv = (I * pCore) * qInv := by rw [hIp.1]
      _ = (pCore * I) * qInv := by rw [hIp.1, hIp.2]
      _ = ((qInv * D) * I) * qInv := by rw [hq_left]
      _ = qInv * (D * I) * qInv := by noncomm_ring
      _ = qInv * (I * D) * qInv := by rw [hID]
      _ = qInv * I * (D * qInv) := by noncomm_ring
      _ = qInv * (I * pCore) := by rw [hq_right, mul_assoc]
      _ = qInv * I := by rw [hIp.1]
  have hcomm_q : (L + β • I) * qInv = qInv * (L + β • I) := by
    rw [add_mul, mul_add, hLq, smul_mul_assoc, mul_smul_comm, hIq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold realQuadSResolvent
    change (L + β • I) * (qInv * (L - β • I)) = pCore
    rw [← mul_assoc, hcomm_q, mul_assoc, hprod]
    exact hq_left
  · unfold realQuadSResolvent
    change qInv * (L - β • I) * (L + β • I) = pCore
    rw [mul_assoc, hprod']
    exact hq_left
  · unfold realQuadSResolvent
    change pCore * (qInv * (L - β • I)) = qInv * (L - β • I)
    rw [← mul_assoc, hqp.1]
  · unfold realQuadSResolvent
    change qInv * (L - β • I) * pCore = qInv * (L - β • I)
    rw [mul_assoc, sub_mul, hLp.1, smul_mul_assoc, hIp.1]

end RealQuadraticSResolvent

-- ============================================================================
-- Section 6: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section NoncommWitnesses

/-- Closed T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨oscMat2, shearMat2, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [oscMat2, shearMat2, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨omegaMat4, aMixedMat4, ?_⟩
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 2) h
  norm_num [omegaMat4, aMixedMat4, Matrix.mul_apply, Fin.sum_univ_four] at h22

end NoncommWitnesses

#print axioms cube_eq_self_of_square_eq_one
#print axioms cube_eq_neg_self_of_square_eq_neg_one
#print axioms fourth_eq_one_of_square_eq_one_or_neg_one
#print axioms fifth_eq_self_of_square_eq_one_or_neg_one
#print axioms core_bivector_fourth
#print axioms core_bivector_fifth

end InfoGeometry.PureMath.RealLangerCoreBivector
