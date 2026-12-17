/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black Hole Horizons, Regge–Wheeler Krein Scattering, and QNM Exceptional Points

This module formalizes five core black-hole / horizon operator-algebraic structures in Lean 4:

1. **Longo / Dereziński–Gaß Oblique Cutting Projection (`[Ring A]`):**
   For idempotents `P₁, P₂` with `B = sumOp P₁ P₂ = P₁ + P₂ - 1` and `Υ = katoUpsilon P₁ P₂ = B²`,
   the Dereziński–Gaß / Longo oblique projection `obliqueProj P₁ P₂ Υinv := P₁ * Υinv * P₂`
   satisfies `obliqueProj_eq_P1_mul_Binv` (`P₁ * Υinv * P₂ = P₁ * Binv`), exact idempotency
   (`obliqueProj_idempotent`), and all four range/kernel identities
   (`obliqueProj_projections`: `P₁ * Λ = Λ`, `Λ * P₂ = Λ`, `Λ * P₁ = P₁`, `P₂ * Λ = P₂`).
   *(Note: the naive replacement of `P₂` by `1 - P₂` fails already at `P₁ = P₂ = 1`, where
   `P₁ Υ⁻¹ (1 - P₂) = 0 ≠ 1 = P₁ B⁻¹`.)*
2. **Potapov–Ginzburg Compactification of the Hyperbolic Horizon Boost (`ℝ`):**
   `pgBoostMat η = !![(cosh η)⁻¹, tanh η; -tanh η, (cosh η)⁻¹]` coincides entrywise with the
   Potapov–Ginzburg transform of `boostMat η`, lies in `SO(2)` (`pgBoostMat_mul_transpose`,
   `pgBoostMat_det_one`), and stays bounded on the unit circle `(cosh η)⁻¹ ^ 2 + tanh η ^ 2 = 1`
   for all rapidities `η : ℝ`.
3. **Krein Wronskian Super-Radiance (`[StarRing R]` and `ℂ`):**
   Wronskian flux conservation `‖R‖² + ((ω - mΩ) / ω) ‖T‖² = 1` yields strict super-radiant
   amplification `1 < ‖R‖²` whenever `0 < ω < mΩ` and `T ≠ 0` (`krein_superradiant_amp`),
   unitarity `‖R‖² ≤ 1` for `ω ≥ mΩ` (`krein_subradiant_bound`), and reflectionless tuning
   iff `R = 0` (`krein_reflectionless_iff`).
4. **QNM Exceptional-Point Resolvent Coalescence (`[Ring A] [Algebra ℂ A]`):**
   For a homogeneous quasi-idempotent `E * E = λ • E`, `quasiResolvent E λ z = z⁻¹ • 1 + (z (z - λ))⁻¹ • E`
   gives the exact two-sided resolvent `(z • 1 - E)⁻¹` uniformly across both simple-pole splitting
   (`λ ≠ 0`) and the nilpotent Jordan exceptional-point limit `λ = 0` (`E * E = 0`), yielding the
   double pole `z⁻¹ • 1 + (z ^ 2)⁻¹ • E` (`exceptionalPoint_double_pole_resolvent`).
5. **Kerr Loxodromic Horizon Generator in `SL(2, ℂ)`:**
   `kerrLoxodromic κ mΩ t` forms a one-parameter `SL(2, ℂ)` homomorphism (`kerrLoxodromic_det_one`,
   `kerrLoxodromic_add`) with damping/growth amplitude `exp(κ t / 2)` (`kerrLoxodromic_diag00_norm`).
-/

namespace InfoGeometry.Physics.BlackHoleReggeWheelerKrein

/-! ### 1. Longo / Dereziński–Gaß Oblique Cutting Projection -/

section LongoObliqueCutting

variable {A : Type*} [Ring A]

def sumOp (P₁ P₂ : A) : A := P₁ + P₂ - 1
def diffOp (P₁ P₂ : A) : A := P₁ - P₂
def katoUpsilon (P₁ P₂ : A) : A := P₁ * P₂ + (1 - P₂) * (1 - P₁)

/-- Dereziński–Gaß / Longo oblique cutting projection `Λ = P₁ Υ⁻¹ P₂`. -/
def obliqueProj (P₁ P₂ Υinv : A) : A := P₁ * Υinv * P₂

theorem katoUpsilon_eq_one_sub_diff_sq {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) :
    katoUpsilon P₁ P₂ = 1 - diffOp P₁ P₂ * diffOp P₁ P₂ := by
  unfold katoUpsilon diffOp
  calc P₁ * P₂ + (1 - P₂) * (1 - P₁)
      = 1 - P₁ - P₂ + P₁ * P₂ + P₂ * P₁ := by noncomm_ring
    _ = 1 - P₁ * P₁ - P₂ * P₂ + P₁ * P₂ + P₂ * P₁ := by rw [h1, h2]
    _ = 1 - (P₁ - P₂) * (P₁ - P₂) := by noncomm_ring

theorem katoUpsilon_eq_sumOp_sq {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) :
    katoUpsilon P₁ P₂ = sumOp P₁ P₂ * sumOp P₁ P₂ := by
  unfold katoUpsilon sumOp
  calc P₁ * P₂ + (1 - P₂) * (1 - P₁)
      = 1 - P₁ - P₂ + P₁ * P₂ + P₂ * P₁ := by noncomm_ring
    _ = 1 - 2 * P₁ - 2 * P₂ + P₁ * P₁ + P₂ * P₂ + P₁ * P₂ + P₂ * P₁ := by
          rw [h1, h2]; noncomm_ring
    _ = (P₁ + P₂ - 1) * (P₁ + P₂ - 1) := by noncomm_ring

theorem pythagorean_two_projection {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) :
    sumOp P₁ P₂ * sumOp P₁ P₂ + diffOp P₁ P₂ * diffOp P₁ P₂ = 1 := by
  rw [← katoUpsilon_eq_sumOp_sq h1 h2, katoUpsilon_eq_one_sub_diff_sq h1 h2]
  abel

theorem sumOp_diffOp_anticomm {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) :
    sumOp P₁ P₂ * diffOp P₁ P₂ + diffOp P₁ P₂ * sumOp P₁ P₂ = 0 := by
  unfold sumOp diffOp
  noncomm_ring
  rw [h1, h2]
  abel

theorem katoUpsilon_comm_P1 {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) :
    P₁ * katoUpsilon P₁ P₂ = P₁ * P₂ * P₁ ∧ katoUpsilon P₁ P₂ * P₁ = P₁ * P₂ * P₁ := by
  constructor
  · unfold katoUpsilon
    calc P₁ * (P₁ * P₂ + (1 - P₂) * (1 - P₁))
        = (P₁ * P₁) * P₂ + P₁ - P₁ * P₁ - P₁ * P₂ + P₁ * P₂ * P₁ := by noncomm_ring
      _ = P₁ * P₂ * P₁ := by rw [h1]; noncomm_ring
  · unfold katoUpsilon
    calc (P₁ * P₂ + (1 - P₂) * (1 - P₁)) * P₁
        = P₁ * P₂ * P₁ + (1 - P₂) * (P₁ - P₁ * P₁) := by noncomm_ring
      _ = P₁ * P₂ * P₁ := by rw [h1]; noncomm_ring

lemma P1_mul_sumOp {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) :
    P₁ * sumOp P₁ P₂ = P₁ * P₂ := by
  unfold sumOp
  calc P₁ * (P₁ + P₂ - 1) = P₁ * P₁ + P₁ * P₂ - P₁ := by noncomm_ring
    _ = P₁ + P₁ * P₂ - P₁ := by rw [h1]
    _ = P₁ * P₂ := by abel

lemma sumOp_mul_P2 {P₁ P₂ : A} (h2 : P₂ * P₂ = P₂) :
    sumOp P₁ P₂ * P₂ = P₁ * P₂ := by
  unfold sumOp
  calc (P₁ + P₂ - 1) * P₂ = P₁ * P₂ + P₂ * P₂ - P₂ := by noncomm_ring
    _ = P₁ * P₂ + P₂ - P₂ := by rw [h2]
    _ = P₁ * P₂ := by abel

lemma P2_mul_sumOp {P₁ P₂ : A} (h2 : P₂ * P₂ = P₂) :
    P₂ * sumOp P₁ P₂ = P₂ * P₁ := by
  unfold sumOp
  calc P₂ * (P₁ + P₂ - 1) = P₂ * P₁ + P₂ * P₂ - P₂ := by noncomm_ring
    _ = P₂ * P₁ + P₂ - P₂ := by rw [h2]
    _ = P₂ * P₁ := by abel

lemma Υinv_mul_sumOp_eq {P₁ P₂ Binv Υinv : A}
    (hB : sumOp P₁ P₂ * Binv = 1) (hΥL : Υinv * katoUpsilon P₁ P₂ = 1)
    (hB2 : katoUpsilon P₁ P₂ = sumOp P₁ P₂ * sumOp P₁ P₂) :
    Υinv * sumOp P₁ P₂ = Binv := by
  calc Υinv * sumOp P₁ P₂
      = Υinv * sumOp P₁ P₂ * (sumOp P₁ P₂ * Binv) := by rw [hB, mul_one]
    _ = (Υinv * (sumOp P₁ P₂ * sumOp P₁ P₂)) * Binv := by noncomm_ring
    _ = (Υinv * katoUpsilon P₁ P₂) * Binv := by rw [← hB2]
    _ = 1 * Binv := by rw [hΥL]
    _ = Binv := one_mul Binv

lemma P1_comm_Υinv {P₁ P₂ Υinv : A} (h1 : P₁ * P₁ = P₁)
    (hΥL : Υinv * katoUpsilon P₁ P₂ = 1) (hΥR : katoUpsilon P₁ P₂ * Υinv = 1) :
    P₁ * Υinv = Υinv * P₁ := by
  have hc : P₁ * katoUpsilon P₁ P₂ = katoUpsilon P₁ P₂ * P₁ :=
    (katoUpsilon_comm_P1 (P₂ := P₂) h1).1.trans (katoUpsilon_comm_P1 (P₂ := P₂) h1).2.symm
  calc P₁ * Υinv = (Υinv * katoUpsilon P₁ P₂) * P₁ * Υinv := by rw [hΥL, one_mul]
    _ = Υinv * (katoUpsilon P₁ P₂ * P₁) * Υinv := by simp only [mul_assoc]
    _ = Υinv * (P₁ * katoUpsilon P₁ P₂) * Υinv := by rw [← hc]
    _ = Υinv * P₁ * (katoUpsilon P₁ P₂ * Υinv) := by noncomm_ring
    _ = Υinv * P₁ := by rw [hΥR, mul_one]

/-- **Longo / Dereziński–Gaß Oblique Cutting Identity**:
On any invertible chart where `B = P₁ + P₂ - 1` has right inverse `Binv` and `Υ = B²` has
two-sided inverse `Υinv`, `obliqueProj P₁ P₂ Υinv = P₁ * Υinv * P₂ = P₁ * Binv`. -/
theorem obliqueProj_eq_P1_mul_Binv {P₁ P₂ Binv Υinv : A}
    (h1 : P₁ * P₁ = P₁)
    (hB : sumOp P₁ P₂ * Binv = 1)
    (hΥL : Υinv * katoUpsilon P₁ P₂ = 1) (hΥR : katoUpsilon P₁ P₂ * Υinv = 1)
    (hB2 : katoUpsilon P₁ P₂ = sumOp P₁ P₂ * sumOp P₁ P₂) :
    obliqueProj P₁ P₂ Υinv = P₁ * Binv := by
  have hcomm := P1_comm_Υinv h1 hΥL hΥR
  have hΥsum := Υinv_mul_sumOp_eq hB hΥL hB2
  unfold obliqueProj
  calc P₁ * Υinv * P₂
      = Υinv * (P₁ * P₂) := by rw [hcomm, mul_assoc]
    _ = Υinv * (P₁ * sumOp P₁ P₂) := by rw [← P1_mul_sumOp h1]
    _ = (Υinv * P₁) * sumOp P₁ P₂ := by noncomm_ring
    _ = (P₁ * Υinv) * sumOp P₁ P₂ := by rw [← hcomm]
    _ = P₁ * (Υinv * sumOp P₁ P₂) := by noncomm_ring
    _ = P₁ * Binv := by rw [hΥsum]

/-- Exact projection/range/kernel relations of the oblique cutting operator
    `Λ := obliqueProj P₁ P₂ Υinv` onto `im P₁` along `ker P₂`. -/
theorem obliqueProj_projections {P₁ P₂ Binv Υinv : A}
    (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂)
    (hBL : Binv * sumOp P₁ P₂ = 1) (hBR : sumOp P₁ P₂ * Binv = 1)
    (hΥL : Υinv * katoUpsilon P₁ P₂ = 1) (hΥR : katoUpsilon P₁ P₂ * Υinv = 1)
    (hB2 : katoUpsilon P₁ P₂ = sumOp P₁ P₂ * sumOp P₁ P₂) :
    let Λ := obliqueProj P₁ P₂ Υinv
    P₁ * Λ = Λ ∧ Λ * P₂ = Λ ∧ Λ * P₁ = P₁ ∧ P₂ * Λ = P₂ := by
  intro Λ
  have hΛ : Λ = P₁ * Binv := obliqueProj_eq_P1_mul_Binv h1 hBR hΥL hΥR hB2
  have hBinv_P1 : Binv * P₁ = P₂ * Binv := by
    calc Binv * P₁ = Binv * P₁ * (sumOp P₁ P₂ * Binv) := by rw [hBR, mul_one]
      _ = Binv * (P₁ * sumOp P₁ P₂) * Binv := by noncomm_ring
      _ = Binv * (P₁ * P₂) * Binv := by rw [P1_mul_sumOp h1]
      _ = Binv * (sumOp P₁ P₂ * P₂) * Binv := by rw [← sumOp_mul_P2 h2]
      _ = (Binv * sumOp P₁ P₂) * P₂ * Binv := by noncomm_ring
      _ = 1 * P₂ * Binv := by rw [hBL]
      _ = P₂ * Binv := by rw [one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΛ, ← mul_assoc, h1]
  · change P₁ * Υinv * P₂ * P₂ = P₁ * Υinv * P₂
    rw [mul_assoc (P₁ * Υinv) P₂ P₂, h2]
  · rw [hΛ]
    calc (P₁ * Binv) * P₁ = P₁ * (Binv * P₁) := by noncomm_ring
      _ = P₁ * (P₂ * Binv) := by rw [hBinv_P1]
      _ = (P₁ * P₂) * Binv := by noncomm_ring
      _ = (P₁ * sumOp P₁ P₂) * Binv := by rw [← P1_mul_sumOp h1]
      _ = P₁ * (sumOp P₁ P₂ * Binv) := by noncomm_ring
      _ = P₁ * 1 := by rw [hBR]
      _ = P₁ := mul_one P₁
  · rw [hΛ]
    calc P₂ * (P₁ * Binv) = (P₂ * P₁) * Binv := by noncomm_ring
      _ = (P₂ * sumOp P₁ P₂) * Binv := by rw [← P2_mul_sumOp h2]
      _ = P₂ * (sumOp P₁ P₂ * Binv) := by noncomm_ring
      _ = P₂ * 1 := by rw [hBR]
      _ = P₂ := mul_one P₂

/-- **Idempotency of Longo's Oblique Cutting Projection (`Λ² = Λ`)**. -/
theorem obliqueProj_idempotent {P₁ P₂ Binv Υinv : A}
    (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂)
    (hBL : Binv * sumOp P₁ P₂ = 1) (hBR : sumOp P₁ P₂ * Binv = 1)
    (hΥL : Υinv * katoUpsilon P₁ P₂ = 1) (hΥR : katoUpsilon P₁ P₂ * Υinv = 1)
    (hB2 : katoUpsilon P₁ P₂ = sumOp P₁ P₂ * sumOp P₁ P₂) :
    obliqueProj P₁ P₂ Υinv * obliqueProj P₁ P₂ Υinv = obliqueProj P₁ P₂ Υinv := by
  have hP := obliqueProj_projections h1 h2 hBL hBR hΥL hΥR hB2
  have hΛ : obliqueProj P₁ P₂ Υinv = P₁ * Binv := obliqueProj_eq_P1_mul_Binv h1 hBR hΥL hΥR hB2
  have hstep :
      obliqueProj P₁ P₂ Υinv * obliqueProj P₁ P₂ Υinv = (obliqueProj P₁ P₂ Υinv * P₁) * Binv := by
    conv_lhs => arg 2; rw [hΛ]
    rw [mul_assoc]
  rw [hstep, hP.2.2.1, hΛ]

end LongoObliqueCutting

/-! ### 2. Potapov–Ginzburg Compactification of the Hyperbolic Horizon Boost -/

section PotapovGinzburgHorizon

open Matrix

/-- Unbounded hyperbolic Rindler/Bogoliubov boost matrix `[[cosh η, sinh η], [sinh η, cosh η]]`. -/
noncomputable def boostMat (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, Real.sinh η;
     Real.sinh η, Real.cosh η]

/-- Potapov–Ginzburg compactified orthogonal rotation `[[sech η, tanh η], [-tanh η, sech η]]`. -/
noncomputable def pgBoostMat (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.cosh η)⁻¹, Real.tanh η;
     -Real.tanh η, (Real.cosh η)⁻¹]

theorem boostMat_det_one (η : ℝ) : (boostMat η).det = 1 := by
  unfold boostMat
  rw [Matrix.det_fin_two]
  simpa [sq] using Real.cosh_sq_sub_sinh_sq η

/-- Exact entrywise Potapov–Ginzburg correspondence for `boostMat η`:
    - `A - B D⁻¹ C = cosh η - sinh η (cosh η)⁻¹ sinh η = (cosh η)⁻¹`,
    - `B D⁻¹ = sinh η (cosh η)⁻¹ = tanh η`. -/
theorem pgBoostMat_entries_of_boostMat (η : ℝ) :
    Real.cosh η - Real.sinh η * (Real.cosh η)⁻¹ * Real.sinh η = (Real.cosh η)⁻¹ ∧
      Real.sinh η * (Real.cosh η)⁻¹ = Real.tanh η := by
  have hc : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have hhyp : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  refine ⟨?_, ?_⟩
  · field_simp [hc]
    linarith
  · rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]

theorem pgBoostMat_unit_circle (η : ℝ) :
    (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 = 1 := by
  have hc : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have hhyp : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]
  linarith

/-- Compactified horizon map lies in `O(2)`: `pgBoostMat η * (pgBoostMat η)ᵀ = 1`. -/
theorem pgBoostMat_mul_transpose (η : ℝ) :
    pgBoostMat η * (pgBoostMat η)ᵀ = 1 := by
  have hcirc := pgBoostMat_unit_circle η
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgBoostMat, Matrix.mul_apply, Fin.sum_univ_two]
  · calc (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹ + Real.tanh η * Real.tanh η
        = (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 := by ring
      _ = 1 := hcirc
  · ring
  · ring
  · calc Real.tanh η * Real.tanh η + (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹
        = (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 := by ring
      _ = 1 := hcirc

theorem pgBoostMat_det_one (η : ℝ) : (pgBoostMat η).det = 1 := by
  unfold pgBoostMat
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcirc := pgBoostMat_unit_circle η
  linarith [show (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹ - Real.tanh η * -Real.tanh η =
    (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 by ring]

end PotapovGinzburgHorizon

/-! ### 3. Krein Wronskian Super-Radiance -/

section KreinSuperradiance

theorem krein_superradiant_star {R : Type*} [Ring R] [StarRing R] (r t : R)
    (h : r * star r - t * star t = 1) : r * star r = 1 + t * star t := by
  calc r * star r = (r * star r - t * star t) + t * star t := (sub_add_cancel _ _).symm
    _ = 1 + t * star t := by rw [h]

/-- **Kerr Super-Radiant Amplification**: whenever frequency sits in the super-radiant band
    `0 < ω < m Ω` with non-zero horizon transmission `T ≠ 0`, Krein Wronskian conservation
    `‖R‖² + ((ω - m Ω)/ω) ‖T‖² = 1` forces reflection exceeding unity (`1 < ‖R‖²`). -/
theorem krein_superradiant_amp {ω mΩ : ℝ} {r t : ℂ}
    (hω : 0 < ω) (hband : ω < mΩ) (ht : t ≠ 0)
    (hwronsk : ‖r‖ ^ 2 + ((ω - mΩ) / ω) * ‖t‖ ^ 2 = 1) :
    1 < ‖r‖ ^ 2 := by
  have ht2 : 0 < ‖t‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ht)
  have hcoef : (ω - mΩ) / ω < 0 := div_neg_of_neg_of_pos (by linarith) hω
  have hneg : ((ω - mΩ) / ω) * ‖t‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hcoef ht2
  linarith

/-- Outside the super-radiant band (`ω ≥ m Ω > 0`), reflection is sub-unitary (`‖R‖² ≤ 1`). -/
theorem krein_subradiant_bound {ω mΩ : ℝ} {r t : ℂ}
    (hω : 0 < ω) (hband : mΩ ≤ ω)
    (hwronsk : ‖r‖ ^ 2 + ((ω - mΩ) / ω) * ‖t‖ ^ 2 = 1) :
    ‖r‖ ^ 2 ≤ 1 := by
  have hcoef : 0 ≤ (ω - mΩ) / ω := div_nonneg (by linarith) hω.le
  have hpos : 0 ≤ ((ω - mΩ) / ω) * ‖t‖ ^ 2 := mul_nonneg hcoef (sq_nonneg _)
  linarith

theorem krein_reflectionless_iff {ω mΩ : ℝ} {r t : ℂ}
    (hwronsk : ‖r‖ ^ 2 + ((ω - mΩ) / ω) * ‖t‖ ^ 2 = 1) :
    ((ω - mΩ) / ω) * ‖t‖ ^ 2 = 1 ↔ r = 0 := by
  constructor
  · intro h1
    have h0 : ‖r‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hr
    rw [hr, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hwronsk
    exact hwronsk

end KreinSuperradiance

/-! ### 4. QNM Exceptional-Point Resolvent Coalescence -/

section ExceptionalPointResolvent

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Uniform closed-form resolvent of `(z • 1 - E)` for any homogeneous quasi-idempotent
    `E * E = λ • E`, valid across both `λ ≠ 0` and the nilpotent exceptional point `λ = 0`. -/
noncomputable def quasiResolvent (E : A) (lam z : ℂ) : A :=
  z⁻¹ • (1 : A) + (z * (z - lam))⁻¹ • E

theorem quasiIdem_resolvent_right {E : A} {lam z : ℂ}
    (hE : E * E = lam • E) (hz : z ≠ 0) (hzl : z - lam ≠ 0) :
    (z • (1 : A) - E) * quasiResolvent E lam z = 1 := by
  have hc : (z * (z * (z - lam))⁻¹) - z⁻¹ - ((z * (z - lam))⁻¹ * lam) = 0 := by
    field_simp [hz, hzl]
    ring
  have h1 : z • (1 : A) * (z⁻¹ • (1 : A)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_mul, one_smul]
  have h2 : z • (1 : A) * ((z * (z - lam))⁻¹ • E) = (z * (z * (z - lam))⁻¹) • E := by
    rw [smul_mul_smul_comm, one_mul]
  have h3 : E * (z⁻¹ • (1 : A)) = z⁻¹ • E := by
    rw [mul_smul_comm, mul_one]
  have h4 : E * ((z * (z - lam))⁻¹ • E) = ((z * (z - lam))⁻¹ * lam) • E := by
    rw [mul_smul_comm, hE, smul_smul]
  unfold quasiResolvent
  calc (z • (1 : A) - E) * (z⁻¹ • (1 : A) + (z * (z - lam))⁻¹ • E)
      = (z • (1 : A) * (z⁻¹ • (1 : A)) + z • (1 : A) * ((z * (z - lam))⁻¹ • E)) -
          (E * (z⁻¹ • (1 : A)) + E * ((z * (z - lam))⁻¹ • E)) := by
          rw [sub_mul, mul_add, mul_add]
    _ = (1 + (z * (z * (z - lam))⁻¹) • E) - (z⁻¹ • E + ((z * (z - lam))⁻¹ * lam) • E) := by
          rw [h1, h2, h3, h4]
    _ = 1 + ((z * (z * (z - lam))⁻¹) - z⁻¹ - ((z * (z - lam))⁻¹ * lam)) • E := by
          rw [sub_smul, sub_smul]
          abel
    _ = 1 + (0 : ℂ) • E := by rw [hc]
    _ = 1 := by rw [zero_smul, add_zero]

theorem quasiIdem_resolvent_left {E : A} {lam z : ℂ}
    (hE : E * E = lam • E) (hz : z ≠ 0) (hzl : z - lam ≠ 0) :
    quasiResolvent E lam z * (z • (1 : A) - E) = 1 := by
  have hc : (z * (z * (z - lam))⁻¹) - z⁻¹ - ((z * (z - lam))⁻¹ * lam) = 0 := by
    field_simp [hz, hzl]
    ring
  have h1 : z⁻¹ • (1 : A) * (z • (1 : A)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, one_mul, one_smul]
  have h2 : ((z * (z - lam))⁻¹ • E) * (z • (1 : A)) = (z * (z * (z - lam))⁻¹) • E := by
    rw [smul_mul_smul_comm, mul_one]
    congr 1
    ring
  have h3 : z⁻¹ • (1 : A) * E = z⁻¹ • E := by
    rw [smul_mul_assoc, one_mul]
  have h4 : ((z * (z - lam))⁻¹ • E) * E = ((z * (z - lam))⁻¹ * lam) • E := by
    rw [smul_mul_assoc, hE, smul_smul]
  unfold quasiResolvent
  calc (z⁻¹ • (1 : A) + (z * (z - lam))⁻¹ • E) * (z • (1 : A) - E)
      = (z⁻¹ • (1 : A) * (z • (1 : A)) + ((z * (z - lam))⁻¹ • E) * (z • (1 : A))) -
          (z⁻¹ • (1 : A) * E + ((z * (z - lam))⁻¹ • E) * E) := by
          rw [add_mul, mul_sub, mul_sub]; abel
    _ = (1 + (z * (z * (z - lam))⁻¹) • E) - (z⁻¹ • E + ((z * (z - lam))⁻¹ * lam) • E) := by
          rw [h1, h2, h3, h4]
    _ = 1 + ((z * (z * (z - lam))⁻¹) - z⁻¹ - ((z * (z - lam))⁻¹ * lam)) • E := by
          rw [sub_smul, sub_smul]; abel
    _ = 1 + (0 : ℂ) • E := by rw [hc]
    _ = 1 := by rw [zero_smul, add_zero]

/-- **Exceptional-Point Jordan Double Pole**: at `λ = 0` (`E * E = 0`), the resolvent develops an
    exact `z⁻² E` double pole. -/
theorem exceptionalPoint_double_pole_resolvent {E : A} {z : ℂ}
    (hnil : E * E = 0) (hz : z ≠ 0) :
    (z • (1 : A) - E) * (z⁻¹ • (1 : A) + (z ^ 2)⁻¹ • E) = 1 ∧
      (z⁻¹ • (1 : A) + (z ^ 2)⁻¹ • E) * (z • (1 : A) - E) = 1 := by
  have hE : E * E = (0 : ℂ) • E := by rw [zero_smul, hnil]
  have hzl : z - (0 : ℂ) ≠ 0 := by simpa using hz
  have hR := quasiIdem_resolvent_right hE hz hzl
  have hL := quasiIdem_resolvent_left hE hz hzl
  have hq : quasiResolvent E 0 z = z⁻¹ • (1 : A) + (z ^ 2)⁻¹ • E := by
    unfold quasiResolvent
    rw [sub_zero, ← pow_two]
  rw [hq] at hR hL
  exact ⟨hR, hL⟩

end ExceptionalPointResolvent

/-! ### 5. Kerr Loxodromic Horizon Generator in `SL(2, ℂ)` -/

section KerrLoxodromic

open Matrix

/-- One-parameter Kerr horizon loxodromic `SL(2, ℂ)` group element
    `diag(exp((κ + i mΩ) t / 2), exp(-(κ + i mΩ) t / 2))`. -/
noncomputable def kerrLoxodromic (κ mΩ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![Complex.exp (((κ : ℂ) + Complex.I * (mΩ : ℂ)) * (t : ℂ) / 2),
      Complex.exp (-(((κ : ℂ) + Complex.I * (mΩ : ℂ)) * (t : ℂ) / 2))]

theorem kerrLoxodromic_det_one (κ mΩ t : ℝ) : (kerrLoxodromic κ mΩ t).det = 1 := by
  unfold kerrLoxodromic
  rw [Matrix.det_diagonal]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem kerrLoxodromic_add (κ mΩ t₁ t₂ : ℝ) :
    kerrLoxodromic κ mΩ (t₁ + t₂) = kerrLoxodromic κ mΩ t₁ * kerrLoxodromic κ mΩ t₂ := by
  unfold kerrLoxodromic
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  match i with
  | 0 =>
      simp only [Matrix.cons_val_zero, Complex.ofReal_add, ← Complex.exp_add]
      congr 1
      ring
  | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_add, ← Complex.exp_add]
      congr 1
      ring

theorem kerrLoxodromic_diag00_norm (κ mΩ t : ℝ) :
    ‖kerrLoxodromic κ mΩ t 0 0‖ = Real.exp (κ * t / 2) := by
  unfold kerrLoxodromic
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Complex.norm_exp]
  congr 1
  have hre : (((κ : ℂ) + Complex.I * (mΩ : ℂ)) * (t : ℂ) / 2).re = κ * t / 2 := by
    simp [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.ofReal_im]
  exact hre

end KerrLoxodromic

end InfoGeometry.Physics.BlackHoleReggeWheelerKrein
