/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Krein.MannheimSHOExceptionalPoints

open Matrix MeasureTheory

section StationaryAndSecondSolution

def shoAlpha (m ω ℏ : ℝ) : ℝ :=
  m * ω / ℏ

def shoE0 (ω ℏ : ℝ) : ℝ :=
  ℏ * ω / 2

def shoPsi0 (m ω ℏ q : ℝ) : ℝ :=
  Real.exp (-(shoAlpha m ω ℏ) * q ^ 2 / 2)

def shoF (m ω ℏ q : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..q, Real.exp (shoAlpha m ω ℏ * y ^ 2)

def shoPsiTilde0 (m ω ℏ q : ℝ) : ℝ :=
  shoPsi0 m ω ℏ q * shoF m ω ℏ q

theorem shoPsi0_hasDerivAt (m ω ℏ q : ℝ) :
    HasDerivAt (shoPsi0 m ω ℏ) (-(shoAlpha m ω ℏ * q) * shoPsi0 m ω ℏ q) q := by
  have hexp : HasDerivAt (fun x : ℝ => -(shoAlpha m ω ℏ) * x ^ 2 / 2)
      (-(shoAlpha m ω ℏ * q)) q := by
    have h2 := ((hasDerivAt_pow 2 q).const_mul (-(shoAlpha m ω ℏ))).div_const 2
    convert h2 using 1
    ring
  have h := hexp.exp
  change HasDerivAt (fun x : ℝ => Real.exp (-(shoAlpha m ω ℏ) * x ^ 2 / 2))
    (-(shoAlpha m ω ℏ * q) * Real.exp (-(shoAlpha m ω ℏ) * q ^ 2 / 2)) q
  convert h using 1
  ring

theorem shoPsi0_secondDeriv (m ω ℏ q : ℝ) :
    HasDerivAt (fun x => -(shoAlpha m ω ℏ * x) * shoPsi0 m ω ℏ x)
      (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ) * shoPsi0 m ω ℏ q) q := by
  have h1 : HasDerivAt (fun x : ℝ => -(shoAlpha m ω ℏ * x)) (-(shoAlpha m ω ℏ)) q := by
    have h0 := ((hasDerivAt_id' q).const_mul (shoAlpha m ω ℏ)).neg
    have hfn : (fun x : ℝ => -(shoAlpha m ω ℏ * x)) = -(fun y : ℝ => shoAlpha m ω ℏ * y) := rfl
    rw [hfn]
    convert h0 using 1
    ring
  have h2 := shoPsi0_hasDerivAt m ω ℏ q
  convert h1.mul h2 using 1
  ring

theorem shoPsi0_stationary_schrodinger {m ω ℏ : ℝ} (hm : m ≠ 0) (hℏ : ℏ ≠ 0) (q : ℝ) :
    -(ℏ ^ 2 / (2 * m)) * (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ) * shoPsi0 m ω ℏ q) +
        (1 / 2 : ℝ) * m * ω ^ 2 * q ^ 2 * shoPsi0 m ω ℏ q =
      shoE0 ω ℏ * shoPsi0 m ω ℏ q := by
  unfold shoAlpha shoE0
  field_simp [hm, hℏ]
  ring

theorem shoF_hasDerivAt (m ω ℏ q : ℝ) :
    HasDerivAt (shoF m ω ℏ) (Real.exp (shoAlpha m ω ℏ * q ^ 2)) q := by
  have hcont : Continuous (fun y : ℝ => Real.exp (shoAlpha m ω ℏ * y ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  exact (hcont.integral_hasStrictDerivAt 0 q).hasDerivAt

theorem shoF_secondDeriv (m ω ℏ q : ℝ) :
    HasDerivAt (fun x => Real.exp (shoAlpha m ω ℏ * x ^ 2))
      (2 * shoAlpha m ω ℏ * q * Real.exp (shoAlpha m ω ℏ * q ^ 2)) q := by
  have hlin : HasDerivAt (fun x : ℝ => shoAlpha m ω ℏ * x ^ 2)
      (2 * shoAlpha m ω ℏ * q) q := by
    simpa [mul_comm, mul_assoc] using (hasDerivAt_pow 2 q).const_mul (shoAlpha m ω ℏ)
  simpa [mul_comm] using hlin.exp

theorem shoPsiTilde0_hasDerivAt (m ω ℏ q : ℝ) :
    HasDerivAt (shoPsiTilde0 m ω ℏ)
      (-(shoAlpha m ω ℏ * q) * shoPsiTilde0 m ω ℏ q + Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2)) q := by
  have h1 := shoPsi0_hasDerivAt m ω ℏ q
  have h2 := shoF_hasDerivAt m ω ℏ q
  have hprod := h1.mul h2
  have hexp : shoPsi0 m ω ℏ q * Real.exp (shoAlpha m ω ℏ * q ^ 2) =
      Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2) := by
    unfold shoPsi0
    rw [← Real.exp_add]
    congr 1
    ring
  change HasDerivAt (fun x => shoPsi0 m ω ℏ x * shoF m ω ℏ x) _ q
  convert hprod using 1
  unfold shoPsiTilde0
  rw [hexp]
  ring

theorem shoPsiTilde0_secondDeriv (m ω ℏ q : ℝ) :
    HasDerivAt
      (fun x => -(shoAlpha m ω ℏ * x) * shoPsiTilde0 m ω ℏ x +
        Real.exp (shoAlpha m ω ℏ * x ^ 2 / 2))
      (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ) * shoPsiTilde0 m ω ℏ q) q := by
  have h1 : HasDerivAt (fun x => -(shoAlpha m ω ℏ * x)) (-(shoAlpha m ω ℏ)) q := by
    have h0 := ((hasDerivAt_id' q).const_mul (shoAlpha m ω ℏ)).neg
    have hfn : (fun x : ℝ => -(shoAlpha m ω ℏ * x)) = -(fun y : ℝ => shoAlpha m ω ℏ * y) := rfl
    rw [hfn]
    convert h0 using 1
    ring
  have h2 := shoPsiTilde0_hasDerivAt m ω ℏ q
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (shoAlpha m ω ℏ * x ^ 2 / 2))
      (shoAlpha m ω ℏ * q * Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2)) q := by
    have hlin : HasDerivAt (fun x : ℝ => shoAlpha m ω ℏ * x ^ 2 / 2)
        (shoAlpha m ω ℏ * q) q := by
      have h := ((hasDerivAt_pow 2 q).const_mul (shoAlpha m ω ℏ)).div_const 2
      convert h using 1
      ring
    simpa [mul_comm] using hlin.exp
  convert (h1.mul h2).add h3 using 1
  ring

theorem shoPsiTilde0_stationary_schrodinger {m ω ℏ : ℝ} (hm : m ≠ 0) (hℏ : ℏ ≠ 0) (q : ℝ) :
    -(ℏ ^ 2 / (2 * m)) *
          (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ) * shoPsiTilde0 m ω ℏ q) +
        (1 / 2 : ℝ) * m * ω ^ 2 * q ^ 2 * shoPsiTilde0 m ω ℏ q =
      shoE0 ω ℏ * shoPsiTilde0 m ω ℏ q := by
  unfold shoAlpha shoE0
  field_simp [hm, hℏ]
  ring

theorem shoF_odd (m ω ℏ q : ℝ) : shoF m ω ℏ (-q) = -shoF m ω ℏ q := by
  unfold shoF
  have hneg : (∫ y in (0 : ℝ)..q, Real.exp (shoAlpha m ω ℏ * (-y) ^ 2)) =
      ∫ y in (-q)..(0 : ℝ), Real.exp (shoAlpha m ω ℏ * y ^ 2) :=
    intervalIntegral.integral_comp_neg (fun y : ℝ => Real.exp (shoAlpha m ω ℏ * y ^ 2))
  simp only [neg_sq] at hneg
  rw [hneg, intervalIntegral.integral_symm]

theorem shoPsiTilde0_odd (m ω ℏ q : ℝ) :
    shoPsiTilde0 m ω ℏ (-q) = -shoPsiTilde0 m ω ℏ q := by
  unfold shoPsiTilde0 shoPsi0
  rw [neg_sq, shoF_odd]
  ring

theorem odd_continuous_integral_zero (h : ℝ → ℝ) (hc : Continuous h)
    (hodd : ∀ q, h (-q) = -h q) (R : ℝ) :
    ∫ q in (-R)..R, h q = 0 := by
  have hi1 : IntervalIntegrable h volume (-R) 0 := hc.intervalIntegrable (-R) 0
  have hi2 : IntervalIntegrable h volume 0 R := hc.intervalIntegrable 0 R
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hcomp : (∫ q in (0 : ℝ)..R, h (-q)) = ∫ q in (-R)..(0 : ℝ), h q :=
    intervalIntegral.integral_comp_neg h
  have hneg : (∫ q in (0 : ℝ)..R, h (-q)) = -(∫ q in (0 : ℝ)..R, h q) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  rw [← hcomp, hneg, neg_add_cancel]

theorem shoPsiTilde0_orthogonal_to_psi0 (m ω ℏ R : ℝ) :
    ∫ q in (-R)..R, shoPsi0 m ω ℏ q * shoPsiTilde0 m ω ℏ q = 0 := by
  have hcont : Continuous (fun q => shoPsi0 m ω ℏ q * shoPsiTilde0 m ω ℏ q) := by
    have hc0 : Continuous (shoPsi0 m ω ℏ) :=
      Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).div_const (2 : ℝ))
    have hcF : Continuous (shoF m ω ℏ) :=
      continuous_iff_continuousAt.mpr fun q => (shoF_hasDerivAt m ω ℏ q).continuousAt
    exact hc0.mul (hc0.mul hcF)
  refine odd_continuous_integral_zero _ hcont (fun q => ?_) R
  have hp0 : shoPsi0 m ω ℏ (-q) = shoPsi0 m ω ℏ q := by simp [shoPsi0]
  rw [hp0, shoPsiTilde0_odd]
  ring

end StationaryAndSecondSolution

section AlternativeVacuumLadderOperators

def loweringAction {m ω ℏ : ℝ} (ψ ψ' : ℝ → ℝ) (q : ℝ) : ℝ :=
  Real.sqrt (shoAlpha m ω ℏ / 2) * (q * ψ q + (shoAlpha m ω ℏ)⁻¹ * ψ' q)

def raisingAction {m ω ℏ : ℝ} (φ φ' : ℝ → ℝ) (q : ℝ) : ℝ :=
  Real.sqrt (shoAlpha m ω ℏ / 2) * (q * φ q - (shoAlpha m ω ℏ)⁻¹ * φ' q)

theorem lowering_psi0_eq_zero {m ω ℏ : ℝ} (hα : shoAlpha m ω ℏ ≠ 0) (q : ℝ) :
    loweringAction (m := m) (ω := ω) (ℏ := ℏ) (shoPsi0 m ω ℏ)
      (fun x => -(shoAlpha m ω ℏ * x) * shoPsi0 m ω ℏ x) q = 0 := by
  unfold loweringAction
  have h0 : q * shoPsi0 m ω ℏ q + (shoAlpha m ω ℏ)⁻¹ * (-(shoAlpha m ω ℏ * q) * shoPsi0 m ω ℏ q) = 0 := by
    field_simp [hα]
    ring
  rw [h0, mul_zero]

theorem lowering_psiTilde0_eq {m ω ℏ : ℝ} (hα : 0 < shoAlpha m ω ℏ) (q : ℝ) :
    loweringAction (m := m) (ω := ω) (ℏ := ℏ) (shoPsiTilde0 m ω ℏ)
      (fun x => -(shoAlpha m ω ℏ * x) * shoPsiTilde0 m ω ℏ x +
        Real.exp (shoAlpha m ω ℏ * x ^ 2 / 2)) q =
      (Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ * Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2) := by
  unfold loweringAction
  have h1 : q * shoPsiTilde0 m ω ℏ q +
      (shoAlpha m ω ℏ)⁻¹ * (-(shoAlpha m ω ℏ * q) * shoPsiTilde0 m ω ℏ q +
        Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2)) =
      (shoAlpha m ω ℏ)⁻¹ * Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2) := by
    field_simp [hα.ne']
    ring
  rw [h1, ← mul_assoc]
  congr 1
  have hsq : Real.sqrt (shoAlpha m ω ℏ / 2) * (shoAlpha m ω ℏ)⁻¹ =
      (Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ := by
    rw [Real.sqrt_div hα.le, Real.sqrt_mul (by norm_num), _root_.mul_inv_rev]
    have hrt : Real.sqrt (shoAlpha m ω ℏ) ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqα : Real.sqrt (shoAlpha m ω ℏ) * Real.sqrt (shoAlpha m ω ℏ) = shoAlpha m ω ℏ :=
      Real.mul_self_sqrt hα.le
    calc (Real.sqrt (shoAlpha m ω ℏ) / Real.sqrt 2) * (shoAlpha m ω ℏ)⁻¹
        = (Real.sqrt (shoAlpha m ω ℏ) / Real.sqrt 2) *
            (Real.sqrt (shoAlpha m ω ℏ) * Real.sqrt (shoAlpha m ω ℏ))⁻¹ := by rw [hsqα]
      _ = (Real.sqrt (shoAlpha m ω ℏ))⁻¹ * (Real.sqrt 2)⁻¹ := by
            field_simp [hrt, hrt2]
  exact hsq

theorem raising_lowering_psiTilde0_eq_zero {m ω ℏ : ℝ} (hα : 0 < shoAlpha m ω ℏ) (q : ℝ) :
    let φ : ℝ → ℝ := fun x =>
      (Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ * Real.exp (shoAlpha m ω ℏ * x ^ 2 / 2)
    let φ' : ℝ → ℝ := fun x =>
      (Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ *
        (shoAlpha m ω ℏ * x * Real.exp (shoAlpha m ω ℏ * x ^ 2 / 2))
    HasDerivAt φ (φ' q) q ∧
      raisingAction (m := m) (ω := ω) (ℏ := ℏ) φ φ' q = 0 := by
  intro φ φ'
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun x : ℝ => shoAlpha m ω ℏ * x ^ 2 / 2) (shoAlpha m ω ℏ * q) q := by
      have h := ((hasDerivAt_pow 2 q).const_mul (shoAlpha m ω ℏ)).div_const 2
      convert h using 1; ring
    have hexp := hlin.exp.const_mul (Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹
    convert hexp using 1
    dsimp [φ']; ring
  · unfold raisingAction
    dsimp [φ, φ']
    have h0 : q * ((Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ * Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2)) -
        (shoAlpha m ω ℏ)⁻¹ * ((Real.sqrt (2 * shoAlpha m ω ℏ))⁻¹ *
          (shoAlpha m ω ℏ * q * Real.exp (shoAlpha m ω ℏ * q ^ 2 / 2))) = 0 := by
      field_simp [hα.ne']
      ring
    rw [h0, mul_zero]

end AlternativeVacuumLadderOperators

section LinearInTimeSolution

def shoGReal (m ω ℏ q : ℝ) : ℝ :=
  -(2 * m / ℏ) *
    ∫ y in (0 : ℝ)..q, Real.exp (shoAlpha m ω ℏ * y ^ 2) *
      ∫ z in (0 : ℝ)..y, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z

theorem shoGReal_hasDerivAt (m ω ℏ q : ℝ) :
    HasDerivAt (shoGReal m ω ℏ)
      (-(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
        ∫ z in (0 : ℝ)..q, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) q := by
  have hF_cont : Continuous (shoF m ω ℏ) :=
    continuous_iff_continuousAt.mpr fun x => (shoF_hasDerivAt m ω ℏ x).continuousAt
  have hinner_cont : Continuous (fun z => Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hF_cont
  have hI_cont : Continuous (fun y => ∫ z in (0 : ℝ)..y,
      Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hinner_cont.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
  have houter_cont : Continuous (fun y => Real.exp (shoAlpha m ω ℏ * y ^ 2) *
      ∫ z in (0 : ℝ)..y, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hI_cont
  have hd := ((houter_cont.integral_hasStrictDerivAt 0 q).hasDerivAt).const_mul (-(2 * m / ℏ))
  change HasDerivAt (fun y => -(2 * m / ℏ) *
      ∫ x in (0 : ℝ)..y, Real.exp (shoAlpha m ω ℏ * x ^ 2) *
        ∫ z in (0 : ℝ)..x, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) _ q
  convert hd using 1
  ring

theorem shoGReal_secondDeriv (m ω ℏ q : ℝ) :
    HasDerivAt
      (fun x => -(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * x ^ 2) *
        ∫ z in (0 : ℝ)..x, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z)
      (2 * shoAlpha m ω ℏ * q *
          (-(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
            ∫ z in (0 : ℝ)..q, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) -
        (2 * m / ℏ) * shoF m ω ℏ q) q := by
  have hF_cont : Continuous (shoF m ω ℏ) :=
    continuous_iff_continuousAt.mpr fun x => (shoF_hasDerivAt m ω ℏ x).continuousAt
  have hinner_cont : Continuous (fun z => Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul hF_cont
  have h1 := (shoF_secondDeriv m ω ℏ q).const_mul (-(2 * m / ℏ))
  have h2 := (hinner_cont.integral_hasStrictDerivAt 0 q).hasDerivAt
  have hprod := h1.mul h2
  have hexp_cancel : -(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
      (Real.exp (-(shoAlpha m ω ℏ) * q ^ 2) * shoF m ω ℏ q) =
      -(2 * m / ℏ) * shoF m ω ℏ q := by
    have h1 : Real.exp (shoAlpha m ω ℏ * q ^ 2) * Real.exp (-(shoAlpha m ω ℏ) * q ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc -(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
          (Real.exp (-(shoAlpha m ω ℏ) * q ^ 2) * shoF m ω ℏ q)
        = -(2 * m / ℏ) * (Real.exp (shoAlpha m ω ℏ * q ^ 2) *
            Real.exp (-(shoAlpha m ω ℏ) * q ^ 2)) * shoF m ω ℏ q := by ring
      _ = -(2 * m / ℏ) * shoF m ω ℏ q := by rw [h1, mul_one]
  have hprod' : HasDerivAt
      (fun x => -(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * x ^ 2) *
        ∫ z in (0 : ℝ)..x, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z)
      ((-(2 * m / ℏ) * (2 * shoAlpha m ω ℏ * q * Real.exp (shoAlpha m ω ℏ * q ^ 2))) *
          (∫ z in (0 : ℝ)..q, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) +
        (-(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2)) *
          (Real.exp (-(shoAlpha m ω ℏ) * q ^ 2) * shoF m ω ℏ q)) q := by
    exact hprod
  convert hprod' using 1
  rw [hexp_cancel]
  ring

theorem shoGReal_odd (m ω ℏ q : ℝ) : shoGReal m ω ℏ (-q) = -shoGReal m ω ℏ q := by
  let I : ℝ → ℝ := fun y =>
    ∫ z in (0 : ℝ)..y, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z
  have hI_even : ∀ y, I (-y) = I y := by
    intro y
    have hcomp : (∫ z in (0 : ℝ)..y,
          Real.exp (-(shoAlpha m ω ℏ) * (-z) ^ 2) * shoF m ω ℏ (-z)) =
        ∫ z in (-y)..(0 : ℝ), Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z :=
      intervalIntegral.integral_comp_neg
        (fun z => Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z)
    simp only [neg_sq, shoF_odd, mul_neg, intervalIntegral.integral_neg] at hcomp
    dsimp [I]
    rw [intervalIntegral.integral_symm, ← hcomp, neg_neg]
  unfold shoGReal
  have hcomp2 : (∫ y in (0 : ℝ)..q, Real.exp (shoAlpha m ω ℏ * (-y) ^ 2) * I (-y)) =
      ∫ y in (-q)..(0 : ℝ), Real.exp (shoAlpha m ω ℏ * y ^ 2) * I y :=
    intervalIntegral.integral_comp_neg (fun y => Real.exp (shoAlpha m ω ℏ * y ^ 2) * I y)
  simp only [neg_sq, hI_even] at hcomp2
  change -(2 * m / ℏ) * ∫ y in (0 : ℝ)..(-q), Real.exp (shoAlpha m ω ℏ * y ^ 2) * I y =
    -(-(2 * m / ℏ) * ∫ y in (0 : ℝ)..q, Real.exp (shoAlpha m ω ℏ * y ^ 2) * I y)
  rw [intervalIntegral.integral_symm, ← hcomp2]
  ring

def shoPsiLin (m ω ℏ q t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * t : ℝ) : ℂ)) *
    ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
    ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ))

theorem shoPsiLin_solves_timeDep_schrodinger {m ω ℏ : ℝ} (hm : m ≠ 0) (hℏ : ℏ ≠ 0) (q t : ℝ) :
    let phase : ℂ := Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * t : ℝ) : ℂ))
    let dPsiDt : ℂ := phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
      ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) *
          ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) +
        (shoF m ω ℏ q : ℂ))
    let u' : ℂ := (t : ℂ) * (Real.exp (shoAlpha m ω ℏ * q ^ 2) : ℂ) +
      Complex.I * ((-(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
        ∫ z in (0 : ℝ)..q, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z : ℝ) : ℂ)
    let u'' : ℂ := (t : ℂ) * ((2 * shoAlpha m ω ℏ * q * Real.exp (shoAlpha m ω ℏ * q ^ 2) : ℝ) : ℂ) +
      Complex.I * ((2 * shoAlpha m ω ℏ * q *
          (-(2 * m / ℏ) * Real.exp (shoAlpha m ω ℏ * q ^ 2) *
            ∫ z in (0 : ℝ)..q, Real.exp (-(shoAlpha m ω ℏ) * z ^ 2) * shoF m ω ℏ z) -
        (2 * m / ℏ) * shoF m ω ℏ q : ℝ) : ℂ)
    let psi'' : ℂ := phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
      ((((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ : ℝ) : ℂ) *
          ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) -
        2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u' + u'')
    HasDerivAt (fun s => shoPsiLin m ω ℏ q s) dPsiDt t ∧
      Complex.I * (ℏ : ℂ) * dPsiDt =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * psi'' +
          (((1 / 2 : ℝ) * m * ω ^ 2 * q ^ 2 : ℝ) : ℂ) * shoPsiLin m ω ℏ q t := by
  intro phase dPsiDt u' u'' psi''
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ => -Complex.I * ((shoE0 ω ℏ / ℏ * s : ℝ) : ℂ))
        (-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((shoE0 ω ℏ / ℏ * s : ℝ) : ℂ))
          ((shoE0 ω ℏ / ℏ : ℝ) : ℂ) t := by
        have hr : HasDerivAt (fun s : ℝ => shoE0 ω ℏ / ℏ * s) (shoE0 ω ℏ / ℏ) t := by
          simpa using (hasDerivAt_id t).const_mul (shoE0 ω ℏ / ℏ)
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
      simpa using h1.const_mul (-Complex.I)
    have hphase : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * s : ℝ) : ℂ)))
        ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) * phase) t := by
      have he : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * s : ℝ) : ℂ)))
          (Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * t : ℝ) : ℂ)) *
            (-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ))) t := hlin.cexp
      have hv : Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * t : ℝ) : ℂ)) *
          (-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) =
          (-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) * phase := by
        dsimp only [phase]; ring
      exact hv ▸ he
    have hu : HasDerivAt (fun s : ℝ => (s : ℂ) * (shoF m ω ℏ q : ℂ) +
          Complex.I * (shoGReal m ω ℏ q : ℂ)) (shoF m ω ℏ q : ℂ) t := by
      have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
      simpa only [one_mul] using
        (hs.mul_const (shoF m ω ℏ q : ℂ)).add_const (Complex.I * (shoGReal m ω ℏ q : ℂ))
    have hmul_deriv : ∀ (f g : ℝ → ℂ) (f' g' : ℂ) (c : ℂ),
        HasDerivAt f f' t → HasDerivAt g g' t →
        HasDerivAt (fun s => f s * c * g s) (f t * c * g' + f' * c * g t) t := by
      intro f g f' g' c hf hg
      have h := (hf.mul_const c).mul hg
      have hv : f' * c * g t + f t * c * g' = f t * c * g' + f' * c * g t := add_comm _ _
      exact hv ▸ h
    have hd_raw := hmul_deriv
      (fun s : ℝ => Complex.exp (-Complex.I * ((shoE0 ω ℏ / ℏ * s : ℝ) : ℂ)))
      (fun s : ℝ => (s : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ))
      ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) * phase)
      (shoF m ω ℏ q : ℂ)
      ((shoPsi0 m ω ℏ q : ℝ) : ℂ)
      hphase hu
    have hval : phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) * (shoF m ω ℏ q : ℂ) +
        ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) * phase) * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
          ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) = dPsiDt := by
      dsimp only [dPsiDt]; ring
    exact hval ▸ hd_raw
  · have hu_eq : u'' - 2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u' =
        -Complex.I * (((2 * m / ℏ) * shoF m ω ℏ q : ℝ) : ℂ) := by
      dsimp [u'', u']
      push_cast
      ring
    have hmain : -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          ((((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ : ℝ) : ℂ) *
              ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) -
            2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u' + u'') +
          (((1 / 2 : ℝ) * m * ω ^ 2 * q ^ 2 : ℝ) : ℂ) *
            ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) =
        Complex.I * (ℏ : ℂ) *
          ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) *
              ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) +
            (shoF m ω ℏ q : ℂ)) := by
      have hreassoc : (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ : ℝ) : ℂ) *
              ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) -
            2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u' + u'' =
          (((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ : ℝ) : ℂ) *
              ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) +
            (u'' - 2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u') := by ring
      rw [hreassoc, hu_eq]
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
      have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
      unfold shoAlpha shoE0
      push_cast
      field_simp [hmC, hℏC]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      ring_nf
      rw [hI3, hI2]
      ring
    dsimp [psi'', dPsiDt, shoPsiLin]
    calc Complex.I * (ℏ : ℂ) * (phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
          ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) *
              ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) +
            (shoF m ω ℏ q : ℂ)))
        = phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) * (Complex.I * (ℏ : ℂ) *
            ((-Complex.I * ((shoE0 ω ℏ / ℏ : ℝ) : ℂ)) *
                ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) +
              (shoF m ω ℏ q : ℂ))) := by ring
      _ = phase * ((shoPsi0 m ω ℏ q : ℝ) : ℂ) *
            (-((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
              ((((shoAlpha m ω ℏ) ^ 2 * q ^ 2 - shoAlpha m ω ℏ : ℝ) : ℂ) *
                  ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ)) -
                2 * ((shoAlpha m ω ℏ * q : ℝ) : ℂ) * u' + u'') +
              (((1 / 2 : ℝ) * m * ω ^ 2 * q ^ 2 : ℝ) : ℂ) *
                ((t : ℂ) * (shoF m ω ℏ q : ℂ) + Complex.I * (shoGReal m ω ℏ q : ℂ))) := by
            rw [← hmain]
      _ = _ := by ring

end LinearInTimeSolution

section StokesWedges

theorem complex_stokesWedge_ray_norm {α : ℝ} (θ r : ℝ) :
    ‖Complex.exp (-((α : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ 2 / 2))‖ =
      Real.exp (-(α * Real.cos (2 * θ) / 2) * r ^ 2) := by
  have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (-((α : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ 2 / 2)).re =
      -(α * Real.cos (2 * θ) / 2) * r ^ 2 := by
    rw [mul_pow, hexp2]
    have hre2 : (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))).re = Real.cos (2 * θ) := by
      rw [Complex.exp_re]
      simp
    have hcalc : (α : ℂ) * (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) * ((r ^ 2 : ℝ) : ℂ)) / 2 =
        Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) * (((α * r ^ 2 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [← Complex.ofReal_pow, hcalc, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hre2]
    ring
  rw [Complex.norm_exp, hre]

theorem eastWestWedge_psi0_integrable {α θ : ℝ} (hα : 0 < α) (hcos : 0 < Real.cos (2 * θ)) :
    Integrable (fun r : ℝ =>
      ‖Complex.exp (-((α : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)) ^ 2 / 2))‖)
      volume := by
  simp_rw [complex_stokesWedge_ray_norm]
  exact integrable_exp_neg_mul_sq (div_pos (mul_pos hα hcos) (by norm_num : (0 : ℝ) < 2))

theorem stokes_wedge_tail_bound {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ u in Set.Ioi r, Real.exp (-α * u ^ 2) ≤ (2 * α * r)⁻¹ * Real.exp (-α * r ^ 2) := by
  have hint : IntegrableOn (fun u => Real.exp (-α * u ^ 2)) (Set.Ioi r) volume :=
    (integrable_exp_neg_mul_sq hα).integrableOn
  have hlim : Filter.Tendsto (fun R => ∫ u in r..R, Real.exp (-α * u ^ 2))
      Filter.atTop (nhds (∫ u in Set.Ioi r, Real.exp (-α * u ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi r hint Filter.tendsto_id
  have hanti : ∀ x : ℝ, HasDerivAt (fun u => -(2 * α * r)⁻¹ * Real.exp (-α * u ^ 2))
      ((x / r) * Real.exp (-α * x ^ 2)) x := by
    intro x
    have hlin : HasDerivAt (fun u : ℝ => -α * u ^ 2) (-2 * α * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (-α)
      convert h using 1; ring
    have hd := (hlin.exp).const_mul (-(2 * α * r)⁻¹)
    convert hd using 1
    field_simp [hα.ne', hr.ne']
  have hbound : ∀ᶠ R in Filter.atTop,
      ∫ u in r..R, Real.exp (-α * u ^ 2) ≤ (2 * α * r)⁻¹ * Real.exp (-α * r ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop r] with R hR
    have hc1 : Continuous (fun u : ℝ => Real.exp (-α * u ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
    have hc2 : Continuous (fun u : ℝ => (u / r) * Real.exp (-α * u ^ 2)) :=
      (continuous_id.div_const r).mul hc1
    have hle : (∫ u in r..R, Real.exp (-α * u ^ 2)) ≤
        ∫ u in r..R, (u / r) * Real.exp (-α * u ^ 2) := by
      refine intervalIntegral.integral_mono_on hR (hc1.intervalIntegrable r R)
        (hc2.intervalIntegrable r R) fun u hu => ?_
      have hur : 1 ≤ u / r := (one_le_div hr).mpr hu.1
      calc Real.exp (-α * u ^ 2) = 1 * Real.exp (-α * u ^ 2) := (one_mul _).symm
        _ ≤ (u / r) * Real.exp (-α * u ^ 2) :=
            mul_le_mul_of_nonneg_right hur (Real.exp_pos _).le
    have hftc : (∫ u in r..R, (u / r) * Real.exp (-α * u ^ 2)) =
        (2 * α * r)⁻¹ * Real.exp (-α * r ^ 2) - (2 * α * r)⁻¹ * Real.exp (-α * R ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hanti x)
        (hc2.intervalIntegrable r R)]
      ring
    have htail : 0 ≤ (2 * α * r)⁻¹ * Real.exp (-α * R ^ 2) := by positivity
    linarith
  exact le_of_tendsto hlim hbound

theorem northSouthWedge_erfi_decay {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Real.exp (α * r ^ 2 / 2) * ∫ u in Set.Ioi r, Real.exp (-α * u ^ 2) ≤
      (2 * α * r)⁻¹ * Real.exp (-α * r ^ 2 / 2) := by
  have h1 := mul_le_mul_of_nonneg_left (stokes_wedge_tail_bound hα hr)
    (Real.exp_pos (α * r ^ 2 / 2)).le
  calc Real.exp (α * r ^ 2 / 2) * ∫ u in Set.Ioi r, Real.exp (-α * u ^ 2)
      ≤ Real.exp (α * r ^ 2 / 2) * ((2 * α * r)⁻¹ * Real.exp (-α * r ^ 2)) := h1
    _ = (2 * α * r)⁻¹ * (Real.exp (α * r ^ 2 / 2) * Real.exp (-α * r ^ 2)) := by ring
    _ = (2 * α * r)⁻¹ * Real.exp (-α * r ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

end StokesWedges

section ExceptionalPointPTJordanZeroNorm

def sigma1C : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def ptSymHam (E γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(E : ℂ) + Complex.I * (γ : ℂ), (γ : ℂ);
     (γ : ℂ), (E : ℂ) - Complex.I * (γ : ℂ)]

private def ptSymHam01 : Matrix (Fin 2) (Fin 2) ℂ := ptSymHam 0 1

theorem ptSymHam_sigma1C_noncomm :
    ptSymHam01 * sigma1C ≠ sigma1C * ptSymHam01 := by
  intro h
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 0 1).im) h
  simp [ptSymHam01, ptSymHam, sigma1C, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

def ptAntilinear (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  sigma1C *ᵥ (star v)

theorem ptAntilinear_antilinear (a b : ℂ) (u v : Fin 2 → ℂ) :
    ptAntilinear (a • u + b • v) = star a • ptAntilinear u + star b • ptAntilinear v := by
  unfold ptAntilinear
  rw [star_add, star_smul, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem ptAntilinear_involutive (v : Fin 2 → ℂ) :
    ptAntilinear (ptAntilinear v) = v := by
  ext i
  fin_cases i <;>
    simp [ptAntilinear, sigma1C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ptSymHam_antilinear_PT_symmetry (E γ : ℝ) (v : Fin 2 → ℂ) :
    ptAntilinear (ptSymHam E γ *ᵥ v) = ptSymHam E γ *ᵥ ptAntilinear v := by
  ext i
  fin_cases i <;>
    simp [ptAntilinear, ptSymHam, sigma1C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

theorem ptSymHam_pseudoHermitian_sigma1 (E γ : ℝ) :
    sigma1C * ptSymHam E γ * sigma1C = (ptSymHam E γ)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptSymHam, sigma1C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring

theorem ptSymHam_jordan_exceptional_point (E γ : ℝ) :
    (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptSymHam, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (γ : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination (γ : ℂ) ^ 2 * Complex.I_sq

theorem ptSymHam_nonHermitian {E γ : ℝ} (hγ : γ ≠ 0) :
    (ptSymHam E γ)ᴴ ≠ ptSymHam E γ := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
  simp [ptSymHam, Matrix.conjTranspose_apply] at h00
  exact hγ (by linarith)

def ptEvolution (E γ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) •
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (t : ℂ)) • (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))

theorem ptEvolution_schrodinger (E γ t : ℝ) :
    Complex.I • ((-Complex.I * (E : ℂ)) • ptEvolution E γ t -
        Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) •
          (Complex.I • (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))) =
      ptSymHam E γ * ptEvolution E γ t := by
  have hstep : ∀ (N : Matrix (Fin 2) (Fin 2) ℂ) (Ec tc ph : ℂ), N * N = 0 →
      Complex.I • ((-Complex.I * Ec) • (ph • (1 - (Complex.I * tc) • N)) -
          ph • (Complex.I • N)) =
        (Ec • 1 + N) * (ph • (1 - (Complex.I * tc) • N)) := by
    intro N Ec tc ph hN2
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : Complex.I * (-Complex.I * Ec) * ph = ph * Ec := by
      linear_combination (-(Ec * ph)) * hII
    have h3 : Complex.I * ph * Complex.I = -ph := by
      linear_combination ph * hII
    rw [Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hN2, smul_zero, sub_zero,
      smul_sub, smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul, h1, mul_assoc ph Ec (Complex.I * tc), h3]
    simp only [smul_sub, smul_smul, neg_smul, sub_neg_eq_add]
  have hN2 : (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [← sq]; exact ptSymHam_jordan_exceptional_point E γ
  have h := hstep (ptSymHam E γ - (E : ℂ) • 1) (E : ℂ) (t : ℂ)
    (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) hN2
  rw [show (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (ptSymHam E γ - (E : ℂ) • 1) =
      ptSymHam E γ by abel] at h
  exact h

theorem ptEvolution_add (E γ t₁ t₂ : ℝ) :
    ptEvolution E γ (t₁ + t₂) = ptEvolution E γ t₁ * ptEvolution E γ t₂ := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := ptSymHam E γ - (E : ℂ) • 1
  have hN2 : N * N = 0 := by rw [← sq]; exact ptSymHam_jordan_exceptional_point E γ
  have hexp : Complex.exp (-Complex.I * (((E * (t₁ + t₂) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((E * t₁ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((E * t₂ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold ptEvolution
  change Complex.exp (-Complex.I * (((E * (t₁ + t₂) : ℝ) : ℂ))) • (1 - (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) • N) =
    (Complex.exp (-Complex.I * ((E * t₁ : ℝ) : ℂ)) • (1 - (Complex.I * (t₁ : ℂ)) • N)) *
      (Complex.exp (-Complex.I * ((E * t₂ : ℝ) : ℂ)) • (1 - (Complex.I * (t₂ : ℂ)) • N))
  rw [hexp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, sub_zero]
  push_cast
  rw [mul_add, add_smul]
  abel

private lemma ptEvolution_unitary_aux (A B C : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ)
    (hBA : B * A = A * C) (hBAC : B * A * C = 0) :
    (1 - (-a) • B) * A * (1 - a • C) = A := by
  have h1 : (1 - (-a) • B) * A = A + a • (B * A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, neg_smul, sub_neg_eq_add]
  rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hBAC, smul_zero, add_zero, hBA, add_sub_cancel_right]

private lemma ptSymHam_sub_E_pseudoHermitian (E γ : ℝ) :
    (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * sigma1C =
      sigma1C * (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptSymHam, sigma1C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem ptEvolution_sigma1_unitary (E γ t : ℝ) :
    (ptEvolution E γ t)ᴴ * sigma1C * ptEvolution E γ t = sigma1C := by
  have hN := ptSymHam_sub_E_pseudoHermitian E γ
  have hN2 : (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [← sq]; exact ptSymHam_jordan_exceptional_point E γ
  have hNH_N : (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * sigma1C *
      (ptSymHam E γ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [hN, Matrix.mul_assoc, hN2, Matrix.mul_zero]
  have hexp_conj : star (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) *
      Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, ← Complex.exp_add,
      show Complex.I * ((E * t : ℝ) : ℂ) + -Complex.I * ((E * t : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hconj : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [ptEvolution, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hexp_conj, one_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hconj]
  exact ptEvolution_unitary_aux sigma1C (ptSymHam E γ - (E : ℂ) • 1)ᴴ
    (ptSymHam E γ - (E : ℂ) • 1) (Complex.I * (t : ℂ)) hN hNH_N

private lemma star_mulVec_dotProduct_matrix (U S : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ₁ ψ₂ : Fin 2 → ℂ) :
    star (U *ᵥ ψ₁) ⬝ᵥ (S *ᵥ (U *ᵥ ψ₂)) =
      star ψ₁ ⬝ᵥ ((Uᴴ * S * U) *ᵥ ψ₂) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', mul_add, add_mul,
    mul_assoc, mul_comm, mul_left_comm]
  abel

theorem ptSymHam_sigma1_inner_time_independent (E γ t : ℝ) (ψ₁ ψ₂ : Fin 2 → ℂ) :
    star (ptEvolution E γ t *ᵥ ψ₁) ⬝ᵥ (sigma1C *ᵥ (ptEvolution E γ t *ᵥ ψ₂)) =
      star ψ₁ ⬝ᵥ (sigma1C *ᵥ ψ₂) := by
  rw [star_mulVec_dotProduct_matrix, ptEvolution_sigma1_unitary]

theorem ptSymHam_zero_norm_eigenstate (E γ : ℝ) :
    let v₀ : Fin 2 → ℂ := ![1, -Complex.I]
    let v₁ : Fin 2 → ℂ := ![-Complex.I / 2, 1 / 2]
    ptSymHam E γ *ᵥ v₀ = (E : ℂ) • v₀ ∧
      ptSymHam E γ *ᵥ v₁ = (E : ℂ) • v₁ + (γ : ℂ) • v₀ ∧
      star v₀ ⬝ᵥ (sigma1C *ᵥ v₀) = 0 ∧
      star v₀ ⬝ᵥ (sigma1C *ᵥ v₁) = 1 := by
  intro v₀ v₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [v₀, ptSymHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [v₀, ptSymHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [show ((E : ℂ) - Complex.I * (γ : ℂ)) * Complex.I =
        (E : ℂ) * Complex.I - (γ : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]
      ring
  · ext i; fin_cases i
    · simp [v₀, v₁, ptSymHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-(γ : ℂ) / 2) * Complex.I_sq
    · simp [v₀, v₁, ptSymHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · simp [v₀, sigma1C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · simp [v₀, v₁, sigma1C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linear_combination (-(1 / 2 : ℂ)) * Complex.I_sq

end ExceptionalPointPTJordanZeroNorm

end InfoGeometry.Krein.MannheimSHOExceptionalPoints
