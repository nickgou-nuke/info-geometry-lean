/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Hong–Ou–Mandel Two-Boson Coalescence vs. Classical Coincidence Floor

Formalizes two-quantum bosonic interference at a balanced beam splitter and its
separation from distinguishable classical particles:

1. **Unitary balanced beam splitter on `Mat2C`:**
   `uBS = invSqrt2C • !![1, i; i, 1]` satisfies `uBS * uBSᴴ = 1` and `uBSᴴ * uBS = 1`.
2. **Exact Hong–Ou–Mandel algebraic cancellation in `MvPolynomial (Fin 2) ℂ`:**
   transforming `a₁† a₂†` via `U_BS` produces `(i / 2) • (a₁†² + a₂†²)`, with
   identically zero `(1, 1)` coincidence amplitude (`coeff (single 0 1 + single 1 1) = 0`).
3. **Quantum vs. Classical Coincidence Separation:**
   for any beam-splitter transmittance `T ∈ [0, 1]`, distinguishable particles have
   coincidence probability `T² + (1 - T)² ≥ 1/2`, whereas indistinguishable bosons
   achieve `P_HOM(T) = (2T - 1)²` (`0 < 1/2` at `T = 1/2`). Partial mode overlap
   `V ∈ [0, 1]` yields `P(T, V) = T² + (1 - T)² - 2 T (1 - T) V²`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Quantum.HongOuMandelCoalescence

open Matrix
open InfoGeometry.Algebra.FiniteSpin

/-! ## 1. Pure scalar identities for unitary normalization & coincidence bounds -/

private lemma scalar_inv_sqrt2_sq :
    ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith [hsq]

private lemma invSqrt2C_val_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, scalar_inv_sqrt2_sq]
  push_cast
  norm_num

private lemma invSqrt2_absurd_neg {x : ℝ} (hx : 0 < x) (heq : -x = x) : False := by
  have hzero : x = 0 := by linarith [heq]
  exact ne_of_gt hx hzero

private lemma scalar_classical_floor (T : ℝ) :
    1 / 2 + 2 * (T - 1 / 2) ^ 2 = T ^ 2 + (1 - T) ^ 2 := by
  ring

private lemma scalar_partial_hom_at_half (V : ℝ) :
    (1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2 - 2 * (1 / 2) * (1 - 1 / 2) * V ^ 2 =
      (1 - V ^ 2) / 2 := by
  ring

/-! ## 2. Balanced beam-splitter unitary on `Mat2C` -/

def invSqrt2C : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

def uBS : Mat2C := invSqrt2C • !![1, Complex.I; Complex.I, 1]

/-- Closed non-commutativity witness for `Mat2C`. -/
theorem mat2C_uBS_noncomm_witness :
    uBS * !![(1 : ℂ), 0; 0, -1] ≠ !![(1 : ℂ), 0; 0, -1] * uBS := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => (M 0 1).im) hEq
  simp [uBS, Matrix.mul_apply, Fin.sum_univ_two, invSqrt2C] at h01
  have hpos : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  exact invSqrt2_absurd_neg hpos h01

theorem uBS_mul_conjTranspose : uBS * uBSᴴ = (1 : Mat2C) := by
  unfold uBS
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : invSqrt2C * star invSqrt2C = (1 / 2 : ℂ) := by
    have hc : star invSqrt2C = invSqrt2C := Complex.conj_ofReal _
    rw [hc]
    exact invSqrt2C_val_sq
  rw [hstar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Fin.isValue]
      simp <;> norm_num

theorem uBS_conjTranspose_mul : uBSᴴ * uBS = (1 : Mat2C) := by
  unfold uBS
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
    have hc : star invSqrt2C = invSqrt2C := Complex.conj_ofReal _
    rw [hc]
    exact invSqrt2C_val_sq
  rw [hstar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Fin.isValue]
      simp <;> norm_num

/-! ## 3. Exact Hong–Ou–Mandel algebraic cancellation in two-mode Fock space -/

local notation "BosonModes" => MvPolynomial (Fin 2) ℂ

def a1Dag : BosonModes := MvPolynomial.X 0
def a2Dag : BosonModes := MvPolynomial.X 1

def bsMode1Out : BosonModes :=
  MvPolynomial.C invSqrt2C * (a1Dag + MvPolynomial.C Complex.I * a2Dag)

def bsMode2Out : BosonModes :=
  MvPolynomial.C invSqrt2C * (MvPolynomial.C Complex.I * a1Dag + a2Dag)

/-- **Hong–Ou–Mandel Coalescence Identity:**
Passing the two-boson Fock product `a₁† a₂†` through a balanced beam splitter yields
`(i / 2) * (a₁†² + a₂†²)`: two indistinguishable bosons always exit together. -/
theorem hongOuMandel_coalescence :
    bsMode1Out * bsMode2Out = MvPolynomial.C (Complex.I / 2 : ℂ) * (a1Dag ^ 2 + a2Dag ^ 2) := by
  unfold bsMode1Out bsMode2Out a1Dag a2Dag invSqrt2C
  calc
    (MvPolynomial.C (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) : BosonModes) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 2)) *
        ((MvPolynomial.C (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) : BosonModes) *
          (MvPolynomial.C Complex.I * MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)))
        = MvPolynomial.C ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (MvPolynomial.C Complex.I * MvPolynomial.X (0 : Fin 2) ^ 2 +
              MvPolynomial.C (1 + Complex.I * Complex.I) *
                (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) +
              MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 2) ^ 2) := by
          simp only [map_add, map_mul, map_one]
          ring
    _ = MvPolynomial.C (1 / 2 : ℂ) *
          (MvPolynomial.C Complex.I * MvPolynomial.X (0 : Fin 2) ^ 2 +
            MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 2) ^ 2) := by
          have hi2 : (1 + Complex.I * Complex.I : ℂ) = 0 := by
            rw [Complex.I_mul_I]
            norm_num
          rw [invSqrt2C_val_sq, hi2, map_zero, zero_mul, add_zero]
    _ = MvPolynomial.C (Complex.I / 2 : ℂ) *
          (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2) := by
          rw [← mul_add, ← mul_assoc, ← map_mul]
          have hdiv : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
          rw [hdiv]

/-- **Exact Hong–Ou–Mandel Dip:** the `(1, 1)` two-port coincidence amplitude is
identically zero (`0`). -/
theorem hongOuMandel_coincidence_zero :
    (bsMode1Out * bsMode2Out).coeff
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = 0 := by
  rw [hongOuMandel_coalescence]
  unfold a1Dag a2Dag
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul,
    AddMonoidAlgebra.coeff_add]
  have hne0 : Finsupp.single (0 : Fin 2) 2 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at h1
  have hne1 : Finsupp.single (1 : Fin 2) 2 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at h0
  simp [hne0, hne1]

/-! ## 4. Classical coincidence floor `1/2` vs. quantum HOM dip `0` -/

/-- Coincidence probability for distinguishable classical particles at a beam splitter
with transmittance `T`: `P_cl(T) = T² + (1 - T)²`. -/
def classicalCoincidence (T : ℝ) : ℝ :=
  T ^ 2 + (1 - T) ^ 2

/-- Coincidence probability for indistinguishable bosons with transmittance `T`
and overlap visibility `V ∈ [0, 1]`: `P(T, V) = T² + (1 - T)² - 2 T (1 - T) V²`. -/
def partialHomCoincidence (T V : ℝ) : ℝ :=
  T ^ 2 + (1 - T) ^ 2 - 2 * T * (1 - T) * V ^ 2

theorem classicalCoincidence_ge_half (T : ℝ) :
    (1 / 2 : ℝ) ≤ classicalCoincidence T := by
  unfold classicalCoincidence
  rw [← scalar_classical_floor T]
  have hsq : 0 ≤ 2 * (T - 1 / 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

theorem partialHomCoincidence_at_half (V : ℝ) :
    partialHomCoincidence (1 / 2) V = (1 - V ^ 2) / 2 :=
  scalar_partial_hom_at_half V

/-- At a `50:50` beam splitter (`T = 1/2`), perfect bosonic indistinguishability (`V = 1`)
achieves `0` coincidences, strictly violating the universal classical floor `1/2`. -/
theorem quantum_hom_beats_classical_floor (T : ℝ) :
    partialHomCoincidence (1 / 2) 1 < classicalCoincidence T := by
  rw [partialHomCoincidence_at_half]
  norm_num
  linarith [classicalCoincidence_ge_half T]

end InfoGeometry.Quantum.HongOuMandelCoalescence
