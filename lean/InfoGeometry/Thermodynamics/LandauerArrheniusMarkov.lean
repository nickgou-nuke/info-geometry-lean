/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import InfoGeometry.Inference.FiniteGibbsThermodynamicIdentity
import InfoGeometry.Canonical.LandauerCramerRaoBoundBridge

set_option autoImplicit false

/-!
# Landauer (1961) Two-State Arrhenius Markov Kinetics & 3-Bit Erasure

This module formalizes the exact finite-state Markov kinetics, switching-time
scaling, and 3-bit logical-erasure entropy reduction from R. Landauer,
"Irreversibility and Heat Generation in the Computing Process"
(IBM J. Res. Develop. 5(3), 1961, pp. 261-269):

1. **Two-State Arrhenius Markov Master Equation (Eqs. 5.1-5.4):**
   - Transition rates `k_AB = ν * exp (-(U - U_A) / (kB * T))` and
     `k_BA = ν * exp (-(U - U_B) / (kB * T))`.
   - The `2 × 2` Markov generator matrix `K` satisfies `K.det = 0` and
     `K.trace = -2 * ν * exp (-(U - U₀) / (kB * T)) * cosh (Δ / (kB * T))`,
     where `U₀ = (U_A + U_B) / 2` and `Δ = (U_A - U_B) / 2`.
   - The Boltzmann stationary distribution `nEq` satisfies detailed balance
     `nEq 0 / nEq 1 = exp ((U_B - U_A) / (kB * T))` and `K *ᵥ nEq = 0`.
   - Via `HasDerivAt`, the exponential relaxation trajectory
     `n(t) = nEq + exp (-t / τ) • (n₀ - nEq)` (for conserved unit population,
     and its general affine-line projection for arbitrary `n₀ : Fin 2 → ℝ`)
     satisfies the exact master ODE `d/dt (n t i) = (K *ᵥ n t) i` for `i : Fin 2`.

2. **Einstein Drift-Diffusion Switching Ratio (Eqs. 5.5-5.8):**
   - `τ_s / τ_0 = 4 * kB * T / Δ`.

3. **Three-Bit Fig. 5 Entropy Reduction & Switching Fidelity (pp. 265-266, Eqs. 6.1-6.5):**
   - Exact discrete Gibbs entropy drop between 8 uniform states and the merged
     Fig. 5 distribution `(1/8, 1/8, 3/8, 3/8)`:
     `S_unif - S_merged = (3 / 4 : ℝ) * kB * log 3 > 0`.
   - Switching retention lower bounds from `T_s / τ_s < (1/2) * exp (-Δ / (kB * T))`.
-/

noncomputable section

namespace InfoGeometry.Thermodynamics.LandauerArrheniusMarkov

open scoped BigOperators
open Matrix

/-! ### 1. Two-State Arrhenius Rates, Generator, and Boltzmann Equilibrium -/

/-- Arrhenius escape rate `k_{AB}` from well `A` over barrier `U`:
`k_{AB} = ν * exp (-(U - U_A) / (kB * T))`. -/
def arrheniusRateAB (ν U U_A kB T : ℝ) : ℝ :=
  ν * Real.exp (-(U - U_A) / (kB * T))

/-- Arrhenius escape rate `k_{BA}` from well `B` over barrier `U`:
`k_{BA} = ν * exp (-(U - U_B) / (kB * T))`. -/
def arrheniusRateBA (ν U U_B kB T : ℝ) : ℝ :=
  ν * Real.exp (-(U - U_B) / (kB * T))

/-- Midpoint well energy `U₀ = (U_A + U_B) / 2`. -/
def midpointBarrier (U_A U_B : ℝ) : ℝ :=
  (U_A + U_B) / 2

/-- Half-bias asymmetry energy `Δ = (U_A - U_B) / 2`. -/
def barrierAsymmetry (U_A U_B : ℝ) : ℝ :=
  (U_A - U_B) / 2

/-- Relaxation rate `τ⁻¹ = 2 * ν * exp (-(U - U₀) / (kB * T)) * cosh (Δ / (kB * T))`
(Landauer 1961, Eq. 5.3). -/
def relaxationRate (ν U U_A U_B kB T : ℝ) : ℝ :=
  2 * ν * Real.exp (-(U - midpointBarrier U_A U_B) / (kB * T)) *
    Real.cosh (barrierAsymmetry U_A U_B / (kB * T))

/-- Relaxation time constant `τ` satisfying `τ⁻¹ = relaxationRate ν U U_A U_B kB T`. -/
def relaxationTime (ν U U_A U_B kB T : ℝ) : ℝ :=
  (relaxationRate ν U U_A U_B kB T)⁻¹

/-- Zero-bias barrier relaxation time `τ₀ = (2 * ν * exp (-(U - U₀) / (kB * T)))⁻¹`
(Landauer 1961, Eq. 5.4). -/
def symmetricRelaxationTime (ν U U_A U_B kB T : ℝ) : ℝ :=
  (2 * ν * Real.exp (-(U - midpointBarrier U_A U_B) / (kB * T)))⁻¹

/-- `2 × 2` Markov master-equation generator matrix `K` (Landauer 1961, Eq. 5.1):
`K = !![-k_AB, k_BA; k_AB, -k_BA]`. -/
def markovGenerator (ν U U_A U_B kB T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-arrheniusRateAB ν U U_A kB T, arrheniusRateBA ν U U_B kB T;
     arrheniusRateAB ν U U_A kB T, -arrheniusRateBA ν U U_B kB T]

/-- Normalized Boltzmann stationary population vector `nEq : Fin 2 → ℝ` for the
two-state system at energies `U_A`, `U_B` and temperature `T`. -/
def boltzmannEq (U_A U_B kB T : ℝ) : Fin 2 → ℝ :=
  let wA := Real.exp (-U_A / (kB * T))
  let wB := Real.exp (-U_B / (kB * T))
  ![wA / (wA + wB), wB / (wA + wB)]

theorem arrheniusRateAB_pos {ν : ℝ} (hν : 0 < ν) (U U_A kB T : ℝ) :
    0 < arrheniusRateAB ν U U_A kB T :=
  mul_pos hν (Real.exp_pos _)

theorem arrheniusRateBA_pos {ν : ℝ} (hν : 0 < ν) (U U_B kB T : ℝ) :
    0 < arrheniusRateBA ν U U_B kB T :=
  mul_pos hν (Real.exp_pos _)

theorem relaxationRate_pos {ν : ℝ} (hν : 0 < ν) (U U_A U_B kB T : ℝ) :
    0 < relaxationRate ν U U_A U_B kB T := by
  unfold relaxationRate
  have h2ν : 0 < 2 * ν := mul_pos (by norm_num) hν
  have hexp : 0 < Real.exp (-(U - midpointBarrier U_A U_B) / (kB * T)) := Real.exp_pos _
  have hcosh : 0 < Real.cosh (barrierAsymmetry U_A U_B / (kB * T)) := Real.cosh_pos _
  exact mul_pos (mul_pos h2ν hexp) hcosh

theorem relaxationTime_pos {ν : ℝ} (hν : 0 < ν) (U U_A U_B kB T : ℝ) :
    0 < relaxationTime ν U U_A U_B kB T :=
  inv_pos.mpr (relaxationRate_pos hν U U_A U_B kB T)

/-- Landauer (1961) Eq. 5.2–5.3 scalar sum identity:
`k_{AB} + k_{BA} = 2 * ν * exp (-(U - U₀) / (kB * T)) * cosh (Δ / (kB * T))`. -/
theorem arrheniusRate_sum_eq_relaxationRate (ν U U_A U_B kB T : ℝ)
    (hkB : kB ≠ 0) (hT : T ≠ 0) :
    arrheniusRateAB ν U U_A kB T + arrheniusRateBA ν U U_B kB T =
      relaxationRate ν U U_A U_B kB T := by
  unfold arrheniusRateAB arrheniusRateBA relaxationRate midpointBarrier barrierAsymmetry
  have hkBT : kB * T ≠ 0 := mul_ne_zero hkB hT
  have hargA : -(U - U_A) / (kB * T) =
      -(U - (U_A + U_B) / 2) / (kB * T) + ((U_A - U_B) / 2) / (kB * T) := by
    field_simp [hkBT]
    ring
  have hargB : -(U - U_B) / (kB * T) =
      -(U - (U_A + U_B) / 2) / (kB * T) + -(((U_A - U_B) / 2) / (kB * T)) := by
    field_simp [hkBT]
    ring
  rw [hargA, hargB, Real.exp_add, Real.exp_add, Real.cosh_eq]
  ring

/-- Landauer (1961) Eq. 5.4: `τ⁻¹ = τ₀⁻¹ * cosh (Δ / (kB * T))`. -/
theorem relaxationRate_eq_symmetric_mul_cosh (ν U U_A U_B kB T : ℝ) :
    relaxationRate ν U U_A U_B kB T =
      (symmetricRelaxationTime ν U U_A U_B kB T)⁻¹ *
        Real.cosh (barrierAsymmetry U_A U_B / (kB * T)) := by
  unfold relaxationRate symmetricRelaxationTime
  rw [inv_inv]

private theorem markov_det_scalar (a b : ℝ) :
    (-a) * (-b) - b * a = 0 := by
  ring

private theorem markov_trace_scalar (a b : ℝ) :
    (-a) + (-b) = -(a + b) := by
  ring

private theorem neg_mul_assoc3 (a b c d : ℝ) :
    -(a * b * c * d) = -a * b * c * d := by
  ring

/-- The `2 × 2` Markov generator has zero determinant (`λ₁ = 0`). -/
theorem markovGenerator_det_eq_zero (ν U U_A U_B kB T : ℝ) :
    (markovGenerator ν U U_A U_B kB T).det = 0 := by
  rw [markovGenerator, Matrix.det_fin_two]
  exact markov_det_scalar (arrheniusRateAB ν U U_A kB T) (arrheniusRateBA ν U U_B kB T)

/-- Landauer (1961) Eq. 5.3 trace identity:
`K.trace = -2 * ν * exp (-(U - U₀) / (kB * T)) * cosh (Δ / (kB * T))`. -/
theorem markovGenerator_trace (ν U U_A U_B kB T : ℝ) (hkB : kB ≠ 0) (hT : T ≠ 0) :
    (markovGenerator ν U U_A U_B kB T).trace =
      -2 * ν * Real.exp (-(U - midpointBarrier U_A U_B) / (kB * T)) *
        Real.cosh (barrierAsymmetry U_A U_B / (kB * T)) := by
  rw [markovGenerator, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [markov_trace_scalar, arrheniusRate_sum_eq_relaxationRate ν U U_A U_B kB T hkB hT]
  unfold relaxationRate
  exact neg_mul_assoc3 2 ν (Real.exp (-(U - midpointBarrier U_A U_B) / (kB * T)))
    (Real.cosh (barrierAsymmetry U_A U_B / (kB * T)))

theorem boltzmannEq_pos (U_A U_B kB T : ℝ) (i : Fin 2) :
    0 < boltzmannEq U_A U_B kB T i := by
  unfold boltzmannEq
  have hA : 0 < Real.exp (-U_A / (kB * T)) := Real.exp_pos _
  have hB : 0 < Real.exp (-U_B / (kB * T)) := Real.exp_pos _
  fin_cases i
  · exact div_pos hA (add_pos hA hB)
  · exact div_pos hB (add_pos hA hB)

theorem boltzmannEq_sum_pair (U_A U_B kB T : ℝ) :
    boltzmannEq U_A U_B kB T 0 + boltzmannEq U_A U_B kB T 1 = 1 := by
  unfold boltzmannEq
  have hZ : Real.exp (-U_A / (kB * T)) + Real.exp (-U_B / (kB * T)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← add_div, div_self hZ]

theorem boltzmannEq_sum_eq_one (U_A U_B kB T : ℝ) :
    ∑ i : Fin 2, boltzmannEq U_A U_B kB T i = 1 := by
  rw [Fin.sum_univ_two]
  exact boltzmannEq_sum_pair U_A U_B kB T

/-- Boltzmann equilibrium population ratio (Landauer 1961, p. 267):
`nEq 0 / nEq 1 = exp ((U_B - U_A) / (kB * T))`. -/
theorem boltzmannEq_ratio (U_A U_B kB T : ℝ) :
    boltzmannEq U_A U_B kB T 0 / boltzmannEq U_A U_B kB T 1 =
      Real.exp ((U_B - U_A) / (kB * T)) := by
  unfold boltzmannEq
  have hZ : Real.exp (-U_A / (kB * T)) + Real.exp (-U_B / (kB * T)) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  congr 1
  ring

private theorem detailed_balance_scalar (ν U U_A U_B kB T : ℝ) :
    arrheniusRateAB ν U U_A kB T * Real.exp (-U_A / (kB * T)) =
      arrheniusRateBA ν U U_B kB T * Real.exp (-U_B / (kB * T)) := by
  unfold arrheniusRateAB arrheniusRateBA
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hA : -(U - U_A) / (kB * T) + -U_A / (kB * T) = -U / (kB * T) := by ring
  have hB : -(U - U_B) / (kB * T) + -U_B / (kB * T) = -U / (kB * T) := by ring
  rw [hA, hB]

private theorem boltzmann_kernel_coord0 (ν U U_A U_B kB T : ℝ) :
    -arrheniusRateAB ν U U_A kB T * boltzmannEq U_A U_B kB T 0 +
        arrheniusRateBA ν U U_B kB T * boltzmannEq U_A U_B kB T 1 = 0 := by
  unfold boltzmannEq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdb := detailed_balance_scalar ν U U_A U_B kB T
  calc
    -arrheniusRateAB ν U U_A kB T *
        (Real.exp (-U_A / (kB * T)) /
          (Real.exp (-U_A / (kB * T)) + Real.exp (-U_B / (kB * T)))) +
      arrheniusRateBA ν U U_B kB T *
        (Real.exp (-U_B / (kB * T)) /
          (Real.exp (-U_A / (kB * T)) + Real.exp (-U_B / (kB * T))))
        = (-(arrheniusRateAB ν U U_A kB T * Real.exp (-U_A / (kB * T))) +
            arrheniusRateBA ν U U_B kB T * Real.exp (-U_B / (kB * T))) /
            (Real.exp (-U_A / (kB * T)) + Real.exp (-U_B / (kB * T))) := by ring
    _ = 0 := by rw [hdb, neg_add_cancel, zero_div]

private theorem boltzmann_kernel_coord1 (ν U U_A U_B kB T : ℝ) :
    arrheniusRateAB ν U U_A kB T * boltzmannEq U_A U_B kB T 0 +
        (-arrheniusRateBA ν U U_B kB T) * boltzmannEq U_A U_B kB T 1 = 0 := by
  have h0 := boltzmann_kernel_coord0 ν U U_A U_B kB T
  linarith [h0]

/-- Detailed balance annihilation: `K *ᵥ nEq = 0`. -/
theorem markovGenerator_mulVec_boltzmannEq (ν U U_A U_B kB T : ℝ) :
    markovGenerator ν U U_A U_B kB T *ᵥ boltzmannEq U_A U_B kB T = 0 := by
  ext i
  fin_cases i
  · simp only [markovGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.zero_apply]
    exact boltzmann_kernel_coord0 ν U U_A U_B kB T
  · simp only [markovGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.zero_apply]
    exact boltzmann_kernel_coord1 ν U U_A U_B kB T

/-! ### 2. Exact Exponential Relaxation Trajectory & Master ODE (`HasDerivAt`) -/

/-- Normalized exponential relaxation trajectory
`n(t) = nEq + exp (-t / τ) • (n₀ - nEq)`. -/
def relaxationTrajectory (nEq n₀ : Fin 2 → ℝ) (τ t : ℝ) : Fin 2 → ℝ :=
  nEq + Real.exp (-t / τ) • (n₀ - nEq)

/-- Conserved-sum affine-line projection of the relaxation trajectory for an
arbitrary initial vector `n₀ : Fin 2 → ℝ`:
`n(t) = (n₀ 0 + n₀ 1) • nEq + exp (-t / τ) • (n₀ - (n₀ 0 + n₀ 1) • nEq)`. -/
def projectedRelaxationTrajectory (nEq n₀ : Fin 2 → ℝ) (τ t : ℝ) : Fin 2 → ℝ :=
  (n₀ 0 + n₀ 1) • nEq + Real.exp (-t / τ) • (n₀ - (n₀ 0 + n₀ 1) • nEq)

theorem relaxationTrajectory_at_zero (nEq n₀ : Fin 2 → ℝ) (τ : ℝ) :
    relaxationTrajectory nEq n₀ τ 0 = n₀ := by
  ext i
  simp [relaxationTrajectory]

theorem projectedRelaxationTrajectory_at_zero (nEq n₀ : Fin 2 → ℝ) (τ : ℝ) :
    projectedRelaxationTrajectory nEq n₀ τ 0 = n₀ := by
  ext i
  simp [projectedRelaxationTrajectory]

theorem projectedRelaxationTrajectory_eq_relaxationTrajectory_of_sum_one
    (nEq n₀ : Fin 2 → ℝ) (τ t : ℝ) (hsum : n₀ 0 + n₀ 1 = 1) :
    projectedRelaxationTrajectory nEq n₀ τ t = relaxationTrajectory nEq n₀ τ t := by
  ext i
  simp [projectedRelaxationTrajectory, relaxationTrajectory, hsum]

private theorem sum_conserved_scalar (e0 e1 x0 x1 a : ℝ) (he : e0 + e1 = 1) :
    ((x0 + x1) * e0 + a * (x0 - (x0 + x1) * e0)) +
      ((x0 + x1) * e1 + a * (x1 - (x0 + x1) * e1)) = x0 + x1 := by
  calc
    ((x0 + x1) * e0 + a * (x0 - (x0 + x1) * e0)) +
        ((x0 + x1) * e1 + a * (x1 - (x0 + x1) * e1))
      = (x0 + x1) * (e0 + e1) + a * ((x0 + x1) - (x0 + x1) * (e0 + e1)) := by ring
    _ = x0 + x1 := by rw [he]; ring

/-- Total population `n(t) 0 + n(t) 1` is conserved along the trajectory. -/
theorem projectedRelaxationTrajectory_conserves_sum
    (U_A U_B kB T : ℝ) (n₀ : Fin 2 → ℝ) (τ t : ℝ) :
    projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀ τ t 0 +
      projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀ τ t 1 = n₀ 0 + n₀ 1 := by
  simp only [projectedRelaxationTrajectory, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  exact sum_conserved_scalar (boltzmannEq U_A U_B kB T 0) (boltzmannEq U_A U_B kB T 1)
    (n₀ 0) (n₀ 1) (Real.exp (-t / τ)) (boltzmannEq_sum_pair U_A U_B kB T)

private theorem markov_rhs_coord0_scalar
    (kAB kBA τInv c e0 e1 x0 x1 : ℝ)
    (hrate : kAB + kBA = τInv)
    (heq : -kAB * e0 + kBA * e1 = 0)
    (he1 : e0 + e1 = 1) :
    -kAB * ((x0 + x1) * e0 + c * (x0 - (x0 + x1) * e0)) +
        kBA * ((x0 + x1) * e1 + c * (x1 - (x0 + x1) * e1)) =
      -(τInv * c * (x0 - (x0 + x1) * e0)) := by
  have hkBA : kBA = τInv - kAB := by linarith [hrate]
  calc
    -kAB * ((x0 + x1) * e0 + c * (x0 - (x0 + x1) * e0)) +
        kBA * ((x0 + x1) * e1 + c * (x1 - (x0 + x1) * e1))
      = (x0 + x1) * (-kAB * e0 + kBA * e1) +
          c * (-kAB * (x0 - (x0 + x1) * e0) + (τInv - kAB) * (x1 - (x0 + x1) * e1)) := by
          rw [hkBA]; ring
    _ = c * (-kAB * ((x0 + x1) - (x0 + x1) * (e0 + e1)) + τInv * (x1 - (x0 + x1) * e1)) := by
          rw [heq]; ring
    _ = c * (τInv * (x1 - (x0 + x1) * e1)) := by
          rw [he1]; ring
    _ = -(τInv * c * (x0 - (x0 + x1) * e0)) := by
          have hdiff : x1 - (x0 + x1) * e1 = -(x0 - (x0 + x1) * e0) := by
            calc
              x1 - (x0 + x1) * e1 = (x0 + x1) - (x0 + x1) * (e0 + e1) - (x0 - (x0 + x1) * e0) := by
                ring
              _ = -(x0 - (x0 + x1) * e0) := by rw [he1]; ring
          rw [hdiff]; ring

private theorem markov_rhs_coord1_scalar
    (kAB kBA τInv c e0 e1 x0 x1 : ℝ)
    (hrate : kAB + kBA = τInv)
    (heq : kAB * e0 + (-kBA) * e1 = 0)
    (he1 : e0 + e1 = 1) :
    kAB * ((x0 + x1) * e0 + c * (x0 - (x0 + x1) * e0)) +
        (-kBA) * ((x0 + x1) * e1 + c * (x1 - (x0 + x1) * e1)) =
      -(τInv * c * (x1 - (x0 + x1) * e1)) := by
  have hkAB : kAB = τInv - kBA := by linarith [hrate]
  calc
    kAB * ((x0 + x1) * e0 + c * (x0 - (x0 + x1) * e0)) +
        (-kBA) * ((x0 + x1) * e1 + c * (x1 - (x0 + x1) * e1))
      = (x0 + x1) * (kAB * e0 + (-kBA) * e1) +
          c * ((τInv - kBA) * (x0 - (x0 + x1) * e0) - kBA * (x1 - (x0 + x1) * e1)) := by
          rw [hkAB]; ring
    _ = c * (τInv * (x0 - (x0 + x1) * e0) - kBA * ((x0 + x1) - (x0 + x1) * (e0 + e1))) := by
          rw [heq]; ring
    _ = c * (τInv * (x0 - (x0 + x1) * e0)) := by
          rw [he1]; ring
    _ = -(τInv * c * (x1 - (x0 + x1) * e1)) := by
          have hdiff : x0 - (x0 + x1) * e0 = -(x1 - (x0 + x1) * e1) := by
            calc
              x0 - (x0 + x1) * e0 = (x0 + x1) - (x0 + x1) * (e0 + e1) - (x1 - (x0 + x1) * e1) := by
                ring
              _ = -(x1 - (x0 + x1) * e1) := by rw [he1]; ring
          rw [hdiff]; ring

private theorem exp_neg_div_hasDerivAt (a d τ t : ℝ) :
    HasDerivAt (fun s => a + Real.exp (-s / τ) * d) (-(τ⁻¹ * Real.exp (-t / τ) * d)) t := by
  have hlin : HasDerivAt (fun s => -s / τ) (-(1 / τ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    simpa [neg_div] using (h1.neg.div_const τ)
  have hexp : HasDerivAt (fun s => Real.exp (-s / τ)) (Real.exp (-t / τ) * (-(1 / τ))) t :=
    hlin.exp
  have hmul : HasDerivAt (fun s => Real.exp (-s / τ) * d)
      ((Real.exp (-t / τ) * (-(1 / τ))) * d) t :=
    hexp.mul_const d
  have hadd : HasDerivAt (fun s => a + Real.exp (-s / τ) * d)
      ((Real.exp (-t / τ) * (-(1 / τ))) * d) t :=
    hmul.const_add a
  convert hadd using 1
  rw [one_div]
  ring

/-- Exact `HasDerivAt` master ODE solution for an arbitrary 2-vector `n₀ : Fin 2 → ℝ`
projected onto its conserved-sum affine line:
`d/dt (n_proj t i) = (K *ᵥ n_proj t) i`. -/
theorem projectedRelaxationTrajectory_hasDerivAt
    (ν U U_A U_B kB T : ℝ) (hkB : kB ≠ 0) (hT : T ≠ 0)
    (n₀ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    HasDerivAt
      (fun s => projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
        (relaxationTime ν U U_A U_B kB T) s i)
      ((markovGenerator ν U U_A U_B kB T *ᵥ
        projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
          (relaxationTime ν U U_A U_B kB T) t) i)
      t := by
  let nEq := boltzmannEq U_A U_B kB T
  let τ := relaxationTime ν U U_A U_B kB T
  let τInv := relaxationRate ν U U_A U_B kB T
  have hτInv : τ⁻¹ = τInv := inv_inv τInv
  have hrate : arrheniusRateAB ν U U_A kB T + arrheniusRateBA ν U U_B kB T = τInv :=
    arrheniusRate_sum_eq_relaxationRate ν U U_A U_B kB T hkB hT
  have he1 : nEq 0 + nEq 1 = 1 := boltzmannEq_sum_pair U_A U_B kB T
  fin_cases i
  · dsimp only
    have hcoord :
        (fun s => projectedRelaxationTrajectory nEq n₀ τ s 0) =
          (fun s => (n₀ 0 + n₀ 1) * nEq 0 + Real.exp (-s / τ) * (n₀ 0 - (n₀ 0 + n₀ 1) * nEq 0)) :=
      rfl
    have hrhs :
        (markovGenerator ν U U_A U_B kB T *ᵥ
          projectedRelaxationTrajectory nEq n₀ τ t) 0 =
          -(τ⁻¹ * Real.exp (-t / τ) * (n₀ 0 - (n₀ 0 + n₀ 1) * nEq 0)) := by
      simp only [markovGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        projectedRelaxationTrajectory, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hτInv]
      exact markov_rhs_coord0_scalar (arrheniusRateAB ν U U_A kB T)
        (arrheniusRateBA ν U U_B kB T) τInv (Real.exp (-t / τ))
        (nEq 0) (nEq 1) (n₀ 0) (n₀ 1) hrate
        (boltzmann_kernel_coord0 ν U U_A U_B kB T) he1
    change HasDerivAt (fun s => projectedRelaxationTrajectory nEq n₀ τ s 0)
      ((markovGenerator ν U U_A U_B kB T *ᵥ projectedRelaxationTrajectory nEq n₀ τ t) 0) t
    rw [hcoord, hrhs]
    exact exp_neg_div_hasDerivAt ((n₀ 0 + n₀ 1) * nEq 0) (n₀ 0 - (n₀ 0 + n₀ 1) * nEq 0) τ t
  · dsimp only
    have hcoord :
        (fun s => projectedRelaxationTrajectory nEq n₀ τ s 1) =
          (fun s => (n₀ 0 + n₀ 1) * nEq 1 + Real.exp (-s / τ) * (n₀ 1 - (n₀ 0 + n₀ 1) * nEq 1)) :=
      rfl
    have hrhs :
        (markovGenerator ν U U_A U_B kB T *ᵥ
          projectedRelaxationTrajectory nEq n₀ τ t) 1 =
          -(τ⁻¹ * Real.exp (-t / τ) * (n₀ 1 - (n₀ 0 + n₀ 1) * nEq 1)) := by
      simp only [markovGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        projectedRelaxationTrajectory, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hτInv]
      exact markov_rhs_coord1_scalar (arrheniusRateAB ν U U_A kB T)
        (arrheniusRateBA ν U U_B kB T) τInv (Real.exp (-t / τ))
        (nEq 0) (nEq 1) (n₀ 0) (n₀ 1) hrate
        (boltzmann_kernel_coord1 ν U U_A U_B kB T) he1
    change HasDerivAt (fun s => projectedRelaxationTrajectory nEq n₀ τ s 1)
      ((markovGenerator ν U U_A U_B kB T *ᵥ projectedRelaxationTrajectory nEq n₀ τ t) 1) t
    rw [hcoord, hrhs]
    exact exp_neg_div_hasDerivAt ((n₀ 0 + n₀ 1) * nEq 1) (n₀ 1 - (n₀ 0 + n₀ 1) * nEq 1) τ t

/-- Exact `HasDerivAt` master ODE solution for normalized initial population
`n₀ 0 + n₀ 1 = 1`:
`n(t) = nEq + exp (-t / τ) • (n₀ - nEq)` satisfies `d/dt (n t i) = (K *ᵥ n t) i`. -/
theorem relaxationTrajectory_hasDerivAt
    (ν U U_A U_B kB T : ℝ) (hkB : kB ≠ 0) (hT : T ≠ 0)
    (n₀ : Fin 2 → ℝ) (hsum : n₀ 0 + n₀ 1 = 1) (t : ℝ) (i : Fin 2) :
    HasDerivAt
      (fun s => relaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
        (relaxationTime ν U U_A U_B kB T) s i)
      ((markovGenerator ν U U_A U_B kB T *ᵥ
        relaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
          (relaxationTime ν U U_A U_B kB T) t) i)
      t := by
  have hproj := projectedRelaxationTrajectory_hasDerivAt ν U U_A U_B kB T hkB hT n₀ t i
  have hfun :
      (fun s => relaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
        (relaxationTime ν U U_A U_B kB T) s i) =
      (fun s => projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
        (relaxationTime ν U U_A U_B kB T) s i) := by
    funext s
    exact congrFun
      (projectedRelaxationTrajectory_eq_relaxationTrajectory_of_sum_one
        (boltzmannEq U_A U_B kB T) n₀ (relaxationTime ν U U_A U_B kB T) s hsum).symm i
  have hrhs :
      (markovGenerator ν U U_A U_B kB T *ᵥ
        relaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
          (relaxationTime ν U U_A U_B kB T) t) i =
      (markovGenerator ν U U_A U_B kB T *ᵥ
        projectedRelaxationTrajectory (boltzmannEq U_A U_B kB T) n₀
          (relaxationTime ν U U_A U_B kB T) t) i := by
    rw [projectedRelaxationTrajectory_eq_relaxationTrajectory_of_sum_one
      (boltzmannEq U_A U_B kB T) n₀ (relaxationTime ν U U_A U_B kB T) t hsum]
  rw [hfun, hrhs]
  exact hproj

/-! ### 3. Einstein Drift-Diffusion Switching Time Ratio (Eqs. 5.5–5.8) -/

/-- Drift switching time `τ_s = 2 * a / (μ * F)` (Landauer 1961, Eq. 5.6). -/
def driftSwitchingTime (μ F a : ℝ) : ℝ :=
  2 * a / (μ * F)

/-- Bias electric/generalized force `F = Δ / a` over half-width `a`. -/
def biasForce (Δ a : ℝ) : ℝ :=
  Δ / a

/-- Diffusive barrier-free relaxation time `τ_0 = a^2 / (2 * D) = a^2 / (2 * μ * kB * T)`
from the Einstein relation `D = μ * kB * T` (Landauer 1961, Eq. 5.8). -/
def einsteinDiffusionTime (μ kB T a : ℝ) : ℝ :=
  a ^ 2 / (2 * μ * kB * T)

/-- Landauer (1961) Eq. 5.5: `μ * F * τ_s = 2 * a`. -/
theorem driftSwitchingTime_mul_eq (μ F a : ℝ) (hμ : μ ≠ 0) (hF : F ≠ 0) :
    μ * F * driftSwitchingTime μ F a = 2 * a := by
  unfold driftSwitchingTime
  have hμF : μ * F ≠ 0 := mul_ne_zero hμ hF
  exact mul_div_cancel₀ (2 * a) hμF

/-- Landauer (1961) Eq. 5.7: `τ_s = 2 * a^2 / (μ * Δ)` under `F = Δ / a`. -/
theorem driftSwitchingTime_bias_eq (μ Δ a : ℝ) (ha : a ≠ 0) :
    driftSwitchingTime μ (biasForce Δ a) a = 2 * a ^ 2 / (μ * Δ) := by
  unfold driftSwitchingTime biasForce
  field_simp [ha]

/-- Landauer (1961) Eq. 5.8: Einstein drift-diffusion switching time ratio
`τ_s / τ_0 = 4 * kB * T / Δ`. -/
theorem einstein_drift_diffusion_switching_ratio
    (μ kB T a Δ : ℝ) (hμ : μ ≠ 0) (hkB : kB ≠ 0) (hT : T ≠ 0) (ha : a ≠ 0) (hΔ : Δ ≠ 0) :
    driftSwitchingTime μ (biasForce Δ a) a / einsteinDiffusionTime μ kB T a =
      4 * kB * T / Δ := by
  rw [driftSwitchingTime_bias_eq μ Δ a ha]
  unfold einsteinDiffusionTime
  field_simp [hμ, hkB, hT, ha, hΔ]
  ring

/-! ### 4. Three-Bit Fig. 5 Entropy Reduction & Switching Fidelity (pp. 265-266, Eqs. 6.1-6.5) -/

/-- Discrete Gibbs entropy `S(p) = kB * entropyOf p = -kB * ∑ i, p i * log (p i)`,
reusing `InfoGeometry.Inference.FiniteGibbs.entropyOf`. -/
def discreteGibbsEntropy {m : ℕ} (kB : ℝ) (p : Fin m → ℝ) : ℝ :=
  kB * InfoGeometry.Inference.FiniteGibbs.entropyOf p

/-- Uniform 3-bit distribution over `8` states: `p_i = 1 / 8`. -/
def uniformThreeBitDist : Fin 8 → ℝ :=
  fun _ => (1 / 8 : ℝ)

/-- Merged Fig. 5 distribution of Landauer (1961, p. 266): `(1/8, 1/8, 3/8, 3/8)`. -/
def mergedFig5Dist : Fin 4 → ℝ :=
  ![(1 / 8 : ℝ), (1 / 8 : ℝ), (3 / 8 : ℝ), (3 / 8 : ℝ)]

theorem uniformThreeBitDist_sum :
    ∑ i : Fin 8, uniformThreeBitDist i = 1 := by
  simp [uniformThreeBitDist]

theorem mergedFig5Dist_sum :
    ∑ i : Fin 4, mergedFig5Dist i = 1 := by
  simp [mergedFig5Dist, Fin.sum_univ_four]
  norm_num

/-- Initial entropy of the uniform 3-bit device: `S_unif = 3 * kB * log 2`. -/
theorem gibbsEntropy_uniformThreeBit (kB : ℝ) :
    discreteGibbsEntropy kB uniformThreeBitDist = 3 * kB * Real.log 2 := by
  unfold discreteGibbsEntropy InfoGeometry.Inference.FiniteGibbs.entropyOf uniformThreeBitDist
  have hlog8 : Real.log ((1 / 8 : ℝ)) = -(3 * Real.log 2) := by
    have h8 : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
    rw [h8, Real.log_inv, Real.log_pow]
    norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlog8]
  ring

/-- Final entropy of the merged Fig. 5 3-bit device:
`S_merged = kB * (3 * log 2 - (3 / 4) * log 3)`. -/
theorem gibbsEntropy_mergedFig5 (kB : ℝ) :
    discreteGibbsEntropy kB mergedFig5Dist =
      kB * (3 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3) := by
  unfold discreteGibbsEntropy InfoGeometry.Inference.FiniteGibbs.entropyOf mergedFig5Dist
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  have hlog8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    have h8 : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
    rw [h8, Real.log_inv, Real.log_pow]
    norm_num
  have hlog38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h8, Real.log_pow]
    norm_num
  rw [hlog8, hlog38]
  ring

/-- Exact discrete Gibbs entropy drop in Landauer's Fig. 5 3-bit merge:
`S_unif - S_merged = (3 / 4) * kB * log 3`. -/
theorem threeBit_fig5_entropy_drop (kB : ℝ) :
    discreteGibbsEntropy kB uniformThreeBitDist - discreteGibbsEntropy kB mergedFig5Dist =
      (3 / 4 : ℝ) * kB * Real.log 3 := by
  rw [gibbsEntropy_uniformThreeBit, gibbsEntropy_mergedFig5]
  ring

/-- Strict positivity of the Fig. 5 3-bit entropy drop for `kB > 0`. -/
theorem threeBit_fig5_entropy_drop_pos {kB : ℝ} (hkB : 0 < kB) :
    0 < discreteGibbsEntropy kB uniformThreeBitDist - discreteGibbsEntropy kB mergedFig5Dist := by
  rw [threeBit_fig5_entropy_drop]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact mul_pos (mul_pos (by norm_num) hkB) hlog3

/-- Minimum heat dissipation `Q_min = T * (S_unif - S_merged) > 0` for `kB, T > 0`. -/
theorem threeBit_fig5_min_dissipation_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < T * (discreteGibbsEntropy kB uniformThreeBitDist - discreteGibbsEntropy kB mergedFig5Dist) :=
  mul_pos hT (threeBit_fig5_entropy_drop_pos hkB)

/-- Connection to `LandauerCramerRaoBoundBridge.landauerMinWork`:
the minimum heat dissipated by the Fig. 5 3-bit merge equals `landauerMinWork`
evaluated at `((3 / 4) * (log 3 / log 2))` bits (`≈ 1.1887` bits). -/
theorem threeBit_fig5_min_dissipation_eq_landauerMinWork (kB T : ℝ) :
    T * (discreteGibbsEntropy kB uniformThreeBitDist - discreteGibbsEntropy kB mergedFig5Dist) =
      InfoGeometry.Canonical.LandauerCramerRaoBoundBridge.landauerMinWork kB T
        ((3 / 4 : ℝ) * (Real.log 3 / Real.log 2)) := by
  rw [threeBit_fig5_entropy_drop]
  unfold InfoGeometry.Canonical.LandauerCramerRaoBoundBridge.landauerMinWork
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Landauer (1961) Eq. 6.3–6.4 switching retention lower bound:
`T_s / τ_s < (1 / 2) * exp (-Δ / (kB * T))` implies
`exp (-((1 / 2) * exp (-Δ / (kB * T)))) < exp (-(T_s / τ_s))`. -/
theorem switching_retention_lower_bound (T_s τ_s Δ kB T : ℝ)
    (hbound : T_s / τ_s < (1 / 2 : ℝ) * Real.exp (-Δ / (kB * T))) :
    Real.exp (-((1 / 2 : ℝ) * Real.exp (-Δ / (kB * T)))) < Real.exp (-(T_s / τ_s)) :=
  Real.exp_lt_exp.mpr (neg_lt_neg hbound)

/-- Landauer (1961) Eq. 6.2 → Eq. 6.3 → Eq. 6.4 switching retention derivation. -/
theorem switching_fidelity_from_eq6_2 (T_s τ_s Δ kB T : ℝ)
    (h62 : 2 * (T_s / τ_s) * Real.exp (-Δ / (kB * T)) < Real.exp (-2 * Δ / (kB * T))) :
    T_s / τ_s < (1 / 2 : ℝ) * Real.exp (-Δ / (kB * T)) ∧
      Real.exp (-((1 / 2 : ℝ) * Real.exp (-Δ / (kB * T)))) < Real.exp (-(T_s / τ_s)) := by
  have hexp_pos : 0 < Real.exp (-Δ / (kB * T)) := Real.exp_pos _
  have hsq : Real.exp (-2 * Δ / (kB * T)) = Real.exp (-Δ / (kB * T)) * Real.exp (-Δ / (kB * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h63 : T_s / τ_s < (1 / 2 : ℝ) * Real.exp (-Δ / (kB * T)) := by
    rw [hsq] at h62
    have hmul : (T_s / τ_s) * (2 * Real.exp (-Δ / (kB * T))) <
        ((1 / 2 : ℝ) * Real.exp (-Δ / (kB * T))) * (2 * Real.exp (-Δ / (kB * T))) := by
      linarith [h62]
    exact lt_of_mul_lt_mul_right hmul (mul_pos (by norm_num) hexp_pos).le
  exact ⟨h63, switching_retention_lower_bound T_s τ_s Δ kB T h63⟩

/-- Landauer (1961) Eq. 6.1 + Eq. 5.8 → Eq. 6.5 switching retention lower bound. -/
theorem switching_fidelity_from_eq6_1 (T_s τ_0 τ_s Δ kB T : ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hΔ : 0 < Δ) (hτ0 : 0 < τ_0) (hτs : 0 < τ_s)
    (hratio : τ_s / τ_0 = 4 * kB * T / Δ)
    (h61 : T_s / τ_0 < Real.exp (-2 * Δ / (kB * T))) :
    Real.exp (-(Δ / (4 * kB * T) * Real.exp (-2 * Δ / (kB * T)))) < Real.exp (-(T_s / τ_s)) := by
  have hfac_pos : 0 < Δ / (4 * kB * T) :=
    div_pos hΔ (mul_pos (mul_pos (by norm_num) hkB) hT)
  have hTs_eq : T_s / τ_s = (Δ / (4 * kB * T)) * (T_s / τ_0) := by
    have hτ0_ne : τ_0 ≠ 0 := hτ0.ne'
    have hτs_ne : τ_s ≠ 0 := hτs.ne'
    have hinv : τ_0 / τ_s = Δ / (4 * kB * T) := by
      calc
        τ_0 / τ_s = (τ_s / τ_0)⁻¹ := (inv_div τ_s τ_0).symm
        _ = (4 * kB * T / Δ)⁻¹ := by rw [hratio]
        _ = Δ / (4 * kB * T) := inv_div (4 * kB * T) Δ
    calc
      T_s / τ_s = (τ_0 / τ_s) * (T_s / τ_0) := by field_simp [hτ0_ne, hτs_ne]
      _ = (Δ / (4 * kB * T)) * (T_s / τ_0) := by rw [hinv]
  have hlt : T_s / τ_s < Δ / (4 * kB * T) * Real.exp (-2 * Δ / (kB * T)) := by
    rw [hTs_eq]
    exact mul_lt_mul_of_pos_left h61 hfac_pos
  exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)

end InfoGeometry.Thermodynamics.LandauerArrheniusMarkov
