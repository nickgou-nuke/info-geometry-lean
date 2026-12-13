/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.OrderedPauliIndependence
import InfoGeometry.Analysis.OperatorRootLimits
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The rotation from two ordered boosts and a prime parity probability

The rotation is internal to the real matrix algebra. The prime parity
calculation concerns a scalar marginal, not a field-theoretic KMS theorem.
-/

namespace InfoGeometry.Clifford.PhaseBoostPrimeParity

open Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Clifford.OrderedPauliIndependence
open InfoGeometry.Analysis.OperatorRootLimits
open InfoGeometry.Physics.HestenesKreinOperatorCalculus
open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge

theorem phase_half_turn : exp (Real.pi • massJ) = -1 := by
  have hs : massJ ^ 2 = -1 := by
    rw [pow_two]
    exact pauli_real_relations.2.2.2.2.2.1
  refine (exp_of_sq_eq_neg_one massJ hs Real.pi).trans ?_
  simp

/-- The endpoint is 1, while a coherent subdivision retains the generator. -/
theorem phase_recovered :
    exp ((2 * Real.pi) • massJ) = 1 ∧
    Tendsto (fun n : ℕ => (n : ℝ) •
      (exp ((n : ℝ)⁻¹ • ((2 * Real.pi) • massJ)) - 1))
      atTop (𝓝 ((2 * Real.pi) • massJ)) := by
  refine ⟨?_, tendsto_scaled_root _⟩
  rw [two_mul, add_smul, Matrix.exp_add_of_commute _ _ (Commute.refl _), phase_half_turn]
  simp

/-- The order-sensitive second order term is exactly the rotation generator
with its orientation and scale. No independence assumption is needed. -/
theorem two_boost_order_limit (u v : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 •
      (exp ((n : ℝ)⁻¹ • (u • sigmaZ)) * exp ((n : ℝ)⁻¹ • (v • sigmaX)) -
       exp ((n : ℝ)⁻¹ • (v • sigmaX)) * exp ((n : ℝ)⁻¹ • (u • sigmaZ))))
      atTop (𝓝 ((2*u*v) • massJ)) := by
  have h := tendsto_order_difference (u • sigmaZ) (v • sigmaX)
  rw [scaled_anticommute, sub_neg_eq_add, scaled_product, ← add_smul,
    ← two_mul, ← mul_assoc] at h
  exact h

theorem boost_diagonal (t : ℝ) :
    exp (t • sigmaZ) = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  have hs : sigmaZ ^ 2 = 1 := by
    rw [pow_two]
    exact pauli_real_relations.2.2.2.1
  refine (exp_of_sq_eq_one sigmaZ hs t).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The normalized first diagonal entry of a real boost. -/
theorem normalized_boost (t : ℝ) :
    exp (t • sigmaZ) 0 0 / (exp (t • sigmaZ)).trace = logistic (2*t) := by
  rw [boost_diagonal, logistic, two_mul, Real.exp_add, Real.exp_neg]
  simp [Matrix.trace, Fin.sum_univ_two]
  have h := Real.exp_pos t
  field_simp
  ring

theorem prime_mass_as_boost (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    let t := -β * Real.log (p : ℝ) / 2
    (∑' n, oddWeight p β n) = exp (t • sigmaZ) 0 0 / (exp (t • sigmaZ)).trace := by
  dsimp only
  rw [normalized_boost, odd_mass p hp hβ, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem centered_prime_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    2 * (∑' n, oddWeight p β n) - 1 = Real.tanh (-β * Real.log (p : ℝ) / 2) := by
  rw [odd_mass p hp hβ, logistic]
  have h := real_cayley_eq_tanh_half_log (Real.exp_pos (-β * Real.log (p : ℝ)))
  rw [Real.log_exp] at h
  rw [← h, add_comm (1 : ℝ)]
  field_simp
  ring

end InfoGeometry.Clifford.PhaseBoostPrimeParity
