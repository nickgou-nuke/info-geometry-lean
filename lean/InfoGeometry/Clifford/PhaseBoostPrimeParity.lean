/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import InfoGeometry.Analysis.OperatorRootLimits
import InfoGeometry.Arithmetic.PrimeParityLogit

/-!
# Real Phase, Boost Normalization, and Arithmetic Prime Parity

Connects the real Clifford/Dirac generators `sigmaZ, sigmaX, massJ` with
exponential rotations, second-order boost noncommutativity, and the normalized
Gibbs boost state realizing arithmetic prime-valuation parity:

1. `exp_pi_massJ` and `exp_two_pi_massJ`: `exp (π • massJ) = -1` and `exp (2π • massJ) = 1`.
2. `two_boost_order_limit`:
   `n^2 • (exp ((a/n) • sigmaZ) * exp ((b/n) • sigmaX) - exp ((b/n) • sigmaX) * exp ((a/n) • sigmaZ)) → (2 * a * b) • massJ`.
3. `boostState t = (trace (exp (t • sigmaZ)))⁻¹ • exp (t • sigmaZ)`,
   `boostState_00 : boostState t 0 0 = logistic (2 * t)`.
4. `prime_mass_as_boost`: `primeOddMass r β = boostState (-(β * log r) / 2) 0 0`;
   `prime_mass_as_boost_oddWeight` writes the factorization-indexed mass as a
   normalized matrix-exponential entry.
-/

noncomputable section

namespace InfoGeometry.Clifford.PhaseBoostPrimeParity

open Filter Topology
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Physics.HestenesKreinOperatorCalculus
open InfoGeometry.Analysis.OperatorRootLimits
open InfoGeometry.Arithmetic.PrimeParityLogit

open scoped Matrix.Norms.Operator

private theorem massJ_sq : massJ ^ 2 = -(1 : Mat2R) := by
  rw [sq]
  exact pauli_real_relations.2.2.2.2.2.1

private theorem sigmaZ_sq : sigmaZ ^ 2 = (1 : Mat2R) := by
  rw [sq]
  exact pauli_real_relations.2.2.2.1

private theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = massJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sigmaZ, sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = -massJ := by
  have h := pauli_real_relations.2.2.2.2.2.2.1
  rw [sigmaZ_mul_sigmaX] at h
  exact eq_neg_of_add_eq_zero_right h

set_option backward.isDefEq.respectTransparency false in
/-- Real Euler identity `exp (π • massJ) = -1` in `M₂(ℝ)`. -/
theorem exp_pi_massJ :
    NormedSpace.exp (Real.pi • massJ) = -(1 : Mat2R) := by
  rw [exp_of_sq_eq_neg_one massJ massJ_sq Real.pi]
  simp [Real.cos_pi, Real.sin_pi]

set_option backward.isDefEq.respectTransparency false in
/-- Real full-turn identity `exp (2π • massJ) = 1` in `M₂(ℝ)`. -/
theorem exp_two_pi_massJ :
    NormedSpace.exp ((2 * Real.pi) • massJ) = (1 : Mat2R) := by
  rw [exp_of_sq_eq_neg_one massJ massJ_sq (2 * Real.pi)]
  simp [Real.cos_two_pi, Real.sin_two_pi]

theorem phase_half_turn : NormedSpace.exp (Real.pi • massJ) = -(1 : Mat2R) :=
  exp_pi_massJ

theorem phase_recovered :
    (∀ n : ℕ, n ≠ 0 →
      (NormedSpace.exp (((2 * Real.pi) / (n : ℝ)) • massJ)) ^ n = 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) •
      (NormedSpace.exp ((2 * Real.pi / (n : ℝ)) • massJ) - 1))
      atTop (𝓝 ((2 * Real.pi) • massJ)) := by
  exact InfoGeometry.Analysis.OperatorRootLimits.phase_recovered massJ massJ_sq

set_option backward.isDefEq.respectTransparency false in
/-- Infinitesimal noncommutativity of two orthogonal real boosts generates `2ab • massJ`. -/
theorem two_boost_order_limit (a b : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2) •
          (NormedSpace.exp ((a / (n : ℝ)) • sigmaZ) *
             NormedSpace.exp ((b / (n : ℝ)) • sigmaX) -
           NormedSpace.exp ((b / (n : ℝ)) • sigmaX) *
             NormedSpace.exp ((a / (n : ℝ)) • sigmaZ)))
      atTop (𝓝 ((2 * a * b) • massJ)) := by
  have h := tendsto_sq_mul_exp_commutator (a • sigmaZ) (b • sigmaX)
  have hcomm : a • sigmaZ * (b • sigmaX) - b • sigmaX * (a • sigmaZ) = (2 * a * b) • massJ := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, sigmaZ_mul_sigmaX, sigmaX_mul_sigmaZ, smul_neg,
      sub_neg_eq_add, mul_comm b a, ← two_smul ℝ, smul_smul]
    ring_nf
  rw [hcomm] at h
  refine h.congr fun n => ?_
  simp only [div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹, ← smul_smul]

/-- Trace-normalized real hyperbolic boost state `exp (t • sigmaZ) / tr (exp (t • sigmaZ))`. -/
def boostState (t : ℝ) : Mat2R :=
  (Matrix.trace (NormedSpace.exp (t • sigmaZ)))⁻¹ • NormedSpace.exp (t • sigmaZ)

set_option backward.isDefEq.respectTransparency false in
theorem exp_boost_matrix (t : ℝ) :
    NormedSpace.exp (t • sigmaZ) = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  rw [exp_of_sq_eq_one sigmaZ sigmaZ_sq t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, Real.cosh_eq, Real.sinh_eq] <;> ring

theorem boost_diagonal (t : ℝ) :
    NormedSpace.exp (t • sigmaZ) = !![Real.exp t, 0; 0, Real.exp (-t)] :=
  exp_boost_matrix t

theorem trace_exp_boost (t : ℝ) :
    Matrix.trace (NormedSpace.exp (t • sigmaZ)) = Real.exp t + Real.exp (-t) := by
  rw [exp_boost_matrix, Matrix.trace, Fin.sum_univ_two]
  rfl

/-- Top-left occupation probability of `boostState t` equals `logistic (2 * t)`. -/
theorem boostState_00 (t : ℝ) : boostState t 0 0 = logistic (2 * t) := by
  rw [boostState, Matrix.smul_apply, trace_exp_boost, exp_boost_matrix, smul_eq_mul]
  change (Real.exp t + Real.exp (-t))⁻¹ * Real.exp t = logistic (2 * t)
  rw [logistic, Real.exp_neg]
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hden : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
  have h1 : 1 + Real.exp (2 * t) ≠ 0 := (one_add_exp_pos (2 * t)).ne'
  have hsq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  field_simp [he, hden, h1]
  rw [hsq]
  ring

/-- The normalized diagonal boost entry, written as the raw matrix entry over
its trace, is the logistic coordinate. -/
theorem normalized_boost (t : ℝ) :
    NormedSpace.exp (t • sigmaZ) 0 0 /
      Matrix.trace (NormedSpace.exp (t • sigmaZ)) = logistic (2 * t) := by
  rw [← boostState_00]
  unfold boostState
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

/-- Arithmetic-boost correspondence: odd prime-valuation probability in Bost--Connes
equilibrium equals the top-left occupation of `boostState (-(β * log r) / 2)`. -/
theorem prime_mass_as_boost {r : ℕ} {β : ℝ} (hr : r.Prime) (hβ : 1 < β) :
    primeOddMass r β = boostState (-(β * Real.log r) / 2) 0 0 := by
  rw [boostState_00, primeOddMass_eq_logistic hr hβ]
  congr 1
  rw [neg_div, mul_neg, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), neg_mul]

/-- The factorization-indexed parity mass has the same normalized-boost
realization as the p-adic valuation mass. -/
theorem factorization_mass_as_boost (p : ℕ+) (hp : Nat.Prime p) {β : ℝ}
    (hβ : 1 < β) :
    (∑' n, oddWeight p β n) =
      boostState (-(β * Real.log (p : ℝ)) / 2) 0 0 := by
  rw [boostState_00, odd_mass p hp hβ]
  congr 1
  rw [neg_div, mul_neg, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), neg_mul]

/-- The factorization-indexed prime mass is the normalized matrix-exponential
entry of the corresponding real boost. This exposes the operator formula from
`factorization_mass_as_boost` using the existing normalized-entry identity. -/
theorem prime_mass_as_boost_oddWeight (p : ℕ+) (hp : Nat.Prime p) {β : ℝ}
    (hβ : 1 < β) :
    let t := -β * Real.log (p : ℝ) / 2
    (∑' n, oddWeight p β n) =
      NormedSpace.exp (t • sigmaZ) 0 0 /
        Matrix.trace (NormedSpace.exp (t • sigmaZ)) := by
  dsimp only
  have ht : -β * Real.log (p : ℝ) / 2 =
      -(β * Real.log (p : ℝ)) / 2 := by ring
  rw [ht]
  calc
    (∑' n, oddWeight p β n) =
        boostState (-(β * Real.log (p : ℝ)) / 2) 0 0 :=
      factorization_mass_as_boost p hp hβ
    _ = logistic (2 * (-(β * Real.log (p : ℝ)) / 2)) :=
      boostState_00 _
    _ = NormedSpace.exp ((-(β * Real.log (p : ℝ)) / 2) • sigmaZ) 0 0 /
        Matrix.trace (NormedSpace.exp ((-(β * Real.log (p : ℝ)) / 2) • sigmaZ)) :=
      (normalized_boost _).symm

/-- Centered factorization-indexed prime mass is the hyperbolic boost
coordinate. -/
theorem centered_factorization_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ}
    (hβ : 1 < β) :
    2 * (∑' n, oddWeight p β n) - 1 =
      Real.tanh (-β * Real.log (p : ℝ) / 2) := by
  rw [odd_mass p hp hβ, two_mul_logistic_sub_one]

theorem centered_prime_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ}
    (hβ : 1 < β) :
    2 * (∑' n, oddWeight p β n) - 1 =
      Real.tanh (-β * Real.log (p : ℝ) / 2) :=
  centered_factorization_mass p hp hβ

end InfoGeometry.Clifford.PhaseBoostPrimeParity
