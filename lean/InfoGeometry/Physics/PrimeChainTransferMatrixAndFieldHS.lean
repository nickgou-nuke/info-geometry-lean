/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PrimeLeeYangHubbardStratonovichBridge
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Prime-Chain Transfer Matrix and Nonzero-Field Hubbard–Stratonovich Identity

Completes Item 1 of the Prime Lee–Yang stack:
1. **Nonzero external field Hubbard–Stratonovich identity** extending
   `PrimeLeeYangHubbardStratonovichBridge.finitePartition_zeroField_eq_hubbardStratonovich`
   to arbitrary site fields `h : Fin n → ℝ`.
2. **Exact $2 \times 2$ transfer matrix derivation** for the 1D ferromagnetic Ising ring
   with coupling `K` and uniform field `h`: determinant, trace, closed-form Perron–Frobenius
   eigenvalues `λ±`, open-chain induction, and periodic ring partition function
   `primeRingPartition K h N = (primeTransferMatrix K h ^ N).trace`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace InfoGeometry.Physics.PrimeChainTransferMatrixAndFieldHS

open InfoGeometry.Canonical.PrimeLeeYangFerromagneticChain
open InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

/-! ## 1. Nonzero External Field Hubbard–Stratonovich Identity -/

private def spinConfigBoolEquiv (n : ℕ) :
    (Fin n → IsingSpin) ≃ (Fin n → Bool) where
  toFun σ i :=
    match σ i with
    | .up => false
    | .down => true
  invFun b i := if b i then .down else .up
  left_inv σ := by funext i; cases h : σ i <;> simp [h]
  right_inv b := by funext i; cases h : b i <;> simp [h]

private theorem weightedMagnetization_eq_bool
    {n : ℕ} (C : PrimeFerromagneticChain n) (σ : Fin n → IsingSpin) :
    PrimeFerromagneticChain.weightedMagnetization C σ =
      ∑ i : Fin n, C.siteEnergy i *
        DRotorLeeYangAndBridges.spinSign (spinConfigBoolEquiv n σ i) := by
  unfold PrimeFerromagneticChain.weightedMagnetization
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;>
    simp [spinConfigBoolEquiv, h, IsingSpin.sign, DRotorLeeYangAndBridges.spinSign]

private theorem fieldEnergy_eq_bool
    {n : ℕ} (h : Fin n → ℝ) (σ : Fin n → IsingSpin) :
    PrimeFerromagneticChain.fieldEnergy h σ =
      -∑ i : Fin n, h i *
        DRotorLeeYangAndBridges.spinSign (spinConfigBoolEquiv n σ i) := by
  unfold PrimeFerromagneticChain.fieldEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hs : σ i <;>
    simp [spinConfigBoolEquiv, hs, IsingSpin.sign, DRotorLeeYangAndBridges.spinSign]

/-- Normalized Gaussian expectation identity: `(2πJ)^(-1/2) ∫ exp(-x²/(2J)) dx = 1`. -/
theorem gaussian_density_integral_eq_one {J : ℝ} (hJ : 0 < J) :
    (Real.sqrt (2 * Real.pi * J))⁻¹ *
      ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) = 1 := by
  have h0 := DRotorLeeYangAndBridges.hubbard_stratonovich_rank1 hJ 0
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * J) :=
    Real.sqrt_pos.mpr (by positivity)
  simp only [zero_mul, add_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h0
  rw [h0, inv_mul_cancel₀ hsqrt_pos.ne']

/-- Exact finite-volume Hubbard–Stratonovich identity for arbitrary site fields `h : Fin n → ℝ`.
    The coupling variance parameter is `J = 2 β κ`. -/
theorem finitePartition_field_eq_hubbardStratonovich
    {n : ℕ} (C : PrimeFerromagneticChain n) {β : ℝ} (h : Fin n → ℝ)
    (hβ : 0 < β) (hκ : 0 < C.kappa) :
    finitePartition C β h =
      (Real.sqrt (2 * Real.pi * (2 * β * C.kappa)))⁻¹ *
        ∫ x : ℝ,
          Real.exp (-(x ^ 2) / (2 * (2 * β * C.kappa))) *
            ∏ i : Fin n,
              (Real.exp (x * C.siteEnergy i + β * h i) +
                Real.exp (-(x * C.siteEnergy i + β * h i))) := by
  let J : ℝ := 2 * β * C.kappa
  have hJ : 0 < J := mul_pos (mul_pos two_pos hβ) hκ
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * J) := Real.sqrt_pos.mpr (by positivity)
  let S : (Fin n → Bool) → ℝ := fun b =>
    ∑ i : Fin n, C.siteEnergy i * DRotorLeeYangAndBridges.spinSign (b i)
  let H : (Fin n → Bool) → ℝ := fun b =>
    ∑ i : Fin n, h i * DRotorLeeYangAndBridges.spinSign (b i)
  let f : (Fin n → Bool) → ℝ → ℝ := fun b x =>
    Real.exp (β * H b) * Real.exp (-(x ^ 2) / (2 * J) + S b * x)
  have hint : ∀ b : Fin n → Bool, Integrable (f b) volume := by
    intro b
    have hcomp : f b = fun x =>
        (Real.exp (β * H b) * Real.exp ((J / 2) * S b ^ 2)) *
          Real.exp (-((2 * J)⁻¹) * (x - J * S b) ^ 2) := by
      funext x
      dsimp only [f]
      rw [mul_assoc]
      congr 1
      rw [← Real.exp_add]
      congr 1
      field_simp [hJ.ne']
      ring
    rw [hcomp]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * J)⁻¹)).comp_sub_right
      (J * S b)).const_mul _
  have hsum_int : ∀ (s : Finset (Fin n → Bool)),
      Integrable (fun x : ℝ => ∑ b ∈ s, f b x) volume ∧
        (∫ x : ℝ, ∑ b ∈ s, f b x) = ∑ b ∈ s, ∫ x : ℝ, f b x := by
    intro s
    classical
    refine Finset.induction ⟨by simp, by simp⟩ ?_ s
    intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hint a).add ih.1,
           by rw [MeasureTheory.integral_add (hint a) ih.1, ih.2]⟩
  have hprod_expand : ∀ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin n,
            (Real.exp (x * C.siteEnergy i + β * h i) +
              Real.exp (-(x * C.siteEnergy i + β * h i))) =
        ∑ b : Fin n → Bool, f b x := by
    intro x
    have hp : (∏ i : Fin n,
        (Real.exp (x * C.siteEnergy i + β * h i) +
          Real.exp (-(x * C.siteEnergy i + β * h i)))) =
        ∑ b : Fin n → Bool,
          ∏ i : Fin n,
            Real.exp ((x * C.siteEnergy i + β * h i) *
              DRotorLeeYangAndBridges.spinSign (b i)) := by
      have hterm : ∀ i : Fin n,
          Real.exp (x * C.siteEnergy i + β * h i) +
            Real.exp (-(x * C.siteEnergy i + β * h i)) =
          ∑ bi : Bool,
            Real.exp ((x * C.siteEnergy i + β * h i) *
              DRotorLeeYangAndBridges.spinSign bi) := by
        intro i
        rw [Fintype.sum_bool]
        simp [DRotorLeeYangAndBridges.spinSign, add_comm]
      simp_rw [hterm]
      exact Fintype.prod_sum fun i bi =>
        Real.exp ((x * C.siteEnergy i + β * h i) *
          DRotorLeeYangAndBridges.spinSign bi)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_sum]
    dsimp only [f, S, H]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hlin : (∑ i : Fin n,
        (x * C.siteEnergy i + β * h i) *
          DRotorLeeYangAndBridges.spinSign (b i)) =
        β * (∑ i : Fin n, h i * DRotorLeeYangAndBridges.spinSign (b i)) +
          (∑ i : Fin n, C.siteEnergy i * DRotorLeeYangAndBridges.spinSign (b i)) * x := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    ring
  have hRHS :
      (Real.sqrt (2 * Real.pi * J))⁻¹ *
          ∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * J)) *
              ∏ i : Fin n,
                (Real.exp (x * C.siteEnergy i + β * h i) +
                  Real.exp (-(x * C.siteEnergy i + β * h i))) =
        ∑ b : Fin n → Bool, Real.exp ((J / 2) * S b ^ 2 + β * H b) := by
    simp_rw [hprod_expand]
    rw [(hsum_int Finset.univ).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul,
        DRotorLeeYangAndBridges.hubbard_stratonovich_rank1 hJ (S b)]
    calc (Real.sqrt (2 * Real.pi * J))⁻¹ *
            (Real.exp (β * H b) *
              (Real.sqrt (2 * Real.pi * J) * Real.exp ((J / 2) * S b ^ 2)))
        = ((Real.sqrt (2 * Real.pi * J))⁻¹ * Real.sqrt (2 * Real.pi * J)) *
            (Real.exp ((J / 2) * S b ^ 2) * Real.exp (β * H b)) := by ring
      _ = Real.exp ((J / 2) * S b ^ 2 + β * H b) := by
            rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul, ← Real.exp_add]
  have hLHS :
      finitePartition C β h =
        ∑ b : Fin n → Bool, Real.exp ((J / 2) * S b ^ 2 + β * H b) := by
    unfold finitePartition
    classical
    refine Fintype.sum_equiv (spinConfigBoolEquiv n) _ _ fun σ => ?_
    rw [boltzmannWeight_eq_rankOne_exponential,
        weightedMagnetization_eq_bool C σ, fieldEnergy_eq_bool h σ]
    congr 1
    dsimp only [J, S, H]
    ring
  rw [hLHS, ← hRHS]

/-! ## 2. Exact `2 × 2` Transfer Matrix Derivation for the 1D Ising Ring -/

/-- Exact `2 × 2` transfer matrix for a 1D ferromagnetic Ising chain with nearest-neighbor
    coupling `K` and symmetric external field `h` (spin `0 ↦ +1`, spin `1 ↦ -1`). -/
def primeTransferMatrix (K h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (K + h), Real.exp (-K);
     Real.exp (-K), Real.exp (K - h)]

theorem primeTransferMatrix_det (K h : ℝ) :
    (primeTransferMatrix K h).det = Real.exp (2 * K) - Real.exp (-2 * K) := by
  rw [Matrix.det_fin_two]
  simp only [primeTransferMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1 <;> ring_nf

theorem primeTransferMatrix_det_pos {K : ℝ} (hK : 0 < K) (h : ℝ) :
    0 < (primeTransferMatrix K h).det := by
  rw [primeTransferMatrix_det]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hK]))

theorem primeTransferMatrix_trace (K h : ℝ) :
    (primeTransferMatrix K h).trace = Real.exp (K + h) + Real.exp (K - h) := by
  rw [Matrix.trace_fin_two]
  simp [primeTransferMatrix]

theorem primeTransferMatrix_disc_nonneg (K h : ℝ) :
    0 ≤ (primeTransferMatrix K h).trace ^ 2 - 4 * (primeTransferMatrix K h).det := by
  rw [primeTransferMatrix_trace, primeTransferMatrix_det]
  have h1 : (Real.exp (K + h) + Real.exp (K - h)) ^ 2 -
      4 * (Real.exp (2 * K) - Real.exp (-2 * K)) =
      (Real.exp (K + h) - Real.exp (K - h)) ^ 2 + 4 * Real.exp (-2 * K) := by
    have hprod : Real.exp (K + h) * Real.exp (K - h) = Real.exp (2 * K) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [hprod]
  rw [h1]
  positivity

/-- Larger Perron–Frobenius eigenvalue `λ₊` of `primeTransferMatrix K h`. -/
def primeTransferLambdaPlus (K h : ℝ) : ℝ :=
  ((primeTransferMatrix K h).trace +
    Real.sqrt ((primeTransferMatrix K h).trace ^ 2 - 4 * (primeTransferMatrix K h).det)) / 2

/-- Smaller eigenvalue `λ₋` of `primeTransferMatrix K h`. -/
def primeTransferLambdaMinus (K h : ℝ) : ℝ :=
  ((primeTransferMatrix K h).trace -
    Real.sqrt ((primeTransferMatrix K h).trace ^ 2 - 4 * (primeTransferMatrix K h).det)) / 2

theorem primeTransferLambda_sum_eq_trace (K h : ℝ) :
    primeTransferLambdaPlus K h + primeTransferLambdaMinus K h =
      (primeTransferMatrix K h).trace := by
  unfold primeTransferLambdaPlus primeTransferLambdaMinus
  ring

theorem primeTransferLambda_mul_eq_det (K h : ℝ) :
    primeTransferLambdaPlus K h * primeTransferLambdaMinus K h =
      (primeTransferMatrix K h).det := by
  have hd := primeTransferMatrix_disc_nonneg K h
  unfold primeTransferLambdaPlus primeTransferLambdaMinus
  have hsq : Real.sqrt ((primeTransferMatrix K h).trace ^ 2 -
      4 * (primeTransferMatrix K h).det) ^ 2 =
      (primeTransferMatrix K h).trace ^ 2 - 4 * (primeTransferMatrix K h).det :=
    Real.sq_sqrt hd
  nlinarith

/-- Open-chain spin-path sum of length `m` between boundary spins `a, b : Fin 2`. -/
def primeChainSum (K h : ℝ) : ℕ → Fin 2 → Fin 2 → ℝ
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ c : Fin 2, primeChainSum K h m a c * primeTransferMatrix K h c b

theorem primeChainSum_eq_pow_apply (K h : ℝ) (m : ℕ) (a b : Fin 2) :
    primeChainSum K h m a b = (primeTransferMatrix K h ^ m) a b := by
  induction m generalizing a b with
  | zero => simp [primeChainSum, Matrix.one_apply]
  | succ m ih =>
      simp only [primeChainSum, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => by rw [ih]

/-- Explicit path sum over `Fin (N + 1) → Fin 2` for the periodic Ising ring of length `N + 1`. -/
def primeRingPartition (K h : ℝ) (N : ℕ) : ℝ :=
  ∑ a : Fin 2, primeChainSum K h N a a

/-- Exact transfer-matrix identity for the periodic 1D Ising ring:
    `Z_N(K, h) = Tr(T(K, h)^N)`. -/
theorem primeRingPartition_eq_trace_pow (K h : ℝ) (N : ℕ) :
    primeRingPartition K h N = (primeTransferMatrix K h ^ N).trace := by
  unfold primeRingPartition Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun a _ => primeChainSum_eq_pow_apply K h N a a

/-- Direct non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem primeTransferMatrix_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨primeTransferMatrix 0 1, !![0, 1; 0, 0], fun h => ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp only [primeTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h01
  have hlt : Real.exp (0 - 1 : ℝ) < Real.exp (1 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  exact hlt.ne' h01

end InfoGeometry.Physics.PrimeChainTransferMatrixAndFieldHS
