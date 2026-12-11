/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbs
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

set_option autoImplicit false

/-!
# The modular surprisal operator of a KMS state and the `P₀` horizon

Owners reused:
* `InfoGeometry.Thermo.RealMatrixGibbs` (`density`, `partition`, `massieu`, `log_density`,
  real CFC logarithm on `Matrix n n ℝ`);
* `InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow` (`K3`, `J3`, `P0`, `P1`, `P2`).

The generator is not chosen; it is read off the state. For a faithful real density `ρ` the
**modular surprisal operator** is `𝒮(ρ) = -log ρ` (real continuous functional calculus).

General finite statements (`Matrix n n ℝ`):
1. `exp_neg_modularSurprisal`: `exp(-𝒮(ρ)) = ρ`; `modularSurprisal_unique`: `𝒮(ρ)` is the
   only self-adjoint `K` with `exp(-K) = ρ`.
2. `modularSurprisal_gibbs`: for the Gibbs state of a self-adjoint `H`,
   `𝒮(density(-H)) = H + log Z • 1`. In particular `H = 0` only gives the constant
   `log (dim)`; a nontrivial horizon needs a nontrivial modular generator.
3. `modular_kms`: the state `ω(X) = tr(ρ X)` satisfies the KMS boundary identity at `β = 1`
   for its own (imaginary-time) modular flow `τ_s(Y) = exp(-s𝒮) Y exp(s𝒮)`:
   `ω(X τ₁(Y)) = ω(Y X)`; `modularFlow_fixes_state`: `τ_s(ρ) = ρ`.

`P₀` horizon on the real `4 × 4` stage. `bwState = density(-(2π) K₃)` is the Gibbs state of
the longitudinal boost `K₃` at `β = 2π` (the finite analogue of the Bisognano–Wichmann wedge
state; the theorem itself is not proved here). Then
4. `bw_modularSurprisal`: `𝒮(bwState) = 2π K₃ + log Z • 1`.
5. `bw_horizon_iff`: `𝒮 v = (log Z) v ↔ P₀ v = v`, i.e. `P₀` is exactly the eigenspace of the
   modular surprisal at the free-energy value `log Z` (zero relative modular energy).
6. `bwState_horizon_compression`: `P₀ ρ P₀ = Z⁻¹ P₀`, so the state restricted to the horizon
   is maximally mixed; `bwState_horizon_readout`: `ω(P₀) = 2/Z`.
7. Real Majorana structure on the horizon: `J₃` is real antisymmetric with `J₃² = -P₀`
   (a complex structure on `range P₀`), commutes with `𝒮` and with `ρ` (`bw_J3_commute`,
   `bwState_mul_J3`), and `ω(J₃) = 0` (`bwState_J3_readout`): vanishing horizon two-point
   correlation, the maximally mixed real Majorana pair.

Not claimed: the Bisognano–Wichmann theorem for a Poincaré-covariant net, a CAR/Fock-space
quasi-free state, or an infinite-dimensional (type III) modular theory.
-/

noncomputable section

namespace InfoGeometry.Canonical.ModularSurprisalP0Horizon

open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

local instance instNormedAlgebraRatMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℚ (Matrix n n ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)

/-! ## 1. Modular surprisal of a faithful density -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The modular surprisal operator `𝒮(ρ) = -log ρ`. -/
def modularSurprisal (ρ : Matrix n n ℝ) : Matrix n n ℝ := -CFC.log ρ

theorem modularSurprisal_isSelfAdjoint (ρ : Matrix n n ℝ) :
    IsSelfAdjoint (modularSurprisal ρ) :=
  IsSelfAdjoint.log.neg

theorem exp_neg_modularSurprisal (ρ : Matrix n n ℝ) (hρ : IsStrictlyPositive ρ) :
    NormedSpace.exp (-modularSurprisal ρ) = ρ := by
  rw [modularSurprisal, neg_neg, CFC.exp_log ρ hρ]

/-- The modular surprisal is the unique self-adjoint generator of `ρ`. -/
theorem modularSurprisal_unique (ρ K : Matrix n n ℝ) (hK : IsSelfAdjoint K)
    (h : NormedSpace.exp (-K) = ρ) : modularSurprisal ρ = K := by
  rw [modularSurprisal, ← h, CFC.log_exp (-K) hK.neg, neg_neg]

/-- Gibbs states: `𝒮(density(-H)) = H + log Z • 1`. -/
theorem modularSurprisal_gibbs [Nonempty n] (H : Matrix n n ℝ) (hH : IsSelfAdjoint H) :
    modularSurprisal (density (-H)) = H + massieu (-H) • (1 : Matrix n n ℝ) := by
  rw [modularSurprisal, log_density (-H) hH.neg, neg_sub, sub_neg_eq_add, add_comm]

/-- Imaginary-time modular flow `τ_s(Y) = exp(-s𝒮) Y exp(s𝒮)`. -/
def modularFlow (ρ : Matrix n n ℝ) (s : ℝ) (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (-(s • modularSurprisal ρ)) * Y * NormedSpace.exp (s • modularSurprisal ρ)

private theorem exp_mul_exp_neg (S : Matrix n n ℝ) :
    NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private theorem exp_neg_mul_exp (S : Matrix n n ℝ) :
    NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

theorem modularFlow_one (ρ : Matrix n n ℝ) (hρ : IsStrictlyPositive ρ) (Y : Matrix n n ℝ) :
    modularFlow ρ 1 Y = ρ * Y * NormedSpace.exp (modularSurprisal ρ) := by
  simp only [modularFlow, one_smul]
  rw [exp_neg_modularSurprisal ρ hρ]

/-- KMS boundary identity at `β = 1` for the modular flow of `ω(X) = tr(ρ X)`. -/
theorem modular_kms (ρ : Matrix n n ℝ) (hρ : IsStrictlyPositive ρ) (X Y : Matrix n n ℝ) :
    Matrix.trace (ρ * (X * modularFlow ρ 1 Y)) = Matrix.trace (ρ * (Y * X)) := by
  rw [modularFlow_one ρ hρ]
  set E := NormedSpace.exp (modularSurprisal ρ)
  have hE : E * ρ = 1 := by
    have h := exp_mul_exp_neg (modularSurprisal ρ)
    rwa [exp_neg_modularSurprisal ρ hρ] at h
  calc Matrix.trace (ρ * (X * (ρ * Y * E)))
      = Matrix.trace ((ρ * X * ρ * Y) * E) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (E * (ρ * X * ρ * Y)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((E * ρ) * (X * (ρ * Y))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (X * (ρ * Y)) := by rw [hE, Matrix.one_mul]
    _ = Matrix.trace ((ρ * Y) * X) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ * (Y * X)) := by rw [Matrix.mul_assoc]

/-- The modular flow fixes the state. -/
theorem modularFlow_fixes_state (ρ : Matrix n n ℝ) (hρ : IsStrictlyPositive ρ) (s : ℝ) :
    modularFlow ρ s ρ = ρ := by
  set S := modularSurprisal ρ
  have hcomm : Commute (NormedSpace.exp (-(s • S))) ρ := by
    rw [← exp_neg_modularSurprisal ρ hρ]
    exact (((Commute.refl S).smul_left s).neg_left.neg_right).exp_right.exp_left
  rw [modularFlow, hcomm.eq, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]

end General

/-! ## 2. Exponentials annihilated by a projector -/

private theorem exp_mul_of_mul_eq_zero {A P : Matrix (Fin 4) (Fin 4) ℝ} (hAP : A * P = 0) :
    NormedSpace.exp A * P = P := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).tsum_mul_right P,
    tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [smul_mul_assoc, pow_succ, Matrix.mul_assoc, hAP, Matrix.mul_zero, smul_zero]

private theorem mul_exp_of_mul_eq_zero {A P : Matrix (Fin 4) (Fin 4) ℝ} (hPA : P * A = 0) :
    P * NormedSpace.exp A = P := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).tsum_mul_left P,
    tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [mul_smul_comm, pow_succ', ← Matrix.mul_assoc, hPA, Matrix.zero_mul, smul_zero]

/-! ## 3. The Bisognano–Wichmann-type boost state on the real `4 × 4` stage -/

theorem K3_isSelfAdjoint : IsSelfAdjoint K3 := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K3]

theorem K3_mul_P0 : K3 * P0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K3, P0, Matrix.mul_apply, Fin.sum_univ_four]

theorem P0_mul_K3 : P0 * K3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K3, P0, Matrix.mul_apply, Fin.sum_univ_four]

theorem P0_eq_one_sub_K3_sq : P0 = 1 - K3 * K3 := by
  obtain ⟨-, hJ⟩ := spin_algebra
  obtain ⟨-, -, hu⟩ := boost_spin_annihilation_and_unity
  rw [← hu, spin_algebra.1, sub_neg_eq_add, add_sub_cancel_left]

/-- The boost generator scaled by the Bisognano–Wichmann inverse temperature `2π`. -/
def bwGenerator : Matrix (Fin 4) (Fin 4) ℝ := (2 * Real.pi) • K3

/-- Gibbs state of the boost at `β = 2π`. -/
def bwState : Matrix (Fin 4) (Fin 4) ℝ := density (-bwGenerator)

/-- Its partition function and free energy. -/
def bwPartition : ℝ := partition (-bwGenerator)

def bwFreeEnergy : ℝ := massieu (-bwGenerator)

theorem bwGenerator_isSelfAdjoint : IsSelfAdjoint bwGenerator :=
  IsSelfAdjoint.smul (IsSelfAdjoint.all _) K3_isSelfAdjoint

theorem bwState_strictlyPositive : IsStrictlyPositive bwState :=
  density_strictlyPositive _ bwGenerator_isSelfAdjoint.neg

theorem bwPartition_pos : 0 < bwPartition :=
  partition_pos _ bwGenerator_isSelfAdjoint.neg

theorem bwState_trace : Matrix.trace bwState = 1 :=
  trace_density _ bwPartition_pos.ne'

/-- The modular surprisal of the boost KMS state is `2π K₃ + log Z • 1`. -/
theorem bw_modularSurprisal :
    modularSurprisal bwState = (2 * Real.pi) • K3 + bwFreeEnergy • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
  modularSurprisal_gibbs bwGenerator bwGenerator_isSelfAdjoint

theorem bw_modularSurprisal_mul_P0 :
    modularSurprisal bwState * P0 = bwFreeEnergy • P0 := by
  rw [bw_modularSurprisal, Matrix.add_mul, Matrix.smul_mul, K3_mul_P0, smul_zero, zero_add,
    Matrix.smul_mul, Matrix.one_mul]

/-- `P₀` is exactly the eigenspace of the modular surprisal at the free energy `log Z`. -/
theorem bw_horizon_iff (v : Fin 4 → ℝ) :
    modularSurprisal bwState *ᵥ v = bwFreeEnergy • v ↔ P0 *ᵥ v = v := by
  have hK : modularSurprisal bwState *ᵥ v = (2 * Real.pi) • (K3 *ᵥ v) + bwFreeEnergy • v := by
    rw [bw_modularSurprisal, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  rw [hK, add_eq_right, smul_eq_zero, or_iff_right h2pi]
  constructor
  · intro h0
    rw [P0_eq_one_sub_K3_sq, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero, sub_zero]
  · intro hv
    rw [← hv, Matrix.mulVec_mulVec, K3_mul_P0, Matrix.zero_mulVec]

theorem bwGenerator_neg_mul_P0 : -bwGenerator * P0 = 0 := by
  rw [Matrix.neg_mul, bwGenerator, Matrix.smul_mul, K3_mul_P0, smul_zero, neg_zero]

theorem P0_mul_bwGenerator_neg : P0 * -bwGenerator = 0 := by
  rw [Matrix.mul_neg, bwGenerator, Matrix.mul_smul, P0_mul_K3, smul_zero, neg_zero]

theorem bwState_mul_P0 : bwState * P0 = bwPartition⁻¹ • P0 := by
  rw [bwState, density, Matrix.smul_mul, exp_mul_of_mul_eq_zero bwGenerator_neg_mul_P0]
  rfl

theorem P0_mul_bwState : P0 * bwState = bwPartition⁻¹ • P0 := by
  rw [bwState, density, Matrix.mul_smul, mul_exp_of_mul_eq_zero P0_mul_bwGenerator_neg]
  rfl

/-- The state compressed to the horizon is maximally mixed: `P₀ ρ P₀ = Z⁻¹ P₀`. -/
theorem bwState_horizon_compression : P0 * bwState * P0 = bwPartition⁻¹ • P0 := by
  rw [P0_mul_bwState, Matrix.smul_mul, projectors_idempotent.2.2]

/-- Horizon occupation `ω(P₀) = 2 / Z`. -/
theorem bwState_horizon_readout : Matrix.trace (bwState * P0) = 2 / bwPartition := by
  rw [bwState_mul_P0, Matrix.trace_smul, projectors_traces.2.2, smul_eq_mul, div_eq_inv_mul]

/-! ## 4. The real Majorana complex structure on the horizon -/

theorem J3_antisymmetric : J3ᵀ = -J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3]

theorem J3_mul_P0 : J3 * P0 = J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3, P0, Matrix.mul_apply, Fin.sum_univ_four]

theorem P0_mul_J3 : P0 * J3 = J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3, P0, Matrix.mul_apply, Fin.sum_univ_four]

/-- `J₃` is a complex structure on `range P₀`: `J₃² = -P₀`. -/
theorem J3_sq : J3 * J3 = -P0 := spin_algebra.1

/-- `J₃` commutes with the modular surprisal. -/
theorem bw_J3_commute : J3 * modularSurprisal bwState = modularSurprisal bwState * J3 := by
  obtain ⟨hKJ, hJK, -⟩ := boost_spin_annihilation_and_unity
  rw [bw_modularSurprisal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hJK, hKJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem bwState_mul_J3 : bwState * J3 = bwPartition⁻¹ • J3 := by
  conv_lhs => rw [← P0_mul_J3]
  rw [← Matrix.mul_assoc, bwState_mul_P0, Matrix.smul_mul, P0_mul_J3]

theorem J3_mul_bwState : J3 * bwState = bwPartition⁻¹ • J3 := by
  conv_lhs => rw [← J3_mul_P0]
  rw [Matrix.mul_assoc, P0_mul_bwState, Matrix.mul_smul, J3_mul_P0]

/-- Vanishing horizon two-point correlation of the real Majorana pair: `ω(J₃) = 0`. -/
theorem bwState_J3_readout : Matrix.trace (bwState * J3) = 0 := by
  rw [bwState_mul_J3, Matrix.trace_smul]
  simp [J3, Matrix.trace, Fin.sum_univ_four]

/-- Noncommutativity on the stage (`K₁ J₃ ≠ J₃ K₁`). -/
theorem stage_noncommutative : K1 * J3 ≠ J3 * K1 := by
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h
  simp [K1, J3, Matrix.mul_apply, Fin.sum_univ_four] at h02

/-! ## 5. Explicit `BUCKET 3` boundaries -/

/-- Typed boundary records for results not proved in this module. -/
def ModularHorizonBoundaries : Type := Prop × Prop × Prop

end InfoGeometry.Canonical.ModularSurprisalP0Horizon

end
