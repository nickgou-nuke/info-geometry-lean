/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-!
# Boost-generated Gibbs/KMS state and the horizon projector `P₀`

The Gibbs Hamiltonian here is the longitudinal Rindler boost `K₃` (complexified, on `M₄(ℂ)`), with the native functional-calculus density `exp(−β K₃)` of
`FiniteMatrixGibbsFunctional`.

Proved here:

1. `spectrum ℝ K₃ ⊆ {−1, 0, 1}` from `K₃³ = K₃`, and the explicit spectral form
   `exp(−β K₃) = P₀ + e^{−β} P₁ + e^{β} P₂` (`gibbsDensity_boostC`).
2. The Gibbs functional for `K₃` satisfies the algebraic KMS boundary identity at every `β`.
3. `P₀ = 1 − K₃²` is the zero-boost sector: `K₃ P₀ = P₀ K₃ = 0`, and the modular boundary map
   `X ↦ ρ_β X ρ_β⁻¹` fixes `P₀`.
4. Readouts `ω_β(P₀) = 2 / (2 + e^{−β} + e^{β}) = 1 / (1 + cosh β)`,
   `ω_β(P₁) = e^{−β} / Z_β`, `ω_β(P₂) = e^{β} / Z_β`, and the value at `β = 2π`.
5. **Modular Hamiltonian = operator surprisal.** `K_mod := cfc (−log) ρ_β` with
   `ρ_β = Z_β⁻¹ exp(−β K₃)` satisfies `K_mod = β K₃ + (log Z_β) 1` (finite Bisognano–Wichmann
   form); `K_mod P₀ = (log Z_β) P₀`, `K_mod P₁ = (β + log Z_β) P₁`,
   `K_mod P₂ = (−β + log Z_β) P₂`; `exp(−K_mod) = ρ_β`, so the Gibbs functional of `K_mod` at
   inverse temperature `1` is the boost state; and `S(ρ_β) = ω_β(K_mod)`.
6. `K₃ K₁ ≠ K₁ K₃`: the boost generators do not commute.

Scope: finite-dimensional `4 × 4` matrices only. The Bisognano–Wichmann theorem (the vacuum
restricted to a Rindler wedge is KMS at `β = 2π` for the boost) is a theorem about the
Poincaré-covariant net of von Neumann algebras and is NOT proved here; `β = 2π` is only a
specialization of the finite formula. `P₀` is the boost-invariant sector, not the ground state:
the ground eigenvalue of `K₃` is `−1`, on `P₂`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.HorizonBoostGibbsKMS

open Matrix Polynomial
open InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-! ## 1. Complexified horizon operators -/

/-- Entrywise complexification `M₄(ℝ) →+* M₄(ℂ)`. -/
def toC : Matrix (Fin 4) (Fin 4) ℝ →+* Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.ofRealHom.mapMatrix

/-- Complexified Rindler boost `K₃`. -/
def boostC : Matrix (Fin 4) (Fin 4) ℂ := toC K3

/-- Complexified transverse horizon projector `P₀`. -/
def P0C : Matrix (Fin 4) (Fin 4) ℂ := toC P0

/-- Complexified outgoing null projector `P₁`. -/
def P1C : Matrix (Fin 4) (Fin 4) ℂ := toC P1

/-- Complexified ingoing null projector `P₂`. -/
def P2C : Matrix (Fin 4) (Fin 4) ℂ := toC P2

theorem trace_toC (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (toC M) = ((Matrix.trace M : ℝ) : ℂ) := by
  simp [toC, Matrix.trace, Matrix.diag]

theorem boostC_isHermitian : boostC.IsHermitian := by
  show boostCᴴ = boostC
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostC, toC, K3]

theorem boostC_eq : boostC = P1C - P2C := by
  rw [boostC, P1C, P2C, boost_algebra.1, map_sub]

theorem boostC_sq : boostC * boostC = P1C + P2C := by
  rw [boostC, P1C, P2C, ← map_mul, boost_algebra.2.1, map_add]

theorem boostC_cube : boostC * boostC * boostC = boostC := by
  rw [boostC, ← map_mul, ← map_mul, boost_algebra.2.2]

theorem projC_sum_one : P0C + P1C + P2C = 1 := by
  rw [P0C, P1C, P2C, ← map_add, ← map_add, ← map_one toC, ← projectors_sum_one]
  congr 1
  abel

theorem projC_idempotent : P0C * P0C = P0C ∧ P1C * P1C = P1C ∧ P2C * P2C = P2C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [P0C, ← map_mul, projectors_idempotent.2.2]
  · rw [P1C, ← map_mul, projectors_idempotent.1]
  · rw [P2C, ← map_mul, projectors_idempotent.2.1]

theorem projC_orthogonal :
    P1C * P2C = 0 ∧ P2C * P1C = 0 ∧ P1C * P0C = 0 ∧ P0C * P1C = 0 ∧
      P2C * P0C = 0 ∧ P0C * P2C = 0 := by
  obtain ⟨h12, h21, h10, h01, h20, h02⟩ := projectors_orthogonal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P1C, P2C, ← map_mul, h12, map_zero]
  · rw [P1C, P2C, ← map_mul, h21, map_zero]
  · rw [P1C, P0C, ← map_mul, h10, map_zero]
  · rw [P1C, P0C, ← map_mul, h01, map_zero]
  · rw [P2C, P0C, ← map_mul, h20, map_zero]
  · rw [P2C, P0C, ← map_mul, h02, map_zero]

theorem projC_traces :
    Matrix.trace P0C = 2 ∧ Matrix.trace P1C = 1 ∧ Matrix.trace P2C = 1 := by
  obtain ⟨h1, h2, h0⟩ := projectors_traces
  refine ⟨?_, ?_, ?_⟩
  · simp [P0C, trace_toC, h0]
  · simp [P1C, trace_toC, h1]
  · simp [P2C, trace_toC, h2]

/-- `P₀ = 1 − K₃²`: the horizon screen is the kernel sector of the boost. -/
theorem P0C_eq_one_sub_boost_sq : P0C = 1 - boostC * boostC := by
  rw [boostC_sq, ← projC_sum_one]
  abel

/-- The boost annihilates the horizon screen on both sides. -/
theorem boostC_mul_P0C : boostC * P0C = 0 ∧ P0C * boostC = 0 := by
  obtain ⟨_, _, h10, h01, h20, h02⟩ := projC_orthogonal
  rw [boostC_eq]
  exact ⟨by rw [sub_mul, h10, h20, sub_zero], by rw [mul_sub, h01, h02, sub_zero]⟩

/-- Explicit non-commutativity witness on the complex `4 × 4` stage. -/
theorem exists_noncomm_mat4C : ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨toC K3, toC K1, ?_⟩
  intro h
  have h31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 1) h
  simp [toC, K3, K1, Matrix.mul_apply, Fin.sum_univ_four] at h31

/-- The Rindler boosts `K₃` and `K₁` do not commute. -/
theorem boost_K3_K1_noncomm : boostC * toC K1 ≠ toC K1 * boostC := by
  intro h
  have h31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 1) h
  simp [boostC, toC, K3, K1, Matrix.mul_apply, Fin.sum_univ_four] at h31

/-! ## 2. Spectrum of the boost and the explicit Gibbs density -/

/-- `K₃³ = K₃` forces `spectrum ℝ K₃ ⊆ {−1, 0, 1}`. -/
theorem spectrum_boostC {x : ℝ} (hx : x ∈ spectrum ℝ boostC) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  have h := spectrum.subset_polynomial_aeval boostC (X ^ 3 - X : ℝ[X]) ⟨x, hx, rfl⟩
  have h0 : aeval boostC (X ^ 3 - X : ℝ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X]
    rw [pow_succ, pow_two, boostC_cube, sub_self]
  rw [h0, spectrum.zero_eq, Set.mem_singleton_iff] at h
  simp only [eval_sub, eval_pow, eval_X] at h
  have hfac : (x + 1) * (x * (x - 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hfac with h1 | h1
  · left; linear_combination h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · right; left; exact h2
    · right; right; linear_combination h2

/-- Spectral form of the functional-calculus Gibbs density:
`exp(−β K₃) = P₀ + e^{−β} P₁ + e^{β} P₂`. -/
theorem gibbsDensity_boostC (β : ℝ) :
    gibbsDensity boostC boostC_isHermitian β =
      P0C + Real.exp (-β) • P1C + Real.exp β • P2C := by
  have hq : (spectrum ℝ boostC).EqOn (expWeight β)
      (fun x => (C 1 + C ((Real.exp (-β) - Real.exp β) / 2) * X +
        C ((Real.exp (-β) + Real.exp β) / 2 - 1) * X ^ 2 : ℝ[X]).eval x) := by
    intro x hx
    simp only [expWeight, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    rcases spectrum_boostC hx with rfl | rfl | rfl
    · rw [show -β * -1 = β by ring]; ring
    · rw [mul_zero, Real.exp_zero]; ring
    · rw [mul_one]; ring
  rw [gibbsDensity, ← boostC_isHermitian.cfc_eq, cfc_congr hq,
    cfc_polynomial _ boostC (show IsSelfAdjoint boostC from boostC_isHermitian)]
  simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  rw [pow_two, boostC_sq, boostC_eq, ← projC_sum_one]
  module

/-! ## 3. KMS state, modular invariance of `P₀`, and readouts -/

/-- The boost Gibbs state. -/
def boostState (β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  gibbsFunctional boostC boostC_isHermitian β

/-- Normalization, positivity, and the algebraic KMS boundary identity for the boost state. -/
theorem boostState_kms (β : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    boostState β 1 = 1 ∧ 0 ≤ (boostState β (star A * A)).re ∧
      boostState β (A * B) =
        boostState β (B * gibbsImaginaryTimeAlgEquiv boostC boostC_isHermitian β A) :=
  ⟨gibbsFunctional_one _ _ β, gibbsFunctional_positive _ _ β A,
    gibbsFunctional_kms _ _ β A B⟩

theorem gibbsDensity_boostC_mul_P0C (β : ℝ) :
    gibbsDensity boostC boostC_isHermitian β * P0C = P0C ∧
      P0C * gibbsDensity boostC boostC_isHermitian β = P0C := by
  obtain ⟨h0, _, _⟩ := projC_idempotent
  obtain ⟨_, _, h10, h01, h20, h02⟩ := projC_orthogonal
  rw [gibbsDensity_boostC]
  constructor
  · rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, h0, h10, h20, smul_zero, smul_zero,
      add_zero, add_zero]
  · rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, h0, h01, h02, smul_zero, smul_zero,
      add_zero, add_zero]

/-- The modular boundary map `X ↦ ρ_β X ρ_β⁻¹` of the boost state fixes the horizon screen. -/
theorem modular_fixes_P0C (β : ℝ) :
    gibbsImaginaryTimeAlgEquiv boostC boostC_isHermitian β P0C = P0C := by
  obtain ⟨hDP, hPD⟩ := gibbsDensity_boostC_mul_P0C β
  rw [gibbsImaginaryTimeAlgEquiv_apply, hDP]
  calc P0C * (((gibbsDensityUnit boostC boostC_isHermitian β)⁻¹ :
        (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ)
      = (P0C * gibbsDensity boostC boostC_isHermitian β) *
          (((gibbsDensityUnit boostC boostC_isHermitian β)⁻¹ :
            (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ) := by rw [hPD]
    _ = P0C := by
      rw [mul_assoc, ← gibbsDensityUnit_coe boostC boostC_isHermitian β, Units.mul_inv,
        mul_one]

/-- Partition function `Z_β = tr exp(−β K₃) = 2 + e^{−β} + e^{β}`. -/
theorem boost_partition (β : ℝ) :
    Matrix.trace (gibbsDensity boostC boostC_isHermitian β) =
      (2 + Real.exp (-β) + Real.exp β : ℝ) := by
  obtain ⟨t0, t1, t2⟩ := projC_traces
  rw [gibbsDensity_boostC, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, t0, t1, t2, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem boost_partition_pos (β : ℝ) : 0 < 2 + Real.exp (-β) + Real.exp β := by positivity

/-- `ω_β(P₀) = 2 / (2 + e^{−β} + e^{β})`. -/
theorem boostState_P0C (β : ℝ) :
    boostState β P0C = ((2 / (2 + Real.exp (-β) + Real.exp β) : ℝ) : ℂ) := by
  rw [boostState, gibbsFunctional_apply, (gibbsDensity_boostC_mul_P0C β).1, boost_partition,
    projC_traces.1]
  push_cast
  ring

/-- `ω_β(P₁) = e^{−β} / Z_β`. -/
theorem boostState_P1C (β : ℝ) :
    boostState β P1C = ((Real.exp (-β) / (2 + Real.exp (-β) + Real.exp β) : ℝ) : ℂ) := by
  obtain ⟨_, h1, _⟩ := projC_idempotent
  obtain ⟨_, h21, _, h01, _, _⟩ := projC_orthogonal
  have hD : gibbsDensity boostC boostC_isHermitian β * P1C = Real.exp (-β) • P1C := by
    rw [gibbsDensity_boostC, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, h01, h1,
      h21, smul_zero, zero_add, add_zero]
  rw [boostState, gibbsFunctional_apply, hD, boost_partition, Matrix.trace_smul,
    projC_traces.2.1, Complex.real_smul]
  push_cast
  ring

/-- `ω_β(P₂) = e^{β} / Z_β`. -/
theorem boostState_P2C (β : ℝ) :
    boostState β P2C = ((Real.exp β / (2 + Real.exp (-β) + Real.exp β) : ℝ) : ℂ) := by
  obtain ⟨_, _, h2⟩ := projC_idempotent
  obtain ⟨h12, _, _, _, _, h02⟩ := projC_orthogonal
  have hD : gibbsDensity boostC boostC_isHermitian β * P2C = Real.exp β • P2C := by
    rw [gibbsDensity_boostC, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, h02, h12, h2,
      smul_zero, zero_add, zero_add]
  rw [boostState, gibbsFunctional_apply, hD, boost_partition, Matrix.trace_smul,
    projC_traces.2.2, Complex.real_smul]
  push_cast
  ring

/-- Hyperbolic form `ω_β(P₀) = 1 / (1 + cosh β)`. -/
theorem boostState_P0C_cosh (β : ℝ) :
    boostState β P0C = ((1 / (1 + Real.cosh β) : ℝ) : ℂ) := by
  rw [boostState_P0C, Real.cosh_eq]
  congr 1
  have h2 : 1 + (Real.exp β + Real.exp (-β)) / 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (boost_partition_pos β).ne' h2]
  ring

/-- Specialization at `β = 2π`: `ω_{2π}(P₀) = 1 / (1 + cosh 2π)`. -/
theorem boostState_P0C_two_pi :
    boostState (2 * Real.pi) P0C = ((1 / (1 + Real.cosh (2 * Real.pi)) : ℝ) : ℂ) :=
  boostState_P0C_cosh (2 * Real.pi)

/-! ## 4. Modular Hamiltonian: the surprisal `−log ρ_β` lifted to operators -/

/-- Real partition function `Z_β = 2 + e^{−β} + e^{β}`. -/
def boostZ (β : ℝ) : ℝ := 2 + Real.exp (-β) + Real.exp β

theorem boostZ_pos (β : ℝ) : 0 < boostZ β := by
  unfold boostZ
  positivity

/-- Normalized boost density matrix `ρ_β = Z_β⁻¹ exp(−β K₃)`. -/
def boostRho (β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (boostZ β)⁻¹ • gibbsDensity boostC boostC_isHermitian β

/-- Modular Hamiltonian of `ρ_β`: the surprisal `x ↦ −log x` applied to `ρ_β` by the
continuous functional calculus. -/
def modularHamiltonian (β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  cfc (fun x : ℝ => -Real.log x) (boostRho β)

theorem boostRho_eq_cfc (β : ℝ) :
    boostRho β = cfc (fun x : ℝ => (boostZ β)⁻¹ * expWeight β x) boostC := by
  rw [boostRho, gibbsDensity, ← boostC_isHermitian.cfc_eq,
    cfc_const_mul (boostZ β)⁻¹ (expWeight β) boostC (by unfold expWeight; fun_prop)]

theorem modularHamiltonian_isHermitian (β : ℝ) : (modularHamiltonian β).IsHermitian :=
  cfc_predicate (fun x : ℝ => -Real.log x) (boostRho β)

/-- **Modular Hamiltonian of the boost state:** `−log ρ_β = β K₃ + (log Z_β) 1`. -/
theorem modularHamiltonian_eq (β : ℝ) :
    modularHamiltonian β =
      β • boostC + Real.log (boostZ β) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hsa : IsSelfAdjoint boostC := boostC_isHermitian
  have hg : ContinuousOn (fun x : ℝ => (boostZ β)⁻¹ * expWeight β x) (spectrum ℝ boostC) := by
    unfold expWeight
    fun_prop
  have hlog : ContinuousOn (fun x : ℝ => -Real.log x)
      ((fun x : ℝ => (boostZ β)⁻¹ * expWeight β x) '' spectrum ℝ boostC) := by
    apply ContinuousOn.neg
    apply Real.continuousOn_log.mono
    rintro _ ⟨x, _, rfl⟩
    have hpos : 0 < (boostZ β)⁻¹ * expWeight β x := by
      unfold expWeight
      have hZ := boostZ_pos β
      positivity
    exact Set.mem_compl_singleton_iff.mpr hpos.ne'
  rw [modularHamiltonian, boostRho_eq_cfc, ← cfc_comp _ _ boostC hsa hlog hg]
  have hpt : ∀ x : ℝ,
      ((fun x : ℝ => -Real.log x) ∘ (fun x : ℝ => (boostZ β)⁻¹ * expWeight β x)) x =
        (C β * X + C (Real.log (boostZ β)) : ℝ[X]).eval x := by
    intro x
    simp only [Function.comp_apply, expWeight, eval_add, eval_mul, eval_C, eval_X]
    rw [Real.log_mul (inv_ne_zero (boostZ_pos β).ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp, neg_add, neg_neg, neg_mul, neg_neg, add_comm]
  rw [cfc_congr (fun x _ => hpt x), cfc_polynomial _ boostC hsa]
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- The horizon screen is the zero-boost eigenspace of the modular Hamiltonian: its surprisal
is the baseline `log Z_β`, `K_mod P₀ = (log Z_β) P₀`. -/
theorem modularHamiltonian_mul_P0C (β : ℝ) :
    modularHamiltonian β * P0C = Real.log (boostZ β) • P0C := by
  rw [modularHamiltonian_eq, add_mul, smul_mul_assoc, smul_mul_assoc, boostC_mul_P0C.1,
    one_mul, smul_zero, zero_add]

/-- Null sectors: `K_mod P₁ = (β + log Z_β) P₁` and `K_mod P₂ = (−β + log Z_β) P₂`. -/
theorem modularHamiltonian_mul_P1C_P2C (β : ℝ) :
    modularHamiltonian β * P1C = (β + Real.log (boostZ β)) • P1C ∧
      modularHamiltonian β * P2C = (-β + Real.log (boostZ β)) • P2C := by
  obtain ⟨_, h1, h2⟩ := projC_idempotent
  obtain ⟨h12, h21, _, _, _, _⟩ := projC_orthogonal
  rw [modularHamiltonian_eq, boostC_eq]
  constructor
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, h1, h21, sub_zero, one_mul, add_smul]
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, h12, h2, zero_sub, one_mul, smul_neg,
      add_smul, neg_smul]

theorem spectrum_boostRho_pos (β : ℝ) {x : ℝ} (hx : x ∈ spectrum ℝ (boostRho β)) : 0 < x := by
  have hsa : IsSelfAdjoint boostC := boostC_isHermitian
  have hg : ContinuousOn (fun x : ℝ => (boostZ β)⁻¹ * expWeight β x) (spectrum ℝ boostC) := by
    unfold expWeight
    fun_prop
  rw [boostRho_eq_cfc, cfc_map_spectrum _ boostC hsa hg] at hx
  obtain ⟨y, _, rfl⟩ := hx
  unfold expWeight
  have hZ := boostZ_pos β
  positivity

/-- `ρ_β = exp(−K_mod)`: the state is the inverse-temperature-one Gibbs state of its own
modular Hamiltonian. -/
theorem gibbsDensity_modularHamiltonian (β : ℝ) :
    gibbsDensity (modularHamiltonian β) (modularHamiltonian_isHermitian β) 1 = boostRho β := by
  have hρ : IsSelfAdjoint (boostRho β) := by
    rw [boostRho_eq_cfc]
    exact cfc_predicate _ _
  have hlog : ContinuousOn (fun x : ℝ => -Real.log x) (spectrum ℝ (boostRho β)) := by
    apply ContinuousOn.neg
    apply Real.continuousOn_log.mono
    intro x hx
    exact Set.mem_compl_singleton_iff.mpr (spectrum_boostRho_pos β hx).ne'
  have hexp : ContinuousOn (expWeight 1)
      ((fun x : ℝ => -Real.log x) '' spectrum ℝ (boostRho β)) := by
    unfold expWeight
    fun_prop
  rw [gibbsDensity, ← (modularHamiltonian_isHermitian β).cfc_eq, modularHamiltonian,
    ← cfc_comp _ _ (boostRho β) hρ hexp hlog]
  have heq : (spectrum ℝ (boostRho β)).EqOn (expWeight 1 ∘ fun x : ℝ => -Real.log x) id := by
    intro x hx
    simp only [Function.comp_apply, expWeight, id, neg_mul, one_mul, neg_neg]
    exact Real.exp_log (spectrum_boostRho_pos β hx)
  rw [cfc_congr heq, cfc_id ℝ (boostRho β) hρ]

theorem boostState_one (β : ℝ) : boostState β 1 = 1 :=
  gibbsFunctional_one boostC boostC_isHermitian β

/-- **Modular KMS normalization:** the Gibbs functional of the modular Hamiltonian at
inverse temperature `1` is exactly the boost state at inverse temperature `β`. -/
theorem modularGibbs_eq_boostState (β : ℝ) :
    gibbsFunctional (modularHamiltonian β) (modularHamiltonian_isHermitian β) 1 =
      boostState β := by
  refine LinearMap.ext fun A => ?_
  have hT := gibbsPartition_ne_zero boostC boostC_isHermitian β
  have hZ : (boostZ β : ℂ) ≠ 0 := by exact_mod_cast (boostZ_pos β).ne'
  rw [gibbsFunctional_apply, gibbsDensity_modularHamiltonian, boostState, gibbsFunctional_apply,
    boostRho, Matrix.trace_smul, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
    Complex.real_smul]
  push_cast
  field_simp

/-- **Von Neumann entropy as modular energy:** `S(ρ_β) = ω_β(K_mod) = β ω_β(K₃) + log Z_β`,
with `ω_β(K₃) = (e^{−β} − e^{β}) / Z_β`. -/
theorem boostState_modularHamiltonian (β : ℝ) :
    boostState β (modularHamiltonian β) =
      ((β * ((Real.exp (-β) - Real.exp β) / boostZ β) + Real.log (boostZ β) : ℝ) : ℂ) := by
  rw [modularHamiltonian_eq, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    boostC_eq, map_sub, boostState_P1C, boostState_P2C, boostState_one]
  simp only [Complex.real_smul, boostZ]
  push_cast
  ring

end InfoGeometry.Canonical.HorizonBoostGibbsKMS
