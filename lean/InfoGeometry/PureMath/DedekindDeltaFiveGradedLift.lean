/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.OperatorQuasiModularDerivations
import InfoGeometry.PureMath.TripotentCliffordKrein
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge

/-!
# Dedekind Discriminant `Δ`, `E₂ = D ln Δ`, and 5-Graded `θ`/Spinor Lift

Pure-mathematics formalization of:
1. **Analytic Dedekind Discriminant & `E₂ = D ln Δ` on `ℍ`**:
   - Reuses Mathlib's `ModularForm.discriminant`, `discriminant_eq_q_prod`,
     `normalizedDerivOfComplex_discriminant`, and `AnalyticRamanujanPolynomialBridge`.
   - Proves `delta_q_product`, `delta_log_deriv_eq_e2`
     (`logDeriv (ModularForm.discriminant ∘ ofComplex) z = 2 * π * I * E2 z`),
     `delta_normalized_deriv_eq_e2_mul`, and local `HasDerivAt` / `Complex.exp`
     logarithmic-derivative laws on `ℍ`.
2. **Formal Power-Series `Δ_formal` & Logarithmic Derivative in `ℚ⟦X⟧`**:
   - Defines partial Euler products `deltaUnitPartial N := ∏ n ∈ Icc 1 N, (1 - X ^ n) ^ 24`,
     `deltaPartial N := X * deltaUnitPartial N`, and Euler derivation
     `eulerDeriv := X • PowerSeries.derivative`.
   - Proves the multiplicative logarithmic-derivative identity for `deltaPartial N`,
     the `PowerSeries.logOf (deltaUnitPartial N)` identity, and the truncated
     `q`-expansion congruence mod `X ^ (N + 1)` to `1 - 24 ∑ σ₁(k) X^k`.
3. **Half-Integer Weight `θ`/Spinor Lift & 5-Graded `osp(1|2)` Algebra `{-2, -1, 0, +1, +2}`**:
   - Bridges Mathlib's `jacobiTheta_S_smul` and `jacobiTheta_T_sq_smul` to a
     `ℤ`-indexed half-integer weight grading (`m ↦ m / 2`).
   - Realizes the 5-graded super/Lie extension of `sl₂` `{-2, 0, +2}` to
     `{-2, -1, 0, +1, +2}` in `Matrix (Fin 3) (Fin 3) ℚ` and as `grade5 : ℤ → Submodule ℚ M`,
     bridged to `TripotentFrame` and `ParabolicBoundaryDrazinLog`, with all exact
     bracket/anticommutator identities including `[E_{+2}, G_{-1}] = -G_{+1}` and
     `[E_{-2}, G_{+1}] = -G_{-1}`.
4. **Trap T16 Non-Commutativity Witnesses**:
   - Explicit non-commuting pairs in `Matrix (Fin 3) (Fin 3) ℚ` and `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

noncomputable section

open Complex Real
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm ArithmeticFunction.sigma Topology

namespace InfoGeometry.PureMath.DedekindDeltaFiveGradedLift

-- ============================================================================
-- Section 1: Analytic Dedekind Δ and E₂ = D ln Δ on ℍ
-- ============================================================================

section AnalyticDedekindDelta

/-- Infinite `q`-product expansion `Δ(z) = q * ∏' n, (1 - q^(n+1))^24` on `ℍ`. -/
theorem delta_q_product (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z *
        ∏' n : ℕ, (1 - Function.Periodic.qParam 1 z ^ (n + 1)) ^ 24 := by
  simpa [ModularForm.eta_q] using ModularForm.discriminant_eq_q_prod z

/-- Holomorphic normalized derivative `D Δ = E₂ * Δ` on `ℍ`. -/
theorem delta_normalized_deriv_eq_e2_mul :
    Derivative.normalizedDerivOfComplex ModularForm.discriminant =
      EisensteinSeries.E2 * ModularForm.discriminant :=
  ModularForm.normalizedDerivOfComplex_discriminant

/-- Weight-12 Serre derivative annihilates `Δ` on `ℍ`. -/
theorem delta_serre_deriv_eq_zero :
    Derivative.serreDerivative 12 ModularForm.discriminant = 0 :=
  ModularForm.serreDerivative_discriminant

/-- `Δ` is complex-differentiable as a function on `ℍ`. -/
theorem delta_mdifferentiable : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'

/-- Pointwise `HasDerivAt` formula for `Δ ∘ ofComplex` on `ℍ`. -/
theorem delta_has_deriv_at (z : ℍ) :
    HasDerivAt (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex)
      (2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z) (z : ℂ) := by
  have hDiff : DifferentiableAt ℂ (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (delta_mdifferentiable z)
  have hD := congrFun delta_normalized_deriv_eq_e2_mul z
  simp only [Derivative.normalizedDerivOfComplex, Pi.mul_apply] at hD
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hDeriv : deriv (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z := by
    calc
      deriv (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ)
          = (2 * π * I) * ((2 * π * I)⁻¹ *
              deriv (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul]
      _ = (2 * π * I) * (EisensteinSeries.E2 z * ModularForm.discriminant z) := by rw [hD]
      _ = 2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z := by ring
  simpa [hDeriv] using hDiff.hasDerivAt

/-- Logarithmic derivative of `Δ` on `ℍ` equals `2πi E₂`. -/
theorem delta_log_deriv_eq_e2 (z : ℍ) :
    logDeriv (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      2 * π * I * EisensteinSeries.E2 z := by
  rw [logDeriv_apply]
  have hDeriv : deriv (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z :=
    (delta_has_deriv_at z).deriv
  rw [hDeriv, Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  exact mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero z)

/-- Local `Complex.exp` logarithmic-derivative law for `Δ`: any local logarithm `g`
satisfying `exp (g w) = Δ w` near `z` has derivative `2πi E₂(z)` at `z`. -/
theorem delta_exp_log_deriv_law (z : ℍ) {g : ℂ → ℂ} {g' : ℂ}
    (hg : HasDerivAt g g' (z : ℂ))
    (hexp : (fun w => Complex.exp (g w)) =ᶠ[𝓝 (z : ℂ)]
      (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex)) :
    g' = 2 * π * I * EisensteinSeries.E2 z := by
  have hExpDeriv : HasDerivAt (fun w => Complex.exp (g w))
      (Complex.exp (g (z : ℂ)) * g') (z : ℂ) := hg.cexp
  have hCon : HasDerivAt (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex)
      (Complex.exp (g (z : ℂ)) * g') (z : ℂ) :=
    hExpDeriv.congr_of_eventuallyEq hexp.symm
  have hEq := (delta_has_deriv_at z).unique hCon
  have hexpVal : Complex.exp (g (z : ℂ)) = ModularForm.discriminant z := by
    simpa [UpperHalfPlane.ofComplex_apply] using hexp.eq_of_nhds
  rw [hexpVal] at hEq
  have hNe := ModularForm.discriminant_ne_zero z
  have hEq' : (2 * π * I * EisensteinSeries.E2 z) * ModularForm.discriminant z =
      g' * ModularForm.discriminant z := by
    simpa [mul_comm, mul_assoc] using hEq
  exact (mul_right_cancel₀ hNe hEq').symm

/-- On the slit-plane locus `Δ(z) ∈ Complex.slitPlane`, the principal complex logarithm
`w ↦ Complex.log (Δ (ofComplex w))` has derivative `2πi E₂(z)` and satisfies `exp (log Δ) = Δ`. -/
theorem delta_slit_plane_log_has_deriv_at (z : ℍ)
    (hSlit : ModularForm.discriminant z ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log ((ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) w))
      (2 * π * I * EisensteinSeries.E2 z) (z : ℂ) ∧
      Complex.exp (Complex.log (ModularForm.discriminant z)) = ModularForm.discriminant z := by
  have hSlit' :
      (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ) ∈ Complex.slitPlane := by
    simpa [UpperHalfPlane.ofComplex_apply] using hSlit
  have hLog : HasDerivAt
      (fun w => Complex.log ((ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) w))
      (((ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ))⁻¹ *
        (2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z)) (z : ℂ) :=
    (Complex.hasDerivAt_log hSlit').comp (z : ℂ) (delta_has_deriv_at z)
  have hVal : ((ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) (z : ℂ))⁻¹ *
      (2 * π * I * EisensteinSeries.E2 z * ModularForm.discriminant z) =
      2 * π * I * EisensteinSeries.E2 z := by
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    have hNe := ModularForm.discriminant_ne_zero z
    field_simp [hNe]
  rw [hVal] at hLog
  exact ⟨hLog, Complex.exp_log (ModularForm.discriminant_ne_zero z)⟩

/-- Bridge to `AnalyticRamanujanPolynomialBridge`: the weight-12 polynomial Serre expression
for `e4^3 - e6^2` matches `Derivative.serreDerivative 12` on `ℍ` via `evaluate_serreDeriv`. -/
theorem delta_polynomial_eisenstein_serre_bridge :
    InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.evaluateAtEisenstein
        (InfoGeometry.PureMath.OperatorQuasiModularDerivations.serreDeriv 12
          (InfoGeometry.PureMath.OperatorQuasiModularDerivations.e4 ^ 3 -
            InfoGeometry.PureMath.OperatorQuasiModularDerivations.e6 ^ 2)) =
      Derivative.serreDerivative 12
        (InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.evaluateAtEisenstein
          (InfoGeometry.PureMath.OperatorQuasiModularDerivations.e4 ^ 3 -
            InfoGeometry.PureMath.OperatorQuasiModularDerivations.e6 ^ 2)) :=
  InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.evaluate_serreDeriv 12 _

end AnalyticDedekindDelta

-- ============================================================================
-- Section 2: Formal Power-Series Δ_formal & Logarithmic Derivative in ℚ⟦X⟧
-- ============================================================================

section FormalPowerSeriesDelta

open PowerSeries

/-- Euler derivation `θ_X = X • (d/dX)` on `ℚ⟦X⟧` as a `ℚ`-derivation. -/
noncomputable def eulerDeriv : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ :=
  (PowerSeries.X : ℚ⟦X⟧) • PowerSeries.derivative

@[simp]
theorem euler_deriv_apply (f : ℚ⟦X⟧) :
    eulerDeriv f = PowerSeries.X * PowerSeries.derivative f :=
  rfl

@[simp]
theorem euler_deriv_x : eulerDeriv (PowerSeries.X : ℚ⟦X⟧) = PowerSeries.X := by
  simp [eulerDeriv]

theorem euler_deriv_x_pow (n : ℕ) :
    eulerDeriv (PowerSeries.X ^ n : ℚ⟦X⟧) = (n : ℚ) • PowerSeries.X ^ n := by
  cases n with
  | zero =>
    simp [eulerDeriv]
  | succ m =>
    rw [euler_deriv_apply, PowerSeries.derivative_X_pow_succ]
    have hC : (PowerSeries.C (m + 1 : ℚ) : ℚ⟦X⟧) = ((m + 1 : ℕ) : ℚ) • (1 : ℚ⟦X⟧) := by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
      simp [Nat.cast_add, Nat.cast_one]
    rw [hC, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, ← pow_succ']

/-- Unit Euler product factor `∏_{n=1}^N (1 - X^n)^{24}` in `ℚ⟦X⟧`. -/
noncomputable def deltaUnitPartial (N : ℕ) : ℚ⟦X⟧ :=
  ∏ n ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ n) ^ 24

/-- Formal truncated Dedekind discriminant `Δ_N(X) = X * ∏_{n=1}^N (1 - X^n)^{24}` in `ℚ⟦X⟧`. -/
noncomputable def deltaPartial (N : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.X * deltaUnitPartial N

theorem constant_coeff_one_sub_x_pow {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ n : ℚ⟦X⟧) = 1 := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hne]

theorem is_unit_one_sub_x_pow {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (1 - PowerSeries.X ^ n : ℚ⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constant_coeff_one_sub_x_pow hn]; exact isUnit_one)

theorem constant_coeff_delta_unit_partial (N : ℕ) :
    PowerSeries.constantCoeff (deltaUnitPartial N) = 1 := by
  unfold deltaUnitPartial
  rw [map_prod]
  refine Finset.prod_eq_one fun n hn => ?_
  rw [map_pow, constant_coeff_one_sub_x_pow (Finset.mem_Icc.mp hn).1, one_pow]

theorem is_unit_delta_unit_partial (N : ℕ) : IsUnit (deltaUnitPartial N) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [constant_coeff_delta_unit_partial N]; exact isUnit_one)

theorem constant_coeff_delta_partial (N : ℕ) :
    PowerSeries.constantCoeff (deltaPartial N) = 0 := by
  simp [deltaPartial]

theorem not_is_unit_delta_partial (N : ℕ) : ¬ IsUnit (deltaPartial N) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constant_coeff_delta_partial]
  exact not_isUnit_zero

/-- Explicit series inverse of `1 - X^n` for `n ≥ 1` in `ℚ⟦X⟧`. -/
private noncomputable def geomDivSeries (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k : ℕ => if n ∣ k then (1 : ℚ) else 0

private theorem one_sub_X_pow_mul_geom_div_series {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ n : ℚ⟦X⟧) * geomDivSeries n = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  by_cases hk0 : k = 0
  · subst hk0
    have hX : PowerSeries.coeff 0 (PowerSeries.X ^ n * geomDivSeries n) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [Nat.not_le_of_gt hn]
    rw [hX]
    simp [geomDivSeries]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hkn : n ≤ k
    · have hdvd : n ∣ k ↔ n ∣ (k - n) := ⟨fun h => Nat.dvd_sub h (dvd_refl n),
        fun h => by
          have := dvd_add h (dvd_refl n)
          rwa [Nat.sub_add_cancel hkn] at this⟩
      simp only [geomDivSeries, PowerSeries.coeff_mk, hkn, ↓reduceIte, hk0]
      split_ifs with h1 h2 h2
      · ring
      · exact False.elim (h2 (hdvd.mp h1))
      · exact False.elim (h1 (hdvd.mpr h2))
      · ring
    · have hndvd : ¬ n ∣ k := fun h => hkn (Nat.le_of_dvd hkpos h)
      simp [geomDivSeries, hkn, hndvd, hk0]

theorem inv_one_sub_x_pow_eq_geom {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ n : ℚ⟦X⟧)⁻¹ = geomDivSeries n := by
  refine (PowerSeries.inv_eq_iff_mul_eq_one ?_).mpr ?_
  · rw [constant_coeff_one_sub_x_pow hn]; exact one_ne_zero
  · rw [mul_comm]; exact one_sub_X_pow_mul_geom_div_series hn

theorem one_sub_x_pow_mul_inv {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ n : ℚ⟦X⟧) * (1 - PowerSeries.X ^ n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constant_coeff_one_sub_x_pow hn]; exact one_ne_zero)

private theorem euler_deriv_finset_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, eulerDeriv (f i) = f i * g i) :
    eulerDeriv (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ihs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hfa, ihs]
    simp only [smul_eq_mul]
    ring

private theorem euler_deriv_one_sub_X_pow_24 {n : ℕ} (hn : 1 ≤ n) :
    eulerDeriv ((1 - PowerSeries.X ^ n : ℚ⟦X⟧) ^ 24) =
      (1 - PowerSeries.X ^ n) ^ 24 *
        (-((24 : ℚ) • ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹))) := by
  have h1 : eulerDeriv (1 - PowerSeries.X ^ n : ℚ⟦X⟧) = -((n : ℚ) • PowerSeries.X ^ n) := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, euler_deriv_x_pow]
  rw [Derivation.leibniz_pow, h1]
  have hinv := one_sub_x_pow_mul_inv hn
  have hns : ((24 : ℕ) • ((1 - PowerSeries.X ^ n : ℚ⟦X⟧) ^ (24 - 1) •
      -((n : ℚ) • PowerSeries.X ^ n))) =
      (24 : ℚ⟦X⟧) * ((1 - PowerSeries.X ^ n) ^ 23 * -((n : ℚ) • PowerSeries.X ^ n)) := by
    rw [nsmul_eq_mul, smul_eq_mul]
    norm_num
  rw [hns]
  calc
    (24 : ℚ⟦X⟧) * ((1 - PowerSeries.X ^ n) ^ 23 * -((n : ℚ) • PowerSeries.X ^ n))
        = (1 - PowerSeries.X ^ n) ^ 23 *
            ((1 - PowerSeries.X ^ n) * (1 - PowerSeries.X ^ n)⁻¹) *
            ((24 : ℚ⟦X⟧) * -((n : ℚ) • PowerSeries.X ^ n)) := by
          rw [hinv, mul_one]; ring
    _ = (1 - PowerSeries.X ^ n) ^ 24 *
          (-((24 : ℚ) • ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹))) := by
          simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, map_ofNat]
          ring

/-- Euler logarithmic derivative of the unit product factor `deltaUnitPartial N`. -/
theorem euler_deriv_delta_unit_partial (N : ℕ) :
    eulerDeriv (deltaUnitPartial N) =
      deltaUnitPartial N *
        (-(24 : ℚ) • ∑ n ∈ Finset.Icc 1 N,
          (n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹) := by
  unfold deltaUnitPartial
  have hprod := euler_deriv_finset_prod (Finset.Icc 1 N)
    (fun n => (1 - PowerSeries.X ^ n : ℚ⟦X⟧) ^ 24)
    (fun n => -((24 : ℚ) • ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹)))
    (fun n hn => euler_deriv_one_sub_X_pow_24 (Finset.mem_Icc.mp hn).1)
  rw [hprod]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum]
  simp

/-- Multiplicative logarithmic-derivative identity for the non-unit `deltaPartial N`. -/
theorem euler_deriv_delta_partial (N : ℕ) :
    eulerDeriv (deltaPartial N) =
      deltaPartial N *
        (1 - (24 : ℚ) • ∑ n ∈ Finset.Icc 1 N,
          (n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹) := by
  unfold deltaPartial
  rw [Derivation.leibniz, euler_deriv_x, euler_deriv_delta_unit_partial]
  simp only [smul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply, map_neg, map_ofNat]
  ring

/-- Derivative of `PowerSeries.logOf f` for any series `f` with `constantCoeff f = 1`. -/
theorem derivative_log_of_eq {f : ℚ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f) = f⁻¹ * PowerSeries.derivative f := by
  have hSubst : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hSubst]
  have hlog := congrArg (PowerSeries.subst (f - 1))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℚ))
  rw [← PowerSeries.coe_substAlgHom hSubst, map_mul, map_one, map_add, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel, PowerSeries.coe_substAlgHom hSubst] at hlog
  have hDerivSub : PowerSeries.derivative (f - 1) = PowerSeries.derivative f := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero]
  have hInv : (PowerSeries.derivative (PowerSeries.log ℚ)).subst (f - 1) = f⁻¹ := by
    exact ((PowerSeries.inv_eq_iff_mul_eq_one (by rw [hf]; exact one_ne_zero)).mpr hlog).symm
  rw [hInv, hDerivSub]

/-- Euler derivative of `PowerSeries.logOf (deltaUnitPartial N)` equals the partial Lambert sum. -/
theorem euler_deriv_log_of_delta_unit_partial (N : ℕ) :
    eulerDeriv (PowerSeries.logOf (deltaUnitPartial N)) =
      -(24 : ℚ) • ∑ n ∈ Finset.Icc 1 N,
        (n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹ := by
  have hc := constant_coeff_delta_unit_partial N
  rw [euler_deriv_apply, derivative_log_of_eq hc]
  have hmul :
      PowerSeries.X *
          ((deltaUnitPartial N)⁻¹ * PowerSeries.derivative (deltaUnitPartial N)) =
        (deltaUnitPartial N)⁻¹ * eulerDeriv (deltaUnitPartial N) := by
    rw [euler_deriv_apply]; ring
  rw [hmul, euler_deriv_delta_unit_partial, ← mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero), one_mul]

/-- Formal Lambert-series coefficient extraction for `(n : ℚ) • X^n * (1 - X^n)⁻¹`. -/
theorem coeff_lambert_term {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    PowerSeries.coeff k
        ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n : ℚ⟦X⟧)⁻¹) =
      if n ∣ k then (n : ℚ) else 0 := by
  rw [inv_one_sub_x_pow_eq_geom hn, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
    PowerSeries.coeff_X_pow_mul']
  by_cases hkn : n ≤ k
  · have hdvd : n ∣ k ↔ n ∣ (k - n) := ⟨fun h => Nat.dvd_sub h (dvd_refl n),
      fun h => by
        have := dvd_add h (dvd_refl n)
        rwa [Nat.sub_add_cancel hkn] at this⟩
    simp only [geomDivSeries, PowerSeries.coeff_mk, hkn, ↓reduceIte]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 (hdvd.mpr h1))
    · exact False.elim (h1 (hdvd.mp h2))
    · ring
  · have hndvd : ¬ n ∣ k := fun h => hkn (Nat.le_of_dvd hk h)
    simp [hkn, hndvd]

/-- Formal `q`-series `E₂` truncation up to degree `N`:
    `1 - 24 ∑_{k=1}^N σ₁(k) X^k`. -/
noncomputable def formalE2Trunc (N : ℕ) : ℚ⟦X⟧ :=
  1 - (24 : ℚ) • ∑ k ∈ Finset.Icc 1 N, ((σ 1 k : ℚ) • PowerSeries.X ^ k)

/-- Truncated `q`-expansion congruence mod `X^(N+1)` between the logarithmic derivative of
`deltaPartial N` and `formalE2Trunc N`. -/
theorem formal_e2_trunc_congr (N : ℕ) :
    PowerSeries.trunc (N + 1)
        (1 - (24 : ℚ) • ∑ n ∈ Finset.Icc 1 N,
          (n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹) =
      PowerSeries.trunc (N + 1) (formalE2Trunc N) := by
  ext k
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [formalE2Trunc, map_sub, map_sub, map_smul, map_smul, map_sum, map_sum]
    by_cases hk0 : k = 0
    · subst hk0
      have hL : ∑ n ∈ Finset.Icc 1 N,
          PowerSeries.coeff 0
            ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n : ℚ⟦X⟧)⁻¹) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
        simp [Nat.not_le_of_gt hn1]
      have hR : ∑ m ∈ Finset.Icc 1 N,
          PowerSeries.coeff 0 ((σ 1 m : ℚ) • (PowerSeries.X : ℚ⟦X⟧) ^ m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm0 : m ≠ 0 := by omega
        rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
        simp [Ne.symm hm0]
      rw [hL, hR]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
      have hL : ∑ n ∈ Finset.Icc 1 N,
          PowerSeries.coeff k
            ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n : ℚ⟦X⟧)⁻¹) =
          (σ 1 k : ℚ) := by
        have hcongr : ∑ n ∈ Finset.Icc 1 N,
            PowerSeries.coeff k
              ((n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n : ℚ⟦X⟧)⁻¹) =
            ∑ n ∈ Finset.Icc 1 N, if n ∣ k then (n : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          exact coeff_lambert_term (Finset.mem_Icc.mp hn).1 hk1
        rw [hcongr, ← Finset.sum_filter, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdk⟩
          exact ⟨hdk, hk0⟩
        · rintro ⟨hdk, _⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk1
          have hdle : d ≤ k := Nat.le_of_dvd hk1 hdk
          exact ⟨⟨hdpos, hdle.trans hkN⟩, hdk⟩
      have hR : ∑ m ∈ Finset.Icc 1 N,
          PowerSeries.coeff k ((σ 1 m : ℚ) • (PowerSeries.X : ℚ⟦X⟧) ^ m) = (σ 1 k : ℚ) := by
        have hsub : ∀ m ∈ Finset.Icc 1 N,
            PowerSeries.coeff k ((σ 1 m : ℚ) • (PowerSeries.X : ℚ⟦X⟧) ^ m) =
              if k = m then (σ 1 m : ℚ) else 0 := by
          intro m _
          rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq]
        simp [Finset.mem_Icc, hk1, hkN]
      rw [hL, hR]
  · rfl

/-- Divisibility form of the truncated congruence: `X^(N+1)` divides the difference between
the partial Lambert series and `formalE2Trunc N` in `ℚ⟦X⟧`. -/
theorem x_pow_dvd_formal_e2_diff (N : ℕ) :
    (PowerSeries.X : ℚ⟦X⟧) ^ (N + 1) ∣
      (1 - (24 : ℚ) • ∑ n ∈ Finset.Icc 1 N,
        (n : ℚ) • PowerSeries.X ^ n * (1 - PowerSeries.X ^ n)⁻¹) - formalE2Trunc N := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  have htrunc := congrArg (fun p : Polynomial ℚ => p.coeff d) (formal_e2_trunc_congr N)
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hd, ite_eq_left hd] at htrunc
  rw [map_sub, htrunc, sub_self]

end FormalPowerSeriesDelta

-- ============================================================================
-- Section 3: Half-Integer Weight θ/Spinor Lift & 5-Graded osp(1|2) Algebra
-- ============================================================================

section ThetaAndFiveGradedLift

/-- `ℤ`-indexed half-integer weight map `m ↦ m / 2 : ℚ`. -/
def halfIntWeight (m : ℤ) : ℚ := (m : ℚ) / 2

theorem half_int_weight_add (m n : ℤ) :
    halfIntWeight (m + n) = halfIntWeight m + halfIntWeight n := by
  simp [halfIntWeight]
  ring

theorem half_int_weight_one : halfIntWeight 1 = (1 / 2 : ℚ) := by
  simp [halfIntWeight]

theorem half_int_weight_two : halfIntWeight 2 = 1 := by
  norm_num [halfIntWeight]

/-- Half-integer weight-`1/2` `S`-transformation of `jacobiTheta`. -/
theorem theta_s_transform (τ : ℍ) :
    jacobiTheta ↑(ModularGroup.S • τ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta τ :=
  jacobiTheta_S_smul τ

/-- `T²`-periodicity `θ(τ + 2) = θ(τ)` of `jacobiTheta`. -/
theorem theta_t_sq_transform (τ : ℍ) :
    jacobiTheta ↑(ModularGroup.T ^ 2 • τ) = jacobiTheta τ :=
  jacobiTheta_T_sq_smul τ

/-- `jacobiTheta` is complex-differentiable on `ℍ`. -/
theorem theta_mdifferentiable : MDiff (fun τ : ℍ => jacobiTheta (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (fun z hz => (differentiableAt_jacobiTheta hz).differentiableWithinAt) fun z hz => ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma cpow_half_pow_eight {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ (8 : ℕ) = w ^ (4 : ℕ) := by
  have hSq : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
    rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log w * (1 / 2 : ℂ)) = Complex.log w := by
      push_cast; ring
    rw [hmul, Complex.exp_log hw]
  calc
    (w ^ (1 / 2 : ℂ)) ^ (8 : ℕ) = ((w ^ (1 / 2 : ℂ)) ^ (2 : ℕ)) ^ (4 : ℕ) := by
      rw [← pow_mul]
    _ = w ^ (4 : ℕ) := by rw [hSq]

/-- Lifting `θ` to the even bosonic grade: `θ^8` transforms under `S` with integer weight `4`
(no square-root branch factor). -/
theorem theta_pow_eight_s_transform (τ : ℍ) :
    jacobiTheta ↑(ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * jacobiTheta τ ^ 8 := by
  rw [theta_s_transform, mul_pow]
  have hNe : (-I * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (UpperHalfPlane.ne_zero τ)
  rw [cpow_half_pow_eight hNe]
  have hI4 : (-I) ^ 4 = (1 : ℂ) := by
    calc
      (-I) ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [I_sq]
      _ = 1 := by ring
  rw [mul_pow, hI4, one_mul]

/-- Half-integer weight grading induced by a linear operator `W` on `M` via `W x = (m / 2) • x`. -/
def halfIntGrade {M : Type*} [AddCommGroup M] [Module ℚ M]
    (W : Module.End ℚ M) (m : ℤ) : Submodule ℚ M :=
  Module.End.eigenspace W (halfIntWeight m)

/-- General associative `ℤ/2`-graded super-bracket `[A, B]_s = A B - (-1)^{pq} B A`. -/
def superBracket {R : Type*} [Ring R] (p q : ℕ) (A B : R) : R :=
  A * B - (-1 : ℤ) ^ (p * q) • (B * A)

theorem super_bracket_even_left {R : Type*} [Ring R] (q : ℕ) (A B : R) :
    superBracket 0 q A B = A * B - B * A := by
  simp [superBracket]

theorem super_bracket_odd_odd {R : Type*} [Ring R] (A B : R) :
    superBracket 1 1 A B = A * B + B * A := by
  simp [superBracket, sub_neg_eq_add]

private lemma neg_one_pow_add_two_mul (a b : ℕ) :
    (-1 : ℤ) ^ (a + 2 * b) = (-1 : ℤ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma super_jacobi_term {R : Type*} [Ring R] (a b c : ℕ) (X Y Z : R) :
    (-1 : ℤ) ^ (a * c) • superBracket a (b + c) X (superBracket b c Y Z) =
      (-1 : ℤ) ^ (a * c) • (X * Y * Z) - (-1 : ℤ) ^ (a * c + b * c) • (X * Z * Y) -
        (-1 : ℤ) ^ (a * b) • (Y * Z * X) + (-1 : ℤ) ^ (a * b + b * c) • (Z * Y * X) := by
  have h1 : ∀ u v : ℕ, (-1 : ℤ) ^ u * (-1 : ℤ) ^ v = (-1 : ℤ) ^ (u + v) := fun u v => by
    rw [← pow_add]
  have hac : (-1 : ℤ) ^ (a * c + a * (b + c)) = (-1 : ℤ) ^ (a * b) := by
    rw [show a * c + a * (b + c) = a * b + 2 * (a * c) by ring]
    exact neg_one_pow_add_two_mul _ _
  have hac2 : (-1 : ℤ) ^ (a * c + (a * (b + c) + b * c)) = (-1 : ℤ) ^ (a * b + b * c) := by
    rw [show a * c + (a * (b + c) + b * c) = (a * b + b * c) + 2 * (a * c) by ring]
    exact neg_one_pow_add_two_mul _ _
  simp only [superBracket, mul_sub, sub_mul, zsmul_sub, mul_smul_comm, smul_mul_assoc,
    smul_smul, h1, hac, hac2]
  simp only [mul_assoc]
  abel

/-- Exact super-Jacobi identity for `superBracket` in any associative ring `R`. -/
theorem super_jacobi_identity {R : Type*} [Ring R] (p q r : ℕ) (A B C : R) :
    (-1 : ℤ) ^ (p * r) • superBracket p (q + r) A (superBracket q r B C) +
      (-1 : ℤ) ^ (q * p) • superBracket q (r + p) B (superBracket r p C A) +
      (-1 : ℤ) ^ (r * q) • superBracket r (p + q) C (superBracket p q A B) = 0 := by
  rw [super_jacobi_term p q r A B C, super_jacobi_term q r p B C A,
    super_jacobi_term r p q C A B]
  rw [Nat.mul_comm r p, Nat.mul_comm q p, Nat.mul_comm r q,
    Nat.add_comm (q * r) (p * r), Nat.add_comm (q * r) (p * q), Nat.add_comm (p * r) (p * q)]
  abel

/-- Elementary `3 × 3` matrix unit `E_{ij}` over `ℚ`. -/
def matUnit3 (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.single i j 1

/-- Grade-`0` Cartan element `H = diag(1, 0, -1)`. -/
def ospH : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![1, 0, -1]

/-- Grade-`+2` bosonic raising generator `E_{+2} = E_{02}`. -/
def ospEp2 : Matrix (Fin 3) (Fin 3) ℚ :=
  matUnit3 0 2

/-- Grade-`-2` bosonic lowering generator `E_{-2} = E_{20}`. -/
def ospEm2 : Matrix (Fin 3) (Fin 3) ℚ :=
  matUnit3 2 0

/-- Grade-`+1` odd/spinor raising generator `G_{+1} = E_{01} + E_{12}`. -/
def ospGp1 : Matrix (Fin 3) (Fin 3) ℚ :=
  matUnit3 0 1 + matUnit3 1 2

/-- Grade-`-1` odd/spinor lowering generator `G_{-1} = E_{10} - E_{21}`. -/
def ospGm1 : Matrix (Fin 3) (Fin 3) ℚ :=
  matUnit3 1 0 - matUnit3 2 1

/-- Matrix commutator `[A, B] = A B - B A` on `Matrix (Fin 3) (Fin 3) ℚ`. -/
def matComm3 (A B : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  A * B - B * A

/-- Matrix anticommutator `{A, B} = A B + B A` on `Matrix (Fin 3) (Fin 3) ℚ`. -/
def matAntiComm3 (A B : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  A * B + B * A

theorem osp_comm_h_ep2 : matComm3 ospH ospEp2 = (2 : ℚ) • ospEp2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospH, ospEp2, matUnit3, Matrix.mul_apply, Matrix.single]
  norm_num

theorem osp_comm_h_em2 : matComm3 ospH ospEm2 = (-2 : ℚ) • ospEm2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospH, ospEm2, matUnit3, Matrix.mul_apply, Matrix.single]
  norm_num

theorem osp_comm_ep2_em2 : matComm3 ospEp2 ospEm2 = ospH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospH, ospEp2, ospEm2, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_h_gp1 : matComm3 ospH ospGp1 = ospGp1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospH, ospGp1, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_h_gm1 : matComm3 ospH ospGm1 = -ospGm1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospH, ospGm1, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_anticomm_gp1_gp1 : matAntiComm3 ospGp1 ospGp1 = (2 : ℚ) • ospEp2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matAntiComm3, ospGp1, ospEp2, matUnit3, Matrix.mul_apply, Matrix.single]
  norm_num

theorem osp_anticomm_gm1_gm1 : matAntiComm3 ospGm1 ospGm1 = (-2 : ℚ) • ospEm2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matAntiComm3, ospGm1, ospEm2, matUnit3, Matrix.mul_apply, Matrix.single]
  norm_num

theorem osp_anticomm_gp1_gm1 : matAntiComm3 ospGp1 ospGm1 = ospH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matAntiComm3, ospGp1, ospGm1, ospH, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_ep2_gm1 : matComm3 ospEp2 ospGm1 = -ospGp1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospEp2, ospGm1, ospGp1, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_em2_gp1 : matComm3 ospEm2 ospGp1 = -ospGm1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospEm2, ospGp1, ospGm1, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_ep2_gp1 : matComm3 ospEp2 ospGp1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospEp2, ospGp1, matUnit3, Matrix.mul_apply, Matrix.single]

theorem osp_comm_em2_gm1 : matComm3 ospEm2 ospGm1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm3, ospEm2, ospGm1, matUnit3, Matrix.mul_apply, Matrix.single]

/-- Combined 12-relation `osp(1|2)` super-Lie algebra theorem in `Matrix (Fin 3) (Fin 3) ℚ`. -/
theorem osp12_five_graded_relations :
    matComm3 ospH ospEp2 = (2 : ℚ) • ospEp2 ∧
    matComm3 ospH ospEm2 = (-2 : ℚ) • ospEm2 ∧
    matComm3 ospEp2 ospEm2 = ospH ∧
    matComm3 ospH ospGp1 = ospGp1 ∧
    matComm3 ospH ospGm1 = -ospGm1 ∧
    matAntiComm3 ospGp1 ospGp1 = (2 : ℚ) • ospEp2 ∧
    matAntiComm3 ospGm1 ospGm1 = (-2 : ℚ) • ospEm2 ∧
    matAntiComm3 ospGp1 ospGm1 = ospH ∧
    matComm3 ospEp2 ospGm1 = -ospGp1 ∧
    matComm3 ospEm2 ospGp1 = -ospGm1 ∧
    matComm3 ospEp2 ospGp1 = 0 ∧
    matComm3 ospEm2 ospGm1 = 0 :=
  ⟨osp_comm_h_ep2, osp_comm_h_em2, osp_comm_ep2_em2, osp_comm_h_gp1, osp_comm_h_gm1,
   osp_anticomm_gp1_gp1, osp_anticomm_gm1_gm1, osp_anticomm_gp1_gm1,
   osp_comm_ep2_gm1, osp_comm_em2_gp1, osp_comm_ep2_gp1, osp_comm_em2_gm1⟩

/-- Adjoint `ℚ`-linear derivation `ad_H(X) = [H, X]` on any `ℚ`-algebra `M`. -/
def adLinearQ {M : Type*} [Ring M] [Algebra ℚ M] (H : M) : Module.End ℚ M where
  toFun X := H * X - X * H
  map_add' X Y := by noncomm_ring
  map_smul' c X := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

/-- Abstract `ℤ`-indexed 5-grading `grade5 H m := ker(ad_H - m I)` on a `ℚ`-algebra `M`. -/
def grade5 {M : Type*} [Ring M] [Algebra ℚ M] (H : M) (m : ℤ) : Submodule ℚ M :=
  Module.End.eigenspace (adLinearQ H) (m : ℚ)

theorem mem_grade5_iff {M : Type*} [Ring M] [Algebra ℚ M] (H : M) (m : ℤ) (X : M) :
    X ∈ grade5 H m ↔ H * X - X * H = (m : ℚ) • X := by
  simp [grade5, adLinearQ]

/-- Associative product respects the 5-grading: `grade5 H m * grade5 H n ≤ grade5 H (m + n)`. -/
theorem grade5_mul_mem {M : Type*} [Ring M] [Algebra ℚ M] (H : M) {m n : ℤ} {X Y : M}
    (hX : X ∈ grade5 H m) (hY : Y ∈ grade5 H n) :
    X * Y ∈ grade5 H (m + n) := by
  rw [mem_grade5_iff] at hX hY ⊢
  calc
    H * (X * Y) - (X * Y) * H
        = (H * X - X * H) * Y + X * (H * Y - Y * H) := by noncomm_ring
    _ = ((m : ℚ) • X) * Y + X * ((n : ℚ) • Y) := by rw [hX, hY]
    _ = ((m + n : ℤ) : ℚ) • (X * Y) := by
        simp only [Int.cast_add, add_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem grade5_osp_generators_mem :
    ospEp2 ∈ grade5 ospH 2 ∧
    ospGp1 ∈ grade5 ospH 1 ∧
    ospH ∈ grade5 ospH 0 ∧
    ospGm1 ∈ grade5 ospH (-1) ∧
    ospEm2 ∈ grade5 ospH (-2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_grade5_iff]; simpa [matComm3] using osp_comm_h_ep2
  · rw [mem_grade5_iff]; simpa [matComm3] using osp_comm_h_gp1
  · rw [mem_grade5_iff]; simp
  · rw [mem_grade5_iff]; simpa [matComm3] using osp_comm_h_gm1
  · rw [mem_grade5_iff]; simpa [matComm3] using osp_comm_h_em2

/-- All five grades `{-2, -1, 0, +1, +2}` of `grade5 ospH` are nontrivial. -/
theorem grade5_osp_all_nontrivial :
    grade5 ospH (-2) ≠ ⊥ ∧
    grade5 ospH (-1) ≠ ⊥ ∧
    grade5 ospH 0 ≠ ⊥ ∧
    grade5 ospH 1 ≠ ⊥ ∧
    grade5 ospH 2 ≠ ⊥ := by
  have hmem := grade5_osp_generators_mem
  have hEp2 : ospEp2 ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 2
    simp [ospEp2, matUnit3, Matrix.single] at this
  have hGp1 : ospGp1 ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 1
    simp [ospGp1, matUnit3, Matrix.single] at this
  have hH : ospH ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0
    simp [ospH] at this
  have hGm1 : ospGm1 ≠ 0 := by
    intro h; have := congrFun (congrFun h 1) 0
    simp [ospGm1, matUnit3, Matrix.single] at this
  have hEm2 : ospEm2 ≠ 0 := by
    intro h; have := congrFun (congrFun h 2) 0
    simp [ospEm2, matUnit3, Matrix.single] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun hb => hEm2 (by simpa [hb] using hmem.2.2.2.2)
  · exact fun hb => hGm1 (by simpa [hb] using hmem.2.2.2.1)
  · exact fun hb => hH (by simpa [hb] using hmem.2.2.1)
  · exact fun hb => hGp1 (by simpa [hb] using hmem.2.1)
  · exact fun hb => hEp2 (by simpa [hb] using hmem.1)

/-- The `osp(1|2)` Cartan generator `ospH` over `ℝ` induces a `TripotentFrame`
whose Peirce 5-grading from `TripotentCliffordKrein` / `ParabolicBoundaryDrazinLog`
places `(E_{+2}, G_{+1}, H, G_{-1}, E_{-2})` into the exact 5-grades `(+2, +1, 0, -1, -2)`. -/
def ospTripotentFrame :
    InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
      (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := Matrix.single 0 0 1
  Pm := Matrix.single 2 2 1
  hpp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single]
  hmm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single]
  hpm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single]
  hmp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single]

private abbrev mapQtoR (M : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M.map (algebraMap ℚ ℝ)

theorem osp_tripotent_frame_j_eq :
    ospTripotentFrame.J = mapQtoR ospH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.J,
      ospTripotentFrame, ospH, mapQtoR, Matrix.single]

theorem osp_generators_in_tripotent_grades :
    mapQtoR ospEp2 ∈ InfoGeometry.Tripotent5FrameDynamics.gradeSubmodule ospTripotentFrame 2 ∧
    mapQtoR ospGp1 ∈ InfoGeometry.Tripotent5FrameDynamics.gradeSubmodule ospTripotentFrame 1 ∧
    mapQtoR ospH ∈ InfoGeometry.Tripotent5FrameDynamics.gradeSubmodule ospTripotentFrame 0 ∧
    mapQtoR ospGm1 ∈ InfoGeometry.Tripotent5FrameDynamics.gradeSubmodule ospTripotentFrame (-1) ∧
    mapQtoR ospEm2 ∈
      InfoGeometry.Tripotent5FrameDynamics.gradeSubmodule ospTripotentFrame (-2) := by
  have hmem := InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.mem_grade_submodule_iff_ad_proj
    ospTripotentFrame
  have hgrades := InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.ad_proj_frame_eq_grades
    ospTripotentFrame
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hmem _).1, (hgrades _).1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP2,
        ospTripotentFrame, ospEp2, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single]
  · rw [(hmem _).2.1, (hgrades _).2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP1,
        InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
        ospTripotentFrame, ospGp1, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single,
        Matrix.one_apply, Fin.sum_univ_three]
  · rw [(hmem _).2.2.1, (hgrades _).2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.grade0,
        InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
        ospTripotentFrame, ospH, mapQtoR, Matrix.mul_apply, Matrix.single,
        Matrix.one_apply, Fin.sum_univ_three]
  · rw [(hmem _).2.2.2.1, (hgrades _).2.2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM1,
        InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
        ospTripotentFrame, ospGm1, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single,
        Matrix.one_apply, Fin.sum_univ_three]
  · rw [(hmem _).2.2.2.2, (hgrades _).2.2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM2,
        ospTripotentFrame, ospEm2, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single]

theorem osp_raising_mem_parabolic_nilradical :
    mapQtoR (ospGp1 + ospEp2) ∈
      InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.parabolicNilradical ospTripotentFrame ∧
    (mapQtoR (ospGp1 + ospEp2)) ^ 3 = 0 := by
  have h0 : InfoGeometry.PureMath.TripotentCliffordKrein.adProj0 ospTripotentFrame.J
      (mapQtoR (ospGp1 + ospEp2)) = 0 := by
    rw [(InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.ad_proj_frame_eq_grades
      ospTripotentFrame _).2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.grade0,
        InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
        ospTripotentFrame, ospGp1, ospEp2, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single,
        Matrix.one_apply, Fin.sum_univ_three]
  have hm1 : InfoGeometry.PureMath.TripotentCliffordKrein.adProjM1 ospTripotentFrame.J
      (mapQtoR (ospGp1 + ospEp2)) = 0 := by
    rw [(InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.ad_proj_frame_eq_grades
      ospTripotentFrame _).2.2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM1,
        InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
        ospTripotentFrame, ospGp1, ospEp2, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single,
        Matrix.one_apply]
  have hm2 : InfoGeometry.PureMath.TripotentCliffordKrein.adProjM2 ospTripotentFrame.J
      (mapQtoR (ospGp1 + ospEp2)) = 0 := by
    rw [(InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.ad_proj_frame_eq_grades
      ospTripotentFrame _).2.2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM2,
        ospTripotentFrame, ospGp1, ospEp2, matUnit3, mapQtoR, Matrix.mul_apply, Matrix.single]
  have hnil : mapQtoR (ospGp1 + ospEp2) ∈
      InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.parabolicNilradical ospTripotentFrame :=
    ⟨h0, hm1, hm2⟩
  exact ⟨hnil,
    InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.parabolic_nilradical_pow_three_eq_zero
      ospTripotentFrame hnil⟩

/-- Embedding of the quasi-modular `sl₂` triple from `OperatorQuasiModularDerivations`
as the even subalgebra `{-2, 0, +2}` of `osp(1|2)` (with `W ↔ H`, `D ↔ E_{+2}`, `δ ↔ -E_{-2}`). -/
theorem sl2_even_subalgebra_embed_osp :
    matComm3 ospH ospEp2 = (2 : ℚ) • ospEp2 ∧
    matComm3 ospH (-ospEm2) = (-2 : ℚ) • (-ospEm2) ∧
    matComm3 (-ospEm2) ospEp2 = ospH := by
  refine ⟨osp_comm_h_ep2, ?_, ?_⟩
  · have h := osp_comm_h_em2
    simp only [matComm3] at h ⊢
    calc
      ospH * -ospEm2 - -ospEm2 * ospH = -(ospH * ospEm2 - ospEm2 * ospH) := by noncomm_ring
      _ = -((-2 : ℚ) • ospEm2) := by rw [h]
      _ = (-2 : ℚ) • -ospEm2 := by rw [smul_neg]
  · calc
      matComm3 (-ospEm2) ospEp2 = -ospEm2 * ospEp2 - ospEp2 * -ospEm2 := rfl
      _ = ospEp2 * ospEm2 - ospEm2 * ospEp2 := by noncomm_ring
      _ = ospH := osp_comm_ep2_em2

end ThetaAndFiveGradedLift

-- ============================================================================
-- Section 4: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section NonCommWitnesses

/-- Trap T16 non-commutativity witness in `Matrix (Fin 3) (Fin 3) ℚ`:
even bosonic raising and lowering generators do not commute. -/
theorem mat3_rat_osp_noncomm_even :
    ospEp2 * ospEm2 ≠ ospEm2 * ospEp2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [ospEp2, ospEm2, matUnit3, Matrix.mul_apply, Matrix.single] at h00

/-- Trap T16 non-commutativity witness in `Matrix (Fin 3) (Fin 3) ℚ`:
odd spinor generators `G_{+1}` and `G_{-1}` do not commute. -/
theorem mat3_rat_osp_noncomm_odd :
    ospGp1 * ospGm1 ≠ ospGm1 * ospGp1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [ospGp1, ospGm1, matUnit3, Matrix.mul_apply, Matrix.single] at h00

/-- Trap T16 non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm_witness :
    (!![(0 : ℂ), 1; 0, 0] * !![(0 : ℂ), 0; 1, 0]) ≠
      (!![(0 : ℂ), 0; 1, 0] * !![(0 : ℂ), 1; 0, 0]) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NonCommWitnesses

end InfoGeometry.PureMath.DedekindDeltaFiveGradedLift
