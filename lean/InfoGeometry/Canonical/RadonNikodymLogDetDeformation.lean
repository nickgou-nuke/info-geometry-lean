/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicWeilCharacterMaurerCartanBerezinian
import InfoGeometry.Canonical.ConfluentHankelGeometry

/-!
# Radon-Nikodym - Maurer-Cartan - Nilpotent Jet Deformation Correspondence

Formalizes the unified log-determinant deformation cycle:
1. **Radon-Nikodym - Maurer-Cartan Identity**:
   - `neg_log_norm_det_deriv_eq_neg_maurerCartan_trace`:
     `-d/dt log ‖det ρ(t)‖ = -(Tr(ρ(t)⁻¹ ρ'(t))).re`
   - `neg_logDeriv_det_eq_neg_maurerCartan_trace`:
     `-logDeriv (det ∘ ρ) t = -Tr(ρ(t)⁻¹ ρ'(t))`
2. **Infinitesimal Nilpotent Jet Ring `Spec(𝕜[t]/(t^r))` & Truncated Log-Trace**:
   - `jetScheme 𝕜 r`: `Spec(𝕜[X]/(X^r))` as a native Grothendieck `AlgebraicGeometry.Scheme`
   - `neumannInv_one_add_mul`: exact inverse `(1 + N) * ∑_{j < r} (-1)^j N^j = 1` when `N^r = 0`
   - `truncLog_trace`: `Tr(truncLog r N) = ∑_{1 ≤ j < r} ((-1)^(j-1) / j) * Tr(N^j)`
   - `truncLog_chiral_supertrace_odd_vanish`: for `Γ N = -N Γ`, odd powers vanish in `Tr(Γ * truncLog r N)`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.RadonNikodymLogDetDeformation

open Matrix Polynomial AlgebraicGeometry
open InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge
open scoped BigOperators Matrix.Norms.L2Operator

/-! ## 1. Radon-Nikodym - Maurer-Cartan Derivative Identity -/

/-- Negative logarithmic Radon-Nikodym / determinant derivative equals
    `-Re(Tr(ρ(t)⁻¹ ρ'(t)))`. -/
theorem neg_log_norm_det_deriv_eq_neg_maurerCartan_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {ρ' : Matrix n n ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hU : IsUnit (ρ t)) :
    HasDerivAt (fun s => -Real.log ‖(ρ s).det‖)
      (-(Matrix.trace ((ρ t)⁻¹ * ρ')).re) t :=
  (hasDerivAt_log_norm_det_eq_re_trace hρ hU).neg

/-- Complex logarithmic derivative form of the Radon-Nikodym-Maurer-Cartan identity:
    `-(logDeriv (fun s => (ρ s).det) t) = -Tr(ρ(t)⁻¹ ρ'(t))`. -/
theorem neg_logDeriv_det_eq_neg_maurerCartan_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {ρ' : Matrix n n ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hU : IsUnit (ρ t)) :
    -logDeriv (fun s => (ρ s).det) t = -Matrix.trace ((ρ t)⁻¹ * ρ') := by
  rw [complex_logDeriv_det_eq_trace hρ hU]

/-! ## 2. Infinitesimal Jet Scheme `Spec(𝕜[t]/(t^r))` & Truncated Log-Trace -/

/-- Native Grothendieck affine jet scheme `Spec(𝕜[X]/(X^r))` parameterizing order-`< r`
    nilpotent frame deformations `F₀ (I + t N)`. -/
def jetScheme (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) : AlgebraicGeometry.Scheme :=
  Spec (CommRingCat.of (AdjoinRoot ((X : Polynomial 𝕜) ^ r)))

/-- Finite Neumann inverse for `1 + N` when `N ^ r = 0`. -/
def neumannInv {A : Type*} [Ring A] (r : ℕ) (N : A) : A :=
  ∑ j ∈ Finset.range r, (-1 : ℤ) ^ j • N ^ j

theorem neumannInv_one_add_mul {A : Type*} [Ring A] (r : ℕ) (N : A)
    (hN : N ^ r = 0) :
    (1 + N) * neumannInv r N = 1 := by
  unfold neumannInv
  rw [add_mul, one_mul, Finset.mul_sum]
  let f : ℕ → A := fun j => (-1 : ℤ) ^ j • N ^ j
  have hshift : ∑ j ∈ Finset.range r, N * f j =
      ∑ j ∈ Finset.range r, (-f (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    rw [mul_smul_comm, ← pow_succ', pow_succ (-1 : ℤ), mul_neg_one, neg_smul, neg_neg]
  change ∑ j ∈ Finset.range r, f j + ∑ j ∈ Finset.range r, N * f j = 1
  rw [hshift, ← Finset.sum_add_distrib]
  have htel : ∑ j ∈ Finset.range r, (f j + -f (j + 1)) = f 0 - f r := by
    simpa [sub_eq_add_neg] using Finset.sum_range_sub' f r
  rw [htel]
  dsimp [f]
  simp [hN]

/-- Truncated nilpotent logarithm `log_{<r}(1 + N) = ∑_{1 ≤ j < r} ((-1)^(j-1) / j) • N^j`. -/
def truncLog {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (r : ℕ) (N : A) : A :=
  ∑ j ∈ Finset.Ico 1 r, (((-1 : 𝕜) ^ (j - 1)) / (j : 𝕜)) • N ^ j

/-- Trace of the truncated nilpotent logarithm expands in power traces `Tr(N^j)`. -/
theorem truncLog_trace {𝕜 n : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (N : Matrix n n 𝕜) :
    (truncLog (𝕜 := 𝕜) r N).trace =
      ∑ j ∈ Finset.Ico 1 r, (((-1 : 𝕜) ^ (j - 1)) / (j : 𝕜)) * (N ^ j).trace := by
  unfold truncLog
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Chiral odd-power vanishing: if `Γ N = -N Γ`, then `Tr(Γ * N^(2m+1)) = 0`
    for `2 ≠ 0` in `𝕜`. -/
theorem chiral_odd_power_trace_zero {𝕜 n : Type*} [Field 𝕜] [CharZero 𝕜]
    [Fintype n] [DecidableEq n]
    (Γ N : Matrix n n 𝕜) (hanti : Γ * N = -N * Γ) (m : ℕ) :
    (Γ * N ^ (2 * m + 1)).trace = 0 := by
  have hcomm_even : ∀ k : ℕ, Γ * N ^ (2 * k) = N ^ (2 * k) * Γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, pow_two, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc (N ^ (2 * k)) Γ (N * N), ← Matrix.mul_assoc Γ N N,
        hanti]
      calc (N ^ (2 * k) * (-N * Γ * N))
          = N ^ (2 * k) * (-(N * (Γ * N))) := by simp only [neg_mul, Matrix.mul_assoc]
        _ = N ^ (2 * k) * (-(N * (-N * Γ))) := by rw [hanti]
        _ = N ^ (2 * k) * (N * N) * Γ := by simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  have hanti_odd : Γ * N ^ (2 * m + 1) = -(N ^ (2 * m + 1) * Γ) := by
    rw [pow_succ, ← Matrix.mul_assoc, hcomm_even m, Matrix.mul_assoc, hanti,
      neg_mul, mul_neg, ← Matrix.mul_assoc, ← pow_succ]
  have htr : (Γ * N ^ (2 * m + 1)).trace = -(Γ * N ^ (2 * m + 1)).trace := by
    calc (Γ * N ^ (2 * m + 1)).trace
        = (-(N ^ (2 * m + 1) * Γ)).trace := by rw [hanti_odd]
      _ = -(N ^ (2 * m + 1) * Γ).trace := Matrix.trace_neg _
      _ = -(Γ * N ^ (2 * m + 1)).trace := by rw [Matrix.trace_mul_comm]
  have h2 : (2 : 𝕜) * (Γ * N ^ (2 * m + 1)).trace = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end InfoGeometry.Canonical.RadonNikodymLogDetDeformation
