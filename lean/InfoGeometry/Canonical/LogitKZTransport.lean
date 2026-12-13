/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.LogisticBetaTransport
import InfoGeometry.Canonical.KZResidueBracket
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Algebra.ShearMonodromy
import InfoGeometry.Clifford.OrderedPauliIndependence

/-!
# Two logarithmic forms in log-odds time

The convention for the second letter is dp/(1-p), with residue -1 at 1.
These results concern the coefficient of a pulled-back differential equation.
Constructing or regularizing its ordered parallel transport is a separate step.
-/

noncomputable section
namespace InfoGeometry.Canonical.LogitKZTransport

open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Analysis.BipolarCayleyOccupation
open InfoGeometry.Analysis.LogisticBetaTransport
open InfoGeometry.Canonical.KZLogarithmicConnection
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Algebra.ShearMonodromy
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Clifford.OrderedPauliIndependence

variable {R : Type*} [Ring R] [Algebra ℝ R]

def coefficient (X Y : R) (p : ℝ) : R := p⁻¹ • X + (1-p)⁻¹ • Y

def mixture (X Y : R) (p : ℝ) : R := (1-p) • X + p • Y

theorem pullback (X Y : R) (s : ℝ) :
    deriv logistic s • coefficient X Y (logistic s) = mixture X Y (logistic s) := by
  have h0 := (logistic_pos s).ne'
  have h1 := (sub_pos.mpr (logistic_lt_one s)).ne'
  rw [(hasDerivAt_logistic s).deriv, coefficient, smul_add, smul_smul, smul_smul, mixture,
    mul_inv_cancel_right₀ h1, mul_comm (logistic s), mul_inv_cancel_right₀ h0]

theorem mixture_bracket (X Y : R) (p q : ℝ) :
    bracket (mixture X Y p) (mixture X Y q) = (q-p) • bracket X Y := by
  unfold mixture bracket
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  module

/-- The coefficients at distinct times commute exactly when the two letters do. -/
theorem distinct_times_commute_iff (X Y : R) {s t : ℝ} (hst : s ≠ t) :
    Commute (mixture X Y (logistic s)) (mixture X Y (logistic t)) ↔ Commute X Y := by
  have h := sub_ne_zero.mpr (logistic_injective.ne hst.symm)
  have he (a b : R) : Commute a b ↔ bracket a b = 0 := by
    unfold bracket
    rw [sub_eq_zero]
    rfl
  rw [he, he X Y]
  rw [mixture_bracket, smul_eq_zero, or_iff_right h]

theorem equal_generators (X : R) (p : ℝ) : mixture X X p = X := by
  rw [mixture, ← add_smul, sub_add_cancel, one_smul]

theorem pauli_bracket (p q : ℝ) :
    bracket (mixture sigmaZ sigmaX p) (mixture sigmaZ sigmaX q) =
      (2*(q-p)) • massJ := by
  have h : bracket sigmaZ sigmaX = (2:ℝ) • massJ := by
    have e := degree_two_phase 1 1 1
    rw [InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge.degreeTwoTensor_eq_commutator
      _ _ _ _ (by norm_num)] at e
    simpa using e
  rw [mixture_bracket, h, smul_smul, mul_comm]

theorem prime_time (X Y : R) (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    let s := -β * Real.log (p : ℝ)
    deriv logistic s • coefficient X Y (logistic s) =
      mixture X Y (∑' n, oddWeight p β n) := by
  dsimp only
  rw [pullback, odd_mass p hp hβ]

theorem shear_time (X Y : R) :
    let s := 2 * Real.log larger
    deriv logistic s • coefficient X Y (logistic s) = mixture X Y probability := by
  dsimp only
  have h : logOdds probability = 2 * Real.log larger := spectral_logit
  rw [pullback, ← h, logistic_logOdds probability_mem.1 probability_mem.2]

end InfoGeometry.Canonical.LogitKZTransport
