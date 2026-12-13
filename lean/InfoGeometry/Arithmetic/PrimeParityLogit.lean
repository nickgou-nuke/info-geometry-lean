/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BostConnesKMS
import InfoGeometry.Analysis.BipolarCrossRatioLog

/-!
# One binary observable of the zeta distribution

The event is that the exponent of p is odd. Multiplication by p bijects
even valuations with odd ones and scales the Gibbs weight by p^(-β).
This is a marginal of the unrestricted integer distribution.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeParityLogit

open InfoGeometry.Canonical.BostConnesKMS
open InfoGeometry.Analysis.BipolarCrossRatioLog

def oddWeight (p : ℕ+) (β : ℝ) (n : ℕ+) : ℝ :=
  if (n : ℕ).factorization p % 2 = 1 then normalizedBostConnesWeight β n else 0

theorem prime_shift (p : ℕ+) (hp : Nat.Prime p) (β : ℝ) (n : ℕ+) :
    oddWeight p β (p*n) =
      (p : ℝ) ^ (-β) * (normalizedBostConnesWeight β n - oddWeight p β n) := by
  have hf : ((p*n : ℕ+) : ℕ).factorization p = 1 + (n : ℕ).factorization p := by
    change ((p : ℕ) * (n : ℕ)).factorization p = _
    rw [Nat.factorization_mul p.ne_zero n.ne_zero, Finsupp.add_apply, hp.factorization_self]
  have hw : normalizedBostConnesWeight β (p*n) =
      (p : ℝ) ^ (-β) * normalizedBostConnesWeight β n := by
    unfold normalizedBostConnesWeight
    change (((p : ℕ) * (n : ℕ) : ℕ) : ℝ) ^ (-β) / _ = _
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_div_assoc]
  unfold oddWeight
  rw [hf, hw]
  split_ifs <;> first | omega | ring

/-- The two parity masses have a fixed ratio. -/
theorem parity_balance (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight p β n) = (p : ℝ) ^ (-β) * (1 - ∑' n, oddWeight p β n) := by
  have hinj : Function.Injective (fun m : ℕ+ => p * m) := fun _ _ h => mul_left_cancel h
  have supp : Function.support (oddWeight p β) ⊆ Set.range (fun m : ℕ+ => p*m) := by
    intro n hn
    have hv : (n : ℕ).factorization p ≠ 0 := by
      intro hz
      exact hn (by simp [oddWeight, hz])
    obtain ⟨m, hm⟩ := PNat.dvd_iff.mpr (Nat.dvd_of_factorization_pos hv)
    exact ⟨m, hm.symm⟩
  have hw : Summable (normalizedBostConnesWeight β) :=
    (summable_bostConnesWeight β hβ).div_const _
  have ho : Summable (oddWeight p β) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hw
    all_goals
      unfold oddWeight
      split <;> first | exact le_rfl | exact (normalizedBostConnesWeight_pos β hβ n).le
  calc
    _ = ∑' m : ℕ+, oddWeight p β (p*m) := (hinj.tsum_eq supp).symm
    _ = _ := by
      simp_rw [prime_shift p hp]
      rw [tsum_mul_left, hw.tsum_sub ho, tsum_normalizedBostConnesWeight β hβ]

/-- The Bernoulli parameter is exactly a sigmoid at the prime energy. -/
theorem odd_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight p β n) = logistic (-β * Real.log (p : ℝ)) := by
  have h := parity_balance p hp hβ
  rw [Real.rpow_def_of_pos (by positivity), mul_comm _ (-β)] at h
  unfold logistic
  apply (eq_div_iff (by positivity)).mpr
  linarith

/-- This is the very same logarithmic coordinate used for the punctures 0 and 1. -/
theorem eta_odd_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    eta ((∑' n, oddWeight p β n : ℝ) : ℂ) = -β * Real.log (p : ℝ) := by
  rw [odd_mass p hp hβ, eta_logistic]

end InfoGeometry.Arithmetic.PrimeParityLogit
