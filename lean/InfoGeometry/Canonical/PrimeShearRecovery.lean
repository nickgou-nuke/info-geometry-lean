/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LogitTransportIdentifiability
import InfoGeometry.OperatorAlgebra.PeirceLogDiscrepancy

/-!
# Two distinct samples determine the ordered letters

The prime parity sample is below one half, the expanding shear sample above.
At either sample the missing cross-corner information is measured by a left
minus right logarithmic discrepancy at a fixed reflection. The resulting
four readings determine the two letters over any real associative algebra.
-/

noncomputable section
namespace InfoGeometry.Canonical.PrimeShearRecovery
open scoped Classical

open InfoGeometry.Algebra.ShearMonodromy
open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Canonical.BostConnesKMS
open InfoGeometry.Canonical.LogitTransportIdentifiability
open InfoGeometry.Canonical.LogitKZTransport
open InfoGeometry.Core.PeirceGrading
open InfoGeometry.NCG.DerivationDifferential
open InfoGeometry.OperatorAlgebra.PeirceLogDiscrepancy

/-- Multiplication by r parametrizes the integers divisible by r exactly once. -/
theorem divisible_mass (r : ℕ+) {β : ℝ} (hb : 1 < β) :
    (∑' n : ℕ+, if r ∣ n then normalizedBostConnesWeight β n else 0) = (r : ℝ) ^ (-β) := by
  let f := fun n : ℕ+ => if r ∣ n then normalizedBostConnesWeight β n else 0
  have inj : Function.Injective (fun n : ℕ+ => r*n) := fun _ _ h => mul_left_cancel h
  have supp : Function.support f ⊆ Set.range (fun n : ℕ+ => r*n) := by
    intro n hn
    by_cases hd : r ∣ n
    · obtain ⟨m, hm⟩ := hd
      exact ⟨m, hm.symm⟩
    · exact (hn (by simp [f, hd])).elim
  have hs (n : ℕ+) : f (r*n) = (r : ℝ) ^ (-β) * normalizedBostConnesWeight β n := by
    simp only [f, dvd_mul_right, ↓reduceIte, normalizedBostConnesWeight]
    change (((r : ℕ) * (n : ℕ) : ℕ) : ℝ) ^ (-β) / _ = _
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_div_assoc]
  change (∑' n, f n) = _
  rw [← inj.tsum_eq supp]
  simp_rw [hs]
  rw [tsum_mul_left, tsum_normalizedBostConnesWeight β hb, mul_one]

/-- The difference between the two selectors is a strictly positive product. -/
theorem selector_difference (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    (∑' n : ℕ+, if r ∣ n then normalizedBostConnesWeight β n else 0) -
      (∑' n, oddWeight r β n) =
        (r : ℝ)^(-β) * (∑' n, oddWeight r β n) ∧
    0 < (r : ℝ)^(-β) * (∑' n, oddWeight r β n) := by
  constructor
  · rw [divisible_mass r hb]
    have h := parity_balance r hr hb
    rw [mul_sub, mul_one] at h
    linarith only [h]
  · rw [odd_mass r hr hb]
    exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _) (logistic_pos _)

theorem sample_separation (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    (∑' n, oddWeight r β n) < 1/2 ∧ 1/2 < probability := by
  have hr1 : 1 < (r : ℝ) := by exact_mod_cast hr.one_lt
  have hneg : -β * Real.log (r : ℝ) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (Real.log_pos hr1)
  rw [odd_mass r hr hb, logistic]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.exp_lt_one_iff.mpr hneg]
  · unfold probability larger
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

variable {A : Type*} [Ring A] [Algebra ℝ A] {p : A}

def observe (hp : IsIdempotentElem p) (k : A) : A × A :=
  (even p k, left (innerDerivation k) 0 (cutUnit hp) -
    right (innerDerivation k) 0 (cutUnit hp))

/-- The inverse is division by the scalar four, with the diagonal retained. -/
theorem recover_sample (hp : IsIdempotentElem p) (k : A) :
    (observe hp k).1 + (4 : ℝ)⁻¹ • (observe hp k).2 = k := by
  simp only [observe, cut_gap]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
    one_smul, even_add_odd]

theorem samples_determine_letters (hp : IsIdempotentElem p)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    Function.Injective (fun xy : A × A =>
      (observe hp (mixture xy.1 xy.2 (∑' n, oddWeight r β n)),
       observe hp (mixture xy.1 xy.2 probability))) := by
  have inj : Function.Injective (observe hp) := by
    intro x y he
    have h := recover_sample hp x
    rw [he, recover_sample] at h
    exact h.symm
  obtain ⟨hl, hr'⟩ := sample_separation r hr hb
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have h := (two_samples_iff a b c d (hl.trans hr').ne).mp
    ⟨inj (congrArg Prod.fst he), inj (congrArg Prod.snd he)⟩
  exact Prod.ext h.1 h.2

end InfoGeometry.Canonical.PrimeShearRecovery
