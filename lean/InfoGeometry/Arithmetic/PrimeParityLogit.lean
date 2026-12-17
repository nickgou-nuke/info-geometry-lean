/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Canonical.BostConnesKMS
import InfoGeometry.Analysis.BipolarCrossRatioLog
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Arithmetic Prime-Valuation Parity and Logistic/Hyperbolic Squashing

Connects Bost--Connes normalized arithmetic Gibbs weights (`1 < β`) on `ℕ+`
with logistic / logit / hyperbolic coordinates by splitting positive integers
according to the parity of their `r`-adic valuation for a prime `r`:

1. `logistic s = exp s / (1 + exp s)` and `logit p = log (p / (1 - p))`,
   with `logit (logistic s) = s` and `2 * logistic s - 1 = tanh (s / 2)`.
2. `primeEvenMass r β` and `primeOddMass r β`: normalized Gibbs mass of
   positive integers with even / odd `padicValNat r n`.
3. `primeOddMass_eq`: `primeOddMass r β = 1 / (1 + (r : ℝ) ^ β)`.
4. `primeOddMass_eq_logistic`, `logit_primeOddMass`, `two_mul_primeOddMass_sub_one`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeParityLogit

open InfoGeometry.Canonical.BostConnesKMS
open InfoGeometry.Analysis.BipolarCrossRatioLog

section LogisticLogit

/-- Standard binary logistic map `σ(s) = exp s / (1 + exp s)`. -/
def logistic (s : ℝ) : ℝ :=
  Real.exp s / (1 + Real.exp s)

/-- Log-odds coordinate `logit(p) = log (p / (1 - p))`. -/
def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

theorem one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by
  linarith [Real.exp_pos s]

theorem logistic_pos (s : ℝ) : 0 < logistic s :=
  div_pos (Real.exp_pos s) (one_add_exp_pos s)

theorem logistic_lt_one (s : ℝ) : logistic s < 1 := by
  rw [logistic, div_lt_one (one_add_exp_pos s)]
  linarith

theorem one_sub_logistic (s : ℝ) : 1 - logistic s = 1 / (1 + Real.exp s) := by
  have hpos : 1 + Real.exp s ≠ 0 := (one_add_exp_pos s).ne'
  rw [logistic]
  field_simp [hpos]
  ring

theorem logistic_eq_one_div_one_add_exp_neg (s : ℝ) :
    logistic s = 1 / (1 + Real.exp (-s)) := by
  rw [logistic, Real.exp_neg]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h1 : 1 + Real.exp s ≠ 0 := (one_add_exp_pos s).ne'
  have h2 : 1 + (Real.exp s)⁻¹ ≠ 0 := by positivity
  field_simp [he, h1, h2]
  ring

theorem logit_logistic (s : ℝ) : logit (logistic s) = s := by
  rw [logit, one_sub_logistic, logistic]
  have hpos : 1 + Real.exp s ≠ 0 := (one_add_exp_pos s).ne'
  rw [div_div_div_cancel_right₀ hpos, div_one, Real.log_exp]

theorem two_mul_logistic_sub_one (s : ℝ) :
    2 * logistic s - 1 = Real.tanh (s / 2) := by
  rw [logistic, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hpos : 1 + Real.exp s ≠ 0 := (one_add_exp_pos s).ne'
  have he : Real.exp (s / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsq : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hden : Real.exp (s / 2) + (Real.exp (s / 2))⁻¹ ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ two_ne_zero]
  field_simp [hpos, he, hden]
  rw [hsq]
  ring

end LogisticLogit

section PrimeParity

/-- Total normalized Bost--Connes Boltzmann mass of integers with even `r`-adic valuation. -/
def primeEvenMass (r : ℕ) (β : ℝ) : ℝ :=
  ∑' x : {n : ℕ+ // Even (padicValNat r n)}, normalizedBostConnesWeight β x.1

/-- Total normalized Bost--Connes Boltzmann mass of integers with odd `r`-adic valuation. -/
def primeOddMass (r : ℕ) (β : ℝ) : ℝ :=
  ∑' x : {n : ℕ+ // Odd (padicValNat r n)}, normalizedBostConnesWeight β x.1

private theorem padicValNat_prime_mul_left {r : ℕ} (hr : r.Prime) (n : ℕ+) :
    padicValNat r (r * n) = padicValNat r n + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have hfin_rn : FiniteMultiplicity r (r * n) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hr.ne_one, Nat.mul_pos hr.pos n.pos⟩
  have hfin_n : FiniteMultiplicity r n :=
    Nat.finiteMultiplicity_iff.mpr ⟨hr.ne_one, n.pos⟩
  have hem : emultiplicity r (r * n) = emultiplicity r r + emultiplicity r n :=
    hr.emultiplicity_mul
  rw [hr.emultiplicity_self, hfin_rn.emultiplicity_eq_multiplicity,
    hfin_n.emultiplicity_eq_multiplicity] at hem
  norm_cast at hem
  omega

private theorem dvd_of_odd_padicValNat {r : ℕ} {n : ℕ+} (h : Odd (padicValNat r n)) :
    r ∣ (n : ℕ) := by
  have hne : multiplicity r (n : ℕ) ≠ 0 := by
    rw [← Nat.padicValNat_def]
    intro h0
    rw [h0] at h
    exact (Nat.not_odd_zero) h
  exact Nat.multiplicity_dvd_of_ne_zero hne

private def primeEvenOddEquiv {r : ℕ} (hr : r.Prime) :
    {n : ℕ+ // Even (padicValNat r n)} ≃ {n : ℕ+ // Odd (padicValNat r n)} where
  toFun x := ⟨⟨r * x.1, mul_pos hr.pos x.1.pos⟩, by
    simpa [padicValNat_prime_mul_left hr x.1] using x.2.add_one⟩
  invFun y :=
    let k : ℕ := (y.1 : ℕ) / r
    have hdvd : r ∣ (y.1 : ℕ) := dvd_of_odd_padicValNat y.2
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd y.1.pos hdvd) hr.pos
    ⟨⟨k, hk_pos⟩, by
      have hmul : r * k = (y.1 : ℕ) := Nat.mul_div_cancel' hdvd
      have hv : padicValNat r (y.1 : ℕ) = padicValNat r k + 1 := by
        simpa [hmul] using padicValNat_prime_mul_left hr ⟨k, hk_pos⟩
      have hodd : Odd (padicValNat r k + 1) := by simpa [hv] using y.2
      exact Nat.not_odd_iff_even.mp ((Nat.odd_add_one).mp hodd)⟩
  left_inv x := by
    apply Subtype.ext
    apply PNat.coe_inj.mp
    exact Nat.mul_div_cancel_left (x.1 : ℕ) hr.pos
  right_inv y := by
    apply Subtype.ext
    apply PNat.coe_inj.mp
    exact Nat.mul_div_cancel' (dvd_of_odd_padicValNat y.2)

private theorem summable_normalizedBostConnesWeight {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ+ => normalizedBostConnesWeight β n) := by
  simp_rw [normalizedBostConnesWeight, div_eq_mul_inv]
  exact (summable_bostConnesWeight β hβ).mul_right _

theorem primeOddMass_eq_rpow_mul_even {r : ℕ} (hr : r.Prime) {β : ℝ} :
    primeOddMass r β = (r : ℝ) ^ (-β) * primeEvenMass r β := by
  rw [primeOddMass, primeEvenMass, ← (primeEvenOddEquiv hr).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  dsimp [primeEvenOddEquiv, normalizedBostConnesWeight]
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg (x.1 : ℕ)), mul_div_assoc']

theorem primeEvenMass_add_primeOddMass {r : ℕ} {β : ℝ} (hβ : 1 < β) :
    primeEvenMass r β + primeOddMass r β = 1 := by
  have hsum : Summable (fun n : ℕ+ => normalizedBostConnesWeight β n) :=
    summable_normalizedBostConnesWeight hβ
  let S : Set ℕ+ := {n : ℕ+ | Even (padicValNat r n)}
  let hnot : (↑Sᶜ : Type) ≃ {n : ℕ+ // Odd (padicValNat r n)} :=
    Equiv.subtypeEquivRight fun n => Nat.not_even_iff_odd
  have hcompl : primeOddMass r β =
      ∑' x : (↑Sᶜ : Type), normalizedBostConnesWeight β x.1 := by
    rw [primeOddMass, ← hnot.tsum_eq]
    rfl
  rw [primeEvenMass, hcompl]
  have hpart := hsum.tsum_subtype_add_tsum_subtype_compl S
  exact hpart.trans (tsum_normalizedBostConnesWeight β hβ)

/-- Exact Fermi--Dirac / logistic prime-valuation parity probability for `1 < β`. -/
theorem primeOddMass_eq {r : ℕ} (hr : r.Prime) {β : ℝ} (hβ : 1 < β) :
    primeOddMass r β = 1 / (1 + (r : ℝ) ^ β) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hpow_pos : (0 : ℝ) < (r : ℝ) ^ β := Real.rpow_pos_of_pos hr_pos β
  have hpow_neg : (r : ℝ) ^ (-β) = ((r : ℝ) ^ β)⁻¹ := Real.rpow_neg hr_pos.le β
  have hrel := primeOddMass_eq_rpow_mul_even hr (β := β)
  have hsum := primeEvenMass_add_primeOddMass (r := r) hβ
  rw [hpow_neg] at hrel
  have heven : primeEvenMass r β = (r : ℝ) ^ β * primeOddMass r β := by
    calc
      primeEvenMass r β = (r : ℝ) ^ β * (((r : ℝ) ^ β)⁻¹ * primeEvenMass r β) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
      _ = (r : ℝ) ^ β * primeOddMass r β := by rw [← hrel]
  rw [heven] at hsum
  have hden : 1 + (r : ℝ) ^ β ≠ 0 := by positivity
  field_simp [hden]
  linarith

theorem primeOddMass_eq_logistic {r : ℕ} (hr : r.Prime) {β : ℝ} (hβ : 1 < β) :
    primeOddMass r β = logistic (-β * Real.log r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  rw [primeOddMass_eq hr hβ, logistic_eq_one_div_one_add_exp_neg, ← neg_mul, neg_neg,
    Real.rpow_def_of_pos hr_pos, mul_comm β (Real.log r)]

theorem logit_primeOddMass {r : ℕ} (hr : r.Prime) {β : ℝ} (hβ : 1 < β) :
    logit (primeOddMass r β) = -β * Real.log r := by
  rw [primeOddMass_eq_logistic hr hβ, logit_logistic]

theorem two_mul_primeOddMass_sub_one {r : ℕ} (hr : r.Prime) {β : ℝ} (hβ : 1 < β) :
    2 * primeOddMass r β - 1 = Real.tanh (-(β * Real.log r) / 2) := by
  rw [primeOddMass_eq_logistic hr hβ, two_mul_logistic_sub_one]
  congr 1
  ring

section FactorizationParity

/-- The Gibbs weight restricted to integers with odd prime-factorization
valuation. This is the factorization-indexed counterpart of `primeOddMass`. -/
def oddWeight (p : ℕ+) (β : ℝ) (n : ℕ+) : ℝ :=
  if (n : ℕ).factorization p % 2 = 1 then normalizedBostConnesWeight β n else 0

/-- Multiplication by the prime sends even valuation to odd valuation and
scales the normalized Gibbs weight by `p ^ (-β)`. -/
theorem prime_shift (p : ℕ+) (hp : Nat.Prime p) (β : ℝ) (n : ℕ+) :
    oddWeight p β (p*n) =
      (p : ℝ) ^ (-β) * (normalizedBostConnesWeight β n - oddWeight p β n) := by
  have hf : ((p*n : ℕ+) : ℕ).factorization p = 1 + (n : ℕ).factorization p := by
    change ((p : ℕ) * (n : ℕ)).factorization p = _
    rw [Nat.factorization_mul p.ne_zero n.ne_zero, Finsupp.add_apply,
      hp.factorization_self]
  have hw : normalizedBostConnesWeight β (p*n) =
      (p : ℝ) ^ (-β) * normalizedBostConnesWeight β n := by
    unfold normalizedBostConnesWeight
    change (((p : ℕ) * (n : ℕ) : ℕ) : ℝ) ^ (-β) / _ = _
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_div_assoc]
  unfold oddWeight
  rw [hf, hw]
  by_cases h : (n : ℕ).factorization p % 2 = 1
  · have h' : (1 + (n : ℕ).factorization p) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (1 + (n : ℕ).factorization p) % 2 = 1 := by omega
    simp [h, h']

/-- The odd and even factorization-valuation masses obey the exact prime-shift
balance equation. -/
theorem parity_balance (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight p β n) =
      (p : ℝ) ^ (-β) * (1 - ∑' n, oddWeight p β n) := by
  have hinj : Function.Injective (fun m : ℕ+ => p * m) :=
    fun _ _ h => mul_left_cancel h
  have supp : Function.support (oddWeight p β) ⊆ Set.range (fun m : ℕ+ => p*m) := by
    intro n hn
    have hv : (n : ℕ).factorization p ≠ 0 := by
      intro hz
      apply hn
      simp [oddWeight, hz]
    obtain ⟨m, hm⟩ := PNat.dvd_iff.mpr (Nat.dvd_of_factorization_pos hv)
    exact ⟨m, hm.symm⟩
  have hw : Summable (normalizedBostConnesWeight β) :=
    (summable_bostConnesWeight β hβ).div_const _
  have ho : Summable (oddWeight p β) := by
    have hnonneg (n : ℕ+) : 0 ≤ oddWeight p β n := by
      unfold oddWeight
      split_ifs
      · exact (normalizedBostConnesWeight_pos β hβ n).le
      · exact le_rfl
    have hle (n : ℕ+) : oddWeight p β n ≤ normalizedBostConnesWeight β n := by
      unfold oddWeight
      split_ifs
      · exact le_rfl
      · exact (normalizedBostConnesWeight_pos β hβ n).le
    exact Summable.of_nonneg_of_le hnonneg hle hw
  calc
    _ = ∑' m : ℕ+, oddWeight p β (p*m) := (hinj.tsum_eq supp).symm
    _ = _ := by
      simp_rw [prime_shift p hp]
      rw [tsum_mul_left, hw.tsum_sub ho, tsum_normalizedBostConnesWeight β hβ]

/-- The factorization-valuation Bernoulli parameter is logistic at the prime
energy, independently recovering the p-adic valuation formula above. -/
theorem odd_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight p β n) = logistic (-β * Real.log (p : ℝ)) := by
  have h := parity_balance p hp hβ
  rw [Real.rpow_def_of_pos (by positivity), mul_comm _ (-β)] at h
  unfold logistic
  apply (eq_div_iff (by positivity)).mpr
  linarith

/-- The same logarithmic coordinate as the punctures zero and one is obtained
from the factorization-indexed mass. -/
theorem eta_odd_mass (p : ℕ+) (hp : Nat.Prime p) {β : ℝ} (hβ : 1 < β) :
    eta ((∑' n, oddWeight p β n : ℝ) : ℂ) = -β * Real.log (p : ℝ) := by
  rw [odd_mass p hp hβ]
  exact eta_logistic (-β * Real.log (p : ℝ))

end FactorizationParity

end PrimeParity

end InfoGeometry.Arithmetic.PrimeParityLogit
