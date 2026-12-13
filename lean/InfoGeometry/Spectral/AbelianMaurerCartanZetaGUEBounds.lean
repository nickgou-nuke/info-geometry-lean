/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import InfoGeometry.Arithmetic.BostConnesNativeZetaPartition
import InfoGeometry.Arithmetic.BostConnesSystem
import InfoGeometry.Algebra.BostConnesGeneratorsBridge
import InfoGeometry.Algebra.BostConnesKMSPhaseTransition
import InfoGeometry.Topology.BostConnesWilsonLoop
import InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
import InfoGeometry.Arithmetic.IdeleClassZetaSymmetry
import InfoGeometry.Spectral.MontgomeryGUEPairCorrelationBridge
import InfoGeometry.Spectral.WeilPositivityCriterion
import InfoGeometry.Spectral.WeilPositivityGNSBridge
import InfoGeometry.Spectral.RiemannWeilTrace
import InfoGeometry.Physics.SelbergGutzwillerZetaBridge

/-!
# Abelian Maurer–Cartan, {ln p} Independence, Critical-Line Divergence & Elementary GUE Bounds

This module formalizes the Addendum targets on `/home/goutev/repos/info-geometry-lean-v4.36.0`
while strictly respecting epistemic boundaries and reusing existing `OLEAN_OK` owners:

1. **Abelian Maurer–Cartan & WZW Vanishing Countermodel** (`[countermodel_found]` / `[kernel_verified]`):
   - Any alternating 3-form on 1D `ℝ` vanishes identically (`abelian_three_form_vanishes`),
     and multiplication on `ℝ` has trivial commutator (`commutator_self_trivial_abelian`),
     refuting a literal 3-form WZW term on `ℝ₊×`.
   - Meanwhile, the 1D Maurer–Cartan period integral `∫ u in 1..p, u⁻¹ = log p`
     (`mcPeriodIntegral`) recovers `GutzwillerOrbit.primitivePeriod`, and nonzero rationals
     satisfy the exact archimedean + `p`-adic product formula `rational_product_formula_log`.

2. **ℚ-Linear Independence of {ln p}** (`[kernel_verified]`):
   - From unique prime factorization (`Nat.factorization`), any finite ℚ-linear relation
     `∑ p ∈ S, c p * log p = 0` forces `c p = 0` for all `p ∈ S`
     (`log_primes_linearIndependent_rat`).

3. **Half-Plane Identity Bridge, Critical-Line Divergence & Elementary GUE Bounds**
   (`[kernel_verified]` / `[accepted_limited_scope]`):
   - Directly bridges `ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative`
     and `BostConnesNativeZetaPartition.vonMangoldt_LSeries_abscissaOfAbsConv_le_one`.
   - Proves `¬ LSeriesSummable ↗Λ s` whenever `s.re ≤ 1` (`not_LSeriesSummable_vonMangoldt_of_re_le_one`),
     pinning `LSeries.abscissaOfAbsConv ↗Λ = 1`, and derives unsmoothed divergence at the real
     and complex critical point `s = 1 / 2` (`not_summable_vonMangoldt_critical_real`,
     `not_summable_vonMangoldt_critical_complex`).
   - Instantiates `gueSineKernel` via `MontgomeryGUE.pairCorrelation` and proves
     `gueSineKernel_zero` and `gueSineKernel_mem_Icc` (`0 ≤ R₂(α) ≤ 1`).

4. **Bost–Connes Non-Invertible Isometry Countermodel** (`[countermodel_found]` / `[kernel_verified]`):
   - Constructs concrete `primeShift` and `primeShiftLeftInv` on `Module.End ℝ (ℕ+ → ℝ)` with
     `primeShiftLeftInv p * primeShift p = 1`, idempotent range projection
     `P p = primeShift p * primeShiftLeftInv p`, and `P p ≠ 1` for `1 < (p : ℕ)`.
   - Explicitly separates non-invertible Bost–Connes isometries (`BostConnesStructure` and
     `BostConnesKMSPhaseTransition`) from unitary GUE spectral statistics.

## Open Frontiers (Explicitly Excluded / Not Claimed Here)
- Full Montgomery–Odlyzko GUE pair-correlation conjecture for Riemann zeta zeros: `[bucket_3_open_debt]`.
- Hyperuniformity `ψ(x) - x = O(√x ln² x)` (conditional on RH): `[bucket_2_conditional]` / `[bucket_3_open_debt]`.
- Global Weil positivity on a spectral triple over `Spec(ℤ)`: `[bucket_3_open_debt]`.
-/

noncomputable section

namespace InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds

open scoped LSeries.notation BigOperators
open Real ArithmeticFunction

/-! ## Section (a): Abelian Maurer–Cartan & WZW Vanishing Countermodel -/

/-- `[countermodel_found]` / `[kernel_verified]`: Any alternating 3-form on the 1-dimensional
real Lie algebra `ℝ` vanishes identically on any triple of values `![ω x, ω y, ω z]`,
refuting a literal non-vanishing 3-form Wess–Zumino–Witten term on `ℝ₊×`. -/
theorem abelian_three_form_vanishes (ω : ℝ → ℝ) (A : AlternatingMap ℝ ℝ ℝ (Fin 3))
    (x y z : ℝ) : A ![ω x, ω y, ω z] = 0 := by
  have hv : ![ω x, ω y, ω z] = fun i : Fin 3 => ![ω x, ω y, ω z] i • (1 : ℝ) := by
    ext i
    simp
  rw [hv, A.map_smul_univ ![ω x, ω y, ω z] (fun _ : Fin 3 => (1 : ℝ))]
  have hzero : A (fun _ : Fin 3 => (1 : ℝ)) = 0 :=
    A.map_eq_zero_of_eq (fun _ : Fin 3 => (1 : ℝ)) (i := 0) (j := 1) rfl (by decide)
  rw [hzero, smul_zero]

/-- `[kernel_verified]`: Multiplication in `ℝ` has trivial commutator `a * b - b * a = 0`,
matching the abelian nature of the 1D Maurer–Cartan form on `ℝ₊×`. -/
theorem commutator_self_trivial_abelian (a b : ℝ) : a * b - b * a = 0 := by
  ring

/-- `[kernel_verified]`: The 1D Maurer–Cartan period integral along `[1, p]` recovers `log p`. -/
theorem mcPeriodIntegral (p : ℕ) (hp : 1 ≤ p) :
    (∫ u in (1 : ℝ)..(p : ℝ), u⁻¹) = Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hp
  rw [integral_inv_of_pos zero_lt_one hp_pos, div_one]

/-- `[kernel_verified]`: Direct bridge from `mcPeriodIntegral` to
`InfoGeometry.Physics.SelbergGutzwillerZeta.GutzwillerOrbit.primitivePeriod`. -/
theorem mcPeriodIntegral_eq_gutzwiller_primitivePeriod
    (orb : InfoGeometry.Physics.SelbergGutzwillerZeta.GutzwillerOrbit) :
    (∫ u in (1 : ℝ)..(orb.p : ℝ), u⁻¹) = orb.primitivePeriod := by
  exact mcPeriodIntegral orb.p orb.hp.one_lt.le

/-- Helper `[kernel_verified]`: Factorization of a nonzero natural number over any finite set of
primes containing all primes with nonzero `padicValNat`. -/
private theorem nat_eq_prod_pow_padicValNat {n : ℕ} (hn : n ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S → padicValNat p.1 n = 0) :
    n = ∏ p ∈ S, p.1 ^ padicValNat p.1 n := by
  apply Nat.eq_of_factorization_eq hn
  · exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.2.ne_zero
  · intro q
    rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ p.2.ne_zero), Finset.sum_apply']
    by_cases hq : q.Prime
    · let qp : Nat.Primes := ⟨q, hq⟩
      have hfac : ∀ p ∈ S, (p.1 ^ padicValNat p.1 n).factorization q =
          if p = qp then padicValNat p.1 n else 0 := by
        intro p _
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, p.2.factorization,
          Finsupp.single_apply]
        by_cases hpq : p = qp
        · subst hpq
          have h1 : (if (qp : ℕ) = q then (1 : ℕ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd rfl h
          have h2 : (if qp = qp then padicValNat (qp : ℕ) n else 0) = padicValNat (qp : ℕ) n :=
            ite_eq_left_iff.mpr fun h => absurd rfl h
          rw [h1, mul_one, h2]
        · have hpq' : p.1 ≠ q := fun h => hpq (Subtype.ext h)
          simp [hpq, hpq']
      rw [Finset.sum_congr rfl hfac, Finset.sum_ite_eq']
      split_ifs with hmem
      · rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hq]
      · have h0 := hS qp hmem
        rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hq] at h0
        exact h0
    · rw [Nat.factorization_eq_zero_of_not_prime n hq]
      symm
      apply Finset.sum_eq_zero
      intro p _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_prime _ hq, mul_zero]

/-- Helper `[kernel_verified]`: Logarithmic expansion of a nonzero natural number over a finite
set of primes containing its prime support. -/
private theorem real_log_nat_eq_sum_padicValNat {n : ℕ} (hn : n ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S → padicValNat p.1 n = 0) :
    Real.log (n : ℝ) = ∑ p ∈ S, (padicValNat p.1 n : ℝ) * Real.log (p.1 : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ S, (p.1 : ℝ) ^ padicValNat p.1 n := by
    have hn_eq := nat_eq_prod_pow_padicValNat hn S hS
    exact_mod_cast hn_eq
  rw [hprod, Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast p.2.ne_zero))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

/-- `[kernel_verified]`: Exact rational product formula in log coordinates: for any `q ∈ ℚˣ`,
`log |q| + ∑ p ∈ S, (v_p(q.den) - v_p(|q.num|)) * log p = 0`. -/
theorem rational_product_formula_log {q : ℚ} (hq : q ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0) :
    Real.log |(q : ℝ)| +
      ∑ p ∈ S, (((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ) : ℤ) : ℝ) *
        Real.log (p.1 : ℝ) = 0 := by
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hnum_pos : (0 : ℝ) < (q.num.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnum_ne
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hden_ne
  have habs_q : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs,
      abs_of_pos hden_pos]
    simp
  have hlog_q : Real.log |(q : ℝ)| = Real.log (q.num.natAbs : ℝ) - Real.log (q.den : ℝ) := by
    rw [habs_q, Real.log_div hnum_pos.ne' hden_pos.ne']
  have hlog_num := real_log_nat_eq_sum_padicValNat hnum_ne S (fun p hp => (hS p hp).1)
  have hlog_den := real_log_nat_eq_sum_padicValNat hden_ne S (fun p hp => (hS p hp).2)
  rw [hlog_q, hlog_num, hlog_den]
  push_cast
  have hsum :
      ∑ p ∈ S, ((padicValNat p.1 q.den : ℝ) - (padicValNat p.1 q.num.natAbs : ℝ)) *
        Real.log (p.1 : ℝ) =
      ∑ p ∈ S, ((padicValNat p.1 q.den : ℝ) * Real.log (p.1 : ℝ) -
        (padicValNat p.1 q.num.natAbs : ℝ) * Real.log (p.1 : ℝ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum, Finset.sum_sub_distrib]
  ring

/-! ## Section (b): ℚ-Linear Independence of {ln p} -/

/-- `[kernel_verified]`: Unique prime factorization implies that `{Real.log p | p prime}` is
`ℚ`-linearly independent over any finite set of primes `S`. -/
theorem log_primes_linearIndependent_rat (S : Finset Nat.Primes) (c : Nat.Primes → ℚ)
    (hsum : ∑ p ∈ S, (c p : ℝ) * Real.log (p.1 : ℝ) = 0) :
    ∀ p ∈ S, c p = 0 := by
  let D : ℕ := ∏ q ∈ S, (c q).den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ => (c q).den_pos
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let k : Nat.Primes → ℤ := fun p => (c p).num * ((∏ q ∈ S.erase p, (c q).den : ℕ) : ℤ)
  have hk_real : ∀ p ∈ S, (k p : ℝ) = (D : ℝ) * (c p : ℝ) := by
    intro p hp
    have hD_eq : (c p).den * ∏ q ∈ S.erase p, (c q).den = D :=
      Finset.mul_prod_erase S (fun q => (c q).den) hp
    have hD_real : ((c p).den : ℝ) * ((∏ q ∈ S.erase p, (c q).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast hD_eq
    have hden_ne : ((c p).den : ℝ) ≠ 0 := by exact_mod_cast (c p).den_nz
    have hk_eq_real : (k p : ℝ) = ((c p).num : ℝ) * ((∏ q ∈ S.erase p, (c q).den : ℕ) : ℝ) := by
      dsimp [k]
      rw [Int.cast_mul, Int.cast_natCast]
    rw [hk_eq_real, Rat.cast_def, ← hD_real]
    field_simp [hden_ne]
  have hsum_int : ∑ p ∈ S, (k p : ℝ) * Real.log (p.1 : ℝ) = 0 := by
    calc
      ∑ p ∈ S, (k p : ℝ) * Real.log (p.1 : ℝ)
        = ∑ p ∈ S, (D : ℝ) * ((c p : ℝ) * Real.log (p.1 : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hk_real p hp, mul_assoc]
      _ = (D : ℝ) * ∑ p ∈ S, (c p : ℝ) * Real.log (p.1 : ℝ) := by
            rw [← Finset.mul_sum]
      _ = 0 := by rw [hsum, mul_zero]
  let Spos : Finset Nat.Primes := S.filter (fun p => 0 ≤ k p)
  let Sneg : Finset Nat.Primes := S.filter (fun p => k p < 0)
  let npos : Nat.Primes → ℕ := fun p => (k p).toNat
  let nneg : Nat.Primes → ℕ := fun p => (-k p).toNat
  have hsplit :
      ∑ p ∈ S, (k p : ℝ) * Real.log (p.1 : ℝ) =
        ∑ p ∈ Spos, (npos p : ℝ) * Real.log (p.1 : ℝ) -
          ∑ p ∈ Sneg, (nneg p : ℝ) * Real.log (p.1 : ℝ) := by
    have hpart :
        ∑ p ∈ S, (k p : ℝ) * Real.log (p.1 : ℝ) =
          ∑ p ∈ Spos, (k p : ℝ) * Real.log (p.1 : ℝ) +
            ∑ p ∈ Sneg, (k p : ℝ) * Real.log (p.1 : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun p => 0 ≤ k p)
        (fun p => (k p : ℝ) * Real.log (p.1 : ℝ))
      have hneg_eq : S.filter (fun p => ¬ 0 ≤ k p) = Sneg := by
        ext p
        simp [Sneg, not_le]
      rw [← hneg_eq]
      exact h.symm
    rw [hpart, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hkp : 0 ≤ k p := (Finset.mem_filter.mp hp).2
      have hreal : (npos p : ℝ) = (k p : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hkp
      rw [hreal]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hkp : k p < 0 := (Finset.mem_filter.mp hp).2
      have hneg : (nneg p : ℤ) = -k p := Int.toNat_of_nonneg (by omega)
      have hreal : (nneg p : ℝ) = -(k p : ℝ) := by exact_mod_cast hneg
      rw [hreal]
      ring
  have hsum_eq :
      ∑ p ∈ Spos, (npos p : ℝ) * Real.log (p.1 : ℝ) =
        ∑ p ∈ Sneg, (nneg p : ℝ) * Real.log (p.1 : ℝ) := by
    linarith [hsum_int, hsplit]
  have hexp_eq :
      Real.exp (∑ p ∈ Spos, (npos p : ℝ) * Real.log (p.1 : ℝ)) =
        Real.exp (∑ p ∈ Sneg, (nneg p : ℝ) * Real.log (p.1 : ℝ)) :=
    congrArg Real.exp hsum_eq
  have hexp_prod : ∀ (T : Finset Nat.Primes) (m : Nat.Primes → ℕ),
      Real.exp (∑ p ∈ T, (m p : ℝ) * Real.log (p.1 : ℝ)) =
        ((∏ p ∈ T, p.1 ^ m p : ℕ) : ℝ) := by
    intro T m
    rw [Real.exp_sum]
    push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    rw [mul_comm (m p : ℝ) _, ← Real.rpow_def_of_pos hp_pos, Real.rpow_natCast]
  rw [hexp_prod Spos npos, hexp_prod Sneg nneg] at hexp_eq
  have hnat_eq : ∏ p ∈ Spos, p.1 ^ npos p = ∏ p ∈ Sneg, p.1 ^ nneg p := by
    exact_mod_cast hexp_eq
  have hN1_ne : ∏ p ∈ Spos, p.1 ^ npos p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.2.ne_zero
  have hN2_ne : ∏ p ∈ Sneg, p.1 ^ nneg p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.2.ne_zero
  have hfac_prod : ∀ (T : Finset Nat.Primes) (m : Nat.Primes → ℕ) (q : Nat.Primes),
      (∏ p ∈ T, p.1 ^ m p).factorization q.1 = if q ∈ T then m q else 0 := by
    intro T m q
    rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ p.2.ne_zero), Finset.sum_apply']
    have hterm : ∀ p ∈ T, (p.1 ^ m p).factorization q.1 = if p = q then m p else 0 := by
      intro p _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, p.2.factorization,
        Finsupp.single_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        simp [hpq, hpq']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hk_zero : ∀ p ∈ S, k p = 0 := by
    intro p hp
    have hfac := congrArg (fun n : ℕ => n.factorization p.1) hnat_eq
    rw [hfac_prod Spos npos p, hfac_prod Sneg nneg p] at hfac
    by_cases hsign : 0 ≤ k p
    · have hp_pos : p ∈ Spos := Finset.mem_filter.mpr ⟨hp, hsign⟩
      have hp_not_neg : p ∉ Sneg := by
        intro hmem
        exact (not_lt.mpr hsign) (Finset.mem_filter.mp hmem).2
      simp only [hp_pos, hp_not_neg, ↓reduceIte] at hfac
      dsimp [npos] at hfac
      omega
    · have hlt : k p < 0 := not_le.mp hsign
      have hp_neg : p ∈ Sneg := Finset.mem_filter.mpr ⟨hp, hlt⟩
      have hp_not_pos : p ∉ Spos := by
        intro hmem
        exact hsign (Finset.mem_filter.mp hmem).2
      simp only [hp_not_pos, hp_neg, ↓reduceIte] at hfac
      dsimp [nneg] at hfac
      omega
  intro p hp
  have hreal_c : (c p : ℝ) = 0 := by
    have hk_eq := hk_real p hp
    rw [hk_zero p hp, Int.cast_zero] at hk_eq
    exact (mul_eq_zero.mp hk_eq.symm).resolve_left hD_ne
  exact Rat.cast_injective hreal_c

/-! ## Section (c): Half-Plane Identity Bridge, Critical-Line Divergence & Elementary GUE Bounds -/

/-- `[kernel_verified]`: Direct re-export bridging
`ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative`
and `BostConnesNativeZetaPartition.vonMangoldt_LSeries_abscissaOfAbsConv_le_one`
without duplicating the underlying Mathlib or owner proofs. -/
theorem vonMangoldt_halfPlane_reexport {s : ℂ} (hs : 1 < s.re) :
    L ↗ArithmeticFunction.vonMangoldt s =
      InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative s ∧
      LSeries.abscissaOfAbsConv (↗ArithmeticFunction.vonMangoldt) ≤ 1 :=
  ⟨InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative hs,
    InfoGeometry.Arithmetic.BostConnesNativeZetaPartition.vonMangoldt_LSeries_abscissaOfAbsConv_le_one⟩

/-- `[kernel_verified]`: The von Mangoldt Dirichlet series is NOT absolutely summable
at any complex point `s` with `s.re ≤ 1`. -/
theorem not_LSeriesSummable_vonMangoldt_of_re_le_one {s : ℂ} (hs : s.re ≤ 1) :
    ¬ LSeriesSummable ↗ArithmeticFunction.vonMangoldt s := by
  intro h
  have h1 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt 1 :=
    LSeriesSummable.of_re_le_re (by simpa using hs) h
  rw [LSeriesSummable, ← summable_norm_iff] at h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_ind : Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => Real.log 2 * ((1 : ℝ) / n))) := by
    refine h1.of_nonneg_of_le (fun n => Set.indicator_apply_nonneg (fun _ => by positivity)) ?_
    intro n
    by_cases hn : n.Prime
    · rw [Set.indicator_of_mem hn, LSeries.term_of_ne_zero hn.ne_zero]
      simp only [norm_div, Complex.norm_real, Complex.cpow_one, Complex.norm_natCast]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hn, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
      have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two h2n
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hlog_le (by exact_mod_cast Nat.cast_nonneg n)
    · rw [Set.indicator_of_notMem hn]
      exact norm_nonneg _
  have h_div : Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) := by
    have hmul := h_ind.mul_left (Real.log 2)⁻¹
    refine hmul.congr fun n => ?_
    by_cases hn : n.Prime
    · have hmem : n ∈ {p : ℕ | p.Prime} := hn
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        ← mul_assoc, inv_mul_cancel₀ hlog2.ne', one_mul]
    · have hnmem : n ∉ {p : ℕ | p.Prime} := hn
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem, mul_zero]
  exact not_summable_one_div_on_primes h_div

/-- `[kernel_verified]`: Exact abscissa of absolute convergence of the von Mangoldt L-series. -/
theorem abscissaOfAbsConv_vonMangoldt :
    LSeries.abscissaOfAbsConv ↗ArithmeticFunction.vonMangoldt = 1 := by
  have hiff : ∀ s : ℂ, LSeriesSummable ↗ArithmeticFunction.vonMangoldt s ↔ 1 < s.re := by
    intro s
    refine ⟨fun H => ?_, ArithmeticFunction.LSeriesSummable_vonMangoldt⟩
    by_contra! hs
    exact not_LSeriesSummable_vonMangoldt_of_re_le_one hs H
  simpa [LSeries.abscissaOfAbsConv, hiff, Set.Ioi_def, EReal.image_coe_Ioi]
    using csInf_Ioo (EReal.coe_lt_top 1)

/-- `[kernel_verified]`: Unsmoothed divergence of the von Mangoldt series at `s = (1 / 2 : ℂ)`. -/
theorem not_summable_vonMangoldt_critical_complex :
    ¬ LSeriesSummable ↗ArithmeticFunction.vonMangoldt (1 / 2 : ℂ) := by
  apply not_LSeriesSummable_vonMangoldt_of_re_le_one
  norm_num

/-- `[kernel_verified]`: Unsmoothed divergence of `∑ Λ(n) * n^(-1/2)` on the critical real line. -/
theorem not_summable_vonMangoldt_critical_real :
    ¬ Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro h
  apply not_summable_vonMangoldt_critical_complex
  rw [LSeriesSummable, ← summable_norm_iff]
  have hcongr : (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2 : ℝ))) =ᶠ[Filter.atTop]
      (fun n : ℕ => ‖LSeries.term (↗ArithmeticFunction.vonMangoldt) (1 / 2 : ℂ) n‖) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn0]
    simp only [norm_div, Complex.norm_real]
    rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (show 0 < n from hn),
      Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
    norm_num
  exact (summable_congr_atTop hcongr).mp h

/-- `[accepted_limited_scope]`: The GUE pair-correlation sine-kernel `R₂(α) = 1 - (sin(πα)/(πα))²`
(with `R₂(0) = 0`), instantiated from `MontgomeryGUE.pairCorrelation`. -/
def gueSineKernel (α : ℝ) : ℝ :=
  if α = 0 then 0 else
    InfoGeometry.Spectral.MontgomeryGUE.pairCorrelation (Real.sin (Real.pi * α)) (Real.pi * α)

/-- `[kernel_verified]`: Level repulsion at zero separation: `gueSineKernel 0 = 0`. -/
theorem gueSineKernel_zero : gueSineKernel 0 = 0 := by
  simp [gueSineKernel]

/-- `[kernel_verified]`: Elementary GUE sine-kernel bounds `0 ≤ gueSineKernel α ≤ 1` for all `α : ℝ`.
Note: Full Montgomery–Odlyzko zeta-zero spacing convergence remains `[bucket_3_open_debt]`. -/
theorem gueSineKernel_mem_Icc (α : ℝ) : gueSineKernel α ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hα : α = 0
  · subst hα
    rw [gueSineKernel_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · unfold gueSineKernel
    simp only [hα, ↓reduceIte]
    have hpi : Real.pi * α ≠ 0 := mul_ne_zero Real.pi_ne_zero hα
    have hle : Real.sin (Real.pi * α) ^ 2 ≤ (Real.pi * α) ^ 2 :=
      sq_le_sq.mpr Real.abs_sin_le_abs
    exact ⟨InfoGeometry.Spectral.MontgomeryGUE.pairCorrelation_nonneg
        (Real.sin (Real.pi * α)) (Real.pi * α) hle hpi,
      InfoGeometry.Spectral.MontgomeryGUE.pairCorrelation_le_one
        (Real.sin (Real.pi * α)) (Real.pi * α)⟩

/-! ## Section (d): Bost–Connes Non-Invertible Isometry Countermodel -/

/-- `[countermodel_found]` / `[kernel_verified]`: Concrete prime-shift operator `μ_p` on
`ℕ+ → ℝ`, sending `f` to `m ↦ if p ∣ m then f (m / p) else 0`. -/
def primeShift (p : ℕ+) : Module.End ℝ (ℕ+ → ℝ) where
  toFun f m :=
    if h : (p : ℕ) ∣ (m : ℕ) then
      f ⟨(m : ℕ) / (p : ℕ), Nat.div_pos (Nat.le_of_dvd m.pos h) p.pos⟩
    else 0
  map_add' f g := by
    ext m
    by_cases h : (p : ℕ) ∣ (m : ℕ)
    · simp only [Pi.add_apply, h, ↓reduceDIte]
      rfl
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]
  map_smul' c f := by
    ext m
    by_cases h : (p : ℕ) ∣ (m : ℕ)
    · simp only [Pi.smul_apply, smul_eq_mul, h, ↓reduceDIte]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, h, ↓reduceDIte, mul_zero]

/-- `[countermodel_found]` / `[kernel_verified]`: Explicit left-inverse adjoint shift `μ_p*` on
`ℕ+ → ℝ`, sending `f` to `n ↦ f (p * n)`. -/
def primeShiftLeftInv (p : ℕ+) : Module.End ℝ (ℕ+ → ℝ) where
  toFun f n := f (p * n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `[kernel_verified]`: Isometry law `μ_p* μ_p = 1` for the concrete prime shift on `ℕ+ → ℝ`. -/
theorem primeShiftLeftInv_mul_primeShift (p : ℕ+) :
    primeShiftLeftInv p * primeShift p = 1 := by
  ext f n
  change primeShift p f (p * n) = f n
  have hmem : (p : ℕ) ∣ ((p * n : ℕ+) : ℕ) := dvd_mul_right (p : ℕ) (n : ℕ)
  have happly : primeShift p f (p * n) =
      f ⟨((p * n : ℕ+) : ℕ) / (p : ℕ), Nat.div_pos (Nat.le_of_dvd (p * n).pos hmem) p.pos⟩ := by
    dsimp only [primeShift, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hmem, ↓reduceDIte]
  rw [happly]
  congr 1
  apply Subtype.ext
  exact Nat.mul_div_cancel_left (n : ℕ) p.pos

/-- `[countermodel_found]` / `[kernel_verified]`: Range projection `P_p = μ_p μ_p*`
associated to the concrete prime shift. -/
def P (p : ℕ+) : Module.End ℝ (ℕ+ → ℝ) :=
  primeShift p * primeShiftLeftInv p

/-- `[kernel_verified]`: Pointwise evaluation of the concrete range projection `P p`. -/
theorem P_apply (p : ℕ+) (f : ℕ+ → ℝ) (m : ℕ+) :
    P p f m = if (p : ℕ) ∣ (m : ℕ) then f m else 0 := by
  change primeShift p (primeShiftLeftInv p f) m = _
  dsimp [primeShift, primeShiftLeftInv]
  by_cases h : (p : ℕ) ∣ (m : ℕ)
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    congr 1
    apply Subtype.ext
    exact Nat.mul_div_cancel' h
  · simp only [h, ↓reduceDIte, ↓reduceIte]

/-- `[kernel_verified]`: Idempotence `P_p * P_p = P_p` of the concrete range projection. -/
theorem P_idem (p : ℕ+) : P p * P p = P p := by
  ext f m
  change P p (P p f) m = P p f m
  rw [P_apply, P_apply]
  split_ifs <;> rfl

/-- `[countermodel_found]` / `[kernel_verified]`: For every `p > 1`, `P_p ≠ 1`, witnessed on the
basis vector `Pi.single (1 : ℕ+) (1 : ℝ)`. This refutes unitarity (`μ_p μ_p* = 1`) for the
Bost–Connes shift isometries and keeps them strictly separated from unitary GUE statistics. -/
theorem P_ne_one (p : ℕ+) (hp : 1 < (p : ℕ)) : P p ≠ 1 := by
  intro h
  have hev := congrFun (congrArg (fun T : Module.End ℝ (ℕ+ → ℝ) => T (Pi.single (1 : ℕ+) (1 : ℝ))) h) (1 : ℕ+)
  rw [P_apply] at hev
  have hndvd : ¬ (p : ℕ) ∣ ((1 : ℕ+) : ℕ) := by
    intro hdvd
    have hle : (p : ℕ) ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
    omega
  simp only [hndvd, ↓reduceIte] at hev
  change (0 : ℝ) = (Pi.single (1 : ℕ+) (1 : ℝ) : ℕ+ → ℝ) 1 at hev
  have hsingle : (Pi.single (1 : ℕ+) (1 : ℝ) : ℕ+ → ℝ) 1 = 1 :=
    Pi.single_eq_same (M := fun _ : ℕ+ => ℝ) (1 : ℕ+) (1 : ℝ)
  rw [hsingle] at hev
  exact zero_ne_one hev

/-- `[kernel_verified]`: Combined algebraic-vs-concrete Bost–Connes projection summary,
referencing `InfoGeometry.Algebra.BostConnesGenerators.BostConnesStructure` and
`InfoGeometry.Algebra.BostConnesKMSPhaseTransition`. -/
theorem bostConnes_isometry_vs_unitary_separation
    {A : Type*} [Ring A] [StarRing A] {Γ : Type*} [AddCommGroup Γ]
    (B : InfoGeometry.Algebra.BostConnesGenerators.BostConnesStructure A Γ)
    (g : InfoGeometry.Algebra.BostConnesKMSPhaseTransition.BostConnesSystem A)
    (p : ℕ+) (hp : 1 < (p : ℕ)) :
    (B.P p * B.P p = B.P p) ∧
    ((g.x p * g.x_star p) * (g.x p * g.x_star p) = g.x p * g.x_star p) ∧
    (primeShiftLeftInv p * primeShift p = 1) ∧
    (P p * P p = P p) ∧
    (P p ≠ 1) :=
  ⟨B.P_idem p,
   InfoGeometry.Algebra.BostConnesKMSPhaseTransition.projection_mode_idempotent g p,
   primeShiftLeftInv_mul_primeShift p,
   P_idem p,
   P_ne_one p hp⟩

end InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds
