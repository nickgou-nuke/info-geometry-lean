/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.AmariBinarySimplexBridge
import InfoGeometry.Analysis.BipolarCayleyOccupation
import InfoGeometry.Analytic.LogSumExp
import InfoGeometry.Analytic.LogSumExpVariancePositivity
import InfoGeometry.Algebraic.CartanSouriauMassieu

/-!
# Souriau/Massieu, Log-Sum-Exp, and Binary Logistic Fisher Bridge

This module bridges the binary Amari logistic/Massieu simplex, the bipolar
Cayley polarization identity `tanh (z / 2) = 2 * logistic z - 1`, the finite
`logSumExp` cumulant identities, and the rank-two `CartanSouriauMassieu`
directional family.

All results are finite-sum real 1D/directional identities over existing
repository owners; no multivariable Kähler/Fubini-Study manifold or
Harish-Chandra bounded domain is claimed here.
-/

noncomputable section

namespace InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher

open scoped BigOperators
open InfoGeometry.Canonical.AmariBinarySimplexBridge
open InfoGeometry.Analytic
open InfoGeometry.Algebraic
open InfoGeometry.Algebraic.CartanSouriauMassieu

/-! ## 1. Binary logistic, Cayley polarization, and Fisher metric -/

theorem amari_logistic_eq_bipolar_logistic (z : ℝ) :
    AmariBinarySimplexBridge.logistic z =
      InfoGeometry.Analysis.BipolarCrossRatioLog.logistic z := by
  unfold AmariBinarySimplexBridge.logistic
    InfoGeometry.Analysis.BipolarCrossRatioLog.logistic
  exact rfl

theorem tanh_half_eq_two_mul_logistic_sub_one (z : ℝ) :
    Real.tanh (z / 2) = 2 * AmariBinarySimplexBridge.logistic z - 1 := by
  rw [amari_logistic_eq_bipolar_logistic z]
  exact (InfoGeometry.Analysis.BipolarCayleyOccupation.real_polarization_eq_tanh z).symm

theorem deriv_tanh_half_eq_two_fisherExp (z : ℝ) :
    deriv (fun t : ℝ => Real.tanh (t / 2)) z = 2 * fisherExp z := by
  have hfn :
      (fun t : ℝ => Real.tanh (t / 2)) =
        fun t : ℝ => 2 * AmariBinarySimplexBridge.logistic t - 1 := by
    funext t
    exact tanh_half_eq_two_mul_logistic_sub_one t
  have hdiff : DifferentiableAt ℝ AmariBinarySimplexBridge.logistic z := by
    unfold AmariBinarySimplexBridge.logistic
    exact Real.differentiableAt_exp.div
      ((differentiableAt_const (1 : ℝ)).add Real.differentiableAt_exp)
      (by positivity)
  rw [hfn]
  have hsub :
      deriv (fun t : ℝ => 2 * AmariBinarySimplexBridge.logistic t - 1) z =
        deriv (fun t : ℝ => 2 * AmariBinarySimplexBridge.logistic t) z := by
    simp [deriv_sub_const]
  rw [hsub, deriv_const_mul (2 : ℝ) hdiff, AmariBinarySimplexBridge.deriv_logistic z]

/-! ## 2. Binary Massieu potential as finite `logSumExp` -/

private lemma binary_weights_pos (i : Fin 2) :
    (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

lemma binary_logSumExpPartition_eq (θ : ℝ) :
    logSumExpPartition (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) θ =
      1 + Real.exp θ := by
  unfold logSumExpPartition
  rw [Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem amari_massieu_eq_logSumExp (θ : ℝ) :
    AmariBinarySimplexBridge.massieu θ =
      logSumExp (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) θ := by
  unfold AmariBinarySimplexBridge.massieu logSumExp
  rw [binary_logSumExpPartition_eq θ]

theorem amari_logistic_eq_logSumExpMean (θ : ℝ) :
    AmariBinarySimplexBridge.logistic θ =
      logSumExpMean (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) θ := by
  have hfn :
      AmariBinarySimplexBridge.massieu =
        logSumExp (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) := by
    funext t
    exact amari_massieu_eq_logSumExp t
  rw [← AmariBinarySimplexBridge.deriv_massieu θ, hfn]
  exact logSumExp_deriv_eq_mean (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)
    binary_weights_pos θ

theorem amari_fisherExp_eq_logSumExpVariance (θ : ℝ) :
    fisherExp θ =
      logSumExpVariance (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) θ := by
  have hfn :
      AmariBinarySimplexBridge.massieu =
        logSumExp (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) := by
    funext t
    exact amari_massieu_eq_logSumExp t
  rw [← AmariBinarySimplexBridge.deriv2_massieu θ, hfn]
  exact logSumExp_secondDeriv_eq_variance (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)
    binary_weights_pos θ

/-! ## 3. Rank-two Cartan-Souriau directional family and Fisher covariance -/

theorem cartan_souriau_directional_partition_eq_logSumExpPartition
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) (t : ℝ) :
    CartanSouriauMassieu.partition F (fun a => β a + t * v a) =
      logSumExpPartition
        (fun m => unnormalizedWeight F β m)
        (fun m => -directionalCharge F v m) t := by
  unfold CartanSouriauMassieu.partition logSumExpPartition unnormalizedWeight
    energy directionalCharge
  refine Finset.sum_congr rfl ?_
  intro m _hm
  have hexp :
      -(∑ a : Fin 2, (β a + t * v a) * F.charge m a) =
        -(∑ a : Fin 2, β a * F.charge m a) +
          t * -(∑ a : Fin 2, v a * F.charge m a) := by
    have hsplit :
        (∑ a : Fin 2, (β a + t * v a) * F.charge m a) =
          (∑ a : Fin 2, β a * F.charge m a) +
            t * (∑ a : Fin 2, v a * F.charge m a) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsplit]
    ring
  rw [hexp, Real.exp_add, mul_assoc]

theorem cartan_souriau_directional_massieu_eq_logSumExp
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) (t : ℝ) :
    CartanSouriauMassieu.massieu F (fun a => β a + t * v a) =
      logSumExp
        (fun m => unnormalizedWeight F β m)
        (fun m => -directionalCharge F v m) t := by
  unfold CartanSouriauMassieu.massieu logSumExp
  rw [cartan_souriau_directional_partition_eq_logSumExpPartition F β v t]

theorem cartan_souriau_directional_massieu_secondDeriv_eq_logSumExpVariance
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) :
    deriv (fun s => deriv (fun t =>
      CartanSouriauMassieu.massieu F (fun a => β a + t * v a)) s) 0 =
      logSumExpVariance
        (fun m => unnormalizedWeight F β m)
        (fun m => -directionalCharge F v m) 0 := by
  have hfn :
      (fun t => CartanSouriauMassieu.massieu F (fun a => β a + t * v a)) =
        logSumExp
          (fun m => unnormalizedWeight F β m)
          (fun m => -directionalCharge F v m) := by
    funext t
    exact cartan_souriau_directional_massieu_eq_logSumExp F β v t
  rw [hfn]
  exact logSumExp_secondDeriv_eq_variance
    (fun m => unnormalizedWeight F β m)
    (fun m => -directionalCharge F v m)
    (unnormalizedWeight_pos F β) 0

private lemma logSumExpWeight_directional_zero_eq_probability
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) (m : ι) :
    logSumExpWeight
      (fun n => unnormalizedWeight F β n)
      (fun n => -directionalCharge F v n) 0 m =
      probability F β m := by
  unfold logSumExpWeight logSumExpPartition probability CartanSouriauMassieu.partition
  simp

theorem cartan_souriau_directional_massieu_secondDeriv_eq_covariance
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) :
    deriv (fun s => deriv (fun t =>
      CartanSouriauMassieu.massieu F (fun a => β a + t * v a)) s) 0 =
      ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F β a b * v b := by
  rw [cartan_souriau_directional_massieu_secondDeriv_eq_logSumExpVariance F β v]
  rw [logSumExpVariance_eq_centered
    (fun m => unnormalizedWeight F β m)
    (fun m => -directionalCharge F v m)
    (unnormalizedWeight_pos F β) 0]
  rw [chargeCovariance_quadratic_eq_expect_sq F β v]
  refine Finset.sum_congr rfl ?_
  intro m _hm
  rw [logSumExpWeight_directional_zero_eq_probability F β v m]
  have hmean :
      (∑ j : ι,
        logSumExpWeight
          (fun n => unnormalizedWeight F β n)
          (fun n => -directionalCharge F v n) 0 j *
          (-directionalCharge F v j)) =
        -(∑ a : Fin 2, v a * chargeMean F β a) := by
    have hsum_eq :
        (∑ j : ι,
          logSumExpWeight
            (fun n => unnormalizedWeight F β n)
            (fun n => -directionalCharge F v n) 0 j *
            (-directionalCharge F v j)) =
          -(∑ j : ι, probability F β j * directionalCharge F v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [logSumExpWeight_directional_zero_eq_probability F β v j]
      ring
    rw [hsum_eq]
    apply congrArg Neg.neg
    calc
      ∑ j : ι, probability F β j * directionalCharge F v j =
          ∑ j : ι, ∑ a : Fin 2, probability F β j * (v a * F.charge j a) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            unfold directionalCharge
            rw [Finset.mul_sum]
      _ = ∑ a : Fin 2, ∑ j : ι, probability F β j * (v a * F.charge j a) :=
            Finset.sum_comm
      _ = ∑ a : Fin 2, v a * chargeMean F β a := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            unfold chargeMean
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _hj
            ring
  have hdiff :
      (-directionalCharge F v m -
        ∑ j : ι,
          logSumExpWeight
            (fun n => unnormalizedWeight F β n)
            (fun n => -directionalCharge F v n) 0 j *
            (-directionalCharge F v j)) ^ (2 : ℕ) =
        (∑ a : Fin 2, v a * centeredCharge F β m a) ^ (2 : ℕ) := by
    rw [hmean]
    have hlin :
        -directionalCharge F v m - -(∑ a : Fin 2, v a * chargeMean F β a) =
          -(∑ a : Fin 2, v a * centeredCharge F β m a) := by
      unfold directionalCharge centeredCharge
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hlin, neg_sq]
  rw [hdiff]

theorem cartan_souriau_directional_massieu_secondDeriv_nonneg
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β v : Fin 2 → ℝ) :
    0 ≤ deriv (fun s => deriv (fun t =>
      CartanSouriauMassieu.massieu F (fun a => β a + t * v a)) s) 0 := by
  rw [cartan_souriau_directional_massieu_secondDeriv_eq_logSumExpVariance F β v]
  exact logSumExpVariance_nonneg
    (fun m => unnormalizedWeight F β m)
    (fun m => -directionalCharge F v m)
    (unnormalizedWeight_pos F β) 0

end InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
