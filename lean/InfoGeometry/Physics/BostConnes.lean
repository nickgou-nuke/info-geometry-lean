/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Algebra.Algebra.Basic
import InfoGeometry.Canonical.BostConnesKMS
import InfoGeometry.Canonical.BostConnesPartitionFunction

/-!
# Bost--Connes KMS equilibrium uniqueness, critical divergence, and Cuntz projections

This module extends the legacy scalar partition readout and cyclic GNS
carrier with genuine kernel-checked Bost--Connes theorems:

* identification of the real partition sum with the full complex `riemannZeta (β : ℂ)`
  for `1 < β` (vanishing imaginary part) and its prime Euler product convergence;
* multiplicative KMS scaling law `w(m * n) = m^(-β) * w(n)` and **uniqueness** of
  the normalized Gibbs KMS weight on `ℕ+` for `1 < β`;
* non-existence of a normalized KMS Gibbs weight at the critical inverse
  temperature `β = 1` via divergence of the harmonic series;
* self-adjoint idempotent range projections `S_n S_n^*` for every
  `BostConnesCuntzSystem`.
-/

namespace InfoGeometry.Physics.BostConnes

section EquilibriumAndBoundary

open Complex
open InfoGeometry.Canonical.BostConnesKMS

/-- In the low-temperature domain `1 < β`, `riemannZeta (β : ℂ)` is real, so
`bostConnesPartition β` equals the full complex value `riemannZeta (β : ℂ)`. -/
theorem bostConnesPartition_ofReal_eq_riemannZeta (β : ℝ) (hβ : 1 < β) :
    (bostConnesPartition β : ℂ) = riemannZeta (β : ℂ) := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  have hsumC : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ (β : ℂ)) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (β : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have him : (riemannZeta (β : ℂ)).im = 0 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.im_tsum hsumC]
    have hzero : (fun n : ℕ => (1 / ((n : ℂ) + 1) ^ (β : ℂ)).im) = fun _ => 0 := by
      funext n
      have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by norm_num
      rw [hcast, ← Complex.ofReal_cpow (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) β]
      norm_cast
    rw [hzero]
    simp
  apply Complex.ext
  · simpa using bostConnesPartition_eq_riemannZeta_re β hβ
  · simpa using him.symm

/-- For `1 < β`, the prime Euler product converges to `(bostConnesPartition β : ℂ)`. -/
theorem bostConnesPartition_eulerProduct_tendsto (β : ℝ) (hβ : 1 < β) :
    Filter.Tendsto
      (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹)
      Filter.atTop (nhds (bostConnesPartition β : ℂ)) := by
  rw [bostConnesPartition_ofReal_eq_riemannZeta β hβ]
  exact riemannZeta_eulerProduct (by simpa using hβ)

/-- Multiplicative KMS scaling law for the normalized Gibbs weight on `ℕ+`. -/
theorem normalizedBostConnesWeight_mul (β : ℝ) (m n : ℕ+) :
    normalizedBostConnesWeight β (m * n) =
      ((m : ℕ) : ℝ) ^ (-β) * normalizedBostConnesWeight β n := by
  unfold normalizedBostConnesWeight
  rw [PNat.mul_coe, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_assoc]

/-- KMS ratio identity `w(m * n) / w(n) = m^(-β)` for `1 < β`. -/
theorem normalizedBostConnesWeight_kms_ratio (β : ℝ) (hβ : 1 < β) (m n : ℕ+) :
    normalizedBostConnesWeight β (m * n) / normalizedBostConnesWeight β n =
      ((m : ℕ) : ℝ) ^ (-β) := by
  rw [normalizedBostConnesWeight_mul,
    mul_div_cancel_right₀ _ (ne_of_gt (normalizedBostConnesWeight_pos β hβ n))]

/-- **Uniqueness of the normalized Bost--Connes Gibbs weight for `1 < β`:**
any summable probability distribution `w : ℕ+ → ℝ` satisfying `w(n) = n^(-β) w(1)`
coincides with `normalizedBostConnesWeight β`. -/
theorem normalizedBostConnesWeight_unique_of_kms_ratio {β : ℝ} (hβ : 1 < β)
    {w : ℕ+ → ℝ} (hw_sum : Summable w) (hw_mass : (∑' n : ℕ+, w n) = 1)
    (hw_kms : ∀ n : ℕ+, w n = ((n : ℕ) : ℝ) ^ (-β) * w 1) :
    w = normalizedBostConnesWeight β := by
  have htsum : (∑' n : ℕ+, w n) = bostConnesPartition β * w 1 := by
    calc
      (∑' n : ℕ+, w n) = ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-β) * w 1 :=
        tsum_congr hw_kms
      _ = (∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-β)) * w 1 := by rw [tsum_mul_right]
      _ = bostConnesPartition β * w 1 := rfl
  have hw1 : w 1 = (bostConnesPartition β)⁻¹ := by
    have heq : bostConnesPartition β * w 1 = 1 := htsum.symm.trans hw_mass
    exact eq_inv_of_mul_eq_one_right heq
  funext n
  rw [hw_kms n, hw1]
  simp [normalizedBostConnesWeight, div_eq_mul_inv]

/-- At the critical inverse temperature `β = 1`, the Boltzmann weights `n⁻¹` are not summable. -/
theorem not_summable_bostConnesWeight_at_one :
    ¬ Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
  intro hs
  have hsucc : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
    (summable_pnat_iff_summable_succ (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ)))).mp hs
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) :=
    (summable_nat_add_iff 1).mp hsucc
  have hharm : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    simpa [Real.rpow_neg_one] using hnat
  exact Real.not_summable_natCast_inv hharm

/-- **Critical Phase-Transition Boundary (`β = 1`):**
there exists no normalized probability weight on `ℕ+` obeying the Gibbs KMS scaling
`w(n) = n⁻¹ * w(1)` at inverse temperature `β = 1`. -/
theorem bostConnes_no_gibbs_kms_weight_at_one :
    ¬ ∃ w : ℕ+ → ℝ, Summable w ∧ (∑' n : ℕ+, w n) = 1 ∧
      ∀ n : ℕ+, w n = ((n : ℕ) : ℝ) ^ (-(1 : ℝ)) * w 1 := by
  rintro ⟨w, hw_sum, hw_mass, hw_kms⟩
  by_cases hw1 : w 1 = 0
  · have hzero : (fun n : ℕ+ => w n) = fun _ => 0 :=
      funext fun n => by rw [hw_kms n, hw1, mul_zero]
    have hsum0 : (∑' n : ℕ+, w n) = 0 := by rw [hzero]; simp
    linarith [hsum0, hw_mass]
  · have hscaled : Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
      have hdiv := hw_sum.div_const (w 1)
      refine hdiv.congr fun n => ?_
      rw [hw_kms n, mul_div_cancel_right₀ _ hw1]
    exact not_summable_bostConnesWeight_at_one hscaled

/-- Range projection `e_n = S_n S_n^*` of the `n`-th generator in a Bost--Connes Cuntz system. -/
def cuntzRangeProj {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n : ℕ+) : Op :=
  S C n * star (S C n)

/-- Every Cuntz range projection `S_n S_n^*` is idempotent. -/
theorem cuntzRangeProj_idempotent {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n : ℕ+) :
    cuntzRangeProj C n * cuntzRangeProj C n = cuntzRangeProj C n := by
  unfold cuntzRangeProj
  calc
    (S C n * star (S C n)) * (S C n * star (S C n))
        = S C n * (star (S C n) * S C n) * star (S C n) := by simp only [mul_assoc]
    _ = S C n * 1 * star (S C n) := by rw [S_isometry C n]
    _ = S C n * star (S C n) := by simp

/-- Every Cuntz range projection `S_n S_n^*` is self-adjoint. -/
theorem cuntzRangeProj_selfAdjoint {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n : ℕ+) :
    star (cuntzRangeProj C n) = cuntzRangeProj C n := by
  unfold cuntzRangeProj
  rw [star_mul, star_star]

end EquilibriumAndBoundary

namespace Legacy

open Complex

/--
The algebraic carrier used by this finite readout owner.
-/
abbrev BostConnesAlgebra (A : Type*) [Ring A] [Algebra ℂ A] := Algebra ℂ A

/-- The Gelfand-Naimark-Segal (GNS) representation mapping for a state. -/
structure GNSRepresentation (A H : Type*) [Ring A] [Algebra ℂ A] [AddCommGroup H] [Module ℂ H] where
  pi : A →ₐ[ℂ] (H →ₗ[ℂ] H)
  vacuum : H
  cyclic : ∀ h : H, ∃ a : A, pi a vacuum = h

/-- The formal partition-function readout. -/
noncomputable def partitionFunction (β : ℂ) : ℂ :=
  riemannZeta β

/-- A scalar readout obtained from the partition-function term. -/
noncomputable def kmsState (β : ℂ) : ℂ :=
  partitionFunction β

/-- The formal critical-point parameter. -/
def criticalBeta : ℂ := 1

/-- Cyclicity of the supplied GNS representation carrier. -/
theorem cyclic_vacuum_representation_exists
    (A H : Type*) [Ring A] [Algebra ℂ A] [AddCommGroup H] [Module ℂ H]
    (rep : GNSRepresentation A H) (state_vector : H) :
    ∃ (observable : A), rep.pi observable rep.vacuum = state_vector := by
  exact rep.cyclic state_vector

/-- Evaluation of an observable on the cyclic vacuum carrier. -/
noncomputable def evaluateObservableVacuum
    (A H : Type*) [Ring A] [Algebra ℂ A] [AddCommGroup H] [Module ℂ H]
    (rep : GNSRepresentation A H) (obs : A) : H :=
  rep.pi obs rep.vacuum

/-- For `1 < β`, the legacy `partitionFunction` matches `bostConnesPartition β`. -/
theorem partitionFunction_ofReal_eq_bostConnesPartition (β : ℝ) (hβ : 1 < β) :
    partitionFunction (β : ℂ) = (InfoGeometry.Canonical.BostConnesKMS.bostConnesPartition β : ℂ) :=
  (bostConnesPartition_ofReal_eq_riemannZeta β hβ).symm

end Legacy

end InfoGeometry.Physics.BostConnes
