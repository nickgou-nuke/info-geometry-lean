/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeEchoVonMangoldt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace InfoGeometry.Canonical.PrimeCavityEnsembleLegendre
open PrimeDrumScatteringAndConvexGenerator
open Filter Set
open scoped BigOperators Topology

structure CavityEnsemble where
  primes : Finset ℕ
  prime_mem : ∀ p ∈ primes, Nat.Prime p
  nonempty : primes.Nonempty

namespace CavityEnsemble
variable (P : CavityEnsemble)

def potential (t : ℝ) : ℝ := ∑ p ∈ P.primes, primeCavityLogPotential p t
def mean (t : ℝ) : ℝ := ∑ p ∈ P.primes, primeCavityFirstDeriv p t
def hessian (t : ℝ) : ℝ := ∑ p ∈ P.primes, primeCavityGeneratorDensity p t

theorem prime_gt_one {p : ℕ} (hp : p ∈ P.primes) : 1 < (p : ℝ) := by
  exact_mod_cast (P.prime_mem p hp).one_lt

theorem potential_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.potential (P.mean t) t := by
  unfold potential mean
  apply HasDerivAt.fun_sum
  intro p hp
  exact primeCavityLogPotential_hasDerivAt (P.prime_gt_one hp) ht

theorem mean_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.mean (P.hessian t) t := by
  unfold mean hessian
  apply HasDerivAt.fun_sum
  intro p hp
  exact (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hp) ht).1

theorem hessian_pos {t : ℝ} (ht : 0 < t) : 0 < P.hessian t := by
  unfold hessian
  exact Finset.sum_pos (fun p hp =>
    (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hp) ht).2) P.nonempty

theorem mean_strictMono : StrictMonoOn P.mean (Ioi 0) := by
  intro x hx y hy hxy
  unfold mean
  exact Finset.sum_lt_sum_of_nonempty P.nonempty
    (fun p hp => primeCavityFirstDeriv_strictMonoOn (P.prime_gt_one hp) hx hy hxy)

theorem potential_strictConvex : StrictConvexOn ℝ (Ioi 0) P.potential := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
  · intro x hx
    exact (P.potential_derivative hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(P.potential_derivative hx).deriv, (P.potential_derivative hy).deriv]
    exact P.mean_strictMono hx hy hxy

theorem hessian_continuousAt {t : ℝ} (ht : 0 < t) : ContinuousAt P.hessian t := by
  unfold hessian
  have hsingle (p : ℕ) (hp : p ∈ P.primes) :
      ContinuousAt (primeCavityGeneratorDensity p) t := by
    have hp1 := P.prime_gt_one hp
    have hp0 : 0 < (p:ℝ) := lt_trans zero_lt_one hp1
    have hc : Continuous (fun x : ℝ => (p:ℝ)^x) := by
      have he : (fun x : ℝ => (p:ℝ)^x) = fun x => Real.exp (x * Real.log p) := by
        funext x
        rw [Real.rpow_def_of_pos hp0]
        congr 1 <;> ring
      rw [he]
      exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
    unfold primeCavityGeneratorDensity
    exact (continuousAt_const.mul hc.continuousAt).div
      ((hc.continuousAt.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (sub_pos.mpr (Real.one_lt_rpow hp1 ht)).ne')
  have hsum (S : Finset ℕ) (hS : S ⊆ P.primes) :
      ContinuousAt (fun x : ℝ => ∑ p ∈ S, primeCavityGeneratorDensity p x) t := by
    induction S using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t)
    | @insert p S hp ih =>
      simp only [Finset.sum_insert hp]
      exact (hsingle p (hS (Finset.mem_insert_self p S))).add
        (ih (fun q hq => hS (Finset.mem_insert_of_mem hq)))
  exact hsum P.primes (fun _ h => h)

theorem tangent_support {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    P.potential t + P.mean t * (x-t) ≤ P.potential x := by
  have hc : ContinuousOn P.potential (Ioi 0) := fun z hz =>
    (P.potential_derivative hz).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ P.potential (Ioi 0) := fun z hz =>
    (P.potential_derivative hz).differentiableAt.differentiableWithinAt
  rcases lt_trichotomy t x with h | h | h
  · obtain ⟨z,hz,hder⟩ := exists_deriv_eq_slope P.potential h
      (hc.mono (fun _ hz => lt_of_lt_of_le ht hz.1))
      (hd.mono (fun _ hz => lt_trans ht hz.1))
    have hz0 : 0 < z := lt_trans ht hz.1
    rw [(P.potential_derivative hz0).deriv] at hder
    have hm := (P.mean_strictMono ht hz0 hz.1).le
    rw [hder] at hm
    have hi := (le_div_iff₀ (sub_pos.mpr h)).mp hm
    linarith
  · rw [h]; simp
  · obtain ⟨z,hz,hder⟩ := exists_deriv_eq_slope P.potential h
      (hc.mono (fun _ hz => lt_of_lt_of_le hx hz.1))
      (hd.mono (fun _ hz => lt_trans hx hz.1))
    have hz0 : 0 < z := lt_trans hx hz.1
    rw [(P.potential_derivative hz0).deriv] at hder
    have hm := (P.mean_strictMono hz0 ht hz.2).le
    rw [hder] at hm
    have hi := (div_le_iff₀ (sub_pos.mpr h)).mp hm
    nlinarith

def dualValue (t : ℝ) : ℝ := t * P.mean t - P.potential t

theorem fenchel_maximum {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    x * P.mean t - P.potential x ≤ P.dualValue t := by
  unfold dualValue
  have hh := P.tangent_support ht hx
  linarith

theorem fenchel_sup {t : ℝ} (ht : 0 < t) :
    sSup ((fun x => x * P.mean t - P.potential x) '' Ioi 0) = P.dualValue t := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact P.fenchel_maximum ht hx

def inverseMean : ℝ → ℝ := Function.invFunOn P.mean (Ioi 0)

theorem inverse_mean {t : ℝ} (ht : 0 < t) : P.inverseMean (P.mean t) = t :=
  P.mean_strictMono.injOn.leftInvOn_invFunOn ht

theorem mean_strictDeriv {t : ℝ} (ht : 0 < t) :
    HasStrictDerivAt P.mean (P.hessian t) t := by
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt _ (P.hessian_continuousAt ht)
  filter_upwards [lt_mem_nhds ht] with x hx
  exact P.mean_derivative hx

theorem inverse_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.inverseMean (P.hessian t)⁻¹ (P.mean t) := by
  apply ((P.mean_strictDeriv ht).to_local_left_inverse (ne_of_gt (P.hessian_pos ht)) ?_).hasDerivAt
  filter_upwards [lt_mem_nhds ht] with x hx
  exact P.inverse_mean hx

def dualPotential (η : ℝ) : ℝ := η * P.inverseMean η - P.potential (P.inverseMean η)

theorem dual_at_mean {t : ℝ} (ht : 0 < t) : P.dualPotential (P.mean t) = P.dualValue t := by
  unfold dualPotential dualValue
  rw [P.inverse_mean ht, mul_comm]

theorem dual_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.dualPotential t (P.mean t) := by
  have hi := P.inverse_derivative ht
  have ht' : 0 < P.inverseMean (P.mean t) := by rwa [P.inverse_mean ht]
  have hp := (P.potential_derivative ht').comp (P.mean t) hi
  rw [P.inverse_mean ht] at hp
  have hh := ((hasDerivAt_id (P.mean t)).mul hi).sub hp
  convert hh using 1
  · rfl
  change t = 1 * P.inverseMean (P.mean t) + P.mean t * (P.hessian t)⁻¹ -
    P.mean t * (P.hessian t)⁻¹
  rw [P.inverse_mean ht]
  ring

theorem eventually_at_mean {t : ℝ} (ht : 0 < t) {Q : ℝ → Prop}
    (h : ∀ s, 0 < s → Q (P.mean s)) : ∀ᶠ η in 𝓝 (P.mean t), Q η := by
  rw [← (P.mean_strictDeriv ht).map_nhds_eq (ne_of_gt (P.hessian_pos ht))]
  apply Filter.eventually_map.2
  filter_upwards [lt_mem_nhds ht] with x hx
  exact h x hx

theorem dual_second_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv P.dualPotential) (P.hessian t)⁻¹ (P.mean t) := by
  apply (P.inverse_derivative ht).congr_of_eventuallyEq
  apply P.eventually_at_mean ht
  intro s hs
  rw [P.inverse_mean hs, (P.dual_derivative hs).deriv]

theorem dual_hessian_inverse {t : ℝ} (ht : 0 < t) :
    deriv (deriv P.dualPotential) (P.mean t) = (P.hessian t)⁻¹ :=
  (P.dual_second_derivative ht).deriv

theorem dual_log_hessian_neg {t : ℝ} (ht : 0 < t) :
    Real.log (deriv (deriv P.dualPotential) (P.mean t)) = -Real.log (P.hessian t) := by
  rw [P.dual_hessian_inverse ht, Real.log_inv]

end CavityEnsemble
end InfoGeometry.Canonical.PrimeCavityEnsembleLegendre
