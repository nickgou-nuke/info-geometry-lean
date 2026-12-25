/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.LogDomainAttention
import InfoGeometry.Routing.TransportSelection

/-!
# Transport and balanced attention on the same finite table

The routing iteration starts with the Gibbs kernel at index zero. The
spectroscopic log iteration starts with a completed sweep. At temperature ε
the score S corresponds to cost −S and dimensionless log kernel S / ε.
The two conditional expectations of a feasible coupling are adjoints in
the weighted pairing supplied by the marginals.
-/

noncomputable section
namespace InfoGeometry.BalancedAttention

open Filter
open scoped Topology
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections hiding transportPolytope
open InfoGeometry.Routing.RectangularLogSinkhorn
open InfoGeometry.Thermodynamics.SinkhornBirkhoff

variable {I J : Type*} [Fintype I] [Fintype J]
variable {a : I → ℝ} {b : J → ℝ}

/-- The energy and regularized score have opposite signs, including on the
boundary of the feasible set. Their definitions use the same value at zero. -/
theorem freeEnergy_neg_score (E : RegularizationParam) (S P : TransportPlan I J) :
    freeEnergy E (fun i j => -S i j) P = -(score S P + E.eps * Routing.RectangularLogSinkhorn.entropy P) := by
  have hc : linearCost (fun i j => -S i j) P = -score S P := by
    have hterm (i : I) (j : J) : -S i j * P i j = -(P i j * S i j) := by
      rw [neg_mul, mul_comm]
    simp only [linearCost, score, hterm, Finset.sum_neg_distrib]
  have hh : Routing.RectangularLogSinkhorn.entropy P = -negEntropy P := by
    simp only [Routing.RectangularLogSinkhorn.entropy, negEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [freeEnergy, hc, hh]
  ring

/-- The equivalence also holds on a restricted family of admissible plans. -/
theorem freeEnergy_isMinOn_iff (E : RegularizationParam) (S : TransportPlan I J)
    (B : Set (TransportPlan I J)) (P : TransportPlan I J) :
    IsMinOn (freeEnergy E (fun i j => -S i j)) B P ↔
      IsMaxOn (fun Q => score S Q + E.eps * Routing.RectangularLogSinkhorn.entropy Q) B P := by
  constructor
  · intro h
    refine isMaxOn_iff.mpr fun Q hQ => ?_
    have hle := isMinOn_iff.mp h Q hQ
    rw [freeEnergy_neg_score, freeEnergy_neg_score, neg_le_neg_iff] at hle
    exact hle
  · intro h
    refine isMinOn_iff.mpr fun Q hQ => ?_
    rw [freeEnergy_neg_score, freeEnergy_neg_score, neg_le_neg_iff]
    exact isMaxOn_iff.mp h Q hQ

/-- Conditioning a coupling on either coordinate yields two stochastic
kernels with opposite transport directions and the same joint mass. -/
theorem conditional_disintegrations {P : TransportPlan I J}
    (hP : P ∈ transportPolytope a b) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∀ i j, 0 ≤ P i j / a i) ∧ (∀ i j, 0 ≤ P i j / b j) ∧
    (∀ i, ∑ j, P i j / a i = 1) ∧ (∀ j, ∑ i, P i j / b j = 1) ∧
      (∀ j, ∑ i, a i * (P i j / a i) = b j) ∧
      (∀ i, ∑ j, P i j / b j * b j = a i) ∧
      (∀ i j, a i * (P i j / a i) = P i j / b j * b j) := by
  obtain ⟨hr, htoB⟩ := conditional_laws hP ha
  obtain ⟨hcol, hc, htoA⟩ := conditional_transport P a b hP.1 hP.2.1 hP.2.2 hb
  refine ⟨fun i j => div_nonneg (hP.1 i j) (ha i).le, hcol, hr, hc, htoB, htoA,
    fun i j => ?_⟩
  rw [mul_div_cancel₀ _ (ha i).ne', div_mul_cancel₀ _ (hb j).ne']

/-- The two expectations are adjoints for the weighted finite pairings. -/
theorem conditional_weighted_adjoint {P : TransportPlan I J}
    (hP : P ∈ transportPolytope a b) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (f : I → ℝ) (g : J → ℝ) :
    (∑ i, a i * f i * (∑ j, P i j / a i * g j)) =
      ∑ j, b j * g j * (∑ i, P i j / b j * f i) := by
  obtain ⟨_, _, _, _, _, _, hpair⟩ := conditional_disintegrations hP ha hb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = a i * (P i j / a i) * (f i * g j) := by ring
    _ = _ := by
      rw [hpair i j]
      ring

variable [Nonempty I] [Nonempty J]

/-- The two actual plan sequences agree after the one-step index shift.
The finite equality does not require equal total mass. -/
theorem logSinkhornPlan_eq_iteratePlan_succ (E : RegularizationParam)
    (S : TransportPlan I J) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) :
    logSinkhornPlan (fun i j => S i j / E.eps) a b k =
      iteratePlan E.eps S a b (k + 1) :=
  (logSinkhornPlan_eq_iterate (fun i j => S i j / E.eps) a b ha hb k).trans
    (iteratePlan_eq E.eps_pos S ha hb (k + 1)).symm

/-- First take the limit in the dimensionless log iteration. Then cool the
resulting exact plans. No temperature schedule for finite runs is assumed. -/
theorem logSinkhornPlan_then_zero_temperature (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j)
    (E : ℕ → RegularizationParam) (hzero : Tendsto (fun n => (E n).eps) atTop (𝓝 0)) :
    ∃ P : ℕ → TransportPlan I J,
      (∀ n, P n ∈ transportPolytope a b ∧
        Tendsto (logSinkhornPlan (fun i j => S i j / (E n).eps) a b) atTop (𝓝 (P n))) ∧
      ∃ Q ∈ optimalFace S a b, IsMaxOn Routing.RectangularLogSinkhorn.entropy (optimalFace S a b) Q ∧
        Tendsto P atTop (𝓝 Q) := by
  obtain ⟨P, hP, hQ⟩ :=
    sinkhorn_then_zero_temperature S ha hb hm hzero (fun n => (E n).eps_pos)
  refine ⟨P, fun n => ⟨(hP n).1, ?_⟩, hQ⟩
  have hseq : logSinkhornPlan (fun i j => S i j / (E n).eps) a b =
      fun k => iteratePlan (E n).eps S a b (k + 1) :=
    funext (logSinkhornPlan_eq_iteratePlan_succ (E n) S ha hb)
  rw [hseq]
  exact (tendsto_add_atTop_iff_nat 1).mpr (hP n).2

end InfoGeometry.BalancedAttention

end
