/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Convex.ExtendedFenchel
import InfoGeometry.GrandCanonical.Core
import Mathlib.Analysis.Convex.Deriv

/-! # Effective domain of the finite grand-canonical Fenchel dual

At fixed chemical potential, the interval of negative shifted energies gives
the exact effective domain of the conjugate in the inverse-temperature
coordinate. Both endpoints belong to the domain, including when they coincide.
-/

noncomputable section

namespace InfoGeometry.GrandCanonical

open InfoGeometry.Convex

variable {α : Type*} [Fintype α] [Nonempty α]

private theorem potentialGC_le_log_card_add_of_le
    (p : GrandCanonicalTwoParam α) (β μ b : ℝ)
    (h : ∀ x, -β * shiftedEnergy p μ x ≤ b) :
    potentialGC p β μ ≤ Real.log (Fintype.card α) + b := by
  have hcard : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp (partitionGC_pos p β μ)).mpr
  rw [Real.exp_add, Real.exp_log hcard]
  unfold partitionGC
  calc
    (∑ x : α, Real.exp (-β * shiftedEnergy p μ x)) ≤ ∑ _ : α, Real.exp b :=
      Finset.sum_le_sum (fun x _ => Real.exp_le_exp.mpr (h x))
    _ = (Fintype.card α : ℝ) * Real.exp b := by simp

private theorem nonpos_of_nonneg_mul_le (d c : ℝ)
    (h : ∀ t ≥ 0, t * d ≤ c) : d ≤ 0 := by
  by_contra! hd
  have hn : 0 ≤ max c 0 + 1 := by linarith [le_max_right c 0]
  have hb := h ((max c 0 + 1) / d) (div_nonneg hn hd.le)
  rw [div_mul_cancel₀ _ hd.ne'] at hb
  linarith [le_max_left c 0]

/-- The conjugate at slope `η` is finite exactly when `η` lies between two
values of the negative shifted energy. -/
theorem potentialGC_extendedFenchelConj_ne_top_iff
    (p : GrandCanonicalTwoParam α) (μ η : ℝ) :
    extendedFenchelConj (fun β => (potentialGC p β μ : EReal))
      (η • ContinuousLinearMap.id ℝ ℝ) ≠ ⊤ ↔
        ∃ x y : α, -shiftedEnergy p μ x ≤ η ∧ η ≤ -shiftedEnergy p μ y := by
  classical
  let f : ℝ → EReal := fun β => potentialGC p β μ
  let ℓ : DualSpace ℝ := η • ContinuousLinearMap.id ℝ ℝ
  let D := extendedFenchelConj f ℓ
  change D ≠ ⊤ ↔ _
  constructor
  · intro hD
    let S := (Finset.univ : Finset α).image (fun x => -shiftedEnergy p μ x)
    have hS : S.Nonempty := Finset.univ_nonempty.image _
    let lo := S.min' hS
    let hi := S.max' hS
    have hmem (x : α) : -shiftedEnergy p μ x ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hl (x : α) : lo ≤ -shiftedEnergy p μ x := Finset.min'_le _ _ (hmem x)
    have hu (x : α) : -shiftedEnergy p μ x ≤ hi := Finset.le_max' _ _ (hmem x)
    have hupper (β : ℝ) : η * β - potentialGC p β μ ≤ D.toReal := by
      have h := (extendedFenchelConj_le_iff f ℓ (D.toReal : EReal)).mp
        (EReal.le_coe_toReal hD) β
      exact EReal.coe_le_coe_iff.mp h
    have hlo : lo ≤ η := by
      apply sub_nonpos.mp
      apply nonpos_of_nonneg_mul_le (c := D.toReal + Real.log (Fintype.card α))
      intro t ht
      have hb := potentialGC_le_log_card_add_of_le p (-t) μ ((-t) * lo) (fun x => by
        simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonpos_left (hl x) (neg_nonpos.mpr ht))
      nlinarith only [hupper (-t), hb]
    have hhi : η ≤ hi := by
      apply sub_nonpos.mp
      apply nonpos_of_nonneg_mul_le (c := D.toReal + Real.log (Fintype.card α))
      intro t ht
      have hb := potentialGC_le_log_card_add_of_le p t μ (t * hi) (fun x => by
        simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left (hu x) ht)
      nlinarith only [hupper t, hb]
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    exact ⟨x, y, hx.symm ▸ hlo, hy.symm ▸ hhi⟩
  · rintro ⟨x, y, hx, hy⟩
    apply extendedFenchelConj_ne_top_of_bound f ℓ 0
    intro β
    have hlower (z : α) : β * (-shiftedEnergy p μ z) ≤ potentialGC p β μ := by
      apply (Real.le_log_iff_exp_le (partitionGC_pos p β μ)).mpr
      rw [mul_neg, ← neg_mul]
      exact Finset.single_le_sum (fun z _ => (Real.exp_pos (-β * shiftedEnergy p μ z)).le)
        (Finset.mem_univ z)
    have h : η * β ≤ potentialGC p β μ := by
      rcases le_total 0 β with hβ | hβ
      · rw [mul_comm η β]
        exact (mul_le_mul_of_nonneg_left hy hβ).trans (hlower y)
      · rw [mul_comm η β]
        exact (mul_le_mul_of_nonpos_left hx hβ).trans (hlower x)
    exact EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr h)

/-- No real-valued function supplies a global Fenchel upper bound for a finite
grand-canonical potential on the full dual line. -/
theorem potentialGC_no_total_real_dual
    (p : GrandCanonicalTwoParam α) (μ : ℝ) :
    ¬ ∃ φ : ℝ → ℝ, ∀ β η, β * η ≤ potentialGC p β μ + φ η := by
  rintro ⟨φ, hφ⟩
  let b := ∑ x : α, |shiftedEnergy p μ x|
  let η := b + 1
  have hD : extendedFenchelConj (fun β => (potentialGC p β μ : EReal))
      (η • ContinuousLinearMap.id ℝ ℝ) ≠ ⊤ := by
    apply extendedFenchelConj_ne_top_of_bound _ _ (φ η)
    intro β
    apply EReal.coe_le_coe_iff.mpr
    change η * β - potentialGC p β μ ≤ φ η
    linarith only [hφ β η, mul_comm η β]
  obtain ⟨_, y, _, hy⟩ := (potentialGC_extendedFenchelConj_ne_top_iff p μ η).mp hD
  have hs : -shiftedEnergy p μ y ≤ b :=
    (neg_le_abs _).trans (Finset.single_le_sum (fun x _ => abs_nonneg (shiftedEnergy p μ x))
      (Finset.mem_univ y))
  exact (not_le_of_gt (lt_add_one b)) (hy.trans hs)

/-- At a Gibbs mean coordinate, the Fenchel supremum is attained at the
temperature that produces that mean. The negative sign comes from the
Boltzmann exponent in the inverse-temperature coordinate. -/
theorem potentialGC_fenchel_contact (p : GrandCanonicalTwoParam α) (β μ : ℝ) :
    let η := -meanShift p β μ
    extendedFenchelConj (fun t => (potentialGC p t μ : EReal))
      (η • ContinuousLinearMap.id ℝ ℝ) =
        ((η * β - potentialGC p β μ : ℝ) : EReal) := by
  intro η
  let f : ℝ → ℝ := fun t => potentialGC p t μ
  let ℓ : DualSpace ℝ := η • ContinuousLinearMap.id ℝ ℝ
  have hd (t : ℝ) : HasDerivAt f (-meanShift p t μ) t :=
    hasDerivAt_potentialGC_beta p t μ
  have hconv : ConvexOn ℝ Set.univ f := by
    apply convexOn_univ_of_deriv2_nonneg (fun t => (hd t).differentiableAt)
    · rw [show deriv f = fun t => -meanShift p t μ from funext fun t => (hd t).deriv]
      simp_rw [meanShift_eq_firstShift_div_partition]
      intro t
      exact (((hasDerivAt_firstShiftUnnormalized_beta p t μ).div
        (hasDerivAt_partitionGC_beta p t μ) (partitionGC_pos p t μ).ne').neg).differentiableAt
    · intro t
      change 0 ≤ deriv (fun u => deriv (fun s => potentialGC p s μ) u) t
      rw [potentialGC_hessian_beta_beta]
      exact varianceShift_nonneg p t μ
  have hsupport (t : ℝ) : η * t - f t ≤ η * β - f β := by
    rcases lt_trichotomy β t with ht | rfl | ht
    · have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ β) (Set.mem_univ t) ht (hd β)
      change η ≤ slope f β t at h
      rw [slope_def_field] at h
      have h' := (le_div_iff₀ (sub_pos.mpr ht)).mp h
      linarith only [h']
    · exact le_rfl
    · have h := hconv.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ β) ht (hd β)
      change slope f t β ≤ η at h
      rw [slope_def_field] at h
      have h' := (div_le_iff₀ (sub_pos.mpr ht)).mp h
      linarith only [h']
  change extendedFenchelConj (fun t => (f t : EReal)) ℓ = _
  apply le_antisymm
  · apply (extendedFenchelConj_le_iff _ _ _).mpr
    intro t
    exact EReal.coe_le_coe_iff.mpr (hsupport t)
  · exact le_sSup (s := extendedFenchelSet (fun t => (f t : EReal)) ℓ) ⟨β, rfl⟩

/-- Extended-real Fenchel gap in the inverse-temperature coordinate. -/
def potentialGCFenchelGap (p : GrandCanonicalTwoParam α) (β μ η : ℝ) : EReal :=
  (potentialGC p β μ : EReal) +
    extendedFenchelConj (fun t => (potentialGC p t μ : EReal))
      (η • ContinuousLinearMap.id ℝ ℝ) - ((η * β : ℝ) : EReal)

omit [Nonempty α] in
theorem potentialGCFenchelGap_nonneg (p : GrandCanonicalTwoParam α) (β μ η : ℝ) :
    0 ≤ potentialGCFenchelGap p β μ η := by
  unfold potentialGCFenchelGap
  apply (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top (η * β)))
    (Or.inr (EReal.coe_ne_bot (η * β)))).mpr
  exact extendedFenchelYoung (fun t => (potentialGC p t μ : EReal))
    (η • ContinuousLinearMap.id ℝ ℝ) β
    (EReal.coe_ne_bot (potentialGC p β μ)) (EReal.coe_ne_top (potentialGC p β μ))

theorem potentialGCFenchelGap_eq_zero_at_contact
    (p : GrandCanonicalTwoParam α) (β μ : ℝ) :
    potentialGCFenchelGap p β μ (-meanShift p β μ) = 0 := by
  unfold potentialGCFenchelGap
  rw [potentialGC_fenchel_contact, ← EReal.coe_add, ← EReal.coe_sub]
  simp only [add_sub_cancel, sub_self, EReal.coe_zero]

/-- Shannon entropy of the finite grand-canonical Gibbs distribution. -/
def gibbsEntropyGC (p : GrandCanonicalTwoParam α) (β μ : ℝ) : ℝ :=
  -∑ x, gibbsWeightGC p β μ x * Real.log (gibbsWeightGC p β μ x)

theorem gibbsEntropyGC_eq_potential_add_meanShift
    (p : GrandCanonicalTwoParam α) (β μ : ℝ) :
    gibbsEntropyGC p β μ = potentialGC p β μ + β * meanShift p β μ := by
  have hlog (x : α) : Real.log (gibbsWeightGC p β μ x) =
      -β * shiftedEnergy p μ x - potentialGC p β μ := by
    unfold gibbsWeightGC potentialGC
    rw [Real.log_div (Real.exp_pos _).ne' (partitionGC_pos p β μ).ne', Real.log_exp]
  unfold gibbsEntropyGC
  rw [← Finset.sum_neg_distrib]
  calc
    _ = ∑ x : α, (β * (gibbsWeightGC p β μ x * shiftedEnergy p μ x) +
        potentialGC p β μ * gibbsWeightGC p β μ x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hlog]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        gibbsWeightGC_sum_one, mul_one]
      exact add_comm _ _

/-- At the Gibbs mean, the conjugate is the negative entropy of the actual
normalized Gibbs distribution. -/
theorem potentialGC_fenchelConj_at_mean_eq_neg_gibbsEntropy
    (p : GrandCanonicalTwoParam α) (β μ : ℝ) :
    extendedFenchelConj (fun t => (potentialGC p t μ : EReal))
        ((-meanShift p β μ) • ContinuousLinearMap.id ℝ ℝ) =
      ((-gibbsEntropyGC p β μ : ℝ) : EReal) := by
  rw [potentialGC_fenchel_contact, gibbsEntropyGC_eq_potential_add_meanShift]
  congr 1
  ring

end InfoGeometry.GrandCanonical
