/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.InformationGeometry.BKMMetricModularBridge
import InfoGeometry.Probability.BipartiteLogCoupling
import InfoGeometry.LLM.ProofNGramRecall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Balanced Contextual Transport, Logarithmic-Mean Displacement, and Causal Obstruction

Bridges the scalar BKM weight (`InfoGeometry.InformationGeometry.BKM.bkmWeightScalar`),
bipartite double-centering (`InfoGeometry.Probability.BipartiteLogCoupling.interaction`),
finite logarithmic-mean contextual displacement (`balanced_displacement`, `joint_displacement`),
and the causal stationary rigidity obstruction (`causal_stationary_identity`).

All theorems are kernel-checked in native Mathlib without `sorry`, `admit`, `native_decide`,
or custom axioms.
-/

namespace InfoGeometry.Routing.BalancedContext

open scoped BigOperators
open InfoGeometry.InformationGeometry.BKM
open InfoGeometry.Probability.BipartiteLogCoupling

section LogarithmicMean

/-- Scalar logarithmic mean `Λ(x, y) = (x - y) / (log x - log y)` for `x ≠ y`, and `x` at `x = y`. -/
noncomputable def logMean (x y : ℝ) : ℝ :=
  if x = y then x else (x - y) / (Real.log x - Real.log y)

@[simp]
theorem logMean_self (x : ℝ) : logMean x x = x := by
  simp [logMean]

theorem logMean_symm (x y : ℝ) : logMean x y = logMean y x := by
  unfold logMean
  by_cases h : x = y
  · subst h
    rfl
  · have hne : y ≠ x := Ne.symm h
    simp only [h, hne, ↓reduceIte]
    have h1 : x - y = -(y - x) := by ring
    have h2 : Real.log x - Real.log y = -(Real.log y - Real.log x) := by ring
    rw [h1, h2, neg_div_neg_eq]

/-- Bridge to the existing repository BKM modular weight `bkmWeightScalar`. -/
theorem logMean_eq_bkmWeightScalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logMean x y = bkmWeightScalar (-Real.log x) (-Real.log y) := by
  unfold logMean bkmWeightScalar
  by_cases h : x = y
  · subst h
    simp [Real.exp_log hx]
  · have hlog : -Real.log x ≠ -Real.log y := by
      intro heq
      apply h
      exact Real.log_injOn_pos hx hy (by linarith)
    simp only [h, hlog, ↓reduceIte, neg_neg, Real.exp_log hx, Real.exp_log hy]
    congr 1
    ring

theorem logMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < logMean x y := by
  rw [logMean_eq_bkmWeightScalar hx hy]
  exact bkmWeightScalar_pos (-Real.log x) (-Real.log y)

/-- Cellwise symmetric KL / Jeffreys integrand `p log(p/q) + q log(q/p)`. -/
noncomputable def edgeCost (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) + q * (Real.log q - Real.log p)

theorem edgeCost_eq_mul_log_diff (p q : ℝ) :
    edgeCost p q = (p - q) * (Real.log p - Real.log q) := by
  unfold edgeCost
  ring

theorem edgeCost_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 ≤ edgeCost p q := by
  rw [edgeCost_eq_mul_log_diff]
  rcases le_total p q with hpq | hqp
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpq)
      (sub_nonpos.mpr (Real.log_le_log hp hpq))
  · exact mul_nonneg (sub_nonneg.mpr hqp) (sub_nonneg.mpr (Real.log_le_log hq hqp))

theorem edgeCost_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    edgeCost p q = 0 ↔ p = q := by
  rw [edgeCost_eq_mul_log_diff, mul_eq_zero]
  constructor
  · intro h
    rcases h with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact Real.log_injOn_pos hp hq (sub_eq_zero.mp h2)
  · intro h
    subst h
    left
    ring

/-- Exact conversion between symmetric KL integrand, BKM quadratic form, and squared displacement. -/
theorem edgeCost_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    edgeCost p q = logMean p q * (Real.log p - Real.log q) ^ 2 ∧
      edgeCost p q = (p - q) ^ 2 / logMean p q := by
  have hm_pos : 0 < logMean p q := logMean_pos hp hq
  have hm_ne : logMean p q ≠ 0 := hm_pos.ne'
  by_cases h : p = q
  · subst h
    simp [edgeCost]
  · have hlog_ne : Real.log p - Real.log q ≠ 0 := by
      intro heq
      apply h
      exact Real.log_injOn_pos hp hq (sub_eq_zero.mp heq)
    have hlog_eq : logMean p q * (Real.log p - Real.log q) = p - q := by
      unfold logMean
      simp only [h, ↓reduceIte, div_mul_cancel₀ _ hlog_ne]
    constructor
    · rw [edgeCost_eq_mul_log_diff, ← hlog_eq]
      ring
    · rw [edgeCost_eq_mul_log_diff]
      calc
        (p - q) * (Real.log p - Real.log q)
            = ((p - q) * (logMean p q * (Real.log p - Real.log q))) / logMean p q := by
              field_simp [hm_ne]
        _ = (p - q) ^ 2 / logMean p q := by
              rw [hlog_eq]
              ring

end LogarithmicMean

section BalancedDisplacement

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Contextual displacement identity: when two positive finite tables `P, Q` share both
arithmetic marginals and satisfy `log(P_{ij}) - log(Q_{ij}) = U_{ij} + φ_i + ψ_j`,
the score pairing `⟨P - Q, U⟩_F` equals Jeffreys KL and both BKM logarithmic-mean forms. -/
theorem balanced_displacement (P Q U : I → J → ℝ) (φ : I → ℝ) (ψ : J → ℝ)
    (hP : ∀ i j, 0 < P i j) (hQ : ∀ i j, 0 < Q i j)
    (hrow : ∀ i, ∑ j, P i j = ∑ j, Q i j)
    (hcol : ∀ j, ∑ i, P i j = ∑ i, Q i j)
    (hansatz : ∀ i j, Real.log (P i j) - Real.log (Q i j) = U i j + φ i + ψ j) :
    (∑ i, ∑ j, (P i j - Q i j) * U i j) = (∑ i, ∑ j, edgeCost (P i j) (Q i j)) ∧
      (∑ i, ∑ j, (P i j - Q i j) * U i j) =
        (∑ i, ∑ j, logMean (P i j) (Q i j) * (Real.log (P i j) - Real.log (Q i j)) ^ 2) ∧
      (∑ i, ∑ j, (P i j - Q i j) * U i j) =
        (∑ i, ∑ j, (P i j - Q i j) ^ 2 / logMean (P i j) (Q i j)) := by
  have hphi : (∑ i, ∑ j, (P i j - Q i j) * φ i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hrow i, sub_self, zero_mul]
  have hpsi : (∑ i, ∑ j, (P i j - Q i j) * ψ j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcol j, sub_self, zero_mul]
  have hmain :
      (∑ i, ∑ j, (P i j - Q i j) * U i j) = ∑ i, ∑ j, edgeCost (P i j) (Q i j) := by
    have hadd :
        (∑ i, ∑ j, (P i j - Q i j) * (U i j + φ i + ψ j)) =
          (∑ i, ∑ j, (P i j - Q i j) * U i j) +
            (∑ i, ∑ j, (P i j - Q i j) * φ i) +
            (∑ i, ∑ j, (P i j - Q i j) * ψ j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hlog :
        (∑ i, ∑ j, (P i j - Q i j) * (U i j + φ i + ψ j)) =
          ∑ i, ∑ j, edgeCost (P i j) (Q i j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← hansatz i j, ← edgeCost_eq_mul_log_diff]
    linarith
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    exact (edgeCost_eq (hP i j) (hQ i j)).1
  · rw [hmain]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    exact (edgeCost_eq (hP i j) (hQ i j)).2

/-- Zero contextual displacement happens iff the two positive traffic tables coincide identically. -/
theorem displacement_zero_iff (P Q : I → J → ℝ)
    (hP : ∀ i j, 0 < P i j) (hQ : ∀ i j, 0 < Q i j) :
    (∑ i, ∑ j, edgeCost (P i j) (Q i j)) = 0 ↔ P = Q := by
  constructor
  · intro hsum
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, edgeCost (P i j) (Q i j) :=
      fun i _ => Finset.sum_nonneg (fun j _ => edgeCost_nonneg (hP i j) (hQ i j))
    have hrow0 := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum
    funext i j
    have hcol0 := Finset.sum_eq_zero_iff_of_nonneg
      (fun j' _ => edgeCost_nonneg (hP i j') (hQ i j')) |>.mp (hrow0 i (Finset.mem_univ i))
    exact (edgeCost_eq_zero_iff (hP i j) (hQ i j)).mp (hcol0 j (Finset.mem_univ j))
  · intro hEq
    subst hEq
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro j _
    exact (edgeCost_eq_zero_iff (hP i j) (hP i j)).mpr rfl

/-- Pairing a marginal-matched traffic difference with any score matrix `U` agrees with
pairing against its `BipartiteLogCoupling.interaction` (double-centered) component. -/
theorem joint_displacement [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    (P Q : I → J → ℝ) (U : Matrix I J ℝ)
    (hrow : ∀ i, ∑ j, P i j = ∑ j, Q i j)
    (hcol : ∀ j, ∑ i, P i j = ∑ i, Q i j) :
    (∑ i, ∑ j, (P i j - Q i j) * interaction U i j) =
      ∑ i, ∑ j, (P i j - Q i j) * U i j := by
  have hr_sum : ∀ i, ∑ j, (P i j - Q i j) = 0 := fun i => by
    rw [Finset.sum_sub_distrib, hrow i, sub_self]
  have hc_sum : ∀ j, ∑ i, (P i j - Q i j) = 0 := fun j => by
    rw [Finset.sum_sub_distrib, hcol j, sub_self]
  have hinter :
      ∀ i j, interaction U i j =
        U i j - ((Fintype.card I : ℝ)⁻¹ * ∑ i', U i' j) -
          ((Fintype.card J : ℝ)⁻¹ * ∑ j', U i j') +
          ((Fintype.card I : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ * ∑ i', ∑ j', U i' j') := by
    intro i j
    have hexpand :
        interaction U =
          U - average I * U - U * average J + average I * U * average J := by
      unfold interaction center
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    rw [hexpand]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, average,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    ring
  simp_rw [hinter]
  have hterm1 : (∑ i, ∑ j, (P i j - Q i j) * ((Fintype.card I : ℝ)⁻¹ * ∑ i', U i' j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [← Finset.sum_mul, hc_sum j, zero_mul]
  have hterm2 : (∑ i, ∑ j, (P i j - Q i j) * ((Fintype.card J : ℝ)⁻¹ * ∑ j', U i j')) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [← Finset.sum_mul, hr_sum i, zero_mul]
  have hterm3 :
      (∑ i, ∑ j, (P i j - Q i j) *
        ((Fintype.card I : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ * ∑ i', ∑ j', U i' j')) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [← Finset.sum_mul, hr_sum i, zero_mul]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end BalancedDisplacement

section CausalStationaryObstruction

/-- Causality obstructs global bistochastic/stationary transport: on a finite linearly
ordered index set `Fin n`, any nonnegative row-stochastic lower-triangular matrix `R`
(`i < j → R i j = 0`) with a strictly positive stationary vector `mᵀ R = mᵀ` must equal `I`. -/
theorem causal_stationary_identity {n : ℕ}
    (R : Fin n → Fin n → ℝ) (m : Fin n → ℝ)
    (hnonneg : ∀ i j, 0 ≤ R i j)
    (hrow : ∀ i, ∑ j, R i j = 1)
    (hcausal : ∀ i j : Fin n, i < j → R i j = 0)
    (hm_pos : ∀ i, 0 < m i)
    (hstat : ∀ j, ∑ i, m i * R i j = m j) :
    ∀ i j, R i j = if i = j then 1 else 0 := by
  have hstrict_lower : ∀ i j : Fin n, j < i → R i j = 0 := by
    intro i j hji
    let k : Fin n := j
    have hstay : ∀ a : Fin n, a ≤ k → ∑ b : Fin n, (if b ≤ k then R a b else 0) = 1 := by
      intro a hak
      calc
        ∑ b : Fin n, (if b ≤ k then R a b else 0)
            = ∑ b : Fin n, R a b := by
              refine Finset.sum_congr rfl ?_
              intro b _
              split_ifs with hbk
              · rfl
              · exact (hcausal a b (lt_of_le_of_lt hak (lt_of_not_ge hbk))).symm
        _ = 1 := hrow a
    have hsum_prefix :
        (∑ b : Fin n, if b ≤ k then m b else 0) =
          (∑ b : Fin n, if b ≤ k then ∑ a : Fin n, m a * R a b else 0) := by
      refine Finset.sum_congr rfl ?_
      intro b _
      split_ifs with hbk
      · exact (hstat b).symm
      · rfl
    have hswap :
        (∑ b : Fin n, if b ≤ k then ∑ a : Fin n, m a * R a b else 0) =
          ∑ a : Fin n, m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) := by
      calc
        (∑ b : Fin n, if b ≤ k then ∑ a : Fin n, m a * R a b else 0)
            = ∑ b : Fin n, ∑ a : Fin n, (if b ≤ k then m a * R a b else 0) := by
              refine Finset.sum_congr rfl ?_
              intro b _
              split_ifs <;> simp
        _ = ∑ a : Fin n, ∑ b : Fin n, (if b ≤ k then m a * R a b else 0) := Finset.sum_comm
        _ = ∑ a : Fin n, m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) := by
              refine Finset.sum_congr rfl ?_
              intro a _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro b _
              split_ifs <;> simp
    have hsplit :
        (∑ a : Fin n, m a * ∑ b : Fin n, (if b ≤ k then R a b else 0)) =
          (∑ a : Fin n, if a ≤ k then m a else 0) +
            ∑ a : Fin n, if k < a then m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) else 0 := by
      calc
        (∑ a : Fin n, m a * ∑ b : Fin n, (if b ≤ k then R a b else 0))
            = ∑ a : Fin n,
                ((if a ≤ k then m a else 0) +
                  if k < a then m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro a _
              by_cases hak : a ≤ k
              · have hnot : ¬ k < a := not_lt_of_ge hak
                simp only [hak, hnot, ↓reduceIte, add_zero, hstay a hak, mul_one]
              · have hka : k < a := lt_of_not_ge hak
                simp only [hak, hka, ↓reduceIte, zero_add]
        _ = (∑ a : Fin n, if a ≤ k then m a else 0) +
              ∑ a : Fin n, if k < a then m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) else 0 :=
            Finset.sum_add_distrib
    have hzero_tail :
        (∑ a : Fin n, if k < a then m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) else 0) = 0 := by
      linarith
    have hnonneg_tail : ∀ a ∈ Finset.univ,
        0 ≤ (if k < a then m a * ∑ b : Fin n, (if b ≤ k then R a b else 0) else 0) := by
      intro a _
      split_ifs
      · exact mul_nonneg (hm_pos a).le
          (Finset.sum_nonneg (fun b _ => by split_ifs <;> [exact hnonneg a b; exact le_rfl]))
      · exact le_rfl
    have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_tail).mp hzero_tail
    have hi := hzero_each i (Finset.mem_univ i)
    dsimp only [k] at hi
    simp only [hji, ↓reduceIte] at hi
    have hsum0 : (∑ b : Fin n, (if b ≤ k then R i b else 0)) = 0 := by
      rcases mul_eq_zero.mp hi with hm0 | hsum0
      · exact ((hm_pos i).ne' hm0).elim
      · exact hsum0
    have hnonneg_b : ∀ b ∈ Finset.univ, 0 ≤ (if b ≤ k then R i b else 0) := by
      intro b _
      split_ifs <;> [exact hnonneg i b; exact le_rfl]
    have hbj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_b).mp hsum0 j (Finset.mem_univ j)
    simpa [k] using hbj
  intro i j
  by_cases hij : i = j
  · subst hij
    have hrow_i := hrow i
    have hrest : ∑ b : Fin n, R i b = R i i := by
      rw [Finset.sum_eq_single i]
      · intro b _ hbi
        rcases lt_or_gt_of_ne hbi with hlt | hgt
        · exact hstrict_lower i b hlt
        · exact hcausal i b hgt
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    simp only [↓reduceIte]
    rw [← hrest, hrow_i]
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcausal i j hlt
    · exact hstrict_lower i j hgt

end CausalStationaryObstruction

end InfoGeometry.Routing.BalancedContext
