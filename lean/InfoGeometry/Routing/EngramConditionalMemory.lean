/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.AttentionPolytope
import InfoGeometry.LLM.CausalNGramMemory
import InfoGeometry.LLM.ProofNGramRecall
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Engram Conditional Memory: Deterministic Lookup Adjoint, Causal Averaging, and Cut Stability

Connects deterministic n-gram memory lookup (`AttentionPolytope.deterministicAttention`)
to its scatter adjoint `Hᵀ X`, frozen fiber projection (`ProofNGramRecall.frozenAvg`),
the causal prefix-averaging idempotence obstruction (`online_idempotent_iff`), and
expert-cut stability under cached memory perturbation (`CausalNGramMemory.injectMemory_error_le`).

All results are established constructively over finite spaces without `sorry`, `admit`,
`native_decide`, or non-foundational axioms.
-/

namespace InfoGeometry.Routing.EngramConditionalMemory

open scoped BigOperators
open Matrix
open DeterministicArgmaxAttention
open InfoGeometry.Routing.AttentionPolytope
open InfoGeometry.LLM.CausalNGramMemory
open InfoGeometry.LLM.ProofNGramRecall

section AdjointAndFrozenProjection

variable {n m d : ℕ}

/-- Forward lookup matrix `H` is an extreme point of the rectangular attention polytope. -/
theorem deterministic_lookup_extreme (h : Fin n → Fin m) :
    deterministicAttention h ∈ (attentionPolytope n m).extremePoints ℝ :=
  deterministic_mem_extremePoints h

/-- Forward hash lookup evaluates `H * W` at `(t, k)` as `W (h t) k`. -/
theorem deterministic_lookup_mul_apply (h : Fin n → Fin m)
    (W : Matrix (Fin m) (Fin d) ℝ) (t : Fin n) (k : Fin d) :
    (deterministicAttention h * W) t k = W (h t) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h t)]
  · simp [deterministicAttention]
  · intro b _ hne
    simp [deterministicAttention, hne]
  · intro hnot
    exact (hnot (Finset.mem_univ (h t))).elim

/-- Reverse accumulation `Hᵀ * X` sums rows addressing bucket `b`. -/
theorem scatter_mul_apply (h : Fin n → Fin m)
    (X : Matrix (Fin n) (Fin d) ℝ) (b : Fin m) (k : Fin d) :
    ((deterministicAttention h)ᵀ * X) b k =
      ∑ t : Fin n with h t = b, X t k := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro t _
  by_cases ht : h t = b
  · simp [deterministicAttention, ht]
  · have hne : b ≠ h t := Ne.symm ht
    simp [deterministicAttention, ht, hne]

/-- Exact Frobenius duality `⟨H W, X⟩ = ⟨W, Hᵀ X⟩` between forward lookup and scatter accumulation. -/
theorem read_scatter_adjoint (h : Fin n → Fin m)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) :
    (∑ t : Fin n, ∑ k : Fin d, (deterministicAttention h * W) t k * X t k) =
      ∑ b : Fin m, ∑ k : Fin d, W b k * ((deterministicAttention h)ᵀ * X) b k := by
  calc
    (∑ t : Fin n, ∑ k : Fin d, (deterministicAttention h * W) t k * X t k)
        = ∑ t : Fin n, ∑ k : Fin d, W (h t) k * X t k := by
          refine Finset.sum_congr rfl ?_
          intro t _
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [deterministic_lookup_mul_apply]
    _ = ∑ t : Fin n, ∑ k : Fin d, ∑ b : Fin m,
          if h t = b then W b k * X t k else 0 := by
          refine Finset.sum_congr rfl ?_
          intro t _
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_eq_single (h t)]
          · simp
          · intro b _ hne
            simp [hne.symm]
          · intro hnot
            exact (hnot (Finset.mem_univ (h t))).elim
    _ = ∑ t : Fin n, ∑ b : Fin m, ∑ k : Fin d,
          if h t = b then W b k * X t k else 0 := by
          refine Finset.sum_congr rfl ?_
          intro t _
          exact Finset.sum_comm
    _ = ∑ b : Fin m, ∑ t : Fin n, ∑ k : Fin d,
          if h t = b then W b k * X t k else 0 := Finset.sum_comm
    _ = ∑ b : Fin m, ∑ k : Fin d, W b k * ((deterministicAttention h)ᵀ * X) b k := by
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [scatter_mul_apply, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro t _
          split_ifs <;> simp

/-- Gram matrix `Hᵀ * H` is diagonal with bucket occupation multiplicities. -/
theorem scatter_read_gram (h : Fin n → Fin m) (b₁ b₂ : Fin m) :
    ((deterministicAttention h)ᵀ * deterministicAttention h) b₁ b₂ =
      if b₁ = b₂ then ((fiberCount h b₁ : ℝ)) else 0 := by
  rw [scatter_mul_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    have hsum :
        (∑ t : Fin n with h t = b₁, deterministicAttention h t b₁) =
          ∑ _t : Fin n with h _t = b₁, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      have heq : h t = b₁ := (Finset.mem_filter.mp ht).2
      simp [deterministicAttention, heq]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [fiberCount, fiber]
  · have hsum : (∑ t : Fin n with h t = b₁, deterministicAttention h t b₂) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      have heq : h t = b₁ := (Finset.mem_filter.mp ht).2
      have hne : b₂ ≠ h t := fun h2 => hb (heq.symm.trans h2.symm)
      simp [deterministicAttention, hne]
    simp [hb, hsum]

/-- Normalizing the scatter vector `Hᵀ *ᵥ φ` by bucket counts recovers `ProofNGramRecall.frozenAvg`. -/
theorem normalized_scatter_eq_frozenAvg (h : Fin n → Fin m) (φ : Fin n → ℝ) (t : Fin n) :
    ((deterministicAttention h)ᵀ.mulVec φ (h t)) / (fiberCount h (h t) : ℝ) =
      frozenAvg h φ t := by
  unfold frozenAvg fiber fiberCount
  congr 1
  rw [Matrix.mulVec, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hs : h s = h t
  · simp [deterministicAttention, hs]
  · have hne : h t ≠ h s := Ne.symm hs
    simp [deterministicAttention, hs, hne]

end AdjointAndFrozenProjection

section CausalPrefixAveraging

variable {B : Type*} [DecidableEq B]

/-- Prefix collision fiber `{s ≤ t | h s = h t}` on finite linearly ordered tokens. -/
def causalPrefixFiber {n : ℕ} (h : Fin n → B) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun s => s ≤ t ∧ h s = h t)

/-- Causal prefix-averaging operator `A_h X t`. -/
noncomputable def onlineAvg {n : ℕ} (h : Fin n → B) (X : Fin n → ℝ) (t : Fin n) : ℝ :=
  (∑ s ∈ causalPrefixFiber h t, X s) / ((causalPrefixFiber h t).card : ℝ)

theorem self_mem_causalPrefixFiber {n : ℕ} (h : Fin n → B) (t : Fin n) :
    t ∈ causalPrefixFiber h t := by
  simp [causalPrefixFiber]

theorem causalPrefixFiber_card_pos {n : ℕ} (h : Fin n → B) (t : Fin n) :
    0 < (causalPrefixFiber h t).card :=
  Finset.card_pos.mpr ⟨t, self_mem_causalPrefixFiber h t⟩

theorem onlineAvg_nonneg {n : ℕ} (h : Fin n → B) {X : Fin n → ℝ}
    (hX : ∀ t, 0 ≤ X t) (t : Fin n) : 0 ≤ onlineAvg h X t := by
  unfold onlineAvg
  exact div_nonneg (Finset.sum_nonneg (fun s _ => hX s)) (Nat.cast_nonneg _)

theorem onlineAvg_eq_self_of_injective {n : ℕ} (h : Fin n → B)
    (hinj : Function.Injective h) (X : Fin n → ℝ) :
    onlineAvg h X = X := by
  funext t
  have hsingleton : causalPrefixFiber h t = {t} := by
    ext s
    simp only [causalPrefixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hs⟩
      exact hinj hs
    · intro hs
      subst hs
      exact ⟨le_rfl, rfl⟩
  simp [onlineAvg, hsingleton]

/-- Causal prefix averaging is idempotent on all signals iff the address map is injective. -/
theorem online_idempotent_iff {n : ℕ} (h : Fin n → B) :
    (∀ X : Fin n → ℝ, onlineAvg h (onlineAvg h X) = onlineAvg h X) ↔
      Function.Injective h := by
  constructor
  · intro hidem
    by_contra hnot
    rw [Function.not_injective_iff] at hnot
    rcases hnot with ⟨u, v, huv, hne⟩
    let fib : Finset (Fin n) := fiber h (h u)
    have hfib_nonempty : fib.Nonempty := ⟨u, self_mem_fiber h u⟩
    let t₀ : Fin n := fib.min' hfib_nonempty
    let t₂ : Fin n := fib.max' hfib_nonempty
    have ht₀_mem : t₀ ∈ fib := Finset.min'_mem fib hfib_nonempty
    have ht₂_mem : t₂ ∈ fib := Finset.max'_mem fib hfib_nonempty
    have ht₀_eq : h t₀ = h u := mem_fiber.mp ht₀_mem
    have ht₂_eq : h t₂ = h u := mem_fiber.mp ht₂_mem
    have hu_mem : u ∈ fib := self_mem_fiber h u
    have hv_mem : v ∈ fib := mem_fiber.mpr huv.symm
    have ht₀_lt : t₀ < t₂ := by
      have hmin_le_u : t₀ ≤ u := Finset.min'_le fib u hu_mem
      have hmin_le_v : t₀ ≤ v := Finset.min'_le fib v hv_mem
      have hu_le_max : u ≤ t₂ := Finset.le_max' fib u hu_mem
      have hv_le_max : v ≤ t₂ := Finset.le_max' fib v hv_mem
      rcases lt_or_gt_of_ne hne with huv_lt | hvu_lt
      · exact lt_of_le_of_lt hmin_le_u (lt_of_lt_of_le huv_lt hv_le_max)
      · exact lt_of_le_of_lt hmin_le_v (lt_of_lt_of_le hvu_lt hu_le_max)
    let X : Fin n → ℝ := fun s => if s = t₀ then 1 else 0
    have hX_nonneg : ∀ s, 0 ≤ X s := fun s => by dsimp [X]; split_ifs <;> norm_num
    have hPt₀ : causalPrefixFiber h t₀ = {t₀} := by
      ext s
      simp only [causalPrefixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hle, heq⟩
        have hs_fib : s ∈ fib := mem_fiber.mpr (heq.trans ht₀_eq)
        have ht₀_le : t₀ ≤ s := Finset.min'_le fib s hs_fib
        exact le_antisymm hle ht₀_le
      · intro hs
        subst hs
        exact ⟨le_rfl, rfl⟩
    have hval_t₀ : onlineAvg h X t₀ = 1 := by
      simp [onlineAvg, hPt₀, X]
    have ht₀_in_Pt₂ : t₀ ∈ causalPrefixFiber h t₂ := by
      simp [causalPrefixFiber, ht₀_lt.le, ht₀_eq, ht₂_eq]
    have hsum_t₂ : (∑ s ∈ causalPrefixFiber h t₂, X s) = 1 := by
      rw [Finset.sum_eq_single t₀]
      · simp [X]
      · intro s _ hs_ne
        simp [X, hs_ne]
      · intro hnot_mem
        exact (hnot_mem ht₀_in_Pt₂).elim
    let m : ℝ := ((causalPrefixFiber h t₂).card : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (causalPrefixFiber_card_pos h t₂)
    have hval_t₂ : onlineAvg h X t₂ = 1 / m := by
      dsimp [onlineAvg, m]
      rw [hsum_t₂]
    have hsub_ge :
        onlineAvg h X t₀ + onlineAvg h X t₂ ≤
          ∑ s ∈ causalPrefixFiber h t₂, onlineAvg h X s := by
      have ht₂_in_erase : t₂ ∈ (causalPrefixFiber h t₂).erase t₀ :=
        Finset.mem_erase.mpr ⟨ht₀_lt.ne', self_mem_causalPrefixFiber h t₂⟩
      have hsplit₁ :
          (∑ s ∈ causalPrefixFiber h t₂, onlineAvg h X s) =
            onlineAvg h X t₀ + ∑ s ∈ (causalPrefixFiber h t₂).erase t₀, onlineAvg h X s :=
        (Finset.add_sum_erase (causalPrefixFiber h t₂) (onlineAvg h X) ht₀_in_Pt₂).symm
      have hsplit₂ :
          (∑ s ∈ (causalPrefixFiber h t₂).erase t₀, onlineAvg h X s) =
            onlineAvg h X t₂ +
              ∑ s ∈ ((causalPrefixFiber h t₂).erase t₀).erase t₂, onlineAvg h X s :=
        (Finset.add_sum_erase ((causalPrefixFiber h t₂).erase t₀)
          (onlineAvg h X) ht₂_in_erase).symm
      have hrest_nonneg :
          0 ≤ ∑ s ∈ ((causalPrefixFiber h t₂).erase t₀).erase t₂, onlineAvg h X s :=
        Finset.sum_nonneg (fun s _ => onlineAvg_nonneg h hX_nonneg s)
      linarith
    have hgt_one : 1 < ∑ s ∈ causalPrefixFiber h t₂, onlineAvg h X s := by
      have hone_div_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
      linarith
    have hsq_gt : onlineAvg h X t₂ < onlineAvg h (onlineAvg h X) t₂ := by
      rw [hval_t₂]
      exact (div_lt_div_iff_of_pos_right hm_pos).mpr hgt_one
    have hid := congrArg (fun f => f t₂) (hidem X)
    linarith
  · intro hinj X
    rw [onlineAvg_eq_self_of_injective h hinj, onlineAvg_eq_self_of_injective h hinj]

/-- Explicit 2-token collision defect `A_h^2 e₀(1) - A_h e₀(1) = 1/4`. -/
theorem onlineAvg_two_token_defect :
    let h : Fin 2 → Fin 1 := fun _ => 0
    let e₀ : Fin 2 → ℝ := fun t => if t = 0 then 1 else 0
    onlineAvg h (onlineAvg h e₀) 1 - onlineAvg h e₀ 1 = (1 / 4 : ℝ) := by
  intro h e₀
  have hP0 : causalPrefixFiber h 0 = {0} := by
    ext s
    fin_cases s <;> simp [causalPrefixFiber, h]
  have hP1 : causalPrefixFiber h 1 = {0, 1} := by
    ext s
    fin_cases s <;> simp [causalPrefixFiber, h]
  have hv0 : onlineAvg h e₀ 0 = 1 := by
    simp [onlineAvg, hP0, e₀]
  have hv1 : onlineAvg h e₀ 1 = (1 / 2 : ℝ) := by
    simp [onlineAvg, hP1, e₀]
  have hv12 : onlineAvg h (onlineAvg h e₀) 1 = (3 / 4 : ℝ) := by
    change (∑ s ∈ causalPrefixFiber h 1, onlineAvg h e₀ s) /
        ((causalPrefixFiber h 1).card : ℝ) = (3 / 4 : ℝ)
    rw [hP1, Finset.sum_pair (by decide), hv0, hv1]
    simp only [Finset.card_insert_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.card_singleton]
    norm_num
  rw [hv12, hv1]
  norm_num

end CausalPrefixAveraging

section CachedCutStability

/-- When an approximate memory cache preserves bounded residual perturbations via
`CausalNGramMemory.injectMemory_error_le`, a margin above `2 * L * |H| * (ε + δ * M)` preserves
the active top-k router separation between `S` and `Sᶜ`. -/
theorem cache_preserves_cut
    {H B E V : Type*} [Fintype H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : H → B) (table cache : B → V) (gate : H → V → V → ℝ)
    (score : E → V → ℝ) (x : V) (L ε δ M : ℝ) (S : Finset E)
    (hL : 0 ≤ L)
    (hlip : ∀ e y z, |score e y - score e z| ≤ L * ‖y - z‖)
    (hrow : ∀ h, ‖cache (a h) - table (a h)‖ ≤ ε)
    (hsize : ∀ h, ‖table (a h)‖ ≤ M)
    (hgate : ∀ h, ‖gate h x (cache (a h))‖ ≤ 1)
    (hdelta : ∀ h, ‖gate h x (cache (a h)) - gate h x (table (a h))‖ ≤ δ)
    (hmargin : ∀ i ∈ S, ∀ j ∉ S,
      2 * L * (Fintype.card H : ℝ) * (ε + δ * M) <
        score i (x + injectMemory a table gate x) -
          score j (x + injectMemory a table gate x)) :
    ∀ i ∈ S, ∀ j ∉ S,
      score j (x + injectMemory a cache gate x) <
        score i (x + injectMemory a cache gate x) := by
  intro i hi j hj
  let x₀ : V := x + injectMemory a table gate x
  let x₁ : V := x + injectMemory a cache gate x
  have herr : ‖x₁ - x₀‖ ≤ (Fintype.card H : ℝ) * (ε + δ * M) := by
    have hdiff : x₁ - x₀ = injectMemory a cache gate x - injectMemory a table gate x := by
      dsimp [x₁, x₀]
      abel
    rw [hdiff]
    exact injectMemory_error_le a table cache gate x ε δ M hrow hsize hgate hdelta
  have hi_err : |score i x₀ - score i x₁| ≤ L * ((Fintype.card H : ℝ) * (ε + δ * M)) :=
    (hlip i x₀ x₁).trans (by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left herr hL)
  have hj_err : |score j x₁ - score j x₀| ≤ L * ((Fintype.card H : ℝ) * (ε + δ * M)) :=
    (hlip j x₁ x₀).trans (mul_le_mul_of_nonneg_left herr hL)
  have hi_low : score i x₀ - L * ((Fintype.card H : ℝ) * (ε + δ * M)) ≤ score i x₁ := by
    have h := (abs_le.mp hi_err).2
    linarith
  have hj_high : score j x₁ ≤ score j x₀ + L * ((Fintype.card H : ℝ) * (ε + δ * M)) := by
    have h := (abs_le.mp hj_err).2
    linarith
  have hm := hmargin i hi j hj
  dsimp [x₁, x₀] at hi_low hj_high ⊢
  linarith

end CachedCutStability

end InfoGeometry.Routing.EngramConditionalMemory
