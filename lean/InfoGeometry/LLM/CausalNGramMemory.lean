/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.CliffordCantorGraphRouting

/-!
# Causal n-gram memory and sparse expert evaluation

A history includes the current token. A short history supplies all its tokens.
Each head chooses its own width and hash. Rows may be shared between heads,
or the row key can include a head identifier. A gate can inspect the hidden
state and the fetched value. No ordering or training rule for experts is assumed.
-/

open scoped BigOperators
namespace InfoGeometry.LLM.CausalNGramMemory

variable {Token H B V W : Type*}

/-- Hash a suffix in chronological order, before inspecting hidden state. -/
def address (width : H → ℕ) (key : H → List Token → B)
    (history : List Token) (h : H) : B :=
  key h (history.reverse.take (width h)).reverse

/-- Appending any continuation leaves all addresses at the cut unchanged. -/
theorem address_at_cut (width : H → ℕ) (key : H → List Token → B)
    (seen future : List Token) :
    address width key ((seen ++ future).take seen.length) = address width key seen := by
  rw [List.take_append_length]

/-- A sufficiently long suffix makes prior tokens irrelevant to the hash. -/
theorem address_of_suffix (width : H → ℕ) (key : H → List Token → B)
    (past tail : List Token) (hw : ∀ h, width h ≤ tail.length) :
    address width key (past ++ tail) = address width key tail := by
  funext h
  have ht : width h ≤ tail.reverse.length := by simpa using hw h
  simp only [address, List.reverse_append, List.take_append_of_le_length ht]

/-- Exact representability by an unrestricted decoder on the fetched tuple.
An injective table makes the joint address the only obstruction. -/
theorem decode_iff_constant_on_collisions [Nonempty W]
    (width : H → ℕ) (key : H → List Token → B) (table : B → V)
    (ht : Function.Injective table) (target : List Token → W) :
    (∃ decode : (H → V) → W,
      target = decode ∘ (fun xs => table ∘ address width key xs)) ↔
    ∀ xs ys, address width key xs = address width key ys → target xs = target ys := by
  constructor
  · rintro ⟨decode, rfl⟩ xs ys h
    simp only [Function.comp_apply, h]
  · intro hf
    apply (Function.factorsThrough_iff target).mp
    intro xs ys h
    exact hf xs ys (funext fun k => ht (congrFun h k))

section Reads
variable [Fintype H] [DecidableEq B]

/-- These are the distinct row keys for one multi-head query. -/
def footprint (a : H → B) : Finset B := Finset.univ.image a

theorem footprint_card_le (a : H → B) :
    (footprint a).card ≤ Fintype.card H :=
  Finset.card_image_le.trans_eq Finset.card_univ

theorem footprint_full_iff (a : H → B) :
    (footprint a).card = Fintype.card H ↔ Function.Injective a := by
  rw [footprint, ← Finset.card_univ, Finset.card_image_iff]
  simp

variable [AddCommMonoid V] [Module ℝ V]

/-- A residual step with one scalar coefficient per head. -/
noncomputable def injectMemory (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) : V :=
  x + ∑ h, gate h x (table (a h)) • table (a h)

/-- Reading each distinct row once requires summing all its head coefficients. -/
theorem injectMemory_grouped (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) :
    injectMemory a table gate x =
      x + ∑ b ∈ footprint a, (∑ h with a h = b, gate h x (table b)) • table b := by
  unfold injectMemory
  apply congrArg (x + ·)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := footprint a)
    (g := a) (fun h hh => Finset.mem_image_of_mem a hh)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]

omit [DecidableEq B] in
theorem injectMemory_closed (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) (hz : ∀ h, gate h x (table (a h)) = 0) :
    injectMemory a table gate x = x := by
  have off (h : H) : gate h x (table (a h)) • table (a h) = 0 := by
    rw [hz h, zero_smul]
  rw [injectMemory, Finset.sum_eq_zero (fun h _ => off h), add_zero]

/-- An offloaded copy may differ arbitrarily outside the fetched keys. -/
theorem injectMemory_eq_of_agree (a : H → B) (table cache : B → V)
    (gate : H → V → V → ℝ) (x : V)
    (hc : ∀ b ∈ footprint a, cache b = table b) :
    injectMemory a cache gate x = injectMemory a table gate x := by
  rw [injectMemory_grouped, injectMemory_grouped]
  apply congrArg (x + ·)
  exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]

open InfoGeometry.Canonical.MoE
open InfoGeometry.LLM.CliffordCantorGraphRouting

variable {Node F : Type*} {n : ℕ}

/-- Evaluating the original masked sum on the full table agrees with an
active-only expert sum on prefetched rows. The mask is chosen *after* the
memory update. The shared expert is evaluated independently of this mask. -/
theorem prefetch_active_experts (width : H → ℕ) (key : H → List Token → B)
    (seen future : List Token) (table cache : B → V) (gate : H → V → V → ℝ)
    (x : V) (R : RouterGeometry (X := V) (Node := Node) (F := F) (n := n))
    (mask : V → SparseMask n) (layer : MoELayer n V) (shared : V → V)
    (α β γ τ : ℝ) (hc : ∀ b ∈ footprint (address width key seen), cache b = table b) :
    let y := injectMemory (address width key ((seen ++ future).take seen.length)) table gate x
    let z := injectMemory (address width key seen) cache gate x
    shared y + (∑ e, maskedRoutingWeight R (mask y) α β γ τ y e • (layer.experts e).apply y) =
      shared z + ∑ e with (mask z).active e,
        routingSoftmaxWeight R α β γ τ z e • (layer.experts e).apply z := by
  dsimp only
  rw [address_at_cut, injectMemory_eq_of_agree _ table cache gate x hc]
  simp [Finset.sum_filter, maskedRoutingWeight, ite_smul]

end Reads

section Approximation
variable [Fintype H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A perturbed cache may change both the row and the gate. This bound stops
at the residual, before any possibly discontinuous routing decision. -/
theorem injectMemory_error_le (a : H → B) (table cache : B → V)
    (gate : H → V → V → ℝ) (x : V) (ε δ M : ℝ)
    (hrow : ∀ h, ‖cache (a h) - table (a h)‖ ≤ ε)
    (hsize : ∀ h, ‖table (a h)‖ ≤ M)
    (hgate : ∀ h, ‖gate h x (cache (a h))‖ ≤ 1)
    (hdelta : ∀ h, ‖gate h x (cache (a h)) - gate h x (table (a h))‖ ≤ δ) :
    ‖injectMemory a cache gate x - injectMemory a table gate x‖ ≤
      (Fintype.card H : ℝ) * (ε + δ * M) := by
  let term := fun (t : B → V) (h : H) => gate h x (t (a h)) • t (a h)
  have step (h : H) : ‖term cache h - term table h‖ ≤ ε + δ * M := by
    have splitTerm : term cache h - term table h =
        gate h x (cache (a h)) • (cache (a h) - table (a h)) +
        (gate h x (cache (a h)) - gate h x (table (a h))) • table (a h) := by
      dsimp only [term]
      rw [smul_sub, sub_smul]
      abel
    rw [splitTerm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_mul (hgate h) (hrow h) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
    · rw [norm_smul]
      exact mul_le_mul (hdelta h) (hsize h) (norm_nonneg _) ((norm_nonneg _).trans (hdelta h))
  have hd : injectMemory a cache gate x - injectMemory a table gate x =
      ∑ h, (term cache h - term table h) := by
    rw [Finset.sum_sub_distrib]
    unfold injectMemory term
    abel
  rw [hd]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun h _ => step h)

end Approximation
end InfoGeometry.LLM.CausalNGramMemory
