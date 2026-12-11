/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ProofNGramTraffic
import InfoGeometry.Routing.FiniteLogSinkhornConvergence

/-!
# Positive smoothing of empirical proof traffic

A uniform pseudocount makes every context/action cell positive. Thresholding
at the pseudocount recovers the logged support, as does taking the positive
support of the entrywise limit at zero. Balancing preserves the odds ratios
and doubly centered log table of the *smoothed* counts. This makes no claim
about preservation of within-row rankings or convergence at zero smoothing.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace InfoGeometry.LLM.ProofNGramSmoothing

open InfoGeometry.LLM.ProofNGramTraffic
open InfoGeometry.Routing.ProofNGram
open InfoGeometry.Routing.FiniteLogSinkhorn
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Spectrometry.TableBalancing
  (diagonalScale diagonalScale_pos oddsRatio diagonalScale_oddsRatio)
open InfoGeometry.Probability.BipartiteLogCoupling (interaction log_scaling_invariant)

variable {X B E : Type*} [Fintype X] [DecidableEq B] [DecidableEq E]

/-- One count per observation, including repeated visits to a context/action pair. -/
def smoothCounts (a : X → B) (f : X → E) (ε : ℝ) : TransportPlan B E :=
  fun b e => (frequency (Finset.univ.filter fun x => a x = b) f e : ℝ) + ε

/-- Smoothing fills even an entirely unobserved row or column. -/
theorem smoothCounts_pos (a : X → B) (f : X → E) {ε : ℝ} (hε : 0 < ε)
    (b : B) (e : E) : 0 < smoothCounts a f ε b e :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hε

/-- Remove the pseudocount before taking support. -/
theorem smoothCounts_tendsto (a : X → B) (f : X → E) (b : B) (e : E) :
    Tendsto (fun ε : ℝ => smoothCounts a f ε b e) (𝓝[>] (0 : ℝ))
      (𝓝 (smoothCounts a f 0 b e)) := by
  have h : Continuous (fun ε : ℝ => smoothCounts a f ε b e) :=
    continuous_const.add continuous_id
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

variable [Fintype B] [Fintype E]

section Support

variable [DecidableEq X] [Nonempty X]

/-- The raw support is exactly the set of cells strictly above the prior. -/
theorem smoothCounts_gt_prior_iff (a : X → B) (f : X → E) (ε : ℝ) (b : B) (e : E) :
    ε < smoothCounts a f ε b e ↔ e ∈ support Finset.univ a f b := by
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp (x : X) : 0 < (uniformRows X).p x := inv_pos.mpr hn
  rw [← positive_iff_recorded a f (uniformRows X) hp b e, uniform_joint_frequency,
    div_eq_mul_inv, mul_pos_iff_of_pos_right (inv_pos.mpr hn)]
  unfold smoothCounts
  constructor <;> intro h <;> linarith

/-- The positive cells of the entrywise right limit are precisely the logged actions. -/
theorem smoothCounts_limit_support (a : X → B) (f : X → E) (b : B) (e : E) {L : ℝ}
    (hL : Tendsto (fun ε : ℝ => smoothCounts a f ε b e) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    0 < L ↔ e ∈ support Finset.univ a f b := by
  rw [tendsto_nhds_unique hL (smoothCounts_tendsto a f b e)]
  exact smoothCounts_gt_prior_iff a f 0 b e

end Support

/-- Multiplicative four-cell contrasts and the Aitchison log interaction. -/
def SameContrasts (P Q : TransportPlan B E) : Prop :=
  (∀ i k j l, oddsRatio P i k j l = oddsRatio Q i k j l) ∧
    interaction (fun i j => Real.log (P i j)) = interaction (fun i j => Real.log (Q i j))

variable [Nonempty B] [Nonempty E]

/-- Positive diagonal factors cancel in both representations of the interaction. -/
theorem smoothCounts_scaled_contrasts (a : X → B) (f : X → E) {ε : ℝ} (hε : 0 < ε)
    (u : B → ℝ) (v : E → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    SameContrasts (diagonalScale u v (smoothCounts a f ε)) (smoothCounts a f ε) := by
  have hM := smoothCounts_pos a f hε
  constructor
  · exact fun i k j l => diagonalScale_oddsRatio u v (smoothCounts a f ε) i k j l
      (fun i => (hu i).ne') (fun j => (hv j).ne') (fun i j => (hM i j).ne')
  · exact log_scaling_invariant (Matrix.of (smoothCounts a f ε)) u v hM hu hv

/-- Row-normalized log-linear interpolation between the two traffic tables.
Adding a constant to either log row has no effect on the resulting policy. -/
def blend (M N : TransportPlan B E) (α : ℝ) : TransportPlan B E :=
  fun i j =>
    let w (k : E) := Real.exp ((1 - α) * Real.log (M i k) + α * Real.log (N i k))
    w j / ∑ k, w k

omit [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq E] in
/-- Every interpolated row lies in the open probability simplex. -/
theorem blend_row (M N : TransportPlan B E) (α : ℝ) (i : B) :
    (∀ j, 0 < blend M N α i j) ∧ ∑ j, blend M N α i j = 1 := by
  let w (k : E) := Real.exp ((1 - α) * Real.log (M i k) + α * Real.log (N i k))
  have hz : 0 < ∑ k, w k :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun j => div_pos (Real.exp_pos _) hz, ?_⟩
  change ∑ j, w j / (∑ k, w k) = 1
  rw [← Finset.sum_div, div_self hz.ne']

/-- Row normalization absorbs the row factor. The remaining tilt is the
column factor raised to the interpolation parameter, even for rectangular data. -/
theorem smoothCounts_blend_contrasts (a : X → B) (f : X → E) {ε : ℝ} (hε : 0 < ε)
    (u : B → ℝ) (v : E → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (α : ℝ) :
    SameContrasts (blend (smoothCounts a f ε) (diagonalScale u v (smoothCounts a f ε)) α)
      (smoothCounts a f ε) := by
  let M := smoothCounts a f ε
  let N := diagonalScale u v M
  let Z (i : B) := ∑ j, Real.exp ((1 - α) * Real.log (M i j) + α * Real.log (N i j))
  have hz (i : B) : 0 < Z i :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let r (i : B) := Real.exp (α * Real.log (u i)) / Z i
  let c (j : E) := Real.exp (α * Real.log (v j))
  have he : blend M N α = diagonalScale r c M := by
    funext i j
    have hm : 0 < M i j := smoothCounts_pos a f hε i j
    have hw : (1 - α) * Real.log (M i j) + α * Real.log (N i j) =
        α * Real.log (u i) + Real.log (M i j) + α * Real.log (v j) := by
      change (1 - α) * Real.log (M i j) + α * Real.log (u i * M i j * v j) = _
      rw [Real.log_mul (mul_pos (hu i) hm).ne' (hv j).ne', Real.log_mul (hu i).ne' hm.ne']
      ring
    change Real.exp _ / Z i = r i * M i j * c j
    rw [hw, Real.exp_add, Real.exp_add, Real.exp_log hm]
    unfold r c
    ring
  change SameContrasts (blend M N α) M
  rw [he]
  exact smoothCounts_scaled_contrasts a f hε r c
    (fun i => div_pos (Real.exp_pos _) (hz i)) (fun _ => Real.exp_pos _)

/-- Every complete rectangular Sinkhorn iteration preserves these contrasts. -/
theorem smoothCounts_iterate_contrasts (a : X → B) (f : X → E) {ε : ℝ} (hε : 0 < ε)
    (r : B → ℝ) (c : E → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (n : ℕ) :
    SameContrasts (sinkhornIterates (smoothCounts a f ε) r c n) (smoothCounts a f ε) := by
  obtain ⟨u, v, hu, hv, he⟩ := sinkhornIterates_scaling _ r c (smoothCounts_pos a f hε) hr hc n
  rw [he]
  exact smoothCounts_scaled_contrasts a f hε u v hu hv

/-- For positive targets of equal total mass the rectangular sequence converges
to a positive table with the requested marginals and the same contrasts. -/
theorem smoothCounts_convergence (a : X → B) (f : X → E) {ε : ℝ} (hε : 0 < ε)
    (r : B → ℝ) (c : E → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hmass : ∑ i, r i = ∑ j, c j) :
    ∃ P : TransportPlan B E, (∀ i j, 0 < P i j) ∧
      (∀ i, rowMass P i = r i) ∧ (∀ j, colMass P j = c j) ∧
      Tendsto (sinkhornIterates (smoothCounts a f ε) r c) atTop (𝓝 P) ∧
      SameContrasts P (smoothCounts a f ε) := by
  obtain ⟨u, v, hu, hv, hrow, hcol, ht⟩ :=
    exists_sinkhorn_limit (smoothCounts a f ε) r c (smoothCounts_pos a f hε) hr hc hmass
  exact ⟨diagonalScale u v (smoothCounts a f ε),
    diagonalScale_pos u v _ hu hv (smoothCounts_pos a f hε),
    hrow, hcol, ht, smoothCounts_scaled_contrasts a f hε u v hu hv⟩

/-- The square unit-marginal specialization agrees with the log-potential router. -/
theorem smoothCounts_log_iterate_contrasts (a f : X → B) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    SameContrasts (sinkhornMatrix n (fun i j => Real.log (smoothCounts a f ε i j)))
      (smoothCounts a f ε) := by
  have h : (fun i j => Real.exp (Real.log (smoothCounts a f ε i j))) = smoothCounts a f ε :=
    funext fun i => funext fun j => Real.exp_log (smoothCounts_pos a f hε i j)
  have he := sinkhornMatrix_eq_actualIterates (fun i j => Real.log (smoothCounts a f ε i j)) n
  rw [h] at he
  rw [he]
  exact smoothCounts_iterate_contrasts a f hε (fun _ => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) n

end InfoGeometry.LLM.ProofNGramSmoothing
