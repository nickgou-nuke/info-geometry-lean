/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.IncidenceCycleCoordinates
import InfoGeometry.Probability.BinaryAitchisonLogOdds
import InfoGeometry.Projective.AitchisonRootGrading

/-!
# From directed incidence cycles to compositions and a quadratic axis

The cycle products have the same row and column weight. Their normalization
defines a binary composition whose log odds supply the parameter of a selected
ternary composition. The two lifts have different CLR distance scales.
-/

noncomputable section
namespace InfoGeometry.Geometry.IncidenceCycleAitchison
open Matrix
open InfoGeometry.Geometry.IncidenceTripleRatio
open InfoGeometry.Geometry.IncidenceCycleCoordinates
open InfoGeometry.Probability.AitchisonFinite
open InfoGeometry.Probability.BinaryAitchisonLogOdds
open InfoGeometry.Canonical.AmariBinarySimplexBridge
open InfoGeometry.Projective.AitchisonRootGrading

attribute [local instance 100] LieRing.ofAssociativeRing

variable (C : Matrix (Fin 3) (Fin 3) ℝ)

def probability : ℝ := forward C / (forward C + reverse C)

variable (h : ∀ i j, i ≠ j → 0 < C i j)
include h in
theorem probability_mem_Ioo : probability C ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hf,hb⟩ := cycles_pos C h
  exact ⟨div_pos hf (add_pos hf hb), (div_lt_one (add_pos hf hb)).mpr
    (lt_add_of_pos_right _ hb)⟩

include h in
theorem one_sub_probability :
    1 - probability C = reverse C / (forward C + reverse C) := by
  have hs := (add_pos (cycles_pos C h).1 (cycles_pos C h).2).ne'
  rw [probability, one_sub_div hs, add_sub_cancel_left]

def composition (hp : ∀ i j, i ≠ j → 0 < C i j) : PositiveSimplex 2 :=
  binary (probability C) (probability_mem_Ioo C hp)

include h in
theorem probability_odds : probability C / (1 - probability C) = ratio C := by
  obtain ⟨hf,hb⟩ := cycles_pos C h
  have hs := (add_pos hf hb).ne'
  rw [one_sub_probability C h, probability, ratio]
  field_simp [hs, hb.ne']

include h in
theorem logit_probability : logit (probability C) = logCycle C := by
  rw [logit, probability_odds C h]
  rfl

theorem probability_eq_forward_div_det (hd : ∀ i, C i i = 0) :
    probability C = forward C / C.det := by
  rw [det_eq_cycles C hd]
  rfl

include h in
theorem polarization :
    2 * probability C - 1 = (forward C - reverse C) / (forward C + reverse C) := by
  have hs := (add_pos (cycles_pos C h).1 (cycles_pos C h).2).ne'
  rw [probability, ← mul_div_assoc, div_sub_one hs, two_mul, add_sub_add_left_eq_sub]

/-- The ordered trace contraction gives the centered binary coordinate. -/
theorem normalized_commutator {n : Type*} [Fintype n] (v α : Fin 3 → n → ℝ)
    (hi : ∀ i, dotProduct (α i) (v i) = 0)
    (hp : ∀ i j, i ≠ j → 0 < pairingMatrix v α i j) :
    (vecMulVec (v 0) (α 0) *
      (vecMulVec (v 1) (α 1) * vecMulVec (v 2) (α 2) -
       vecMulVec (v 2) (α 2) * vecMulVec (v 1) (α 1))).trace /
      (pairingMatrix v α).det = 2 * probability (pairingMatrix v α) - 1 := by
  rw [trace_commutator, det_eq_cycles _ hi, polarization _ hp]

include h in
theorem offDiagonal_pos_transpose : ∀ i j, i ≠ j → 0 < C.transpose i j :=
  fun i j hij => h j i hij.symm

include h in
theorem probability_transpose : probability C.transpose = 1 - probability C := by
  rw [probability, (transpose_cycles C).1, (transpose_cycles C).2,
    one_sub_probability C h, add_comm]

include h in
theorem negativeEntropy_transpose :
    negativeEntropy (probability C.transpose) = negativeEntropy (probability C) := by
  rw [probability_transpose C h, negativeEntropy_one_sub]

theorem composition_transpose :
    (composition C.transpose (offDiagonal_pos_transpose C h)).1 =
      ![(composition C h).1 1, (composition C h).1 0] := by
  funext i
  fin_cases i <;> simp [composition, binary, probability_transpose C h]

theorem probability_rescale (r c : Fin 3 → ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    probability (diagonal r * C * diagonal c) = probability C := by
  have hw : (∏ i, r i) * (∏ i, c i) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))
  rw [probability, (rescale_cycles C r c).1, (rescale_cycles C r c).2,
    ← mul_add, mul_div_mul_left _ _ hw, probability]

include h in
theorem offDiagonal_pos_rescale (r c : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i) :
    ∀ i j, i ≠ j → 0 < (diagonal r * C * diagonal c) i j := by
  intro i j hij
  simp only [diagonal_mul, mul_diagonal]
  exact mul_pos (mul_pos (hr i) (h i j hij)) (hc j)

theorem composition_rescale (r c : Fin 3 → ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hscaled : ∀ i j, i ≠ j → 0 < (diagonal r * C * diagonal c) i j) :
    composition (diagonal r * C * diagonal c) hscaled = composition C h := by
  apply Subtype.ext
  funext i
  simp only [composition, binary, probability_rescale C r c hr hc]

theorem clr_composition :
    clr (composition C h) (by decide) = ![logCycle C / 2, -logCycle C / 2] := by
  unfold composition
  rw [clr_binary, logit_probability C h]

theorem composition_inner (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ i j, i ≠ j → 0 < D i j) :
    InfoGeometry.Probability.AitchisonFinite.inner (composition C h)
      (composition D hD) (by decide) = logCycle C * logCycle D / 2 := by
  unfold composition
  rw [binary_inner, logit_probability C h, logit_probability D hD]

theorem composition_clr_distance_sq (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ i j, i ≠ j → 0 < D i j) :
    (∑ i : Fin 2, (clr (composition C h) (by decide) i -
      clr (composition D hD) (by decide) i) ^ 2) =
      (logCycle C - logCycle D) ^ 2 / 2 := by
  unfold composition
  rw [binary_clr_distance_sq, logit_probability C h, logit_probability D hD]

include h in
theorem incidence_axis_coordinates :
    (axisComposition (logit (probability C))).val =
      fun i : Fin 3 => ![ratio C ^ 2, ratio C, 1] i / (ratio C ^ 2 + ratio C + 1) := by
  have hp : 0 < ratio C := div_pos (cycles_pos C h).1 (cycles_pos C h).2
  rw [axisComposition_monomial_coordinates, logit_probability C h, logCycle,
    Real.exp_log hp]

include h in
theorem incidence_axis_ad (i j : Fin 3) :
    LieAlgebra.ad ℝ (Matrix (Fin 3) (Fin 3) ℝ)
      (cartan (axisComposition (logit (probability C))) (by decide)) (Matrix.single i j 1) =
        (logCycle C * (weights i - weights j)) • Matrix.single i j 1 := by
  rw [axis_ad_single, logit_probability C h]

end InfoGeometry.Geometry.IncidenceCycleAitchison
