/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.BipolarApolloniusReflectionMetric
import InfoGeometry.Probability.BinaryAitchisonLogOdds

/-!
# Apollonius levels and binary compositions

Normalizing the two distances defines a composition on the twice-punctured
plane. The CLR distance on these compositions forgets the phase of the
complex ratio. Its pullback identifies all points of each Apollonius level.
-/

noncomputable section

namespace InfoGeometry.Analysis.ApolloniusAitchison

open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Analysis.BipolarApolloniusReflectionMetric
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
open InfoGeometry.Canonical.AmariBinarySimplexBridge
  (logit logit_one_sub logistic_logit)
open InfoGeometry.Probability.AitchisonFinite
open InfoGeometry.Probability.BinaryAitchisonLogOdds

/-- The normalized distance to the first focus. -/
def probability (s : ℂ) : ℝ := ‖s‖ / (‖s‖ + ‖1 - s‖)

theorem probability_mem_Ioo {s : ℂ} (hs : s ∈ punctured01) :
    probability s ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha := norm_pos_iff.mpr hs.1
  have hb := norm_pos_iff.mpr (one_sub_ne_zero_of_mem hs)
  exact ⟨div_pos ha (add_pos ha hb),
    (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right _ hb)⟩

theorem one_sub_probability {s : ℂ} (hs : s ∈ punctured01) :
    1 - probability s = ‖1 - s‖ / (‖s‖ + ‖1 - s‖) := by
  have hsum := add_pos (norm_pos_iff.mpr hs.1)
    (norm_pos_iff.mpr (one_sub_ne_zero_of_mem hs))
  unfold probability
  field_simp [hsum.ne']
  ring

theorem probability_odds {s : ℂ} (hs : s ∈ punctured01) :
    probability s / (1 - probability s) = ‖s‖ / ‖1 - s‖ := by
  have hb := norm_pos_iff.mpr (one_sub_ne_zero_of_mem hs)
  have hsum := add_pos (norm_pos_iff.mpr hs.1) hb
  rw [one_sub_probability hs, probability]
  field_simp [hsum.ne', hb.ne']

/-- Binary log odds recover the radial component of the complex logarithm. -/
theorem logit_probability {s : ℂ} (hs : s ∈ punctured01) :
    logit (probability s) = eta s := by
  rw [logit, probability_odds hs, eta_eq_log_norm_ratio]

def composition (s : ℂ) (hs : s ∈ punctured01) : PositiveSimplex 2 :=
  binary (probability s) (probability_mem_Ioo hs)

theorem clr_composition {s : ℂ} (hs : s ∈ punctured01) :
    clr (composition s hs) (by decide) = ![eta s / 2, -eta s / 2] := by
  unfold composition
  rw [clr_binary, logit_probability hs]

theorem composition_inner {s t : ℂ} (hs : s ∈ punctured01) (ht : t ∈ punctured01) :
    InfoGeometry.Probability.AitchisonFinite.inner (composition s hs) (composition t ht)
      (by decide) = eta s * eta t / 2 := by
  unfold composition
  rw [binary_inner, logit_probability hs, logit_probability ht]

/-- This separation on the plane vanishes along Apollonius levels. -/
theorem composition_clr_distance_sq {s t : ℂ} (hs : s ∈ punctured01) (ht : t ∈ punctured01) :
    (∑ i : Fin 2, (clr (composition s hs) (by decide) i -
      clr (composition t ht) (by decide) i) ^ 2) = (eta s - eta t) ^ 2 / 2 := by
  unfold composition
  rw [binary_clr_distance_sq, logit_probability hs, logit_probability ht]

theorem composition_eq_iff_eta {s t : ℂ} (hs : s ∈ punctured01) (ht : t ∈ punctured01) :
    composition s hs = composition t ht ↔ eta s = eta t := by
  constructor
  · intro he
    have hp : probability s = probability t :=
      congrArg (fun p : PositiveSimplex 2 => p.val 0) he
    rw [← logit_probability hs, ← logit_probability ht, hp]
  · intro he
    have hp : probability s = probability t := by
      rw [← logistic_logit (probability_mem_Ioo hs),
        ← logistic_logit (probability_mem_Ioo ht), logit_probability hs,
        logit_probability ht, he]
    apply Subtype.ext
    change ![probability s, 1 - probability s] = ![probability t, 1 - probability t]
    rw [hp]

/-- The full fibre is characterized by equality of distance ratios. -/
theorem composition_eq_iff_apollonius {s t : ℂ}
    (hs : s ∈ punctured01) (ht : t ∈ punctured01) :
    composition s hs = composition t ht ↔ ‖s‖ / ‖1 - s‖ = ‖t‖ / ‖1 - t‖ := by
  have hpos : 0 < ‖t‖ / ‖1 - t‖ :=
    div_pos (norm_pos_iff.mpr ht.1) (norm_pos_iff.mpr (one_sub_ne_zero_of_mem ht))
  rw [composition_eq_iff_eta hs ht, eta_eq_iff_apollonius hs,
    eta_eq_log_norm_ratio t, Real.exp_log hpos, div_eq_iff (norm_ne_zero_iff.mpr
      (one_sub_ne_zero_of_mem hs))]

theorem mirror_mem {s : ℂ} (hs : s ∈ punctured01) : mirror s ∈ punctured01 := by
  unfold mirror
  apply one_sub_mem_punctured01
  constructor
  · intro h
    apply hs.1
    simpa using congrArg (starRingEnd ℂ) h
  · intro h
    apply hs.2
    simpa using congrArg (starRingEnd ℂ) h

theorem probability_mirror {s : ℂ} (hs : s ∈ punctured01) :
    probability (mirror s) = 1 - probability s := by
  have hc : 1 - probability s ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := probability_mem_Ioo hs
    exact ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩
  rw [← logistic_logit (probability_mem_Ioo (mirror_mem hs)), ← logistic_logit hc,
    logit_probability (mirror_mem hs), logit_one_sub (probability_mem_Ioo hs),
    logit_probability hs, eta_mirror]

theorem composition_mirror {s : ℂ} (hs : s ∈ punctured01) :
    (composition (mirror s) (mirror_mem hs)).val =
      ![(composition s hs).val 1, (composition s hs).val 0] := by
  change ![probability (mirror s), 1 - probability (mirror s)] =
    ![1 - probability s, probability s]
  rw [probability_mirror hs, sub_sub_cancel]

theorem probability_criticalLine (y : ℝ) : probability (criticalLine y) = 1 / 2 := by
  have h := criticalLine_mem_punctured01 y
  rw [← logistic_logit (probability_mem_Ioo h), logit_probability h, eta_criticalLine]
  norm_num [InfoGeometry.Canonical.AmariBinarySimplexBridge.logistic]

/-- Distinct points and distinct complex ratios can have exactly the same composition. -/
theorem criticalLine_fibre {y w : ℝ} (hyw : y ≠ w) :
    criticalLine y ≠ criticalLine w ∧
      crossRatio01 (criticalLine y) ≠ crossRatio01 (criticalLine w) ∧
      composition (criticalLine y) (criticalLine_mem_punctured01 y) =
        composition (criticalLine w) (criticalLine_mem_punctured01 w) := by
  have hne : criticalLine y ≠ criticalLine w := by
    intro h
    apply hyw
    simpa only [criticalLine_im] using congrArg Complex.im h
  refine ⟨hne, ?_, ?_⟩
  · intro h
    apply hne
    have he := congrArg cayleyToTemperature h
    unfold crossRatio01 at he
    rw [cayleyToTemperature_cayleyToFugacity _
      (one_sub_ne_zero_of_mem (criticalLine_mem_punctured01 y)),
      cayleyToTemperature_cayleyToFugacity _
      (one_sub_ne_zero_of_mem (criticalLine_mem_punctured01 w))] at he
    exact he
  · rw [composition_eq_iff_eta, eta_criticalLine, eta_criticalLine]

end InfoGeometry.Analysis.ApolloniusAitchison
