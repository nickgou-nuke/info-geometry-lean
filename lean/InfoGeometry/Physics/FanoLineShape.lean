/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Algebraic Fano line shape

This file formalizes the real rational profile
`((ε + q)^2) / (ε^2 + 1)`. Its scope is scalar algebra: it proves the
amplitude-intensity identity, exact zero, parity criterion, dark-window
identity, sharp global maximum, and a one-channel Cayley probability balance.
It does not identify this scalar profile with a Hilbert-space scattering model.

Literature used for terminology: U. Fano, “Effects of Configuration
Interaction on Intensities and Phase Shifts,” *Phys. Rev.* 124 (1961),
1866–1878. The ingested Fano PDF is a later Citation Classics commentary
summarizing that article, rather than a copy of the original journal paper.
-/

namespace InfoGeometry.Physics.FanoLineShape

/-- The dimensionless real Fano profile with asymmetry parameter `q`. -/
noncomputable def profile (ε q : ℝ) : ℝ := (ε + q) ^ 2 / (ε ^ 2 + 1)

theorem denominator_pos (ε : ℝ) : 0 < ε ^ 2 + 1 := by
  positivity

/-- Complex Fano amplitude whose squared norm gives `profile`. -/
noncomputable def amplitude (ε q : ℝ) : ℂ :=
  ((ε + q : ℝ) : ℂ) / ((ε : ℂ) + Complex.I)

/-- The intensity of the complex amplitude is exactly the real Fano profile. -/
theorem normSq_amplitude (ε q : ℝ) :
    Complex.normSq (amplitude ε q) = profile ε q := by
  unfold amplitude profile
  rw [map_div₀]
  have hnum : Complex.normSq ((ε + q : ℝ) : ℂ) = (ε + q) ^ 2 := by
    simp [Complex.normSq_apply]
    ring_nf
  have hden : Complex.normSq ((ε : ℂ) + Complex.I) = ε ^ 2 + 1 := by
    simp [Complex.normSq_apply]
    ring_nf
  rw [hnum, hden]

/-- At `q = 0`, the profile is the unit background with a Lorentzian dip. -/
theorem profile_zero_parameter (ε : ℝ) :
    profile ε 0 = 1 - 1 / (ε ^ 2 + 1) := by
  unfold profile
  have hden : ε ^ 2 + 1 ≠ 0 := ne_of_gt (denominator_pos ε)
  field_simp [hden]
  ring_nf

/-- The one-channel Cayley scattering factor associated with the symmetric
(`q = 0`) profile. -/
noncomputable def cayleyS (ε : ℝ) : ℂ :=
  ((ε : ℂ) - Complex.I) / ((ε : ℂ) + Complex.I)

/-- The scalar Cayley factor has unit modulus for every real detuning. -/
theorem normSq_cayleyS (ε : ℝ) : Complex.normSq (cayleyS ε) = 1 := by
  unfold cayleyS
  rw [map_div₀]
  have hnum : Complex.normSq ((ε : ℂ) - Complex.I) = ε ^ 2 + 1 := by
    simp [Complex.normSq_apply]
    ring_nf
  have hden : Complex.normSq ((ε : ℂ) + Complex.I) = ε ^ 2 + 1 := by
    simp [Complex.normSq_apply]
    ring_nf
  rw [hnum, hden, div_self (ne_of_gt (denominator_pos ε))]

/-- The Cayley transmitted amplitude equals the zero-asymmetry Fano amplitude. -/
theorem cayley_transmission (ε : ℝ) :
    (1 + cayleyS ε) / 2 = amplitude ε 0 := by
  unfold cayleyS amplitude
  have hden : (ε : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  field_simp [hden]
  ring_nf

/-- The complementary reflected amplitude is the Lorentzian channel. -/
theorem cayley_reflection (ε : ℝ) :
    (1 - cayleyS ε) / 2 = Complex.I / ((ε : ℂ) + Complex.I) := by
  unfold cayleyS
  have hden : (ε : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  field_simp [hden]
  ring_nf

/-- The Cayley decomposition conserves total probability: transmission plus
reflection has squared norm one. -/
theorem cayley_probability_conservation (ε : ℝ) :
    Complex.normSq ((1 + cayleyS ε) / 2) +
      Complex.normSq ((1 - cayleyS ε) / 2) = 1 := by
  rw [cayley_transmission, cayley_reflection, normSq_amplitude, profile_zero_parameter]
  rw [map_div₀]
  have hI : Complex.normSq Complex.I = 1 := by simp [Complex.normSq_apply]
  have hden : Complex.normSq ((ε : ℂ) + Complex.I) = ε ^ 2 + 1 := by
    simp [Complex.normSq_apply]
    ring_nf
  rw [hI, hden]
  ring_nf

/-- The numerator vanishes exactly at the destructive-interference parameter. -/
theorem profile_eq_zero_iff (ε q : ℝ) : profile ε q = 0 ↔ ε = -q := by
  unfold profile
  have hden : ε ^ 2 + 1 ≠ 0 := ne_of_gt (denominator_pos ε)
  rw [div_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · have hsum : ε + q = 0 := (sq_eq_zero_iff.mp h)
        linarith
      · exact (hden h).elim
    · intro h
      left
      rw [h, neg_add_cancel, zero_pow (by norm_num)]

/-- The profile is even in detuning for every detuning exactly when `q = 0`. -/
theorem profile_even_iff (q : ℝ) :
    (∀ ε : ℝ, profile ε q = profile (-ε) q) ↔ q = 0 := by
  constructor
  · intro h
    have h1 := h 1
    unfold profile at h1
    norm_num at h1
    nlinarith
  · rintro rfl ε
    simp [profile]

/-- Completing the square gives the exact difference from the sharp upper bound. -/
theorem profile_max_gap (ε q : ℝ) :
    1 + q ^ 2 - profile ε q = (q * ε - 1) ^ 2 / (ε ^ 2 + 1) := by
  unfold profile
  have hden : ε ^ 2 + 1 ≠ 0 := ne_of_gt (denominator_pos ε)
  field_simp [hden]
  ring_nf

/-- The Fano profile is bounded above by `1 + q²`, with equality exactly at
`q ε = 1`. -/
theorem profile_le_maximum (ε q : ℝ) : profile ε q ≤ 1 + q ^ 2 := by
  have hgap := profile_max_gap ε q
  have hnonneg : 0 ≤ (q * ε - 1) ^ 2 / (ε ^ 2 + 1) := by positivity
  linarith

theorem profile_eq_maximum_iff (ε q : ℝ) :
    profile ε q = 1 + q ^ 2 ↔ q * ε = 1 := by
  constructor
  · intro h
    have hgap := profile_max_gap ε q
    rw [h] at hgap
    have hquot : (q * ε - 1) ^ 2 / (ε ^ 2 + 1) = 0 := by linarith
    have hden : ε ^ 2 + 1 ≠ 0 := ne_of_gt (denominator_pos ε)
    rcases (div_eq_zero_iff).mp hquot with hsq | hden0
    · nlinarith [sq_eq_zero_iff.mp hsq]
    · exact (hden hden0).elim
  · intro h
    have hgap := profile_max_gap ε q
    rw [h, sub_self, zero_pow (by norm_num)] at hgap
    simp at hgap
    linarith

/-- For nonzero `q`, the global maximum occurs at `ε = 1/q`. -/
theorem profile_at_reciprocal (q : ℝ) (hq : q ≠ 0) :
    profile (1 / q) q = 1 + q ^ 2 := by
  apply (profile_eq_maximum_iff (1 / q) q).mpr
  field_simp [hq]

/-- The sharp upper bound is attained at a finite detuning exactly when the
asymmetry parameter is nonzero. For `q = 0`, the profile approaches its
background value but never reaches it at finite detuning. -/
theorem profile_maximum_attained_iff (q : ℝ) :
    (∃ ε : ℝ, profile ε q = 1 + q ^ 2) ↔ q ≠ 0 := by
  constructor
  · rintro ⟨ε, hε⟩ hq
    have hmul := (profile_eq_maximum_iff ε q).mp hε
    simp [hq] at hmul
  · intro hq
    exact ⟨1 / q, profile_at_reciprocal q hq⟩

end InfoGeometry.Physics.FanoLineShape
