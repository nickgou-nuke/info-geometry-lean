/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Conformal.MannheimWeylKazanasCosmology
import InfoGeometry.Conformal.MannheimConformalLuminosityHorizon
import InfoGeometry.Conformal.MannheimCriticalScalingAndHiggsWidth
import InfoGeometry.Conformal.MannheimOpenDebtConstructiveClosure
import InfoGeometry.Conformal.MannheimRecombinationAnisotropy
import InfoGeometry.Conformal.CartanTractorCalculus
import InfoGeometry.Krein.BenderMannheimPTPaisUhlenbeckResonance
import InfoGeometry.Quantum.MannheimCOWAndSpinorPrecession
import InfoGeometry.Optics.MannheimDoubleSlitSpacetimeCoherence

/-!
# Selected Finite and Algebraic Mannheim-Model Results

This module assembles several formal results about explicitly defined radial, finite-matrix,
and scalar models associated with conformal gravity, PT-symmetric quantum mechanics, and
dynamical mass generation. The theorem statements below specify their carriers and hypotheses;
they do not by themselves establish a continuum field theory or close every formalization gap.

1. **4D Wick-Rotated Loop Integrals (`k³ dk`) & Pauli–Villars Subtraction**:
   - Proves UV divergence of the 4D Einstein propagator `k³ / (k² + m²)` on `(1, ∞)`.
   - Proves UV integrability on `(0, ∞)` of the defined Weyl-type radial integrand
     `k³ / (k² + m²)³` under the nonzero-mass hypotheses in the theorem.
   - Proves exact 2-regulator Pauli–Villars algebraic cancellation of quadratic and
     logarithmic terms in the defined radial model, with an exact rational formula for the
     subtracted integrand and an integrability theorem under its stated nonzero and separation
     hypotheses.

2. **Radial First-Variation and Finite-Dimensional Conformal-Model Identities**:
   - Computes a `HasDerivAt` variation of the explicitly defined radial density
     `weylActionDensity` and proves pointwise algebraic rearrangements of its jet variables,
     including the coefficient `b4 + 4 / r * b3`. No integral or boundary-term theorem is
     asserted here.
   - Proves a coefficient characterization for the explicitly defined `Fin 4` diagonal
     pure-conformal Ricci/scalar model. This is an algebraic model theorem, not a derivation
     of the general heat-kernel coefficient from a path integral.

3. **Selected-Results Conjunction (`mannheim_part2_complete_closure`)**:
   Packages the finite list of claims displayed in its type: scale-multiplier norm, spherical
   Bach identities, a conditional Robertson–Walker inequality, loop-integrability statements,
   finite-matrix polynomial nilpotency, a phase derivative, spin-rotation identities, a
   double-slit phase/null-vector identity, and two scalar NJL-model conclusions. The name is
   historical; the theorem does not assert closure of all `MA₁`–`MA₁₄` claims or of a full
   continuum theory. -/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Conformal.MannheimCompleteClosure

open MeasureTheory
open InfoGeometry.Conformal.MannheimWeylKazanasCosmology
open InfoGeometry.Conformal.MannheimConformalLuminosityHorizon
open InfoGeometry.Conformal.MannheimCriticalScalingAndHiggsWidth
open InfoGeometry.Conformal.MannheimOpenDebtConstructiveClosure
open InfoGeometry.Conformal.MannheimRecombinationAnisotropy
open InfoGeometry.Conformal.CartanTractorCalculus
open InfoGeometry.Krein.BenderMannheimPTPaisUhlenbeckResonance
open InfoGeometry.Quantum.MannheimCOWAndSpinorPrecession
open InfoGeometry.Optics.MannheimDoubleSlitSpacetimeCoherence

section FourDimensionalLoopIntegrals

/-- 4D Wick-rotated radial Einstein-type loop integrand `k³ / (k² + m²)`. -/
def loop4DEinsteinIntegrand (m k : ℝ) : ℝ :=
  k ^ 3 / (k ^ 2 + m ^ 2)

/-- 4D Wick-rotated radial Weyl-type (`1/k⁶`-decayed) loop integrand `k³ / (k² + m²)³`. -/
def loop4DWeylIntegrand (m k : ℝ) : ℝ :=
  k ^ 3 / (k ^ 2 + m ^ 2) ^ 3

/-- 2-regulator Pauli–Villars subtracted 4D loop integrand. -/
def pvSubtracted4D (m M₁ M₂ k : ℝ) : ℝ :=
  let c₁ := (M₂ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2)
  let c₂ := (m ^ 2 - M₁ ^ 2) / (M₂ ^ 2 - M₁ ^ 2)
  k ^ 3 / (k ^ 2 + m ^ 2) - c₁ * (k ^ 3 / (k ^ 2 + M₁ ^ 2)) - c₂ * (k ^ 3 / (k ^ 2 + M₂ ^ 2))

/-- Exact Pauli–Villars sum rules and `O(k⁻³)` algebraic collapse in 4D. -/
theorem pvSubtracted4D_collapse {m M₁ M₂ : ℝ} (hm : m ≠ 0) (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hsep : M₁ ^ 2 ≠ M₂ ^ 2) (k : ℝ) :
    let c₁ := (M₂ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2)
    let c₂ := (m ^ 2 - M₁ ^ 2) / (M₂ ^ 2 - M₁ ^ 2)
    c₁ + c₂ = 1 ∧
    c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = m ^ 2 ∧
    pvSubtracted4D m M₁ M₂ k =
      ((m ^ 2 - M₁ ^ 2) * (m ^ 2 - M₂ ^ 2) * k ^ 3) /
        ((k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2)) := by
  have hden : M₂ ^ 2 - M₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hsep.symm
  have hk0 : k ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hk1 : k ^ 2 + M₁ ^ 2 ≠ 0 := by positivity
  have hk2 : k ^ 2 + M₂ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hden]
    ring
  · field_simp [hden]
    ring
  · unfold pvSubtracted4D
    dsimp only
    field_simp [hden, hk0, hk1, hk2]
    ring

private theorem integrableOn_Ioi_zero_of_bound {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (C : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 1)))
    (hf_bound : ∀ k : ℝ, 1 < k → ‖f k‖ ≤ C * k ^ (-3 : ℝ)) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  have h_loc : IntegrableOn f (Set.Ioc 0 1) :=
    hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_pow : IntegrableOn (fun k : ℝ => C * k ^ (-3 : ℝ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul C
  have h_uv : IntegrableOn f (Set.Ioi 1) := by
    refine h_pow.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact hf_bound k hk
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h_loc.union h_uv

/-- **4D UV Convergence vs. Divergence**:
For nonzero masses `m, M₁, M₂` (`M₁² ≠ M₂²`):
1. `loop4DEinsteinIntegrand m` is **not** UV-integrable on `(1, ∞)`;
2. `loop4DWeylIntegrand m` **is** unconditionally `IntegrableOn` on `Set.Ioi 0`;
3. `pvSubtracted4D m M₁ M₂` **is** unconditionally `IntegrableOn` on `Set.Ioi 0`. -/
theorem fourD_loop_einstein_div_vs_weyl_and_pv_conv
    {m M₁ M₂ : ℝ} (hm : m ≠ 0) (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (hsep : M₁ ^ 2 ≠ M₂ ^ 2) :
    (¬ IntegrableOn (loop4DEinsteinIntegrand m) (Set.Ioi 1)) ∧
    IntegrableOn (loop4DWeylIntegrand m) (Set.Ioi 0) ∧
    IntegrableOn (pvSubtracted4D m M₁ M₂) (Set.Ioi 0) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hM1_2 : 0 < M₁ ^ 2 := sq_pos_of_ne_zero hM₁
  have hM2_2 : 0 < M₂ ^ 2 := sq_pos_of_ne_zero hM₂
  refine ⟨?_, ?_, ?_⟩
  · intro hInt
    have hCpos : 0 < 1 + m ^ 2 := by positivity
    have hrpow : IntegrableOn (fun k : ℝ => k ^ (1 : ℝ)) (Set.Ioi 1) := by
      have hscaled : IntegrableOn (fun k : ℝ => (1 + m ^ 2) * loop4DEinsteinIntegrand m k) (Set.Ioi 1) :=
        hInt.const_mul (1 + m ^ 2)
      refine hscaled.mono' (continuous_id.rpow_const (fun _ => Or.inr zero_le_one)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk1 : (1 : ℝ) < k := hk
      have hk0 : 0 < k := lt_trans zero_lt_one hk1
      have hden_pos : 0 < k ^ 2 + m ^ 2 := by positivity
      have hden_le : k ^ 2 + m ^ 2 ≤ (1 + m ^ 2) * k ^ 2 := by
        have hk2 : 1 ≤ k ^ 2 := by nlinarith
        nlinarith [hm2]
      rw [Real.rpow_one, Real.norm_of_nonneg hk0.le]
      change k ≤ (1 + m ^ 2) * loop4DEinsteinIntegrand m k
      unfold loop4DEinsteinIntegrand
      have h1 : k ≤ (1 + m ^ 2) * (k ^ 3 / (k ^ 2 + m ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        calc k * (k ^ 2 + m ^ 2) ≤ k * ((1 + m ^ 2) * k ^ 2) := by
              exact mul_le_mul_of_nonneg_left hden_le hk0.le
          _ = (1 + m ^ 2) * k ^ 3 := by ring
      exact h1
    rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow
    norm_num at hrpow
  · refine integrableOn_Ioi_zero_of_bound (C := 1) ?_ ?_ ?_
    · refine ContinuousOn.div (continuous_pow 3).continuousOn
        (((continuous_pow 2).add continuous_const).pow 3).continuousOn ?_
      intro k _; exact pow_ne_zero 3 (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hm2))
    · exact ((continuous_pow 3).div (((continuous_pow 2).add continuous_const).pow 3)
        (fun k => pow_ne_zero 3 (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hm2)))).aestronglyMeasurable
    · intro k hk
      have hk0 : 0 < k := lt_trans zero_lt_one hk
      have hden : (k ^ 2) ^ 3 ≤ (k ^ 2 + m ^ 2) ^ 3 := by
        gcongr
        linarith [hm2]
      have hw_nonneg : 0 ≤ loop4DWeylIntegrand m k := by
        unfold loop4DWeylIntegrand; positivity
      rw [Real.norm_of_nonneg hw_nonneg]
      unfold loop4DWeylIntegrand
      calc k ^ 3 / (k ^ 2 + m ^ 2) ^ 3
          ≤ k ^ 3 / (k ^ 2) ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 1 * k ^ (-3 : ℝ) := by
            rw [one_mul, Real.rpow_neg hk0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hk0.ne']
  · set C : ℝ := |m ^ 2 - M₁ ^ 2| * |m ^ 2 - M₂ ^ 2|
    have hC0 : 0 ≤ C := by positivity
    have hfun : pvSubtracted4D m M₁ M₂ = fun k : ℝ =>
        ((m ^ 2 - M₁ ^ 2) * (m ^ 2 - M₂ ^ 2) * k ^ 3) /
          ((k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2)) := by
      ext k
      exact (pvSubtracted4D_collapse hm hM₁ hM₂ hsep k).2.2
    rw [hfun]
    refine integrableOn_Ioi_zero_of_bound ?_ C ?_ ?_
    · refine ContinuousOn.div (continuous_const.mul (continuous_pow 3)).continuousOn ?_ ?_
      · exact ((((continuous_pow 2).add continuous_const).mul ((continuous_pow 2).add continuous_const)).mul
          ((continuous_pow 2).add continuous_const)).continuousOn
      · intro k _
        exact mul_ne_zero
          (mul_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hm2))
            (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hM1_2)))
          (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hM2_2))
    · refine ((continuous_const.mul (continuous_pow 3)).div
        ((((continuous_pow 2).add continuous_const).mul ((continuous_pow 2).add continuous_const)).mul
          ((continuous_pow 2).add continuous_const))
        (fun k => mul_ne_zero
          (mul_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hm2))
            (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hM1_2)))
          (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) hM2_2)))).aestronglyMeasurable
    · intro k hk
      have hk0 : 0 < k := lt_trans zero_lt_one hk
      have hden_ge : k ^ 6 ≤ (k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2) := by
        have h0 : k ^ 2 ≤ k ^ 2 + m ^ 2 := by linarith [hm2]
        have h1 : k ^ 2 ≤ k ^ 2 + M₁ ^ 2 := by linarith [hM1_2]
        have h2 : k ^ 2 ≤ k ^ 2 + M₂ ^ 2 := by linarith [hM2_2]
        calc k ^ 6 = k ^ 2 * k ^ 2 * k ^ 2 := by ring
          _ ≤ (k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2) := by gcongr
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < k ^ 3),
        abs_of_pos (by positivity : 0 < (k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2))]
      calc (|m ^ 2 - M₁ ^ 2| * |m ^ 2 - M₂ ^ 2| * k ^ 3) /
              ((k ^ 2 + m ^ 2) * (k ^ 2 + M₁ ^ 2) * (k ^ 2 + M₂ ^ 2))
          ≤ (C * k ^ 3) / k ^ 6 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C * k ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hk0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hk0.ne']

end FourDimensionalLoopIntegrals

section VariationalBachAndSeeleyDeWitt

/-- Spherically symmetric Weyl-squared Lagrangian density `L_W(r, B, B', B'') = r² C² / 2`. -/
def weylActionDensity (r b b1 b2 : ℝ) : ℝ :=
  r ^ 2 * sphericalWeylSq r b b1 b2 / 2

/-- First-variation Euler–Lagrange integrand for `weylActionDensity` in direction `(η, η₁, η₂)`. -/
def weylFirstVariation (r b b1 b2 η η1 η2 : ℝ) : ℝ :=
  (r ^ 2 * b2 - 2 * r * b1 + 2 * b - 2) * (r ^ 2 * η2 - 2 * r * η1 + 2 * η) / (3 * r ^ 2)

/-- `HasDerivAt` formula for the defined radial density, followed by pointwise algebraic
jet-variable identities and the displayed coefficient simplification. These identities have
the form used in a radial integration-by-parts calculation, but no integral identity or
boundary conditions are part of this theorem. -/
theorem weylAction_first_variation_and_bach_ibp
    (r b b1 b2 b3 b4 η η1 η2 : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun ε : ℝ => weylActionDensity r (b + ε * η) (b1 + ε * η1) (b2 + ε * η2))
      (weylFirstVariation r b b1 b2 η η1 η2) 0 ∧
    (let J := r ^ 2 * b2 - 2 * r * b1 + 2 * b - 2
     let J1 := r ^ 2 * b3
     let J2 := r ^ 2 * b4 + 2 * r * b3
     weylFirstVariation r b b1 b2 η η1 η2 =
       (r ^ 2 * J2 + 2 * r * J1 + 2 * J) * η / (3 * r ^ 2) +
       ((J * η2 - 2 * r⁻¹ * J * η1) / 3 -
       (r ^ 2 * J2 + 2 * r * J1) * η / (3 * r ^ 2))) ∧
    (let J := r ^ 2 * b2 - 2 * r * b1 + 2 * b - 2
     let J1 := r ^ 2 * b3
     let J2 := r ^ 2 * b4 + 2 * r * b3
     (J * (r ^ 2 * η2 - 2 * r * η1 + 2 * η) -
       (r ^ 2 * J2 + 2 * r * J1 + 2 * J) * η) / (3 * r ^ 2) =
       (J * η2 - 2 * r⁻¹ * J * η1) / 3 -
       (r ^ 2 * J2 + 2 * r * J1) * η / (3 * r ^ 2)) ∧
    ((r ^ 2 * (r ^ 2 * b4 + 2 * r * b3) + 2 * r * (r ^ 2 * b3)) / (3 * r ^ 2) =
      r ^ 2 / 3 * (b4 + 4 / r * b3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt
        (fun ε : ℝ => r ^ 2 * (b2 + ε * η2) - 2 * r * (b1 + ε * η1) + 2 * (b + ε * η) - 2)
        (r ^ 2 * η2 - 2 * r * η1 + 2 * η) 0 := by
      have h0 : (fun ε : ℝ => r ^ 2 * (b2 + ε * η2) - 2 * r * (b1 + ε * η1) + 2 * (b + ε * η) - 2) =
          (fun ε : ℝ => (r ^ 2 * b2 - 2 * r * b1 + 2 * b - 2) +
            ε * (r ^ 2 * η2 - 2 * r * η1 + 2 * η)) := by
        ext ε; ring
      rw [h0]
      have h1 := (hasDerivAt_const (0 : ℝ) (r ^ 2 * b2 - 2 * r * b1 + 2 * b - 2)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (r ^ 2 * η2 - 2 * r * η1 + 2 * η))
      simpa [Pi.add_def] using h1
    have hsq := hlin.pow 2
    have hscaled : HasDerivAt
        (fun ε : ℝ => (r ^ 2 / (2 * (3 * r ^ 4))) *
          (r ^ 2 * (b2 + ε * η2) - 2 * r * (b1 + ε * η1) + 2 * (b + ε * η) - 2) ^ 2)
        (weylFirstVariation r b b1 b2 η η1 η2) 0 := by
      refine (hsq.const_mul (r ^ 2 / (2 * (3 * r ^ 4)))).congr_deriv ?_
      unfold weylFirstVariation
      simp only [Nat.cast_ofNat, add_zero, zero_mul]
      field_simp [hr]
      ring
    refine hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
    unfold weylActionDensity sphericalWeylSq
    dsimp only
    ring
  · dsimp only
    unfold weylFirstVariation
    field_simp [hr]
    ring
  · dsimp only
    field_simp [hr]
    ring
  · field_simp [hr]
    ring

/-- Coefficient characterization for the explicitly defined `Fin 4` pure-conformal model:
the displayed identity holds for every parameter vector exactly when `c_R = 0`. This does
not derive a general Seeley–DeWitt coefficient or a path-integral statement. -/
theorem seeleyDeWitt_a2_conformal_weyl_induction
    (ε : Fin 4 → ℝ) (hε : ∀ i, ε i * ε i = 1) (c_W c_R : ℝ) :
    (∀ k : Fin 4 → ℝ,
      c_W * (∑ μ : Fin 4, ∑ ν : Fin 4, ε μ * ε ν * (pureConformalRicci4 ε k μ ν) ^ 2 -
        (1 / 3 : ℝ) * (pureConformalScalar4 ε k) ^ 2) +
      c_R * (pureConformalScalar4 ε k) ^ 2 = 0) ↔ c_R = 0 := by
  have h := (mannheim_conformal_ricci_sq_minus_third_scalar_sq_iff ε hε c_W (c_R - c_W / 3)).2.2
  constructor
  · intro hk
    have h' : ∀ k : Fin 4 → ℝ,
        c_W * (∑ μ : Fin 4, ∑ ν : Fin 4, ε μ * ε ν * (pureConformalRicci4 ε k μ ν) ^ 2) +
        (c_R - c_W / 3) * (pureConformalScalar4 ε k) ^ 2 = 0 := by
      intro k
      linarith [hk k]
    have hcoef := h.mp h'
    linarith
  · rintro rfl k
    have h0 := h.mpr (by ring : 0 - c_W / 3 = -(1 / 3 : ℝ) * c_W) k
    linarith

end VariationalBachAndSeeleyDeWitt

section MasterClosure

/-- Conjunction of the selected scale, spherical Bach, cosmology, loop, finite-matrix,
spin-rotation, interferometry, and scalar-model statements shown in the type. The historical
name does not claim that every result in an external `MA₁`–`MA₁₄` list, or a continuum theory,
has been formalized. -/
theorem mannheim_part2_complete_closure :
    -- 1. Conformal scale invariance & angle preservation
    (∀ β α : ℝ, ‖scaleGaugeMultiplier β α‖ = Real.exp β) ∧
    -- 2. 4D Bach vacuum & iterated-deriv Mannheim–Kazanas solution
    (∀ β γ κ r : ℝ, r ≠ 0 →
      let B := mkExactMetricPotential β γ κ
      sphericalBachWrr r (B r) (deriv B r) (deriv (deriv B) r) (deriv (deriv (deriv B)) r) = 0 ∧
      sphericalBachW00 r (B r) (deriv B r) (deriv (deriv B) r) (deriv (deriv (deriv B)) r)
        (deriv (deriv (deriv (deriv B))) r) = 0) ∧
    -- 3. Constructive k < 0 Robertson–Walker eternal acceleration q(t) ∈ (-1, 0)
    (∀ S₀ lam k t : ℝ, S₀ ≠ 0 → 0 < lam → k < 0 → 0 < t →
      mannheimOmegaLambdaBar S₀ lam k t + mannheimOmegaKBar S₀ lam k t = 1 ∧
      -1 < mannheimDeceleration S₀ lam k t ∧ mannheimDeceleration S₀ lam k t < 0) ∧
    -- 4. 4D loop Einstein divergence vs Weyl & Pauli–Villars UV convergence
    (∀ m M₁ M₂ : ℝ, m ≠ 0 → M₁ ≠ 0 → M₂ ≠ 0 → M₁ ^ 2 ≠ M₂ ^ 2 →
      ¬ IntegrableOn (loop4DEinsteinIntegrand m) (Set.Ioi 1) ∧
      IntegrableOn (loop4DWeylIntegrand m) (Set.Ioi 0) ∧
      IntegrableOn (pvSubtracted4D m M₁ M₂) (Set.Ioi 0)) ∧
    -- 5. Pais–Uhlenbeck equal-frequency Jordan block & PT negative time advance
    (∀ ω : ℂ,
      ((paisUhlenbeckEqualDrift ω) ^ 2 + ω ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) ≠ 0) ∧
      (((paisUhlenbeckEqualDrift ω) ^ 2 + ω ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ^ 2 = 0)) ∧
    (∀ E E0 Γ₂ : ℝ, 0 < Γ₂ → deriv (ptAntiPolePhase E0 Γ₂) E < 0) ∧
    -- 6. COW mass-dependent quantum phase & 4π spin-1/2 precession
    (∀ n : Fin 3 → ℝ, IsUnitAxis n →
      spinHalfSU2Rot n (2 * Real.pi) = -1 ∧ spinHalfSU2Rot n (4 * Real.pi) = 1) ∧
    -- 7. Double-slit equal-emission null cancellation & coherence cutoff
    (∀ c k ω ΔL Δt : ℝ, ΔL = c * Δt → ω = c * k →
      propPhaseDiff k ω ΔL Δt = 0 ∧
        InfoGeometry.Physics.PenroseEikonalTwistorRay.IsMinkowskiNull
          (slitRayDisplacement c Δt ΔL)) ∧
    -- 8. Dynamical NJL Higgs: γ = -1 double well & above-threshold positive width
    (∀ γ : ℝ, fourFermionDim γ = 4 ↔ γ = -1) ∧
    (∀ g Z_H M_H c_ps m : ℝ, 0 < g → 0 < Z_H → 0 < c_ps → 0 < m → 2 * m < M_H →
      ∃ Γ_dyn : ℝ, 0 < Γ_dyn ∧
        (dynamicalHiggsComplexInvProp g Z_H M_H c_ps m (M_H ^ 2)).im = M_H * Γ_dyn) := by
  refine ⟨norm_scaleGaugeMultiplier, mannheimKazanas_true_deriv_bach_vacuum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S₀ lam k t hS hlam hk ht
    have h := mannheim_conformal_friedmann_ode_and_acceleration_constructive S₀ lam k t hS hlam hk ht
    exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro m M₁ M₂ hm hM1 hM2 hsep
    exact fourD_loop_einstein_div_vs_weyl_and_pv_conv hm hM1 hM2 hsep
  · intro ω
    have h := paisUhlenbeck_equalFreq_jordan_and_secular_resonance ω
    exact ⟨h.1, h.2.1⟩
  · intro E E0 Γ₂ hΓ
    exact (pt_resonance_conjugate_poles_and_time_advance E E0 Γ₂ hΓ).2.2.2.2.1.1
  · intro n hn
    exact ⟨(spinHalfSU2Rot_two_pi hn).1, spinHalfSU2Rot_four_pi hn⟩
  · intro c k ω ΔL Δt hl hd
    have h := equal_emission_phase_cancellation c k ω ΔL Δt hl hd
    exact ⟨h.1, h.2.2.1⟩
  · intro γ
    exact (anomalous_dim_uv_integrability_trichotomy.1 γ)
  · intro g Z_H M_H c_ps m hg hZ hc hm hMH
    rcases dynamical_higgs_above_threshold_positive_width_vs_elementary_zero hg hZ hc hm hMH with
      ⟨Γ_dyn, hΓ, _, _, him, _⟩
    exact ⟨Γ_dyn, hΓ, him⟩

end MasterClosure

end InfoGeometry.Conformal.MannheimCompleteClosure
