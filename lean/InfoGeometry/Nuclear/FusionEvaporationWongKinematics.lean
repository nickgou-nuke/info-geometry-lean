/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.FusionEvaporationWongKinematics

/-!
# Fusion–Evaporation Kinematics and Wong Barrier Penetration

Formalizes the reaction kinematics and Wong barrier penetration model used in
heavy-ion fusion–evaporation beam-energy planning (e.g., $^{32}\mathrm{S} + {}^{40}\mathrm{Ca}
\to {}^{72}\mathrm{Kr}^* \to {}^{64}\mathrm{Ge} + 2\alpha$):

1. **`CompoundNucleusKinematics`**:
   - Lab-to-CM energy partition `cmEnergy + recoilEnergy = E_lab`,
   - Strict monotonicity of CM energy and compound-nucleus excitation energy `E* = E_cm + Q_fus`,
   - Non-relativistic compound recoil velocity ratio `recoilBeta = √(2 m_p E_lab) / ((m_p + m_t) c)`,
     positivity, strict monotonicity in `E_lab`, and exact `√(E₂ / E₁)` scaling.

2. **`WongFusionBarrier`**:
   - Wong smooth Hill–Wheeler barrier cross section
     $\sigma_{\mathrm{fus}}(E) = \frac{R_B^2 \hbar\omega}{2 E}\ln\!\left(1 + \exp\!\left(\frac{2\pi(E - V_B)}{\hbar\omega}\right)\right)$,
   - Strict positivity and half-barrier value $\frac{R_B^2 \hbar\omega}{2 V_B}\ln 2$ at $E = V_B$,
   - Strict excess over the sharp-cutoff classical cross section $\pi R_B^2 (1 - V_B / E)$,
   - Upper exponential sub-barrier tunneling bound via $\ln(1 + u) \le u$,
   - Grazing angular momentum squared $\ell_{\mathrm{gr}}^2 = \frac{2 \mu R_B^2}{\hbar^2}(E_{\mathrm{cm}} - V_B)$.
-/

section CompoundNucleusKinematics

/-- Center-of-mass kinetic energy `E_cm = (m_t / (m_p + m_t)) * E_lab` for projectile hitting a stationary target. -/
noncomputable def cmEnergy (m_p m_t E_lab : ℝ) : ℝ :=
  (m_t / (m_p + m_t)) * E_lab

/-- Compound-nucleus laboratory recoil kinetic energy `E_rec = (m_p / (m_p + m_t)) * E_lab`. -/
noncomputable def recoilEnergy (m_p m_t E_lab : ℝ) : ℝ :=
  (m_p / (m_p + m_t)) * E_lab

/-- Exact lab energy partition between center-of-mass motion and compound recoil. -/
theorem cmEnergy_add_recoilEnergy {m_p m_t E_lab : ℝ} (hmt : m_p + m_t ≠ 0) :
    cmEnergy m_p m_t E_lab + recoilEnergy m_p m_t E_lab = E_lab := by
  unfold cmEnergy recoilEnergy
  field_simp [hmt]
  ring

/-- Center-of-mass kinetic energy is strictly increasing in the laboratory bombarding energy. -/
theorem cmEnergy_strictMono {m_p m_t E₁ E₂ : ℝ}
    (hm_p : 0 < m_p) (hm_t : 0 < m_t) (hE : E₁ < E₂) :
    cmEnergy m_p m_t E₁ < cmEnergy m_p m_t E₂ := by
  unfold cmEnergy
  exact mul_lt_mul_of_pos_left hE (div_pos hm_t (add_pos hm_p hm_t))

/-- Compound-nucleus excitation energy `E* = E_cm + Q_fus`. -/
noncomputable def compoundExcitationEnergy (m_p m_t E_lab Q_fus : ℝ) : ℝ :=
  cmEnergy m_p m_t E_lab + Q_fus

/-- Compound-nucleus excitation energy increases strictly with laboratory beam energy. -/
theorem compoundExcitationEnergy_strictMono {m_p m_t E₁ E₂ Q_fus : ℝ}
    (hm_p : 0 < m_p) (hm_t : 0 < m_t) (hE : E₁ < E₂) :
    compoundExcitationEnergy m_p m_t E₁ Q_fus < compoundExcitationEnergy m_p m_t E₂ Q_fus := by
  unfold compoundExcitationEnergy
  linarith [cmEnergy_strictMono hm_p hm_t hE]

/-- Compound recoil velocity fraction `β = v/c = √(2 m_p E_lab) / ((m_p + m_t) c)`. -/
noncomputable def recoilBeta (m_p m_t E_lab c : ℝ) : ℝ :=
  Real.sqrt (2 * m_p * E_lab) / ((m_p + m_t) * c)

/-- Positivity of the compound-nucleus recoil `β` for positive masses, energy, and speed of light. -/
theorem recoilBeta_pos {m_p m_t E_lab c : ℝ}
    (hm_p : 0 < m_p) (hm_t : 0 < m_t) (hE : 0 < E_lab) (hc : 0 < c) :
    0 < recoilBeta m_p m_t E_lab c := by
  have hnum : 0 < Real.sqrt (2 * m_p * E_lab) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hm_p) hE)
  have hden : 0 < (m_p + m_t) * c := mul_pos (add_pos hm_p hm_t) hc
  unfold recoilBeta
  exact div_pos hnum hden

/-- Raising the laboratory beam energy strictly increases the compound recoil speed `v/c`. -/
theorem recoilBeta_strictMono {m_p m_t c E₁ E₂ : ℝ}
    (hm_p : 0 < m_p) (hm_t : 0 < m_t) (hc : 0 < c) (hE₁ : 0 < E₁) (hE : E₁ < E₂) :
    recoilBeta m_p m_t E₁ c < recoilBeta m_p m_t E₂ c := by
  have hnonneg : 0 ≤ 2 * m_p * E₁ := mul_nonneg (mul_nonneg (by norm_num) hm_p.le) hE₁.le
  have hlt : 2 * m_p * E₁ < 2 * m_p * E₂ := mul_lt_mul_of_pos_left hE (mul_pos (by norm_num) hm_p)
  have hsqrt : Real.sqrt (2 * m_p * E₁) < Real.sqrt (2 * m_p * E₂) :=
    Real.sqrt_lt_sqrt hnonneg hlt
  have hden : 0 < (m_p + m_t) * c := mul_pos (add_pos hm_p hm_t) hc
  unfold recoilBeta
  exact div_lt_div_of_pos_right hsqrt hden

/-- Exact `√(E₂ / E₁)` scaling law between recoil velocities at two bombarding energies. -/
theorem recoilBeta_ratio_eq_sqrt {m_p m_t c E₁ E₂ : ℝ}
    (hm_p : 0 < m_p) (hm_t : 0 < m_t) (hc : 0 < c) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    recoilBeta m_p m_t E₂ c / recoilBeta m_p m_t E₁ c = Real.sqrt (E₂ / E₁) := by
  have hden : (m_p + m_t) * c ≠ 0 := (mul_pos (add_pos hm_p hm_t) hc).ne'
  have h2mp : 0 < 2 * m_p := mul_pos (by norm_num) hm_p
  unfold recoilBeta
  have hcancel :
      (Real.sqrt (2 * m_p * E₂) / ((m_p + m_t) * c)) /
          (Real.sqrt (2 * m_p * E₁) / ((m_p + m_t) * c)) =
        Real.sqrt (2 * m_p * E₂) / Real.sqrt (2 * m_p * E₁) := by
    field_simp [hden]
  rw [hcancel, ← Real.sqrt_div (mul_nonneg h2mp.le hE₂.le)]
  congr 1
  field_simp [h2mp.ne', hE₁.ne']

end CompoundNucleusKinematics

section WongFusionBarrier

/--
Wong smooth parabolic-barrier fusion cross section:
`σ_fus(E) = (R_B^2 * hbar_w / (2 * E)) * log(1 + exp(2π (E - V_B) / hbar_w))`.
-/
noncomputable def wongFusionCrossSection (R_B hbar_w V_B E : ℝ) : ℝ :=
  (R_B ^ 2 * hbar_w / (2 * E)) * Real.log (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w))

/-- Strict positivity of the Wong fusion cross section at all positive CM energies. -/
theorem wongFusionCrossSection_pos {R_B hbar_w V_B E : ℝ}
    (hR : 0 < R_B) (hhw : 0 < hbar_w) (hE : 0 < E) :
    0 < wongFusionCrossSection R_B hbar_w V_B E := by
  have hpre : 0 < R_B ^ 2 * hbar_w / (2 * E) :=
    div_pos (mul_pos (sq_pos_of_pos hR) hhw) (mul_pos (by norm_num) hE)
  have harg : 1 < 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := by
    linarith [Real.exp_pos (2 * Real.pi * (E - V_B) / hbar_w)]
  unfold wongFusionCrossSection
  exact mul_pos hpre (Real.log_pos harg)

/-- Closed-form Wong fusion cross section at the Coulomb barrier `E = V_B`. -/
theorem wongFusionCrossSection_at_barrier {R_B hbar_w V_B : ℝ} (hhw : hbar_w ≠ 0) :
    wongFusionCrossSection R_B hbar_w V_B V_B = (R_B ^ 2 * hbar_w / (2 * V_B)) * Real.log 2 := by
  unfold wongFusionCrossSection
  have hzero : 2 * Real.pi * (V_B - V_B) / hbar_w = 0 := by
    field_simp [hhw]
    ring
  rw [hzero, Real.exp_zero]
  norm_num

/--
Quantum barrier penetration strictly exceeds the sharp-cutoff classical cross section
`π * R_B² * (1 - V_B / E)` at every positive energy `E > 0`.
-/
theorem wongFusionCrossSection_gt_classical {R_B hbar_w V_B E : ℝ}
    (hR : 0 < R_B) (hhw : 0 < hbar_w) (hE : 0 < E) :
    Real.pi * R_B ^ 2 * (1 - V_B / E) < wongFusionCrossSection R_B hbar_w V_B E := by
  have hexp_pos : 0 < Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := Real.exp_pos _
  have hlt :
      Real.exp (2 * Real.pi * (E - V_B) / hbar_w) <
        1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := by
    linarith
  have hlog :
      2 * Real.pi * (E - V_B) / hbar_w <
        Real.log (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) := by
    calc
      2 * Real.pi * (E - V_B) / hbar_w
          = Real.log (Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) := (Real.log_exp _).symm
      _ < Real.log (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) := Real.log_lt_log hexp_pos hlt
  have hpre : 0 < R_B ^ 2 * hbar_w / (2 * E) :=
    div_pos (mul_pos (sq_pos_of_pos hR) hhw) (mul_pos (by norm_num) hE)
  have hmul := mul_lt_mul_of_pos_left hlog hpre
  have hid :
      (R_B ^ 2 * hbar_w / (2 * E)) * (2 * Real.pi * (E - V_B) / hbar_w) =
        Real.pi * R_B ^ 2 * (1 - V_B / E) := by
    field_simp [hhw.ne', hE.ne']
  unfold wongFusionCrossSection
  linarith

/-- Sub-barrier exponential upper bound on Wong's cross section via `log(1 + u) ≤ u`. -/
theorem wongFusionCrossSection_le_exp_tail {R_B hbar_w V_B E : ℝ}
    (hR : 0 < R_B) (hhw : 0 < hbar_w) (hE : 0 < E) :
    wongFusionCrossSection R_B hbar_w V_B E ≤
      (R_B ^ 2 * hbar_w / (2 * E)) * Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := by
  have hpos : 0 < 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := by
    linarith [Real.exp_pos (2 * Real.pi * (E - V_B) / hbar_w)]
  have hlog : Real.log (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) ≤
      Real.exp (2 * Real.pi * (E - V_B) / hbar_w) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hpre : 0 ≤ R_B ^ 2 * hbar_w / (2 * E) :=
    (div_pos (mul_pos (sq_pos_of_pos hR) hhw) (mul_pos (by norm_num) hE)).le
  unfold wongFusionCrossSection
  exact mul_le_mul_of_nonneg_left hlog hpre

/-- Classical grazing angular momentum squared `(2 μ R_B² / ℏ²) * (E_cm - V_B)`. -/
noncomputable def grazingAngularMomentumSq (μ R_B hbar V_B E_cm : ℝ) : ℝ :=
  (2 * μ * R_B ^ 2 / hbar ^ 2) * (E_cm - V_B)

/-- The grazing angular momentum window expands strictly with CM bombarding energy. -/
theorem grazingAngularMomentumSq_strictMono {μ R_B hbar V_B E₁ E₂ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R_B) (hhbar : hbar ≠ 0) (hE : E₁ < E₂) :
    grazingAngularMomentumSq μ R_B hbar V_B E₁ <
      grazingAngularMomentumSq μ R_B hbar V_B E₂ := by
  have hpre : 0 < 2 * μ * R_B ^ 2 / hbar ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) hμ) (sq_pos_of_pos hR)) (sq_pos_of_ne_zero hhbar)
  unfold grazingAngularMomentumSq
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hE V_B) hpre

end WongFusionBarrier

end InfoGeometry.Nuclear.FusionEvaporationWongKinematics
