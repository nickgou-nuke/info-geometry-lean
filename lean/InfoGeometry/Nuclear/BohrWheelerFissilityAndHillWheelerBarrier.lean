/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.BohrWheelerFissilityAndHillWheelerBarrier

/-!
# Bohr–Wheeler Liquid-Drop Fissility and Hill–Wheeler Barrier Transmission

Formalizes the analytic nuclear fission and double-humped barrier laws used across
heavy/actinide benchmarks (e.g., $^{240}\mathrm{Pu}$ ground-state vs. superdeformed
fission isomer):

1. **`BohrWheelerFissility`**:
   - Fissility parameter $x = E_C^{(0)} / (2 E_S^{(0)})$,
   - Quadrupole liquid-drop stiffness $\Delta E(\alpha_2) = \frac{2}{5} E_S^{(0)} (1 - x) \alpha_2^2$,
   - Stability ($x < 1$), criticality ($x = 1$), and instability ($x > 1$) regimes,
   - Cubic fission-barrier potential $V(\alpha) = a \alpha^2 - b \alpha^3$ attaining exact
     saddle barrier height $B_f = \frac{4 a^3}{27 b^2}$ at $\alpha_{\mathrm{sad}} = \frac{2a}{3b}$
     for all $\alpha \ge 0$.

2. **`HillWheelerBarrierTransmission`**:
   - Smooth parabolic-barrier transmission probability
     $T(E) = \left(1 + \exp\!\left(\frac{2\pi (V_B - E)}{\hbar\omega}\right)\right)^{-1} \in (0, 1)$,
   - Exact $T(V_B) = 1/2$, symmetric complement $T(V_B + \delta) + T(V_B - \delta) = 1$,
   - Strict energy monotonicity and exact logit inversion $\ln(T / (1 - T)) = \frac{2\pi(E - V_B)}{\hbar\omega}$,
   - Sequential double-humped barrier attenuation $T_A T_B < \min(T_A, T_B)$.
-/

section BohrWheelerFissility

/-- Bohr–Wheeler fissility parameter `x = E_C0 / (2 * E_S0)`. -/
noncomputable def fissilityParam (E_C0 E_S0 : ℝ) : ℝ :=
  E_C0 / (2 * E_S0)

/-- Small-amplitude quadrupole liquid-drop deformation energy `(2/5) E_S0 α₂² - (1/5) E_C0 α₂²`. -/
noncomputable def liquidDropQuadEnergy (E_S0 E_C0 α₂ : ℝ) : ℝ :=
  (2 / 5 : ℝ) * E_S0 * α₂ ^ 2 - (1 / 5 : ℝ) * E_C0 * α₂ ^ 2

/-- Factoring the quadrupole stiffness directly in terms of `(1 - fissilityParam)`. -/
theorem liquidDropQuadEnergy_eq_fissility {E_S0 E_C0 α₂ : ℝ} (hE : E_S0 ≠ 0) :
    liquidDropQuadEnergy E_S0 E_C0 α₂ =
      (2 / 5 : ℝ) * E_S0 * (1 - fissilityParam E_C0 E_S0) * α₂ ^ 2 := by
  unfold liquidDropQuadEnergy fissilityParam
  field_simp [hE]

/-- Sub-critical fissility (`x < 1`) enforces positive quadrupole restoring stiffness against fission. -/
theorem bohr_wheeler_stable_of_fissility_lt_one {E_S0 E_C0 α₂ : ℝ}
    (hE : 0 < E_S0) (hx : fissilityParam E_C0 E_S0 < 1) (hα : α₂ ≠ 0) :
    0 < liquidDropQuadEnergy E_S0 E_C0 α₂ := by
  rw [liquidDropQuadEnergy_eq_fissility hE.ne']
  exact mul_pos (mul_pos (mul_pos (by norm_num) hE) (sub_pos.mpr hx)) (sq_pos_of_ne_zero hα)

/-- Critical Bohr–Wheeler point (`x = 1`) annihilates the quadratic deformation restoring force. -/
theorem bohr_wheeler_critical_of_fissility_eq_one {E_S0 E_C0 α₂ : ℝ}
    (hE : E_S0 ≠ 0) (hx : fissilityParam E_C0 E_S0 = 1) :
    liquidDropQuadEnergy E_S0 E_C0 α₂ = 0 := by
  rw [liquidDropQuadEnergy_eq_fissility hE, hx, sub_self, mul_zero, zero_mul]

/-- Super-critical fissility (`x > 1`) yields spontaneous fission instability against any `α₂ ≠ 0`. -/
theorem bohr_wheeler_unstable_of_fissility_gt_one {E_S0 E_C0 α₂ : ℝ}
    (hE : 0 < E_S0) (hx : 1 < fissilityParam E_C0 E_S0) (hα : α₂ ≠ 0) :
    liquidDropQuadEnergy E_S0 E_C0 α₂ < 0 := by
  rw [liquidDropQuadEnergy_eq_fissility hE.ne']
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hE) (sub_neg.mpr hx))
    (sq_pos_of_ne_zero hα)

/-- Cubic Bohr–Wheeler fission potential `V(α) = a α² - b α³`. -/
def cubicFissionPotential (a b α : ℝ) : ℝ :=
  a * α ^ 2 - b * α ^ 3

/-- Saddle-point elongation `α_sad = 2 a / (3 b)`. -/
noncomputable def cubicSaddlePoint (a b : ℝ) : ℝ :=
  2 * a / (3 * b)

/-- Analytical cubic fission barrier height `B_f = 4 a³ / (27 b²)`. -/
noncomputable def cubicBarrierHeight (a b : ℝ) : ℝ :=
  4 * a ^ 3 / (27 * b ^ 2)

/-- Evaluation of the cubic potential at the saddle point yields `B_f = 4 a³ / (27 b²)`. -/
theorem cubicFissionPotential_at_saddle {a b : ℝ} (hb : b ≠ 0) :
    cubicFissionPotential a b (cubicSaddlePoint a b) = cubicBarrierHeight a b := by
  unfold cubicFissionPotential cubicSaddlePoint cubicBarrierHeight
  field_simp [hb]
  ring

/-- On the prolate/elongated half-line `α ≥ 0`, `B_f` is the global maximum of `a α² - b α³`. -/
theorem cubicFissionPotential_le_barrier_on_nonneg {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) :
    cubicFissionPotential a b α ≤ cubicBarrierHeight a b := by
  have hfac :
      cubicBarrierHeight a b - cubicFissionPotential a b α =
        b * (α - 2 * a / (3 * b)) ^ 2 * (α + a / (3 * b)) := by
    unfold cubicBarrierHeight cubicFissionPotential
    field_simp [hb.ne']
    ring
  have hlin : 0 ≤ α + a / (3 * b) :=
    add_nonneg hα (div_nonneg ha.le (mul_pos (by norm_num) hb).le)
  have hdiff : 0 ≤ cubicBarrierHeight a b - cubicFissionPotential a b α := by
    rw [hfac]
    exact mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) hlin
  linarith

/-- Increasing surface stiffness coefficient `a₁ < a₂` strictly raises the fission barrier `B_f`. -/
theorem cubicBarrierHeight_strictMono_a {a₁ a₂ b : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hb : 0 < b) :
    cubicBarrierHeight a₁ b < cubicBarrierHeight a₂ b := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have hpow : a₁ ^ 3 < a₂ ^ 3 := by
    have hdiff : a₂ ^ 3 - a₁ ^ 3 = (a₂ - a₁) * (a₂ ^ 2 + a₁ * a₂ + a₁ ^ 2) := by ring
    have hsum : 0 < a₂ ^ 2 + a₁ * a₂ + a₁ ^ 2 :=
      add_pos (add_pos (sq_pos_of_pos ha₂) (mul_pos ha₁ ha₂)) (sq_pos_of_pos ha₁)
    have hprod := mul_pos (sub_pos.mpr ha) hsum
    linarith
  unfold cubicBarrierHeight
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hpow (by norm_num))
    (mul_pos (by norm_num) (sq_pos_of_pos hb))

end BohrWheelerFissility

section HillWheelerBarrierTransmission

/-- Hill–Wheeler parabolic-barrier transmission probability `1 / (1 + exp(2π (V_B - E) / ℏω))`. -/
noncomputable def hillWheelerTransmission (V_B hbar_w E : ℝ) : ℝ :=
  1 / (1 + Real.exp (2 * Real.pi * (V_B - E) / hbar_w))

/-- At all energies, Hill–Wheeler transmission lies strictly inside `(0, 1)`. -/
theorem hillWheelerTransmission_bounds (V_B hbar_w E : ℝ) :
    0 < hillWheelerTransmission V_B hbar_w E ∧ hillWheelerTransmission V_B hbar_w E < 1 := by
  have hexp : 0 < Real.exp (2 * Real.pi * (V_B - E) / hbar_w) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (2 * Real.pi * (V_B - E) / hbar_w) := by linarith
  unfold hillWheelerTransmission
  constructor
  · exact div_pos one_pos hden
  · have hdiff :
        1 - 1 / (1 + Real.exp (2 * Real.pi * (V_B - E) / hbar_w)) =
          Real.exp (2 * Real.pi * (V_B - E) / hbar_w) /
            (1 + Real.exp (2 * Real.pi * (V_B - E) / hbar_w)) := by
      field_simp [hden.ne']
      ring
    have hpos : 0 < 1 - 1 / (1 + Real.exp (2 * Real.pi * (V_B - E) / hbar_w)) := by
      rw [hdiff]
      exact div_pos hexp hden
    linarith

/-- Half-transmission identity `T(V_B) = 1 / 2` exactly at the barrier crest `E = V_B`. -/
theorem hillWheelerTransmission_at_barrier {V_B hbar_w : ℝ} (hhw : hbar_w ≠ 0) :
    hillWheelerTransmission V_B hbar_w V_B = 1 / 2 := by
  unfold hillWheelerTransmission
  have hzero : 2 * Real.pi * (V_B - V_B) / hbar_w = 0 := by
    field_simp [hhw]
    ring
  rw [hzero, Real.exp_zero]
  norm_num

/-- Barrier reflection symmetry: `T(V_B + δ) + T(V_B - δ) = 1`. -/
theorem hillWheelerTransmission_symmetry {V_B hbar_w δ : ℝ} (hhw : hbar_w ≠ 0) :
    hillWheelerTransmission V_B hbar_w (V_B + δ) +
      hillWheelerTransmission V_B hbar_w (V_B - δ) = 1 := by
  set x : ℝ := 2 * Real.pi * δ / hbar_w
  have hneg : 2 * Real.pi * (V_B - (V_B + δ)) / hbar_w = -x := by
    dsimp [x]
    field_simp [hhw]
    ring
  have hpos : 2 * Real.pi * (V_B - (V_B - δ)) / hbar_w = x := by
    dsimp [x]
    field_simp [hhw]
    ring
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hd1 : 0 < 1 + (Real.exp x)⁻¹ := by positivity
  have hd2 : 0 < 1 + Real.exp x := by positivity
  unfold hillWheelerTransmission
  rw [hneg, hpos, Real.exp_neg]
  field_simp [hexp_pos.ne', hd1.ne', hd2.ne']
  ring

/-- Hill–Wheeler barrier transmission increases strictly with excitation energy `E`. -/
theorem hillWheelerTransmission_strictMono_energy {V_B hbar_w E₁ E₂ : ℝ}
    (hhw : 0 < hbar_w) (hE : E₁ < E₂) :
    hillWheelerTransmission V_B hbar_w E₁ < hillWheelerTransmission V_B hbar_w E₂ := by
  have harg : 2 * Real.pi * (V_B - E₂) / hbar_w < 2 * Real.pi * (V_B - E₁) / hbar_w := by
    have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hE V_B) hpi) hhw
  have hexp :
      Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w) <
        Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w) :=
    Real.exp_lt_exp.mpr harg
  have hd₁ : 0 < 1 + Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w) := by positivity
  have hd₂ : 0 < 1 + Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w) := by positivity
  unfold hillWheelerTransmission
  have hdiff :
      1 / (1 + Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w)) -
          1 / (1 + Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w)) =
        (Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w) -
            Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w)) /
          ((1 + Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w)) *
            (1 + Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w))) := by
    field_simp [hd₁.ne', hd₂.ne']
    ring
  have hpos :
      0 < 1 / (1 + Real.exp (2 * Real.pi * (V_B - E₂) / hbar_w)) -
        1 / (1 + Real.exp (2 * Real.pi * (V_B - E₁) / hbar_w)) := by
    rw [hdiff]
    exact div_pos (sub_pos.mpr hexp) (mul_pos hd₂ hd₁)
  linarith

/-- Exact log-odds inversion of the Hill–Wheeler curve: `log(T / (1 - T)) = 2π (E - V_B) / ℏω`. -/
theorem hillWheelerTransmission_logit_inversion {V_B hbar_w E : ℝ} (hhw : hbar_w ≠ 0) :
    Real.log (hillWheelerTransmission V_B hbar_w E / (1 - hillWheelerTransmission V_B hbar_w E)) =
      2 * Real.pi * (E - V_B) / hbar_w := by
  set x : ℝ := 2 * Real.pi * (V_B - E) / hbar_w
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden : 0 < 1 + Real.exp x := by linarith
  have hratio :
      (1 / (1 + Real.exp x)) / (1 - 1 / (1 + Real.exp x)) = Real.exp (-x) := by
    rw [Real.exp_neg]
    field_simp [hden.ne', hexp_pos.ne']
    ring
  have hneg : -x = 2 * Real.pi * (E - V_B) / hbar_w := by
    dsimp [x]
    field_simp [hhw]
    ring
  unfold hillWheelerTransmission
  change Real.log ((1 / (1 + Real.exp x)) / (1 - 1 / (1 + Real.exp x))) =
    2 * Real.pi * (E - V_B) / hbar_w
  rw [hratio, Real.log_exp, hneg]

/-- Sequential tunneling through two non-unit barriers is strictly weaker than either barrier alone. -/
theorem doubleHumped_sequential_transmission_lt_min {T_A T_B : ℝ}
    (hTA : 0 < T_A) (hTA1 : T_A < 1) (hTB : 0 < T_B) (hTB1 : T_B < 1) :
    T_A * T_B < min T_A T_B := by
  have hltA : T_A * T_B < T_A := by nlinarith [hTA, hTB1]
  have hltB : T_A * T_B < T_B := by nlinarith [hTB, hTA1]
  exact lt_min hltA hltB

end HillWheelerBarrierTransmission

end InfoGeometry.Nuclear.BohrWheelerFissilityAndHillWheelerBarrier
