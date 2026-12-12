/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.MonitorEvidence
import InfoGeometry.Routing.MonitorTraffic

set_option autoImplicit false

/-!
# Scaling Invariance, Sinkhorn Gauge Symmetry, and Distribution Shift Bounds

Establishes gauge invariances and quantitative shift stability across reweighted
observations and traffic tables:

1. `scaleTraffic` & `scaleTraffic_crossRatio_eq`:
   under strictly positive row/column Sinkhorn scalings `S_{ij} = u_i J_{ij} v_j`,
   all `2 × 2` minors rescale by `u_i u_k v_j v_l > 0` (preserving independence)
   and all positive cross-ratios `(J_{ij} J_{kl}) / (J_{il} J_{kj})` are
   strictly invariant.
2. `monitorError_shift_le`, `bayesRisk_shift_le`, & `bayesRisk_twoSided_shift`:
   exact upper and two-sided multiplicative envelopes on monitor classification
   error and irreducible Bayes risk under bounded likelihood-ratio shift
   `c * w x ≤ w' x ≤ C * w x`.
3. `chiSqFiber_smul`: positive 1-homogeneity of Pearson `χ²` separation.
-/

namespace InfoGeometry.Routing.MonitorScaling

open scoped BigOperators
open InfoGeometry.Routing.MonitorRisk
open InfoGeometry.Routing.MonitorEvidence
open InfoGeometry.Routing.MonitorTraffic

section SinkhornGaugeInvariance

variable {I J' : Type*}

/-- Positive diagonal (Sinkhorn-type) rescaling `S_{ij} = u_i J_{ij} v_j`. -/
def scaleTraffic (u : I → ℝ) (v : J' → ℝ) (J : Matrix I J' ℝ) : Matrix I J' ℝ :=
  fun i j => u i * J i j * v j

theorem scaleTraffic_minor_eq (u : I → ℝ) (v : J' → ℝ) (J : Matrix I J' ℝ)
    (i k : I) (j l : J') :
    let S := scaleTraffic u v J
    S i j * S k l - S i l * S k j =
      (u i * u k * v j * v l) * (J i j * J k l - J i l * J k j) := by
  intro S
  dsimp [S, scaleTraffic]
  ring

/-- Vanishing of `2 × 2` minors (statistical independence) is invariant under strictly positive
row and column Sinkhorn gauges. -/
theorem scaleTraffic_minors_zero_iff (u : I → ℝ) (v : J' → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (J : Matrix I J' ℝ) :
    (∀ i k : I, ∀ j l : J',
        scaleTraffic u v J i j * scaleTraffic u v J k l -
          scaleTraffic u v J i l * scaleTraffic u v J k j = 0) ↔
      (∀ i k : I, ∀ j l : J', J i j * J k l - J i l * J k j = 0) := by
  constructor
  · intro hS i k j l
    have hm := hS i k j l
    rw [scaleTraffic_minor_eq] at hm
    have hpos : u i * u k * v j * v l ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hu i).ne' (hu k).ne') (hv j).ne') (hv l).ne'
    exact (mul_eq_zero.mp hm).resolve_left hpos
  · intro hJ i k j l
    rw [scaleTraffic_minor_eq, hJ i k j l, mul_zero]

/-- **Aitchison / Log-Odds Cross-Ratio Invariance:**
On any positive `2 × 2` sub-block, Sinkhorn row and column gauges cancel identically in the
cross-ratio `(J_{ij} J_{kl}) / (J_{il} J_{kj})`. -/
theorem scaleTraffic_crossRatio_eq (u : I → ℝ) (v : J' → ℝ) (J : Matrix I J' ℝ)
    (i k : I) (j l : J') (hui : u i ≠ 0) (huk : u k ≠ 0) (hvj : v j ≠ 0) (hvl : v l ≠ 0) :
    let S := scaleTraffic u v J
    (S i j * S k l) / (S i l * S k j) = (J i j * J k l) / (J i l * J k j) := by
  intro S
  dsimp [S, scaleTraffic]
  have hden : u i * v l * (u k * v j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hui hvl) (mul_ne_zero huk hvj)
  calc
    ((u i * J i j * v j) * (u k * J k l * v l)) /
        ((u i * J i l * v l) * (u k * J k j * v j))
        = ((u i * v l * (u k * v j)) * (J i j * J k l)) /
            ((u i * v l * (u k * v j)) * (J i l * J k j)) := by ring
    _ = (J i j * J k l) / (J i l * J k j) := by
          rw [mul_div_mul_left _ _ hden]

end SinkhornGaugeInvariance

section DistributionShiftStability

variable {X : Type*} [Fintype X]

theorem monitorError_shift_le {O : Type*} (w w' : X → ℝ) {C : ℝ}
    (hshift : ∀ x, w' x ≤ C * w x) (v : X → O) (y : X → Bool) (d : O → Bool) :
    monitorError w' v y d ≤ C * monitorError w v y d := by
  unfold monitorError
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact hshift x
  · simp

theorem posWeight_shift_le {O : Type*} [DecidableEq O] (w w' : X → ℝ) {C : ℝ}
    (hshift : ∀ x, w' x ≤ C * w x) (v : X → O) (y : X → Bool) (o : O) :
    posWeight w' v y o ≤ C * posWeight w v y o := by
  unfold posWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact hshift x
  · simp

theorem negWeight_shift_le {O : Type*} [DecidableEq O] (w w' : X → ℝ) {C : ℝ}
    (hshift : ∀ x, w' x ≤ C * w x) (v : X → O) (y : X → Bool) (o : O) :
    negWeight w' v y o ≤ C * negWeight w v y o := by
  unfold negWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact hshift x
  · simp

/-- **Likelihood-Ratio Bayes Risk Envelope:**
If the shifted measure satisfies `w' x ≤ C * w x` (`0 ≤ C`), then irreducible Bayes error
satisfies `bayesRisk w' v y ≤ C * bayesRisk w v y`. -/
theorem bayesRisk_shift_le {O : Type*} [Fintype O] [DecidableEq O]
    (w w' : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hshift : ∀ x, w' x ≤ C * w x) (v : X → O) (y : X → Bool) :
    bayesRisk w' v y ≤ C * bayesRisk w v y := by
  unfold bayesRisk
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  have hp := posWeight_shift_le w w' hshift v y o
  have hn := negWeight_shift_le w w' hshift v y o
  rw [mul_min_of_nonneg _ _ hC]
  exact min_le_min hp hn

/-- Two-sided multiplicative envelope on Bayes risk under bounded likelihood-ratio shift
`c * w x ≤ w' x ≤ C * w x` with `0 ≤ c ≤ C`. -/
theorem bayesRisk_twoSided_shift {O : Type*} [Fintype O] [DecidableEq O]
    (w w' : X → ℝ) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hlo : ∀ x, c * w x ≤ w' x) (hhi : ∀ x, w' x ≤ C * w x) (v : X → O) (y : X → Bool) :
    c * bayesRisk w v y ≤ bayesRisk w' v y ∧ bayesRisk w' v y ≤ C * bayesRisk w v y := by
  refine ⟨?_, bayesRisk_shift_le w w' hC hhi v y⟩
  unfold bayesRisk
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [mul_min_of_nonneg _ _ hc]
  refine min_le_min ?_ ?_
  · unfold posWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> simp [hlo x]
  · unfold negWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> simp [hlo x]

/-- Positive 1-homogeneity of Pearson `χ²` separation. -/
theorem chiSqFiber_smul {O : Type*} [Fintype O] {c : ℝ} (hc : 0 < c) (a b : O → ℝ) :
    chiSqFiber (fun o => c * a o) (fun o => c * b o) = c * chiSqFiber a b := by
  unfold chiSqFiber
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hb : 0 < b o
  · have hcb : 0 < c * b o := mul_pos hc hb
    simp only [hb, hcb, ↓reduceIte]
    have hc_ne : c ≠ 0 := hc.ne'
    have hb_ne : b o ≠ 0 := hb.ne'
    field_simp [hc_ne, hb_ne]
  · have hcb : ¬ (0 < c * b o) := fun h => hb (pos_of_mul_pos_right h hc.le)
    simp [hb, hcb]

end DistributionShiftStability

end InfoGeometry.Routing.MonitorScaling
