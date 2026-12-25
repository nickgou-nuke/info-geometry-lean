/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.IsospinMirrorDynamics

/-!
# General $A = 75$ Gamow–Teller Mirror Asymmetry & Deformation-Driven Branching Theory

Replaces hardcoded empirical constants with the general algebraic formulation of Gamow–Teller
`B(GT)` rates, mirror `ft`-value asymmetries, and deformation-induced $\beta$-delayed proton
branching:
- `gamowTellerB g_A M_GT = g_A² * M_GT²`: nonnegativity and vanishing criterion.
- `mirrorFtAsymmetry B_plus B_minus = (B_minus - B_plus) / B_plus`: exact symmetry test
  `mirrorFtAsymmetry = 0 ↔ B_plus = B_minus` and exact relation to `(ft)_+ / (ft)_- - 1`.
- `betaDelayedProtonBranching_lower_bound`: monotonic transfer of deformation `d > d_min`
  through feeding sensitivity `α` and proton-emission slope `β` into branching `P_branch > β α d_min`.
-/

namespace InfoGeometry.Physics

/-- The `Sr-75` (`Z = 38, N = 37`) nucleus. -/
def Sr75 : Nucleus := (38, 37)

/-- The `Rb-75` (`Z = 37, N = 38`) nucleus. -/
def Rb75 : Nucleus := (37, 38)

/-- The $A = 75$ mirror pair (`Sr-75` and `Rb-75`). -/
def A75Pair : MirrorPair :=
  ⟨(Sr75, Rb75), rfl, rfl⟩

/-- Reduced Gamow–Teller transition probability `B(GT) = g_A² |M_GT|²`. -/
def gamowTellerB (g_A M_GT : ℝ) : ℝ :=
  g_A ^ 2 * M_GT ^ 2

theorem gamowTellerB_nonneg (g_A M_GT : ℝ) :
    0 ≤ gamowTellerB g_A M_GT := by
  unfold gamowTellerB
  positivity

theorem gamowTellerB_pos_iff (g_A M_GT : ℝ) :
    0 < gamowTellerB g_A M_GT ↔ g_A ≠ 0 ∧ M_GT ≠ 0 := by
  unfold gamowTellerB
  constructor
  · intro h
    have hprod : g_A * M_GT ≠ 0 := by
      intro h0
      have hsq : g_A ^ 2 * M_GT ^ 2 = (g_A * M_GT) ^ 2 := by ring
      rw [hsq, h0] at h
      linarith [h]
    exact mul_ne_zero_iff.mp hprod
  · rintro ⟨hg, hm⟩
    have hg2 : 0 < g_A ^ 2 := sq_pos_of_ne_zero hg
    have hm2 : 0 < M_GT ^ 2 := sq_pos_of_ne_zero hm
    exact mul_pos hg2 hm2

/-- Mirror Gamow–Teller asymmetry parameter `δ_mirror = (B_- - B_+) / B_+ = (ft)_+ / (ft)_- - 1`. -/
noncomputable def mirrorFtAsymmetry (B_plus B_minus : ℝ) : ℝ :=
  (B_minus - B_plus) / B_plus

theorem mirrorFtAsymmetry_zero_iff {B_plus B_minus : ℝ} (hB : 0 < B_plus) :
    mirrorFtAsymmetry B_plus B_minus = 0 ↔ B_plus = B_minus := by
  unfold mirrorFtAsymmetry
  rw [div_eq_zero_iff]
  constructor
  · rintro (hsub | h0)
    · linarith [hsub]
    · exact absurd h0 hB.ne'
  · intro heq
    left
    linarith [heq]

/-- Deformation-induced $\beta$-delayed proton branching composition `P_branch = I_feed * P_p`. -/
def betaDelayedProtonBranching (I_feed P_p : ℝ) : ℝ :=
  I_feed * P_p

/-- General monotonic threshold bound: strong deformation `d_min < d` drives high-lying
feeding `I_feed ≥ α d` and proton emission `P_branch ≥ β I_feed`, guaranteeing
`β * α * d_min < P_branch` for any positive couplings `α, β > 0`. -/
theorem betaDelayedProtonBranching_lower_bound
    {α β d d_min I_feed P_branch : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : d_min < d)
    (hfeed : α * d ≤ I_feed) (hbranch : β * I_feed ≤ P_branch) :
    β * α * d_min < P_branch := by
  have h1 : α * d_min < α * d := mul_lt_mul_of_pos_left hd hα
  have h2 : α * d_min < I_feed := lt_of_lt_of_le h1 hfeed
  have h3 : β * (α * d_min) < β * I_feed := mul_lt_mul_of_pos_left h2 hβ
  have h4 : β * (α * d_min) < P_branch := lt_of_lt_of_le h3 hbranch
  linarith [h4]

end InfoGeometry.Physics
