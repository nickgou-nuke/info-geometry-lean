/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.TrifactorDecomposition

/-!
# Trifactor Zeta Bridge

This file formalizes unconditional algebraic projector, spectral-collapse, and
symmetry-compatibility theorems for a tripotent operator `O_scale ^ 3 = O_scale`
in the three-sector decomposition `(P_zero, P_plus, P_minus)` of
`InfoGeometry.Canonical.TrifactorDecomposition`:

* active-sector projector `P_active := P_plus + P_minus` idempotence and
  mutual orthogonality with the vacuum projector `P_zero`;
* unconditional equivalence: for any tripotent `O_scale` (`O_scale ^ 3 = O_scale`),
  `P_zero O_scale • ρ = ρ ↔ (P_plus O_scale + P_minus O_scale) • ρ = 0 ↔ O_scale • ρ = 0`;
* preservation and compatibility of fixed-point symmetries `J ρ = ρ` commuting with `O_scale`.
-/

namespace InfoGeometry.GrandUnification.TrifactorZeta

open InfoGeometry.Canonical.TrifactorDecomposition

variable {R : Type*} [Ring R] [Invertible (2 : R)]
variable {H : Type*} [AddCommGroup H] [Module R H]

/-- Combined active-channel projector `P_plus O_scale + P_minus O_scale`. -/
def P_active (O_scale : R) : R :=
  P_plus O_scale + P_minus O_scale

/-- `P_active O_scale` simplifies unconditionally to `O_scale ^ 2`. -/
theorem P_active_eq_sq (O_scale : R) :
    P_active O_scale = O_scale ^ 2 := by
  have hpart := partition_of_unity O_scale
  have hp : P_zero O_scale = 1 - O_scale ^ 2 := rfl
  unfold P_active
  calc
    P_plus O_scale + P_minus O_scale = (P_zero O_scale + P_plus O_scale + P_minus O_scale) - P_zero O_scale := by
      abel
    _ = 1 - (1 - O_scale ^ 2) := by rw [hpart]; rfl
    _ = O_scale ^ 2 := by abel

/-- `P_zero` and `P_active` are complementary projectors adding to `1`. -/
theorem P_zero_add_P_active (O_scale : R) :
    P_zero O_scale + P_active O_scale = 1 := by
  unfold P_active
  rw [← add_assoc]
  exact partition_of_unity O_scale

/-- `P_active` is annihilated on the right by `P_zero` when `O_scale ^ 3 = O_scale`. -/
theorem P_active_mul_P_zero (O_scale : R) (hT : O_scale ^ 3 = O_scale) :
    P_active O_scale * P_zero O_scale = 0 := by
  rw [P_active_eq_sq]
  change O_scale ^ 2 * (1 - O_scale ^ 2) = 0
  have h4 : O_scale ^ 4 = O_scale ^ 2 := by
    calc
      O_scale ^ 4 = O_scale * O_scale ^ 3 := by noncomm_ring
      _ = O_scale * O_scale := by rw [hT]
      _ = O_scale ^ 2 := by noncomm_ring
  calc
    O_scale ^ 2 * (1 - O_scale ^ 2) = O_scale ^ 2 - O_scale ^ 4 := by noncomm_ring
    _ = O_scale ^ 2 - O_scale ^ 2 := by rw [h4]
    _ = 0 := sub_self _

/-- `P_zero` is annihilated on the right by `P_active` when `O_scale ^ 3 = O_scale`. -/
theorem P_zero_mul_P_active (O_scale : R) (hT : O_scale ^ 3 = O_scale) :
    P_zero O_scale * P_active O_scale = 0 := by
  rw [P_active_eq_sq]
  change (1 - O_scale ^ 2) * O_scale ^ 2 = 0
  have h4 : O_scale ^ 4 = O_scale ^ 2 := by
    calc
      O_scale ^ 4 = O_scale * O_scale ^ 3 := by noncomm_ring
      _ = O_scale * O_scale := by rw [hT]
      _ = O_scale ^ 2 := by noncomm_ring
  calc
    (1 - O_scale ^ 2) * O_scale ^ 2 = O_scale ^ 2 - O_scale ^ 4 := by noncomm_ring
    _ = O_scale ^ 2 - O_scale ^ 2 := by rw [h4]
    _ = 0 := sub_self _

/-- `P_active` is idempotent when `O_scale ^ 3 = O_scale`. -/
theorem P_active_idempotent (O_scale : R) (hT : O_scale ^ 3 = O_scale) :
    P_active O_scale * P_active O_scale = P_active O_scale := by
  rw [P_active_eq_sq]
  calc
    O_scale ^ 2 * O_scale ^ 2 = O_scale * O_scale ^ 3 := by noncomm_ring
    _ = O_scale * O_scale := by rw [hT]
    _ = O_scale ^ 2 := by noncomm_ring

/-- For a tripotent `O_scale ^ 3 = O_scale`, `P_zero`, `P_active`, and `O_scale`
characterize the exact same kernel/vacuum subspace. -/
theorem vacuum_sector_iff_active_vanish_iff_kernel (O_scale : R) (hT : O_scale ^ 3 = O_scale)
    (ρ : H) :
    (P_zero O_scale • ρ = ρ ↔ (P_plus O_scale + P_minus O_scale) • ρ = 0) ∧
      ((P_plus O_scale + P_minus O_scale) • ρ = 0 ↔ O_scale • ρ = 0) := by
  have hactive : P_plus O_scale + P_minus O_scale = O_scale ^ 2 := P_active_eq_sq O_scale
  have hcomp : P_zero O_scale • ρ + (P_plus O_scale + P_minus O_scale) • ρ = ρ := by
    rw [← add_smul, ← add_assoc, partition_of_unity O_scale, one_smul]
  constructor
  · constructor
    · intro hz
      rw [hz] at hcomp
      exact add_left_cancel (hcomp.trans (add_zero ρ).symm)
    · intro ha
      rw [ha, add_zero] at hcomp
      exact hcomp
  · constructor
    · intro ha
      rw [hactive] at ha
      calc
        O_scale • ρ = O_scale ^ 3 • ρ := by rw [hT]
        _ = (O_scale * O_scale ^ 2) • ρ := by rw [show O_scale ^ 3 = O_scale * O_scale ^ 2 by noncomm_ring]
        _ = O_scale • (O_scale ^ 2 • ρ) := mul_smul _ _ _
        _ = O_scale • 0 := by rw [ha]
        _ = 0 := smul_zero O_scale
    · intro hker
      rw [hactive, sq, mul_smul, hker, smul_zero]

/-- If the active `P_plus + P_minus` channels annihilate a state `ρ`, the partition of
unity for the tripotent projectors forces `ρ` to lie in the `P_zero` vacuum sector. -/
theorem state_in_vacuum_sector_of_active_channels_vanish (O_scale : R) (ρ : H)
    (h_chiral_anomaly : (P_plus O_scale + P_minus O_scale) • ρ = 0) :
    P_zero O_scale • ρ = ρ := by
  have h_part := partition_of_unity O_scale
  have h_sum : (P_zero O_scale + (P_plus O_scale + P_minus O_scale)) • ρ = ρ := by
    calc
      (P_zero O_scale + (P_plus O_scale + P_minus O_scale)) • ρ =
          (P_zero O_scale + P_plus O_scale + P_minus O_scale) • ρ := by rw [add_assoc]
      _ = 1 • ρ := congrArg (fun x => x • ρ) h_part
      _ = ρ := by rw [one_smul]
  rw [add_smul, h_chiral_anomaly, add_zero] at h_sum
  exact h_sum

/-- If a `J`-symmetric state `J ρ = ρ` has vanishing active `P_plus + P_minus` channel
projection, then `P_zero O_scale • ρ = ρ` and `J` fixes the `P_zero`-projected state. -/
theorem riemann_zeros_in_vacuum_sector (O_scale : R) (J : H → H) (ρ : H) (h_zero : J ρ = ρ)
    (h_chiral_anomaly : (P_plus O_scale + P_minus O_scale) • ρ = 0) :
    P_zero O_scale • ρ = ρ ∧ J (P_zero O_scale • ρ) = ρ := by
  have hvac : P_zero O_scale • ρ = ρ :=
    state_in_vacuum_sector_of_active_channels_vanish O_scale ρ h_chiral_anomaly
  refine ⟨hvac, ?_⟩
  rw [hvac]
  exact h_zero

end InfoGeometry.GrandUnification.TrifactorZeta
