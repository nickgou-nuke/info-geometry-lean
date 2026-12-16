/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentGraphGrassmannian
import InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Group.Commute.Units

set_option autoImplicit false

/-!
# Mixed oblique projections for two idempotents

This is the division-free algebraic core of Dereziński–Gaß, Appendix A.1–A.3.
The existing `transitionOperator P Q = 1 - (P - Q)²` is the paper's `Υ`
when `P = Π₁⁺`, `Q = Π₂⁺`. The point involutions are `invS P` and `invS Q`.

A native unit `u` must equal `transitionOperator P Q`. The mixed projection
`P u⁻¹ Q` has the same image as `P` and the same kernel as `Q`, as established
by four absorption identities and by explicit regular-action range/kernel
theorems. No half scalar, topology, positivity, or Hilbert-space completion
is assumed. The Kato owner supplies the commutation of the transition operator
with the two idempotents.
-/

namespace InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra

open InfoGeometry.Core.IdempotentGraphGrassmannian (transitionOperator)
open InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge
  (commute_diff_sq_left commute_diff_sq_right)
open InfoGeometry.OperatorAlgebra.PeirceSpine (invS P_mul_P')

variable {A : Type*} [Ring A]

theorem transition_swap (P Q : A) :
    transitionOperator Q P = transitionOperator P Q := by
  unfold transitionOperator
  noncomm_ring

/-- The sum-square form of `Υ`, with the factor four left uncancelled. -/
theorem transition_sum_square {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    transitionOperator P Q = (P + Q - 1) * (P + Q - 1) := by
  unfold transitionOperator
  noncomm_ring [hP, hQ]

theorem reflection_sum_square {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    (invS P + invS Q) * (invS P + invS Q) =
      (4 : A) * transitionOperator P Q := by
  unfold invS transitionOperator
  noncomm_ring [hP, hQ]

/-- Equation (A.3), which is already polynomial for arbitrary `P,Q`. -/
theorem transition_factorization (P Q : A) :
    transitionOperator P Q = (P + (1 - Q)) * (Q + (1 - P)) := by
  unfold transitionOperator
  noncomm_ring

theorem commute_transition_factors (P Q : A) :
    Commute (P + (1 - Q)) (Q + (1 - P)) := by
  change (P + (1 - Q)) * (Q + (1 - P)) =
    (Q + (1 - P)) * (P + (1 - Q))
  noncomm_ring

/-- The unit-domain equivalence of Proposition A.4. -/
theorem transition_isUnit_iff (P Q : A) :
    IsUnit (transitionOperator P Q) ↔
      IsUnit (P + (1 - Q)) ∧ IsUnit (Q + (1 - P)) := by
  rw [transition_factorization]
  exact (commute_transition_factors P Q).isUnit_mul_iff

theorem commute_transition_left {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute P (transitionOperator P Q) := by
  unfold transitionOperator
  exact (Commute.one_right P).sub_right (commute_diff_sq_left hP hQ)

theorem commute_transition_right {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute Q (transitionOperator P Q) := by
  unfold transitionOperator
  exact (Commute.one_right Q).sub_right (commute_diff_sq_right hP hQ)

theorem mul_transition_left {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    P * transitionOperator P Q = P * Q * P := by
  unfold transitionOperator
  noncomm_ring [hP, hQ, P_mul_P' hP, P_mul_P' hQ]

theorem mul_transition_right {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    Q * transitionOperator P Q = Q * P * Q := by
  simpa only [transition_swap P Q] using mul_transition_left hQ hP

theorem transition_mul_left {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    transitionOperator P Q * P = P * Q * P :=
  (commute_transition_left hP hQ).eq.symm.trans (mul_transition_left hP hQ)

theorem transition_mul_right {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    transitionOperator P Q * Q = Q * P * Q :=
  (commute_transition_right hP hQ).eq.symm.trans (mul_transition_right hP hQ)

theorem transition_eq_mixed_products {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    transitionOperator P Q = P * Q + (1 - Q) * (1 - P) := by
  unfold transitionOperator
  noncomm_ring [hP, hQ]

theorem inverse_commute_left {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Commute P (↑u⁻¹ : A) := by
  apply Commute.units_inv_right
  rw [hu]
  exact commute_transition_left hP hQ

theorem inverse_commute_right {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Commute Q (↑u⁻¹ : A) := by
  apply Commute.units_inv_right
  rw [hu]
  exact commute_transition_right hP hQ

/-- `Λ₁₂⁺` in the paper. Swapping `P,Q` gives `Λ₂₁⁺`. -/
def mixedProjection (P Q : A) (u : Aˣ) : A := P * (↑u⁻¹ : A) * Q

theorem mixedProjection_eq_inverse_product {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u = (↑u⁻¹ : A) * (P * Q) := by
  unfold mixedProjection
  rw [(inverse_commute_left hP hQ u hu).eq, mul_assoc]

theorem mixedProjection_left {P Q : A} (hP : P * P = P) (u : Aˣ) :
    P * mixedProjection P Q u = mixedProjection P Q u := by
  unfold mixedProjection
  simp only [mul_assoc, P_mul_P' hP]

theorem mixedProjection_right {P Q : A} (hQ : Q * Q = Q) (u : Aˣ) :
    mixedProjection P Q u * Q = mixedProjection P Q u := by
  unfold mixedProjection
  simp only [mul_assoc, hQ]

/-- The mixed projection is the identity on the image of the first projection. -/
theorem mixedProjection_mul_left {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u * P = P := by
  calc
    mixedProjection P Q u * P = (↑u⁻¹ : A) * (P * Q * P) := by
      rw [mixedProjection_eq_inverse_product hP hQ u hu]
      simp only [mul_assoc]
    _ = (↑u⁻¹ : A) * (transitionOperator P Q * P) := by
      rw [transition_mul_left hP hQ]
    _ = P := by rw [← hu, Units.inv_mul_cancel_left]

/-- The second projection is unchanged after applying the mixed projection. -/
theorem mul_mixedProjection_right {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Q * mixedProjection P Q u = Q := by
  calc
    Q * mixedProjection P Q u = (Q * (↑u⁻¹ : A)) * (P * Q) := by
      rw [mixedProjection_eq_inverse_product hP hQ u hu, mul_assoc]
    _ = ((↑u⁻¹ : A) * Q) * (P * Q) := by
      rw [(inverse_commute_right hP hQ u hu).eq]
    _ = (↑u⁻¹ : A) * (Q * P * Q) := by simp only [mul_assoc]
    _ = (↑u⁻¹ : A) * (transitionOperator P Q * Q) := by
      rw [transition_mul_right hP hQ]
    _ = Q := by rw [← hu, Units.inv_mul_cancel_left]

theorem mixedProjection_idempotent {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u * mixedProjection P Q u = mixedProjection P Q u := by
  calc
    mixedProjection P Q u * mixedProjection P Q u =
        mixedProjection P Q u * (P * mixedProjection P Q u) := by
      rw [mixedProjection_left hP]
    _ = (mixedProjection P Q u * P) * mixedProjection P Q u :=
      (mul_assoc _ _ _).symm
    _ = P * mixedProjection P Q u := by rw [mixedProjection_mul_left hP hQ u hu]
    _ = mixedProjection P Q u := mixedProjection_left hP u

/-- The complementary projection is `Λ₁₂⁻=(1-Q)u⁻¹(1-P)`. -/
theorem mixedProjection_add_complement {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u + mixedProjection (1 - Q) (1 - P) u = 1 := by
  have hQr := inverse_commute_right hP hQ u hu
  have hQr' : Commute (1 - Q) (↑u⁻¹ : A) :=
    (Commute.one_left _).sub_left hQr
  calc
    mixedProjection P Q u + mixedProjection (1 - Q) (1 - P) u =
        (↑u⁻¹ : A) * (P * Q + (1 - Q) * (1 - P)) := by
      unfold mixedProjection
      rw [(inverse_commute_left hP hQ u hu).eq, hQr'.eq]
      noncomm_ring
    _ = (↑u⁻¹ : A) * transitionOperator P Q := by
      rw [transition_eq_mixed_products hP hQ]
    _ = 1 := Units.inv_mul_of_eq hu

/-- Equality of image subspaces in the regular action, expressed as actual ranges. -/
theorem mixedProjection_range {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Set.range (fun x : A => mixedProjection P Q u * x) =
      Set.range (fun x : A => P * x) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨mixedProjection P Q u * y, ?_⟩
    dsimp only
    rw [← mul_assoc, mixedProjection_left hP]
  · rintro ⟨y, rfl⟩
    refine ⟨P * y, ?_⟩
    dsimp only
    rw [← mul_assoc, mixedProjection_mul_left hP hQ u hu]

/-- Equality of kernels in the regular action. -/
theorem mixedProjection_kernel_iff {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) (x : A) :
    mixedProjection P Q u * x = 0 ↔ Q * x = 0 := by
  constructor
  · intro hx
    calc
      Q * x = (Q * mixedProjection P Q u) * x := by
        rw [mul_mixedProjection_right hP hQ u hu]
      _ = Q * (mixedProjection P Q u * x) := mul_assoc _ _ _
      _ = 0 := by rw [hx, mul_zero]
  · intro hx
    calc
      mixedProjection P Q u * x = (mixedProjection P Q u * Q) * x := by
        rw [mixedProjection_right hQ]
      _ = mixedProjection P Q u * (Q * x) := mul_assoc _ _ _
      _ = 0 := by rw [hx, mul_zero]

section Endomorphisms

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The mixed operator has exactly the first projection's range on the actual module. -/
theorem mixedProjection_range_linearMap {P Q : Module.End R M}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : (Module.End R M)ˣ) (hu : (u : Module.End R M) = transitionOperator P Q) :
    LinearMap.range (mixedProjection P Q u) = LinearMap.range P := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨mixedProjection P Q u y, LinearMap.congr_fun (mixedProjection_left hP u) y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨P y, LinearMap.congr_fun (mixedProjection_mul_left hP hQ u hu) y⟩

/-- The mixed operator has exactly the second projection's kernel on the actual module. -/
theorem mixedProjection_ker_linearMap {P Q : Module.End R M}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : (Module.End R M)ˣ) (hu : (u : Module.End R M) = transitionOperator P Q) :
    LinearMap.ker (mixedProjection P Q u) = LinearMap.ker Q := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    calc
      Q x = (Q * mixedProjection P Q u) x := by rw [mul_mixedProjection_right hP hQ u hu]
      _ = Q (mixedProjection P Q u x) := rfl
      _ = 0 := by rw [hx, map_zero]
  · intro hx
    calc
      mixedProjection P Q u x = (mixedProjection P Q u * Q) x := by
        rw [mixedProjection_right hQ u]
      _ = mixedProjection P Q u (Q x) := rfl
      _ = 0 := by rw [hx, map_zero]

/-- The unit hypothesis constructs native complementarity of the mixed range and kernel. -/
theorem isCompl_mixed_range_ker {P Q : Module.End R M}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : (Module.End R M)ˣ) (hu : (u : Module.End R M) = transitionOperator P Q) :
    IsCompl (LinearMap.range P) (LinearMap.ker Q) := by
  have hE : IsIdempotentElem (mixedProjection P Q u) :=
    mixedProjection_idempotent hP hQ u hu
  have hc := LinearMap.IsIdempotentElem.isCompl hE
  rwa [mixedProjection_range_linearMap hP hQ u hu,
    mixedProjection_ker_linearMap hP hQ u hu] at hc

/-- Proposition A.5's mixed positive/negative subspaces are complementary. -/
theorem isCompl_mixed_ranges {P Q : Module.End R M}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : (Module.End R M)ˣ) (hu : (u : Module.End R M) = transitionOperator P Q) :
    IsCompl (LinearMap.range P) (LinearMap.range (1 - Q)) := by
  have hQi : IsIdempotentElem Q := hQ
  rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hQi]
  exact isCompl_mixed_range_ker hP hQ u hu

/-- The constructed mixed operator equals mathlib's canonical oblique projection. -/
theorem mixedProjection_eq_submodule_projection {P Q : Module.End R M}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : (Module.End R M)ˣ) (hu : (u : Module.End R M) = transitionOperator P Q) :
    mixedProjection P Q u =
      (LinearMap.range P).projection (LinearMap.ker Q)
        (isCompl_mixed_range_ker hP hQ u hu) := by
  have hE : IsIdempotentElem (mixedProjection P Q u) :=
    mixedProjection_idempotent hP hQ u hu
  simpa only [mixedProjection_range_linearMap hP hQ u hu,
    mixedProjection_ker_linearMap hP hQ u hu] using
      LinearMap.IsIdempotentElem.eq_projection hE

end Endomorphisms

end InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
