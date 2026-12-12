/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.Algebra.TripotentLeftRightPeirceProjectors
import InfoGeometry.Routing.BalancedContext
import InfoGeometry.LLM.RouterComposition
import Mathlib.Tactic

/-!
# Nine-Corner Peirce MoE Routing and Collision-Aggregation Counterexample

Establishes the noncommutative associative Peirce routing geometry and the
token-vs-address aggregation separation:

1. `tripotent_of_commuting_involutions`: any pair of commuting involutions
   `K₁² = K₂² = 1` generates an algebraic tripotent `T = (1 / 2) • (K₁ + K₂)`
   (`T^3 = T`).
2. `peirceSector_card`, `peripheralSector_card`, `bank_maxima_total`: the nine
   left/right Peirce corners split into `1` neutral center `(zero, zero)` and
   `8` peripheral sectors (`8 × 32 = 256` experts).
3. `peirceBankMixture_shared_projection`: applying `P₀ (·) P₀` to a noncommutative
   mixture of one shared center operator and eight peripheral routed banks
   recovers the shared center projection identically.
4. `invisible_swap`: swapping two tokens that collide on the same memory address
   leaves aggregated address-level traffic (`edgeCost = 0`) unchanged while every
   per-token assignment flips.
-/

namespace InfoGeometry.LLM.PeirceRouter

open scoped BigOperators
open InfoGeometry.Physics.Algebra
open InfoGeometry.Routing.BalancedContext

section CommutingInvolutionsAndPeirceSectors

/-- Two commuting involutions `K₁² = K₂² = 1` produce a tripotent midpoint `T^3 = T`. -/
theorem tripotent_of_commuting_involutions {R : Type*} [Ring R] [Algebra ℝ R]
    (K₁ K₂ : R) (hK₁ : K₁ * K₁ = 1) (hK₂ : K₂ * K₂ = 1) (hcomm : K₁ * K₂ = K₂ * K₁) :
    let T : R := (1 / 2 : ℝ) • (K₁ + K₂)
    T * T * T = T := by
  intro T
  have h121 : K₁ * K₂ * K₁ = K₂ := by
    calc
      K₁ * K₂ * K₁ = K₂ * K₁ * K₁ := by rw [hcomm]
      _ = K₂ * (K₁ * K₁) := by rw [mul_assoc]
      _ = K₂ := by rw [hK₁, mul_one]
  have h122 : K₁ * K₂ * K₂ = K₁ := by
    calc
      K₁ * K₂ * K₂ = K₁ * (K₂ * K₂) := by rw [mul_assoc]
      _ = K₁ := by rw [hK₂, mul_one]
  have hsum : (K₁ + K₂) * (K₁ + K₂) * (K₁ + K₂) = (4 : ℝ) • (K₁ + K₂) := by
    have hexpand :
        (K₁ + K₂) * (K₁ + K₂) * (K₁ + K₂) =
          K₁ * K₁ * K₁ + K₁ * K₁ * K₂ + K₁ * K₂ * K₁ + K₁ * K₂ * K₂ +
            K₂ * K₁ * K₁ + K₂ * K₁ * K₂ + K₂ * K₂ * K₁ + K₂ * K₂ * K₂ := by
      noncomm_ring
    rw [hexpand, ← hcomm]
    simp only [hK₁, hK₂, one_mul, h121, h122]
    rw [show (4 : ℝ) • (K₁ + K₂) = (K₁ + K₂) + (K₁ + K₂) + (K₁ + K₂) + (K₁ + K₂) by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
      simp only [add_smul, one_smul]]
    abel
  have hTcube :
      T * T * T =
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ)) •
          ((K₁ + K₂) * (K₁ + K₂) * (K₁ + K₂)) := by
    dsimp [T]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  have hhalf : (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * 4 = 1 / 2 := by norm_num
  rw [hTcube, hsum, smul_smul, hhalf]

/-- All nine left/right Peirce corners indexed by pairs of `PeirceSign`. -/
abbrev PeirceSector := PeirceSign × PeirceSign

/-- The eight peripheral routed corners excluding the neutral shared center `(zero, zero)`. -/
abbrev PeripheralSector := {s : PeirceSector // s ≠ (.zero, .zero)}

theorem peirceSector_card : Fintype.card PeirceSector = 9 := by
  decide

theorem peripheralSector_card : Fintype.card PeripheralSector = 8 := by
  decide

theorem bank_maxima_total : Fintype.card PeripheralSector * 32 = 256 := by
  rw [peripheralSector_card]

/-- Noncommutative mixture of a shared operator in the `(zero, zero)` neutral center
and weighted operators across the eight peripheral Peirce sectors. -/
noncomputable def peirceBankMixture {R : Type*} [Ring R] [Algebra ℝ R]
    (e : R) (Yshared : R) (w : PeripheralSector → ℝ) (Y : PeripheralSector → R) : R :=
  jointPeirceProjector e .zero .zero Yshared +
    ∑ s : PeripheralSector, w s • jointPeirceProjector e s.1.1 s.1.2 (Y s)

/-- Projecting the full mixture onto the neutral `(zero, zero)` shared corner annihilates all
eight peripheral routed sectors identically inside any associative real algebra. -/
theorem peirceBankMixture_shared_projection {R : Type*} [Ring R] [Algebra ℝ R]
    {e : R} (he : e * e * e = e)
    (Yshared : R) (w : PeripheralSector → ℝ) (Y : PeripheralSector → R) :
    jointPeirceProjector e .zero .zero (peirceBankMixture e Yshared w Y) =
      jointPeirceProjector e .zero .zero Yshared := by
  unfold peirceBankMixture
  rw [map_add, map_sum]
  have hshared :
      jointPeirceProjector e .zero .zero (jointPeirceProjector e .zero .zero Yshared) =
        jointPeirceProjector e .zero .zero Yshared := by
    change (jointPeirceProjector e .zero .zero * jointPeirceProjector e .zero .zero) Yshared = _
    rw [jointPeirceProjector_mul_self he .zero .zero]
  have hperiph :
      ∑ s : PeripheralSector,
          jointPeirceProjector e .zero .zero
            (w s • jointPeirceProjector e s.1.1 s.1.2 (Y s)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro s _
    rw [map_smul]
    have hkill : jointPeirceProjector e .zero .zero
        (jointPeirceProjector e s.1.1 s.1.2 (Y s)) = 0 := by
      rcases s with ⟨⟨a, b⟩, hs⟩
      by_cases ha : a = .zero
      · have hb : b ≠ .zero := fun hb0 => hs (by subst ha; subst hb0; rfl)
        simp only [jointPeirceProjector_apply]
        calc
          peirceProjector e .zero *
              ((peirceProjector e a * (Y ⟨(a, b), hs⟩ * peirceProjector e b)) *
                peirceProjector e .zero)
              = peirceProjector e .zero *
                  (peirceProjector e a * Y ⟨(a, b), hs⟩ *
                    (peirceProjector e b * peirceProjector e .zero)) := by
                  simp [mul_assoc]
          _ = 0 := by
              rw [peirceProjector_mul_eq_zero_of_ne he hb, mul_zero, mul_zero]
      · have hzero_a : (.zero : PeirceSign) ≠ a := fun h => ha h.symm
        simp only [jointPeirceProjector_apply]
        calc
          peirceProjector e .zero *
              ((peirceProjector e a * (Y ⟨(a, b), hs⟩ * peirceProjector e b)) *
                peirceProjector e .zero)
              = (peirceProjector e .zero * peirceProjector e a) *
                  ((Y ⟨(a, b), hs⟩ * peirceProjector e b) * peirceProjector e .zero) := by
                  simp [mul_assoc]
          _ = 0 := by
              rw [peirceProjector_mul_eq_zero_of_ne he hzero_a, zero_mul]
    rw [hkill, smul_zero]
  rw [hshared, hperiph, add_zero]

end CommutingInvolutionsAndPeirceSectors

section CollisionSwapCounterexample

private noncomputable def swapBefore (t e : Fin 2) : ℝ :=
  if t = e then 1 / 2 else 0

private noncomputable def swapAfter (t e : Fin 2) : ℝ :=
  if t ≠ e then 1 / 2 else 0

/-- Regression counterexample: when two colliding tokens swap experts, address-aggregated
traffic matches (`edgeCost = 0`) while every per-token expert weight strictly flips. -/
theorem invisible_swap :
    let Jbefore : Fin 2 → ℝ := fun e => ∑ t : Fin 2, swapBefore t e
    let Jafter : Fin 2 → ℝ := fun e => ∑ t : Fin 2, swapAfter t e
    (∀ e, 0 < Jbefore e ∧ 0 < Jafter e) ∧
      (∑ e : Fin 2, edgeCost (Jbefore e) (Jafter e)) = 0 ∧
      (∀ t e, swapBefore t e ≠ swapAfter t e) := by
  dsimp only
  have hJb : ∀ e : Fin 2, (∑ t : Fin 2, swapBefore t e) = 1 / 2 := by
    intro e
    fin_cases e <;> simp [swapBefore]
  have hJa : ∀ e : Fin 2, (∑ t : Fin 2, swapAfter t e) = 1 / 2 := by
    intro e
    fin_cases e <;> simp [swapAfter]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [hJb e, hJa e]
    norm_num
  · refine Finset.sum_eq_zero ?_
    intro e _
    rw [hJb e, hJa e]
    simp [edgeCost]
  · intro t e
    fin_cases t <;> fin_cases e <;> norm_num [swapBefore, swapAfter]

end CollisionSwapCounterexample

end InfoGeometry.LLM.PeirceRouter
