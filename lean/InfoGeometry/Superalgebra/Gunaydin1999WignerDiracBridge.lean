/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import Mathlib.Tactic

/-!
-# Günaydin (1999): Conditional Wigner–Dirac Algebra Identities

The paper describes two three-gradings and states that a complex rotation `W`
maps a compact lowest-weight vector to a vector annihilated by the noncompact
lowering space. The algebraic lemmas below are conditional transfer results:
they assume operator conjugacy hypotheses and do not construct `W`, a unitary
representation, or the paper's superfield. In particular, the paper's stated
existence of a suitable `W` is not used as proof of the stronger operator
identity `n₋ = W g₋ W⁻¹`.

The finite `TripotentFrame` translation-composition lemma is an independent
matrix identity; it is not a formalization of Eq. (6-4).
-/

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

namespace InfoGeometry.Superalgebra.Gunaydin1999WignerDiracBridge

section WignerVsDirac

variable {A : Type*} [Ring A]

/-- Conditional ring-level transfer of a lowest-weight annihilation relation.

Assuming the operator identity `n_minus = W * g_minus * W_inv` and the left-inverse
law `W_inv * W = 1`, a vector annihilated by `g_minus` is carried to one annihilated
by `n_minus`. This is a valid algebraic implication, but the conjugacy equation is
an explicit hypothesis here: Günaydin (1999), around Eqs. (5-7)–(5-9), states the
existence of a rotation `W` with the resulting annihilation property and does not
derive this whole-space conjugacy identity. -/
theorem wigner_dirac_lowest_weight_intertwining
    (W W_inv g_minus n_minus Ω : A)
    (h_invL : W_inv * W = 1)
    (h_conj : n_minus = W * g_minus * W_inv)
    (h_lw : g_minus * Ω = 0) :
    n_minus * (W * Ω) = 0 := by
  rw [h_conj]
  calc W * g_minus * W_inv * (W * Ω)
      = W * g_minus * (W_inv * W) * Ω := by noncomm_ring
    _ = W * (g_minus * Ω) := by rw [h_invL, mul_one, mul_assoc]
    _ = 0 := by rw [h_lw, mul_zero]

/-- Conditional conjugation of a commutator grading relation.

If the two operators and the grading element satisfy the displayed conjugacy
hypotheses, then the commutator weight is preserved. The theorem does not
construct the rotation or conjugacies in Günaydin's representation. -/
theorem wigner_dirac_grading_conjugation
    (W W_inv h_g g_pm h_n n_pm : A) (c : ℤ)
    (h_invL : W_inv * W = 1)
    (h_hn : h_n = W * h_g * W_inv)
    (h_npm : n_pm = W * g_pm * W_inv)
    (h_comm : h_g * g_pm - g_pm * h_g = c • g_pm) :
    h_n * n_pm - n_pm * h_n = c • n_pm := by
  rw [h_hn, h_npm]
  calc (W * h_g * W_inv) * (W * g_pm * W_inv) - (W * g_pm * W_inv) * (W * h_g * W_inv)
      = W * h_g * (W_inv * W) * g_pm * W_inv - W * g_pm * (W_inv * W) * h_g * W_inv := by
        noncomm_ring
    _ = W * (h_g * g_pm - g_pm * h_g) * W_inv := by rw [h_invL]; noncomm_ring
    _ = W * (c • g_pm) * W_inv := by rw [h_comm]
    _ = c • (W * g_pm * W_inv) := by
        simp only [zsmul_eq_mul]
        have hz : ∀ Z : A, (c : A) * Z = Z * (c : A) := fun Z => by
          simpa using (Int.cast_commute c Z).eq
        calc W * ((c : A) * g_pm) * W_inv
            = (W * (c : A)) * g_pm * W_inv := by noncomm_ring
          _ = ((c : A) * W) * g_pm * W_inv := by rw [hz W]
          _ = (c : A) * (W * g_pm * W_inv) := by noncomm_ring

/-- Finite `TripotentFrame` translation-composition identity acting on any vector.

This is a consequence of the frame's explicitly defined multiplication law; it
does not formalize Günaydin's representation-theoretic superfield formula. -/
theorem superPoincareTrans_composition_on_vector (F : TripotentFrame A)
    (half Θ₁ X₁ Θ₂ X₂ W Ω : A)
    (h_two : half + half = 1)
    (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half Θ₁ X₁ * (F.superPoincareTrans half Θ₂ X₂ * (W * Ω)) =
      F.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁)) * (W * Ω) := by
  rw [← mul_assoc, F.superPoincareTrans_mul half Θ₁ X₁ Θ₂ X₂ h_two h_comm]

end WignerVsDirac

end InfoGeometry.Superalgebra.Gunaydin1999WignerDiracBridge
