/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.MatrixTraceBimodulePairingNative
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict production and commutator tangency

The dual-to-state convention agrees with `GenericMetriplecticFlow.System.M`.
First characterize the velocities attainable by *some* symmetric positive
semidefinite mobility with a specified energy constraint. Then keep the
mobility fixed and test tangency to the real matrix similarity orbit.

These are pointwise results. The trace weight must commute with the state.
Interpreting its covector as an entropy differential requires a separate
derivative theorem. No positivity preservation or convergence is asserted.
-/

noncomputable section

namespace InfoGeometry.Thermo.EntropyTransversality

open InfoGeometry.Physics

section Mobility

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a symmetric positive semidefinite mobility, zero production forces
the entire dissipative velocity to vanish, even when the mobility is singular. -/
theorem production_zero_iff (M : Module.Dual ℝ V →ₗ[ℝ] V)
    (hsym : ∀ α β : Module.Dual ℝ V, α (M β) = β (M α))
    (hpos : ∀ α : Module.Dual ℝ V, 0 ≤ α (M α))
    (s : Module.Dual ℝ V) : s (M s) = 0 ↔ M s = 0 := by
  constructor
  · intro hz
    apply (Module.forall_dual_apply_eq_zero_iff ℝ (M s)).mp
    intro β
    have hq : ∀ t : ℝ, 0 ≤ β (M β) * (t * t) + (2 * β (M s)) * t + s (M s) := by
      intro t
      have h := hpos (t • β + s)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul] at h
      rw [hsym s β] at h
      linarith only [h]
    have hd := discrim_le_zero hq
    rw [discrim, hz, mul_zero, sub_zero] at hd
    have he := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
    linarith only [he]
  · intro hz
    rw [hz, map_zero]

/-- Exact inverse problem at one state. For a strictly producing velocity
`v`, the rank-one map `α ↦ α(v) v / s(v)` realizes it and annihilates `h`. -/
theorem exists_mobility_iff (h s : Module.Dual ℝ V) (v : V) :
    (∃ M : Module.Dual ℝ V →ₗ[ℝ] V,
      (∀ α β : Module.Dual ℝ V, α (M β) = β (M α)) ∧
      (∀ α : Module.Dual ℝ V, 0 ≤ α (M α)) ∧ M h = 0 ∧ M s = v) ↔
    h v = 0 ∧ (v = 0 ∨ 0 < s v) := by
  constructor
  · rintro ⟨M, hsym, hpos, hh, rfl⟩
    refine ⟨by rw [hsym h s, hh, map_zero], ?_⟩
    rcases (hpos s).eq_or_lt with hz | hp
    · exact Or.inl ((production_zero_iff M hsym hpos s).mp hz.symm)
    · exact Or.inr hp
  · rintro ⟨hh, rfl | hp⟩
    · exact ⟨0, by simp⟩
    refine ⟨(Module.Dual.eval ℝ V v).smulRight ((s v)⁻¹ • v), ?_, ?_, ?_, ?_⟩
    · intro α β
      simp only [LinearMap.smulRight_apply, Module.Dual.eval_apply, map_smul, smul_eq_mul]
      ring
    · intro α
      simp only [LinearMap.smulRight_apply, Module.Dual.eval_apply, map_smul, smul_eq_mul]
      rw [mul_left_comm, ← sq]
      exact mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _)
    · simp [hh]
    · exact smul_inv_smul₀ hp.ne' v

end Mobility

section Matrices

variable {n : Type*} [Fintype n]

/-- The trace weight as an algebraic covector on the full matrix algebra. -/
def traceCovector (G : TraceOperatorSpace n) : Module.Dual ℝ (TraceOperatorSpace n) :=
  (Matrix.traceLinearMap n ℝ ℝ).comp (LinearMap.mulLeft ℝ G)

/-- The annihilator of the commutator tangent space is the centralizer,
under the nondegenerate trace pairing. -/
theorem annihilates_commutators_iff (G ρ : TraceOperatorSpace n) :
    (∀ K, traceCovector G (commutatorActionNative K ρ) = 0) ↔ Commute G ρ := by
  have h (K : TraceOperatorSpace n) : Matrix.trace ((G * ρ - ρ * G) * K) =
      -traceCovector G (commutatorActionNative K ρ) := by
    rw [← matrix_trace_inner_derivation_cyclic]
    change Matrix.trace (G * (ρ * K - K * ρ)) = -Matrix.trace (G * (K * ρ - ρ * K))
    rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]
  constructor
  · intro hz
    have hc : G * ρ - ρ * G = 0 := by
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro K
      rw [h K, hz K, neg_zero, Matrix.zero_mul, Matrix.trace_zero]
    exact sub_eq_zero.mp hc
  · intro hc K
    have he := h K
    rw [hc.eq, sub_self, Matrix.zero_mul, Matrix.trace_zero] at he
    exact neg_eq_zero.mp he.symm

variable (ρ H G : TraceOperatorSpace n)
  (M : Module.Dual ℝ (TraceOperatorSpace n) →ₗ[ℝ] TraceOperatorSpace n)

/-- A commutator velocity with an added Onsager response. -/
def velocity : TraceOperatorSpace n := commutatorActionNative H ρ + M (traceCovector G)

theorem energy_rate_zero (hsym : ∀ α β : Module.Dual ℝ (TraceOperatorSpace n), α (M β) = β (M α))
    (hH : M (traceCovector H) = 0) :
    traceCovector H (velocity ρ H G M) = 0 := by
  have h : traceCovector H (commutatorActionNative H ρ) = 0 :=
    commutator_tracePairing_energyOrthogonal H ρ
  rw [velocity, map_add, h, hsym, hH, map_zero, add_zero]

theorem production_pos_iff (hsym : ∀ α β : Module.Dual ℝ (TraceOperatorSpace n), α (M β) = β (M α))
    (hpos : ∀ α : Module.Dual ℝ (TraceOperatorSpace n), 0 ≤ α (M α)) (hc : Commute G ρ) :
    0 < traceCovector G (velocity ρ H G M) ↔ M (traceCovector G) ≠ 0 := by
  rw [velocity, map_add, (annihilates_commutators_iff G ρ).mpr hc H, zero_add]
  have he := production_zero_iff M hsym hpos (traceCovector G)
  exact ⟨fun hp hz => hp.ne' (he.mpr hz),
    fun hn => lt_of_le_of_ne (hpos _) (Ne.symm (mt he.mp hn))⟩

/-- With a commuting entropy gradient, strict production is equivalent to
leaving the commutator tangent space. No orthogonal splitting is assumed. -/
theorem production_pos_iff_transverse
    (hsym : ∀ α β : Module.Dual ℝ (TraceOperatorSpace n), α (M β) = β (M α))
    (hpos : ∀ α : Module.Dual ℝ (TraceOperatorSpace n), 0 ≤ α (M α)) (hc : Commute G ρ) :
    0 < traceCovector G (velocity ρ H G M) ↔
      ¬ ∃ K, velocity ρ H G M = commutatorActionNative K ρ := by
  constructor
  · rintro hp ⟨K, hK⟩
    rw [hK, (annihilates_commutators_iff G ρ).mpr hc K] at hp
    exact (lt_irrefl _ hp)
  · intro ht
    apply (production_pos_iff ρ H G M hsym hpos hc).mpr
    intro hz
    exact ht ⟨H, by rw [velocity, hz, add_zero]⟩

end Matrices

end InfoGeometry.Thermo.EntropyTransversality
