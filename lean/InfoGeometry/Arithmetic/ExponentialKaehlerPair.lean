/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module
import InfoGeometry.Clifford.OrderedPauliIndependence

/-!
# Two arithmetic exponential discrepancies and the change of coefficients

The derivation is algebraic over the rationals. Evaluating the two discrepancies
reduces their independence to independence of two Kähler differentials. No
arithmetic independence theorem is assumed in that equivalence.
-/

noncomputable section
namespace InfoGeometry.Arithmetic.ExponentialKaehlerPair

open Complex KaehlerDifferential
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Clifford.OrderedPauliIndependence

def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

/-- The algebraic discrepancy is additive, even without an analytic chain rule. -/
theorem discrepancy_add (z w : ℂ) :
    discrepancy (z+w) = discrepancy z + discrepancy w := by
  have hz : (Complex.exp z * Complex.exp w)⁻¹ * Complex.exp z = (Complex.exp w)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (exp_ne_zero z), mul_one]
  have hw : (Complex.exp z * Complex.exp w)⁻¹ * Complex.exp w = (Complex.exp z)⁻¹ := by
    rw [mul_comm (Complex.exp z), mul_inv_rev, mul_assoc, inv_mul_cancel₀ (exp_ne_zero w), mul_one]
  unfold discrepancy
  rw [map_add, Complex.exp_add, Derivation.leibniz, smul_add, smul_smul, smul_smul, hz, hw]
  abel

theorem at_zero : discrepancy 0 = 0 := by
  have h := discrepancy_add 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem at_one :
    discrepancy 1 = (-(Complex.exp 1)⁻¹) • D ℚ ℂ (Complex.exp 1) := by
  rw [discrepancy, Derivation.map_one_eq_zero, zero_sub, neg_smul]

theorem differential_I : D ℚ ℂ I = 0 := by
  have h : D ℚ ℂ (I * I) = 0 := by rw [I_mul_I]; simp
  rw [Derivation.leibniz, ← add_smul] at h
  have hn : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) I_ne_zero
  exact (smul_eq_zero.mp h).resolve_left hn

theorem at_pi_I :
    discrepancy ((Real.pi : ℂ) * I) = I • D ℚ ℂ (Real.pi : ℂ) := by
  rw [discrepancy, Complex.exp_pi_mul_I, Derivation.leibniz, differential_I,
    map_neg, Derivation.map_one_eq_zero, neg_zero, smul_zero, smul_zero, zero_add, sub_zero]

/-- A full turn is invisible to exp. Its algebraic discrepancy is exactly
twice the half-turn differential. No nonvanishing premise is hidden. -/
theorem full_turn (z : ℂ) :
    discrepancy (z + 2 * (Real.pi : ℂ) * I) - discrepancy z =
      (2 * I) • D ℚ ℂ (Real.pi : ℂ) := by
  rw [discrepancy_add, add_sub_cancel_left, two_mul, add_mul, discrepancy_add, at_pi_I,
    ← add_smul, two_mul]

theorem independent_iff :
    LinearIndependent ℂ ![discrepancy 1, discrepancy ((Real.pi : ℂ) * I)] ↔
    LinearIndependent ℂ ![D ℚ ℂ (Complex.exp 1), D ℚ ℂ (Real.pi : ℂ)] := by
  rw [at_one, at_pi_I]
  exact LinearIndependent.pair_smul_smul_iff
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (exp_ne_zero 1))))
    (isUnit_iff_ne_zero.mpr I_ne_zero)

/-- The ordered matrix family has a real dependence at degrees zero and two. -/
theorem real_dependence (u v : ℝ) :
    ¬ LinearIndependent ℝ (fun d : Fin 2 →₀ ℕ =>
      (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1) := by
  let f := fun d : Fin 2 →₀ ℕ => (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hne : d ≠ 0 := by
    intro h
    have e := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h
    norm_num [d] at e
  have hz : f d = (u*u) • f 0 := by
    have hs := pauli_real_relations.2.2.2.1
    simp [f, d, pow_two, smul_smul, hs]
  intro hi
  have hs : LinearIndependent ℝ ![f d, f 0] := by
    have inj : Function.Injective ![d, (0 : Fin 2 →₀ ℕ)] := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    have hf : LinearIndependent ℝ f := hi
    convert hf.comp _ inj using 1
    funext i
    fin_cases i <;> rfl
  have h := (LinearIndependent.pair_iff.mp hs) 1 (-(u*u))
    (by rw [one_smul, hz, neg_smul, add_neg_cancel])
  exact one_ne_zero h.1

/-- The same ordered family can be independent for one coefficient field
and dependent for the other. Both statements use the original matrix type. -/
theorem coefficient_change {u v : ℝ} (h : AlgebraicIndependent ℚ ![u,v]) :
    let f := fun d : Fin 2 →₀ ℕ => (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1
    LinearIndependent ℚ f ∧ ¬ LinearIndependent ℝ f :=
  ⟨ordered_independent h, real_dependence u v⟩

end InfoGeometry.Arithmetic.ExponentialKaehlerPair
