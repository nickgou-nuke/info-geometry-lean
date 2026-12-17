/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Dynamics.MonodromyTraceExamples
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Winding with and without a marked one-turn operator

For the complex rank-two logarithmic monodromy the conjugacy class of a positive
power depends only on its phase. A marked one-turn operator distinguishes all
powers even when both matrices are transported to a different frame.
-/

namespace InfoGeometry.Dynamics.JordanWindingInvariant

open Matrix
open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Dynamics.MonodromyTraceExamples

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The full matrix distinguishes powers even when the phase repeats. -/
theorem power_injective (h : ℂ) :
    Function.Injective (fun k : ℕ => hadjiivanovMonodromy h ^ k) := by
  intro k l he
  change hadjiivanovMonodromy h ^ k = hadjiivanovMonodromy h ^ l at he
  have ha : lcftPhase h ^ k = lcftPhase h ^ l := by
    rw [← hadjiivanovMonodromy_pow_00, he, hadjiivanovMonodromy_pow_00]
  have hk := hadjiivanovMonodromy_winding_readout h k
  rw [he, ha, hadjiivanovMonodromy_winding_readout] at hk
  exact_mod_cast hk.symm

/-- For positive windings with equal phase, the diagonal matrix with entries
`l` and `k` scales the upper-right shear from the first winding to the second. -/
theorem conjugate_of_phase_eq (h : ℂ) {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (ha : lcftPhase h ^ k = lcftPhase h ^ l) :
    IsConj (hadjiivanovMonodromy h ^ k) (hadjiivanovMonodromy h ^ l) := by
  let S : Mat := !![(l : ℂ), 0; 0, (k : ℂ)]
  have hs : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [S, Matrix.det_fin_two] using
      mul_ne_zero (Nat.cast_ne_zero.mpr hl : (l : ℂ) ≠ 0) (Nat.cast_ne_zero.mpr hk : (k : ℂ) ≠ 0)
  refine ⟨hs.unit, ?_⟩
  rw [SemiconjBy, hs.unit_spec, hadjiivanovMonodromy_pow, hadjiivanovMonodromy_pow, ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, upperJordan, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The complete conjugacy invariant on the powers consists of the scalar phase
and the indication of whether the winding is zero. -/
theorem isConj_power_iff (h : ℂ) (k l : ℕ) :
    IsConj (hadjiivanovMonodromy h ^ k) (hadjiivanovMonodromy h ^ l) ↔
      lcftPhase h ^ k = lcftPhase h ^ l ∧ (k = 0 ↔ l = 0) := by
  have hid (n : ℕ) : hadjiivanovMonodromy h ^ n = 1 ↔ n = 0 := by
    constructor
    · intro he
      apply power_injective h
      exact he.trans (pow_zero _).symm
    · rintro rfl
      exact pow_zero _
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · obtain ⟨S, hS⟩ := hc
      have ht := Matrix.trace_units_conj S (hadjiivanovMonodromy h ^ k)
      rw [S.mul_inv_eq_iff_eq_mul.mpr hS.eq, hadjiivanovMonodromy_pow_trace, hadjiivanovMonodromy_pow_trace] at ht
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ht.symm
    · constructor
      · intro hk
        rw [hk, pow_zero, isConj_one_right, hid] at hc
        exact hc
      · intro hl
        rw [hl, pow_zero, isConj_one_left, hid] at hc
        exact hc
  · rintro ⟨ha, hz⟩
    by_cases hk : k = 0
    · have he : k = l := hk.trans (hz.mp hk).symm
      subst l
      exact IsConj.refl _
    · exact conjugate_of_phase_eq h hk (mt hz.mpr hk) ha

/-- At zero conformal weight, one and two turns are indistinguishable by any
function on the conjugacy classes of a single matrix. -/
theorem no_invariant_decoder :
    ¬ ∃ f : Mat → ℕ, (∀ A B, IsConj A B → f A = f B) ∧
      ∀ k : ℕ, f (hadjiivanovMonodromy 0 ^ k) = k := by
  rintro ⟨f, hinv, hread⟩
  have hc := conjugate_of_phase_eq 0 (by decide : 1 ≠ (0 : ℕ))
    (by decide : 2 ≠ (0 : ℕ)) (by simp [lcftPhase])
  have he := hinv _ _ hc
  rw [hread, hread] at he
  exact absurd he (by decide)

/-- A marked generator is sufficient for uniqueness under every simultaneous
change of frame. Here `B` denotes the transported one-turn operator. -/
theorem marked_power_iff (h : ℂ) (S : Matˣ) (B : Mat)
    (hS : SemiconjBy (S : Mat) (hadjiivanovMonodromy h) B) (k l : ℕ) :
    SemiconjBy (S : Mat) (hadjiivanovMonodromy h ^ k) (B ^ l) ↔ k = l := by
  constructor
  · intro hk
    exact power_injective h (S.mul_right_inj.mp (hk.eq.trans (hS.pow_right l).eq.symm))
  · rintro rfl
    exact hS.pow_right k

/-- At zero weight one can decode the winding by a matrix equation in any
frame, using the transported one-turn shear as the unit of measurement. -/
theorem marked_shear_iff (S : Matˣ) (B : Mat)
    (hS : SemiconjBy (S : Mat) (hadjiivanovMonodromy 0) B) (k l : ℕ) :
    B ^ k - 1 = (l : ℂ) • (B - 1) ↔ k = l := by
  have shear : hadjiivanovMonodromy 0 ^ l - 1 =
      (l : ℂ) • (hadjiivanovMonodromy 0 - 1) := by
    rw [hadjiivanovMonodromy_pow_winding, hadjiivanovMonodromy_phase_nilpotent]
    simp [lcftPhase, smul_smul]
  have transported : B ^ l - 1 = (l : ℂ) • (B - 1) := by
    apply S.mul_left_inj.mp
    rw [sub_mul, one_mul, ← (hS.pow_right l).eq, smul_mul_assoc, sub_mul, one_mul, ← hS.eq]
    simpa only [mul_sub, mul_one, mul_smul_comm] using
      congrArg (fun A : Mat => (S : Mat) * A) shear
  rw [← transported, sub_left_inj]
  constructor
  · intro he
    apply (marked_power_iff 0 S B hS k l).mp
    rw [← he]
    exact hS.pow_right k
  · rintro rfl
    rfl

/-- A decoder invariant under every change of frame exists exactly when the
phase powers are injective. On this family the trace then suffices. -/
theorem invariant_decoder_iff (h : ℂ) :
    (∃ f : Mat → ℕ, (∀ A B, IsConj A B → f A = f B) ∧
      ∀ k : ℕ, f (hadjiivanovMonodromy h ^ k) = k) ↔
      Function.Injective (fun k : ℕ => lcftPhase h ^ k) := by
  constructor
  · rintro ⟨f, hinv, hread⟩ k l he
    change lcftPhase h ^ k = lcftPhase h ^ l at he
    have hc := conjugate_of_phase_eq h (Nat.succ_ne_zero k) (Nat.succ_ne_zero l)
      (by rw [pow_succ, pow_succ, he])
    have eq := hinv _ _ hc
    rw [hread, hread] at eq
    exact Nat.succ.inj eq
  · intro hinj
    let t : ℕ → ℂ := fun k => 2 * lcftPhase h ^ k
    have ht : Function.Injective t := by
      intro k l he
      exact hinj (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)
    refine ⟨fun A => Function.invFun t A.trace, ?_, ?_⟩
    · rintro A B ⟨S, hS⟩
      have htrace := Matrix.trace_units_conj S A
      rw [S.mul_inv_eq_iff_eq_mul.mpr hS.eq] at htrace
      exact congrArg (Function.invFun t) htrace.symm
    · intro k
      change Function.invFun t ((hadjiivanovMonodromy h ^ k).trace) = k
      rw [hadjiivanovMonodromy_pow_trace]
      exact Function.leftInverse_invFun ht k

/-- At weight `i/2`, even a single scalar trace distinguishes every power. -/
theorem trace_injective_at_I_half :
    Function.Injective (fun k : ℕ => ((hadjiivanovMonodromy (Complex.I / 2)) ^ k).trace) := by
  intro k l he
  simp only [hadjiivanovMonodromy_pow_trace, phase_at_I_half] at he
  have hp := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at hp
  exact (pow_right_strictMono₀ (Real.one_lt_exp_iff.mpr Real.pi_pos)).injective hp

end InfoGeometry.Dynamics.JordanWindingInvariant
