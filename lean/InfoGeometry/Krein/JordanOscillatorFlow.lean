/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Jordan-chain evolution and the null pairing

A two-coordinate Jordan model for the evolution in Mannheim's section IV.
This is a finite-dimensional algebraic model, not the spectral decomposition
of the standard self-adjoint harmonic oscillator.
-/
noncomputable section

namespace InfoGeometry.Krein.JordanOscillatorFlow

open Complex

def flow (E z a b : ℂ) : ℂ × ℂ :=
  let p := Complex.exp (-I * E * z)
  (p * (a - I * z * b), p * b)

def hamiltonian (E : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (E * v.1 + v.2, E * v.2)

def nilpotent (v : ℂ × ℂ) : ℂ × ℂ := (v.2, 0)

theorem nilpotent_sq (v : ℂ × ℂ) : nilpotent (nilpotent v) = (0, 0) := rfl

theorem nilpotent_nonzero : nilpotent (0, 1) ≠ (0, 0) := by
  norm_num [nilpotent]

theorem flow_first_deriv (E z a b : ℂ) :
    HasDerivAt (fun z => (flow E z a b).1)
      (-I * (hamiltonian E (flow E z a b)).1) z := by
  have hp := (((hasDerivAt_id z).const_mul (-I * E))).cexp
  have hq := (hasDerivAt_const z a).sub
    (((hasDerivAt_id z).const_mul I).mul_const b)
  have h := hp.mul hq
  convert h using 1
  · funext y
    rfl
  · dsimp [flow, hamiltonian] at *
    ring_nf

theorem flow_second_deriv (E z a b : ℂ) :
    HasDerivAt (fun z => (flow E z a b).2)
      (-I * (hamiltonian E (flow E z a b)).2) z := by
  have hp := (((hasDerivAt_id z).const_mul (-I * E))).cexp
  have h := hp.mul_const b
  convert h using 1
  · funext y
    rfl
  · dsimp [flow, hamiltonian] at *
    ring

def pairing (v w : ℂ × ℂ) : ℂ :=
  star v.1 * w.2 + star v.2 * w.1

theorem phase_unit (E t : ℝ) :
    star (Complex.exp (-I * (E : ℂ) * (t : ℂ))) *
      Complex.exp (-I * (E : ℂ) * (t : ℂ)) = 1 := by
  change (starRingEnd ℂ) _ * _ = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (-I * (E : ℂ) * (t : ℂ)) +
      (-I * (E : ℂ) * (t : ℂ)) = 0 := by
    simp [map_mul, Complex.conj_I]
  rw [h, Complex.exp_zero]

theorem shear_pairing (t : ℝ) (a b c d : ℂ) :
    pairing (a - I * (t : ℂ) * b, b) (c - I * (t : ℂ) * d, d) =
      pairing (a, b) (c, d) := by
  simp only [pairing, map_sub, map_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  ring

theorem phase_pairing (p : ℂ) (hp : star p * p = 1) (v w : ℂ × ℂ) :
    pairing (p * v.1, p * v.2) (p * w.1, p * w.2) = pairing v w := by
  calc
    _ = (star p * p) * pairing v w := by
      simp only [pairing, star_mul]
      ring
    _ = _ := by rw [hp, one_mul]

theorem flow_pairing (E t : ℝ) (a b c d : ℂ) :
    pairing (flow E t a b) (flow E t c d) = pairing (a, b) (c, d) := by
  unfold flow
  dsimp only
  exact (phase_pairing _ (phase_unit E t)
    (a - I * (t : ℂ) * b, b) (c - I * (t : ℂ) * d, d)).trans
      (shear_pairing t a b c d)

theorem eigenvector_null : pairing (1, 0) (1, 0) = 0 := by
  simp [pairing]

theorem eigenvector_chain (E : ℂ) :
    hamiltonian E (1, 0) = (E, 0) ∧ hamiltonian E (0, 1) = (1, E) := by
  simp [hamiltonian]

theorem eigenvector_iff (E a b : ℂ) :
    hamiltonian E (a, b) = (E * a, E * b) ↔ b = 0 := by
  simp [hamiltonian]

theorem pairing_hamiltonian (E : ℝ) (v w : ℂ × ℂ) :
    pairing (hamiltonian E v) w = pairing v (hamiltonian E w) := by
  simp only [pairing, hamiltonian, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem pairing_negative : pairing (1, -1) (1, -1) = -2 := by
  norm_num [pairing]

theorem generalized_mode (E t : ℂ) :
    flow E t 0 Complex.I =
      (Complex.exp (-I * E * t) * t, Complex.exp (-I * E * t) * I) := by
  simp only [flow, zero_sub]
  congr 1
  ring_nf
  simp

theorem flow_initial (E a b : ℂ) : flow E 0 a b = (a, b) := by
  simp [flow]

end InfoGeometry.Krein.JordanOscillatorFlow
