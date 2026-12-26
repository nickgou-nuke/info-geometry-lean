/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.PrimeOperatorCurvatureJet
open scoped BigOperators

/-- Finite symmetrized prime-power evaluation, with the half-density.
The prime property and positive power are carried by the chosen index set. -/
def primePowerShift (p m : ℕ) (f : ℝ → ℂ) : ℂ :=
  let u := (m : ℝ) * Real.log (p : ℝ)
  ((Real.log (p : ℝ) * Real.exp (-u/2) : ℝ) : ℂ) * (f u + f (-u))

theorem primePowerShift_reflect (p m : ℕ) (f : ℝ → ℂ) :
    primePowerShift p m (fun u => f (-u)) = primePowerShift p m f := by
  simp [primePowerShift, add_comm]

/-- Distinguish the sign of the explicit formula from the positive atom. -/
def finitePrimeContribution (s : Finset (ℕ × ℕ)) (f : ℝ → ℂ) : ℂ :=
  - ∑ pm ∈ s, primePowerShift pm.1 pm.2 f

theorem finitePrimeContribution_reflect (s : Finset (ℕ × ℕ)) (f : ℝ → ℂ) :
    finitePrimeContribution s (fun u => f (-u)) = finitePrimeContribution s f := by
  simp only [finitePrimeContribution, primePowerShift_reflect]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Shifted Drazin radical at a prescribed spectral value. -/
def shiftedRadical (D Q : Matrix n n ℂ) (lambda : ℂ) : Matrix n n ℂ :=
  (D - lambda • (1 : Matrix n n ℂ)) * Q

def jetFeature (Gamma Omega N Q : Matrix n n ℂ) (j : ℕ) : Matrix n n ℂ :=
  Gamma * Omega * N^j * Q

theorem jetFeature_truncates (Gamma Omega N Q : Matrix n n ℂ)
    (k j : ℕ) (hn : N^k=0) (hj : k ≤ j) :
    jetFeature Gamma Omega N Q j = 0 := by
  have he : N^j=0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
    rw [hr, pow_add, hn, zero_mul]
  simp [jetFeature, he]

/-- Taylor coefficient data is supplied explicitly. This is the finite
nilpotent polynomial evaluation, not a holomorphic functional calculus. -/
def jetSynthesis (Gamma Omega N Q : Matrix n n ℂ) (a : ℕ → ℂ)
    (k : ℕ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.range k, a j • jetFeature Gamma Omega N Q j

theorem jetSynthesis_stable (Gamma Omega N Q : Matrix n n ℂ) (a : ℕ → ℂ)
    (k : ℕ) (hn : N^k=0) (r : ℕ) :
    jetSynthesis Gamma Omega N Q a (k+r) = jetSynthesis Gamma Omega N Q a k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ]
    unfold jetSynthesis at *
    rw [Finset.sum_range_succ, ih, jetFeature_truncates Gamma Omega N Q k (k+r)
      hn (by omega), smul_zero, add_zero]

end InfoGeometry.Physics.PrimeOperatorCurvatureJet
