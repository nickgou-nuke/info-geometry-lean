/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.ProlatePhaseSpacePositivity

/-- The phase-space Hamiltonian of the prolate wave operator, up to the
strictly positive factor `(2 * π)^2`.  In the Connes–Moscovici analysis this
is `H_l(x, y) / (2 * π)^2`. -/
def phaseHamiltonian (x y l : ℝ) : ℝ :=
  l ^ 2 * (x ^ 2 + y ^ 2) - x ^ 2 * y ^ 2

/-- Factorization of the phase Hamiltonian grouping the `x`-terms. -/
theorem phaseHamiltonian_eq (x y l : ℝ) :
    phaseHamiltonian x y l = l ^ 2 * x ^ 2 + y ^ 2 * (l ^ 2 - x ^ 2) := by
  dsimp [phaseHamiltonian]
  ring

/-- Factorization of the phase Hamiltonian grouping the `y`-terms. -/
theorem phaseHamiltonian_eq' (x y l : ℝ) :
    phaseHamiltonian x y l = l ^ 2 * y ^ 2 + x ^ 2 * (l ^ 2 - y ^ 2) := by
  dsimp [phaseHamiltonian]
  ring

/-- Symmetric cutoff factorization of the prolate phase Hamiltonian. -/
theorem phaseHamiltonian_eq_cutoff_product (x y l : ℝ) :
    phaseHamiltonian x y l = l ^ 4 - (x ^ 2 - l ^ 2) * (y ^ 2 - l ^ 2) := by
  dsimp [phaseHamiltonian]
  ring

/-- The phase Hamiltonian is negative exactly when the two cutoff excesses
have product greater than the fourth power of the cutoff. -/
theorem phaseHamiltonian_neg_iff_cutoff_product (x y l : ℝ) :
    phaseHamiltonian x y l < 0 ↔
      l ^ 4 < (x ^ 2 - l ^ 2) * (y ^ 2 - l ^ 2) := by
  rw [phaseHamiltonian_eq_cutoff_product]
  constructor <;> intro h <;> linarith

/-- Nonnegativity in the time-limited region `x^2 ≤ l^2` (i.e. `|x| ≤ l`). -/
theorem phaseHamiltonian_nonneg_of_x (x y l : ℝ) (h : x ^ 2 ≤ l ^ 2) :
    0 ≤ phaseHamiltonian x y l := by
  rw [phaseHamiltonian_eq]
  have h1 : 0 ≤ l ^ 2 * x ^ 2 := by positivity
  have h2 : 0 ≤ y ^ 2 * (l ^ 2 - x ^ 2) :=
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h)
  linarith

/-- Nonnegativity in the band-limited region `y^2 ≤ l^2` (i.e. `|y| ≤ l`). -/
theorem phaseHamiltonian_nonneg_of_y (x y l : ℝ) (h : y ^ 2 ≤ l ^ 2) :
    0 ≤ phaseHamiltonian x y l := by
  rw [phaseHamiltonian_eq']
  have h1 : 0 ≤ l ^ 2 * y ^ 2 := by positivity
  have h2 : 0 ≤ x ^ 2 * (l ^ 2 - y ^ 2) :=
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)
  linarith

/-- Nonnegativity whenever `|x| ≤ l` or `|y| ≤ l`. -/
theorem phaseHamiltonian_nonneg (x y l : ℝ) (h : x ^ 2 ≤ l ^ 2 ∨ y ^ 2 ≤ l ^ 2) :
    0 ≤ phaseHamiltonian x y l := by
  rcases h with h | h
  · exact phaseHamiltonian_nonneg_of_x x y l h
  · exact phaseHamiltonian_nonneg_of_y x y l h

/-- A strictly negative phase Hamiltonian forces the Sonin phase-space region
`|x| > l` and `|y| > l`. -/
theorem sonin_region_of_neg (x y l : ℝ) (h : phaseHamiltonian x y l < 0) :
    l ^ 2 < x ^ 2 ∧ l ^ 2 < y ^ 2 := by
  constructor
  · by_contra h'
    exact (not_lt.mpr (phaseHamiltonian_nonneg_of_x x y l (le_of_not_gt h'))) h
  · by_contra h'
    exact (not_lt.mpr (phaseHamiltonian_nonneg_of_y x y l (le_of_not_gt h'))) h

/-- The negative phase-space region is the exterior of the cutoff hyperbola.
For positive cutoff, negativity is equivalent to being beyond both cutoffs
and satisfying the exact product inequality. -/
theorem phaseHamiltonian_neg_iff_exterior_hyperbola
    (x y l : ℝ) :
    phaseHamiltonian x y l < 0 ↔
      l ^ 2 < x ^ 2 ∧ l ^ 2 * x ^ 2 < y ^ 2 * (x ^ 2 - l ^ 2) := by
  rw [phaseHamiltonian_eq]
  constructor
  · intro h
    constructor
    · by_contra hx
      have hnonneg : 0 ≤ l ^ 2 * x ^ 2 + y ^ 2 * (l ^ 2 - x ^ 2) := by
        exact add_nonneg (by positivity)
          (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (le_of_not_gt hx)))
      linarith
    · nlinarith
  · rintro ⟨hx, hprod⟩
    have hfactor : 0 < x ^ 2 - l ^ 2 := by linarith
    nlinarith

/-- Above the Sonin hyperbola, the phase-space Hamiltonian is strictly
negative. The denominator is positive because the point is outside the
time cutoff. -/
theorem phaseHamiltonian_neg_iff_sonin_hyperbola
    (x y l : ℝ) :
    phaseHamiltonian x y l < 0 ↔
      l ^ 2 < x ^ 2 ∧
        l ^ 2 * x ^ 2 / (x ^ 2 - l ^ 2) < y ^ 2 := by
  rw [phaseHamiltonian_neg_iff_exterior_hyperbola x y l]
  constructor
  · rintro ⟨hx, hprod⟩
    refine ⟨hx, ?_⟩
    apply (div_lt_iff₀ (by linarith : 0 < x ^ 2 - l ^ 2)).2
    nlinarith
  · rintro ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    have hfactor : 0 < x ^ 2 - l ^ 2 := by linarith
    have hmul := (div_lt_iff₀ hfactor).1 hy
    nlinarith

/-- In the first quadrant, the negative-symbol region lies above the explicit
Sonin hyperbola `y = l x / sqrt (x^2 - l^2)`. -/
theorem phaseHamiltonian_neg_iff_firstQuadrantBoundary
    (x y l : ℝ) (hl : 0 < l) (hx : l < x) (hy : 0 < y) :
    phaseHamiltonian x y l < 0 ↔
      l * x / Real.sqrt (x ^ 2 - l ^ 2) < y := by
  rw [phaseHamiltonian_neg_iff_sonin_hyperbola x y l]
  have hx2 : l ^ 2 < x ^ 2 := by nlinarith
  simp only [hx2, true_and]
  have hx0 : 0 < x := lt_trans hl hx
  have hden : 0 < x ^ 2 - l ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (x ^ 2 - l ^ 2) := Real.sqrt_pos.2 hden
  have hsqrtsq : (Real.sqrt (x ^ 2 - l ^ 2)) ^ 2 = x ^ 2 - l ^ 2 :=
    Real.sq_sqrt (le_of_lt hden)
  have hratio :
      (l * x / Real.sqrt (x ^ 2 - l ^ 2)) ^ 2 =
        l ^ 2 * x ^ 2 / (x ^ 2 - l ^ 2) := by
    rw [div_pow, hsqrtsq]
    ring
  rw [← hratio]
  exact sq_lt_sq₀
    (div_nonneg (mul_nonneg (le_of_lt hl) (le_of_lt hx0)) (le_of_lt hsqrt))
    (le_of_lt hy)

/-- The full phase-space Hamiltonian `(2 * π)^2 * phaseHamiltonian` is
nonnegative whenever `|x| ≤ l` or `|y| ≤ l`. -/
theorem hamiltonian_nonneg (x y l : ℝ) (h : x ^ 2 ≤ l ^ 2 ∨ y ^ 2 ≤ l ^ 2) :
    0 ≤ (2 * Real.pi) ^ 2 * phaseHamiltonian x y l := by
  exact mul_nonneg (by positivity) (phaseHamiltonian_nonneg x y l h)

/-- The full phase-space Hamiltonian is strictly negative only inside the
Sonin region `|x| > l` and `|y| > l`. -/
theorem sonin_region_of_hamiltonian_neg (x y l : ℝ)
    (h : (2 * Real.pi) ^ 2 * phaseHamiltonian x y l < 0) :
    l ^ 2 < x ^ 2 ∧ l ^ 2 < y ^ 2 := by
  apply sonin_region_of_neg x y l
  by_contra h'
  have hp : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hpos : 0 ≤ (2 * Real.pi) ^ 2 * phaseHamiltonian x y l :=
    mul_nonneg (le_of_lt hp) (le_of_not_gt h')
  exact (not_lt.mpr hpos) h

end InfoGeometry.Canonical.ProlatePhaseSpacePositivity
