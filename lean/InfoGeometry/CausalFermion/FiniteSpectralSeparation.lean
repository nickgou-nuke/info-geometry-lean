/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrum

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open InfoGeometry.CausalFermion

variable {d : ℕ}

/-- Finite spectral spacelikeness: every pair of characteristic roots has
the same modulus. The predicate compares root values; the variance below
retains algebraic multiplicity through multiset sums. -/
def finiteMatrixSpacelike (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ z ∈ algebraicSpectrum A, ∀ w ∈ algebraicSpectrum A, ‖z‖ = ‖w‖

/-- Positive-dimensional case of the finite root-modulus variance criterion. -/
theorem matrixRootModulusVariance_eq_zero_iff_finiteMatrixSpacelike_of_pos
    (A : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    matrixRootModulusVariance A = 0 ↔ finiteMatrixSpacelike A := by
  let roots := algebraicSpectrum A
  have hcard : roots.card = d := algebraicSpectrum_card A
  have hden : 0 < 2 * (roots.card : ℝ) := by
    rw [hcard]
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  have hcoeff : (1 / (2 * (roots.card : ℝ))) ≠ 0 :=
    div_ne_zero one_ne_zero hden.ne'
  constructor
  · intro hvar
    have hsum :
        Multiset.sum (roots.map fun z =>
          Multiset.sum (roots.map fun w => (‖z‖ - ‖w‖) ^ 2)) = 0 := by
      have hvar' :
          (1 / (2 * (roots.card : ℝ))) *
            Multiset.sum (roots.map fun z =>
              Multiset.sum (roots.map fun w => (‖z‖ - ‖w‖) ^ 2)) = 0 := by
        simpa [matrixRootModulusVariance, roots] using hvar
      exact (mul_eq_zero.mp hvar').resolve_left hcoeff
    have houter_nonneg :
        ∀ x ∈ roots.map (fun z =>
          Multiset.sum (roots.map fun w => (‖z‖ - ‖w‖) ^ 2)), 0 ≤ x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      apply Multiset.sum_nonneg
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨w, hw, rfl⟩
      exact sq_nonneg _
    have houter_zero :=
      Multiset.all_zero_of_le_zero_le_of_sum_eq_zero houter_nonneg hsum
    intro z hz w hw
    have hinner :
        Multiset.sum (roots.map fun v => (‖z‖ - ‖v‖) ^ 2) = 0 := by
      have hz0 := houter_zero
        (Multiset.sum (roots.map fun v => (‖z‖ - ‖v‖) ^ 2))
        (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
      exact hz0
    have hinner_nonneg :
        ∀ x ∈ roots.map (fun v => (‖z‖ - ‖v‖) ^ 2), 0 ≤ x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact sq_nonneg _
    have hterms :=
      Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hinner_nonneg hinner
    have hsq : (‖z‖ - ‖w‖) ^ 2 = 0 :=
      hterms ((‖z‖ - ‖w‖) ^ 2) (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hspace
    have hsum :
        Multiset.sum (roots.map fun z =>
          Multiset.sum (roots.map fun w => (‖z‖ - ‖w‖) ^ 2)) = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
      apply Multiset.sum_eq_zero
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨w, hw, rfl⟩
      rw [hspace z hz w hw]
      simp
    simp [matrixRootModulusVariance, roots, hcard, hsum]

/-- For a finite complex matrix, the uncorrected root-modulus variance
vanishes exactly when all characteristic-root moduli agree. The empty root
multiset at dimension zero makes both sides true/zero. This supplies no time
orientation. -/
theorem matrixRootModulusVariance_eq_zero_iff_finiteMatrixSpacelike
    (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixRootModulusVariance A = 0 ↔ finiteMatrixSpacelike A := by
  by_cases hd : 0 < d
  · exact matrixRootModulusVariance_eq_zero_iff_finiteMatrixSpacelike_of_pos A hd
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    have hroots : algebraicSpectrum A = 0 := by
      apply Multiset.card_eq_zero.mp
      rw [algebraicSpectrum_card, hd0]
    constructor
    · intro _
      simp [finiteMatrixSpacelike, hroots]
    · intro _
      simp [matrixRootModulusVariance, hroots]

end InfoGeometry.CausalFermion
