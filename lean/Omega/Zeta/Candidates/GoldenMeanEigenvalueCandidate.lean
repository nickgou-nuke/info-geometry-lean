/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Omega.Graph.TransferMatrix
set_option autoImplicit false

/-!
Candidate repair for the false seed `golden_mean_eigenvalue_count` in
`Omega.Zeta.PhaseCombPoleCounting`.

The seed states only `2 = 1 + 1`. This theorem states an actual spectral fact
about the existing golden-mean adjacency matrix: it has two distinct nonzero
real eigenvalues, with nonzero eigenvectors.
-/

namespace Omega.Zeta.Candidates

open scoped goldenRatio

theorem goldenMeanAdjacency_has_two_nonzero_distinct_real_eigenvalues :
    ∃ μ₁ μ₂ : ℝ, μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧ μ₁ ≠ μ₂ ∧
      (∃ v₁ : Fin 2 → ℝ, v₁ ≠ 0 ∧
        Matrix.mulVec Omega.Graph.goldenMeanAdjacencyℝ v₁ = fun i => μ₁ * v₁ i) ∧
      (∃ v₂ : Fin 2 → ℝ, v₂ ≠ 0 ∧
        Matrix.mulVec Omega.Graph.goldenMeanAdjacencyℝ v₂ = fun i => μ₂ * v₂ i) := by
  refine ⟨Real.goldenRatio, Real.goldenConj,
    Real.goldenRatio_ne_zero, Real.goldenConj_ne_zero, ?_, ?_, ?_⟩
  · exact ne_of_gt (lt_trans Real.goldenConj_neg Real.goldenRatio_pos)
  · exact Omega.Graph.goldenMeanAdjacency_has_goldenRatio_eigenvector
  · refine ⟨![Real.goldenConj, 1], ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      norm_num at h1
    · rw [Omega.Graph.goldenMeanAdjacencyℝ_eq]
      funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct]
        nlinarith [Real.goldenConj_sq]
      · simp [Matrix.mulVec, dotProduct]

end Omega.Zeta.Candidates
