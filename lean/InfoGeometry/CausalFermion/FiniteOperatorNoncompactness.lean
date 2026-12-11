/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteCompactConstrainedMeasureMinimizer

set_option autoImplicit false

noncomputable section

/-!
# Noncompactness of the finite admissible operator carrier

The inertia bounds in the finite CFS operator class do not bound eigenvalue
magnitudes. In dimension one, every positive real scalar is admissible as
soon as the spin bound is positive. Its real trace is the scalar itself, so
the full admissible subtype is not compact. This rules out a direct
compactness argument for full-subtype measure minimizer existence.
-/

namespace InfoGeometry.CausalFermion

variable {n : ℕ}

/-- A positive scalar as a one-dimensional Hermitian complex matrix. -/
def positiveScalarMatrix (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal (fun _ => (t : ℂ))

theorem positiveScalarMatrix_isHermitian (t : ℝ) :
    (positiveScalarMatrix t).IsHermitian := by
  ext i j
  fin_cases i
  fin_cases j
  simp [positiveScalarMatrix]

theorem positiveScalarMatrix_eigenvalue (t : ℝ) :
    (positiveScalarMatrix_isHermitian t).eigenvalues 0 = t := by
  have hchar : (positiveScalarMatrix t).charpoly =
      Polynomial.X - Polynomial.C (t : ℂ) := by
    simp [positiveScalarMatrix, Matrix.charpoly_diagonal]
  have hroots :=
    (positiveScalarMatrix_isHermitian t).roots_charpoly_eq_eigenvalues
  have hroots' :
      (Polynomial.X : Polynomial ℂ) - Polynomial.C (t : ℂ) =
        Polynomial.X - Polynomial.C
          ((positiveScalarMatrix_isHermitian t).eigenvalues 0 : ℂ) := by
    simpa [hchar] using hroots
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff 0) hroots'
  have hcomplex : (t : ℂ) =
      ((positiveScalarMatrix_isHermitian t).eigenvalues 0 : ℂ) := by
    simpa using hcoeff
  exact_mod_cast hcomplex.symm

theorem positiveScalarMatrix_admissible
    (hn : 0 < n) (t : ℝ) (hpos : 0 < t) :
    admissibleOperator (d := 1) n (positiveScalarMatrix t) := by
  let hA := positiveScalarMatrix_isHermitian t
  have heig : hA.eigenvalues 0 = t := positiveScalarMatrix_eigenvalue t
  have hvals : hA.eigenvalues = fun _ => t := by
    funext i
    fin_cases i
    exact heig
  refine ⟨hA, ?_, ?_⟩
  · simp [positiveInertia, hvals, hpos]
    exact Nat.succ_le_iff.mpr hn
  · simp [negativeInertia, hvals, not_lt_of_gt hpos]

/-- The real trace of the one-dimensional admissible scalar family is
unbounded above. -/
theorem unboundedAbove_positiveScalarTrace
    (hn : 0 < n) :
    ¬ BddAbove (finiteCFSOperatorRealTrace ''
      (Set.univ : Set (FiniteCFSOperator n 1))) := by
  intro hbdd
  obtain ⟨b, hb⟩ := hbdd
  let t : ℝ := max b 0 + 1
  have ht : 0 < t := by
    dsimp [t]
    positivity
  let A : FiniteCFSOperator n 1 :=
    ⟨positiveScalarMatrix t, positiveScalarMatrix_admissible hn t ht⟩
  have htrace : finiteCFSOperatorRealTrace A = t := by
    simp [A, finiteCFSOperatorRealTrace, positiveScalarMatrix, Matrix.trace]
  have hle : finiteCFSOperatorRealTrace A ≤ b :=
    hb ⟨A, Set.mem_univ A, rfl⟩
  have hbt : b < t := by
    dsimp [t]
    have : b ≤ max b 0 := le_max_left b 0
    linarith
  linarith

/-- For every positive spin bound, the one-dimensional admissible operator
subtype is not compact. -/
theorem not_isCompact_univ_finiteCFSOperator_one
    (hn : 0 < n) :
    ¬ IsCompact (Set.univ : Set (FiniteCFSOperator n 1)) := by
  intro hcompact
  have hcontinuous :
      Continuous (finiteCFSOperatorRealTrace (n := n) (d := 1)) :=
    continuous_finiteCFSOperatorRealTrace
  have himage := hcompact.image hcontinuous
  exact unboundedAbove_positiveScalarTrace hn himage.bddAbove

end InfoGeometry.CausalFermion
