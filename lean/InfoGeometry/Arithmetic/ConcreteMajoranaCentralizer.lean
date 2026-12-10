/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ConcreteMajorana
import InfoGeometry.Clifford.SplitAtomInvolutions

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.ConcreteMajorana

/-- The rho grading equals the split unit `E`, and the spectral projectors are
its half-shifted idempotents: proved entrywise from the matrix definitions. -/
theorem rho_projector_formulas :
    InfoGeometry.Clifford.SplitAtom.Pplus =
        (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Rho_Matrix) ∧
    InfoGeometry.Clifford.SplitAtom.Pminus =
        (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rho_Matrix) := by
  have hE : InfoGeometry.Algebra.HypercomplexTriad.E = Rho_Matrix := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [InfoGeometry.Algebra.HypercomplexTriad.E, Rho_Matrix]
  constructor
  · simp only [InfoGeometry.Clifford.SplitAtom.Pplus,
      InfoGeometry.Algebra.HypercomplexTriad.Pplus]
    rw [hE]
  · simp only [InfoGeometry.Clifford.SplitAtom.Pminus,
      InfoGeometry.Algebra.HypercomplexTriad.Pminus]
    rw [hE]

/-- Commutation with the rho grading forces commutation with its positive
spectral projector. -/
theorem commutes_rho_implies_commutes_rhoPlus (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X * Rho_Matrix = Rho_Matrix * X) :
    X * InfoGeometry.Clifford.SplitAtom.Pplus =
      InfoGeometry.Clifford.SplitAtom.Pplus * X := by
  rw [rho_projector_formulas.1]
  noncomm_ring [hX]

/-- A matrix commuting with rho preserves both summands of its Peirce cut:
the two cross corners vanish. The claim uses the noncommutative matrix
product and the actual projectors from `SplitAtom`. -/
theorem rho_commutant_has_zero_cross_corners
    (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X * Rho_Matrix = Rho_Matrix * X) :
    InfoGeometry.Clifford.SplitAtom.Pplus * X *
        InfoGeometry.Clifford.SplitAtom.Pminus = 0 ∧
      InfoGeometry.Clifford.SplitAtom.Pminus * X *
        InfoGeometry.Clifford.SplitAtom.Pplus = 0 := by
  have hpX : X * InfoGeometry.Clifford.SplitAtom.Pplus =
      InfoGeometry.Clifford.SplitAtom.Pplus * X :=
    commutes_rho_implies_commutes_rhoPlus X hX
  have hpq : InfoGeometry.Clifford.SplitAtom.Pplus *
      InfoGeometry.Clifford.SplitAtom.Pminus = 0 := by
    exact InfoGeometry.Algebra.HypercomplexTriad.Pplus_mul_Pminus
  have hqp : InfoGeometry.Clifford.SplitAtom.Pminus *
      InfoGeometry.Clifford.SplitAtom.Pplus = 0 := by
    exact InfoGeometry.Algebra.HypercomplexTriad.Pminus_mul_Pplus
  constructor
  · calc
      InfoGeometry.Clifford.SplitAtom.Pplus * X *
          InfoGeometry.Clifford.SplitAtom.Pminus =
        X * InfoGeometry.Clifford.SplitAtom.Pplus *
          InfoGeometry.Clifford.SplitAtom.Pminus := by
        rw [← hpX]
      _ = 0 := by rw [mul_assoc, hpq, mul_zero]
  · have hmX : X * InfoGeometry.Clifford.SplitAtom.Pminus =
      InfoGeometry.Clifford.SplitAtom.Pminus * X := by
      have hsum : X * (InfoGeometry.Clifford.SplitAtom.Pplus +
          InfoGeometry.Clifford.SplitAtom.Pminus) =
        (InfoGeometry.Clifford.SplitAtom.Pplus +
          InfoGeometry.Clifford.SplitAtom.Pminus) * X := by
        rw [InfoGeometry.Algebra.HypercomplexTriad.Pplus_add_Pminus]
        simp
      rw [add_mul, mul_add, hpX] at hsum
      exact add_left_cancel hsum
    calc
      InfoGeometry.Clifford.SplitAtom.Pminus * X *
          InfoGeometry.Clifford.SplitAtom.Pplus =
        X * InfoGeometry.Clifford.SplitAtom.Pminus *
          InfoGeometry.Clifford.SplitAtom.Pplus := by
        rw [← hmX]
      _ = 0 := by rw [mul_assoc, hqp, mul_zero]

#print axioms commutes_rho_implies_commutes_rhoPlus
#print axioms rho_commutant_has_zero_cross_corners

end InfoGeometry.Arithmetic.ConcreteMajorana
