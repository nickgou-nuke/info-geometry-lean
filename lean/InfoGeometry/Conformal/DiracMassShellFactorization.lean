/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Tactic

/-!
# Dirac factorization of the mass shell

The Clifford relation gives the factorization for any quadratic form.
A four-dimensional Lorentz-signature form is supplied as a concrete
specialization. This is a pointwise algebraic statement.
-/

namespace InfoGeometry.Conformal.DiracMassShellFactorization

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem dirac_mass_factorization (Q : QuadraticForm R M) (v : M) (m : R) :
    (CliffordAlgebra.ι Q v - algebraMap R (CliffordAlgebra Q) m) *
      (CliffordAlgebra.ι Q v + algebraMap R (CliffordAlgebra Q) m) =
        algebraMap R (CliffordAlgebra Q) (Q v - m ^ 2) := by
  rw [sub_mul, mul_add, mul_add, CliffordAlgebra.ι_sq_scalar,
    ← Algebra.commutes m (CliffordAlgebra.ι Q v)]
  rw [map_sub, pow_two, map_mul]
  abel

/-- The (+---) quadratic form on four real momentum coordinates. -/
def minkowski : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1)

theorem minkowski_apply (p : Fin 4 → ℝ) :
    minkowski p = p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 := by
  simp [minkowski, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, pow_two]
  ring

theorem minkowski_mass_shell (p : Fin 4 → ℝ) (m : ℝ) :
    (CliffordAlgebra.ι minkowski p - algebraMap ℝ (CliffordAlgebra minkowski) m) *
      (CliffordAlgebra.ι minkowski p + algebraMap ℝ (CliffordAlgebra minkowski) m) =
        algebraMap ℝ (CliffordAlgebra minkowski)
          (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m ^ 2) := by
  rw [dirac_mass_factorization, minkowski_apply]

end InfoGeometry.Conformal.DiracMassShellFactorization
