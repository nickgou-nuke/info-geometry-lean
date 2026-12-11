/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.AlbertCayleyDickson

/-!
# A necessary condition for conjugation to reverse the owner Cayley–Dickson product

The owner carrier is `OpCayleyDickson`, with product `cdMul` and conjugation
`cdConj`. On the doubling generator, anti-multiplicativity holds exactly when
the twist is self-adjoint. A concrete non-self-adjoint matrix twist therefore
refutes an unconditional anti-multiplicativity claim. This file makes no claim
that `OpCayleyDickson` carries a `StarRing` instance.
-/
namespace InfoGeometry.NCG.OperatorCayleyDicksonStarCounterexample

open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion
open scoped Matrix

abbrev Coeff := Matrix (Fin 2) (Fin 2) ℝ

/-- The upper off-diagonal matrix unit, used as a non-self-adjoint twist. -/
def mu : Coeff := !![0, 1; 0, 0]

/-- The coefficient matrix algebra is noncommutative. -/
theorem coeff_matrix_units_noncommute :
    mu * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * mu := by
  intro h
  have h₀₀ := congrArg (fun M : Coeff => M 0 0) h
  norm_num [mu, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀

/-- The twist is not fixed by matrix conjugate transpose. -/
theorem mu_not_selfAdjoint : star mu ≠ mu := by
  intro h
  have h₀₁ := congrArg (fun M : Coeff => M 0 1) h
  norm_num [mu, Matrix.star_apply, Matrix.conjTranspose_apply] at h₀₁

/-- On the doubling generator, owner conjugation reverses the product exactly
when the coefficient twist is self-adjoint. -/
theorem cdConj_gen_square_anti_mul_iff (ν : Coeff) :
    cdConj (cdMul ν cdGenE cdGenE) =
      cdMul ν (cdConj cdGenE) (cdConj cdGenE) ↔ star ν = ν := by
  constructor
  · intro h
    have hx := congrArg OpCayleyDickson.x h
    simpa [cdMul, cdConj, cdGenE] using hx
  · intro hν
    ext <;> simp [cdMul, cdConj, cdGenE, hν]

/-- The owner Cayley–Dickson conjugation is not anti-multiplicative for the
non-self-adjoint matrix twist `mu`, already on the pair `(E,E)`. -/
theorem cdConj_not_anti_multiplicative_at_gen :
    cdConj (cdMul mu cdGenE cdGenE) ≠
      cdMul mu (cdConj cdGenE) (cdConj cdGenE) := by
  intro h
  have hx := congrArg OpCayleyDickson.x h
  exact mu_not_selfAdjoint (by simpa [cdMul, cdConj, cdGenE] using hx)

end InfoGeometry.NCG.OperatorCayleyDicksonStarCounterexample
