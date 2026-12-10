/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.Cl11Fermions
import InfoGeometry.Lie.SplitOctonionCl33G2Stabilizer
set_option autoImplicit false

/-!
# The one-mode `Cl(1,1)` Fock sector inside the split-octonion CAR operators

The rational `Cl(1,1)` generators act on the real eight-dimensional
split-octonion carrier through the zeroth of its three concrete CAR modes.
The Clifford lift below is built from the actual creation/annihilation
endomorphisms, with the positive- and negative-square Majorana combinations
as the images of the two quadratic generators.  This is a representation on
the split-octonion carrier, not an embedding of the nonassociative octonion
algebra into an associative algebra.
-/

noncomputable section

namespace InfoGeometry.Lie.Cl11SplitOctonionCARBridge

open InfoGeometry.Lie.SplitOctonionCl33G2Stabilizer

local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℝ

/-- Positive-square Majorana operator of the zeroth split-octonion CAR mode. -/
def gammaPositive : Mat8 := majoranaPlusMat 0

/-- Negative-square Majorana operator of the zeroth split-octonion CAR mode. -/
def gammaNegative : Mat8 := majoranaMinusMat 0

theorem gammaPositive_sq : gammaPositive * gammaPositive = 1 := by
  have hA := carAnnihilateMat_sq 0
  have hC := carCreateMat_sq 0
  have hAC := carAnnihilateMat_carCreateMat_anticomm 0 0
  have hAC' : carAnnihilateMat 0 * carCreateMat 0 +
      carCreateMat 0 * carAnnihilateMat 0 = 1 := by simpa using hAC
  simp only [gammaPositive, majoranaPlusMat]
  calc
    (carAnnihilateMat 0 + carCreateMat 0) *
        (carAnnihilateMat 0 + carCreateMat 0) =
        carAnnihilateMat 0 * carAnnihilateMat 0 +
          (carAnnihilateMat 0 * carCreateMat 0 +
            carCreateMat 0 * carAnnihilateMat 0) +
          carCreateMat 0 * carCreateMat 0 := by noncomm_ring
    _ = 1 := by rw [hA, hAC', hC]; simp

theorem gammaNegative_sq : gammaNegative * gammaNegative = -1 := by
  have hA := carAnnihilateMat_sq 0
  have hC := carCreateMat_sq 0
  have hAC := carAnnihilateMat_carCreateMat_anticomm 0 0
  have hAC' : carAnnihilateMat 0 * carCreateMat 0 +
      carCreateMat 0 * carAnnihilateMat 0 = 1 := by simpa using hAC
  simp only [gammaNegative, majoranaMinusMat]
  calc
    (carAnnihilateMat 0 - carCreateMat 0) *
        (carAnnihilateMat 0 - carCreateMat 0) =
        carAnnihilateMat 0 * carAnnihilateMat 0 -
          (carAnnihilateMat 0 * carCreateMat 0 +
            carCreateMat 0 * carAnnihilateMat 0) +
          carCreateMat 0 * carCreateMat 0 := by noncomm_ring
    _ = -1 := by rw [hA, hAC', hC]; simp

theorem gammaPositive_gammaNegative_anticommute :
    gammaPositive * gammaNegative + gammaNegative * gammaPositive = 0 := by
  have hA := carAnnihilateMat_sq 0
  have hC := carCreateMat_sq 0
  simp only [gammaPositive, gammaNegative, majoranaPlusMat, majoranaMinusMat]
  calc
    (carAnnihilateMat 0 + carCreateMat 0) *
        (carAnnihilateMat 0 - carCreateMat 0) +
      (carAnnihilateMat 0 - carCreateMat 0) *
        (carAnnihilateMat 0 + carCreateMat 0) =
        2 * (carAnnihilateMat 0 * carAnnihilateMat 0) -
          2 * (carCreateMat 0 * carCreateMat 0) := by noncomm_ring
    _ = 0 := by rw [hA, hC]; simp

/-- The `Cl(1,1)` vector generators act by the two Majorana combinations of
the zeroth split-octonion CAR mode. -/
def cl11FockVector : (Fin 2 → ℚ) →ₗ[ℚ] Mat8 where
  toFun v := (v 0) • gammaPositive + (v 1) • gammaNegative
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    module
  map_smul' r v := by
    simp [Pi.smul_apply, smul_add, smul_smul]

theorem cl11FockVector_sq (v : Fin 2 → ℚ) :
    cl11FockVector v * cl11FockVector v =
      algebraMap ℚ Mat8 (Cl11Fermions.q11 v) := by
  have h0 := gammaPositive_sq
  have h1 := gammaNegative_sq
  have h01 := gammaPositive_gammaNegative_anticommute
  simp only [cl11FockVector, LinearMap.coe_mk, AddHom.coe_mk]
  have hq : algebraMap ℚ Mat8 (Cl11Fermions.q11 v) =
      ((v 0 : ℚ)^2 - (v 1 : ℚ)^2) • (1 : Mat8) := by
    ext i j
    simp [Cl11Fermions.q11, QuadraticMap.proj_apply,
      Matrix.algebraMap_matrix_apply,
      Matrix.one_apply]
    push_cast
    ring
  have hmul (a b : ℚ) (A B : Mat8) :
      (a • A) * (b • B) = (a * b) • (A * B) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hab : v 0 * v 1 = v 1 * v 0 := mul_comm _ _
  calc
    ((v 0) • gammaPositive + (v 1) • gammaNegative) *
        ((v 0) • gammaPositive + (v 1) • gammaNegative) =
      (v 0 * v 0) • (gammaPositive * gammaPositive) +
        (v 0 * v 1) • (gammaPositive * gammaNegative) +
        (v 1 * v 0) • (gammaNegative * gammaPositive) +
      (v 1 * v 1) • (gammaNegative * gammaNegative) := by
          simp only [add_mul, mul_add, hmul]
          rw [hab]
          module
    _ = (v 0 * v 0) • (1 : Mat8) +
        (v 0 * v 1) •
          (gammaPositive * gammaNegative + gammaNegative * gammaPositive) +
        (v 1 * v 1) • (-1 : Mat8) := by
          rw [h0, h1, hab]
          module
    _ = (v 0 * v 0 - v 1 * v 1) • (1 : Mat8) := by
          rw [h01]
          simp only [smul_zero, add_zero, smul_neg]
          module
    _ = ((v 0 : ℚ)^2 - (v 1 : ℚ)^2) • (1 : Mat8) := by congr 1 <;> ring
    _ = algebraMap ℚ Mat8 (Cl11Fermions.q11 v) := hq.symm

/-- Universal algebra representation of rational `Cl(1,1)` on the real
split-octonion carrier, obtained from its zeroth concrete CAR mode. -/
def cl11FockRepresentation :
    CliffordAlgebra Cl11Fermions.q11 →ₐ[ℚ] Mat8 :=
  CliffordAlgebra.lift Cl11Fermions.q11 ⟨cl11FockVector, cl11FockVector_sq⟩

theorem cl11FockRepresentation_e₀ :
    cl11FockRepresentation Cl11Fermions.e₀ = gammaPositive := by
  rw [cl11FockRepresentation, Cl11Fermions.e₀, CliffordAlgebra.lift_ι_apply]
  simp [cl11FockVector, gammaPositive, Pi.single_apply,
    Fin.sum_univ_two]

theorem cl11FockRepresentation_e₁ :
    cl11FockRepresentation Cl11Fermions.e₁ = gammaNegative := by
  rw [cl11FockRepresentation, Cl11Fermions.e₁, CliffordAlgebra.lift_ι_apply]
  simp [cl11FockVector, gammaNegative, Pi.single_apply,
    Fin.sum_univ_two]

/-- The canonical one-mode annihilator `b` is carried to the annihilator of
the zeroth mode in the split-octonion CAR representation. -/
theorem cl11FockRepresentation_b :
    cl11FockRepresentation Cl11Fermions.b = carAnnihilateMat 0 := by
  rw [Cl11Fermions.b, map_mul, map_add,
    cl11FockRepresentation_e₀, cl11FockRepresentation_e₁,
    gammaPositive, gammaNegative, majoranaPlusMat, majoranaMinusMat]
  rw [Cl11Fermions.a, AlgHom.commutes]
  ext i j
  simp [Matrix.mul_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  ring

/-- The canonical one-mode creator `bdag` is carried to the creator of the
zeroth mode in the split-octonion CAR representation. -/
theorem cl11FockRepresentation_bdag :
    cl11FockRepresentation Cl11Fermions.bdag = carCreateMat 0 := by
  rw [Cl11Fermions.bdag, map_mul, map_sub,
    cl11FockRepresentation_e₀, cl11FockRepresentation_e₁,
    gammaPositive, gammaNegative, majoranaPlusMat, majoranaMinusMat]
  rw [Cl11Fermions.a, AlgHom.commutes]
  ext i j
  simp [Matrix.mul_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  ring

end InfoGeometry.Lie.Cl11SplitOctonionCARBridge
