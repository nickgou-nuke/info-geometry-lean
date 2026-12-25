/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import InfoGeometry.Canonical.PrimeLeeYangConcreteN2
import InfoGeometry.Canonical.PrimeLeeYangActualN2Bridge
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Physics.LogCFTFiniteJordanBridge

/-!
# Finite Lee--Yang polynomial and logarithmic Jordan bridge

This module records finite-dimensional bridges for both the reference
quadratic `partitionPolyN2` and the actual N=2 `FinitePrimeChainData`
partition polynomial. The transfer matrix's repeated-root trace and
determinant identities, and its non-scalar condition, remain explicit
hypotheses; a polynomial zero alone does not imply them. The reference
quadratic is not identified with the actual chain polynomial. No claim about
an edge scaling limit or a continuum logarithmic CFT is made.
-/

noncomputable section

namespace InfoGeometry.Physics.PrimeLeeYangLogCFTEdgeBridge

open Polynomial

abbrev TransferMatrix2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem poly_charpoly_repeated_root (z : ℂ) :
    X ^ 2 - (C z + C z) * X + C z * C z = (X - C z) ^ 2 := by
  ring

/-- The trace and determinant equations exhibit `z` as a double root of the
two-dimensional transfer matrix's characteristic polynomial. -/
theorem transfer_charpoly_eq_repeated_root
    (M : TransferMatrix2) (z : ℂ)
    (htrace : M.trace = z + z) (hdet : M.det = z * z) :
    Matrix.charpoly M = (X - C z) ^ 2 := by
  rw [Matrix.charpoly_fin_two, htrace, hdet]
  simp only [map_add, map_mul]
  exact poly_charpoly_repeated_root z

/-- Explicit finite two-state block with an imaginary field and real coupling.

This is a model matrix for an exceptional-point calculation. The repository
does not identify it with a transfer matrix of `PrimeFerromagneticChain`. -/
def yangLeeEdgeBlock (Γ η : ℝ) : TransferMatrix2 :=
  !![Complex.I * (η : ℂ), (Γ : ℂ); (Γ : ℂ), -(Complex.I * (η : ℂ))]

/-- Fugacity associated to a purely imaginary field parameter. -/
def yangLeeImaginaryFieldFugacity (η : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * (η : ℂ))

/-- A purely imaginary field parameter gives a unit-modulus fugacity. -/
theorem yangLeeImaginaryFieldFugacity_norm (η : ℝ) :
    ‖yangLeeImaginaryFieldFugacity η‖ = 1 := by
  have harg : -2 * Complex.I * (η : ℂ) = ((-2 * η : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [yangLeeImaginaryFieldFugacity, harg, Complex.norm_exp_ofReal_mul_I]

/-- The characteristic determinant of the finite imaginary-field block. -/
theorem yangLeeEdgeBlock_det (Γ η : ℝ) :
    (yangLeeEdgeBlock Γ η).det = ((η ^ 2 - Γ ^ 2 : ℝ) : ℂ) := by
  have hIη :
      (Complex.I * (η : ℂ)) * (Complex.I * (η : ℂ)) = -((η : ℂ) ^ 2) := by
    calc
      (Complex.I * (η : ℂ)) * (Complex.I * (η : ℂ)) =
          (Complex.I * Complex.I) * ((η : ℂ) * (η : ℂ)) := by ring
      _ = -((η : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [Matrix.det_fin_two]
  change (Complex.I * (η : ℂ)) * (-(Complex.I * (η : ℂ))) -
      (Γ : ℂ) * (Γ : ℂ) = ((η ^ 2 - Γ ^ 2 : ℝ) : ℂ)
  rw [mul_neg, hIη]
  push_cast
  ring

/-- At `η = Γ`, the model block is trace-zero and singular. -/
theorem yangLeeEdgeBlock_edge_trace_det (Γ : ℝ) :
    (yangLeeEdgeBlock Γ Γ).trace = 0 ∧
      (yangLeeEdgeBlock Γ Γ).det = 0 := by
  constructor
  · rw [Matrix.trace_fin_two]
    simp [yangLeeEdgeBlock]
  · rw [yangLeeEdgeBlock_det]
    simp

/-- At the edge, the finite block is square-zero (including the zero-coupling case). -/
theorem yangLeeEdgeBlock_edge_sq_zero (Γ : ℝ) :
    (yangLeeEdgeBlock Γ Γ) ^ 2 = 0 := by
  have hIΓ :
      (Complex.I * (Γ : ℂ)) * (Complex.I * (Γ : ℂ)) = -((Γ : ℂ) ^ 2) := by
    calc
      (Complex.I * (Γ : ℂ)) * (Complex.I * (Γ : ℂ)) =
          (Complex.I * Complex.I) * ((Γ : ℂ) * (Γ : ℂ)) := by ring
      _ = -((Γ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [yangLeeEdgeBlock, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hIΓ]
    ring
  · simp [yangLeeEdgeBlock, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [yangLeeEdgeBlock, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [yangLeeEdgeBlock, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hIΓ]
    ring

/-- The square-zero edge block has Drazin inverse zero at index two. -/
theorem yangLeeEdgeBlock_edge_drazin_index_two (Γ : ℝ) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse
      (yangLeeEdgeBlock Γ Γ) 0 2 := by
  have hsq := yangLeeEdgeBlock_edge_sq_zero Γ
  refine ⟨by simp, by simp, ?_⟩
  simp [hsq]

/-- For nonzero coupling, the edge block cannot have Drazin index one. -/
theorem yangLeeEdgeBlock_edge_not_drazin_index_one (Γ : ℝ) (hΓ : Γ ≠ 0) :
    ¬ ∃ D : TransferMatrix2,
      InfoGeometry.Canonical.Drazin.IsDrazinInverse
        (yangLeeEdgeBlock Γ Γ) D 1 := by
  rintro ⟨D, hD⟩
  have hpow : (yangLeeEdgeBlock Γ Γ) ^ 2 * D = yangLeeEdgeBlock Γ Γ := by
    simpa [pow_two] using hD.2.2
  have hzero : yangLeeEdgeBlock Γ Γ = 0 := by
    calc
      yangLeeEdgeBlock Γ Γ = (yangLeeEdgeBlock Γ Γ) ^ 2 * D := hpow.symm
      _ = 0 := by rw [yangLeeEdgeBlock_edge_sq_zero, zero_mul]
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  apply hΓc
  have h01 := congrArg (fun M : TransferMatrix2 => M 0 1) hzero
  simpa [yangLeeEdgeBlock] using h01

/-- The nonzero-coupling exceptional block is similar to the logarithmic
rank-two Jordan nilpotent. This theorem concerns the displayed finite model
matrix only; the transfer-matrix hypotheses in
`leeYangPolynomialN2_root_and_double_transfer_eigenvalue_yield_logJordan`
remain explicit for an actual chain. -/
theorem yangLeeEdgeBlock_edge_has_logJordan_basis (Γ : ℝ) (hΓ : Γ ≠ 0) :
    ∃ P : TransferMatrix2,
      P.det ≠ 0 ∧
      yangLeeEdgeBlock Γ Γ * P =
        P * InfoGeometry.Physics.N_log := by
  have htraceDet := yangLeeEdgeBlock_edge_trace_det Γ
  have hscalar : yangLeeEdgeBlock Γ Γ ≠
      (0 : ℂ) • (1 : TransferMatrix2) := by
    intro h
    have h01 := congrArg (fun M : TransferMatrix2 => M 0 1) h
    have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
    exact hΓc (by simpa [yangLeeEdgeBlock] using h01)
  obtain ⟨P, hPdet, hP⟩ :=
    InfoGeometry.Physics.repeatedRoot_nonScalar_has_jordan_basis
      (yangLeeEdgeBlock Γ Γ) 0 (by simpa using htraceDet.1)
      (by simpa using htraceDet.2) hscalar
  have hJordan : InfoGeometry.Physics.jordanNilpotent2 (K := ℂ) =
      InfoGeometry.Physics.N_log := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Physics.jordanNilpotent2, InfoGeometry.Physics.N_log]
  refine ⟨P, hPdet, ?_⟩
  simpa [hJordan] using hP

/-- A zero of the explicit N=2 Lee--Yang quadratic on the Lee--Yang circle,
together with the explicit repeated-root and non-scalar hypotheses on a
`2 × 2` transfer matrix at that same fugacity, yields the LogCFT rank-two
Jordan nilpotent and the Cayley critical-line readout.

The theorem keeps the spectral bridge as assumptions: the polynomial root
does not by itself establish that a chosen transfer matrix has a repeated
eigenvalue. It also does not identify the displayed quadratic with the prime
chain data's partition polynomial. -/
theorem leeYangPolynomialN2_root_and_double_transfer_eigenvalue_yield_logJordan
    (z : ℂ) (M : TransferMatrix2)
    (hroot :
      (InfoGeometry.Canonical.PrimeLeeYangConcreteN2.partitionPolyN2).IsRoot z)
    (htrace : M.trace = z + z) (hdet : M.det = z * z)
    (hscalar : M ≠ z • (1 : TransferMatrix2)) :
    ∃ P : TransferMatrix2,
      P.det ≠ 0 ∧
      (M - z • (1 : TransferMatrix2)) * P =
        P * InfoGeometry.Physics.N_log ∧
      Matrix.charpoly M = (X - C z) ^ 2 ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle z ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnCriticalLine
        (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToTemperature z) := by
  have hzCircle := InfoGeometry.Canonical.PrimeLeeYangConcreteN2.leeYangStabilityN2 z hroot
  have hJordan :=
    InfoGeometry.Physics.repeatedRoot_nonScalar_has_jordan_basis
      M z htrace hdet hscalar
  have hJnil :
      InfoGeometry.Physics.jordanNilpotent2 (K := ℂ) =
        InfoGeometry.Physics.N_log := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Physics.jordanNilpotent2, InfoGeometry.Physics.N_log]
  have hcritical :
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnCriticalLine
        (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToTemperature z) :=
      InfoGeometry.Canonical.PrimeLeeYangConcreteN2.partitionPolyN2_root_mapsToCriticalLine hroot
  rcases hJordan with ⟨P, hPdet, hP⟩
  refine ⟨P, hPdet, ?_, transfer_charpoly_eq_repeated_root M z htrace hdet,
    hzCircle, hcritical⟩
  rw [hJnil] at hP
  exact hP

/-- The actual two-site prime-chain partition polynomial supplies the
Lee--Yang and Cayley conclusions in the finite LogCFT bridge.  The transfer
matrix is still required to satisfy the repeated-root and non-scalar
conditions: this theorem does not identify a partition-polynomial root with
an eigenvalue of an independently chosen matrix. -/
theorem actualPrimePartitionRoot_and_double_transfer_eigenvalue_yield_logJordan
    (D : InfoGeometry.Canonical.PrimeLeeYangFerromagnet.FinitePrimeChainData 2)
    {lam : ℝ} (hlam : 0 < lam) (z : ℂ) (M : TransferMatrix2)
    (hroot :
      (InfoGeometry.Canonical.PrimePartitionPolynomials.partitionPolynomial D lam).IsRoot z)
    (htrace : M.trace = z + z) (hdet : M.det = z * z)
    (hscalar : M ≠ z • (1 : TransferMatrix2)) :
    ∃ P : TransferMatrix2,
      P.det ≠ 0 ∧
      (M - z • (1 : TransferMatrix2)) * P =
        P * InfoGeometry.Physics.N_log ∧
      Matrix.charpoly M = (X - C z) ^ 2 ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle z ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnCriticalLine
        (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToTemperature z) := by
  have hcircle :=
    InfoGeometry.Canonical.PrimeLeeYangActualN2.root_on_unit_circle D (le_of_lt hlam) hroot
  have hcritical :=
    InfoGeometry.Canonical.PrimeLeeYangActualN2.root_maps_to_critical_line D hlam hroot
  have hJordan :=
    InfoGeometry.Physics.repeatedRoot_nonScalar_has_jordan_basis
      M z htrace hdet hscalar
  have hJnil :
      InfoGeometry.Physics.jordanNilpotent2 (K := ℂ) =
        InfoGeometry.Physics.N_log := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Physics.jordanNilpotent2, InfoGeometry.Physics.N_log]
  rcases hJordan with ⟨P, hPdet, hP⟩
  refine ⟨P, hPdet, ?_, transfer_charpoly_eq_repeated_root M z htrace hdet,
    hcircle, hcritical⟩
  rw [hJnil] at hP
  exact hP

end InfoGeometry.Physics.PrimeLeeYangLogCFTEdgeBridge
