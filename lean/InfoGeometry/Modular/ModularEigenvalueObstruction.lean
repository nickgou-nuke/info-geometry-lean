/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.ComplexMatrixTomitaDuality
set_option autoImplicit false

/-!
# Finite-dimensional modular eigenvalue obstruction

Finite-matrix shadow of the eigenvalue/period obstruction in
Marrakchi–Vaes, "Ergodic states on type III₁ factors and ergodic actions"
(arXiv:2305.14217), Lemma 2.1: if the modular operator `Δ_φ` has an
eigenvector `u` with eigenvalue `c` (i.e. `ρ u = c • (u ρ)`), then taking
traces forces `(1 - c) · Tr(ρ u) = 0`; in particular `c = 1` whenever
`Tr(ρ u) ≠ 0`. All statements are exact finite complex-matrix identities.
-/

open Matrix
open InfoGeometry.Modular.ComplexMatrixTomitaDuality

namespace InfoGeometry.Modular.ModularEigenvalueObstruction

variable {n : ℕ}

/-- If `ρ u = c • (u ρ)` (i.e. `u` is a `c`-eigenvector of `Δ_φ`), then
`(1 - c) · Tr(ρ u) = 0`. -/
theorem modular_eigen_trace_obstruction (ρ u : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (h : ρ * u = c • (u * ρ)) : (1 - c) * (ρ * u).trace = 0 := by
  have ht : (ρ * u).trace = c * (ρ * u).trace := by
    calc (ρ * u).trace = (c • (u * ρ)).trace := by rw [h]
      _ = c • (u * ρ).trace := Matrix.trace_smul _ _
      _ = c * (u * ρ).trace := by rw [smul_eq_mul]
      _ = c * (ρ * u).trace := by rw [Matrix.trace_mul_comm u ρ]
  rw [sub_mul, one_mul, ← ht, sub_self]

/-- Corollary: a modular eigenvector with nonzero `Tr(ρ u)` forces `c = 1`. -/
theorem modular_eigenvalue_eq_one_of_trace_ne_zero (ρ u : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (h : ρ * u = c • (u * ρ)) (htr : (ρ * u).trace ≠ 0) : c = 1 := by
  have h0 := modular_eigen_trace_obstruction ρ u c h
  rcases mul_eq_zero.mp h0 with h1 | ht'
  · exact (sub_eq_zero.mp h1).symm
  · exact absurd ht' htr

/-- `Δ_φ u = c • u` is equivalent to `ρ u = c • (u ρ)`. -/
theorem modularOp_smul_iff (F : PositiveComplexDensityFactor n)
    (u : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    modularOp F u = c • u ↔ F.rho * u = c • (u * F.rho) := by
  simp only [modularOp, Matrix.mul_assoc]
  constructor
  · intro h
    have h' := congrArg (· * F.rho) h
    simp only [Matrix.mul_assoc, F.rhoInv_mul_rho, mul_one, smul_mul_assoc] at h'
    exact h'
  · intro h
    have h' := congrArg (· * F.rhoInv) h
    simp only [Matrix.mul_assoc, F.rho_mul_rhoInv, mul_one, smul_mul_assoc] at h'
    exact h'

/-- Combined obstruction for the repo's modular operator: if `Δ_φ u = c • u`
and `Tr(ρ u) ≠ 0`, then `c = 1`. -/
theorem modularOp_eigenvalue_eq_one (F : PositiveComplexDensityFactor n)
    (u : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (h : modularOp F u = c • u) (htr : (F.rho * u).trace ≠ 0) : c = 1 :=
  modular_eigenvalue_eq_one_of_trace_ne_zero F.rho u c (modularOp_smul_iff F u c |>.mp h) htr

end InfoGeometry.Modular.ModularEigenvalueObstruction
