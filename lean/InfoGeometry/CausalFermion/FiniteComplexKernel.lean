/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian

set_option autoImplicit false

/-!
# Finite complex evaluation kernels and closed-chain Lagrangian

This module uses native complex matrices and conjugate transpose. It proves
the finite evaluation/kernel factorization over potentially different state
and spin carriers. The action specialization below uses a spin carrier of
dimension `2n`, so its characteristic-root multiset has exactly the CFS list
length. It remains a finite matrix model: no Hilbert-space measure, support,
inertia-to-evaluation construction, or continuum limit is asserted.
-/

namespace InfoGeometry.CausalFermion

open Polynomial
open scoped BigOperators

variable {S H : Type*} [Fintype S] [DecidableEq S]
  [Fintype H] [DecidableEq H]

/-- Complex local correlation matrix induced by an evaluation matrix. -/
def complexLocalCorrelation (η : Matrix S S ℂ) (E : Matrix S H ℂ) :
    Matrix H H ℂ := -(Matrix.conjTranspose E * η * E)

/-- Complex two-point kernel from the `F` spin carrier to the `E` spin carrier. -/
def complexKernel (η : Matrix S S ℂ) (E F : Matrix S H ℂ) : Matrix S S ℂ :=
  -(E * Matrix.conjTranspose F * η)

/-- Complex closed chain based at the `E` endpoint. -/
def complexClosedChain (η : Matrix S S ℂ) (E F : Matrix S H ℂ) : Matrix S S ℂ :=
  complexKernel η E F * complexKernel η F E

/-- Rectangular factors for the local-correlation product and closed chain. -/
def complexCorrelationLeft (η : Matrix S S ℂ) (E : Matrix S H ℂ) : Matrix H S ℂ :=
  Matrix.conjTranspose E * η

def complexCorrelationRight (η : Matrix S S ℂ) (E F : Matrix S H ℂ) : Matrix S H ℂ :=
  E * Matrix.conjTranspose F * η * F

theorem complex_correlation_product_factorization (η : Matrix S S ℂ)
    (E F : Matrix S H ℂ) :
    complexLocalCorrelation η E * complexLocalCorrelation η F =
      complexCorrelationLeft η E * complexCorrelationRight η E F := by
  simp [complexLocalCorrelation, complexCorrelationLeft, complexCorrelationRight,
    Matrix.mul_assoc]

theorem complex_closed_chain_factorization (η : Matrix S S ℂ)
    (E F : Matrix S H ℂ) :
    complexClosedChain η E F =
      complexCorrelationRight η E F * complexCorrelationLeft η E := by
  simp [complexClosedChain, complexKernel, complexCorrelationLeft,
    complexCorrelationRight, Matrix.mul_assoc]

/-- Reversing the endpoints reverses the two kernel factors. Their
characteristic polynomials agree by the square-matrix `AB`/`BA` identity. -/
theorem complex_closed_chain_charpoly_swap (η : Matrix S S ℂ)
    (E F : Matrix S H ℂ) :
    (complexClosedChain η E F).charpoly =
      (complexClosedChain η F E).charpoly := by
  simpa [complexClosedChain] using
    (Matrix.charpoly_mul_comm (complexKernel η E F) (complexKernel η F E))

/-- Dimension-padded characteristic-polynomial bridge over `ℂ`. -/
theorem complex_charpoly_correlation_product_closed_chain (η : Matrix S S ℂ)
    (E F : Matrix S H ℂ) :
    (Polynomial.X : Polynomial ℂ) ^ Fintype.card S *
        (complexLocalCorrelation η E * complexLocalCorrelation η F).charpoly =
      (Polynomial.X : Polynomial ℂ) ^ Fintype.card H *
        (complexClosedChain η E F).charpoly := by
  rw [complex_correlation_product_factorization, complex_closed_chain_factorization]
  exact Matrix.charpoly_mul_comm' (complexCorrelationLeft η E)
    (complexCorrelationRight η E F)

/- For a Hermitian spin form, each finite local correlation matrix is Hermitian. -/
theorem complexLocalCorrelation_isHermitian (η : Matrix S S ℂ)
    (E : Matrix S H ℂ) (hη : η.IsHermitian) :
    (complexLocalCorrelation η E).IsHermitian := by
  change (-(Matrix.conjTranspose E * η * E)).conjTranspose =
    -(Matrix.conjTranspose E * η * E)
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [hη]
  rw [← Matrix.mul_assoc]

/-- Finite pointwise closed-chain Lagrangian on a spin carrier of dimension `2n`.
Its root multiset therefore has exactly `2n` entries with algebraic
multiplicity. The `κ` term is included explicitly. -/
noncomputable def finiteClosedChainKappaLagrangian (n : ℕ) {H : Type*}
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) : ℝ :=
  matrixRootModulusVariance (complexClosedChain η E F) +
    κ * (Multiset.sum ((algebraicSpectrum (complexClosedChain η E F)).map fun z => ‖z‖)) ^ 2

theorem finiteClosedChainKappaLagrangian_root_count (n : ℕ) {H : Type*}
    [Fintype H] [DecidableEq H]
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) :
    Fintype.card (algebraicSpectrum (complexClosedChain η E F)) = 2 * n := by
  exact algebraicRootOccurrences_card _

/-- The finite closed-chain spectral Lagrangian is symmetric in its two
endpoints. This follows from the exact square-matrix characteristic-polynomial
identity, preserving root multiplicities and the κ correction. -/
theorem finiteClosedChainKappaLagrangian_swap (n : ℕ) {H : Type*}
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) :
    finiteClosedChainKappaLagrangian n κ η E F =
      finiteClosedChainKappaLagrangian n κ η F E := by
  unfold finiteClosedChainKappaLagrangian
  simp only [matrixRootModulusVariance, algebraicSpectrum]
  rw [complex_closed_chain_charpoly_swap]

theorem finiteClosedChainKappaLagrangian_nonneg (n : ℕ) {H : Type*}
    [Fintype H] [DecidableEq H] (κ : ℝ) (hκ : 0 ≤ κ) (hn : 0 < n)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) :
    0 ≤ finiteClosedChainKappaLagrangian n κ η E F := by
  unfold finiteClosedChainKappaLagrangian
  apply add_nonneg
  · have hdim : 0 < 2 * n := Nat.mul_pos (by decide) hn
    exact matrixRootModulusVariance_nonneg _ hdim
  · exact mul_nonneg hκ (sq_nonneg _)

end InfoGeometry.CausalFermion
