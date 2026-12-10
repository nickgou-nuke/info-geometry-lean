/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false

/-!
# Finite operator algebra for causal fermion kernels

This file formalizes a finite real-matrix fragment of the operator construction
used in causal fermion systems. It does not construct a CFS measure, an
operator family subject to prescribed inertia bounds, or the spectral-modulus
list in the causal Lagrangian. The matrix `η` is arbitrary: the file does not
impose `η.transpose = η`, a complex Hilbert adjoint, or an indefinite
spin-space structure. Thus `localCorrelation` is an algebraic analogue, not
by itself a CFS local correlation operator.
-/

namespace InfoGeometry.CausalFermion

open Polynomial

variable {S H : Type*} [Fintype S] [DecidableEq S]
  [Fintype H] [DecidableEq H]

/-- The local correlation matrix on the evaluation carrier. -/
def localCorrelation (η : Matrix S S ℝ) (E : Matrix S H ℝ) : Matrix H H ℝ :=
  -(E.transpose * η * E)

/-- The two-point kernel from the `F` carrier to the `E` carrier. -/
def kernel (η : Matrix S S ℝ) (E F : Matrix S H ℝ) : Matrix S S ℝ :=
  -(E * F.transpose * η)

/-- The closed chain based at the `E` endpoint. -/
def closedChain (η : Matrix S S ℝ) (E F : Matrix S H ℝ) : Matrix S S ℝ :=
  kernel η E F * kernel η F E

/-- Rectangular factors whose products are the correlation product and closed chain. -/
def correlationLeft (η : Matrix S S ℝ) (E : Matrix S H ℝ) : Matrix H S ℝ :=
  E.transpose * η

def correlationRight (η : Matrix S S ℝ) (E F : Matrix S H ℝ) : Matrix S H ℝ :=
  E * F.transpose * η * F

omit [DecidableEq S] [DecidableEq H] in
theorem correlation_product_factorization (η : Matrix S S ℝ)
    (E F : Matrix S H ℝ) :
    localCorrelation η E * localCorrelation η F =
      correlationLeft η E * correlationRight η E F := by
  simp [localCorrelation, correlationLeft, correlationRight, Matrix.mul_assoc]

omit [DecidableEq S] [DecidableEq H] in
theorem closed_chain_factorization (η : Matrix S S ℝ)
    (E F : Matrix S H ℝ) :
    closedChain η E F = correlationRight η E F * correlationLeft η E := by
  simp [closedChain, kernel, correlationLeft, correlationRight, Matrix.mul_assoc]

/-- Rectangular `AB` and `BA` products have equal characteristic polynomials
after padding by the dimension-dependent zero factors. -/
theorem charpoly_correlation_product_closed_chain (η : Matrix S S ℝ)
    (E F : Matrix S H ℝ) :
    (Polynomial.X : Polynomial ℝ) ^ Fintype.card S *
        (localCorrelation η E * localCorrelation η F).charpoly =
      (Polynomial.X : Polynomial ℝ) ^ Fintype.card H *
        (closedChain η E F).charpoly := by
  rw [correlation_product_factorization, closed_chain_factorization]
  exact Matrix.charpoly_mul_comm' (correlationLeft η E) (correlationRight η E F)

end InfoGeometry.CausalFermion
