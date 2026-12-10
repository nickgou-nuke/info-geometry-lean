/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CliffordWeyl.DiracSolderOperatorAction
import InfoGeometry.CliffordWeyl.SpinorBilinearCovariantConnection
import InfoGeometry.Canonical.OperatorFrechetForms
set_option autoImplicit false

/-!
# Covariant differentiation of spinor soldering operators

For a metric-compatible operator connection, the covariant derivatives of the
two spinor slots induce the commutator connection on their soldering operator.
All products retain their matrix order.
-/

namespace InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

open Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n]

/-- A Fierz contraction may be read after pairing with any external spinor
bra and ket: the product of two solder operators reduces to the contracted
intermediate spinor pairing times the expectation of the composed solder. -/
theorem bilinear_solder_fierz_contraction
    (η : Matrix n n R) (a b c d left right : n → R) :
    bilinear η (solder η a b * solder η c d) left right =
      (diracRow η b ⬝ᵥ c) * bilinear η (solder η a d) left right := by
  rw [solder_fierz_product]
  simp [bilinear, Matrix.smul_mulVec, dotProduct_smul]

section FrechetExpectationTensor

open InfoGeometry.Canonical.OperatorFrechetForms

variable [DecidableEq n]

noncomputable local instance : NormedAddCommGroup (Matrix n n ℂ) :=
  Matrix.frobeniusNormedAddCommGroup

noncomputable local instance : NormedSpace ℂ (Matrix n n ℂ) :=
  Matrix.frobeniusNormedSpace

variable {A T : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- The rank-`k` covariant tensor field obtained by taking the spinor
expectation of every value of an operator-valued Fréchet `k`-form.  Its
arguments are the complete `k`-tuple of tangent directions. -/
def spinorExpectationFrechetTensor (k : ℕ)
    (ω : OperatorFrechetForm A T (Matrix n n ℂ) k)
    (η : Matrix n n ℂ) (left right : n → ℂ) :
    A → (Fin k → T) → ℂ :=
  fun x v => bilinear η (ω x v) left right

/-- Each component of the expectation tensor is the trace pairing of the
operator-valued Fréchet form with the dual soldering operator. -/
theorem spinorExpectationFrechetTensor_eq_trace (k : ℕ)
    (ω : OperatorFrechetForm A T (Matrix n n ℂ) k)
    (η : Matrix n n ℂ) (left right : n → ℂ) (x : A) (v : Fin k → T) :
    spinorExpectationFrechetTensor k ω η left right x v =
      trace (ω x v * solder η right left) := by
  exact (solder_trace_readout η (ω x v) right left).symm

/-- The rank-`k` expectation tensor is alternating in its tangent directions. -/
theorem spinorExpectationFrechetTensor_diagonal_zero (k : ℕ)
    (ω : OperatorFrechetForm A T (Matrix n n ℂ) k)
    (η : Matrix n n ℂ) (left right : n → ℂ) (x : A)
    (v : Fin k → T) {i j : Fin k} (hij : i ≠ j) (hv : v i = v j) :
    spinorExpectationFrechetTensor k ω η left right x v = 0 := by
  unfold spinorExpectationFrechetTensor
  rw [(ω x).map_eq_zero_of_eq v hv hij]
  simp [bilinear]

/-- Multilinearity in each tangent slot survives spinor expectation. -/
theorem spinorExpectationFrechetTensor_add_slot (k : ℕ)
    (ω : OperatorFrechetForm A T (Matrix n n ℂ) k)
    (η : Matrix n n ℂ) (left right : n → ℂ) (x : A)
    (v : Fin k → T) (i : Fin k) (s t : T) :
    spinorExpectationFrechetTensor k ω η left right x (Function.update v i (s + t)) =
      spinorExpectationFrechetTensor k ω η left right x (Function.update v i s) +
        spinorExpectationFrechetTensor k ω η left right x (Function.update v i t) := by
  unfold spinorExpectationFrechetTensor
  rw [(ω x).map_update_add v i s t]
  simp [bilinear, Matrix.add_mulVec, dotProduct_add]

/-- Scalar homogeneity in each tangent slot survives spinor expectation. -/
theorem spinorExpectationFrechetTensor_smul_slot (k : ℕ)
    (ω : OperatorFrechetForm A T (Matrix n n ℂ) k)
    (η : Matrix n n ℂ) (left right : n → ℂ) (x : A)
    (v : Fin k → T) (i : Fin k) (c : ℂ) (t : T) :
    spinorExpectationFrechetTensor k ω η left right x
        (Function.update v i (c • t)) =
      c • spinorExpectationFrechetTensor k ω η left right x
        (Function.update v i t) := by
  unfold spinorExpectationFrechetTensor
  rw [(ω x).map_update_smul v i c t]
  simp [bilinear, Matrix.smul_mulVec, dotProduct_smul]

end FrechetExpectationTensor

end InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
