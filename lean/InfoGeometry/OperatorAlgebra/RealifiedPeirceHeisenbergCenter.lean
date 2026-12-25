/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.Realification
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale

/-!
# Realification of a Peirce Heisenberg center

This file uses the repository's existing `realify` map. It records two exact facts needed when
passing from a complex `(1,4,1)` corner model to doubled real coordinates: realification
preserves commutators, and a complex scalar in the top-right matrix-unit corner becomes its real
and imaginary channels. It does not identify this finite corner with the identity-valued CCR.
-/

namespace InfoGeometry.OperatorAlgebra.RealifiedPeirceHeisenbergCenter

open InfoGeometry.Quantum.Realification
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

variable {n : Type*} [Fintype n]

/-- Realification preserves the associative commutator of square complex matrices. -/
theorem realify_commutator (A B : Matrix n n ℂ) :
    realify A * realify B - realify B * realify A = realify (A * B - B * A) := by
  calc
    realify A * realify B - realify B * realify A =
        realify (A * B) - realify (B * A) := by rw [realify_mul, realify_mul]
    _ = realify (A * B - B * A) := by rw [← realify_sub]

variable [DecidableEq n]
variable {ι : Type*} [DecidableEq ι]

section PeircePartitionRealification

variable [Fintype ι]

/-- Transport a finite complex matrix Peirce partition to the doubled real matrix carrier.
The new carrier is indexed by `n ⊕ n`, exactly the index type used by `realify`. -/
def realifiedPeircePartition
    (P : PeircePartition (Matrix n n ℂ) ι) :
    PeircePartition (Matrix (n ⊕ n) (n ⊕ n) ℝ) ι where
  proj i := realify (P.proj i)
  idem i := by
    rw [← realify_mul, P.idem]
  orthog hij := by
    rw [← realify_mul, P.orthog hij, realify_zero]
  complete := by
    rw [← realify_sum, P.complete, realify_one]

/-- Realification intertwines Peirce conditional expectations, so the finite-stage
pinching decomposition survives on the doubled real carrier. -/
theorem realify_pinch
    (P : PeircePartition (Matrix n n ℂ) ι) (X : Matrix n n ℂ) :
    realify (P.pinch X) = (realifiedPeircePartition P).pinch (realify X) := by
  simp only [PeircePartition.pinch, realify_sum, realify_mul,
    realifiedPeircePartition]

end PeircePartitionRealification

/-- The real and imaginary channels of the realification of a complex matrix unit. -/
def realMatrixUnitChannels (i j : ι) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ × Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (Matrix.single (Sum.inl i) (Sum.inl j) 1 +
      Matrix.single (Sum.inr i) (Sum.inr j) 1,
    -Matrix.single (Sum.inl i) (Sum.inr j) 1 +
      Matrix.single (Sum.inr i) (Sum.inl j) 1)

@[simp] private theorem complex_re_if_zero {p : Prop} [Decidable p] (c : ℂ) :
    (if p then c else 0).re = if p then c.re else 0 := by
  by_cases hp : p <;> simp [hp]

@[simp] private theorem complex_im_if_zero {p : Prop} [Decidable p] (c : ℂ) :
    (if p then c else 0).im = if p then c.im else 0 := by
  by_cases hp : p <;> simp [hp]

/-- A complex coefficient in a matrix unit is encoded exactly in the two real channels. -/
theorem realify_complex_scalar_matrixUnit (c : ℂ) (i j : ι) :
    realify (c • Matrix.single i j (1 : ℂ)) =
      c.re • (realMatrixUnitChannels i j).1 +
        c.im • (realMatrixUnitChannels i j).2 := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [realMatrixUnitChannels, realify, Matrix.single_apply, ha, hb, eq_comm]
    | inr b =>
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [realMatrixUnitChannels, realify, Matrix.single_apply, ha, hb, eq_comm]
  | inr a =>
    cases b with
    | inl b =>
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [realMatrixUnitChannels, realify, Matrix.single_apply, ha, hb, eq_comm]
    | inr b =>
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [realMatrixUnitChannels, realify, Matrix.single_apply, ha, hb, eq_comm]

/-- The central matrix unit in the complex `(1,4,1)` matrix model `Fin 6 = 1+4+1`. -/
def complex141Center : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.single 0 5 1

/-- The adjacent matrix units `E₀₁` and `E₁₅` have grade `−1` in the repository's
`i-j` convention, and their commutator has grade `−2`. Its central corner is `E₀₅`,
not the identity matrix. -/
theorem complex141Heisenberg_matrixUnit_commutator :
    Matrix.single (0 : Fin 6) 1 (1 : ℂ) * Matrix.single 1 5 1 -
      Matrix.single 1 5 (1 : ℂ) * Matrix.single 0 1 1 = complex141Center := by
  simp [complex141Center]

/-- The two adjacent matrix units do not commute; the defect is witnessed by the
nonzero top-right Peirce corner. -/
theorem complex141Heisenberg_matrixUnit_commutator_ne_zero :
    Matrix.single (0 : Fin 6) (1 : Fin 6) (1 : ℂ) *
        Matrix.single (1 : Fin 6) (5 : Fin 6) (1 : ℂ) -
      Matrix.single (1 : Fin 6) (5 : Fin 6) (1 : ℂ) *
        Matrix.single (0 : Fin 6) (1 : Fin 6) (1 : ℂ) ≠ 0 := by
  rw [complex141Heisenberg_matrixUnit_commutator]
  intro h
  have h05 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 5) h
  norm_num [complex141Center, Matrix.single_apply] at h05

/-- An explicit existential witness that this finite complex matrix carrier is noncommutative.
The displayed pair is the row and column pair whose bracket is the central corner. -/
theorem complex141_matrixNoncommutativityWitness :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.single (0 : Fin 6) 1 1, Matrix.single 1 5 (1 : ℂ), ?_⟩
  intro h
  exact complex141Heisenberg_matrixUnit_commutator_ne_zero (sub_eq_zero.mpr h)

/-- The same matrix-unit commutator after doubled-real realification. -/
theorem realify_complex141Heisenberg_commutator :
    realify (Matrix.single (0 : Fin 6) 1 (1 : ℂ)) *
        realify (Matrix.single 1 5 1) -
      realify (Matrix.single 1 5 (1 : ℂ)) *
        realify (Matrix.single 0 1 1) = realify complex141Center := by
  calc
    _ = realify
          (Matrix.single (0 : Fin 6) 1 (1 : ℂ) * Matrix.single 1 5 1 -
            Matrix.single 1 5 (1 : ℂ) * Matrix.single 0 1 1) := by
          exact realify_commutator _ _
    _ = realify complex141Center := congrArg realify complex141Heisenberg_matrixUnit_commutator

/-- The realified center has the two real channels of the complex top-right corner. -/
theorem realify_complex141Center_scalar (c : ℂ) :
    realify (c • complex141Center) =
      c.re • (realMatrixUnitChannels (0 : Fin 6) 5).1 +
        c.im • (realMatrixUnitChannels (0 : Fin 6) 5).2 := by
  exact realify_complex_scalar_matrixUnit c 0 5

/-- A complex central Peirce commutator becomes its two real scalar channels. -/
theorem realify_commutator_eq_center_channels
    (A B : Matrix (Fin 6) (Fin 6) ℂ) (c : ℂ)
    (h : A * B - B * A = c • complex141Center) :
    realify A * realify B - realify B * realify A =
      c.re • (realMatrixUnitChannels (0 : Fin 6) 5).1 +
        c.im • (realMatrixUnitChannels (0 : Fin 6) 5).2 := by
  rw [realify_commutator, h, realify_complex141Center_scalar]

/-- Realification maps the finite Peirce center to a non-identity matrix. -/
theorem realify_complex141Center_ne_one :
    realify complex141Center ≠ (1 : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  norm_num [complex141Center, realify, Matrix.single_apply] at h00

/-- A finite real matrix commutator cannot equal the identity: cyclicity of trace makes its
trace zero, whereas this carrier has positive dimension. This keeps the Peirce center distinct
from the identity-valued canonical CCR scalar. -/
theorem doubledFiniteMatrix_commutator_ne_one
    (A B : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ) :
    A * B - B * A ≠ 1 := by
  intro h
  have htrace := congrArg Matrix.trace h
  simp only [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self] at htrace
  rw [Matrix.trace_one] at htrace
  norm_num [Fintype.card_sum, Fintype.card_fin] at htrace

#print axioms realify_commutator
#print axioms realifiedPeircePartition
#print axioms realify_pinch
#print axioms realify_complex_scalar_matrixUnit
#print axioms realify_complex141Center_scalar
#print axioms complex141Heisenberg_matrixUnit_commutator
#print axioms complex141Heisenberg_matrixUnit_commutator_ne_zero
#print axioms complex141_matrixNoncommutativityWitness
#print axioms realify_complex141Heisenberg_commutator
#print axioms realify_commutator_eq_center_channels
#print axioms realify_complex141Center_ne_one
#print axioms doubledFiniteMatrix_commutator_ne_one

end InfoGeometry.OperatorAlgebra.RealifiedPeirceHeisenbergCenter
