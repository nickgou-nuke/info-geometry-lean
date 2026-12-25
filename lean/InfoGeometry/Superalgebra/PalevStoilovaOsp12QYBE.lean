/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge

/-!
# Palev–Stoilova (1995): root-of-unity para-Bose R-matrices

This owner proves the finite-dimensional fermionic QYBE and braid identities
for a four-state matrix family, records its Example 1 specialization, and
encodes the displayed sparse 9×9 Class II Example 2 matrix and its 9→6→4
submatrix branch. It also records a separate ring-valued sparse family with
algebraic 9→6→4 restrictions and one scalar identity; these are not identified
with the analytic Class II matrices and do not prove their QYBE. Scalar
central-character obstruction data and signed q-numbers are included
separately. The general root-of-unity representation theory is not inferred
from these finite matrix calculations.

Source: T. D. Palev and N. I. Stoilova, “New Solutions of the Yang-Baxter
Equation Based on Root of 1 Representations of the Para-Bose Superalgebra
U_q[osp(1/2)],” arXiv:q-alg/9507027v1 (1995), especially (2.4)–(2.9),
(3.5), and (3.8)–(3.21).
-/

set_option autoImplicit false

namespace InfoGeometry.Superalgebra.PalevStoilovaOsp12QYBE

open Matrix

section UniversalFermionicRMatrix

variable {R : Type*} [CommRing R]

def idx2 : Fin 2 → Fin 2 → Fin 4
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 3

def fermR (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, 0, 0, 0;
     0, b, 0, 0;
     0, c, b, 0;
     0, 0, 0, d]

def fermRtilde (a b c : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, 0, 0, 0;
     0, c, b, 0;
     0, b, 0, 0;
     0, 0, 0, a]

def superPerm2 : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, -1]

theorem fermRtilde_eq_superPerm_mul (a b c : R) :
    superPerm2 * fermR a b c (-a) = fermRtilde a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [superPerm2, fermR, fermRtilde, Matrix.mul_apply, Fin.sum_univ_four]

abbrev State3 := Fin 2 × Fin 2 × Fin 2

def R12 (a b c d : R) : Matrix State3 State3 R :=
  fun i j => if i.2.2 = j.2.2 then fermR a b c d (idx2 i.1 i.2.1) (idx2 j.1 j.2.1) else 0

def R23 (a b c d : R) : Matrix State3 State3 R :=
  fun i j => if i.1 = j.1 then fermR a b c d (idx2 i.2.1 i.2.2) (idx2 j.2.1 j.2.2) else 0

def P23 : Matrix State3 State3 R :=
  fun i j =>
    if i.1 = j.1 ∧ i.2.1 = j.2.2 ∧ i.2.2 = j.2.1 then
      if i.2.1 = 1 ∧ i.2.2 = 1 then -1 else 1
    else 0

def R13 (a b c d : R) : Matrix State3 State3 R :=
  P23 * R12 a b c d * P23

def sigma1 (a b c : R) : Matrix State3 State3 R :=
  fun i j => if i.2.2 = j.2.2 then fermRtilde a b c (idx2 i.1 i.2.1) (idx2 j.1 j.2.1) else 0

def sigma2 (a b c : R) : Matrix State3 State3 R :=
  fun i j => if i.1 = j.1 then fermRtilde a b c (idx2 i.2.1 i.2.2) (idx2 j.2.1 j.2.2) else 0

theorem P23_sq : (P23 : Matrix State3 State3 R) * P23 = 1 := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [P23, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem R13_explicit (a b c d : R) (i j : State3) :
    R13 a b c d i j =
      if i.2.1 = j.2.1 then
        (if i.2.1 = 1 ∧ i.1 ≠ j.1 then (-1 : R) else 1) *
          fermR a b c d (idx2 i.1 i.2.2) (idx2 j.1 j.2.2)
      else 0 := by
  rcases i with ⟨i₁, i₂, i₃⟩
  rcases j with ⟨j₁, j₂, j₃⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [R13, P23, R12, fermR, idx2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma fermR_qybe_coeff (a b c : R) (h : b ^ 2 = a * (a - c)) :
    a * b ^ 2 = a * b ^ 2 ∧
    b ^ 2 + a * c = a ^ 2 ∧
    -c * a ^ 2 = c * (c * (-a) - b ^ 2) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [h]; ring
  · calc -c * a ^ 2 = c * (-(a ^ 2)) := by ring
      _ = c * (c * (-a) - a * (a - c)) := by ring
      _ = c * (c * (-a) - b ^ 2) := by rw [← h]

set_option maxHeartbeats 400000 in
private lemma fermR_qybe_00 (a b c : R) (h : b ^ 2 = a * (a - c))
    (i₃ j₁ j₂ j₃ : Fin 2) :
    (R12 a b c (-a) * R13 a b c (-a) * R23 a b c (-a)) (0, 0, i₃) (j₁, j₂, j₃) =
      (R23 a b c (-a) * R13 a b c (-a) * R12 a b c (-a)) (0, 0, i₃) (j₁, j₂, j₃) := by
  have hb2 : b ^ 2 = a ^ 2 - a * c := by rw [h]; ring
  fin_cases i₃ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      R12, R23, R13, P23, fermR, idx2] <;>
    (ring_nf; try rw [hb2]; ring)

set_option maxHeartbeats 400000 in
private lemma fermR_qybe_01 (a b c : R) (h : b ^ 2 = a * (a - c))
    (i₃ j₁ j₂ j₃ : Fin 2) :
    (R12 a b c (-a) * R13 a b c (-a) * R23 a b c (-a)) (0, 1, i₃) (j₁, j₂, j₃) =
      (R23 a b c (-a) * R13 a b c (-a) * R12 a b c (-a)) (0, 1, i₃) (j₁, j₂, j₃) := by
  have hb2 : b ^ 2 = a ^ 2 - a * c := by rw [h]; ring
  fin_cases i₃ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      R12, R23, R13, P23, fermR, idx2] <;>
    (ring_nf; try rw [hb2]; ring)

set_option maxHeartbeats 400000 in
private lemma fermR_qybe_10 (a b c : R) (h : b ^ 2 = a * (a - c))
    (i₃ j₁ j₂ j₃ : Fin 2) :
    (R12 a b c (-a) * R13 a b c (-a) * R23 a b c (-a)) (1, 0, i₃) (j₁, j₂, j₃) =
      (R23 a b c (-a) * R13 a b c (-a) * R12 a b c (-a)) (1, 0, i₃) (j₁, j₂, j₃) := by
  have hb2 : b ^ 2 = a ^ 2 - a * c := by rw [h]; ring
  fin_cases i₃ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      R12, R23, R13, P23, fermR, idx2] <;>
    (ring_nf; try rw [hb2]; ring)

set_option maxHeartbeats 400000 in
private lemma fermR_qybe_11 (a b c : R) (h : b ^ 2 = a * (a - c))
    (i₃ j₁ j₂ j₃ : Fin 2) :
    (R12 a b c (-a) * R13 a b c (-a) * R23 a b c (-a)) (1, 1, i₃) (j₁, j₂, j₃) =
      (R23 a b c (-a) * R13 a b c (-a) * R12 a b c (-a)) (1, 1, i₃) (j₁, j₂, j₃) := by
  have hb2 : b ^ 2 = a ^ 2 - a * c := by rw [h]; ring
  fin_cases i₃ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      R12, R23, R13, P23, fermR, idx2] <;>
    (ring_nf; try rw [hb2]; ring)

theorem fermR_qybe (a b c : R) (h : b ^ 2 = a * (a - c)) :
    R12 a b c (-a) * R13 a b c (-a) * R23 a b c (-a) =
      R23 a b c (-a) * R13 a b c (-a) * R12 a b c (-a) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  fin_cases i₁ <;> fin_cases i₂
  · exact fermR_qybe_00 a b c h i₃ j₁ j₂ j₃
  · exact fermR_qybe_01 a b c h i₃ j₁ j₂ j₃
  · exact fermR_qybe_10 a b c h i₃ j₁ j₂ j₃
  · exact fermR_qybe_11 a b c h i₃ j₁ j₂ j₃

set_option maxHeartbeats 400000 in
theorem fermR_braid_relation (a b c : R) (h : b ^ 2 = a * (a - c)) :
    sigma1 a b c * sigma2 a b c * sigma1 a b c =
      sigma2 a b c * sigma1 a b c * sigma2 a b c := by
  have hb2 : b ^ 2 = a ^ 2 - a * c := by rw [h]; ring
  have hbb : b * b = a ^ 2 - a * c := by rw [← sq, h]; ring
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      sigma1, sigma2, fermRtilde, idx2] <;>
    (ring_nf; try rw [hb2]; ring)

theorem superPerm2_fermR_noncomm :
    (superPerm2 : Matrix (Fin 4) (Fin 4) ℤ) * fermR 1 1 1 (-1) ≠
      fermR 1 1 1 (-1) * superPerm2 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [superPerm2, fermR, Matrix.mul_apply, Fin.sum_univ_four] at h11

end UniversalFermionicRMatrix

section Example1FermionicAndHopf

variable {R : Type*} [CommRing R]

theorem ex1_constraint (α : R) :
    (α ^ 3) ^ 2 = α * (α - (α - α ^ 5)) := by
  ring

def R_ex1 (α : R) : Matrix (Fin 4) (Fin 4) R :=
  fermR α (α ^ 3) (α - α ^ 5) (-α)

theorem ex1_qybe_and_braid (α : R) :
    R12 α (α ^ 3) (α - α ^ 5) (-α) *
      R13 α (α ^ 3) (α - α ^ 5) (-α) *
      R23 α (α ^ 3) (α - α ^ 5) (-α) =
    R23 α (α ^ 3) (α - α ^ 5) (-α) *
      R13 α (α ^ 3) (α - α ^ 5) (-α) *
      R12 α (α ^ 3) (α - α ^ 5) (-α) ∧
    sigma1 α (α ^ 3) (α - α ^ 5) *
      sigma2 α (α ^ 3) (α - α ^ 5) *
      sigma1 α (α ^ 3) (α - α ^ 5) =
    sigma2 α (α ^ 3) (α - α ^ 5) *
      sigma1 α (α ^ 3) (α - α ^ 5) *
      sigma2 α (α ^ 3) (α - α ^ 5) :=
  ⟨fermR_qybe α (α ^ 3) (α - α ^ 5) (ex1_constraint α),
   fermR_braid_relation α (α ^ 3) (α - α ^ 5) (ex1_constraint α)⟩

def deltaQH (α : R) : Matrix (Fin 4) (Fin 4) R :=
  !![α ^ 4, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -(α ^ 4)]

def deltaAp (α : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     -(α ^ 6), 0, 0, 0;
     1, 0, 0, 0;
     0, 1, α ^ 2, 0]

def deltaOpAp (α : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     -(α ^ 6), 0, 0, 0;
     0, -(α ^ 2), -1, 0]

def deltaAm (α : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, α ^ 2, 0;
     0, 0, 0, α ^ 6;
     0, 0, 0, -1;
     0, 0, 0, 0]

def deltaOpAm (α : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, α ^ 2, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, -(α ^ 6);
     0, 0, 0, 0]

theorem ex1_hopf_intertwine (α : R) (h8 : α ^ 8 = -1) :
    R_ex1 α * deltaQH α = deltaQH α * R_ex1 α ∧
    R_ex1 α * deltaAp α = deltaOpAp α * R_ex1 α ∧
    R_ex1 α * deltaAm α = deltaOpAm α * R_ex1 α := by
  have h9 : α ^ 9 = -α := by
    calc α ^ 9 = α ^ 8 * α := by ring
      _ = (-1) * α := by rw [h8]
      _ = -α := by ring
  have h11 : α ^ 11 = -α ^ 3 := by
    calc α ^ 11 = α ^ 8 * α ^ 3 := by ring
      _ = (-1) * α ^ 3 := by rw [h8]
      _ = -α ^ 3 := by ring
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R_ex1, fermR, deltaQH, deltaAp, deltaOpAp, deltaAm, deltaOpAm,
          Matrix.mul_apply, Fin.sum_univ_four]
      all_goals ring_nf
      all_goals (try rw [h9])
      all_goals (try rw [h11])
      all_goals ring

theorem ex1_braid_intertwines_hopf (α : R) (h8 : α ^ 8 = -1) :
    let Rtilde := superPerm2 * R_ex1 α
    Rtilde * deltaQH α = deltaQH α * Rtilde := by
  intro Rtilde
  dsimp [Rtilde]
  have hq := (ex1_hopf_intertwine α h8).1
  have hP : superPerm2 * deltaQH α = deltaQH α * superPerm2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [superPerm2, deltaQH, Matrix.mul_apply, Fin.sum_univ_four]
  calc superPerm2 * R_ex1 α * deltaQH α
      = superPerm2 * (R_ex1 α * deltaQH α) := by noncomm_ring
    _ = superPerm2 * (deltaQH α * R_ex1 α) := by rw [hq]
    _ = (superPerm2 * deltaQH α) * R_ex1 α := by noncomm_ring
    _ = (deltaQH α * superPerm2) * R_ex1 α := by rw [hP]
    _ = deltaQH α * (superPerm2 * R_ex1 α) := by noncomm_ring

end Example1FermionicAndHopf

section FermionicParameterSpecialization

variable {R : Type*} [CommRing R]

theorem fermionic_parameter_constraint (ω : R) (h3 : ω ^ 3 = -1) :
    (ω ^ 2) ^ 2 = ω * (ω - (ω + 1)) := by
  calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
    _ = (-1) * ω := by rw [h3]
    _ = ω * (ω - (ω + 1)) := by ring

theorem fermionic_parameter_qybe_and_braid (ω : R) (h3 : ω ^ 3 = -1) :
    R12 ω (ω ^ 2) (ω + 1) (-ω) *
      R13 ω (ω ^ 2) (ω + 1) (-ω) *
      R23 ω (ω ^ 2) (ω + 1) (-ω) =
    R23 ω (ω ^ 2) (ω + 1) (-ω) *
      R13 ω (ω ^ 2) (ω + 1) (-ω) *
      R12 ω (ω ^ 2) (ω + 1) (-ω) ∧
    sigma1 ω (ω ^ 2) (ω + 1) *
      sigma2 ω (ω ^ 2) (ω + 1) *
      sigma1 ω (ω ^ 2) (ω + 1) =
    sigma2 ω (ω ^ 2) (ω + 1) *
      sigma1 ω (ω ^ 2) (ω + 1) *
      sigma2 ω (ω ^ 2) (ω + 1) :=
  ⟨fermR_qybe ω (ω ^ 2) (ω + 1) (fermionic_parameter_constraint ω h3),
   fermR_braid_relation ω (ω ^ 2) (ω + 1) (fermionic_parameter_constraint ω h3)⟩

end FermionicParameterSpecialization

section ClassIIExample2Diagram

/-! Equation (3.16) and the displayed branch below it in the source paper.
The basis order is lexical: `00, 01, 02, 10, 11, 12, 20, 21, 22`.
The branch maps retain `00, 01, 10, 11, 20, 21`, then retain the first
four of those basis vectors. -/

noncomputable def classIIPhase12 (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 12 : ℝ) : ℂ) * z)

noncomputable def classIISin6 (z : ℂ) : ℂ :=
  Complex.sin (((Real.pi / 6 : ℝ) : ℂ) * z)

noncomputable def classIICos6 (z : ℂ) : ℂ :=
  Complex.cos (((Real.pi / 6 : ℝ) : ℂ) * z)

noncomputable def classIIExample2RootMatrix (p₁ p₂ : ℂ) :
    Matrix (Fin 9) (Fin 9) ℂ :=
  !![classIIPhase12 (p₁ * p₂), 0, 0, 0, 0, 0, 0, 0, 0;
     0, classIIPhase12 (p₁ * (p₂ + 2)), 0, 0, 0, 0, 0, 0, 0;
     0, 0, classIIPhase12 (p₁ * (p₂ + 4)), 0, 0, 0, 0, 0, 0;
     0, -2 * Complex.I * classIIPhase12 (p₁ * (p₂ + 2)) * classIISin6 p₂,
       0, classIIPhase12 ((p₁ + 2) * p₂), 0, 0, 0, 0, 0;
     0, 0, -2 * Complex.I * classIIPhase12 (p₁ * (p₂ + 4)) * classIICos6 (p₂ + 1),
       0, classIIPhase12 ((p₁ + 2) * (p₂ + 2)), 0, 0, 0, 0;
     0, 0, 0, 0, 0, classIIPhase12 ((p₁ + 2) * (p₂ + 4)), 0, 0, 0;
     0, 0, -Complex.I * classIIPhase12 (p₁ * (p₂ + 4) + 2) *
         (2 * classIISin6 (2 * p₂ + 1) - 1),
       0, 2 * Complex.I * classIIPhase12 ((p₁ + 2) * (p₂ + 2)) * classIISin6 p₂,
       0, classIIPhase12 ((p₁ + 4) * p₂), 0, 0;
     0, 0, 0, 0, 0, 2 * Complex.I * classIIPhase12 ((p₁ + 2) * (p₂ + 4)) *
         classIICos6 (p₂ + 1),
       0, classIIPhase12 ((p₁ + 4) * (p₂ + 2)), 0;
     0, 0, 0, 0, 0, 0, 0, 0, classIIPhase12 ((p₁ + 4) * (p₂ + 4))]

def classIIKeepSixIndex (i : Fin 6) : Fin 9 :=
  ⟨i.val + i.val / 2, by omega⟩

def classIIKeepFourIndex (i : Fin 4) : Fin 6 :=
  ⟨i.val, by omega⟩

def principalSubmatrix {m n : ℕ} (f : Fin m → Fin n)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => A (f i) (f j)

noncomputable def classIIExample2MiddleMatrix (p₁ : ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  principalSubmatrix classIIKeepSixIndex (classIIExample2RootMatrix p₁ 2)

noncomputable def classIIExample2TerminalMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  principalSubmatrix classIIKeepFourIndex (classIIExample2MiddleMatrix 2)

theorem classIIKeepSixIndex_values :
    classIIKeepSixIndex 0 = 0 ∧ classIIKeepSixIndex 1 = 1 ∧
    classIIKeepSixIndex 2 = 3 ∧ classIIKeepSixIndex 3 = 4 ∧
    classIIKeepSixIndex 4 = 6 ∧ classIIKeepSixIndex 5 = 7 := by
  decide

theorem classIIKeepFourIndex_values :
    classIIKeepFourIndex 0 = 0 ∧ classIIKeepFourIndex 1 = 1 ∧
    classIIKeepFourIndex 2 = 2 ∧ classIIKeepFourIndex 3 = 3 := by
  decide

theorem classIIExample2_branch_diagram (p₁ : ℂ) :
    classIIExample2MiddleMatrix p₁ =
        principalSubmatrix classIIKeepSixIndex (classIIExample2RootMatrix p₁ 2) ∧
    classIIExample2TerminalMatrix =
        principalSubmatrix classIIKeepFourIndex (classIIExample2MiddleMatrix 2) := by
  exact ⟨rfl, rfl⟩

end ClassIIExample2Diagram

section CyclicNonCocommutativity

/- The scalar equality forced by equation (3.5) on cyclic irreducibles. -/
def cyclicCentralCharacterCondition {K : Type*} [Ring K]
    (x₁ x₂ z₁ z₂ : K) : Prop :=
  x₂ + z₂ * x₁ = x₁ + z₁ * x₂

/- This condition is not an identity for arbitrary scalar character values. -/
theorem cyclic_condition_not_universal {K : Type*} [Field K] :
    ¬ ∀ x₁ x₂ z₁ z₂ : K, cyclicCentralCharacterCondition x₁ x₂ z₁ z₂ := by
  intro hall
  have hbad : (1 : K) = 0 := by
    simpa [cyclicCentralCharacterCondition] using hall 0 1 0 0
  exact one_ne_zero hbad

theorem cyclic_contradiction_witness :
    ∃ x₁ x₂ z₁ z₂ : ℝ, ¬ cyclicCentralCharacterCondition x₁ x₂ z₁ z₂ := by
  refine ⟨0, 1, 0, 0, ?_⟩
  norm_num [cyclicCentralCharacterCondition]

end CyclicNonCocommutativity

section SignedQNumbers

variable {K : Type*} [Field K]

def qSignedNum (q : K) (n : ℕ) (x : ℤ) : K :=
  (q ^ ((n : ℤ) + x) - (-1 : K) ^ n * q ^ (-((n : ℤ) + x))) /
    (q - (-1 : K) ^ n * q⁻¹)

theorem qSignedNum_zero (q : K) (x : ℤ) :
    qSignedNum q 0 x = (q ^ x - q ^ (-x)) / (q - q⁻¹) := by
  unfold qSignedNum
  simp

/-- At nonnegative integral arguments and away from the denominator singularity,
the even-parity signed q-number agrees with the repository's finite-sum q-integer. -/
theorem qSignedNum_zero_eq_qNat (q : K) (hq : q ≠ 0)
    (hden : q - q⁻¹ ≠ 0) (m : ℕ) :
    qSignedNum q 0 (m : ℤ) =
      InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge.qNat q m := by
  rw [qSignedNum_zero]
  apply (div_eq_iff hden).2
  calc q ^ (m : ℤ) - q ^ (-(m : ℤ))
      = (q - q⁻¹) *
          InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge.qNat q m := by
            symm
            exact InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge.qDiff_mul_qNat q hq m
    _ = InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge.qNat q m * (q - q⁻¹) := by ring

theorem qSignedNum_one (q : K) (x : ℤ) :
    qSignedNum q 1 x = (q ^ (1 + x) + q ^ (-(1 + x))) / (q + q⁻¹) := by
  unfold qSignedNum
  simp [sub_neg_eq_add]

theorem qSignedNum_one_zero (q : K) (hden : q + q⁻¹ ≠ 0) :
    qSignedNum q 1 0 = 1 := by
  rw [qSignedNum_one]
  simp [div_self hden]

theorem qSignedNum_zero_one (q : K) (hden : q - q⁻¹ ≠ 0) :
    qSignedNum q 0 1 = 1 := by
  rw [qSignedNum_zero]
  simp [div_self hden]

end SignedQNumbers

section Example2Full9x9Tree

variable {R : Type*} [CommRing R]

abbrev Pair3 := Fin 3 × Fin 3

/-! This sparse ring-valued family records the algebraic coefficients used in
the branch calculations below. Its auxiliary parameters are unconstrained;
in particular, the last second-parameter `v₂` is not assumed to be an
inverse. This family has not been identified entrywise with the analytic
complex matrix `classIIExample2RootMatrix`. -/
def R22 (ζ u₁ u₂ v₂ w : R) : Matrix Pair3 Pair3 R :=
  let s2 : R := u₂ ^ 2 - v₂ ^ 2
  let c2 : R := ζ ^ 2 * u₂ ^ 2 + ζ ^ 10 * (-v₂ ^ 2)
  let t2 : R := -(ζ ^ 6) * s2 * c2
  fun r col =>
    match r, col with
    | (0, 0), (0, 0) => w
    | (0, 1), (0, 1) => w * u₁ ^ 2
    | (0, 2), (0, 2) => w * u₁ ^ 4
    | (1, 0), (0, 1) => -w * u₁ ^ 2 * s2
    | (1, 0), (1, 0) => w * u₂ ^ 2
    | (1, 1), (0, 2) => -w * u₁ ^ 4 * c2
    | (1, 1), (1, 1) => w * u₁ ^ 2 * u₂ ^ 2 * ζ ^ 4
    | (1, 2), (1, 2) => w * u₁ ^ 4 * u₂ ^ 2 * ζ ^ 8
    | (2, 0), (0, 2) => -(ζ ^ 8) * w * u₁ ^ 4 * t2
    | (2, 0), (1, 1) => w * u₁ ^ 2 * u₂ ^ 2 * ζ ^ 4 * s2
    | (2, 0), (2, 0) => w * u₂ ^ 4
    | (2, 1), (1, 2) => w * u₁ ^ 4 * u₂ ^ 2 * ζ ^ 8 * c2
    | (2, 1), (2, 1) => w * u₁ ^ 2 * u₂ ^ 4 * ζ ^ 8
    | (2, 2), (2, 2) => w * u₁ ^ 4 * u₂ ^ 4 * ζ ^ 16
    | _, _ => 0

def R21 (ζ u₁ : R) : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) R :=
  let s_val : R := ζ ^ 4 + ζ ^ 8
  fun r col =>
    match r, col with
    | (0, 0), (0, 0) => u₁ ^ 2
    | (0, 1), (0, 1) => u₁ ^ 4
    | (1, 0), (0, 1) => -(s_val * u₁ ^ 4)
    | (1, 0), (1, 0) => u₁ ^ 2 * ζ ^ 4
    | (1, 1), (1, 1) => u₁ ^ 4 * ζ ^ 8
    | (2, 0), (1, 1) => s_val * u₁ ^ 4 * ζ ^ 8
    | (2, 0), (2, 0) => u₁ ^ 2 * ζ ^ 8
    | (2, 1), (2, 1) => u₁ ^ 4 * ζ ^ 16
    | _, _ => 0

def R11_eq318 (ζ : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  let ω : R := ζ ^ 4
  let s_val : R := ζ ^ 4 + ζ ^ 8
  fun r col =>
    match r, col with
    | (0, 0), (0, 0) => ω
    | (0, 1), (0, 1) => ω ^ 2
    | (1, 0), (0, 1) => -(s_val * ω ^ 2)
    | (1, 0), (1, 0) => ω ^ 2
    | (1, 1), (1, 1) => -ω
    | _, _ => 0

def emb32 (p : Fin 3 × Fin 2) : Pair3 := (p.1, ⟨p.2.val, by omega⟩)
def emb22 (p : Fin 2 × Fin 2) : Fin 3 × Fin 2 := (⟨p.1.val, by omega⟩, p.2)

theorem cyclo24_implies_pow12_neg_one (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    ζ ^ 12 = -1 := by
  calc ζ ^ 12 = ζ ^ 4 * (ζ ^ 8 - ζ ^ 4 + 1) + (ζ ^ 8 - ζ ^ 4 + 1) - 1 := by ring
    _ = -1 := by rw [hζ]; ring

theorem R22_p2_eq_2_c2_zero (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    ζ ^ 2 * (ζ ^ 2) ^ 2 + ζ ^ 10 * (-(ζ ^ 10) ^ 2) = 0 := by
  have h12 : ζ ^ 12 = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  calc ζ ^ 2 * (ζ ^ 2) ^ 2 + ζ ^ 10 * (-(ζ ^ 10) ^ 2)
      = ζ ^ 6 - ζ ^ 6 * (ζ ^ 12) ^ 2 := by ring
    _ = ζ ^ 6 - ζ ^ 6 * (-1) ^ 2 := by rw [h12]
    _ = 0 := by ring

theorem R22_p2_eq_2_invariant_subspace (ζ u₁ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0)
    (r : Fin 3) (col : Fin 3 × Fin 2) :
    R22 ζ u₁ (ζ ^ 2) (ζ ^ 10) (u₁ ^ 2) (r, 2) (emb32 col) = 0 := by
  have hc : ζ ^ 2 * (ζ ^ 2) ^ 2 + ζ ^ 10 * (-(ζ ^ 10) ^ 2) = 0 := R22_p2_eq_2_c2_zero ζ hζ
  rcases col with ⟨c₁, c₂⟩
  fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [R22, emb32, hc]

private lemma r22_branch_poly₁ (ζ u₁ : R) :
    -(u₁ ^ 2 * u₁ ^ 2 * (ζ ^ 4 + ζ ^ 8)) = -((ζ ^ 4 + ζ ^ 8) * u₁ ^ 4) := by ring

private lemma r22_branch_poly₂ (ζ u₁ : R) :
    u₁ ^ 2 * u₁ ^ 2 * (ζ ^ 2) ^ 2 * ζ ^ 4 = u₁ ^ 4 * ζ ^ 8 := by ring

private lemma r22_branch_poly₃ (ζ u₁ : R) :
    u₁ ^ 2 * u₁ ^ 2 * (ζ ^ 2) ^ 2 * ζ ^ 4 * (ζ ^ 4 + ζ ^ 8) =
      (ζ ^ 4 + ζ ^ 8) * u₁ ^ 4 * ζ ^ 8 := by ring

private lemma r22_branch_poly₄ (ζ u₁ : R) :
    u₁ ^ 2 * ((ζ ^ 2) ^ 2) ^ 2 = u₁ ^ 2 * ζ ^ 8 := by ring

set_option maxHeartbeats 400000 in
theorem R22_branch_to_R21 (ζ u₁ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    ∀ r col : Fin 3 × Fin 2,
      R22 ζ u₁ (ζ ^ 2) (ζ ^ 10) (u₁ ^ 2) (emb32 r) (emb32 col) = R21 ζ u₁ r col := by
  have h12 : ζ ^ 12 = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  have hs : (ζ ^ 2) ^ 2 - (ζ ^ 10) ^ 2 = ζ ^ 4 + ζ ^ 8 := by
    calc (ζ ^ 2) ^ 2 - (ζ ^ 10) ^ 2 = ζ ^ 4 - ζ ^ 8 * ζ ^ 12 := by ring
      _ = ζ ^ 4 - ζ ^ 8 * (-1) := by rw [h12]
      _ = ζ ^ 4 + ζ ^ 8 := by ring
  intro ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [R22, R21, emb32, hs] <;>
    first
    | exact r22_branch_poly₁ ζ u₁
    | exact r22_branch_poly₂ ζ u₁
    | exact r22_branch_poly₃ ζ u₁
    | exact r22_branch_poly₄ ζ u₁
    | rfl
    | ring

private lemma r21_branch_poly₁ (ζ : R) : (ζ ^ 2) ^ 2 = ζ ^ 4 := by ring
private lemma r21_branch_poly₂ (ζ : R) : (ζ ^ 2) ^ 4 = (ζ ^ 4) ^ 2 := by ring
private lemma r21_branch_poly₃ (ζ : R) :
    -((ζ ^ 4 + ζ ^ 8) * (ζ ^ 2) ^ 4) = -((ζ ^ 4 + ζ ^ 8) * (ζ ^ 4) ^ 2) := by ring
private lemma r21_branch_poly₄ (ζ : R) : (ζ ^ 2) ^ 2 * ζ ^ 4 = (ζ ^ 4) ^ 2 := by ring
private lemma r21_branch_poly₅ (ζ : R) (h12 : ζ ^ 12 = -1) :
    (ζ ^ 2) ^ 4 * ζ ^ 8 = -(ζ ^ 4) := by
  calc (ζ ^ 2) ^ 4 * ζ ^ 8 = ζ ^ 12 * ζ ^ 4 := by ring
    _ = -1 * ζ ^ 4 := by rw [h12]
    _ = -(ζ ^ 4) := by ring

theorem R21_branch_to_R11 (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    ∀ r col : Fin 2 × Fin 2,
      R21 ζ (ζ ^ 2) (emb22 r) (emb22 col) = R11_eq318 ζ r col := by
  have h12 : ζ ^ 12 = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  intro ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [R21, R11_eq318, emb22] <;>
    first
    | exact r21_branch_poly₁ ζ
    | exact r21_branch_poly₂ ζ
    | exact r21_branch_poly₃ ζ
    | exact r21_branch_poly₄ ζ
    | exact r21_branch_poly₅ ζ h12
    | ring

/-! This checks a scalar identity at one parameter specialization. No theorem
here identifies it with a coefficient of the matrix QYBE for `R22`. -/
theorem R22_p1_1_p2_1_scalar_identity_011_to_200
    (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    let u : R := ζ
    let uinv : R := -(ζ ^ 11)
    let M := R22 ζ u u uinv ζ
    let A00 := M (0, 0) (0, 0)
    let A11 := M (1, 1) (1, 1)
    let A1001 := M (1, 0) (0, 1)
    let A2011 := M (2, 0) (1, 1)
    let A2002 := M (2, 0) (0, 2)
    A2011 * (A00 * A2002 - A11 * A1001) = A1001 * A2011 * A00 := by
  have h12 : ζ ^ 12 = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  intro u uinv M A00 A11 A1001 A2011 A2002
  have hs2 : u ^ 2 - uinv ^ 2 = ζ ^ 6 := by
    dsimp [u, uinv]
    calc ζ ^ 2 - (-(ζ ^ 11)) ^ 2 = ζ ^ 2 - ζ ^ 10 * ζ ^ 12 := by ring
      _ = ζ ^ 2 + ζ ^ 10 := by rw [h12]; ring
      _ = ζ ^ 2 * (1 + ζ ^ 8) := by ring
      _ = ζ ^ 2 * ζ ^ 4 := by
            have : 1 + ζ ^ 8 = ζ ^ 4 := by linear_combination hζ
            rw [this]
      _ = ζ ^ 6 := by ring
  have hc2 : ζ ^ 2 * u ^ 2 + ζ ^ 10 * (-uinv ^ 2) = 1 := by
    dsimp [u, uinv]
    calc ζ ^ 2 * ζ ^ 2 + ζ ^ 10 * (-( -(ζ ^ 11)) ^ 2)
        = ζ ^ 4 - ζ ^ 8 * (ζ ^ 12) ^ 2 := by ring
      _ = ζ ^ 4 - ζ ^ 8 * (-1) ^ 2 := by rw [h12]
      _ = ζ ^ 4 - ζ ^ 8 := by ring
      _ = 1 := by linear_combination -hζ
  have ht2 : -(ζ ^ 6) * (u ^ 2 - uinv ^ 2) * (ζ ^ 2 * u ^ 2 + ζ ^ 10 * (-uinv ^ 2)) = 1 := by
    rw [hs2, hc2]
    calc -(ζ ^ 6) * ζ ^ 6 * 1 = -ζ ^ 12 := by ring
      _ = -(-1) := by rw [h12]
      _ = 1 := neg_neg 1
  have hA00 : A00 = ζ := rfl
  have hA11 : A11 = ζ ^ 9 := by simp [A11, M, R22, u]; ring
  have hA1001 : A1001 = -(ζ ^ 9) := by
    simp only [A1001, M, R22]
    rw [show u ^ 2 - uinv ^ 2 = ζ ^ 6 from hs2]
    dsimp [u]
    ring
  have hA2002 : A2002 = ζ := by
    simp only [A2002, M, R22]
    rw [show -(ζ ^ 6) * (u ^ 2 - uinv ^ 2) * (ζ ^ 2 * u ^ 2 + ζ ^ 10 * (-uinv ^ 2)) = 1 from ht2]
    dsimp [u]
    calc -(ζ ^ 8) * ζ * ζ ^ 4 * 1 = -ζ ^ 12 * ζ := by ring
      _ = -(-1) * ζ := by rw [h12]
      _ = ζ := by ring
  rw [hA00, hA11, hA1001, hA2002]
  have heq : ζ * ζ - ζ ^ 9 * -(ζ ^ 9) = -(ζ ^ 9) * ζ := by
    calc ζ * ζ - ζ ^ 9 * -(ζ ^ 9)
        = ζ ^ 2 + ζ ^ 6 * ζ ^ 12 := by ring
      _ = ζ ^ 2 - ζ ^ 6 := by rw [h12]; ring
      _ = ζ ^ 2 * (1 - ζ ^ 4) := by ring
      _ = ζ ^ 2 * (-(ζ ^ 8)) := by
            have : 1 - ζ ^ 4 = -(ζ ^ 8) := by linear_combination hζ
            rw [this]
      _ = -(ζ ^ 9) * ζ := by ring
  calc A2011 * (ζ * ζ - ζ ^ 9 * -(ζ ^ 9))
      = A2011 * (-(ζ ^ 9) * ζ) := by rw [heq]
    _ = -(ζ ^ 9) * A2011 * ζ := by ring

private lemma r11_sq_eq (ζ : R) : (ζ ^ 4) ^ 2 = ζ ^ 8 := by ring

theorem R11_eq318_eq_fermR (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    ∀ r col : Fin 2 × Fin 2,
      R11_eq318 ζ r col =
        fermR (ζ ^ 4) (ζ ^ 8) (ζ ^ 4 + 1) (-(ζ ^ 4)) (idx2 r.1 r.2) (idx2 col.1 col.2) := by
  have h12 : ζ ^ 12 = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  have hc : -((ζ ^ 4 + ζ ^ 8) * (ζ ^ 4) ^ 2) = ζ ^ 4 + 1 := by
    calc -((ζ ^ 4 + ζ ^ 8) * (ζ ^ 4) ^ 2)
        = -(ζ ^ 12) - ζ ^ 4 * ζ ^ 12 := by ring
      _ = -(-1) - ζ ^ 4 * (-1) := by rw [h12]
      _ = ζ ^ 4 + 1 := by ring
  intro ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [R11_eq318, fermR, idx2, hc] <;>
    exact r11_sq_eq ζ

theorem R11_eq318_qybe_and_braid (ζ : R) (hζ : ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    let ω : R := ζ ^ 4
    R12 ω (ω ^ 2) (ω + 1) (-ω) *
      R13 ω (ω ^ 2) (ω + 1) (-ω) *
      R23 ω (ω ^ 2) (ω + 1) (-ω) =
    R23 ω (ω ^ 2) (ω + 1) (-ω) *
      R13 ω (ω ^ 2) (ω + 1) (-ω) *
      R12 ω (ω ^ 2) (ω + 1) (-ω) ∧
    sigma1 ω (ω ^ 2) (ω + 1) *
      sigma2 ω (ω ^ 2) (ω + 1) *
      sigma1 ω (ω ^ 2) (ω + 1) =
    sigma2 ω (ω ^ 2) (ω + 1) *
      sigma1 ω (ω ^ 2) (ω + 1) *
      sigma2 ω (ω ^ 2) (ω + 1) := by
  intro ω
  have h3 : ω ^ 3 = -1 := by
    dsimp [ω]
    calc (ζ ^ 4) ^ 3 = ζ ^ 12 := by ring
      _ = -1 := cyclo24_implies_pow12_neg_one ζ hζ
  have hc : (ω ^ 2) ^ 2 = ω * (ω - (ω + 1)) := by
    linear_combination ω * h3
  exact ⟨fermR_qybe ω (ω ^ 2) (ω + 1) hc, fermR_braid_relation ω (ω ^ 2) (ω + 1) hc⟩

end Example2Full9x9Tree

section ScalarIntertwinerConditionEq35

def deltaXMinusScalar {K : Type*} [CommRing K] (x₁ x₂ z₂ : K) : K :=
  x₂ + x₁ * z₂

def deltaOpXMinusScalar {K : Type*} [CommRing K] (x₁ x₂ z₁ : K) : K :=
  x₁ + z₁ * x₂

/-! A faithful scalar action and a left inverse for the intertwiner let the
scalar equality in (3.5) be derived from the stated intertwining equation. -/
theorem intertwiner_forces_eq_3_5 {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (x₁ x₂ z₁ z₂ : K) (Rmat Rinv : A)
    (hL : Rinv * Rmat = 1)
    (h_intertwine :
      Rmat * (deltaXMinusScalar x₁ x₂ z₂ • (1 : A)) =
        (deltaOpXMinusScalar x₁ x₂ z₁ • (1 : A)) * Rmat)
    (h_faithful : ∀ c : K, c • (1 : A) = 0 → c = 0) :
    x₂ + z₂ * x₁ = x₁ + z₁ * x₂ := by
  have hsub : (deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁) • Rmat = 0 := by
    rw [sub_smul, sub_eq_zero]
    calc deltaXMinusScalar x₁ x₂ z₂ • Rmat
        = Rmat * (deltaXMinusScalar x₁ x₂ z₂ • (1 : A)) := by
            rw [mul_smul_comm, mul_one]
      _ = (deltaOpXMinusScalar x₁ x₂ z₁ • (1 : A)) * Rmat := h_intertwine
      _ = deltaOpXMinusScalar x₁ x₂ z₁ • Rmat := by
            rw [smul_mul_assoc, one_mul]
  have h1 : (deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁) • (1 : A) = 0 := by
    calc (deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁) • (1 : A)
        = (deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁) • (Rinv * Rmat) := by
            rw [hL]
      _ = Rinv * ((deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁) • Rmat) := by
            rw [mul_smul_comm]
      _ = 0 := by rw [hsub, mul_zero]
  have hc : deltaXMinusScalar x₁ x₂ z₂ - deltaOpXMinusScalar x₁ x₂ z₁ = 0 := h_faithful _ h1
  unfold deltaXMinusScalar deltaOpXMinusScalar at hc
  calc x₂ + z₂ * x₁ = x₂ + x₁ * z₂ := by ring
    _ = x₁ + z₁ * x₂ := sub_eq_zero.mp hc

end ScalarIntertwinerConditionEq35

section NonCommutativityWitnesses

/-- Matrix units give an explicit non-commuting pair in `M₄(R)`. -/
theorem fin4_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 4) (Fin 4) R, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Explicit non-commutativity witness in `M₄(ℤ)` for integer matrix instantiations. -/
theorem fin4_int_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

end NonCommutativityWitnesses

end InfoGeometry.Superalgebra.PalevStoilovaOsp12QYBE
