/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Two-Sector Plabic–Krein Unipotent Edge Transport & Cluster Conjugation

`Cl11Op R` is the four-coordinate carrier equipped with $2 \times 2$ matrix
multiplication over a commutative ring `R`. This module formalizes the
upper-triangular nilpotent edge twist `edgeTwist`, its unipotent transport
`edgeTransport w = 1 + edgeTwist w`, the two-sided inverse
`edgeTransportInv w = 1 - edgeTwist w`, conjugation of the black diagonal
node projector `nodeBlack`, and anticommutation with the Krein signature
involution `kreinEta = diag(1, -1)`.

### Three-Bucket Epistemic Audit Classification

* **BUCKET 1 — Constructively Proved Matrix & Krein Identities (`[kernel_verified]`):**
  - `edgeTwist_sq_zero`, `nodeBlack_edgeTwist_nodeWhite`,
    `edgeTransport_conjugation_nodeBlack`, `edgeTransport_mul_inv`,
    `edgeTransportInv_mul`, `kreinEta_sq_and_edgeTwist_anticommutator`,
    and `cl11Op_mul_noncommutative`.
* **BUCKET 2 — Eliminated Certificate Wrappers (Zero Remaining):**
  - All `Prop`-valued certificate structures from the raw transcript are eliminated.
* **BUCKET 3 — Global Plabic Graph Cluster Algebra & Grassmannian Positroids (`[bucket_3_open_debt]`):**
  - Global Postnikov plabic network equivalences (square moves and merge/unmerge
    moves across arbitrary planar bipartite graphs) remain outside this local
    $2 \times 2$ operator carrier.
-/

namespace InfoGeometry.Holography.PlabicKrein

variable {R : Type*} [Ring R]

/-- Four-coordinate carrier representing a $2 \times 2$ two-sector operator
$\begin{pmatrix} m_{11} & m_{12} \\ m_{21} & m_{22} \end{pmatrix}$ over `R`. -/
@[ext]
structure Cl11Op (R : Type*) where
  m11 : R
  m12 : R
  m21 : R
  m22 : R
  deriving DecidableEq

namespace Cl11Op

variable {R : Type*} [Ring R]

/-- Zero operator in `Cl11Op R`. -/
def zero : Cl11Op R := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity operator $\mathrm{diag}(1, 1)$ in `Cl11Op R`. -/
def one : Cl11Op R := ⟨1, 0, 0, 1⟩

/-- Krein grading involution $\eta = \mathrm{diag}(1, -1)$ separating the black
($+1$) and white ($-1$) node sectors. -/
def kreinEta : Cl11Op R := ⟨1, 0, 0, -1⟩

/-- Componentwise addition on `Cl11Op R`. -/
def add (A B : Cl11Op R) : Cl11Op R :=
  ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩

/-- Componentwise subtraction on `Cl11Op R`. -/
def sub (A B : Cl11Op R) : Cl11Op R :=
  ⟨A.m11 - B.m11, A.m12 - B.m12, A.m21 - B.m21, A.m22 - B.m22⟩

/-- Associative $2 \times 2$ matrix multiplication on `Cl11Op R`. -/
def mul (A B : Cl11Op R) : Cl11Op R :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21, A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21, A.m21 * B.m12 + A.m22 * B.m22⟩

/-- Upper-left black-node diagonal element $\mathrm{diag}(x, 0)$. -/
def nodeBlack (x : R) : Cl11Op R := ⟨x, 0, 0, 0⟩

/-- Lower-right white-node diagonal element $\mathrm{diag}(0, y)$. -/
def nodeWhite (y : R) : Cl11Op R := ⟨0, 0, 0, y⟩

/-- Upper-triangular nilpotent edge twist $\begin{pmatrix} 0 & w \\ 0 & 0 \end{pmatrix}$. -/
def edgeTwist (w : R) : Cl11Op R := ⟨0, w, 0, 0⟩

/-- Lower-triangular nilpotent dual edge twist $\begin{pmatrix} 0 & 0 \\ w & 0 \end{pmatrix}$. -/
def dualEdgeTwist (w : R) : Cl11Op R := ⟨0, 0, w, 0⟩

/-- The finite unipotent element `1 + edgeTwist w`. -/
def edgeTransport (w : R) : Cl11Op R := add one (edgeTwist w)

/-- The explicit two-sided inverse candidate `1 - edgeTwist w`. -/
def edgeTransportInv (w : R) : Cl11Op R := sub one (edgeTwist w)

/-- The lower-triangular unipotent element `1 + dualEdgeTwist w`. -/
def dualEdgeTransport (w : R) : Cl11Op R := add one (dualEdgeTwist w)

/-- The explicit two-sided inverse candidate `1 - dualEdgeTwist w`. -/
def dualEdgeTransportInv (w : R) : Cl11Op R := sub one (dualEdgeTwist w)

/-- Swap operator `edgeTwist 1 + dualEdgeTwist 1 = !![0, 1; 1, 0]`. -/
def swapOp : Cl11Op R := add (edgeTwist 1) (dualEdgeTwist 1)

instance : Inhabited (Cl11Op R) := ⟨one⟩

/-- Canonical `2 × 2` matrix realization of `Cl11Op R` (named `asMatrix` so downstream
`PlabicKreinMatrixBridge.Cl11Op.toMatrix` stays conflict-free). -/
def asMatrix (A : Cl11Op R) : Matrix (Fin 2) (Fin 2) R :=
  !![A.m11, A.m12; A.m21, A.m22]

theorem asMatrix_add (A B : Cl11Op R) :
    (add A B).asMatrix = A.asMatrix + B.asMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem asMatrix_mul (A B : Cl11Op R) :
    (mul A B).asMatrix = A.asMatrix * B.asMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [asMatrix, mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem asMatrix_one :
    (one (R := R)).asMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asMatrix, one]

/-- Right cancellation of the lower-triangular unipotent factors. -/
theorem dualEdgeTransport_mul_inv (w : R) :
    mul (dualEdgeTransport w) (dualEdgeTransportInv w) = one := by
  dsimp [dualEdgeTransport, dualEdgeTransportInv, dualEdgeTwist, one, add, sub, mul]
  ext <;> noncomm_ring

/-- Left cancellation of the lower-triangular unipotent factors. -/
theorem dualEdgeTransportInv_mul (w : R) :
    mul (dualEdgeTransportInv w) (dualEdgeTransport w) = one := by
  dsimp [dualEdgeTransport, dualEdgeTransportInv, dualEdgeTwist, one, add, sub, mul]
  ext <;> noncomm_ring

/-- The upper-triangular edge operator is nilpotent of order at most two. -/
theorem edgeTwist_sq_zero (w : R) :
    mul (edgeTwist w) (edgeTwist w) = zero := by
  dsimp [edgeTwist, mul, zero]
  ext <;> noncomm_ring

/-- Multiplication through the two diagonal sectors gives the displayed
upper-right matrix entry. This is a local matrix product identity. -/
theorem nodeBlack_edgeTwist_nodeWhite (x w y : R) :
    mul (mul (nodeBlack x) (edgeTwist w)) (nodeWhite y) =
      ⟨0, x * w * y, 0, 0⟩ := by
  dsimp [nodeBlack, edgeTwist, nodeWhite, mul]
  ext <;> noncomm_ring

/-- Conjugating the black diagonal element by the explicit unipotent element
has this finite matrix value. -/
theorem edgeTransport_conjugation_nodeBlack (x w : R) :
    mul (mul (edgeTransport w) (nodeBlack x)) (edgeTransportInv w) =
      ⟨x, -(x * w), 0, 0⟩ := by
  dsimp [edgeTransport, edgeTransportInv, nodeBlack, edgeTwist,
    one, add, sub, mul]
  ext <;> noncomm_ring

/-- Right cancellation of the two explicit unipotent factors. -/
theorem edgeTransport_mul_inv (w : R) :
    mul (edgeTransport w) (edgeTransportInv w) = one := by
  dsimp [edgeTransport, edgeTransportInv, edgeTwist, one, add, sub, mul]
  ext <;> noncomm_ring

/-- Left cancellation of the two explicit unipotent factors. -/
theorem edgeTransportInv_mul (w : R) :
    mul (edgeTransportInv w) (edgeTransport w) = one := by
  dsimp [edgeTransport, edgeTransportInv, edgeTwist, one, add, sub, mul]
  ext <;> noncomm_ring

/-- **Krein Involution & Chiral Anticommutation of `edgeTwist`
(`kreinEta_sq_and_edgeTwist_anticommutator`):**
The Krein grading operator $\eta = \mathrm{diag}(1, -1)$ squares to the identity
($\eta^2 = 1$) and strictly anticommutes with the off-diagonal edge twist
($\eta E(w) + E(w) \eta = 0$). -/
theorem kreinEta_sq_and_edgeTwist_anticommutator (w : R) :
    mul (kreinEta (R := R)) kreinEta = one ∧
    add (mul kreinEta (edgeTwist w)) (mul (edgeTwist w) kreinEta) = zero := by
  refine ⟨?_, ?_⟩
  · dsimp [kreinEta, mul, one]
    ext <;> noncomm_ring
  · dsimp [kreinEta, edgeTwist, mul, add, zero]
    ext <;> noncomm_ring

/-- Explicit non-commutativity witness on `Cl11Op ℤ`: the forward and backward
edge twists do not commute. -/
theorem cl11Op_mul_noncommutative :
    mul (edgeTwist (1 : ℤ)) (dualEdgeTwist 1) ≠
      mul (dualEdgeTwist 1) (edgeTwist 1) := by
  intro hEq
  have h11 : (mul (edgeTwist (1 : ℤ)) (dualEdgeTwist 1)).m11 =
      (mul (dualEdgeTwist 1) (edgeTwist 1)).m11 := congrArg Cl11Op.m11 hEq
  revert h11
  decide

section Sl21OddReflectionClusterBridge

open Matrix
open InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem plabic_matrix2Z_mul_noncomm :
    (edgeTwist (1 : ℤ)).asMatrix * (dualEdgeTwist (1 : ℤ)).asMatrix ≠
      (dualEdgeTwist (1 : ℤ)).asMatrix * (edgeTwist (1 : ℤ)).asMatrix := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [asMatrix, edgeTwist, dualEdgeTwist, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Pure `Cl11Op`/`Matrix` contract: `2 * kreinEta = diag(2, -2) = diagTwoMinusTwo`. -/
theorem sl21_diag_eq_two_kreinEta :
    (add (kreinEta (R := ℤ)) kreinEta).asMatrix = diagTwoMinusTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [add, kreinEta, asMatrix, diagTwoMinusTwo]

/-- Pure `Cl11Op`/`Matrix` contract: `kreinEta` acts as right-parity flip `(u, v) ↦ (u, -v)`. -/
theorem kreinEta_asMatrix_mulVec (u v : ℤ) :
    (kreinEta (R := ℤ)).asMatrix *ᵥ ![u, v] = ![u, -v] := by
  ext i
  fin_cases i <;> simp [asMatrix, kreinEta, Matrix.mulVec]

/-- Plabic–Krein cluster realization of `sl21TransitionT12 = (1 + E*) * η`. -/
def clusterT12 : Cl11Op R := mul (dualEdgeTransport 1) kreinEta

/-- Plabic–Krein cluster realization of `sl21TransitionT13 = E + E*`. -/
def clusterT13 : Cl11Op R := swapOp

/-- Plabic–Krein cluster realization of `sl21TransitionT23 = (1 + E) * (1 - E*)`. -/
def clusterT23 : Cl11Op R := mul (edgeTransport 1) (dualEdgeTransportInv 1)

/-- Plabic–Krein cluster realization of `sl21SignFlipS = η`. -/
def clusterSignFlipS : Cl11Op R := kreinEta

theorem clusterT12_asMatrix :
    (clusterT12 (R := ℤ)).asMatrix = sl21TransitionT12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clusterT12, dualEdgeTransport, dualEdgeTwist, kreinEta, one, add, mul,
      asMatrix, sl21TransitionT12]

theorem clusterT13_asMatrix :
    (clusterT13 (R := ℤ)).asMatrix = sl21TransitionT13 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clusterT13, swapOp, edgeTwist, dualEdgeTwist, add, asMatrix, sl21TransitionT13]

theorem clusterT23_asMatrix :
    (clusterT23 (R := ℤ)).asMatrix = sl21TransitionT23 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clusterT23, edgeTransport, dualEdgeTransportInv, edgeTwist, dualEdgeTwist,
      one, add, sub, mul, asMatrix, sl21TransitionT23]

theorem clusterSignFlipS_asMatrix :
    (clusterSignFlipS (R := ℤ)).asMatrix = sl21SignFlipS := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clusterSignFlipS, kreinEta, asMatrix, sl21SignFlipS]

theorem clusterT12_mutates_C1_to_C2 :
    ((clusterT12 (R := ℤ)).asMatrix)ᵀ * sl21OddGram 0 * (clusterT12 (R := ℤ)).asMatrix =
      sl21OddGram 1 := by
  rw [clusterT12_asMatrix, ← sl21TransitionT_0_1]
  exact (sl21OddGram_gl2z_equiv 0 1).1

theorem clusterT13_mutates_C1_to_C3 :
    ((clusterT13 (R := ℤ)).asMatrix)ᵀ * sl21OddGram 0 * (clusterT13 (R := ℤ)).asMatrix =
      sl21OddGram 2 := by
  rw [clusterT13_asMatrix, ← sl21TransitionT_0_2]
  exact (sl21OddGram_gl2z_equiv 0 2).1

theorem clusterT23_mutates_C2_to_C3 :
    ((clusterT23 (R := ℤ)).asMatrix)ᵀ * sl21OddGram 1 * (clusterT23 (R := ℤ)).asMatrix =
      sl21OddGram 2 := by
  rw [clusterT23_asMatrix, ← sl21TransitionT_1_2]
  exact (sl21OddGram_gl2z_equiv 1 2).1

theorem clusterSignFlipS_mutates_C2_to_negC2 :
    ((clusterSignFlipS (R := ℤ)).asMatrix)ᵀ * sl21OddGram 1 * (clusterSignFlipS (R := ℤ)).asMatrix =
      sl21OddGram 4 := by
  rw [clusterSignFlipS_asMatrix, ← sl21TransitionT_1_4]
  exact (sl21OddGram_gl2z_equiv 1 4).1

theorem clusterT12_mul_W1 :
    (clusterT12 (R := ℤ)).asMatrix * sl21CongruenceW 1 = sl21CongruenceW 0 := by
  rw [clusterT12_asMatrix]
  exact sl21TransitionT12_mul_W1

theorem clusterT13_mul_W2 :
    (clusterT13 (R := ℤ)).asMatrix * sl21CongruenceW 2 = sl21CongruenceW 0 := by
  rw [clusterT13_asMatrix]
  exact sl21TransitionT13_mul_W2

theorem clusterT23_mul_W2 :
    (clusterT23 (R := ℤ)).asMatrix * sl21CongruenceW 2 = sl21CongruenceW 1 := by
  rw [clusterT23_asMatrix]
  exact sl21TransitionT23_mul_W2

theorem clusterSignFlipS_mul_W4 :
    (clusterSignFlipS (R := ℤ)).asMatrix * sl21CongruenceW 4 = sl21CongruenceW 1 := by
  rw [clusterSignFlipS_asMatrix]
  exact sl21SignFlipS_mul_W4

theorem sl21OddGram_congruence_eq_two_kreinEta (a : Fin 6) :
    (sl21CongruenceW a)ᵀ * sl21OddGram a * sl21CongruenceW a =
      (add (kreinEta (R := ℤ)) kreinEta).asMatrix := by
  rw [sl21_diag_eq_two_kreinEta]
  exact (sl21OddGram_congruence_diag a).1

theorem clusterMutation_preserves_index2_diag (a b : Fin 6) :
    (sl21TransitionT a b * sl21CongruenceW b)ᵀ * sl21OddGram a *
        (sl21TransitionT a b * sl21CongruenceW b) =
      (add (kreinEta (R := ℤ)) kreinEta).asMatrix := by
  rw [sl21TransitionT_mul_congruenceW]
  exact sl21OddGram_congruence_eq_two_kreinEta a

end Sl21OddReflectionClusterBridge

end Cl11Op

end InfoGeometry.Holography.PlabicKrein
