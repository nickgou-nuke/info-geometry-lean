/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornAlternativeLaws

/-!
# Symmetric Jordan structure of the split-octonion carrier

The symmetric part of the native Zorn product is recorded separately from
the Malcev commutator.  The carrier remains the explicit non-associative
Zorn structure; no associative multiplication is installed.
-/

namespace InfoGeometry.Algebra.ZornVectorMatrix

variable {R : Type*} [Field R]

def jordanProduct (X Y : ZornVectorMatrix R) : ZornVectorMatrix R :=
  smul (2 : R)⁻¹ (add (mul X Y) (mul Y X))

theorem jordanProduct_comm [CharZero R] (X Y : ZornVectorMatrix R) :
    jordanProduct X Y = jordanProduct Y X := by
  unfold jordanProduct
  rw [add_comm]

theorem jordanProduct_one [CharZero R] (X : ZornVectorMatrix R) :
    jordanProduct one X = X := by
  unfold jordanProduct
  rw [mul_one, one_mul]
  ext i <;> simp [smul, add] <;> ring

theorem jordan_identity [CharZero R] (X Y : ZornVectorMatrix R) :
    jordanProduct X (jordanProduct Y (jordanProduct X X)) =
      jordanProduct (jordanProduct X Y) (jordanProduct X X) := by
  let c : R := (2 : R)⁻¹
  have hcomm (A B : ZornVectorMatrix R) :
      zornJordan A B = zornJordan B A :=
    _root_.add_comm (A * B) (B * A)
  have hleft (r : R) (A B : ZornVectorMatrix R) :
      zornJordan (r • A) B = r • zornJordan A B := by
    simp only [zornJordan, _root_.smul_mul_assoc, _root_.mul_smul_comm,
      _root_.smul_add]
  have hright (r : R) (A B : ZornVectorMatrix R) :
      zornJordan A (r • B) = r • zornJordan A B := by
    simp only [zornJordan, _root_.smul_mul_assoc, _root_.mul_smul_comm,
      _root_.smul_add]
  have hbase :=
    (zorn_jordan_von_neumann_wigner_1934_identity_III_and_peirce
      X Y X (0 : ZornVec3 R) (0 : ZornVec3 R)).2.2.2.1
  have hraw :
      zornJordan X (zornJordan Y (zornJordan X X)) =
        zornJordan (zornJordan X Y) (zornJordan X X) := by
    calc
      zornJordan X (zornJordan Y (zornJordan X X)) =
          zornJordan (zornJordan (zornJordan X X) Y) X := by
        rw [hcomm Y (zornJordan X X), hcomm X (zornJordan (zornJordan X X) Y)]
      _ = zornJordan (zornJordan X X) (zornJordan Y X) := hbase
      _ = zornJordan (zornJordan X Y) (zornJordan X X) := by
        rw [hcomm Y X, hcomm (zornJordan X X) (zornJordan X Y)]
  change c • zornJordan X (c • zornJordan Y (c • zornJordan X X)) =
    c • zornJordan (c • zornJordan X Y) (c • zornJordan X X)
  simp only [hleft, hright]
  exact congrArg (fun Z : ZornVectorMatrix R => c • (c • (c • Z))) hraw

def gradingElement : ZornVectorMatrix R := diagonal 1 (-1)

theorem gradingElement_jordan_self [CharZero R] :
    jordanProduct (gradingElement (R := R)) gradingElement = one := by
  ext i <;> simp [jordanProduct, gradingElement, diagonal, one, mul,
    smul, add, ZornVec3.dot, ZornVec3.cross] <;> ring

theorem gradingElement_jordan_offDiagonal [CharZero R] (v w : ZornVec3 R) :
    jordanProduct (gradingElement (R := R)) (offDiagonal v w) =
      zero := by
  ext i <;> simp [jordanProduct, gradingElement, diagonal, offDiagonal,
    zero, mul, smul, add, ZornVec3.dot, ZornVec3.cross]

end InfoGeometry.Algebra.ZornVectorMatrix
