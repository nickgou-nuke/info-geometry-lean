/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornVectorMatrixExplicit
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
set_option autoImplicit false

/-!
# The split-octonionic Hopf quadratic map and the real (5,5) null cone

The off-diagonal entry uses the existing real Zorn multiplication, not the
coordinatewise multiplication on its product carrier. The determinant is a
native quadratic form, explicitly isometric to five positive and five negative
squares. The Hermitian Hopf map is quadratic in the pair of Zorn entries and
lands on the determinant null cone. Its trace-one slice gives
the normalized split Hopf quadric. No associative octonion gauge group or
Spin/Pin equivariance is asserted here.
-/

noncomputable section

namespace InfoGeometry.Canonical.SplitOctonionHopfNullCone

open _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit

/-- Coordinates of a Hermitian two-by-two matrix with real diagonal entries. -/
@[reducible] def HermitianCoordinates := ℝ × ℝ × ZornCoord

/-- An injective matrix encoding of the coordinates, using principal Zorn conjugation. -/
def hermitianMatrix (X : HermitianCoordinates) : Matrix (Fin 2) (Fin 2) ZornCoord :=
  !![scalarZorn X.1, X.2.2; zornConj X.2.2, scalarZorn X.2.1]

theorem hermitianMatrix_injective : Function.Injective hermitianMatrix := by
  intro X Y h
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ZornCoord => zornA (M 0 0)) h
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ZornCoord => zornA (M 1 1)) h
  have hz := congrArg (fun M : Matrix (Fin 2) (Fin 2) ZornCoord => M 0 1) h
  apply Prod.ext
  · simpa [hermitianMatrix, scalarZorn, zornMk, zornA] using ha
  apply Prod.ext
  · simpa [hermitianMatrix, scalarZorn, zornMk, zornA] using hb
  · simpa [hermitianMatrix] using hz

theorem hermitianMatrix_conjugateTranspose (X : HermitianCoordinates) :
    (fun i j => zornConj (hermitianMatrix X j i)) = hermitianMatrix X := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, scalarZorn, zornConj, zornMk, zornA, zornB, zornX, zornY]

/-- The determinant expression for Hermitian split-octonion coordinates. -/
def determinant (X : HermitianCoordinates) : ℝ :=
  X.1 * X.2.1 - zornNorm X.2.2

/-- The determinant as a native Mathlib quadratic form. -/
def determinantForm : QuadraticForm ℝ HermitianCoordinates :=
  QuadraticMap.ofPolar determinant
    (by
      intro r X
      simp [determinant, zornNorm, zornA, zornB, zornX, zornY, dot3]
      ring)
    (by
      intro X Y Z
      simp [QuadraticMap.polar, determinant, zornNorm, zornA, zornB, zornX, zornY, dot3]
      ring)
    (by
      intro r X Y
      simp [QuadraticMap.polar, determinant, zornNorm, zornA, zornB, zornX, zornY, dot3]
      ring)

@[simp] theorem determinantForm_apply (X : HermitianCoordinates) :
    determinantForm X = determinant X := rfl

/-- Five positive and five negative squares on the real ten-dimensional carrier. -/
def realSplit55 : QuadraticForm ℝ (Fin 10 → ℝ) :=
  let p := QuadraticMap.proj (R := ℝ) (A := ℝ)
  (p 0 0 + p 1 1 + p 2 2 + p 3 3 + p 4 4) -
    (p 5 5 + p 6 6 + p 7 7 + p 8 8 + p 9 9)

/-- Null coordinates to the diagonal signature-(5,5) convention. -/
def toDiagonal (X : HermitianCoordinates) : Fin 10 → ℝ :=
  ![(X.1 + X.2.1) / 2,
    (zornA X.2.2 - zornB X.2.2) / 2,
    (zornX X.2.2 0 + zornY X.2.2 0) / 2,
    (zornX X.2.2 1 + zornY X.2.2 1) / 2,
    (zornX X.2.2 2 + zornY X.2.2 2) / 2,
    (X.1 - X.2.1) / 2,
    (zornA X.2.2 + zornB X.2.2) / 2,
    (zornX X.2.2 0 - zornY X.2.2 0) / 2,
    (zornX X.2.2 1 - zornY X.2.2 1) / 2,
    (zornX X.2.2 2 - zornY X.2.2 2) / 2]

/-- Explicit inverse to the diagonal coordinate map. -/
def fromDiagonal (v : Fin 10 → ℝ) : HermitianCoordinates :=
  (v 0 + v 5, v 0 - v 5,
    zornMk (v 6 + v 1) (v 6 - v 1)
      ![v 2 + v 7, v 3 + v 8, v 4 + v 9]
      ![v 2 - v 7, v 3 - v 8, v 4 - v 9])

@[simp] theorem fromDiagonal_toDiagonal (X : HermitianCoordinates) :
    fromDiagonal (toDiagonal X) = X := by
  rcases X with ⟨α, β, a, b, x, y⟩
  apply Prod.ext
  · simp [fromDiagonal, toDiagonal]
    ring
  apply Prod.ext
  · simp [fromDiagonal, toDiagonal]
    ring
  apply Prod.ext
  · simp [fromDiagonal, toDiagonal, zornMk, zornA, zornB]
    ring
  apply Prod.ext
  · simp [fromDiagonal, toDiagonal, zornMk, zornA, zornB]
    ring
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [fromDiagonal, toDiagonal, zornMk, zornX, zornY] <;> ring

@[simp] theorem toDiagonal_fromDiagonal (v : Fin 10 → ℝ) :
    toDiagonal (fromDiagonal v) = v := by
  funext i
  fin_cases i <;>
    simp [fromDiagonal, toDiagonal, zornMk, zornA, zornB, zornX, zornY]

/-- The coordinate map is a real linear equivalence, not only a scalar readout. -/
def diagonalLinearEquiv : HermitianCoordinates ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun := toDiagonal
  invFun := fromDiagonal
  left_inv := fromDiagonal_toDiagonal
  right_inv := toDiagonal_fromDiagonal
  map_add' X Y := by
    funext i
    fin_cases i <;> simp [toDiagonal, zornA, zornB, zornX, zornY] <;> ring
  map_smul' r X := by
    funext i
    fin_cases i <;> simp [toDiagonal, zornA, zornB, zornX, zornY] <;> ring

theorem realSplit55_toDiagonal (X : HermitianCoordinates) :
    realSplit55 (toDiagonal X) = determinant X := by
  simp [realSplit55, toDiagonal, determinant, zornNorm, zornA, zornB,
    zornX, zornY, dot3, QuadraticMap.proj_apply]
  ring

/-- The Hermitian determinant is isometric to the real split-(5,5) form. -/
def determinantIsometry : determinantForm.IsometryEquiv realSplit55 where
  toLinearEquiv := diagonalLinearEquiv
  map_app' := realSplit55_toDiagonal

/-- The split-octonion Hopf quadratic map in Hermitian coordinates. -/
def hopfHermitian (x y : ZornCoord) : HermitianCoordinates :=
  (zornNorm x, zornNorm y, zornMul x (zornConj y))

/-- Norm composition makes every Hermitian Hopf image determinant-null. -/
theorem determinant_hopfHermitian (x y : ZornCoord) :
    determinant (hopfHermitian x y) = 0 := by
  simp [determinant, hopfHermitian, zornNorm_mul, zornNorm_conj]

theorem realSplit55_hopfHermitian (x y : ZornCoord) :
    realSplit55 (diagonalLinearEquiv (hopfHermitian x y)) = 0 := by
  change realSplit55 (toDiagonal (hopfHermitian x y)) = 0
  rw [realSplit55_toDiagonal, determinant_hopfHermitian]

/-- The exact identity before taking the trace-one slice. -/
theorem hopf_norm_identity (x y : ZornCoord) :
    (zornNorm x - zornNorm y) ^ 2 +
      zornNorm ((2 : ℝ) • zornMul x (zornConj y)) =
        (zornNorm x + zornNorm y) ^ 2 := by
  rw [zornNorm_smul, zornNorm_mul, zornNorm_conj]
  ring

/-- Trace normalization yields the split Hopf target quadric. -/
theorem hopf_norm_eq_one (x y : ZornCoord)
    (h : zornNorm x + zornNorm y = 1) :
    (zornNorm x - zornNorm y) ^ 2 +
      zornNorm ((2 : ℝ) • zornMul x (zornConj y)) = 1 := by
  rw [hopf_norm_identity, h, one_pow]

/-- The normalized source, with the ordinary real Zorn coordinates. -/
@[reducible] def Total := {v : ZornCoord × ZornCoord // zornNorm v.1 + zornNorm v.2 = 1}

/-- The split Hopf target quadric, before any topological bundle assertion. -/
@[reducible] def Base := {b : ℝ × ZornCoord // b.1 ^ 2 + zornNorm b.2 = 1}

/-- The norm composition identity defines a map on the full normalized loci. -/
def normalizedHopf (v : Total) : Base :=
  ⟨(zornNorm v.val.1 - zornNorm v.val.2,
      (2 : ℝ) • zornMul v.val.1 (zornConj v.val.2)),
    hopf_norm_eq_one v.val.1 v.val.2 v.property⟩

/-- Trace normalization excludes the zero vector on the Hermitian null cone. -/
theorem hopfHermitian_ne_zero (x y : ZornCoord)
    (h : zornNorm x + zornNorm y = 1) : hopfHermitian x y ≠ 0 := by
  intro hz
  have ht := congrArg (fun X : HermitianCoordinates => X.1 + X.2.1) hz
  have ht' : zornNorm x + zornNorm y = 0 := by simpa [hopfHermitian] using ht
  have : (1 : ℝ) = 0 := h.symm.trans ht'
  exact one_ne_zero this

/-- Exchange of the two diagonal entries together with principal conjugation. -/
def exchange (X : HermitianCoordinates) : HermitianCoordinates :=
  (X.2.1, X.1, zornConj X.2.2)

theorem exchange_involutive : Function.Involutive exchange := by
  intro X
  simp [exchange]

theorem determinant_exchange (X : HermitianCoordinates) :
    determinant (exchange X) = determinant X := by
  simp [determinant, exchange, zornNorm_conj, mul_comm]

/-- Swapping the two Zorn entries gives the concrete Hermitian exchange. -/
theorem hopfHermitian_swap (x y : ZornCoord) :
    hopfHermitian y x = exchange (hopfHermitian x y) := by
  simp [hopfHermitian, exchange, zornConj_mul]

end InfoGeometry.Canonical.SplitOctonionHopfNullCone
