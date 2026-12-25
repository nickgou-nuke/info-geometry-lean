/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Algebra.CompactOctonion
import InfoGeometry.Algebra.NoFaithfulAssociativeModel
import InfoGeometry.Algebra.OctonionMatrixObstruction
import InfoGeometry.Algebra.SplitOctonionSO44TrialityBridge
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.OperatorAlgebra.SplitOctonionMultiplicationOperatorAlgebra

/-!
# Composition Subalgebras inside `M₄(ℝ)`, Octonion Non-Associativity Obstruction, and `Cl(4,4)` Spinors

1. **Realizations inside `Matrix (Fin 4) (Fin 4) ℝ`**:
   - Explicit injective `ℝ`-algebra homomorphisms (`→ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`) for `ℝ`, `ℂ`,
     `SplitComplex` (`ℂ'`), `Quaternion ℝ` (`ℍ`), `SplitQuaternion` (`ℍ' ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`),
     and `Matrix (Fin 2) (Fin 2) ℂ` (`M₂(ℂ)`), with verified dimension-preserving `finrank` of
     ranges (`1, 2, 2, 4, 4, 8`), norm forms, conjugation antiautomorphisms, and T16
     non-commutativity witnesses for `ℍ`, `ℍ'`, `M₂(ℝ)`, and `M₂(ℂ)`.
2. **Non-Associativity Firewall for `𝕆` (`CompactOctonion ℝ`) and `𝕆'` (`ZornMatrix ℝ`, `CanonicalZorn`)**:
   - Bridges `NoFaithfulAssociativeModel` and `OctonionMatrixObstruction` directly to `Cl55` and
     `Matrix (Fin 32) (Fin 32) ℝ` (and any `Matrix n n ℝ`): neither `𝕆` nor `𝕆'` embeds
     faithfully and multiplicatively into `Cl55` or any matrix algebra.
3. **Associative Left/Right Multiplication Operators and `Cl(0,7)`/`Cl(7,0)`/`Spin(8)`/`Cl(4,3)`/`Cl(3,4)`/`Spin(4,4)`**:
   - Constructs `L_x, R_x` on `CompactOctonion ℝ` generating `ClPQ 0 7` on `𝕆` and `ClPQ 7 0` /
     `ClPQ 8 0` / `ClPQ 0 8` on `𝕆 × 𝕆` with Moufang `Spin(8)` triality.
   - Bridges `SplitOctonionMultiplicationOperatorAlgebra` and `SplitOctonionSO44TrialityBridge`
     for `L_X, R_X` on `CanonicalZorn`, generating `ClPQ 4 3` on `CanonicalZorn` and `ClPQ 3 4` /
     `ClPQ 4 4` on `CanonicalZorn × CanonicalZorn`.
4. **8D Real Majorana–Weyl Spinor Action of Imaginary `𝕆'` inside `Cl(4,4) ⊂ Cl(5,5)`**:
   - Embeds `ClPQ 4 4 →ₐ[ℝ] Cl55` injectively, lifts `Imaginary` (`Im 𝕆'`) into
     `CliffordAlgebra.even (realQuad 4 4)` (`Cl⁰(4,4) ⊂ Cl(4,4) ⊂ Cl(5,5)`), and proves that on
     the 16D Majorana space `CanonicalZorn × CanonicalZorn` it splits into `-L_X` on `S_+` and
     `+L_X` on the 8D real Majorana–Weyl semi-spinor space `S_-`.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Algebra.CompositionSubalgebrasAndOctonionSpinors

open scoped Matrix
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Algebra.CompactOctonion
open InfoGeometry.Algebra.SplitOctonionSO44TrialityBridge
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Canonical
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Lie.SplitOctonionNonmultiplicativity
open InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal
open InfoGeometry.OperatorAlgebra.SplitOctonionLoxodromic
open InfoGeometry.OperatorAlgebra.SplitOctonionLeftMultiplicationBridge
open InfoGeometry.OperatorAlgebra.SplitOctonionMultiplicationOperatorAlgebra

/-! ## Section 1: `ℝ`, `ℂ`, `ℂ'`, `ℍ`, `ℍ' ≃ M₂(ℝ)`, and `M₂(ℂ)` inside `M₄(ℝ)` -/

/-- Split complex numbers `ℂ' = ℝ[j] / (j² - 1)`. -/
@[ext]
structure SplitComplex where
  re : ℝ
  im : ℝ
  deriving DecidableEq, Inhabited

namespace SplitComplex

def canonical : SplitComplex := ⟨1, 2⟩

def zero : SplitComplex := ⟨0, 0⟩
def one : SplitComplex := ⟨1, 0⟩
def add (x y : SplitComplex) : SplitComplex := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : SplitComplex) : SplitComplex := ⟨-x.re, -x.im⟩
def sub (x y : SplitComplex) : SplitComplex := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : SplitComplex) : SplitComplex :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re⟩
def smul (r : ℝ) (x : SplitComplex) : SplitComplex := ⟨r * x.re, r * x.im⟩
def conj (x : SplitComplex) : SplitComplex := ⟨x.re, -x.im⟩
def normSq (x : SplitComplex) : ℝ := x.re * x.re - x.im * x.im

instance : Zero SplitComplex := ⟨zero⟩
instance : One SplitComplex := ⟨one⟩
instance : Add SplitComplex := ⟨add⟩
instance : Neg SplitComplex := ⟨neg⟩
instance : Sub SplitComplex := ⟨sub⟩
instance : Mul SplitComplex := ⟨mul⟩
instance : SMul ℝ SplitComplex := ⟨smul⟩
instance : Star SplitComplex := ⟨conj⟩

private theorem add_assoc_aux (x y z : SplitComplex) :
    add (add x y) z = add x (add y z) := by
  ext <;> simp [add] <;> ring

private theorem zero_add_aux (x : SplitComplex) : add zero x = x := by
  ext <;> simp [add, zero]

private theorem add_zero_aux (x : SplitComplex) : add x zero = x := by
  ext <;> simp [add, zero]

private theorem neg_add_cancel_aux (x : SplitComplex) : add (neg x) x = zero := by
  ext <;> simp [add, neg, zero]

private theorem add_comm_aux (x y : SplitComplex) : add x y = add y x := by
  ext <;> simp [add] <;> ring

private theorem left_distrib_aux (x y z : SplitComplex) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp [mul, add] <;> ring

private theorem right_distrib_aux (x y z : SplitComplex) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> simp [mul, add] <;> ring

private theorem zero_mul_aux (x : SplitComplex) : mul zero x = zero := by
  ext <;> simp [mul, zero]

private theorem mul_zero_aux (x : SplitComplex) : mul x zero = zero := by
  ext <;> simp [mul, zero]

private theorem mul_assoc_aux (x y z : SplitComplex) :
    mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp [mul] <;> ring

private theorem one_mul_aux (x : SplitComplex) : mul one x = x := by
  ext <;> simp [mul, one]

private theorem mul_one_aux (x : SplitComplex) : mul x one = x := by
  ext <;> simp [mul, one]

private theorem mul_comm_aux (x y : SplitComplex) : mul x y = mul y x := by
  ext <;> simp [mul] <;> ring

private theorem smul_eq_mul_aux (r : ℝ) (x : SplitComplex) :
    smul r x = mul ⟨r, 0⟩ x := by
  ext <;> simp [smul, mul]

instance : CommRing SplitComplex where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := add_assoc_aux
  zero_add := zero_add_aux
  add_zero := add_zero_aux
  neg_add_cancel := neg_add_cancel_aux
  add_comm := add_comm_aux
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  mul_comm := mul_comm_aux

@[simp] theorem zero_def : (0 : SplitComplex) = zero := rfl
@[simp] theorem one_def : (1 : SplitComplex) = one := rfl
@[simp] theorem add_def (x y : SplitComplex) : x + y = add x y := rfl
@[simp] theorem mul_def (x y : SplitComplex) : x * y = mul x y := rfl
@[simp] theorem smul_def (r : ℝ) (x : SplitComplex) : r • x = smul r x := rfl
@[simp] theorem star_def (x : SplitComplex) : star x = conj x := rfl

instance : Algebra ℝ SplitComplex where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp [mul]
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp [add] }
  commutes' _ _ := mul_comm _ _
  smul_def' := smul_eq_mul_aux

instance : StarRing SplitComplex where
  star := conj
  star_involutive x := by ext <;> simp [conj]
  star_mul x y := by ext <;> simp [conj, mul] <;> ring
  star_add x y := by ext <;> simp [conj, add]; ring

@[simp] theorem algebraMap_apply (r : ℝ) : algebraMap ℝ SplitComplex r = ⟨r, 0⟩ := rfl

theorem mul_star_self (x : SplitComplex) :
    x * star x = algebraMap ℝ SplitComplex x.normSq := by
  ext <;> simp [mul, conj, normSq] <;> ring

/-- Isomorphism `SplitComplex ≃ₐ[ℝ] ℝ × ℝ`. -/
def equivProd : SplitComplex ≃ₐ[ℝ] ℝ × ℝ where
  toFun z := (z.re + z.im, z.re - z.im)
  invFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩
  left_inv z := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp [mul] <;> ring
  map_add' x y := by ext <;> simp [add] <;> ring
  commutes' r := by ext <;> simp [Algebra.algebraMap_eq_smul_one, smul, one]

theorem finrank_eq_two : Module.finrank ℝ SplitComplex = 2 := by
  rw [equivProd.toLinearEquiv.finrank_eq]
  simp

end SplitComplex

/-- Split quaternions `ℍ'`, isomorphic to `Matrix (Fin 2) (Fin 2) ℝ`. -/
@[ext]
structure SplitQuaternion where
  e0 : ℝ
  e1 : ℝ
  e2 : ℝ
  e3 : ℝ
  deriving DecidableEq, Inhabited

namespace SplitQuaternion

def canonical : SplitQuaternion := ⟨1, 0, 1, 0⟩

def zero : SplitQuaternion := ⟨0, 0, 0, 0⟩
def one : SplitQuaternion := ⟨1, 0, 0, 0⟩
def unitI : SplitQuaternion := ⟨0, 1, 0, 0⟩
def unitJ : SplitQuaternion := ⟨0, 0, 1, 0⟩
def unitK : SplitQuaternion := ⟨0, 0, 0, 1⟩

def add (x y : SplitQuaternion) : SplitQuaternion :=
  ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3⟩

def neg (x : SplitQuaternion) : SplitQuaternion :=
  ⟨-x.e0, -x.e1, -x.e2, -x.e3⟩

def sub (x y : SplitQuaternion) : SplitQuaternion :=
  ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.e3 - y.e3⟩

def mul (x y : SplitQuaternion) : SplitQuaternion where
  e0 := x.e0 * y.e0 - x.e1 * y.e1 + x.e2 * y.e2 + x.e3 * y.e3
  e1 := x.e0 * y.e1 + x.e1 * y.e0 - x.e2 * y.e3 + x.e3 * y.e2
  e2 := x.e0 * y.e2 + x.e2 * y.e0 + x.e3 * y.e1 - x.e1 * y.e3
  e3 := x.e0 * y.e3 + x.e3 * y.e0 + x.e1 * y.e2 - x.e2 * y.e1

def smul (r : ℝ) (x : SplitQuaternion) : SplitQuaternion :=
  ⟨r * x.e0, r * x.e1, r * x.e2, r * x.e3⟩

def conj (x : SplitQuaternion) : SplitQuaternion :=
  ⟨x.e0, -x.e1, -x.e2, -x.e3⟩

def normSq (x : SplitQuaternion) : ℝ :=
  x.e0 * x.e0 + x.e1 * x.e1 - x.e2 * x.e2 - x.e3 * x.e3

instance : Zero SplitQuaternion := ⟨zero⟩
instance : One SplitQuaternion := ⟨one⟩
instance : Add SplitQuaternion := ⟨add⟩
instance : Neg SplitQuaternion := ⟨neg⟩
instance : Sub SplitQuaternion := ⟨sub⟩
instance : Mul SplitQuaternion := ⟨mul⟩
instance : SMul ℝ SplitQuaternion := ⟨smul⟩
instance : Star SplitQuaternion := ⟨conj⟩

private theorem add_assoc_aux (x y z : SplitQuaternion) :
    add (add x y) z = add x (add y z) := by
  ext <;> simp [add] <;> ring

private theorem zero_add_aux (x : SplitQuaternion) : add zero x = x := by
  ext <;> simp [add, zero]

private theorem add_zero_aux (x : SplitQuaternion) : add x zero = x := by
  ext <;> simp [add, zero]

private theorem neg_add_cancel_aux (x : SplitQuaternion) : add (neg x) x = zero := by
  ext <;> simp [add, neg, zero]

private theorem add_comm_aux (x y : SplitQuaternion) : add x y = add y x := by
  ext <;> simp [add] <;> ring

private theorem left_distrib_aux (x y z : SplitQuaternion) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp [mul, add] <;> ring

private theorem right_distrib_aux (x y z : SplitQuaternion) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> simp [mul, add] <;> ring

private theorem zero_mul_aux (x : SplitQuaternion) : mul zero x = zero := by
  ext <;> simp [mul, zero]

private theorem mul_zero_aux (x : SplitQuaternion) : mul x zero = zero := by
  ext <;> simp [mul, zero]

private theorem mul_assoc_aux (x y z : SplitQuaternion) :
    mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp [mul] <;> ring

private theorem one_mul_aux (x : SplitQuaternion) : mul one x = x := by
  ext <;> simp [mul, one]

private theorem mul_one_aux (x : SplitQuaternion) : mul x one = x := by
  ext <;> simp [mul, one]

private theorem algebraMap_commutes_aux (r : ℝ) (x : SplitQuaternion) :
    mul ⟨r, 0, 0, 0⟩ x = mul x ⟨r, 0, 0, 0⟩ := by
  ext <;> simp [mul] <;> ring

private theorem smul_eq_mul_aux (r : ℝ) (x : SplitQuaternion) :
    smul r x = mul ⟨r, 0, 0, 0⟩ x := by
  ext <;> simp [smul, mul]

instance : Ring SplitQuaternion where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := add_assoc_aux
  zero_add := zero_add_aux
  add_zero := add_zero_aux
  neg_add_cancel := neg_add_cancel_aux
  add_comm := add_comm_aux
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux

@[simp] theorem zero_def : (0 : SplitQuaternion) = zero := rfl
@[simp] theorem one_def : (1 : SplitQuaternion) = one := rfl
@[simp] theorem add_def (x y : SplitQuaternion) : x + y = add x y := rfl
@[simp] theorem mul_def (x y : SplitQuaternion) : x * y = mul x y := rfl
@[simp] theorem smul_def (r : ℝ) (x : SplitQuaternion) : r • x = smul r x := rfl
@[simp] theorem star_def (x : SplitQuaternion) : star x = conj x := rfl

instance : Algebra ℝ SplitQuaternion where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp [mul]
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp [add] }
  commutes' := algebraMap_commutes_aux
  smul_def' := smul_eq_mul_aux

instance : StarRing SplitQuaternion where
  star := conj
  star_involutive x := by ext <;> simp [conj]
  star_mul x y := by ext <;> simp [conj, mul] <;> ring
  star_add x y := by ext <;> simp [conj, add] <;> ring

@[simp] theorem algebraMap_apply (r : ℝ) : algebraMap ℝ SplitQuaternion r = ⟨r, 0, 0, 0⟩ := rfl

theorem mul_star_self (x : SplitQuaternion) :
    x * star x = algebraMap ℝ SplitQuaternion x.normSq := by
  ext <;> simp [mul, conj, normSq] <;> ring

theorem noncomm_witness : unitI * unitJ ≠ unitJ * unitI := by
  intro h
  have h3 := congrArg SplitQuaternion.e3 h
  simp [unitI, unitJ, mul] at h3
  norm_num at h3

/-- Explicit `ℝ`-algebra isomorphism `SplitQuaternion ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`. -/
def equivMat2 : SplitQuaternion ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun q := !![q.e0 + q.e2, -q.e1 + q.e3; q.e1 + q.e3, q.e0 - q.e2]
  invFun M :=
    ⟨(M 0 0 + M 1 1) / 2, (M 1 0 - M 0 1) / 2, (M 0 0 - M 1 1) / 2, (M 1 0 + M 0 1) / 2⟩
  left_inv q := by ext <;> (dsimp; ring)
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul] <;> ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one, smul, one]

theorem det_equivMat2 (q : SplitQuaternion) :
    Matrix.det (equivMat2 q) = q.normSq := by
  simp [equivMat2, Matrix.det_fin_two, normSq]
  ring

theorem finrank_eq_four : Module.finrank ℝ SplitQuaternion = 4 := by
  rw [equivMat2.toLinearEquiv.finrank_eq, Module.finrank_matrix]
  simp

end SplitQuaternion

/-- Real `2 × 2` matrix representation of `ℂ`. -/
def cToMat2 : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Block-diagonal embedding `Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedMat2R : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun A := !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0; 0, 0, A 0 0, A 0 1; 0, 0, A 1 0, A 1 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem embedMat2R_injective : Function.Injective embedMat2R := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 0) h
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 1) h

theorem embedMat2R_finrank : Module.finrank ℝ embedMat2R.range = 4 := by
  let e : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] embedMat2R.range :=
    LinearEquiv.ofInjective embedMat2R.toLinearMap embedMat2R_injective
  rw [← e.finrank_eq, Module.finrank_matrix]
  simp

/-- 1. Injective embedding `ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedR : ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  Algebra.ofId ℝ (Matrix (Fin 4) (Fin 4) ℝ)

theorem embedR_injective : Function.Injective embedR :=
  RingHom.injective embedR.toRingHom

theorem embedR_finrank : Module.finrank ℝ embedR.range = 1 := by
  let e : ℝ ≃ₗ[ℝ] embedR.range :=
    LinearEquiv.ofInjective embedR.toLinearMap embedR_injective
  rw [← e.finrank_eq]
  simp

/-- 2. Injective embedding `ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedC : ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  embedMat2R.comp cToMat2

theorem embedC_injective : Function.Injective embedC := by
  intro z w h
  have h1 := embedMat2R_injective h
  have hre := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h1
  have him := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h1
  exact Complex.ext hre him

theorem embedC_finrank : Module.finrank ℝ embedC.range = 2 := by
  let eC : ℂ ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun z => by apply Complex.ext <;> rfl
      right_inv := fun p => by ext <;> rfl
      map_add' := fun z w => rfl
      map_smul' := fun r z => by simp }
  let e : ℂ ≃ₗ[ℝ] embedC.range :=
    LinearEquiv.ofInjective embedC.toLinearMap embedC_injective
  rw [← e.finrank_eq, eC.finrank_eq]
  simp

theorem embedC_star (z : ℂ) : embedC (star z) = (embedC z)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedC, embedMat2R, cToMat2]

theorem embedC_normSq (z : ℂ) :
    embedC z * embedC (star z) = (Complex.normSq z) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hmul : z * star z = algebraMap ℝ ℂ (Complex.normSq z) := by
    apply Complex.ext; simp [Complex.normSq_apply]; ring
    simp; ring
  rw [← map_mul, hmul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- 3. Injective embedding `SplitComplex →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedSplitC : SplitComplex →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun z := !![z.re, z.im, 0, 0; z.im, z.re, 0, 0; 0, 0, z.re, z.im; 0, 0, z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [SplitComplex.one]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, SplitComplex.mul] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [SplitComplex.zero]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [SplitComplex.add]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, SplitComplex.smul, SplitComplex.one]

theorem embedSplitC_injective : Function.Injective embedSplitC := by
  intro x y h
  have hre := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  have him := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  exact SplitComplex.ext hre him

theorem embedSplitC_finrank : Module.finrank ℝ embedSplitC.range = 2 := by
  let e : SplitComplex ≃ₗ[ℝ] embedSplitC.range :=
    LinearEquiv.ofInjective embedSplitC.toLinearMap embedSplitC_injective
  rw [← e.finrank_eq, SplitComplex.finrank_eq_two]

/-- Conjugation involution on `Matrix (Fin 4) (Fin 4) ℝ` for `SplitComplex`: `diag(1,-1,1,-1)`. -/
def splitCSign4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, -1]

theorem embedSplitC_star (z : SplitComplex) :
    embedSplitC (star z) = splitCSign4 * embedSplitC z * splitCSign4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedSplitC, splitCSign4, Matrix.mul_apply, Fin.sum_univ_four, SplitComplex.conj]

theorem embedSplitC_normSq (z : SplitComplex) :
    embedSplitC z * embedSplitC (star z) = z.normSq • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← map_mul, SplitComplex.mul_star_self, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- 4. Injective embedding `Quaternion ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedH : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun q :=
    !![ q.re, -q.imI, -q.imJ, -q.imK;
        q.imI,  q.re, -q.imK,  q.imJ;
        q.imJ,  q.imK,  q.re, -q.imI;
        q.imK, -q.imJ,  q.imI,  q.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem embedH_injective : Function.Injective embedH := by
  intro p q h
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 0) h
  have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 0) h
  have h3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 0) h
  exact QuaternionAlgebra.ext h0 h1 h2 h3

theorem embedH_finrank : Module.finrank ℝ embedH.range = 4 := by
  let eH : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun q => by ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r q => by ext i; fin_cases i <;> rfl }
  let e : Quaternion ℝ ≃ₗ[ℝ] embedH.range :=
    LinearEquiv.ofInjective embedH.toLinearMap embedH_injective
  rw [← e.finrank_eq, eH.finrank_eq]
  simp

theorem embedH_star (q : Quaternion ℝ) : embedH (star q) = (embedH q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedH]

theorem embedH_normSq (q : Quaternion ℝ) :
    embedH q * embedH (star q) = q.normSq • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hmul : q * star q = algebraMap ℝ (Quaternion ℝ) q.normSq := by
    ext <;> simp [Quaternion.normSq] <;> ring
  rw [← map_mul, hmul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- 5. Injective embedding `SplitQuaternion →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ` factoring through
`SplitQuaternion ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`. -/
def embedSplitH : SplitQuaternion →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  embedMat2R.comp SplitQuaternion.equivMat2.toAlgHom

theorem embedSplitH_injective : Function.Injective embedSplitH :=
  embedMat2R_injective.comp SplitQuaternion.equivMat2.injective

theorem embedSplitH_finrank : Module.finrank ℝ embedSplitH.range = 4 := by
  let e : SplitQuaternion ≃ₗ[ℝ] embedSplitH.range :=
    LinearEquiv.ofInjective embedSplitH.toLinearMap embedSplitH_injective
  rw [← e.finrank_eq, SplitQuaternion.finrank_eq_four]

/-- Symplectic `4 × 4` conjugation form `J₂ ⊕ J₂` implementing `SplitQuaternion` conjugation on
`Matrix (Fin 4) (Fin 4) ℝ`. -/
def splitHSymp4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

theorem embedSplitH_star (q : SplitQuaternion) :
    embedSplitH (star q) = splitHSymp4 * (embedSplitH q)ᵀ * (-splitHSymp4) := by
  have hT : (embedSplitH q)ᵀ =
      !![q.e0 + q.e2, q.e1 + q.e3, 0, 0;
         -q.e1 + q.e3, q.e0 - q.e2, 0, 0;
         0, 0, q.e0 + q.e2, q.e1 + q.e3;
         0, 0, -q.e1 + q.e3, q.e0 - q.e2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedSplitH, embedMat2R, SplitQuaternion.equivMat2, splitHSymp4,
      SplitQuaternion.conj, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem embedSplitH_normSq (q : SplitQuaternion) :
    embedSplitH q * embedSplitH (star q) = q.normSq • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← map_mul, SplitQuaternion.mul_star_self, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- 6. Injective embedding `Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`. -/
def embedM2C : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun M :=
    !![(M 0 0).re, -(M 0 0).im, (M 0 1).re, -(M 0 1).im;
       (M 0 0).im,  (M 0 0).re, (M 0 1).im,  (M 0 1).re;
       (M 1 0).re, -(M 1 0).im, (M 1 1).re, -(M 1 1).im;
       (M 1 0).im,  (M 1 0).re, (M 1 1).im,  (M 1 1).re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one]

theorem embedM2C_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedM2C M =
      !![(M 0 0).re, -(M 0 0).im, (M 0 1).re, -(M 0 1).im;
         (M 0 0).im,  (M 0 0).re, (M 0 1).im,  (M 0 1).re;
         (M 1 0).re, -(M 1 0).im, (M 1 1).re, -(M 1 1).im;
         (M 1 0).im,  (M 1 0).re, (M 1 1).im,  (M 1 1).re] :=
  rfl

theorem embedM2C_injective : Function.Injective embedM2C := by
  intro A B h
  have h' := h
  rw [embedM2C_apply, embedM2C_apply] at h'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 0) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 2) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 0) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 0) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 2) h'
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 2) h'

theorem embedM2C_finrank : Module.finrank ℝ embedM2C.range = 8 := by
  let eM : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun M =>
        ![(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im,
          (M 1 0).re, (M 1 0).im, (M 1 1).re, (M 1 1).im]
      invFun := fun v =>
        !![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; ⟨v 4, v 5⟩, ⟨v 6, v 7⟩]
      left_inv := fun M => by
        ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
      right_inv := fun v => by
        ext i; fin_cases i <;> rfl
      map_add' := fun A B => by
        ext i; fin_cases i <;> simp
      map_smul' := fun r A => by
        ext i; fin_cases i <;> simp }
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] embedM2C.range :=
    LinearEquiv.ofInjective embedM2C.toLinearMap embedM2C_injective
  rw [← e.finrank_eq, eM.finrank_eq]
  simp

theorem embedM2C_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedM2C Mᴴ = (embedM2C M)ᵀ := by
  rw [embedM2C_apply, embedM2C_apply]
  ext i j
  fin_cases i <;> fin_cases j; all_goals simp

theorem embedM2C_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (embedM2C M) = Complex.normSq M.det := by
  rw [embedM2C_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_two,
    Complex.normSq_apply, Fin.succAbove]
  ring

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_exists_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_exists_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-- T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4R_exists_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨embedH ⟨0, 1, 0, 0⟩, embedH ⟨0, 0, 1, 0⟩, by
    intro h
    rw [← map_mul, ← map_mul] at h
    have hq := embedH_injective h
    have hk := congrArg QuaternionAlgebra.imK hq
    simp at hk
    norm_num at hk⟩

/-- T16 non-commutativity witnesses across `ℍ`, `ℍ'`, `M₂(ℝ)`, `M₂(ℂ)`, and `M₄(ℝ)`. -/
theorem composition_subalgebras_noncomm_witnesses :
    (∃ A B : Quaternion ℝ, A * B ≠ B * A) ∧
    (∃ A B : SplitQuaternion, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) := by
  refine ⟨?_, ?_, mat2R_exists_noncomm, mat2C_exists_noncomm, mat4R_exists_noncomm⟩
  · refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp at hk
    norm_num at hk
  · exact ⟨SplitQuaternion.unitI, SplitQuaternion.unitJ, SplitQuaternion.noncomm_witness⟩

/-! ## Section 2: Non-Associativity Firewall for `𝕆` and `𝕆'` into `Cl55` and `M₃₂(ℝ)` -/

/-- Explicit non-associativity witness for compact octonions `𝕆 = CompactOctonion ℝ`:
`(e₁ * e₂) * e₃ = -e₆ ≠ +e₆ = e₁ * (e₂ * e₃)`. -/
theorem compactOctonion_nonassoc_witness :
    CompactOctonion.mul
        (CompactOctonion.mul (CompactOctonion.basisVec 1) (CompactOctonion.basisVec 2))
        (CompactOctonion.basisVec 3) ≠
      CompactOctonion.mul
        (CompactOctonion.basisVec 1)
        (CompactOctonion.mul (CompactOctonion.basisVec 2) (CompactOctonion.basisVec 3)) := by
  intro h
  have h6 := congrArg CompactOctonion.e6 h
  simp [CompactOctonion.mul, CompactOctonion.basisVec] at h6
  norm_num at h6

/-- Neither `𝕆` (`CompactOctonion ℝ`) embeds faithfully and multiplicatively into any semigroup,
hence into `Cl55` or any matrix algebra `Matrix n n ℝ`. -/
theorem no_faithful_mul_rep_compactOctonion_to_semigroup
    {A : Type*} [Semigroup A] :
    ¬ ∃ f : CompactOctonion ℝ → A,
        (∀ x y : CompactOctonion ℝ, f (CompactOctonion.mul x y) = f x * f y) ∧
        Function.Injective f := by
  let _ : Mul (CompactOctonion ℝ) := ⟨CompactOctonion.mul⟩
  exact InfoGeometry.Algebra.no_faithful_mul_rep_to_associative_of_nonassoc
    ⟨CompactOctonion.basisVec 1, CompactOctonion.basisVec 2, CompactOctonion.basisVec 3,
      compactOctonion_nonassoc_witness⟩

theorem no_faithful_mul_rep_compactOctonion_to_cl55 :
    ¬ ∃ f : CompactOctonion ℝ → Cl55,
        (∀ x y : CompactOctonion ℝ, f (CompactOctonion.mul x y) = f x * f y) ∧
        Function.Injective f :=
  no_faithful_mul_rep_compactOctonion_to_semigroup

theorem no_faithful_mul_rep_compactOctonion_to_mat32 :
    ¬ ∃ f : CompactOctonion ℝ → Matrix (Fin 32) (Fin 32) ℝ,
        (∀ x y : CompactOctonion ℝ, f (CompactOctonion.mul x y) = f x * f y) ∧
        Function.Injective f :=
  no_faithful_mul_rep_compactOctonion_to_semigroup

/-- Bridge `OctonionMatrixObstruction` & `NoFaithfulAssociativeModel`:
split octonions `ZornMatrix ℝ` do not embed faithfully and multiplicatively into `Cl55` or `M₃₂(ℝ)`. -/
theorem no_faithful_mul_rep_zornMatrix_to_cl55 :
    ¬ ∃ f : InfoGeometry.Algebra.ZornMatrix ℝ → Cl55,
        (∀ x y : InfoGeometry.Algebra.ZornMatrix ℝ, f (x * y) = f x * f y) ∧
        Function.Injective f :=
  InfoGeometry.Algebra.no_faithful_mul_rep_to_associative_of_nonassoc
    ⟨InfoGeometry.Algebra.ZornMatrix.U 0, InfoGeometry.Algebra.ZornMatrix.U 1,
      InfoGeometry.Algebra.ZornMatrix.U 2, InfoGeometry.Algebra.ZornMatrix.nonassociative_witness⟩

theorem no_faithful_mul_rep_zornMatrix_to_mat32 :
    ¬ ∃ f : InfoGeometry.Algebra.ZornMatrix ℝ → Matrix (Fin 32) (Fin 32) ℝ,
        (∀ x y : InfoGeometry.Algebra.ZornMatrix ℝ, f (x * y) = f x * f y) ∧
        Function.Injective f := by
  intro ⟨f, hmul, hinj⟩
  exact InfoGeometry.Algebra.no_injective_matrix_representation_of_zornMatrix ⟨f, hinj, hmul⟩

/-- Split octonions on `CanonicalZorn` do not embed faithfully and multiplicatively into `Cl55`
or any matrix algebra `Matrix n n ℝ`. -/
theorem no_faithful_mul_rep_canonicalZorn_to_semigroup
    {A : Type*} [Semigroup A] :
    ¬ ∃ f : CanonicalZorn → A,
        (∀ x y : CanonicalZorn, f (x * y) = f x * f y) ∧
        Function.Injective f :=
  InfoGeometry.Algebra.no_faithful_mul_rep_to_associative_of_nonassoc
    ⟨ex_X.1, ex_Y.1, ex_Z.1, sub_ne_zero.mp ex_associator_ne_zero⟩

theorem no_faithful_mul_rep_canonicalZorn_to_cl55 :
    ¬ ∃ f : CanonicalZorn → Cl55,
        (∀ x y : CanonicalZorn, f (x * y) = f x * f y) ∧
        Function.Injective f :=
  no_faithful_mul_rep_canonicalZorn_to_semigroup

theorem no_faithful_mul_rep_canonicalZorn_to_mat32 :
    ¬ ∃ f : CanonicalZorn → Matrix (Fin 32) (Fin 32) ℝ,
        (∀ x y : CanonicalZorn, f (x * y) = f x * f y) ∧
        Function.Injective f :=
  no_faithful_mul_rep_canonicalZorn_to_semigroup

/-- T16 non-commutativity witness for `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32R_exists_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 32) (Fin 32) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-- T16 non-commutativity witnesses for `Cl55` and `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem cl55_and_mat32_noncomm_witnesses :
    (∃ A B : Cl55, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A) := by
  refine ⟨⟨ι55 (e_pos 0), ι55 (f_neg 0), ?_⟩, mat32R_exists_noncomm⟩
  intro h
  have ha := orthogonal_anticomm 0 0
  rw [h, ← two_smul ℝ] at ha
  have h1 : ι55 (f_neg 0) * ι55 (e_pos 0) = 0 :=
    (smul_eq_zero.mp ha).resolve_left two_ne_zero
  have hsq := congrArg (fun x => ι55 (f_neg 0) * x * ι55 (e_pos 0)) h1
  rw [show ι55 (f_neg 0) * (ι55 (f_neg 0) * ι55 (e_pos 0)) * ι55 (e_pos 0) =
      (ι55 (f_neg 0) * ι55 (f_neg 0)) * (ι55 (e_pos 0) * ι55 (e_pos 0)) by noncomm_ring,
    f_neg_mul_self, e_pos_mul_self] at hsq
  simp at hsq

/-! ## Section 3: Associative `L_x, R_x` Operators for `𝕆` (`Cl(0,7)` / `Cl(7,0)` / `Spin(8)`)
and `𝕆'` (`Cl(4,3)` / `Cl(3,4)` / `Spin(4,4)`) -/

/-- Left multiplication endomorphism `L_x : y ↦ x * y` on `CompactOctonion ℝ`. -/
def compactLeftMul (x : CompactOctonion ℝ) : Module.End ℝ (CompactOctonion ℝ) where
  toFun y := CompactOctonion.mul x y
  map_add' y z := CompactOctonion.mul_add x y z
  map_smul' r y := CompactOctonion.mul_smul r x y

/-- Right multiplication endomorphism `R_x : y ↦ y * x` on `CompactOctonion ℝ`. -/
def compactRightMul (x : CompactOctonion ℝ) : Module.End ℝ (CompactOctonion ℝ) where
  toFun y := CompactOctonion.mul y x
  map_add' y z := CompactOctonion.add_mul y z x
  map_smul' r y := CompactOctonion.smul_mul r y x

/-- Pure imaginary compact octonions `Im(𝕆)` (`x.e0 = 0`) as a `Submodule ℝ (CompactOctonion ℝ)`. -/
def imCompactSubmodule : Submodule ℝ (CompactOctonion ℝ) where
  carrier := { x : CompactOctonion ℝ | x.e0 = 0 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x.e0 + y.e0 = 0
    rw [hx, hy, add_zero]
  smul_mem' r {x} hx := by
    change r * x.e0 = 0
    rw [hx, MulZeroClass.mul_zero]

/-- Pure imaginary compact octonions `Im(𝕆)` (`x.e0 = 0`). -/
abbrev ImCompactOctonion := imCompactSubmodule

/-- Linear isomorphism `ImCompactOctonion ≃ₗ[ℝ] (Fin 7 → ℝ)`. -/
def imCompactOctonionEquivFin7 : ImCompactOctonion ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun x := ![x.1.e1, x.1.e2, x.1.e3, x.1.e4, x.1.e5, x.1.e6, x.1.e7]
  invFun v := ⟨⟨0, v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    ext <;> simp [show x.1.e0 = 0 from x.2]
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' r x := by
    ext i
    fin_cases i <;> rfl

theorem compact_im_sq (x : ImCompactOctonion) :
    CompactOctonion.mul x.1 x.1 = (-CompactOctonion.norm x.1) • (1 : CompactOctonion ℝ) := by
  have hx0 : x.1.e0 = 0 := x.2
  have htr : CompactOctonion.trace x.1 = 0 := by
    simp [CompactOctonion.trace, hx0]
  have h := CompactOctonion.mul_self_sub_trace_add_norm x.1
  rw [htr, zero_smul, sub_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (by simp [neg_smul])

theorem compactLeftMul_sq_im (x : ImCompactOctonion) :
    compactLeftMul x.1 * compactLeftMul x.1 =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ)) (-CompactOctonion.norm x.1) := by
  apply LinearMap.ext
  intro y
  change CompactOctonion.mul x.1 (CompactOctonion.mul x.1 y) = (-CompactOctonion.norm x.1) • y
  rw [← CompactOctonion.left_alternative, compact_im_sq, CompactOctonion.smul_mul,
    CompactOctonion.one_mul]

theorem compactRightMul_sq_im (x : ImCompactOctonion) :
    compactRightMul x.1 * compactRightMul x.1 =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ)) (-CompactOctonion.norm x.1) := by
  apply LinearMap.ext
  intro y
  change CompactOctonion.mul (CompactOctonion.mul y x.1) x.1 = (-CompactOctonion.norm x.1) • y
  rw [CompactOctonion.right_alternative, compact_im_sq, CompactOctonion.mul_smul,
    CompactOctonion.mul_one]

private theorem norm_imCompactOctonion_symm (v : Fin 7 → ℝ) :
    CompactOctonion.norm (imCompactOctonionEquivFin7.symm v).1 = posQuad 7 v := by
  simp [imCompactOctonionEquivFin7, CompactOctonion.norm, posQuad,
    QuadraticMap.sq_apply, Fin.sum_univ_seven]

private def compactLeftCl07Map :
    ((Fin 0 → ℝ) × (Fin 7 → ℝ)) →ₗ[ℝ] Module.End ℝ (CompactOctonion ℝ) where
  toFun v := compactLeftMul (imCompactOctonionEquivFin7.symm v.2).1
  map_add' u v := by
    apply LinearMap.ext
    intro y
    change CompactOctonion.mul ((imCompactOctonionEquivFin7.symm (u.2 + v.2)).1) y =
      CompactOctonion.mul (imCompactOctonionEquivFin7.symm u.2).1 y +
        CompactOctonion.mul (imCompactOctonionEquivFin7.symm v.2).1 y
    rw [map_add]
    exact CompactOctonion.add_mul _ _ y
  map_smul' r v := by
    apply LinearMap.ext
    intro y
    change CompactOctonion.mul ((imCompactOctonionEquivFin7.symm (r • v.2)).1) y =
      r • CompactOctonion.mul (imCompactOctonionEquivFin7.symm v.2).1 y
    rw [map_smul]
    exact CompactOctonion.smul_mul r _ y

private theorem compactLeftCl07Map_sq (v : (Fin 0 → ℝ) × (Fin 7 → ℝ)) :
    compactLeftCl07Map v * compactLeftCl07Map v =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ)) (realQuad 0 7 v) := by
  change compactLeftMul (imCompactOctonionEquivFin7.symm v.2).1 *
      compactLeftMul (imCompactOctonionEquivFin7.symm v.2).1 = _
  rw [compactLeftMul_sq_im, norm_imCompactOctonion_symm]
  simp [realQuad]

/-- Associative left-multiplication `Cl(0,7)` representation on `𝕆 = CompactOctonion ℝ`. -/
def compactLeftCl07 : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  CliffordAlgebra.lift (realQuad 0 7) ⟨compactLeftCl07Map, compactLeftCl07Map_sq⟩

private def compactRightCl07Map :
    ((Fin 0 → ℝ) × (Fin 7 → ℝ)) →ₗ[ℝ] Module.End ℝ (CompactOctonion ℝ) where
  toFun v := compactRightMul (imCompactOctonionEquivFin7.symm v.2).1
  map_add' u v := by
    apply LinearMap.ext
    intro y
    change CompactOctonion.mul y ((imCompactOctonionEquivFin7.symm (u.2 + v.2)).1) =
      CompactOctonion.mul y (imCompactOctonionEquivFin7.symm u.2).1 +
        CompactOctonion.mul y (imCompactOctonionEquivFin7.symm v.2).1
    rw [map_add]
    exact CompactOctonion.mul_add y _ _
  map_smul' r v := by
    apply LinearMap.ext
    intro y
    change CompactOctonion.mul y ((imCompactOctonionEquivFin7.symm (r • v.2)).1) =
      r • CompactOctonion.mul y (imCompactOctonionEquivFin7.symm v.2).1
    rw [map_smul]
    exact CompactOctonion.mul_smul r y _

private theorem compactRightCl07Map_sq (v : (Fin 0 → ℝ) × (Fin 7 → ℝ)) :
    compactRightCl07Map v * compactRightCl07Map v =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ)) (realQuad 0 7 v) := by
  change compactRightMul (imCompactOctonionEquivFin7.symm v.2).1 *
      compactRightMul (imCompactOctonionEquivFin7.symm v.2).1 = _
  rw [compactRightMul_sq_im, norm_imCompactOctonion_symm]
  simp [realQuad]

/-- Associative right-multiplication `Cl(0,7)` representation on `𝕆 = CompactOctonion ℝ`. -/
def compactRightCl07 : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  CliffordAlgebra.lift (realQuad 0 7) ⟨compactRightCl07Map, compactRightCl07Map_sq⟩

/-- Off-diagonal `Cl(8,0)` Dirac operator `Γ₊(x) (u, v) = (x * v, x̄ * u)` on `𝕆 × 𝕆`. -/
def compactGammaPos (x : CompactOctonion ℝ) :
    Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun p := (CompactOctonion.mul x p.2, CompactOctonion.mul (CompactOctonion.conj x) p.1)
  map_add' p q :=
    Prod.ext (CompactOctonion.mul_add x p.2 q.2)
      (CompactOctonion.mul_add (CompactOctonion.conj x) p.1 q.1)
  map_smul' r p :=
    Prod.ext (CompactOctonion.mul_smul r x p.2)
      (CompactOctonion.mul_smul r (CompactOctonion.conj x) p.1)

/-- Off-diagonal `Cl(0,8)` Dirac operator `Γ₋(x) (u, v) = (x * v, -(x̄ * u))` on `𝕆 × 𝕆`. -/
def compactGammaNeg (x : CompactOctonion ℝ) :
    Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun p := (CompactOctonion.mul x p.2, -(CompactOctonion.mul (CompactOctonion.conj x) p.1))
  map_add' p q := by
    refine Prod.ext (CompactOctonion.mul_add x p.2 q.2) ?_
    change -(CompactOctonion.mul (CompactOctonion.conj x) (p.1 + q.1)) =
      -(CompactOctonion.mul (CompactOctonion.conj x) p.1) +
        -(CompactOctonion.mul (CompactOctonion.conj x) q.1)
    rw [CompactOctonion.mul_add, neg_add]
  map_smul' r p := by
    refine Prod.ext (CompactOctonion.mul_smul r x p.2) ?_
    change -(CompactOctonion.mul (CompactOctonion.conj x) (r • p.1)) =
      r • -(CompactOctonion.mul (CompactOctonion.conj x) p.1)
    rw [CompactOctonion.mul_smul, smul_neg]

private theorem compact_mul_conj_mul (x y : CompactOctonion ℝ) :
    CompactOctonion.mul x (CompactOctonion.mul (CompactOctonion.conj x) y) =
      CompactOctonion.norm x • y := by
  have hx : CompactOctonion.conj x = CompactOctonion.trace x • (1 : CompactOctonion ℝ) - x := by
    have h := CompactOctonion.add_conj_eq_trace x
    calc
      CompactOctonion.conj x = (x + CompactOctonion.conj x) - x := (add_sub_cancel_left x _).symm
      _ = CompactOctonion.trace x • (1 : CompactOctonion ℝ) - x := by rw [h]
  rw [hx, CompactOctonion.sub_mul, CompactOctonion.mul_sub, CompactOctonion.smul_mul,
    CompactOctonion.one_mul, CompactOctonion.mul_smul, ← CompactOctonion.left_alternative]
  have hx2 : CompactOctonion.mul x x =
      CompactOctonion.trace x • x - CompactOctonion.norm x • (1 : CompactOctonion ℝ) := by
    have h := CompactOctonion.mul_self_sub_trace_add_norm x
    calc
      CompactOctonion.mul x x
          = CompactOctonion.mul x x -
              (CompactOctonion.mul x x - CompactOctonion.trace x • x +
                CompactOctonion.norm x • (1 : CompactOctonion ℝ)) := by rw [h, sub_zero]
      _ = CompactOctonion.trace x • x - CompactOctonion.norm x • (1 : CompactOctonion ℝ) := by
          abel
  rw [hx2, CompactOctonion.sub_mul, CompactOctonion.smul_mul, CompactOctonion.smul_mul,
    CompactOctonion.one_mul]
  module

private theorem compact_conj_mul_mul (x y : CompactOctonion ℝ) :
    CompactOctonion.mul (CompactOctonion.conj x) (CompactOctonion.mul x y) =
      CompactOctonion.norm x • y := by
  have h := compact_mul_conj_mul (CompactOctonion.conj x) y
  rwa [CompactOctonion.conj_conj, CompactOctonion.norm_conj] at h

theorem compactGammaPos_sq (x : CompactOctonion ℝ) :
    compactGammaPos x * compactGammaPos x =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ))
        (CompactOctonion.norm x) := by
  apply LinearMap.ext
  intro p
  change (CompactOctonion.mul x (CompactOctonion.mul (CompactOctonion.conj x) p.1),
      CompactOctonion.mul (CompactOctonion.conj x) (CompactOctonion.mul x p.2)) =
    (CompactOctonion.norm x • p.1, CompactOctonion.norm x • p.2)
  rw [compact_mul_conj_mul, compact_conj_mul_mul]

theorem compactGammaNeg_sq (x : CompactOctonion ℝ) :
    compactGammaNeg x * compactGammaNeg x =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ))
        (-CompactOctonion.norm x) := by
  apply LinearMap.ext
  intro p
  change (CompactOctonion.mul x (-(CompactOctonion.mul (CompactOctonion.conj x) p.1)),
      -(CompactOctonion.mul (CompactOctonion.conj x) (CompactOctonion.mul x p.2))) =
    ((-CompactOctonion.norm x) • p.1, (-CompactOctonion.norm x) • p.2)
  rw [CompactOctonion.mul_neg, compact_mul_conj_mul, compact_conj_mul_mul]
  exact Prod.ext (neg_smul _ _).symm (neg_smul _ _).symm

private theorem norm_compactOctonion_coordEquiv_symm (v : Fin 8 → ℝ) :
    CompactOctonion.norm (CompactOctonion.coordEquiv.symm v) = posQuad 8 v := by
  simp [CompactOctonion.coordEquiv, CompactOctonion.mkOfFun, CompactOctonion.norm, posQuad,
    QuadraticMap.sq_apply, Fin.sum_univ_eight]

private theorem compactGammaPos_add (x y : CompactOctonion ℝ) :
    compactGammaPos (x + y) = compactGammaPos x + compactGammaPos y := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (CompactOctonion.add_mul x y p.2) ?_
  change CompactOctonion.mul (CompactOctonion.conj (x + y)) p.1 =
    CompactOctonion.mul (CompactOctonion.conj x) p.1 +
      CompactOctonion.mul (CompactOctonion.conj y) p.1
  rw [CompactOctonion.conj_add, CompactOctonion.add_mul]

private theorem compactGammaPos_smul (r : ℝ) (x : CompactOctonion ℝ) :
    compactGammaPos (r • x) = r • compactGammaPos x := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (CompactOctonion.smul_mul r x p.2) ?_
  change CompactOctonion.mul (CompactOctonion.conj (r • x)) p.1 =
    r • CompactOctonion.mul (CompactOctonion.conj x) p.1
  rw [CompactOctonion.conj_smul, CompactOctonion.smul_mul]

private theorem compactGammaNeg_add (x y : CompactOctonion ℝ) :
    compactGammaNeg (x + y) = compactGammaNeg x + compactGammaNeg y := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (CompactOctonion.add_mul x y p.2) ?_
  change -(CompactOctonion.mul (CompactOctonion.conj (x + y)) p.1) =
    -(CompactOctonion.mul (CompactOctonion.conj x) p.1) +
      -(CompactOctonion.mul (CompactOctonion.conj y) p.1)
  rw [CompactOctonion.conj_add, CompactOctonion.add_mul, neg_add]

private theorem compactGammaNeg_smul (r : ℝ) (x : CompactOctonion ℝ) :
    compactGammaNeg (r • x) = r • compactGammaNeg x := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (CompactOctonion.smul_mul r x p.2) ?_
  change -(CompactOctonion.mul (CompactOctonion.conj (r • x)) p.1) =
    r • -(CompactOctonion.mul (CompactOctonion.conj x) p.1)
  rw [CompactOctonion.conj_smul, CompactOctonion.smul_mul, smul_neg]

private def compactCl80Map :
    ((Fin 8 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ]
      Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun v := compactGammaPos (CompactOctonion.coordEquiv.symm v.1)
  map_add' u v := by
    change compactGammaPos (CompactOctonion.coordEquiv.symm (u.1 + v.1)) = _
    rw [map_add, compactGammaPos_add]
  map_smul' r v := by
    change compactGammaPos (CompactOctonion.coordEquiv.symm (r • v.1)) = _
    rw [map_smul, compactGammaPos_smul]
    simp only [RingHom.id_apply]

private theorem compactCl80Map_sq (v : (Fin 8 → ℝ) × (Fin 0 → ℝ)) :
    compactCl80Map v * compactCl80Map v =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ)) (realQuad 8 0 v) := by
  change compactGammaPos (CompactOctonion.coordEquiv.symm v.1) *
      compactGammaPos (CompactOctonion.coordEquiv.symm v.1) = _
  rw [compactGammaPos_sq, norm_compactOctonion_coordEquiv_symm]
  simp [realQuad]

/-- `Cl(8,0)` representation on `𝕆 × 𝕆` (`16D` real spinor space) via `L_x, L_{x̄}`. -/
def compactCl80 : ClPQ 8 0 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) :=
  CliffordAlgebra.lift (realQuad 8 0) ⟨compactCl80Map, compactCl80Map_sq⟩

private def compactCl70Map :
    ((Fin 7 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ]
      Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun v := compactGammaPos (imCompactOctonionEquivFin7.symm v.1).1
  map_add' u v := by
    change compactGammaPos (imCompactOctonionEquivFin7.symm (u.1 + v.1)).1 = _
    rw [map_add]
    exact compactGammaPos_add _ _
  map_smul' r v := by
    change compactGammaPos (imCompactOctonionEquivFin7.symm (r • v.1)).1 = _
    rw [map_smul]
    exact compactGammaPos_smul r _

private theorem compactCl70Map_sq (v : (Fin 7 → ℝ) × (Fin 0 → ℝ)) :
    compactCl70Map v * compactCl70Map v =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ)) (realQuad 7 0 v) := by
  change compactGammaPos (imCompactOctonionEquivFin7.symm v.1).1 *
      compactGammaPos (imCompactOctonionEquivFin7.symm v.1).1 = _
  rw [compactGammaPos_sq, norm_imCompactOctonion_symm]
  simp [realQuad]

/-- `Cl(7,0)` representation on `𝕆 × 𝕆` obtained by restricting `compactCl80` to `Im(𝕆)`. -/
def compactCl70 : ClPQ 7 0 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) :=
  CliffordAlgebra.lift (realQuad 7 0) ⟨compactCl70Map, compactCl70Map_sq⟩

private def compactCl08Map :
    ((Fin 0 → ℝ) × (Fin 8 → ℝ)) →ₗ[ℝ]
      Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun v := compactGammaNeg (CompactOctonion.coordEquiv.symm v.2)
  map_add' u v := by
    change compactGammaNeg (CompactOctonion.coordEquiv.symm (u.2 + v.2)) = _
    rw [map_add, compactGammaNeg_add]
  map_smul' r v := by
    change compactGammaNeg (CompactOctonion.coordEquiv.symm (r • v.2)) = _
    rw [map_smul, compactGammaNeg_smul]
    simp only [RingHom.id_apply]

private theorem compactCl08Map_sq (v : (Fin 0 → ℝ) × (Fin 8 → ℝ)) :
    compactCl08Map v * compactCl08Map v =
      algebraMap ℝ (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ)) (realQuad 0 8 v) := by
  change compactGammaNeg (CompactOctonion.coordEquiv.symm v.2) *
      compactGammaNeg (CompactOctonion.coordEquiv.symm v.2) = _
  rw [compactGammaNeg_sq, norm_compactOctonion_coordEquiv_symm]
  simp [realQuad]

/-- `Cl(0,8)` representation on `𝕆 × 𝕆` (`16D` real spinor space) via `L_x, -L_{x̄}`. -/
def compactCl08 : ClPQ 0 8 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) :=
  CliffordAlgebra.lift (realQuad 0 8) ⟨compactCl08Map, compactCl08Map_sq⟩

/-- `Spin(8)` Moufang triality identity on `CompactOctonion ℝ`:
`(z * x) * (y * z) = z * ((x * y) * z)` with invariant cyclic trilinear form. -/
def compactTrialityForm (x y z : CompactOctonion ℝ) : ℝ :=
  CompactOctonion.trace (CompactOctonion.mul (CompactOctonion.mul x y) z)

theorem compactTrialityForm_cyclic (x y z : CompactOctonion ℝ) :
    compactTrialityForm x y z = compactTrialityForm y z x :=
  CompactOctonion.trace_mul_cyclic x y z

theorem compact_moufang_triality (x y z : CompactOctonion ℝ) :
    CompactOctonion.mul (compactLeftMul z x) (compactRightMul z y) =
      CompactOctonion.mul z (CompactOctonion.mul (CompactOctonion.mul x y) z) :=
  CompactOctonion.moufang_middle x y z

/-- Split-octonion right multiplication endomorphism `R_Z : W ↦ W * Z` on `CanonicalZorn`. -/
def canonicalZornRightMul (Z : CanonicalZorn) : Module.End ℝ CanonicalZorn where
  toFun W := W * Z
  map_add' X Y := InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul X Y Z
  map_smul' r X := InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul r X Z

private theorem zMul_one_right (W : CanonicalZorn) : W * (1 : CanonicalZorn) = W := by
  rcases W with ⟨a, b, x, y⟩
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
  · simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
  · funext i; fin_cases i <;>
      simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot,
        InfoGeometry.Canonical.ZornMatrix.cross]
  · funext i; fin_cases i <;>
      simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot,
        InfoGeometry.Canonical.ZornMatrix.cross]

theorem canonicalZornRightMul_sq_im (X : Imaginary) :
    canonicalZornRightMul X.1 * canonicalZornRightMul X.1 =
      algebraMap ℝ (Module.End ℝ CanonicalZorn) (leftCliffordQuadratic X) := by
  apply LinearMap.ext
  intro W
  change (W * X.1) * X.1 = leftCliffordQuadratic X • W
  have hr : (W * X.1) * X.1 = W * (X.1 * X.1) := by
    apply InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv.injective
    simp only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv_mul]
    simpa using InfoGeometry.Algebra.zorn_right_alternative
      (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv X.1)
      (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv W)
  rw [hr, imaginary_sq_eq_leftCliffordQuadratic X,
    InfoGeometry.Canonical.ZornClifford.mul_smul', zMul_one_right]

/-- Isometric identification of `Imaginary` (`Im 𝕆'` with `leftCliffordQuadratic`) with `realQuad 4 3`. -/
def imaginaryIsoRealQuad43 : leftCliffordQuadratic.IsometryEquiv (realQuad 4 3) where
  toFun X :=
    (![(X.1.a - X.1.b) / 2, (X.1.x 0 + X.1.y 0) / 2,
       (X.1.x 1 + X.1.y 1) / 2, (X.1.x 2 + X.1.y 2) / 2],
     ![(X.1.x 0 - X.1.y 0) / 2, (X.1.x 1 - X.1.y 1) / 2,
       (X.1.x 2 - X.1.y 2) / 2])
  invFun w :=
    ⟨{ a := w.1 0
       b := -w.1 0
       x := ![w.1 1 + w.2 0, w.1 2 + w.2 1, w.1 3 + w.2 2]
       y := ![w.1 1 - w.2 0, w.1 2 - w.2 1, w.1 3 - w.2 2] },
     by change w.1 0 + -w.1 0 = 0; exact add_neg_cancel _⟩
  left_inv X := by
    apply Subtype.ext
    have htr : X.1.a + X.1.b = 0 := (mem_imaginary_iff X.1).mp X.2
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp; linarith
    · simp; linarith
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
  right_inv w := by
    ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  map_add' X Y := by
    ext i <;> fin_cases i <;> simp <;> ring
  map_smul' r X := by
    ext i <;> fin_cases i <;> simp <;> ring
  map_app' X := by
    rw [leftCliffordQuadratic_eq_neg_det]
    have htr : X.1.a + X.1.b = 0 := (mem_imaginary_iff X.1).mp X.2
    have hb : X.1.b = -X.1.a := by linarith
    simp [InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
      InfoGeometry.Canonical.ZornMatrix.dot,
      realQuad, posQuad, QuadraticMap.sq_apply, Fin.sum_univ_four, Fin.sum_univ_three, hb]
    ring

/-- Explicit `Cl(4,3) →ₐ[ℝ] Module.End ℝ CanonicalZorn` landing inside `leftMultiplicationAlgebra`
(bridging `SplitOctonionMultiplicationOperatorAlgebra`). -/
def splitLeftCl43 : ClPQ 4 3 →ₐ[ℝ] Module.End ℝ CanonicalZorn :=
  splitOctonionLeftCliffordRepresentation.comp
    (CliffordAlgebra.equivOfIsometry imaginaryIsoRealQuad43).symm.toAlgHom

theorem splitLeftCl43_ι_mem_leftMultiplicationAlgebra (v : (Fin 4 → ℝ) × (Fin 3 → ℝ)) :
    splitLeftCl43 (CliffordAlgebra.ι (realQuad 4 3) v) ∈ leftMultiplicationAlgebra := by
  change splitOctonionLeftCliffordRepresentation
      ((CliffordAlgebra.equivOfIsometry imaginaryIsoRealQuad43).symm
        (CliffordAlgebra.ι (realQuad 4 3) v)) ∈ leftMultiplicationAlgebra
  rw [CliffordAlgebra.equivOfIsometry_symm]
  change splitOctonionLeftCliffordRepresentation
      (CliffordAlgebra.map imaginaryIsoRealQuad43.symm.toIsometry
        (CliffordAlgebra.ι (realQuad 4 3) v)) ∈ leftMultiplicationAlgebra
  rw [CliffordAlgebra.map_apply_ι, splitOctonionLeftCliffordRepresentation_ι]
  exact leftMultiplication_mem _

private def splitRightCl43Map : Imaginary →ₗ[ℝ] Module.End ℝ CanonicalZorn where
  toFun X := canonicalZornRightMul X.1
  map_add' X Y := by
    apply LinearMap.ext
    intro W
    change W * (X.1 + Y.1) = W * X.1 + W * Y.1
    exact InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add W X.1 Y.1
  map_smul' r X := by
    apply LinearMap.ext
    intro W
    change W * (r • X.1) = r • (W * X.1)
    exact InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_smul r W X.1

/-- Explicit `Cl(4,3) →ₐ[ℝ] Module.End ℝ CanonicalZorn` generated by right multiplication `R_X`. -/
def splitRightCl43 : ClPQ 4 3 →ₐ[ℝ] Module.End ℝ CanonicalZorn :=
  (CliffordAlgebra.lift leftCliffordQuadratic
    ⟨splitRightCl43Map, canonicalZornRightMul_sq_im⟩).comp
    (CliffordAlgebra.equivOfIsometry imaginaryIsoRealQuad43).symm.toAlgHom

/-- Off-diagonal `Cl(4,4)` Dirac operator on `CanonicalZorn × CanonicalZorn` (`16D` real spinor space):
`Γ(Z) (u, v) = (Z * v, Z̄ * u)`. -/
def splitGamma44 (Z : CanonicalZorn) :
    Module.End ℝ (CanonicalZorn × CanonicalZorn) where
  toFun p := (Z * p.2, InfoGeometry.Canonical.ZornMatrix.conjugate Z * p.1)
  map_add' p q :=
    Prod.ext (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add Z p.2 q.2)
      (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add
        (InfoGeometry.Canonical.ZornMatrix.conjugate Z) p.1 q.1)
  map_smul' r p :=
    Prod.ext (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_smul r Z p.2)
      (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_smul r
        (InfoGeometry.Canonical.ZornMatrix.conjugate Z) p.1)

private theorem zorn_mul_conj_mul (Z W : CanonicalZorn) :
    Z * (InfoGeometry.Canonical.ZornMatrix.conjugate Z * W) =
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z • W := by
  apply InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv.injective
  simp only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv_mul,
    InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv_smul]
  rcases Z with ⟨a, b, x, y⟩
  rcases W with ⟨c, d, u, v⟩
  apply InfoGeometry.Algebra.ZornVectorMatrix.ext
  · simp [InfoGeometry.Canonical.ZornMatrix.conjugate,
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
      InfoGeometry.Canonical.ZornMatrix.dot,
      InfoGeometry.Algebra.ZornVectorMatrix.mul,
      InfoGeometry.Algebra.ZornVectorMatrix.smul,
      InfoGeometry.Algebra.ZornVec3.dot, InfoGeometry.Algebra.ZornVec3.cross,
      Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;>
      simp [InfoGeometry.Canonical.ZornMatrix.conjugate,
        InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
        InfoGeometry.Canonical.ZornMatrix.dot,
        InfoGeometry.Algebra.ZornVectorMatrix.mul,
        InfoGeometry.Algebra.ZornVectorMatrix.smul,
        InfoGeometry.Algebra.ZornVec3.dot, InfoGeometry.Algebra.ZornVec3.cross,
        Fin.sum_univ_three] <;> ring
  · funext i; fin_cases i <;>
      simp [InfoGeometry.Canonical.ZornMatrix.conjugate,
        InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
        InfoGeometry.Canonical.ZornMatrix.dot,
        InfoGeometry.Algebra.ZornVectorMatrix.mul,
        InfoGeometry.Algebra.ZornVectorMatrix.smul,
        InfoGeometry.Algebra.ZornVec3.dot, InfoGeometry.Algebra.ZornVec3.cross,
        Fin.sum_univ_three] <;> ring
  · simp [InfoGeometry.Canonical.ZornMatrix.conjugate,
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
      InfoGeometry.Canonical.ZornMatrix.dot,
      InfoGeometry.Algebra.ZornVectorMatrix.mul,
      InfoGeometry.Algebra.ZornVectorMatrix.smul,
      InfoGeometry.Algebra.ZornVec3.dot, InfoGeometry.Algebra.ZornVec3.cross,
      Fin.sum_univ_three]; ring

private theorem zorn_conj_mul_mul (Z W : CanonicalZorn) :
    InfoGeometry.Canonical.ZornMatrix.conjugate Z * (Z * W) =
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z • W := by
  have h := zorn_mul_conj_mul (InfoGeometry.Canonical.ZornMatrix.conjugate Z) W
  have hcc : InfoGeometry.Canonical.ZornMatrix.conjugate
      (InfoGeometry.Canonical.ZornMatrix.conjugate Z) = Z := by
    rcases Z with ⟨a, b, x, y⟩
    apply InfoGeometry.Canonical.ZornMatrix.ext <;>
      simp [InfoGeometry.Canonical.ZornMatrix.conjugate]
  have hdet : InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3
      (InfoGeometry.Canonical.ZornMatrix.conjugate Z) =
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z := by
    rcases Z with ⟨a, b, x, y⟩
    simp [InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
      InfoGeometry.Canonical.ZornMatrix.dot,
      InfoGeometry.Canonical.ZornMatrix.conjugate]
    ring
  rwa [hcc, hdet] at h

theorem splitGamma44_sq (Z : CanonicalZorn) :
    splitGamma44 Z * splitGamma44 Z =
      algebraMap ℝ (Module.End ℝ (CanonicalZorn × CanonicalZorn))
        (InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
          InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z) := by
  apply LinearMap.ext
  intro p
  change (Z * (InfoGeometry.Canonical.ZornMatrix.conjugate Z * p.1),
      InfoGeometry.Canonical.ZornMatrix.conjugate Z * (Z * p.2)) =
    (InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z • p.1,
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z • p.2)
  rw [zorn_mul_conj_mul, zorn_conj_mul_mul]

/-- Linear equivalence from `(Fin 4 → ℝ) × (Fin 4 → ℝ)` to `CanonicalZorn` matching `realQuad 4 4`
with `ZornMatrix.detZ`. -/
def vec44ToCanonicalZorn : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ≃ₗ[ℝ] CanonicalZorn where
  toFun w :=
    { a := w.1 0 + w.2 0
      b := w.1 0 - w.2 0
      x := ![w.2 1 + w.1 1, w.2 2 + w.1 2, w.2 3 + w.1 3]
      y := ![w.2 1 - w.1 1, w.2 2 - w.1 2, w.2 3 - w.1 3] }
  invFun Z :=
    (![(Z.a + Z.b) / 2, (Z.x 0 - Z.y 0) / 2, (Z.x 1 - Z.y 1) / 2, (Z.x 2 - Z.y 2) / 2],
     ![(Z.a - Z.b) / 2, (Z.x 0 + Z.y 0) / 2, (Z.x 1 + Z.y 1) / 2, (Z.x 2 + Z.y 2) / 2])
  left_inv w := by
    ext i <;> fin_cases i <;> simp
  right_inv Z := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp; ring
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
  map_add' u v := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp; ring
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp; ring
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring

theorem detZ_vec44ToCanonicalZorn (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3
        (vec44ToCanonicalZorn w) = realQuad 4 4 w := by
  simp [vec44ToCanonicalZorn, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
    InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
    InfoGeometry.Canonical.ZornMatrix.dot,
    realQuad, posQuad, QuadraticMap.sq_apply, Fin.sum_univ_four]
  ring

private theorem splitGamma44_add (Z W : CanonicalZorn) :
    splitGamma44 (Z + W) = splitGamma44 Z + splitGamma44 W := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul Z W p.2) ?_
  change InfoGeometry.Canonical.ZornMatrix.conjugate (Z + W) * p.1 =
    InfoGeometry.Canonical.ZornMatrix.conjugate Z * p.1 +
      InfoGeometry.Canonical.ZornMatrix.conjugate W * p.1
  rw [InfoGeometry.Canonical.ZornMatrix.conjugate_add,
    InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul]

private theorem splitGamma44_smul (r : ℝ) (Z : CanonicalZorn) :
    splitGamma44 (r • Z) = r • splitGamma44 Z := by
  apply LinearMap.ext
  intro p
  refine Prod.ext (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul r Z p.2) ?_
  change InfoGeometry.Canonical.ZornMatrix.conjugate (r • Z) * p.1 =
    r • (InfoGeometry.Canonical.ZornMatrix.conjugate Z * p.1)
  have hc : InfoGeometry.Canonical.ZornMatrix.conjugate (r • Z) =
      r • InfoGeometry.Canonical.ZornMatrix.conjugate Z := by
    apply InfoGeometry.Canonical.ZornMatrix.ext <;>
      simp [InfoGeometry.Canonical.ZornMatrix.conjugate, InfoGeometry.Canonical.ZornMatrix.smul_a,
        InfoGeometry.Canonical.ZornMatrix.smul_b, InfoGeometry.Canonical.ZornMatrix.smul_x,
        InfoGeometry.Canonical.ZornMatrix.smul_y, smul_neg]
  rw [hc, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul]

private def splitCl44Map :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →ₗ[ℝ]
      Module.End ℝ (CanonicalZorn × CanonicalZorn) where
  toFun w := splitGamma44 (vec44ToCanonicalZorn w)
  map_add' u v := by
    rw [map_add, splitGamma44_add]
  map_smul' r u := by
    rw [map_smul, splitGamma44_smul]
    simp only [RingHom.id_apply]

private theorem splitCl44Map_sq (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    splitCl44Map w * splitCl44Map w =
      algebraMap ℝ (Module.End ℝ (CanonicalZorn × CanonicalZorn)) (realQuad 4 4 w) := by
  change splitGamma44 (vec44ToCanonicalZorn w) * splitGamma44 (vec44ToCanonicalZorn w) = _
  rw [splitGamma44_sq, detZ_vec44ToCanonicalZorn]

/-- `Cl(4,4)` representation on `CanonicalZorn × CanonicalZorn` (`16D` real Majorana spinor space). -/
def splitCl44 : ClPQ 4 4 →ₐ[ℝ] Module.End ℝ (CanonicalZorn × CanonicalZorn) :=
  CliffordAlgebra.lift (realQuad 4 4) ⟨splitCl44Map, splitCl44Map_sq⟩

private def splitCl34LiftMap (w : (Fin 3 → ℝ) × (Fin 4 → ℝ)) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (Fin.cons (0 : ℝ) w.1, w.2)

private def splitCl34Map :
    ((Fin 3 → ℝ) × (Fin 4 → ℝ)) →ₗ[ℝ]
      Module.End ℝ (CanonicalZorn × CanonicalZorn) where
  toFun w := splitGamma44 (vec44ToCanonicalZorn (splitCl34LiftMap w))
  map_add' u v := by
    have h : splitCl34LiftMap (u + v) = splitCl34LiftMap u + splitCl34LiftMap v := by
      ext i
      · refine Fin.cases (by simp [splitCl34LiftMap]) (fun j => rfl) i
      · rfl
    rw [h, map_add, splitGamma44_add]
  map_smul' r u := by
    have h : splitCl34LiftMap (r • u) = r • splitCl34LiftMap u := by
      ext i
      · refine Fin.cases (by simp [splitCl34LiftMap]) (fun j => rfl) i
      · rfl
    rw [h, map_smul, splitGamma44_smul]
    simp only [RingHom.id_apply]

private theorem splitCl34Map_sq (w : (Fin 3 → ℝ) × (Fin 4 → ℝ)) :
    splitCl34Map w * splitCl34Map w =
      algebraMap ℝ (Module.End ℝ (CanonicalZorn × CanonicalZorn)) (realQuad 3 4 w) := by
  change splitGamma44 (vec44ToCanonicalZorn (splitCl34LiftMap w)) *
      splitGamma44 (vec44ToCanonicalZorn (splitCl34LiftMap w)) = _
  rw [splitGamma44_sq, detZ_vec44ToCanonicalZorn]
  simp [splitCl34LiftMap, realQuad, posQuad, Fin.sum_univ_succ, QuadraticMap.sq_apply]

/-- Restricting `splitCl44` to `Im(𝕆')` (`w.1 0 = 0`) gives `Cl(3,4) →ₐ[ℝ] End ℝ (𝕆' × 𝕆')`. -/
def splitCl34 : ClPQ 3 4 →ₐ[ℝ] Module.End ℝ (CanonicalZorn × CanonicalZorn) :=
  CliffordAlgebra.lift (realQuad 3 4) ⟨splitCl34Map, splitCl34Map_sq⟩

/-- Explicit bridge to `SplitOctonionSO44TrialityBridge`: equivalence between `CanonicalZorn`
and `ZornSplitOctonion ℝ` preserving the `(4,4)` split norm. -/
def canonicalZornEquivZornSplitOctonion :
    CanonicalZorn ≃ ZornSplitOctonion ℝ where
  toFun Z := ⟨Z.a, Z.b, Z.x, Z.y⟩
  invFun z := ⟨z.a, z.b, z.u, z.v⟩
  left_inv Z := by cases Z; rfl
  right_inv z := by cases z; rfl

theorem canonicalZornEquivZornSplitOctonion_normSq (Z : CanonicalZorn) :
    ZornSplitOctonion.normSq (canonicalZornEquivZornSplitOctonion Z) =
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3 Z := by
  simp [ZornSplitOctonion.normSq, canonicalZornEquivZornSplitOctonion,
    InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
    InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
    InfoGeometry.Canonical.ZornMatrix.dot, Fin.sum_univ_three]

private theorem posQuad_polar_single {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    QuadraticMap.polar (posQuad n) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = 0 := by
  have hi : posQuad n (Pi.single i (1 : ℝ)) = 1 := by
    simp [posQuad, QuadraticMap.sq_apply, Pi.single_apply]
  have hj : posQuad n (Pi.single j (1 : ℝ)) = 1 := by
    simp [posQuad, QuadraticMap.sq_apply, Pi.single_apply]
  have hij_sum : posQuad n (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) = 2 := by
    simp only [posQuad, QuadraticMap.pi_apply, QuadraticMap.sq_apply, Pi.add_apply, Pi.single_apply]
    have hmul : ∀ x : Fin n,
        ((if x = i then (1 : ℝ) else 0) + (if x = j then 1 else 0)) *
            ((if x = i then (1 : ℝ) else 0) + (if x = j then 1 else 0)) =
          (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
      intro x
      by_cases hxi : x = i <;> by_cases hxj : x = j
      · exact False.elim (hij (hxi.symm.trans hxj))
      · simp [hxi, hij]
      · simp [hxj, hij.symm]
      · simp [hxi, hxj]
    simp_rw [hmul]
    simp [Finset.sum_add_distrib]
    norm_num
  rw [QuadraticMap.polar, hij_sum, hi, hj]
  norm_num

/-- Explicit `Cl44Generators` instance in `Module.End ℝ (CanonicalZorn × CanonicalZorn)` bridged
to `SplitOctonionSO44TrialityBridge`. -/
def splitCl44Generators :
    Cl44Generators (Module.End ℝ (CanonicalZorn × CanonicalZorn)) where
  gamma k :=
    if h : k.val < 4 then
      splitCl44 (CliffordAlgebra.ι (realQuad 4 4) (Pi.single ⟨k.val, h⟩ 1, 0))
    else
      splitCl44 (CliffordAlgebra.ι (realQuad 4 4) (0, Pi.single ⟨k.val - 4, by omega⟩ 1))
  sq_pos i := by
    have hlt : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
    simp only [hlt, ↓reduceDIte, ← map_mul, CliffordAlgebra.ι_sq_scalar]
    have hq : realQuad 4 4 (Pi.single i (1 : ℝ), (0 : Fin 4 → ℝ)) = 1 := by
      simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
    rw [hq, RingHom.map_one]
    exact _root_.map_one splitCl44
  sq_neg j := by
    have hnlt : ¬ (⟨j.val + 4, by have := j.isLt; omega⟩ : Fin 8).val < 4 :=
      Nat.not_lt.mpr (Nat.le_add_left 4 j.val)
    simp only [hnlt, ↓reduceDIte, ← map_mul, CliffordAlgebra.ι_sq_scalar]
    have hq : realQuad 4 4 ((0 : Fin 4 → ℝ), Pi.single j (1 : ℝ)) = -1 := by
      simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
    have hsub : (⟨j.val + 4 - 4, by have := j.isLt; omega⟩ : Fin 4) = j := Fin.ext (by simp)
    rw [hsub, hq, RingHom.map_neg, RingHom.map_one, map_neg, _root_.map_one splitCl44]
  anticomm k₁ k₂ hk := by
    by_cases h1 : k₁.val < 4 <;> by_cases h2 : k₂.val < 4
    · simp only [h1, h2, ↓reduceDIte, ← map_mul, ← map_add]
      have hne : (⟨k₁.val, h1⟩ : Fin 4) ≠ ⟨k₂.val, h2⟩ := fun he =>
        hk (Fin.ext (Fin.mk.inj he))
      have hp : QuadraticMap.polar (realQuad 4 4)
          (Pi.single ⟨k₁.val, h1⟩ (1 : ℝ), (0 : Fin 4 → ℝ))
          (Pi.single ⟨k₂.val, h2⟩ (1 : ℝ), (0 : Fin 4 → ℝ)) = 0 := by
        simpa [QuadraticMap.polar, realQuad, QuadraticMap.prod_apply, neg_apply] using
          posQuad_polar_single ⟨k₁.val, h1⟩ ⟨k₂.val, h2⟩ hne
      rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero, map_zero]
    · simp only [h1, h2, ↓reduceDIte, ← map_mul, ← map_add]
      have hp : QuadraticMap.polar (realQuad 4 4)
          (Pi.single ⟨k₁.val, h1⟩ (1 : ℝ), (0 : Fin 4 → ℝ))
          ((0 : Fin 4 → ℝ), Pi.single ⟨k₂.val - 4, by omega⟩ (1 : ℝ)) = 0 := by
        simp [QuadraticMap.polar, realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
      rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero, map_zero]
    · simp only [h1, h2, ↓reduceDIte, ← map_mul, ← map_add]
      have hp : QuadraticMap.polar (realQuad 4 4)
          ((0 : Fin 4 → ℝ), Pi.single ⟨k₁.val - 4, by omega⟩ (1 : ℝ))
          (Pi.single ⟨k₂.val, h2⟩ (1 : ℝ), (0 : Fin 4 → ℝ)) = 0 := by
        simp [QuadraticMap.polar, realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
      rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero, map_zero]
    · simp only [h1, h2, ↓reduceDIte, ← map_mul, ← map_add]
      have hne : (⟨k₁.val - 4, by omega⟩ : Fin 4) ≠ ⟨k₂.val - 4, by omega⟩ := fun he => by
        have hv : k₁.val - 4 = k₂.val - 4 := Fin.mk.inj he
        exact hk (Fin.ext (by omega))
      have hp : QuadraticMap.polar (realQuad 4 4)
          ((0 : Fin 4 → ℝ), Pi.single ⟨k₁.val - 4, by omega⟩ (1 : ℝ))
          ((0 : Fin 4 → ℝ), Pi.single ⟨k₂.val - 4, by omega⟩ (1 : ℝ)) = 0 := by
        have hpos := posQuad_polar_single ⟨k₁.val - 4, by omega⟩ ⟨k₂.val - 4, by omega⟩ hne
        simp only [QuadraticMap.polar, realQuad, QuadraticMap.prod_apply, neg_apply,
          Prod.fst_add, Prod.snd_add, zero_add, map_zero] at hpos ⊢
        linarith [hpos]
      rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero, map_zero]

/-! ## Section 4: Explicit 8D Real Majorana–Weyl Spinor Action of Imaginary `𝕆'` inside `Cl(4,4) ⊂ Cl(5,5)` -/

/-- Isometric embedding of `(Fin 4 → ℝ) × (Fin 4 → ℝ)` (`realQuad 4 4`) into `V55` (`Q55`). -/
def embedV44ToV55 : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →ₗ[ℝ] V55 where
  toFun w :=
    (fun i => if h : i.val < 4 then w.1 ⟨i.val, h⟩ else 0,
     fun i => if h : i.val < 4 then w.2 ⟨i.val, h⟩ else 0)
  map_add' u v := by
    ext i
    · by_cases h : i.val < 4 <;> simp [h]
    · by_cases h : i.val < 4 <;> simp [h]
  map_smul' r u := by
    ext i
    · by_cases h : i.val < 4 <;> simp [h]
    · by_cases h : i.val < 4 <;> simp [h]

def embed44To55Isometry : (realQuad 4 4).IsometryEquiv (Q55.comp embedV44ToV55) where
  toLinearEquiv := LinearEquiv.refl ℝ _
  map_app' w := by
    simp [embedV44ToV55, realQuad, posQuad, Q55_apply, Fin.sum_univ_five, Fin.sum_univ_four,
      QuadraticMap.sq_apply, pow_two]
    ring

/-- Algebra homomorphism `ClPQ 4 4 →ₐ[ℝ] Cl55` embedding `Cl(4,4)` inside `Cl(5,5)`. -/
def cl44ToCl55 : ClPQ 4 4 →ₐ[ℝ] Cl55 :=
  CliffordAlgebra.lift (realQuad 4 4)
    ⟨ι55.comp embedV44ToV55, fun w => by
      rw [LinearMap.comp_apply, CliffordAlgebra.ι_sq_scalar]
      have hq : Q55 (embedV44ToV55 w) = realQuad 4 4 w := by
        change (Q55.comp embedV44ToV55) (embed44To55Isometry w) = realQuad 4 4 w
        exact embed44To55Isometry.map_app w
      rw [hq]⟩

theorem cl44ToCl55_injective : Function.Injective cl44ToCl55 := by
  have h16 : ClPQ 4 4 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    cl44GradedEquivMat88.1
  have : IsSimpleRing (ClPQ 4 4) :=
    IsSimpleRing.of_ringEquiv h16.symm.toRingEquiv inferInstance
  exact cl44ToCl55.toRingHom.injective

/-- Scalar-unit Clifford generator `e₀ = ι(1_{𝕆'})` inside `ClPQ 4 4` (`e₀² = 1`). -/
def cl44ScalarUnit : ClPQ 4 4 :=
  CliffordAlgebra.ι (realQuad 4 4) (Pi.single 0 1, 0)

theorem cl44ScalarUnit_sq : cl44ScalarUnit * cl44ScalarUnit = 1 := by
  dsimp [cl44ScalarUnit]
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : realQuad 4 4 (Pi.single 0 (1 : ℝ), (0 : Fin 4 → ℝ)) = 1 := by
    simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
  rw [hq, RingHom.map_one]

/-- Map an imaginary split octonion `X : Imaginary` (`Im 𝕆'`) into the `7D` orthogonal
complement of `e₀` inside `ClPQ 4 4`, and form the even bivector/Clifford element
`e₀ * ι(v_im(X)) ∈ Cl⁰(4,4)`. -/
def imaginaryVec44 (X : Imaginary) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (![0, (imaginaryIsoRealQuad43 X).2 0, (imaginaryIsoRealQuad43 X).2 1,
     (imaginaryIsoRealQuad43 X).2 2],
   (imaginaryIsoRealQuad43 X).1)

private theorem realQuad_imaginaryVec44 (X : Imaginary) :
    realQuad 4 4 (imaginaryVec44 X) = -leftCliffordQuadratic X := by
  have hiso := imaginaryIsoRealQuad43.map_app X
  change realQuad 4 3 (imaginaryIsoRealQuad43 X) = leftCliffordQuadratic X at hiso
  simp only [imaginaryVec44, realQuad, QuadraticMap.prod_apply, neg_apply, posQuad,
    QuadraticMap.pi_apply, QuadraticMap.sq_apply, Fin.sum_univ_four, Fin.sum_univ_three] at hiso ⊢
  change (0 * 0 + (imaginaryIsoRealQuad43 X).2 0 * (imaginaryIsoRealQuad43 X).2 0 +
      (imaginaryIsoRealQuad43 X).2 1 * (imaginaryIsoRealQuad43 X).2 1 +
      (imaginaryIsoRealQuad43 X).2 2 * (imaginaryIsoRealQuad43 X).2 2) +
    -((imaginaryIsoRealQuad43 X).1 0 * (imaginaryIsoRealQuad43 X).1 0 +
      (imaginaryIsoRealQuad43 X).1 1 * (imaginaryIsoRealQuad43 X).1 1 +
      (imaginaryIsoRealQuad43 X).1 2 * (imaginaryIsoRealQuad43 X).1 2 +
      (imaginaryIsoRealQuad43 X).1 3 * (imaginaryIsoRealQuad43 X).1 3) = -leftCliffordQuadratic X
  linarith [hiso]

private theorem imaginaryVec44_ortho_scalarUnit (X : Imaginary) :
    CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) * cl44ScalarUnit +
      cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) = 0 := by
  have hp : QuadraticMap.polar (realQuad 4 4)
      (imaginaryVec44 X) (Pi.single 0 (1 : ℝ), (0 : Fin 4 → ℝ)) = 0 := by
    simp [QuadraticMap.polar, imaginaryVec44, realQuad, posQuad, QuadraticMap.sq_apply,
      Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail, Pi.single_apply]
  dsimp [cl44ScalarUnit]
  rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero]

/-- Linear map `Imaginary →ₗ[ℝ] CliffordAlgebra.even (realQuad 4 4)` sending `X` to `e₀ * ι(v_im(X))`. -/
def imaginaryToCl44EvenLinear :
    Imaginary →ₗ[ℝ] CliffordAlgebra.even (realQuad 4 4) where
  toFun X :=
    ⟨cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X),
      CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (realQuad 4 4)
        (Pi.single 0 (1 : ℝ), (0 : Fin 4 → ℝ)) (imaginaryVec44 X)⟩
  map_add' X Y := by
    apply Subtype.ext
    have hv : imaginaryVec44 (X + Y) = imaginaryVec44 X + imaginaryVec44 Y := by
      ext i
      · fin_cases i <;> simp [imaginaryVec44, map_add]
      · fin_cases i <;> simp [imaginaryVec44, map_add]
    change cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 (X + Y)) =
      cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) +
        cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 Y)
    rw [hv, map_add, _root_.mul_add]
  map_smul' r X := by
    apply Subtype.ext
    have hv : imaginaryVec44 (r • X) = r • imaginaryVec44 X := by
      ext i
      · fin_cases i <;> simp [imaginaryVec44, map_smul]
      · fin_cases i <;> simp [imaginaryVec44, map_smul]
    change cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 (r • X)) =
      r • (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X))
    rw [hv, map_smul, mul_smul_comm]

theorem imaginaryToCl44EvenLinear_sq (X : Imaginary) :
    imaginaryToCl44EvenLinear X * imaginaryToCl44EvenLinear X =
      algebraMap ℝ (CliffordAlgebra.even (realQuad 4 4)) (leftCliffordQuadratic X) := by
  apply Subtype.ext
  change (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) *
      (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) =
    algebraMap ℝ (ClPQ 4 4) (leftCliffordQuadratic X)
  have hanti : CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) * cl44ScalarUnit =
      -(cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) :=
    eq_neg_of_add_eq_zero_left (imaginaryVec44_ortho_scalarUnit X)
  calc
    (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) *
        (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X))
        = cl44ScalarUnit * (CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) * cl44ScalarUnit) *
            CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) := by noncomm_ring
    _ = cl44ScalarUnit * (-(cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X))) *
          CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) := by rw [hanti]
    _ = -((cl44ScalarUnit * cl44ScalarUnit) *
          (CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X) *
            CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X))) := by noncomm_ring
    _ = -(1 * algebraMap ℝ (ClPQ 4 4) (realQuad 4 4 (imaginaryVec44 X))) := by
        rw [cl44ScalarUnit_sq, CliffordAlgebra.ι_sq_scalar]
    _ = algebraMap ℝ (ClPQ 4 4) (leftCliffordQuadratic X) := by
        rw [_root_.one_mul, realQuad_imaginaryVec44, RingHom.map_neg, neg_neg]

/-- Algebra homomorphism `ClPQ 4 3 →ₐ[ℝ] CliffordAlgebra.even (realQuad 4 4)` (`Cl⁰(4,4)`)
whose image inside `Cl55` acts on the 8D real Majorana–Weyl spinor space. -/
def imaginarySplitOctToCl44Even :
    ClPQ 4 3 →ₐ[ℝ] CliffordAlgebra.even (realQuad 4 4) :=
  (CliffordAlgebra.lift leftCliffordQuadratic
    ⟨imaginaryToCl44EvenLinear, imaginaryToCl44EvenLinear_sq⟩).comp
    (CliffordAlgebra.equivOfIsometry imaginaryIsoRealQuad43).symm.toAlgHom

/-- Composite embedding `ClPQ 4 3 →ₐ[ℝ] Cl55` landing inside `Cl⁰(4,4) ⊂ Cl(4,4) ⊂ Cl(5,5)`. -/
def imaginarySplitOctToCl55 : ClPQ 4 3 →ₐ[ℝ] Cl55 :=
  cl44ToCl55.comp
    ((CliffordAlgebra.even (realQuad 4 4)).val.comp imaginarySplitOctToCl44Even)

/-- On `CanonicalZorn × CanonicalZorn` (`S_+ ⊕ S_-`), the `Cl⁰(4,4)` element `e₀ * ι(v_im(X))`
acts diagonally as `-L_X` on `S_+` and `+L_X` on the 8D real Majorana–Weyl spinor space `S_-`. -/
theorem splitCl44_imaginaryToCl44Even_action (X : Imaginary) (u v : CanonicalZorn) :
    splitCl44 ((imaginaryToCl44EvenLinear X : ClPQ 4 4)) (u, v) =
      (-(imaginaryLeftMul X u), imaginaryLeftMul X v) := by
  have h1 : vec44ToCanonicalZorn (Pi.single 0 (1 : ℝ), (0 : Fin 4 → ℝ)) = (1 : CanonicalZorn) := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [vec44ToCanonicalZorn]
    · simp [vec44ToCanonicalZorn]
    · funext i; fin_cases i <;> simp [vec44ToCanonicalZorn]
    · funext i; fin_cases i <;> simp [vec44ToCanonicalZorn]
  have hv_eq : vec44ToCanonicalZorn (imaginaryVec44 X) = X.1 := by
    have htr : X.1.a + X.1.b = 0 := (mem_imaginary_iff X.1).mp X.2
    have h0 : (imaginaryIsoRealQuad43 X).1 0 = X.1.a := by
      change (X.1.a - X.1.b) / 2 = X.1.a; linarith
    have h1x : (imaginaryIsoRealQuad43 X).1 1 = (X.1.x 0 + X.1.y 0) / 2 := rfl
    have h2x : (imaginaryIsoRealQuad43 X).1 2 = (X.1.x 1 + X.1.y 1) / 2 := rfl
    have h3x : (imaginaryIsoRealQuad43 X).1 3 = (X.1.x 2 + X.1.y 2) / 2 := rfl
    have h0y : (imaginaryIsoRealQuad43 X).2 0 = (X.1.x 0 - X.1.y 0) / 2 := rfl
    have h1y : (imaginaryIsoRealQuad43 X).2 1 = (X.1.x 1 - X.1.y 1) / 2 := rfl
    have h2y : (imaginaryIsoRealQuad43 X).2 2 = (X.1.x 2 - X.1.y 2) / 2 := rfl
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · dsimp [vec44ToCanonicalZorn, imaginaryVec44]; rw [h0]
      simp
    · dsimp [vec44ToCanonicalZorn, imaginaryVec44]; rw [h0]
      simp; linarith
    · funext i
      dsimp [vec44ToCanonicalZorn, imaginaryVec44]
      fin_cases i <;> simp [h1x, h2x, h3x, h0y, h1y, h2y] <;> ring
    · funext i
      dsimp [vec44ToCanonicalZorn, imaginaryVec44]
      fin_cases i <;> simp [h1x, h2x, h3x, h0y, h1y, h2y] <;> ring
  have hconj1 : InfoGeometry.Canonical.ZornMatrix.conjugate (1 : CanonicalZorn) = 1 := by
    apply InfoGeometry.Canonical.ZornMatrix.ext <;>
      simp [InfoGeometry.Canonical.ZornMatrix.conjugate]
  have hconjX : InfoGeometry.Canonical.ZornMatrix.conjugate X.1 = -X.1 := by
    have htr : X.1.a + X.1.b = 0 := (mem_imaginary_iff X.1).mp X.2
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [InfoGeometry.Canonical.ZornMatrix.conjugate]; linarith
    · simp [InfoGeometry.Canonical.ZornMatrix.conjugate]; linarith
    · funext i; rfl
    · funext i; rfl
  change splitCl44 (cl44ScalarUnit * CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) (u, v) = _
  rw [map_mul]
  change splitCl44 cl44ScalarUnit
      (splitCl44 (CliffordAlgebra.ι (realQuad 4 4) (imaginaryVec44 X)) (u, v)) = _
  dsimp [splitCl44, cl44ScalarUnit]
  rw [CliffordAlgebra.lift_ι_apply, CliffordAlgebra.lift_ι_apply]
  change splitGamma44 (vec44ToCanonicalZorn (Pi.single 0 1, 0))
      (splitGamma44 (vec44ToCanonicalZorn (imaginaryVec44 X)) (u, v)) = _
  rw [h1, hv_eq]
  dsimp [splitGamma44]
  rw [hconj1, hconjX, zorn_one_mul_eq_self, zorn_one_mul_eq_self]
  refine Prod.ext ?_ rfl
  change (-X.1) * u = -(imaginaryLeftMul X u)
  simpa using InfoGeometry.Canonical.ZornClifford.smul_mul' (-1 : ℝ) X.1 u
where
  zorn_one_mul_eq_self (w : CanonicalZorn) :
      InfoGeometry.Canonical.ZornMatrix.mul (1 : CanonicalZorn) w = w := by
    rcases w with ⟨a, b, x, y⟩
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot,
          InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot,
          InfoGeometry.Canonical.ZornMatrix.cross]

/-- Explicit T16 non-commutativity witness for `Module.End ℝ (CompactOctonion ℝ)`
and `Module.End ℝ CanonicalZorn`. -/
theorem octonion_end_noncomm_witnesses :
    (∃ A B : Module.End ℝ (CompactOctonion ℝ), A * B ≠ B * A) ∧
    (∃ A B : Module.End ℝ CanonicalZorn, A * B ≠ B * A) := by
  let x1 : Imaginary := ⟨{ a := 0, b := 0, x := ![1, 0, 0], y := 0 }, add_zero 0⟩
  let x2 : Imaginary := ⟨{ a := 0, b := 0, x := ![0, 1, 0], y := 0 }, add_zero 0⟩
  refine ⟨⟨compactLeftMul (basisVec 1), compactLeftMul (basisVec 2), ?_⟩,
    ⟨imaginaryLeftMul x1, imaginaryLeftMul x2, ?_⟩⟩
  · intro h
    have h1 := congrArg (fun f : Module.End ℝ (CompactOctonion ℝ) => f 1) h
    change CompactOctonion.mul (basisVec 1) (CompactOctonion.mul (basisVec 2) 1) =
      CompactOctonion.mul (basisVec 2) (CompactOctonion.mul (basisVec 1) 1) at h1
    rw [CompactOctonion.mul_one, CompactOctonion.mul_one] at h1
    have h4 := congrArg CompactOctonion.e4 h1
    simp [CompactOctonion.mul, basisVec] at h4
    norm_num at h4
  · intro h
    have h1 := congrArg (fun f : Module.End ℝ CanonicalZorn => f 1) h
    change x1.1 * (x2.1 * 1) = x2.1 * (x1.1 * 1) at h1
    rw [zMul_one_right, zMul_one_right] at h1
    have hy := congrArg (fun z : CanonicalZorn => z.y 2) h1
    simp [x1, x2, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot,
      InfoGeometry.Canonical.ZornMatrix.cross] at hy
    norm_num at hy

end InfoGeometry.Algebra.CompositionSubalgebrasAndOctonionSpinors
