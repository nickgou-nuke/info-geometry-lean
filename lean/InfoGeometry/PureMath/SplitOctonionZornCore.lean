/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.ZornVectorMatrix
import InfoGeometry.Algebra.ZornDerivationBridge
import InfoGeometry.Algebra.ZornAlternativeLaws
import InfoGeometry.Algebra.Zorn.SplitCayleyZeroDivisors
import InfoGeometry.Algebra.Zorn.InnerDerivationG2Closure
import InfoGeometry.Algebra.BaezG2AlternativeDerivations
import InfoGeometry.Canonical.ZornSpinor
import InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge
import InfoGeometry.Orthogonal.O55SplitG2TrialityBridge

/-!
# Split-Octonion Core: Cayley-Dickson Isomorphism, (4,4) Form, Zero Divisors, and Baez-Schafer Identity
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.SplitOctonionZornCore

open scoped BigOperators
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Algebra.Zorn.NativeStanDerivationBilinear
open InfoGeometry.Algebra.Zorn.InnerDerivationG2Closure
open InfoGeometry.Canonical
open InfoGeometry.Orthogonal.O55SplitG2TrialityBridge

/-- Cayley-Dickson split octonions in signature `(4,4)` over `R`. -/
@[ext]
structure SplitOctonionCD (R : Type*) where
  coords : Fin 8 → R

namespace SplitOctonionCD

variable {R : Type*}

section RingOps

variable [Ring R]

def zero : SplitOctonionCD R := ⟨fun _ => 0⟩

def one : SplitOctonionCD R := ⟨![1, 0, 0, 0, 0, 0, 0, 0]⟩

def add (x y : SplitOctonionCD R) : SplitOctonionCD R :=
  ⟨fun i => x.coords i + y.coords i⟩

def neg (x : SplitOctonionCD R) : SplitOctonionCD R :=
  ⟨fun i => -x.coords i⟩

def sub (x y : SplitOctonionCD R) : SplitOctonionCD R :=
  ⟨fun i => x.coords i - y.coords i⟩

def smul (r : R) (x : SplitOctonionCD R) : SplitOctonionCD R :=
  ⟨fun i => r * x.coords i⟩

def basis (i : Fin 8) : SplitOctonionCD R :=
  ⟨fun j => if j = i then 1 else 0⟩

def conj (x : SplitOctonionCD R) : SplitOctonionCD R :=
  ⟨fun i => if i = 0 then x.coords 0 else -x.coords i⟩

instance : Zero (SplitOctonionCD R) := ⟨zero⟩
instance : One (SplitOctonionCD R) := ⟨one⟩
instance : Add (SplitOctonionCD R) := ⟨add⟩
instance : Neg (SplitOctonionCD R) := ⟨neg⟩
instance : Sub (SplitOctonionCD R) := ⟨sub⟩
instance : SMul R (SplitOctonionCD R) := ⟨smul⟩
instance : Inhabited (SplitOctonionCD R) := ⟨zero⟩

@[simp] theorem zero_coords (i : Fin 8) : (0 : SplitOctonionCD R).coords i = 0 := rfl
@[simp] theorem one_coords :
    (1 : SplitOctonionCD R).coords = ![1, 0, 0, 0, 0, 0, 0, 0] := rfl
@[simp] theorem add_coords (x y : SplitOctonionCD R) (i : Fin 8) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : SplitOctonionCD R) (i : Fin 8) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : SplitOctonionCD R) (i : Fin 8) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (r : R) (x : SplitOctonionCD R) (i : Fin 8) :
    (r • x).coords i = r * x.coords i := rfl

private def nsmulCD (n : ℕ) (x : SplitOctonionCD R) : SplitOctonionCD R :=
  Nat.rec 0 (fun _ acc => acc + x) n

private def zsmulCD : ℤ → SplitOctonionCD R → SplitOctonionCD R
  | Int.ofNat n, x => nsmulCD n x
  | Int.negSucc n, x => -(nsmulCD (n + 1) x)

instance : AddCommGroup (SplitOctonionCD R) where
  add := add
  add_assoc x y z := by ext i; simp [_root_.add_assoc]
  zero := zero
  zero_add x := by ext i; simp
  add_zero x := by ext i; simp
  neg := neg
  sub := sub
  sub_eq_add_neg x y := by
    ext i
    change x.coords i - y.coords i = x.coords i + -y.coords i
    exact _root_.sub_eq_add_neg (x.coords i) (y.coords i)
  neg_add_cancel x := by
    ext i
    change -x.coords i + x.coords i = 0
    simp
  nsmul := nsmulCD
  zsmul := zsmulCD
  add_comm x y := by ext i; simp [_root_.add_comm]

instance : Module R (SplitOctonionCD R) where
  smul := smul
  one_smul x := by ext i; simp
  mul_smul r s x := by ext i; simp [_root_.mul_assoc]
  smul_add r x y := by ext i; simp [_root_.left_distrib]
  smul_zero r := by ext i; simp
  add_smul r s x := by ext i; simp [_root_.right_distrib]
  zero_smul x := by ext i; simp

end RingOps

section CommRingOps

variable [CommRing R]

private def quatMul (a b : Fin 4 → R) : Fin 4 → R :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

private def quatConj (a : Fin 4 → R) : Fin 4 → R :=
  ![a 0, -a 1, -a 2, -a 3]

/-- Cayley-Dickson split-octonion product `(a, b) * (c, d) = (a c + d̄ b, d a + b c̄)`. -/
def cdMul (x y : SplitOctonionCD R) : SplitOctonionCD R :=
  let a : Fin 4 → R := fun i => x.coords ⟨i.val, by omega⟩
  let b : Fin 4 → R := fun i => x.coords ⟨i.val + 4, by omega⟩
  let c : Fin 4 → R := fun i => y.coords ⟨i.val, by omega⟩
  let d : Fin 4 → R := fun i => y.coords ⟨i.val + 4, by omega⟩
  let p1 := fun i : Fin 4 => quatMul a c i + quatMul (quatConj d) b i
  let p2 := fun i : Fin 4 => quatMul d a i + quatMul b (quatConj c) i
  ⟨![p1 0, p1 1, p1 2, p1 3, p2 0, p2 1, p2 2, p2 3]⟩

instance : Mul (SplitOctonionCD R) := ⟨cdMul⟩

@[simp] theorem mul_def (x y : SplitOctonionCD R) : x * y = cdMul x y := rfl

def sig44 (i : Fin 8) : R := if i.val < 4 then 1 else -1

def cdBilin44 (x y : SplitOctonionCD R) : R :=
  ∑ i : Fin 8, sig44 i * x.coords i * y.coords i

def cdNorm (x : SplitOctonionCD R) : R :=
  cdBilin44 x x

theorem cd_norm_eq (x : SplitOctonionCD R) :
    cdNorm x =
      (x.coords 0 ^ 2 + x.coords 1 ^ 2 + x.coords 2 ^ 2 + x.coords 3 ^ 2) -
        (x.coords 4 ^ 2 + x.coords 5 ^ 2 + x.coords 6 ^ 2 + x.coords 7 ^ 2) := by
  simp only [cdNorm, cdBilin44, sig44, Fin.sum_univ_eight]
  norm_num
  ring

end CommRingOps

end SplitOctonionCD

section BasisIsomorphism

/-- Signature `(4,4)` bilinear form on `ZornVectorMatrix ℝ`: `⟨X, Y⟩ = (1/2) Tr(X Ȳ)`. -/
noncomputable def zornBilin44 (x y : ZornVectorMatrix ℝ) : ℝ :=
  (1 / 2 : ℝ) * ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.conj y))

/-- Polar bilinear form `Tr(X Ȳ) = 2 ⟨X, Y⟩` over any commutative ring. -/
def zornPolar44 {R : Type*} [CommRing R] (x y : ZornVectorMatrix R) : R :=
  ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.conj y))

theorem zorn_polar44_eq_coord {R : Type*} [CommRing R] (x y : ZornVectorMatrix R) :
    zornPolar44 x y = x.a * y.b + x.b * y.a - ZornVec3.dot x.v y.w - ZornVec3.dot x.w y.v := by
  simp [zornPolar44, ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
    ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem zorn_bilin44_eq_coord (x y : ZornVectorMatrix ℝ) :
    zornBilin44 x y =
      (1 / 2 : ℝ) * (x.a * y.b + x.b * y.a - ZornVec3.dot x.v y.w - ZornVec3.dot x.w y.v) := by
  change (1 / 2 : ℝ) * zornPolar44 x y = _
  rw [zorn_polar44_eq_coord]

theorem zorn_bilin44_symm (x y : ZornVectorMatrix ℝ) :
    zornBilin44 x y = zornBilin44 y x := by
  simp only [zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem zorn_bilin44_self (x : ZornVectorMatrix ℝ) :
    zornBilin44 x x = ZornVectorMatrix.norm x := by
  simp only [zorn_bilin44_eq_coord, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Canonical map `SplitOctonionCD R → ZornVectorMatrix R` preserving `(4,4)` algebra structure. -/
def cdToZorn {R : Type*} [CommRing R] (x : SplitOctonionCD R) : ZornVectorMatrix R :=
  ⟨x.coords 0 + x.coords 4,
   ![-x.coords 1 + x.coords 5, -x.coords 2 + x.coords 6, -x.coords 3 + x.coords 7],
   ![x.coords 1 + x.coords 5, x.coords 2 + x.coords 6, x.coords 3 + x.coords 7],
   x.coords 0 - x.coords 4⟩

/-- Inverse map `ZornVectorMatrix ℝ → SplitOctonionCD ℝ`. -/
noncomputable def zornToCd (z : ZornVectorMatrix ℝ) : SplitOctonionCD ℝ :=
  ⟨![(z.a + z.b) / 2,
     (z.w 0 - z.v 0) / 2,
     (z.w 1 - z.v 1) / 2,
     (z.w 2 - z.v 2) / 2,
     (z.a - z.b) / 2,
     (z.w 0 + z.v 0) / 2,
     (z.w 1 + z.v 1) / 2,
     (z.w 2 + z.v 2) / 2]⟩

@[simp] theorem zorn_to_cd_to_zorn (x : SplitOctonionCD ℝ) : zornToCd (cdToZorn x) = x := by
  ext i
  fin_cases i <;> simp [zornToCd, cdToZorn] <;> ring

@[simp] theorem cd_to_zorn_to_cd (z : ZornVectorMatrix ℝ) : cdToZorn (zornToCd z) = z := by
  ext i
  · simp [cdToZorn, zornToCd]; ring
  · fin_cases i <;> simp [cdToZorn, zornToCd] <;> ring
  · fin_cases i <;> simp [cdToZorn, zornToCd] <;> ring
  · simp [cdToZorn, zornToCd]; ring

/-- Explicit `ℝ`-linear isomorphism between Cayley-Dickson and Zorn split octonions. -/
noncomputable def cdToZornEquiv : SplitOctonionCD ℝ ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun := cdToZorn
  invFun := zornToCd
  left_inv := zorn_to_cd_to_zorn
  right_inv := cd_to_zorn_to_cd
  map_add' x y := by
    ext i
    · simp [cdToZorn]; ring
    · fin_cases i <;> simp [cdToZorn] <;> ring
    · fin_cases i <;> simp [cdToZorn] <;> ring
    · simp [cdToZorn]; ring
  map_smul' r x := by
    ext i
    · simp [cdToZorn]; ring
    · fin_cases i <;> simp [cdToZorn] <;> ring
    · fin_cases i <;> simp [cdToZorn] <;> ring
    · simp [cdToZorn]; ring

@[simp] theorem cd_to_zorn_equiv_apply (x : SplitOctonionCD ℝ) :
    cdToZornEquiv x = cdToZorn x := rfl

theorem cd_to_zorn_one : cdToZornEquiv (1 : SplitOctonionCD ℝ) = ZornVectorMatrix.one := by
  ext i
  · simp [cdToZorn, ZornVectorMatrix.one]
  · fin_cases i <;> simp [cdToZorn, ZornVectorMatrix.one]
  · fin_cases i <;> simp [cdToZorn, ZornVectorMatrix.one]
  · simp [cdToZorn, ZornVectorMatrix.one]

theorem cd_to_zorn_conj (x : SplitOctonionCD ℝ) :
    cdToZornEquiv (SplitOctonionCD.conj x) = ZornVectorMatrix.conj (cdToZornEquiv x) := by
  ext i
  · simp [cdToZorn, SplitOctonionCD.conj, ZornVectorMatrix.conj]; ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.conj, ZornVectorMatrix.conj] <;> ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.conj, ZornVectorMatrix.conj] <;> ring
  · simp [cdToZorn, SplitOctonionCD.conj, ZornVectorMatrix.conj]

theorem cd_to_zorn_mul {R : Type*} [CommRing R] (x y : SplitOctonionCD R) :
    cdToZorn (x * y) = ZornVectorMatrix.mul (cdToZorn x) (cdToZorn y) := by
  ext i
  · simp only [SplitOctonionCD.mul_def, SplitOctonionCD.cdMul, SplitOctonionCD.quatMul,
      SplitOctonionCD.quatConj, cdToZorn, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]
    norm_num
    ring
  · fin_cases i <;>
    · simp only [SplitOctonionCD.mul_def, SplitOctonionCD.cdMul, SplitOctonionCD.quatMul,
        SplitOctonionCD.quatConj, cdToZorn, ZornVectorMatrix.mul, ZornVec3.cross]
      norm_num
      ring
  · fin_cases i <;>
    · simp only [SplitOctonionCD.mul_def, SplitOctonionCD.cdMul, SplitOctonionCD.quatMul,
        SplitOctonionCD.quatConj, cdToZorn, ZornVectorMatrix.mul, ZornVec3.cross]
      norm_num
      ring
  · simp only [SplitOctonionCD.mul_def, SplitOctonionCD.cdMul, SplitOctonionCD.quatMul,
      SplitOctonionCD.quatConj, cdToZorn, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]
    norm_num
    ring

theorem cd_to_zorn_equiv_mul (x y : SplitOctonionCD ℝ) :
    cdToZornEquiv (x * y) = ZornVectorMatrix.mul (cdToZornEquiv x) (cdToZornEquiv y) :=
  cd_to_zorn_mul x y

theorem cd_to_zorn_bilin44 (x y : SplitOctonionCD ℝ) :
    zornBilin44 (cdToZornEquiv x) (cdToZornEquiv y) = SplitOctonionCD.cdBilin44 x y := by
  simp only [zorn_bilin44_eq_coord, cd_to_zorn_equiv_apply, cdToZorn,
    ZornVec3.dot, Fin.sum_univ_three, SplitOctonionCD.cdBilin44, SplitOctonionCD.sig44,
    Fin.sum_univ_eight]
  norm_num
  ring

theorem cd_to_zorn_norm (x : SplitOctonionCD ℝ) :
    ZornVectorMatrix.norm (cdToZornEquiv x) = SplitOctonionCD.cdNorm x := by
  rw [← zorn_bilin44_self]
  exact cd_to_zorn_bilin44 x x

/-- Flat 8-coordinate readout `[a, b, v0, v1, v2, w0, w1, w2]` matching `ZornMatrix.toFinCoord`. -/
def zornToFinCoord (z : ZornVectorMatrix ℝ) : Fin 8 → ℝ :=
  ![z.a, z.b, z.v 0, z.v 1, z.v 2, z.w 0, z.w 1, z.w 2]

theorem zorn_to_fin_coord_eq_canonical (z : ZornVectorMatrix ℝ) :
    zornToFinCoord z = ZornMatrix.toFinCoord ⟨z.a, z.b, z.v, z.w⟩ := rfl

/-- Explicit `8 × 8` change-of-basis matrix `CD → Zorn` in `[a, b, v0, v1, v2, w0, w1, w2]` order. -/
def cdToZornMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1,  0,  0,  0,  1,  0,  0,  0;
     1,  0,  0,  0, -1,  0,  0,  0;
     0, -1,  0,  0,  0,  1,  0,  0;
     0,  0, -1,  0,  0,  0,  1,  0;
     0,  0,  0, -1,  0,  0,  0,  1;
     0,  1,  0,  0,  0,  1,  0,  0;
     0,  0,  1,  0,  0,  0,  1,  0;
     0,  0,  0,  1,  0,  0,  0,  1]

/-- Explicit `8 × 8` inverse matrix `Zorn → CD`. -/
noncomputable def zornToCdMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  !![ 1 / 2,  1 / 2,      0,      0,      0,     0,     0,     0;
          0,      0, -1 / 2,      0,      0, 1 / 2,     0,     0;
          0,      0,      0, -1 / 2,      0,     0, 1 / 2,     0;
          0,      0,      0,      0, -1 / 2,     0,     0, 1 / 2;
      1 / 2, -1 / 2,      0,      0,      0,     0,     0,     0;
          0,      0,  1 / 2,      0,      0, 1 / 2,     0,     0;
          0,      0,      0,  1 / 2,      0,     0, 1 / 2,     0;
          0,      0,      0,      0,  1 / 2,     0,     0, 1 / 2]

theorem cd_to_zorn_matrix_mul_vec (x : SplitOctonionCD ℝ) :
    cdToZornMatrix *ᵥ x.coords = zornToFinCoord (cdToZornEquiv x) := by
  ext i
  fin_cases i <;>
    simp [cdToZornMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      zornToFinCoord, cdToZorn]
  ring

theorem cd_to_zorn_matrix_mul_inv : cdToZornMatrix * zornToCdMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cdToZornMatrix, zornToCdMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    norm_num

theorem zorn_to_cd_matrix_mul : zornToCdMatrix * cdToZornMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cdToZornMatrix, zornToCdMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    norm_num

/-- Closed non-commutativity witness for `Matrix (Fin 8) (Fin 8) ℝ` (Trap T16). -/
def mat8Shift : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem matrix8_noncomm_witness :
    cdToZornMatrix * mat8Shift ≠ mat8Shift * cdToZornMatrix := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [cdToZornMatrix, mat8Shift, Matrix.mul_apply] at h00

/-- Gram matrix of `zornBilin44` in the standard Zorn basis `[E11, E22, U0, U1, U2, V0, V1, V2]`. -/
noncomputable def zornBilin44Gram : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0,     1 / 2,      0,      0,      0,      0,      0,      0;
     1 / 2,     0,      0,      0,      0,      0,      0,      0;
     0,         0,      0,      0,      0, -1 / 2,      0,      0;
     0,         0,      0,      0,      0,      0, -1 / 2,      0;
     0,         0,      0,      0,      0,      0,      0, -1 / 2;
     0,         0, -1 / 2,      0,      0,      0,      0,      0;
     0,         0,      0, -1 / 2,      0,      0,      0,      0;
     0,         0,      0,      0, -1 / 2,      0,      0,      0]

theorem zorn_bilin44_gram_quad (x y : ZornVectorMatrix ℝ) :
    dotProduct (zornToFinCoord x) (zornBilin44Gram *ᵥ zornToFinCoord y) = zornBilin44 x y := by
  simp only [zornBilin44Gram, zornToFinCoord, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]
  norm_num
  ring

/-- Congruence diagonalization of `zornBilin44Gram` to `diag(1, 1, 1, 1, -1, -1, -1, -1)`. -/
theorem zorn_bilin44_gram_diag :
    cdToZornMatrixᵀ * zornBilin44Gram * cdToZornMatrix =
      Matrix.diagonal (SplitOctonionCD.sig44 (R := ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cdToZornMatrix, zornBilin44Gram, SplitOctonionCD.sig44,
      Matrix.mul_apply, Fin.sum_univ_eight] <;>
    norm_num

/-- Explicit eigenvectors of `zornBilin44Gram` showing eigenvalues `+1/2` (×4) and `-1/2` (×4). -/
theorem zorn_bilin44_gram_eigenvalues (k : Fin 8) :
    zornBilin44Gram *ᵥ (fun i => cdToZornMatrix i k) =
      ((SplitOctonionCD.sig44 (R := ℝ) k) / 2) • (fun i => cdToZornMatrix i k) := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [zornBilin44Gram, cdToZornMatrix, SplitOctonionCD.sig44,
      Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
    norm_num

end BasisIsomorphism

section AlgebraicLawsAndZeroDivisors

variable {R : Type*} [CommRing R]

theorem zorn_norm_mul (x y : ZornVectorMatrix R) :
    ZornVectorMatrix.norm (ZornVectorMatrix.mul x y) =
      ZornVectorMatrix.norm x * ZornVectorMatrix.norm y :=
  ZornVectorMatrix.norm_mul x y

theorem zorn_left_alternative_law (x y : ZornVectorMatrix R) :
    ZornVectorMatrix.associator x x y = ZornVectorMatrix.zero :=
  ZornVectorMatrix.associator_left_alternative x y

theorem zorn_right_alternative_law (x y : ZornVectorMatrix R) :
    ZornVectorMatrix.associator x y y = ZornVectorMatrix.zero :=
  ZornVectorMatrix.associator_right_alternative x y

theorem zorn_flexible_law (x y : ZornVectorMatrix R) :
    ZornVectorMatrix.associator x y x = ZornVectorMatrix.zero :=
  ZornVectorMatrix.associator_flexible x y

theorem zorn_middle_moufang (x y z : ZornVectorMatrix R) :
    ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z x) =
      ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x) :=
  ZornVectorMatrix.middle_moufang x y z

theorem zorn_left_moufang (x y z : ZornVectorMatrix R) :
    ZornVectorMatrix.mul z (ZornVectorMatrix.mul x (ZornVectorMatrix.mul z y)) =
      ZornVectorMatrix.mul (ZornVectorMatrix.mul (ZornVectorMatrix.mul z x) z) y :=
  ZornVectorMatrix.left_moufang x y z

theorem zorn_right_moufang (x y z : ZornVectorMatrix R) :
    ZornVectorMatrix.mul (ZornVectorMatrix.mul (ZornVectorMatrix.mul y x) z) x =
      ZornVectorMatrix.mul y (ZornVectorMatrix.mul x (ZornVectorMatrix.mul z x)) :=
  ZornVectorMatrix.right_moufang x y z

theorem zorn_nonassociative_witness [Nontrivial R] :
    ZornVectorMatrix.associator (U 0 : ZornVectorMatrix R) (U 1) (U 2) ≠
      ZornVectorMatrix.zero :=
  ZornVectorMatrix.associator_U_zero_U_one_U_two_ne_zero

theorem e11_ne_zero [Nontrivial R] : (E11 : ZornVectorMatrix R) ≠ ZornVectorMatrix.zero := by
  intro h
  have ha := congrArg ZornVectorMatrix.a h
  simp [E11, ZornVectorMatrix.zero] at ha

theorem e22_ne_zero [Nontrivial R] : (E22 : ZornVectorMatrix R) ≠ ZornVectorMatrix.zero := by
  intro h
  have hb := congrArg ZornVectorMatrix.b h
  simp [E22, ZornVectorMatrix.zero] at hb

theorem u_ne_zero [Nontrivial R] (i : Fin 3) :
    (U i : ZornVectorMatrix R) ≠ ZornVectorMatrix.zero := by
  intro h
  have hv := congrArg (fun z : ZornVectorMatrix R => z.v i) h
  simp [U, ZornVec3.basis, ZornVectorMatrix.zero] at hv

theorem norm_e11_eq_zero : ZornVectorMatrix.norm (E11 : ZornVectorMatrix R) = 0 := by
  simp [ZornVectorMatrix.norm, E11, ZornVec3.dot]

theorem norm_e22_eq_zero : ZornVectorMatrix.norm (E22 : ZornVectorMatrix R) = 0 := by
  simp [ZornVectorMatrix.norm, E22, ZornVec3.dot]

theorem norm_u_eq_zero (i : Fin 3) : ZornVectorMatrix.norm (U i : ZornVectorMatrix R) = 0 := by
  simp [ZornVectorMatrix.norm, U, ZornVec3.dot]

theorem e11_mul_e22_eq_zero :
    ZornVectorMatrix.mul (E11 : ZornVectorMatrix R) E22 = ZornVectorMatrix.zero :=
  ZornVectorMatrix.E11_mul_E22

theorem u_mul_self_eq_zero (i : Fin 3) :
    ZornVectorMatrix.mul (U i : ZornVectorMatrix R) (U i) = ZornVectorMatrix.zero :=
  ZornVectorMatrix.U_mul_self_zero i

/-- Convert `ZornCell ℝ` from `SplitCayleyZeroDivisors` to `ZornVectorMatrix ℝ`. -/
def zornCellToVectorMatrix
    (c : InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell ℝ) : ZornVectorMatrix ℝ :=
  ⟨c.r, ![c.x1, c.x2, c.x3], ![c.y1, c.y2, c.y3], c.s⟩

theorem zorn_cell_to_vector_matrix_mul
    (c₁ c₂ : InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell ℝ) :
    zornCellToVectorMatrix (c₁ * c₂) =
      ZornVectorMatrix.mul (zornCellToVectorMatrix c₁) (zornCellToVectorMatrix c₂) := by
  rcases c₁ with ⟨r₁, s₁, x₁, x₂, x₃, y₁, y₂, y₃⟩
  rcases c₂ with ⟨r₂, s₂, u₁, u₂, u₃, v₁, v₂, v₃⟩
  ext i
  · simp only [zornCellToVectorMatrix, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    change r₁ * r₂ + (x₁ * v₁ + x₂ * v₂ + x₃ * v₃) = _
    simp
  · fin_cases i <;>
    · simp only [zornCellToVectorMatrix, ZornVectorMatrix.mul, ZornVec3.cross]
      simp [InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell.mulZ,
        HMul.hMul, Mul.mul]
  · fin_cases i <;>
    · simp only [zornCellToVectorMatrix, ZornVectorMatrix.mul, ZornVec3.cross]
      simp [InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell.mulZ,
        HMul.hMul, Mul.mul]
  · simp only [zornCellToVectorMatrix, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    change (y₁ * u₁ + y₂ * u₂ + y₃ * u₃) + s₁ * s₂ = _
    simp

theorem dplus_mul_dminus_eq_zero :
    ZornVectorMatrix.mul
        (zornCellToVectorMatrix InfoGeometry.Algebra.Zorn.SplitCayleyZeroDivisors.Dplus)
        (zornCellToVectorMatrix InfoGeometry.Algebra.Zorn.SplitCayleyZeroDivisors.Dminus) =
      ZornVectorMatrix.zero := by
  rw [← zorn_cell_to_vector_matrix_mul,
    InfoGeometry.Algebra.Zorn.SplitCayleyZeroDivisors.Dplus_Dminus]
  ext i
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

theorem zero_divisor_isotropic_on_zorn (x y : ZornVectorMatrix ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hmul : ZornVectorMatrix.mul x y = 0) :
    ZornVectorMatrix.norm x = 0 ∧ ZornVectorMatrix.norm y = 0 :=
  InfoGeometry.Algebra.ManivelG2.zero_divisor_both_isotropic
    zornCompositionAlgebra x y hmul hx hy

end AlgebraicLawsAndZeroDivisors

section Flag1BaezSchafer

variable {R : Type*} [CommRing R]

/-- Algebraic commutator `[a, b] = a * b - b * a` on `ZornVectorMatrix R`. -/
noncomputable def zornCommutator (a b : ZornVectorMatrix R) : ZornVectorMatrix R :=
  a * b - b * a

/-- Algebraic associator `[a, b, c] = (a * b) * c - a * (b * c)` on `ZornVectorMatrix R`. -/
noncomputable def zornAssociator (a b c : ZornVectorMatrix R) : ZornVectorMatrix R :=
  (a * b) * c - a * (b * c)

/-- Baez formula `D_{a,b}(c) = [[a, b], c] - 3 * [a, b, c]` as a linear map. -/
noncomputable def baezDerOp (a b : ZornVectorMatrix R) :
    ZornVectorMatrix R →ₗ[R] ZornVectorMatrix R where
  toFun c := zornCommutator (zornCommutator a b) c - (3 : R) • zornAssociator a b c
  map_add' c₁ c₂ := by
    simp only [zornCommutator, zornAssociator, _root_.mul_add, _root_.add_mul]
    have hsmul : (3 : R) • (a * b * c₁ + a * b * c₂ - (a * (b * c₁) + a * (b * c₂))) =
        (3 : R) • (a * b * c₁ - a * (b * c₁)) + (3 : R) • (a * b * c₂ - a * (b * c₂)) := by
      rw [← _root_.smul_add]
      congr 1
      abel
    rw [hsmul]
    abel
  map_smul' r c := by
    simp only [zornCommutator, zornAssociator, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_comm (3 : R) r]
    rfl

/-- Schafer inner derivation `([L_a, L_b] + [L_a, R_b] + [R_a, R_b])` on `ZornVectorMatrix R`. -/
noncomputable def schaferDerOp (a b : ZornVectorMatrix R) :
    ZornVectorMatrix R →ₗ[R] ZornVectorMatrix R :=
  stanDerMap (R := R) a b

/-- Flag 1 exact `+1` identity: `[[a, b], c] - 3 * [a, b, c] = ([L_a, L_b] + [L_a, R_b] + [R_a, R_b]) c`. -/
theorem baez_eq_schafer_on_zorn (a b c : ZornVectorMatrix R) :
    baezDerOp a b c = schaferDerOp a b c := by
  change zornCommutator (zornCommutator a b) c - (3 : R) • zornAssociator a b c =
    stanDerMap (R := R) a b c
  rw [stanDerMap_apply_normal_form (R := R) zorn_left_alternative zorn_right_alternative a b c]
  dsimp only [zornCommutator, zornAssociator]
  congr 1
  change (3 : R) • ((a * b) * c - a * (b * c)) = (3 : ℕ) • _root_.associator a b c
  rw [show (3 : R) = ((3 : ℕ) : R) by norm_num, Nat.cast_smul_eq_nsmul]
  rfl

theorem baez_der_op_leibniz (a b x y : ZornVectorMatrix R) :
    baezDerOp a b (x * y) = baezDerOp a b x * y + x * baezDerOp a b y := by
  rw [baez_eq_schafer_on_zorn, baez_eq_schafer_on_zorn, baez_eq_schafer_on_zorn]
  exact stanDerMap_isLeibniz (R := R) zorn_left_alternative zorn_right_alternative a b x y

/-- Bundled `ZornVectorMatrix.Derivation` built from `baezDerOp`. -/
noncomputable def baezZornDerivation (a b : ZornVectorMatrix R) :
    ZornVectorMatrix.Derivation (R := R) where
  toFun c := baezDerOp a b c
  map_add' x y := (baezDerOp a b).map_add x y
  map_smul' r x := (baezDerOp a b).map_smul r x
  map_mul' x y := baez_der_op_leibniz a b x y

theorem baez_zorn_derivation_eq_inner (a b : ZornVectorMatrix ℝ) :
    baezZornDerivation a b = innerDerivation a b := by
  apply ZornVectorMatrix.Derivation.ext
  intro c
  change baezDerOp a b c = innerDerivation a b c
  rw [baez_eq_schafer_on_zorn]
  rfl

theorem baez_zorn_derivation_span_eq_top :
    Submodule.span ℝ
        (Set.range (fun p : ZornVectorMatrix ℝ × ZornVectorMatrix ℝ =>
          baezZornDerivation p.1 p.2)) = ⊤ := by
  have hr :
      Set.range (fun p : ZornVectorMatrix ℝ × ZornVectorMatrix ℝ =>
          baezZornDerivation p.1 p.2) =
        Set.range (fun p : ZornVectorMatrix ℝ × ZornVectorMatrix ℝ =>
          innerDerivation p.1 p.2) := by
    ext D
    simp [baez_zorn_derivation_eq_inner]
  rw [hr]
  exact innerDerivationSpan_eq_top

theorem baez_zorn_derivation_span_finrank :
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (fun p : ZornVectorMatrix ℝ × ZornVectorMatrix ℝ =>
          baezZornDerivation p.1 p.2))) = 14 := by
  rw [baez_zorn_derivation_span_eq_top]
  simpa using nativeDerivation_finrank

private theorem u012_comm_comm_a :
    (zornCommutator (zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1)) (U 2)).a = -2 := by
  have h01 : zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1) = (2 : ℝ) • V 2 := by
    change ZornVectorMatrix.commutator (U 0 : ZornVectorMatrix ℝ) (U 1) = _
    rw [ZornVectorMatrix.commutator_U_U]
    ext i
    · simp [ZornVectorMatrix.offDiagonal, V]
    · fin_cases i <;> simp [ZornVectorMatrix.offDiagonal, V]
    · fin_cases i <;>
        simp [ZornVectorMatrix.offDiagonal, V, ZornVec3.cross, ZornVec3.basis]
    · simp [ZornVectorMatrix.offDiagonal, V]
  rw [h01]
  have hsmul : zornCommutator ((2 : ℝ) • V 2) (U 2 : ZornVectorMatrix ℝ) =
      (2 : ℝ) • zornCommutator (V 2) (U 2) := by
    simp only [zornCommutator, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hsmul]
  have hv2u2 : zornCommutator (V 2 : ZornVectorMatrix ℝ) (U 2) =
      ZornVectorMatrix.diagonal (-1) 1 := by
    change ZornVectorMatrix.commutator (V 2 : ZornVectorMatrix ℝ) (U 2) = _
    exact ZornVectorMatrix.commutator_V_U_self 2
  rw [hv2u2]
  change (2 : ℝ) * (ZornVectorMatrix.diagonal (-1 : ℝ) 1).a = -2
  simp [ZornVectorMatrix.diagonal]

private theorem u012_assoc_a :
    (zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a = -1 := by
  have h : zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2) =
      ZornVectorMatrix.sub E22 E11 := by
    change ZornVectorMatrix.associator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2) = _
    exact ZornVectorMatrix.associator_U_zero_U_one_U_two
  rw [h]
  simp [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg, E22, E11]

private theorem baez_u012_a :
    (baezDerOp (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a = 1 := by
  change (zornCommutator (zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1)) (U 2) -
      (3 : ℝ) • zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a = 1
  rw [show (zornCommutator (zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1)) (U 2) -
      (3 : ℝ) • zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a =
      (zornCommutator (zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1)) (U 2)).a -
        3 * (zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a by rfl]
  rw [u012_comm_comm_a, u012_assoc_a]
  norm_num

/-- Refutation of the sign-flipped Flag 1 claim (`baezDerOp ≠ -schaferDerOp`). -/
theorem baez_ne_neg_schafer_witness :
    ∃ a b c : ZornVectorMatrix ℝ, baezDerOp a b c ≠ -(schaferDerOp a b c) := by
  refine ⟨U 0, U 1, U 2, ?_⟩
  rw [← baez_eq_schafer_on_zorn]
  intro h
  have ha := congrArg ZornVectorMatrix.a h
  change (baezDerOp (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a =
    -(baezDerOp (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a at ha
  rw [baez_u012_a] at ha
  norm_num at ha

/-- Refutation of the omitted-3 Flag 1 claim (`[[a,b], c] - [a,b,c] ≠ schaferDerOp a b c`). -/
theorem baez_omitted_three_ne_schafer_witness :
    ∃ a b c : ZornVectorMatrix ℝ,
      zornCommutator (zornCommutator a b) c - zornAssociator a b c ≠ schaferDerOp a b c := by
  refine ⟨U 0, U 1, U 2, ?_⟩
  rw [← baez_eq_schafer_on_zorn]
  intro h
  have ha := congrArg ZornVectorMatrix.a h
  change (zornCommutator (zornCommutator (U 0 : ZornVectorMatrix ℝ) (U 1)) (U 2)).a -
      (zornAssociator (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a =
    (baezDerOp (U 0 : ZornVectorMatrix ℝ) (U 1) (U 2)).a at ha
  rw [u012_comm_comm_a, u012_assoc_a, baez_u012_a] at ha
  norm_num at ha

end Flag1BaezSchafer

section DoubleSheetReferenceBridge

open InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge

/-- Linear coordinate map from the doubled-sheet `SplitOctonion ℝ` to `ZornVectorMatrix ℝ`. -/
def doubleSheetSplitOctToZorn
    (x : InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion ℝ) :
    ZornVectorMatrix ℝ :=
  ⟨x.a, ![x.u.x1, x.u.x2, x.u.x3], ![x.v.x1, x.v.x2, x.v.x3], x.b⟩

theorem double_sheet_plus_to_zorn (u : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    doubleSheetSplitOctToZorn (sheetPlus u) =
      ZornVectorMatrix.offDiagonal ![u.x1, u.x2, u.x3] 0 := by
  ext i
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

theorem double_sheet_minus_to_zorn (v : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    doubleSheetSplitOctToZorn (sheetMinus v) =
      ZornVectorMatrix.offDiagonal 0 ![v.x1, v.x2, v.x3] := by
  ext i
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

theorem doubled_to_zorn_off_diagonal (z : H3) :
    doubleSheetSplitOctToZorn (doubledToSplitOctonion z) =
      ZornVectorMatrix.offDiagonal
        ![WithLp.fst z 0, WithLp.fst z 1, WithLp.fst z 2]
        ![WithLp.snd z 0, WithLp.snd z 1, WithLp.snd z 2] := by
  ext i
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

theorem double_sheet_plus_norm_zero (u : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    ZornVectorMatrix.norm (doubleSheetSplitOctToZorn (sheetPlus u)) = 0 := by
  rw [double_sheet_plus_to_zorn]
  simp [ZornVectorMatrix.norm, ZornVectorMatrix.offDiagonal, ZornVec3.dot]

theorem double_sheet_minus_norm_zero (v : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    ZornVectorMatrix.norm (doubleSheetSplitOctToZorn (sheetMinus v)) = 0 := by
  rw [double_sheet_minus_to_zorn]
  simp [ZornVectorMatrix.norm, ZornVectorMatrix.offDiagonal, ZornVec3.dot]

end DoubleSheetReferenceBridge

end InfoGeometry.PureMath.SplitOctonionZornCore
