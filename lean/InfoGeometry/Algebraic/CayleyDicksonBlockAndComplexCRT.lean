/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace InfoGeometry.Algebraic.CayleyDicksonBlockAndComplexCRT

section ComplexRealificationAndKaratsuba

variable {R : Type*} [Ring R] {n : ℕ}

def complexRealBlock (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) R) :=
  !![A, -B; B, A]

theorem complexRealBlock_mul (A B C D : Matrix (Fin n) (Fin n) R) :
    complexRealBlock A B * complexRealBlock C D =
      complexRealBlock (A * C - B * D) (A * D + B * C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexRealBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | noncomm_ring | abel

theorem karatsuba_complex_mul (A B C D : Matrix (Fin n) (Fin n) R) :
    let P1 := A * C
    let P2 := B * D
    let P3 := (A + B) * (C + D)
    (P1 - P2 = A * C - B * D) ∧ (P3 - P1 - P2 = A * D + B * C) := by
  intro P1 P2 P3
  refine ⟨rfl, ?_⟩
  dsimp [P1, P2, P3]
  noncomm_ring

def matI2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def matJ2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem mat2_noncomm_witness_block : matI2 * matJ2 ≠ matJ2 * matI2 := by decide

end ComplexRealificationAndKaratsuba

section CayleyDicksonTower

@[ext]
structure CDPair (A : Type*) where
  lo : A
  hi : A
  deriving DecidableEq, Repr, Inhabited

class HasConj (A : Type*) where
  conj : A → A

instance : HasConj ℤ where
  conj x := x

instance {A : Type*} [Neg A] [HasConj A] : HasConj (CDPair A) where
  conj x := ⟨HasConj.conj x.lo, -x.hi⟩

def cdAdd {A : Type*} [Add A] (x y : CDPair A) : CDPair A :=
  ⟨x.lo + y.lo, x.hi + y.hi⟩

def cdSub {A : Type*} [Sub A] (x y : CDPair A) : CDPair A :=
  ⟨x.lo - y.lo, x.hi - y.hi⟩

def cdNeg {A : Type*} [Neg A] (x : CDPair A) : CDPair A :=
  ⟨-x.lo, -x.hi⟩

instance {A : Type*} [Add A] : Add (CDPair A) := ⟨cdAdd⟩
instance {A : Type*} [Sub A] : Sub (CDPair A) := ⟨cdSub⟩
instance {A : Type*} [Neg A] : Neg (CDPair A) := ⟨cdNeg⟩

def cdMul {A : Type*} [Add A] [Sub A] [Mul A] [HasConj A]
    (γ : A) (x y : CDPair A) : CDPair A :=
  ⟨x.lo * y.lo + γ * (HasConj.conj y.hi * x.hi),
   y.hi * x.lo + x.hi * HasConj.conj y.lo⟩

abbrev CInt := CDPair ℤ
abbrev HInt := CDPair CInt
abbrev OInt := CDPair HInt

def cMul (x y : CInt) : CInt := cdMul (-1 : ℤ) x y
instance : Mul CInt := ⟨cMul⟩
instance : Zero CInt := ⟨⟨0, 0⟩⟩
instance : One CInt := ⟨⟨1, 0⟩⟩
instance : NatCast CInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast CInt := ⟨fun z => ⟨z, 0⟩⟩

def hMul (x y : HInt) : HInt := cdMul (⟨-1, 0⟩ : CInt) x y
def hSplitMul (x y : HInt) : HInt := cdMul (⟨1, 0⟩ : CInt) x y
instance : Mul HInt := ⟨hMul⟩

def oMul (x y : OInt) : OInt := cdMul ⟨⟨-1, 0⟩, ⟨0, 0⟩⟩ x y
def oSplitMul (x y : OInt) : OInt := cdMul ⟨⟨1, 0⟩, ⟨0, 0⟩⟩ x y

private lemma cAdd_lo (x y : CInt) : (x + y).lo = x.lo + y.lo := rfl
private lemma cAdd_hi (x y : CInt) : (x + y).hi = x.hi + y.hi := rfl
private lemma cSub_lo (x y : CInt) : (x - y).lo = x.lo - y.lo := rfl
private lemma cSub_hi (x y : CInt) : (x - y).hi = x.hi - y.hi := rfl
private lemma cNeg_lo (x : CInt) : (-x).lo = -x.lo := rfl
private lemma cNeg_hi (x : CInt) : (-x).hi = -x.hi := rfl
private lemma cZero_lo : (0 : CInt).lo = 0 := rfl
private lemma cZero_hi : (0 : CInt).hi = 0 := rfl
private lemma cOne_lo : (1 : CInt).lo = 1 := rfl
private lemma cOne_hi : (1 : CInt).hi = 0 := rfl

private lemma cMul_lo (x y : CInt) : (x * y).lo = x.lo * y.lo - y.hi * x.hi := by
  change x.lo * y.lo + (-1 : ℤ) * (y.hi * x.hi) = x.lo * y.lo - y.hi * x.hi
  ring

private lemma cMul_hi (x y : CInt) : (x * y).hi = y.hi * x.lo + x.hi * y.lo := rfl

instance : CommRing CInt where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp only [cAdd_lo, cAdd_hi] <;> ring
  zero := 0
  zero_add a := by ext <;> simp only [cAdd_lo, cAdd_hi, cZero_lo, cZero_hi] <;> ring
  add_zero a := by ext <;> simp only [cAdd_lo, cAdd_hi, cZero_lo, cZero_hi] <;> ring
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp only [cSub_lo, cSub_hi, cAdd_lo, cAdd_hi, cNeg_lo, cNeg_hi] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp only [cAdd_lo, cAdd_hi, cNeg_lo, cNeg_hi, cZero_lo, cZero_hi] <;> ring
  add_comm a b := by ext <;> simp only [cAdd_lo, cAdd_hi] <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp only [cMul_lo, cMul_hi, cAdd_lo, cAdd_hi] <;> ring
  right_distrib a b c := by ext <;> simp only [cMul_lo, cMul_hi, cAdd_lo, cAdd_hi] <;> ring
  zero_mul a := by ext <;> simp only [cMul_lo, cMul_hi, cZero_lo, cZero_hi] <;> ring
  mul_zero a := by ext <;> simp only [cMul_lo, cMul_hi, cZero_lo, cZero_hi] <;> ring
  mul_assoc a b c := by ext <;> simp only [cMul_lo, cMul_hi] <;> ring
  one := 1
  one_mul a := by ext <;> simp only [cMul_lo, cMul_hi, cOne_lo, cOne_hi] <;> ring
  mul_one a := by ext <;> simp only [cMul_lo, cMul_hi, cOne_lo, cOne_hi] <;> ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); rfl
    · rfl
  mul_comm a b := by ext <;> simp only [cMul_lo, cMul_hi] <;> ring

theorem cMul_assoc (x y z : CInt) : (x * y) * z = x * (y * z) := by
  ext <;> simp [cMul_lo, cMul_hi] <;> ring

def hToMat2 (q : HInt) : Matrix (Fin 2) (Fin 2) CInt :=
  !![q.lo, q.hi; -HasConj.conj q.hi, HasConj.conj q.lo]

def hSplitToMat2 (q : HInt) : Matrix (Fin 2) (Fin 2) CInt :=
  !![q.lo, q.hi; HasConj.conj q.hi, HasConj.conj q.lo]

private lemma cConj_mul (a b : CInt) :
    HasConj.conj (a * b) = HasConj.conj b * HasConj.conj a := by
  ext <;> simp [HasConj.conj, cMul_lo, cMul_hi] <;> ring

private lemma cMul_comm (a b : CInt) : a * b = b * a := by
  ext <;> simp [cMul_lo, cMul_hi] <;> ring

theorem hToMat2_mul (x y : HInt) :
    hToMat2 (hMul x y) = hToMat2 x * hToMat2 y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hToMat2, hMul, cdMul, Matrix.mul_apply, Fin.sum_univ_two,
      HasConj.conj, cAdd_lo, cAdd_hi, cSub_lo, cSub_hi, cNeg_lo, cNeg_hi, cMul_lo, cMul_hi] <;>
    ring

theorem hSplitToMat2_mul (x y : HInt) :
    hSplitToMat2 (hSplitMul x y) = hSplitToMat2 x * hSplitToMat2 y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hSplitToMat2, hSplitMul, cdMul, Matrix.mul_apply, Fin.sum_univ_two,
      HasConj.conj, cAdd_lo, cAdd_hi, cSub_lo, cSub_hi, cNeg_lo, cNeg_hi, cMul_lo, cMul_hi] <;>
    ring

def matC01 : Matrix (Fin 2) (Fin 2) CInt := !![⟨0, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩]
def matC10 : Matrix (Fin 2) (Fin 2) CInt := !![⟨0, 0⟩, ⟨0, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩]

theorem mat2C_noncomm_witness : matC01 * matC10 ≠ matC10 * matC01 := by decide

theorem hMul_noncommutative :
    let i : HInt := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
    let j : HInt := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
    hMul i j ≠ hMul j i := by
  decide

theorem oMul_nonassociative :
    let e1 : OInt := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
    let e2 : OInt := ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
    let e4 : OInt := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩
    oMul (oMul e1 e2) e4 ≠ oMul e1 (oMul e2 e4) := by
  decide

theorem oSplitMul_nonassociative :
    let e1 : OInt := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
    let e2 : OInt := ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
    let e4 : OInt := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩
    oSplitMul (oSplitMul e1 e2) e4 ≠ oSplitMul e1 (oSplitMul e2 e4) := by
  decide

end CayleyDicksonTower

end InfoGeometry.Algebraic.CayleyDicksonBlockAndComplexCRT
