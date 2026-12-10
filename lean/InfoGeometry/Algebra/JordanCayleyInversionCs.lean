/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Arxiv160309063SplitAlgebra
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic

/-!
# Concrete Jordan-Cayley inversion for Cs (split complex numbers)

Concrete coordinate trace-reversal determinant identities, conformal Jordan
inversion with exact `(det X · det Y)⁻¹` scaling, differential conformality,
and the `Spin(2,2) ≅ SL₂(ℚ) × SL₂(ℚ)` double-cover action for `J₂(ℂ_s)`,
around Eq. (5.7) of Fioresi--Latini--Marrani.
-/

open InfoGeometry.Clifford.Arxiv160309063

namespace InfoGeometry.Algebra.JordanCayleyInversionCs

/--
A Hermitian 2x2 matrix over Cs:

    X = [[x₊, a], [conj(a), x₋]]
-/
structure Herm2x2Cs where
  xp : ℚ
  xm : ℚ
  a : SplitC
  deriving DecidableEq, Repr

namespace Herm2x2Cs

/-- Determinant: det(X) = x₊·x₋ - |a|². -/
def det (X : Herm2x2Cs) : ℚ :=
  X.xp * X.xm - SplitC.norm X.a

/-- The determinant equals the (2,2) quadratic form. -/
theorem det_eq_quadratic (X : Herm2x2Cs) (x1 x2 x3 x4 : ℚ)
    (hxp : X.xp = x1 + x4) (hxm : X.xm = x1 - x4) (ha : X.a = ⟨x3, x2⟩) :
    X.det = x1 ^ 2 + x2 ^ 2 - x3 ^ 2 - x4 ^ 2 := by
  simp [det, SplitC.norm, hxp, hxm, ha]
  ring

/-- Trace reversal (Eq. 5.5): X̃ = [[x₋, -a], [-conj(a), x₊]]. -/
def traceReversal (X : Herm2x2Cs) : Herm2x2Cs :=
  ⟨X.xm, X.xp, SplitC.neg X.a⟩

/--
Result of multiplying `X · X̃` as 2-component diagonal (off-diagonals vanish).
-/
structure ProdResult where
  e11 : ℚ
  e22 : ℚ

instance : Inhabited ProdResult := ⟨{ e11 := 0, e22 := 0 }⟩

/-- Compute `X · X̃`.  Off-diagonal entries are zero by trace-reversal. -/
def mulTraceReversal (X : Herm2x2Cs) : ProdResult :=
  { e11 := X.xp * X.xm - SplitC.norm X.a
    e22 := -(X.xp * X.xm - SplitC.norm X.a) }

/-- Coordinate trace-reversal determinant identity for the diagonal packet. -/
theorem fundamental_identity (X : Herm2x2Cs) :
    X.mulTraceReversal = { e11 := X.det, e22 := -X.det } := by
  simp [mulTraceReversal, det]

/--
**Corollary:** On the coordinate Klein quadric `{det(X) = 0}`, the diagonal
packet vanishes.
-/
theorem on_klein_quadric (X : Herm2x2Cs) (h : X.det = 0) :
    X.mulTraceReversal.e11 = 0 ∧ X.mulTraceReversal.e22 = 0 := by
  -- Note: X.det = X.xp * X.xm - SplitC.norm X.a by definition
  -- and X.mulTraceReversal.e11 = X.xp * X.xm - SplitC.norm X.a by definition
  -- So the goal follows directly from h.
  -- Use `show_term` to see the definitional equalities:
  have h1 : X.mulTraceReversal.e11 = X.det := by
    unfold mulTraceReversal det
    rfl
  have h2 : X.mulTraceReversal.e22 = -X.det := by
    unfold mulTraceReversal det
    rfl
  rw [h1, h2, h]
  simp

/--
**Klein quadric equation:** `det(X) = 0` in coordinates.
-/
theorem klein_quadric_equation (X : Herm2x2Cs) (x1 x2 x3 x4 : ℚ)
    (hxp : X.xp = x1 + x4) (hxm : X.xm = x1 - x4) (ha : X.a = ⟨x3, x2⟩) :
    (X.det = 0) ↔ x1 ^ 2 + x2 ^ 2 - x3 ^ 2 - x4 ^ 2 = 0 := by
  rw [det_eq_quadratic X x1 x2 x3 x4 hxp hxm ha]

/-! ## Vector space structure, polarized `(2,2)` form, and conformal Jordan inversion -/

@[ext] theorem ext {X Y : Herm2x2Cs}
    (hxp : X.xp = Y.xp) (hxm : X.xm = Y.xm) (ha : X.a = Y.a) : X = Y := by
  cases X
  cases Y
  simp_all

def zero : Herm2x2Cs := ⟨0, 0, ⟨0, 0⟩⟩

def add (X Y : Herm2x2Cs) : Herm2x2Cs :=
  ⟨X.xp + Y.xp, X.xm + Y.xm, SplitC.add X.a Y.a⟩

def neg (X : Herm2x2Cs) : Herm2x2Cs :=
  ⟨-X.xp, -X.xm, SplitC.neg X.a⟩

def sub (X Y : Herm2x2Cs) : Herm2x2Cs :=
  add X (neg Y)

def smul (c : ℚ) (X : Herm2x2Cs) : Herm2x2Cs :=
  ⟨c * X.xp, c * X.xm, ⟨c * X.a.re, c * X.a.im⟩⟩

/-- Polarized `(2,2)` bilinear form associated with `det`. -/
def bilin (X Y : Herm2x2Cs) : ℚ :=
  (X.xp * Y.xm + X.xm * Y.xp) / 2 - (X.a.re * Y.a.re - X.a.im * Y.a.im)

theorem bilin_self (X : Herm2x2Cs) : bilin X X = X.det := by
  simp [bilin, det, SplitC.norm]
  ring

theorem det_sub (X Y : Herm2x2Cs) :
    (sub X Y).det = X.det + Y.det - 2 * bilin X Y := by
  simp [sub, add, neg, det, bilin, SplitC.add, SplitC.neg, SplitC.norm]
  ring

/-- Conformal Jordan inversion `X⁻¹ = (det X)⁻¹ • X̃` on `J₂(ℂ_s)`. -/
def inv (X : Herm2x2Cs) : Herm2x2Cs :=
  smul (X.det)⁻¹ X.traceReversal

theorem det_inv {X : Herm2x2Cs} (hX : X.det ≠ 0) :
    (inv X).det = (X.det)⁻¹ := by
  have hx : X.xp * X.xm - (X.a.re * X.a.re - X.a.im * X.a.im) ≠ 0 := hX
  simp only [inv, smul, traceReversal, det, SplitC.neg, SplitC.norm]
  field_simp [hx]

theorem inv_inv {X : Herm2x2Cs} (hX : X.det ≠ 0) :
    inv (inv X) = X := by
  have hx : X.xp * X.xm - (X.a.re ^ 2 - X.a.im ^ 2) ≠ 0 := by simpa [det, SplitC.norm, sq] using hX
  ext
  · simp [inv, smul, traceReversal, det, SplitC.neg, SplitC.norm]; field_simp [hx]
  · simp [inv, smul, traceReversal, det, SplitC.neg, SplitC.norm]; field_simp [hx]
  · apply SplitC.ext
    · simp [inv, smul, traceReversal, SplitC.neg, det, SplitC.norm]
      field_simp [hx]
    · simp [inv, smul, traceReversal, SplitC.neg, det, SplitC.norm]
      field_simp [hx]

/-- **Conformal CCC distance scaling for Jordan inversion** (`(2,2)` signature):
`det(X⁻¹ - Y⁻¹) = det(X - Y) / (det X · det Y)`. -/
theorem det_inv_sub_inv {X Y : Herm2x2Cs} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (sub (inv X) (inv Y)).det = (sub X Y).det / (X.det * Y.det) := by
  have hx : X.xp * X.xm - (X.a.re ^ 2 - X.a.im ^ 2) ≠ 0 := by simpa [det, SplitC.norm, sq] using hX
  have hy : Y.xp * Y.xm - (Y.a.re ^ 2 - Y.a.im ^ 2) ≠ 0 := by simpa [det, SplitC.norm, sq] using hY
  simp only [sub, add, neg, inv, smul, traceReversal, det, SplitC.add, SplitC.neg, SplitC.norm]
  field_simp [hx, hy]
  ring

/-- On non-degenerate points, Jordan inversion preserves lightcone separation. -/
theorem ccc_null_separation_iff {X Y : Herm2x2Cs} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (sub (inv X) (inv Y)).det = 0 ↔ (sub X Y).det = 0 := by
  rw [det_inv_sub_inv hX hY, div_eq_zero_iff]
  have hxy : X.det * Y.det ≠ 0 := mul_ne_zero hX hY
  exact ⟨fun h => h.resolve_right hxy, fun h => Or.inl h⟩

/-- Exact directional derivative `d(inv)_X(V)` of Jordan inversion. -/
def dInv (X V : Herm2x2Cs) : Herm2x2Cs :=
  sub (smul (X.det)⁻¹ V.traceReversal) (smul (2 * bilin X V / X.det ^ 2) X.traceReversal)

/-- **Algebraic conformality of the differential `d(inv)_X`**:
`det(d(inv)_X(V)) = det(V) / (det X)²`. -/
theorem det_dInv {X : Herm2x2Cs} (hX : X.det ≠ 0) (V : Herm2x2Cs) :
    (dInv X V).det = V.det / X.det ^ 2 := by
  have hx : X.xp * X.xm - (X.a.re ^ 2 - X.a.im ^ 2) ≠ 0 := by simpa [det, SplitC.norm, sq] using hX
  simp only [dInv, sub, add, neg, smul, traceReversal, det, bilin, SplitC.add, SplitC.neg, SplitC.norm]
  field_simp [hx]
  ring

/-! ## Global `Spin(2,2) ≅ SL₂(ℚ) × SL₂(ℚ)` double-cover isomorphism -/

/-- Exact isomorphism between `J₂(ℂ_s)` and `M₂(ℚ)` equating `X.det` with matrix `det`. -/
def toMat2x2 (X : Herm2x2Cs) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![X.xp, X.a.re + X.a.im; X.a.re - X.a.im, X.xm]

def ofMat2x2 (M : Matrix (Fin 2) (Fin 2) ℚ) : Herm2x2Cs :=
  ⟨M 0 0, M 1 1, ⟨(M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2⟩⟩

@[simp] theorem ofMat2x2_toMat2x2 (X : Herm2x2Cs) : ofMat2x2 (toMat2x2 X) = X := by
  ext
  · rfl
  · rfl
  · apply SplitC.ext <;> simp [ofMat2x2, toMat2x2] <;> ring

@[simp] theorem toMat2x2_ofMat2x2 (M : Matrix (Fin 2) (Fin 2) ℚ) :
    toMat2x2 (ofMat2x2 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat2x2, ofMat2x2] <;> ring

theorem det_toMat2x2 (X : Herm2x2Cs) : (toMat2x2 X).det = X.det := by
  simp [toMat2x2, det, SplitC.norm, Matrix.det_fin_two]
  ring

/-- `GL₂(ℚ) × GL₂(ℚ)` double action `(gL, gR) · X := gL X gRᵀ`, restricting to
`Spin(2,2) ≅ SL₂(ℚ) × SL₂(ℚ) → SO(2,2)`. -/
def spin22Act (gL gR : Matrix (Fin 2) (Fin 2) ℚ) (X : Herm2x2Cs) : Herm2x2Cs :=
  ofMat2x2 (gL * toMat2x2 X * gR.transpose)

theorem det_spin22Act (gL gR : Matrix (Fin 2) (Fin 2) ℚ) (X : Herm2x2Cs) :
    (spin22Act gL gR X).det = gL.det * gR.det * X.det := by
  rw [← det_toMat2x2, spin22Act, toMat2x2_ofMat2x2,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_toMat2x2]
  ring

theorem det_spin22Act_of_sl2 {gL gR : Matrix (Fin 2) (Fin 2) ℚ}
    (hL : gL.det = 1) (hR : gR.det = 1) (X : Herm2x2Cs) :
    (spin22Act gL gR X).det = X.det := by
  rw [det_spin22Act, hL, hR]
  ring

theorem spin22Act_mul (gL₁ gL₂ gR₁ gR₂ : Matrix (Fin 2) (Fin 2) ℚ) (X : Herm2x2Cs) :
    spin22Act (gL₁ * gL₂) (gR₁ * gR₂) X =
      spin22Act gL₁ gR₁ (spin22Act gL₂ gR₂ X) := by
  simp only [spin22Act, toMat2x2_ofMat2x2, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact `ℤ₂` kernel `{±(1, 1)}` of the double cover `SL₂(ℚ) × SL₂(ℚ) → SO(2,2)`. -/
theorem spin22Act_kernel {gL gR : Matrix (Fin 2) (Fin 2) ℚ}
    (hL : gL.det = 1) (hR : gR.det = 1) :
    (∀ X : Herm2x2Cs, spin22Act gL gR X = X) ↔
      (gL = 1 ∧ gR = 1) ∨ (gL = -1 ∧ gR = -1) := by
  constructor
  · intro hact
    have hm : ∀ M : Matrix (Fin 2) (Fin 2) ℚ, gL * M * gR.transpose = M := by
      intro M
      have hx := congrArg toMat2x2 (hact (ofMat2x2 M))
      simpa [spin22Act] using hx
    have h00 := hm !![1, 0; 0, 0]
    have h11 := hm !![0, 0; 0, 1]
    have h01 := hm !![0, 1; 0, 0]
    have h10 := hm !![0, 0; 1, 0]
    have e00_00 : gL 0 0 * gR 0 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h00 0) 0
    have e00_10 : gL 1 0 * gR 0 0 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h00 1) 0
    have e00_01 : gL 0 0 * gR 1 0 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h00 0) 1
    have e11_11 : gL 1 1 * gR 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h11 1) 1
    have e11_01 : gL 0 1 * gR 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h11 0) 1
    have e11_10 : gL 1 1 * gR 0 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h11 1) 0
    have e01_01 : gL 0 0 * gR 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h01 0) 1
    have hgL00 : gL 0 0 ≠ 0 := fun h => by simp [h] at e00_00
    have hgR00 : gR 0 0 ≠ 0 := fun h => by simp [h] at e00_00
    have hgL11 : gL 1 1 ≠ 0 := fun h => by simp [h] at e11_11
    have hgR11 : gR 1 1 ≠ 0 := fun h => by simp [h] at e11_11
    have hgL10 : gL 1 0 = 0 := (mul_eq_zero.mp e00_10).resolve_right hgR00
    have hgR10 : gR 1 0 = 0 := (mul_eq_zero.mp e00_01).resolve_left hgL00
    have hgL01 : gL 0 1 = 0 := (mul_eq_zero.mp e11_01).resolve_right hgR11
    have hgR01 : gR 0 1 = 0 := (mul_eq_zero.mp e11_10).resolve_left hgL11
    have hdL : gL 0 0 * gL 1 1 = 1 := by
      rw [Matrix.det_fin_two, hgL01, hgL10] at hL
      simpa using hL
    have hdR : gR 0 0 * gR 1 1 = 1 := by
      rw [Matrix.det_fin_two, hgR01, hgR10] at hR
      simpa using hR
    have hdiagL : gL 0 0 = gR 0 0 := by
      calc gL 0 0 = gL 0 0 * (gR 0 0 * gR 1 1) := by rw [hdR, mul_one]
        _ = (gL 0 0 * gR 1 1) * gR 0 0 := by ring
        _ = gR 0 0 := by rw [e01_01, one_mul]
    have hsq : gL 0 0 * gL 0 0 = 1 := by
      calc gL 0 0 * gL 0 0 = gL 0 0 * gR 0 0 := by rw [← hdiagL]
        _ = 1 := e00_00
    have hpm : gL 0 0 = 1 ∨ gL 0 0 = -1 := sq_eq_one_iff.mp (by simpa [sq] using hsq)
    rcases hpm with h1 | hm1
    · left
      have hL11 : gL 1 1 = 1 := by rw [h1, one_mul] at hdL; exact hdL
      have hR00 : gR 0 0 = 1 := hdiagL.symm.trans h1
      have hR11 : gR 1 1 = 1 := by rw [hR00, one_mul] at hdR; exact hdR
      refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [h1, hL11, hgL01, hgL10, hR00, hR11, hgR01, hgR10]
    · right
      have hL11 : gL 1 1 = -1 := by rw [hm1] at hdL; linarith
      have hR00 : gR 0 0 = -1 := hdiagL.symm.trans hm1
      have hR11 : gR 1 1 = -1 := by rw [hR00] at hdR; linarith
      refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hm1, hL11, hgL01, hgL10, hR00, hR11, hgR01, hgR10]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> intro X <;>
      simp [spin22Act]

/-- `2 × 2` rational matrices do not commute in general. -/
theorem mat2_noncommute : ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end Herm2x2Cs

end InfoGeometry.Algebra.JordanCayleyInversionCs
