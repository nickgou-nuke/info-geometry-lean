/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Arxiv160309063SplitAlgebra
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic

/-!
# Concrete Jordan-Cayley inversion for Hs (split quaternions)

Concrete coordinate trace-reversal determinant identities, conformal Jordan
inversion with exact `(det X · det Y)⁻¹` CCC scaling, differential conformality,
and the `Spin(3,3) ≅ SL₄(ℚ)` double-cover action (via alternating `4 × 4`
matrices and Pfaffians) for `J₂(ℍ_s)`. (The octonionic `Spin(5,5)` companion is
formalized in `JordanCayleyInversionOsQ.lean`.)
-/

open InfoGeometry.Clifford.Arxiv160309063

namespace InfoGeometry.Algebra.JordanCayleyInversionHs

/--
A Hermitian 2x2 matrix over Hs:

    X = [[x̂₊, z], [conj(z), x̂₋]]

where `x̂₊ = x³ + x⁶`, `x̂₋ = x³ - x⁶`, and `z = x⁵ + jx¹ + kx⁴ + (kj)x² ∈ ℍ_s`.
-/
structure Herm2x2Hs where
  xp : ℚ    -- x̂₊ = x³ + x⁶
  xm : ℚ    -- x̂₋ = x³ - x⁶
  z : SplitH  -- z = x⁵ + j·x¹ + k·x⁴ + (kj)·x²
  deriving DecidableEq, Repr

namespace Herm2x2Hs

/-- Determinant: det(X) = x̂₊·x̂₋ - |z|².  This is the (3,3) quadratic form. -/
def det (X : Herm2x2Hs) : ℚ :=
  X.xp * X.xm - SplitH.norm X.z

/-- The determinant equals the (3,3) quadratic form (Eq. 6.2). -/
theorem det_eq_quadratic (X : Herm2x2Hs) (x1 x2 x3 x4 x5 x6 : ℚ)
    (hxp : X.xp = x3 + x6) (hxm : X.xm = x3 - x6) (hz : X.z = ⟨x5, x1, x4, x2⟩) :
    X.det = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - x4 ^ 2 - x5 ^ 2 - x6 ^ 2 := by
  simp [det, SplitH.norm, hxp, hxm, hz]
  ring

/-- Trace reversal for Hs: X̃ = [[x̂₋, -z], [-conj(z), x̂₊]]. -/
def traceReversal (X : Herm2x2Hs) : Herm2x2Hs :=
  ⟨X.xm, X.xp, SplitH.neg X.z⟩

/-- Compute `X · X̃`.  Off-diagonal entries vanish by construction. -/
def mulTraceReversal (X : Herm2x2Hs) : ℚ × ℚ :=
  (X.xp * X.xm - SplitH.norm X.z, -(X.xp * X.xm - SplitH.norm X.z))

/-- Coordinate trace-reversal determinant identity for the diagonal packet. -/
theorem fundamental_identity (X : Herm2x2Hs) :
    X.mulTraceReversal = (X.det, -X.det) := by
  simp [mulTraceReversal, det]

/--
**Corollary:** On the Klein quadric `{det(X) = 0}`, `X · X̃ = 0`.
-/
theorem on_klein_quadric (X : Herm2x2Hs) (h : X.det = 0) :
    X.mulTraceReversal.1 = 0 ∧ X.mulTraceReversal.2 = 0 := by
  have h1 : X.mulTraceReversal.1 = X.det := by
    unfold mulTraceReversal det; rfl
  have h2 : X.mulTraceReversal.2 = -X.det := by
    unfold mulTraceReversal det; rfl
  rw [h1, h2, h]
  simp

/--
**Klein quadric equation (3,3):** `det(X) = 0` in coordinates.
-/
theorem klein_quadric_equation (X : Herm2x2Hs) (x1 x2 x3 x4 x5 x6 : ℚ)
    (hxp : X.xp = x3 + x6) (hxm : X.xm = x3 - x6) (hz : X.z = ⟨x5, x1, x4, x2⟩) :
    (X.det = 0) ↔ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - x4 ^ 2 - x5 ^ 2 - x6 ^ 2 = 0 := by
  rw [det_eq_quadratic X x1 x2 x3 x4 x5 x6 hxp hxm hz]

/-! ## Vector space structure, polarized `(3,3)` form, and conformal Jordan inversion -/

@[ext] theorem ext {X Y : Herm2x2Hs}
    (hxp : X.xp = Y.xp) (hxm : X.xm = Y.xm) (hz : X.z = Y.z) : X = Y := by
  cases X
  cases Y
  simp_all

def zero : Herm2x2Hs := ⟨0, 0, ⟨0, 0, 0, 0⟩⟩

def add (X Y : Herm2x2Hs) : Herm2x2Hs :=
  ⟨X.xp + Y.xp, X.xm + Y.xm, SplitH.add X.z Y.z⟩

def neg (X : Herm2x2Hs) : Herm2x2Hs :=
  ⟨-X.xp, -X.xm, SplitH.neg X.z⟩

def sub (X Y : Herm2x2Hs) : Herm2x2Hs :=
  add X (neg Y)

def smul (c : ℚ) (X : Herm2x2Hs) : Herm2x2Hs :=
  ⟨c * X.xp, c * X.xm, ⟨c * X.z.alpha, c * X.z.beta, c * X.z.gamma, c * X.z.delta⟩⟩

/-- Polarized `(3,3)` symmetric bilinear form associated with `det` on `J₂(ℍ_s)`. -/
def bilin (X Y : Herm2x2Hs) : ℚ :=
  (X.xp * Y.xm + X.xm * Y.xp) / 2 -
    (X.z.alpha * Y.z.alpha + X.z.gamma * Y.z.gamma -
      X.z.beta * Y.z.beta - X.z.delta * Y.z.delta)

theorem bilin_self (X : Herm2x2Hs) : bilin X X = X.det := by
  simp [bilin, det, SplitH.norm]
  ring

theorem det_sub (X Y : Herm2x2Hs) :
    (sub X Y).det = X.det + Y.det - 2 * bilin X Y := by
  simp [sub, add, neg, det, bilin, SplitH.add, SplitH.neg, SplitH.norm]
  ring

/-- Conformal Jordan inversion `X⁻¹ = (det X)⁻¹ • X̃` on `J₂(ℍ_s)`. -/
def inv (X : Herm2x2Hs) : Herm2x2Hs :=
  smul (X.det)⁻¹ X.traceReversal

theorem det_inv {X : Herm2x2Hs} (hX : X.det ≠ 0) :
    (inv X).det = (X.det)⁻¹ := by
  have hx :
      X.xp * X.xm - (X.z.alpha * X.z.alpha + X.z.gamma * X.z.gamma -
        X.z.beta * X.z.beta - X.z.delta * X.z.delta) ≠ 0 := hX
  simp only [inv, smul, traceReversal, det, SplitH.neg, SplitH.norm]
  field_simp [hx]

theorem inv_inv {X : Herm2x2Hs} (hX : X.det ≠ 0) :
    inv (inv X) = X := by
  have hx :
      X.xp * X.xm - (X.z.alpha ^ 2 + X.z.gamma ^ 2 - X.z.beta ^ 2 - X.z.delta ^ 2) ≠ 0 := by
    simpa [det, SplitH.norm, sq] using hX
  ext
  · simp [inv, smul, traceReversal, det, SplitH.neg, SplitH.norm]; field_simp [hx]
  · simp [inv, smul, traceReversal, det, SplitH.neg, SplitH.norm]; field_simp [hx]
  · apply SplitH.ext <;>
      (simp [inv, smul, traceReversal, SplitH.neg, det, SplitH.norm]; field_simp [hx])

/-- **Conformal CCC distance scaling for `J₂(ℍ_s)`** (`(3,3)` signature):
`det(X⁻¹ - Y⁻¹) = det(X - Y) / (det X · det Y)`. -/
theorem det_inv_sub_inv {X Y : Herm2x2Hs} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (sub (inv X) (inv Y)).det = (sub X Y).det / (X.det * Y.det) := by
  have hx :
      X.xp * X.xm - (X.z.alpha ^ 2 + X.z.gamma ^ 2 - X.z.beta ^ 2 - X.z.delta ^ 2) ≠ 0 := by
    simpa [det, SplitH.norm, sq] using hX
  have hy :
      Y.xp * Y.xm - (Y.z.alpha ^ 2 + Y.z.gamma ^ 2 - Y.z.beta ^ 2 - Y.z.delta ^ 2) ≠ 0 := by
    simpa [det, SplitH.norm, sq] using hY
  simp only [sub, add, neg, inv, smul, traceReversal, det, SplitH.add, SplitH.neg, SplitH.norm]
  field_simp [hx, hy]
  ring

/-- Non-degenerate Jordan inversion preserves `(3,3)` null-cone separation. -/
theorem ccc_null_separation_iff {X Y : Herm2x2Hs} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (sub (inv X) (inv Y)).det = 0 ↔ (sub X Y).det = 0 := by
  rw [det_inv_sub_inv hX hY, div_eq_zero_iff]
  have hxy : X.det * Y.det ≠ 0 := mul_ne_zero hX hY
  exact ⟨fun h => h.resolve_right hxy, fun h => Or.inl h⟩

/-- Exact differential `d(inv)_X(V)` of Jordan inversion on `J₂(ℍ_s)`. -/
def dInv (X V : Herm2x2Hs) : Herm2x2Hs :=
  sub (smul (X.det)⁻¹ V.traceReversal) (smul (2 * bilin X V / X.det ^ 2) X.traceReversal)

/-- **Algebraic conformality of `d(inv)_X` on `J₂(ℍ_s)`**:
`det(d(inv)_X(V)) = det(V) / (det X)²`. -/
theorem det_dInv {X : Herm2x2Hs} (hX : X.det ≠ 0) (V : Herm2x2Hs) :
    (dInv X V).det = V.det / X.det ^ 2 := by
  have hx :
      X.xp * X.xm - (X.z.alpha ^ 2 + X.z.gamma ^ 2 - X.z.beta ^ 2 - X.z.delta ^ 2) ≠ 0 := by
    simpa [det, SplitH.norm, sq] using hX
  simp only [dInv, sub, add, neg, smul, traceReversal, det, bilin, SplitH.add, SplitH.neg, SplitH.norm]
  field_simp [hx]
  ring

/-! ## Global `Spin(3,3) ≅ SL₄(ℚ)` double-cover isomorphism via skew `4 × 4` Pfaffians -/

/-- Equivalence between `J₂(ℍ_s)` and alternating `4 × 4` matrices over `ℚ`,
matching the split-signature `(3,3)` norm with the Pfaffian. -/
def toSkew4 (X : Herm2x2Hs) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, X.xp, X.z.alpha + X.z.beta, -(X.z.gamma + X.z.delta);
     -X.xp, 0, X.z.gamma - X.z.delta, X.z.alpha - X.z.beta;
     -(X.z.alpha + X.z.beta), -(X.z.gamma - X.z.delta), 0, X.xm;
     X.z.gamma + X.z.delta, -(X.z.alpha - X.z.beta), -X.xm, 0]

def ofSkew4 (A : Matrix (Fin 4) (Fin 4) ℚ) : Herm2x2Hs :=
  ⟨A 0 1, A 2 3,
    ⟨(A 0 2 + A 1 3) / 2, (A 0 2 - A 1 3) / 2,
      (A 1 2 - A 0 3) / 2, (-A 1 2 - A 0 3) / 2⟩⟩

/-- Pfaffian of an alternating `4 × 4` matrix. -/
def pfaffian4 (A : Matrix (Fin 4) (Fin 4) ℚ) : ℚ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem toSkew4_skew (X : Herm2x2Hs) : (toSkew4 X).transpose = -(toSkew4 X) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toSkew4]

@[simp] theorem ofSkew4_toSkew4 (X : Herm2x2Hs) : ofSkew4 (toSkew4 X) = X := by
  ext
  · rfl
  · rfl
  · apply SplitH.ext <;> simp [ofSkew4, toSkew4] <;> ring

@[simp] theorem toSkew4_ofSkew4 {A : Matrix (Fin 4) (Fin 4) ℚ} (hA : A.transpose = -A) :
    toSkew4 (ofSkew4 A) = A := by
  have hent : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  have hdiag : ∀ i : Fin 4, A i i = 0 := fun i => by
    have hi := hent i i
    exact self_eq_neg.mp hi
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toSkew4, ofSkew4, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hent 0 1, hent 0 2, hent 0 3, hent 1 2, hent 1 3, hent 2 3] <;>
    ring

theorem pfaffian4_toSkew4 (X : Herm2x2Hs) : pfaffian4 (toSkew4 X) = X.det := by
  simp [pfaffian4, toSkew4, det, SplitH.norm]
  ring

/-- `GL₄(ℚ)` congruence action `g · X := g (toSkew4 X) gᵀ`, restricting to
`Spin(3,3) ≅ SL₄(ℚ) → SO(3,3)`. -/
def spin33Act (g : Matrix (Fin 4) (Fin 4) ℚ) (X : Herm2x2Hs) : Herm2x2Hs :=
  ofSkew4 (g * toSkew4 X * g.transpose)

theorem cong_skew {g A : Matrix (Fin 4) (Fin 4) ℚ} (hA : A.transpose = -A) :
    (g * A * g.transpose).transpose = -(g * A * g.transpose) := by
  simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]

/-- Fundamental Pfaffian congruence identity: `Pf(g A gᵀ) = det(g) · Pf(A)`. -/
theorem pfaffian4_cong (g : Matrix (Fin 4) (Fin 4) ℚ) {A : Matrix (Fin 4) (Fin 4) ℚ}
    (hA : A.transpose = -A) :
    pfaffian4 (g * A * g.transpose) = g.det * pfaffian4 A := by
  have hent : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  have hdiag : ∀ i : Fin 4, A i i = 0 := fun i => by
    have hi := hent i i
    exact self_eq_neg.mp hi
  have hs0 : g.submatrix Fin.succ (Fin.succAbove 0) =
      !![g 1 1, g 1 2, g 1 3; g 2 1, g 2 2, g 2 3; g 3 1, g 3 2, g 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs1 : g.submatrix Fin.succ (Fin.succAbove 1) =
      !![g 1 0, g 1 2, g 1 3; g 2 0, g 2 2, g 2 3; g 3 0, g 3 2, g 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs2 : g.submatrix Fin.succ (Fin.succAbove 2) =
      !![g 1 0, g 1 1, g 1 3; g 2 0, g 2 1, g 2 3; g 3 0, g 3 1, g 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs3 : g.submatrix Fin.succ (Fin.succAbove 3) =
      !![g 1 0, g 1 1, g 1 2; g 2 0, g 2 1, g 2 2; g 3 0, g 3 1, g 3 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hd0 : (g.submatrix Fin.succ (Fin.succAbove 0)).det =
      g 1 1 * g 2 2 * g 3 3 + g 1 2 * g 2 3 * g 3 1 + g 1 3 * g 2 1 * g 3 2
      - g 1 1 * g 2 3 * g 3 2 - g 1 2 * g 2 1 * g 3 3 - g 1 3 * g 2 2 * g 3 1 := by
    rw [hs0, Matrix.det_fin_three]; simp; ring
  have hd1 : (g.submatrix Fin.succ (Fin.succAbove 1)).det =
      g 1 0 * g 2 2 * g 3 3 + g 1 2 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 2
      - g 1 0 * g 2 3 * g 3 2 - g 1 2 * g 2 0 * g 3 3 - g 1 3 * g 2 2 * g 3 0 := by
    rw [hs1, Matrix.det_fin_three]; simp; ring
  have hd2 : (g.submatrix Fin.succ (Fin.succAbove 2)).det =
      g 1 0 * g 2 1 * g 3 3 + g 1 1 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 1
      - g 1 0 * g 2 3 * g 3 1 - g 1 1 * g 2 0 * g 3 3 - g 1 3 * g 2 1 * g 3 0 := by
    rw [hs2, Matrix.det_fin_three]; simp; ring
  have hd3 : (g.submatrix Fin.succ (Fin.succAbove 3)).det =
      g 1 0 * g 2 1 * g 3 2 + g 1 1 * g 2 2 * g 3 0 + g 1 2 * g 2 0 * g 3 1
      - g 1 0 * g 2 2 * g 3 1 - g 1 1 * g 2 0 * g 3 2 - g 1 2 * g 2 1 * g 3 0 := by
    rw [hs3, Matrix.det_fin_three]; simp; ring
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
  rw [hd0, hd1, hd2, hd3]
  simp only [pfaffian4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hent 0 1, hent 0 2, hent 0 3, hent 1 2, hent 1 3, hent 2 3]
  ring

theorem det_spin33Act (g : Matrix (Fin 4) (Fin 4) ℚ) (X : Herm2x2Hs) :
    (spin33Act g X).det = g.det * X.det := by
  rw [← pfaffian4_toSkew4, spin33Act, toSkew4_ofSkew4 (cong_skew (toSkew4_skew X)),
    pfaffian4_cong g (toSkew4_skew X), pfaffian4_toSkew4]

theorem det_spin33Act_of_sl4 {g : Matrix (Fin 4) (Fin 4) ℚ} (hg : g.det = 1) (X : Herm2x2Hs) :
    (spin33Act g X).det = X.det := by
  rw [det_spin33Act, hg, one_mul]

theorem spin33Act_mul (g₁ g₂ : Matrix (Fin 4) (Fin 4) ℚ) (X : Herm2x2Hs) :
    spin33Act (g₁ * g₂) X = spin33Act g₁ (spin33Act g₂ X) := by
  rw [spin33Act, spin33Act, spin33Act, toSkew4_ofSkew4 (cong_skew (toSkew4_skew X)),
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact `ℤ₂` kernel `{±I₄}` of the double cover `Spin(3,3) ≅ SL₄(ℚ) → SO(3,3)`. -/
theorem spin33Act_kernel {g : Matrix (Fin 4) (Fin 4) ℚ} :
    (∀ X : Herm2x2Hs, spin33Act g X = X) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hact
    have hskew : ∀ A : Matrix (Fin 4) (Fin 4) ℚ, A.transpose = -A → g * A * g.transpose = A := by
      intro A hA
      have hx := congrArg toSkew4 (hact (ofSkew4 A))
      simpa [spin33Act, toSkew4_ofSkew4 hA, cong_skew hA] using hx
    have hpair : ∀ a b : Fin 4, a ≠ b →
        ∀ i j : Fin 4,
          g i a * g j b - g i b * g j a =
            (if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0) := by
      intro a b hab i j
      let S : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun p q =>
        if p = a ∧ q = b then 1 else if p = b ∧ q = a then -1 else 0
      have hS : S.transpose = -S := by
        ext p q
        simp only [Matrix.transpose_apply, Matrix.neg_apply, S, Matrix.of_apply]
        by_cases hpa : p = a <;> by_cases hqb : q = b <;>
          by_cases hpb : p = b <;> by_cases hqa : q = a <;>
          simp [hpa, hqb, hpb, hqa, hab, hab.symm]
      have hcong := congrFun (congrFun (hskew S hS) i) j
      have hlhs : (g * S * g.transpose) i j = g i a * g j b - g i b * g j a := by
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | (simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, S]; ring)
      rw [hlhs] at hcong
      simpa [S, Matrix.of_apply] using hcong
    have hoff : ∀ r a : Fin 4, r ≠ a → g r a = 0 := by
      intro r a hra
      have hex : ∃ b : Fin 4, b ≠ r ∧ b ≠ a := by
        fin_cases r <;> fin_cases a <;> first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨3, by decide, by decide⟩
      obtain ⟨b, hbr, hba⟩ := hex
      have h1 := hpair a b hba.symm a b
      have h2 := hpair a b hba.symm r b
      have h3 := hpair a b hba.symm r a
      simp [hra, hba, hba.symm, Ne.symm hbr] at h1 h2 h3
      linear_combination -(g r a) * h1 + (g a a) * h2 - (g b a) * h3
    have hd01 : g 0 0 * g 1 1 = 1 := by
      have h := hpair 0 1 (by decide) 0 1
      simp [hoff 0 1 (by decide), hoff 1 0 (by decide)] at h
      exact h
    have hd02 : g 0 0 * g 2 2 = 1 := by
      have h := hpair 0 2 (by decide) 0 2
      simp [hoff 0 2 (by decide), hoff 2 0 (by decide)] at h
      exact h
    have hd03 : g 0 0 * g 3 3 = 1 := by
      have h := hpair 0 3 (by decide) 0 3
      simp [hoff 0 3 (by decide), hoff 3 0 (by decide)] at h
      exact h
    have hd12 : g 1 1 * g 2 2 = 1 := by
      have h := hpair 1 2 (by decide) 1 2
      simp [hoff 1 2 (by decide), hoff 2 1 (by decide)] at h
      exact h
    have hg12 : g 1 1 = g 2 2 := by
      calc g 1 1 = g 1 1 * (g 0 0 * g 2 2) := by rw [hd02, mul_one]
        _ = (g 0 0 * g 1 1) * g 2 2 := by ring
        _ = g 2 2 := by rw [hd01, one_mul]
    have hg13 : g 1 1 = g 3 3 := by
      calc g 1 1 = g 1 1 * (g 0 0 * g 3 3) := by rw [hd03, mul_one]
        _ = (g 0 0 * g 1 1) * g 3 3 := by ring
        _ = g 3 3 := by rw [hd01, one_mul]
    have hsq1 : g 1 1 ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [hg12]
      exact hd12
    have hpm : g 1 1 = 1 ∨ g 1 1 = -1 := sq_eq_one_iff.mp hsq1
    rcases hpm with h1 | hm1
    · left
      have h0 : g 0 0 = 1 := by rw [h1, mul_one] at hd01; exact hd01
      have h2 : g 2 2 = 1 := hg12.symm.trans h1
      have h3 : g 3 3 = 1 := hg13.symm.trans h1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h0, h1, h2, h3, hoff]
    · right
      have h0 : g 0 0 = -1 := by rw [hm1] at hd01; linarith
      have h2 : g 2 2 = -1 := hg12.symm.trans hm1
      have h3 : g 3 3 = -1 := hg13.symm.trans hm1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h0, hm1, h2, h3, hoff]
  · rintro (rfl | rfl) <;> intro X <;> simp [spin33Act]

/-- `4 × 4` rational matrices do not commute in general. -/
theorem mat4_noncommute : ∃ A B : Matrix (Fin 4) (Fin 4) ℚ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h01

end Herm2x2Hs

end InfoGeometry.Algebra.JordanCayleyInversionHs
