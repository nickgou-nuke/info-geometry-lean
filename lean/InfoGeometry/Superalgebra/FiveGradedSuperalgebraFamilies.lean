/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ext

/-!
# Five 5-Graded Superalgebra Families over `gl(p₊ | p₀ | p₋)`

This module instantiates all five 5-graded Lie (super)algebra families as concrete
`FiveGradedObj` objects with `ThreeSectorRealization` morphisms, explicit generators,
commutation and super-bracket proofs, non-commutativity witnesses, and explicit
per-grade `Module.finrank` dimension-split theorems:

1. `sl41Obj` (`(2|1|2)`, `isSuperalgebra = true`, `finrank ℂ = 24`, split `4 ⊕ 4 ⊕ 8 ⊕ 4 ⊕ 4`)
   together with its real form `su221Submodule : Submodule ℝ (GLThreeSector 2 1 2 ℂ)` (`su(2,2|1)`).
2. `superPoincareObj` (`(2|1|2)`, `isSuperalgebra = true`, `finrank ℂ = 14`, split `0 ⊕ 0 ⊕ 6 ⊕ 4 ⊕ 4`)
   with injective morphism `superPoincareToSl41 : superPoincareObj ⟶ sl41Obj`.
3. `osp14Obj` (`(2|1|2)`, `isSuperalgebra = true`, `finrank ℂ = 14`, split `3 ⊕ 2 ⊕ 4 ⊕ 2 ⊕ 3`)
   with injective morphism `osp14ToSl41 : osp14Obj ⟶ sl41Obj`.
4. `osp24Obj` (`(2|2|2)`, `isSuperalgebra = true`, `finrank ℂ = 19`, split `3 ⊕ 4 ⊕ 5 ⊕ 4 ⊕ 3`)
   with intrinsic chiral `R_chiral ∈ so(2) ⊂ g₀ ∩ osp(2|4)`.
5. `so55Obj` (`(4|2|4)`, `isSuperalgebra = false`, `finrank ℝ = 45`, split `6 ⊕ 8 ⊕ 17 ⊕ 8 ⊕ 6`)
   with `so(1,3) ⊂ g₀`, chiral spinors in `g_{±1}`, and null bivectors in `g_{+2}`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies

open CategoryTheory Matrix
open InfoGeometry.Algebra
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory

universe uR

/-! ## 1. Block-3×3 Infrastructure on `GLThreeSector` & Grade Submodules -/

section Block3

variable {p q r : ℕ} {R : Type uR}

/-- Construct a matrix in `GLThreeSector p q r R` from its 9 sector blocks. -/
def block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    GLThreeSector p q r R :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl i₁, Sum.inl j₁ => App i₁ j₁
    | Sum.inl i₁, Sum.inr (Sum.inl j₀) => Ap0 i₁ j₀
    | Sum.inl i₁, Sum.inr (Sum.inr j₂) => Apm i₁ j₂
    | Sum.inr (Sum.inl i₀), Sum.inl j₁ => A0p i₀ j₁
    | Sum.inr (Sum.inl i₀), Sum.inr (Sum.inl j₀) => A00 i₀ j₀
    | Sum.inr (Sum.inl i₀), Sum.inr (Sum.inr j₂) => A0m i₀ j₂
    | Sum.inr (Sum.inr i₂), Sum.inl j₁ => Amp i₂ j₁
    | Sum.inr (Sum.inr i₂), Sum.inr (Sum.inl j₀) => Am0 i₂ j₀
    | Sum.inr (Sum.inr i₂), Sum.inr (Sum.inr j₂) => Amm i₂ j₂

def blkpp (M : GLThreeSector p q r R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j => M (Sum.inl i) (Sum.inl j)

def blkp0 (M : GLThreeSector p q r R) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun i j => M (Sum.inl i) (Sum.inr (Sum.inl j))

def blkpm (M : GLThreeSector p q r R) : Matrix (Fin p) (Fin r) R :=
  Matrix.of fun i j => M (Sum.inl i) (Sum.inr (Sum.inr j))

def blk0p (M : GLThreeSector p q r R) : Matrix (Fin q) (Fin p) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inl i)) (Sum.inl j)

def blk00 (M : GLThreeSector p q r R) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))

def blk0m (M : GLThreeSector p q r R) : Matrix (Fin q) (Fin r) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))

def blkmp (M : GLThreeSector p q r R) : Matrix (Fin r) (Fin p) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inr i)) (Sum.inl j)

def blkm0 (M : GLThreeSector p q r R) : Matrix (Fin r) (Fin q) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j))

def blkmm (M : GLThreeSector p q r R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))

@[simp] lemma blkpp_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkpp (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blkp0_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkp0 (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blkpm_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkpm (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blk0p_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blk0p (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blk00_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blk00 (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blk0m_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blk0m (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blkmp_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkmp (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blkm0_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkm0 (0 : GLThreeSector p q r R) = 0 := rfl
@[simp] lemma blkmm_zero (p q r : ℕ) (R : Type uR) [Zero R] :
    blkmm (0 : GLThreeSector p q r R) = 0 := rfl

@[simp] lemma blkpp_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkpp (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = App := by ext i j; rfl
@[simp] lemma blkp0_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkp0 (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = Ap0 := by ext i j; rfl
@[simp] lemma blkpm_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkpm (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = Apm := by ext i j; rfl
@[simp] lemma blk0p_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blk0p (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = A0p := by ext i j; rfl
@[simp] lemma blk00_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blk00 (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = A00 := by ext i j; rfl
@[simp] lemma blk0m_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blk0m (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = A0m := by ext i j; rfl
@[simp] lemma blkmp_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkmp (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = Amp := by ext i j; rfl
@[simp] lemma blkm0_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkm0 (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = Am0 := by ext i j; rfl
@[simp] lemma blkmm_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    blkmm (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) = Amm := by ext i j; rfl

theorem block3_eta (M : GLThreeSector p q r R) :
    block3 (blkpp M) (blkp0 M) (blkpm M)
           (blk0p M) (blk00 M) (blk0m M)
           (blkmp M) (blkm0 M) (blkmm M) = M := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

theorem block3_inj
    {App Bpp : Matrix (Fin p) (Fin p) R} {Ap0 Bp0 : Matrix (Fin p) (Fin q) R}
    {Apm Bpm : Matrix (Fin p) (Fin r) R} {A0p B0p : Matrix (Fin q) (Fin p) R}
    {A00 B00 : Matrix (Fin q) (Fin q) R} {A0m B0m : Matrix (Fin q) (Fin r) R}
    {Amp Bmp : Matrix (Fin r) (Fin p) R} {Am0 Bm0 : Matrix (Fin r) (Fin q) R}
    {Amm Bmm : Matrix (Fin r) (Fin r) R} :
    block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm =
      block3 Bpp Bp0 Bpm B0p B00 B0m Bmp Bm0 Bmm ↔
      App = Bpp ∧ Ap0 = Bp0 ∧ Apm = Bpm ∧
      A0p = B0p ∧ A00 = B00 ∧ A0m = B0m ∧
      Amp = Bmp ∧ Am0 = Bm0 ∧ Amm = Bmm := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg blkpp h
    · simpa using congrArg blkp0 h
    · simpa using congrArg blkpm h
    · simpa using congrArg blk0p h
    · simpa using congrArg blk00 h
    · simpa using congrArg blk0m h
    · simpa using congrArg blkmp h
    · simpa using congrArg blkm0 h
    · simpa using congrArg blkmm h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

section RingOps

variable [CommRing R]

@[simp]
lemma block3_zero :
    block3 (p := p) (q := q) (r := r) (R := R) 0 0 0 0 0 0 0 0 0 = 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

@[simp]
lemma block3_one :
    block3 (p := p) (q := q) (r := r) (R := R) 1 0 0 0 1 0 0 0 1 = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [block3, Matrix.one_apply]

lemma block3_add
    (App Bpp : Matrix (Fin p) (Fin p) R) (Ap0 Bp0 : Matrix (Fin p) (Fin q) R)
    (Apm Bpm : Matrix (Fin p) (Fin r) R) (A0p B0p : Matrix (Fin q) (Fin p) R)
    (A00 B00 : Matrix (Fin q) (Fin q) R) (A0m B0m : Matrix (Fin q) (Fin r) R)
    (Amp Bmp : Matrix (Fin r) (Fin p) R) (Am0 Bm0 : Matrix (Fin r) (Fin q) R)
    (Amm Bmm : Matrix (Fin r) (Fin r) R) :
    block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm +
      block3 Bpp Bp0 Bpm B0p B00 B0m Bmp Bm0 Bmm =
    block3 (App + Bpp) (Ap0 + Bp0) (Apm + Bpm)
           (A0p + B0p) (A00 + B00) (A0m + B0m)
           (Amp + Bmp) (Am0 + Bm0) (Amm + Bmm) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

lemma block3_neg
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    -block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm =
      block3 (-App) (-Ap0) (-Apm) (-A0p) (-A00) (-A0m) (-Amp) (-Am0) (-Amm) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

lemma block3_sub
    (App Bpp : Matrix (Fin p) (Fin p) R) (Ap0 Bp0 : Matrix (Fin p) (Fin q) R)
    (Apm Bpm : Matrix (Fin p) (Fin r) R) (A0p B0p : Matrix (Fin q) (Fin p) R)
    (A00 B00 : Matrix (Fin q) (Fin q) R) (A0m B0m : Matrix (Fin q) (Fin r) R)
    (Amp Bmp : Matrix (Fin r) (Fin p) R) (Am0 Bm0 : Matrix (Fin r) (Fin q) R)
    (Amm Bmm : Matrix (Fin r) (Fin r) R) :
    block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm -
      block3 Bpp Bp0 Bpm B0p B00 B0m Bmp Bm0 Bmm =
    block3 (App - Bpp) (Ap0 - Bp0) (Apm - Bpm)
           (A0p - B0p) (A00 - B00) (A0m - B0m)
           (Amp - Bmp) (Am0 - Bm0) (Amm - Bmm) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

lemma block3_smul (c : R)
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    c • block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm =
      block3 (c • App) (c • Ap0) (c • Apm)
             (c • A0p) (c • A00) (c • A0m)
             (c • Amp) (c • Am0) (c • Amm) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

lemma block3_mul
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R)
    (Bpp : Matrix (Fin p) (Fin p) R) (Bp0 : Matrix (Fin p) (Fin q) R) (Bpm : Matrix (Fin p) (Fin r) R)
    (B0p : Matrix (Fin q) (Fin p) R) (B00 : Matrix (Fin q) (Fin q) R) (B0m : Matrix (Fin q) (Fin r) R)
    (Bmp : Matrix (Fin r) (Fin p) R) (Bm0 : Matrix (Fin r) (Fin q) R) (Bmm : Matrix (Fin r) (Fin r) R) :
    block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm *
      block3 Bpp Bp0 Bpm B0p B00 B0m Bmp Bm0 Bmm =
    block3
      (App * Bpp + Ap0 * B0p + Apm * Bmp)
      (App * Bp0 + Ap0 * B00 + Apm * Bm0)
      (App * Bpm + Ap0 * B0m + Apm * Bmm)
      (A0p * Bpp + A00 * B0p + A0m * Bmp)
      (A0p * Bp0 + A00 * B00 + A0m * Bm0)
      (A0p * Bpm + A00 * B0m + A0m * Bmm)
      (Amp * Bpp + Am0 * B0p + Amm * Bmp)
      (Amp * Bp0 + Am0 * B00 + Amm * Bm0)
      (Amp * Bpm + Am0 * B0m + Amm * Bmm) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [block3, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

omit [CommRing R] in
lemma block3_transpose
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm)ᵀ =
      block3 Appᵀ A0pᵀ Ampᵀ Ap0ᵀ A00ᵀ Am0ᵀ Apmᵀ A0mᵀ Ammᵀ := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

lemma sectorPp_eq_block3 :
    sectorPp p q r R = block3 (1 : Matrix (Fin p) (Fin p) R) 0 0 0 0 0 0 0 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPp, block3, Matrix.diagonal_apply, Matrix.one_apply]

lemma sectorP0_eq_block3 :
    sectorP0 p q r R = block3 0 0 0 0 (1 : Matrix (Fin q) (Fin q) R) 0 0 0 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorP0, block3, Matrix.diagonal_apply, Matrix.one_apply]

lemma sectorPm_eq_block3 :
    sectorPm p q r R = block3 0 0 0 0 0 0 0 0 (1 : Matrix (Fin r) (Fin r) R) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPm, block3, Matrix.diagonal_apply, Matrix.one_apply]

lemma Z_grade_eq_block3 (p q r : ℕ) (R : Type uR) [CommRing R] :
    Z_grade p q r R = block3 (1 : Matrix (Fin p) (Fin p) R) 0 0 0 0 0 0 0 (-1) := by
  unfold Z_grade SplitPeirceFrame.Z_grade threeSectorFrame
  change sectorPp p q r R - sectorPm p q r R = _
  rw [sectorPp_eq_block3, sectorPm_eq_block3, block3_sub]
  simp

lemma Gamma5_eq_block3 (p q r : ℕ) (R : Type uR) [CommRing R] :
    Gamma5 p q r R = block3 (1 : Matrix (Fin p) (Fin p) R) 0 0 0 (-1) 0 0 0 1 := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0]
  change sectorPp p q r R - sectorP0 p q r R + sectorPm p q r R = _
  rw [sectorPp_eq_block3, sectorP0_eq_block3, sectorPm_eq_block3, block3_sub, block3_add]
  simp

lemma gradeP2_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).gradeP2 M =
      block3 0 0 (blkpm M) 0 0 0 0 0 0 := by
  conv_lhs => rw [← block3_eta M]
  unfold SplitPeirceFrame.gradeP2 threeSectorFrame
  change sectorPp p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPm p q r R = _
  rw [sectorPp_eq_block3, sectorPm_eq_block3, block3_mul, block3_mul]
  simp

lemma gradeP1_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).gradeP1 M =
      block3 0 (blkp0 M) 0 0 0 (blk0m M) 0 0 0 := by
  conv_lhs => rw [← block3_eta M]
  unfold SplitPeirceFrame.gradeP1
  rw [threeSectorFrame_P0]
  change sectorPp p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorP0 p q r R +
    sectorP0 p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPm p q r R = _
  rw [sectorPp_eq_block3, sectorP0_eq_block3, sectorPm_eq_block3]
  simp only [block3_mul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  rw [block3_add]
  simp

lemma grade0_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).grade0 M =
      block3 (blkpp M) 0 0 0 (blk00 M) 0 0 0 (blkmm M) := by
  conv_lhs => rw [← block3_eta M]
  unfold SplitPeirceFrame.grade0
  rw [threeSectorFrame_P0]
  change sectorPp p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPp p q r R +
    sectorP0 p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorP0 p q r R +
    sectorPm p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPm p q r R = _
  rw [sectorPp_eq_block3, sectorP0_eq_block3, sectorPm_eq_block3]
  simp only [block3_mul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  rw [block3_add, block3_add]
  simp

lemma gradeM1_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).gradeM1 M =
      block3 0 0 0 (blk0p M) 0 0 0 (blkm0 M) 0 := by
  conv_lhs => rw [← block3_eta M]
  unfold SplitPeirceFrame.gradeM1
  rw [threeSectorFrame_P0]
  change sectorP0 p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPp p q r R +
    sectorPm p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorP0 p q r R = _
  rw [sectorPp_eq_block3, sectorP0_eq_block3, sectorPm_eq_block3]
  simp only [block3_mul, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  rw [block3_add]
  simp

lemma gradeM2_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).gradeM2 M =
      block3 0 0 0 0 0 0 (blkmp M) 0 0 := by
  conv_lhs => rw [← block3_eta M]
  unfold SplitPeirceFrame.gradeM2 threeSectorFrame
  change sectorPm p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * sectorPp p q r R = _
  rw [sectorPp_eq_block3, sectorPm_eq_block3, block3_mul, block3_mul]
  simp

theorem supertraceThreeSector_block3
    (App : Matrix (Fin p) (Fin p) R) (Ap0 : Matrix (Fin p) (Fin q) R) (Apm : Matrix (Fin p) (Fin r) R)
    (A0p : Matrix (Fin q) (Fin p) R) (A00 : Matrix (Fin q) (Fin q) R) (A0m : Matrix (Fin q) (Fin r) R)
    (Amp : Matrix (Fin r) (Fin p) R) (Am0 : Matrix (Fin r) (Fin q) R) (Amm : Matrix (Fin r) (Fin r) R) :
    supertraceThreeSector (block3 App Ap0 Apm A0p A00 A0m Amp Am0 Amm) =
      Matrix.trace App - Matrix.trace A00 + Matrix.trace Amm := by
  rw [supertraceThreeSector_eq_sum]
  rfl

theorem supertraceThreeSector_eq_blk (M : GLThreeSector p q r R) :
    supertraceThreeSector M =
      Matrix.trace (blkpp M) - Matrix.trace (blk00 M) + Matrix.trace (blkmm M) := by
  conv_lhs => rw [← block3_eta M]
  exact supertraceThreeSector_block3 _ _ _ _ _ _ _ _ _

lemma Gamma5_conj_block3 (M : GLThreeSector p q r R) :
    (threeSectorFrame p q r R).Gamma5 * M * (threeSectorFrame p q r R).Gamma5 =
      block3 (blkpp M) (-blkp0 M) (blkpm M)
             (-blk0p M) (blk00 M) (-blk0m M)
             (blkmp M) (-blkm0 M) (blkmm M) := by
  conv_lhs => rw [← block3_eta M]
  change Gamma5 p q r R * block3 (blkpp M) (blkp0 M) (blkpm M)
      (blk0p M) (blk00 M) (blk0m M) (blkmp M) (blkm0 M) (blkmm M) * Gamma5 p q r R = _
  rw [Gamma5_eq_block3, block3_mul, block3_mul]
  simp

end RingOps

/-! ### Peirce Grade Submodules and Parity Characterizations -/

section GradeSubmodules

variable (p q r : ℕ) (R : Type uR) [CommRing R]

def gradeP2Submodule : Submodule R (GLThreeSector p q r R) where
  carrier := { M | (threeSectorFrame p q r R).gradeP2 M = M }
  zero_mem' := (threeSectorFrame p q r R).gradeP2_zero
  add_mem' {X Y} hX hY := by
    change (threeSectorFrame p q r R).gradeP2 (X + Y) = X + Y
    rw [SplitPeirceFrame.gradeP2_add, hX, hY]
  smul_mem' c {X} hX := by
    change (threeSectorFrame p q r R).gradeP2 (c • X) = c • X
    rw [SplitPeirceFrame.gradeP2_smul, hX]

def gradeP1Submodule : Submodule R (GLThreeSector p q r R) where
  carrier := { M | (threeSectorFrame p q r R).gradeP1 M = M }
  zero_mem' := (threeSectorFrame p q r R).gradeP1_zero
  add_mem' {X Y} hX hY := by
    change (threeSectorFrame p q r R).gradeP1 (X + Y) = X + Y
    rw [SplitPeirceFrame.gradeP1_add, hX, hY]
  smul_mem' c {X} hX := by
    change (threeSectorFrame p q r R).gradeP1 (c • X) = c • X
    rw [SplitPeirceFrame.gradeP1_smul, hX]

def grade0Submodule : Submodule R (GLThreeSector p q r R) where
  carrier := { M | (threeSectorFrame p q r R).grade0 M = M }
  zero_mem' := (threeSectorFrame p q r R).grade0_zero
  add_mem' {X Y} hX hY := by
    change (threeSectorFrame p q r R).grade0 (X + Y) = X + Y
    rw [SplitPeirceFrame.grade0_add, hX, hY]
  smul_mem' c {X} hX := by
    change (threeSectorFrame p q r R).grade0 (c • X) = c • X
    rw [SplitPeirceFrame.grade0_smul, hX]

def gradeM1Submodule : Submodule R (GLThreeSector p q r R) where
  carrier := { M | (threeSectorFrame p q r R).gradeM1 M = M }
  zero_mem' := (threeSectorFrame p q r R).gradeM1_zero
  add_mem' {X Y} hX hY := by
    change (threeSectorFrame p q r R).gradeM1 (X + Y) = X + Y
    rw [SplitPeirceFrame.gradeM1_add, hX, hY]
  smul_mem' c {X} hX := by
    change (threeSectorFrame p q r R).gradeM1 (c • X) = c • X
    rw [SplitPeirceFrame.gradeM1_smul, hX]

def gradeM2Submodule : Submodule R (GLThreeSector p q r R) where
  carrier := { M | (threeSectorFrame p q r R).gradeM2 M = M }
  zero_mem' := (threeSectorFrame p q r R).gradeM2_zero
  add_mem' {X Y} hX hY := by
    change (threeSectorFrame p q r R).gradeM2 (X + Y) = X + Y
    rw [SplitPeirceFrame.gradeM2_add, hX, hY]
  smul_mem' c {X} hX := by
    change (threeSectorFrame p q r R).gradeM2 (c • X) = c • X
    rw [SplitPeirceFrame.gradeM2_smul, hX]

variable {p q r R}

lemma mem_gradeP2Submodule_iff {M : GLThreeSector p q r R} :
    M ∈ gradeP2Submodule p q r R ↔
      blkpp M = 0 ∧ blkp0 M = 0 ∧ blk0p M = 0 ∧ blk00 M = 0 ∧
      blk0m M = 0 ∧ blkmp M = 0 ∧ blkm0 M = 0 ∧ blkmm M = 0 := by
  change (threeSectorFrame p q r R).gradeP2 M = M ↔ _
  conv_lhs => rhs; rw [← block3_eta M]
  rw [gradeP2_block3, block3_inj]
  constructor
  · rintro ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1.symm, h2.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm⟩
  · rintro ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1.symm, h2.symm, rfl, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm⟩

lemma mem_gradeP1Submodule_iff {M : GLThreeSector p q r R} :
    M ∈ gradeP1Submodule p q r R ↔
      blkpp M = 0 ∧ blkpm M = 0 ∧ blk0p M = 0 ∧ blk00 M = 0 ∧
      blkmp M = 0 ∧ blkm0 M = 0 ∧ blkmm M = 0 := by
  change (threeSectorFrame p q r R).gradeP1 M = M ↔ _
  conv_lhs => rhs; rw [← block3_eta M]
  rw [gradeP1_block3, block3_inj]
  constructor
  · rintro ⟨h1, _, h3, h4, h5, _, h7, h8, h9⟩
    exact ⟨h1.symm, h3.symm, h4.symm, h5.symm, h7.symm, h8.symm, h9.symm⟩
  · rintro ⟨h1, h3, h4, h5, h7, h8, h9⟩
    exact ⟨h1.symm, rfl, h3.symm, h4.symm, h5.symm, rfl, h7.symm, h8.symm, h9.symm⟩

lemma mem_grade0Submodule_iff {M : GLThreeSector p q r R} :
    M ∈ grade0Submodule p q r R ↔
      blkp0 M = 0 ∧ blkpm M = 0 ∧ blk0p M = 0 ∧ blk0m M = 0 ∧
      blkmp M = 0 ∧ blkm0 M = 0 := by
  change (threeSectorFrame p q r R).grade0 M = M ↔ _
  conv_lhs => rhs; rw [← block3_eta M]
  rw [grade0_block3, block3_inj]
  constructor
  · rintro ⟨_, h2, h3, h4, _, h6, h7, h8, _⟩
    exact ⟨h2.symm, h3.symm, h4.symm, h6.symm, h7.symm, h8.symm⟩
  · rintro ⟨h2, h3, h4, h6, h7, h8⟩
    exact ⟨rfl, h2.symm, h3.symm, h4.symm, rfl, h6.symm, h7.symm, h8.symm, rfl⟩

lemma mem_gradeM1Submodule_iff {M : GLThreeSector p q r R} :
    M ∈ gradeM1Submodule p q r R ↔
      blkpp M = 0 ∧ blkp0 M = 0 ∧ blkpm M = 0 ∧ blk00 M = 0 ∧
      blk0m M = 0 ∧ blkmp M = 0 ∧ blkmm M = 0 := by
  change (threeSectorFrame p q r R).gradeM1 M = M ↔ _
  conv_lhs => rhs; rw [← block3_eta M]
  rw [gradeM1_block3, block3_inj]
  constructor
  · rintro ⟨h1, h2, h3, _, h5, h6, h7, _, h9⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h5.symm, h6.symm, h7.symm, h9.symm⟩
  · rintro ⟨h1, h2, h3, h5, h6, h7, h9⟩
    exact ⟨h1.symm, h2.symm, h3.symm, rfl, h5.symm, h6.symm, h7.symm, rfl, h9.symm⟩

lemma mem_gradeM2Submodule_iff {M : GLThreeSector p q r R} :
    M ∈ gradeM2Submodule p q r R ↔
      blkpp M = 0 ∧ blkp0 M = 0 ∧ blkpm M = 0 ∧ blk0p M = 0 ∧
      blk00 M = 0 ∧ blk0m M = 0 ∧ blkm0 M = 0 ∧ blkmm M = 0 := by
  change (threeSectorFrame p q r R).gradeM2 M = M ↔ _
  conv_lhs => rhs; rw [← block3_eta M]
  rw [gradeM2_block3, block3_inj]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h8.symm, h9.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, rfl, h8.symm, h9.symm⟩

lemma parityCond_false_iff_of_two_ne_zero [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {M : GLThreeSector p q r R} :
    parityCond (threeSectorFrame p q r R) false M ↔
      blkp0 M = 0 ∧ blk0p M = 0 ∧ blk0m M = 0 ∧ blkm0 M = 0 := by
  unfold parityCond
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Gamma5_conj_block3]
  conv_lhs => rhs; rw [← block3_eta M]
  rw [block3_inj]
  have neg_eq_self : ∀ {α β : Type} (A : Matrix α β R), -A = A ↔ A = 0 := by
    intro α β A
    constructor
    · intro h
      ext i j
      have hij : -A i j = A i j := congrFun (congrFun h i) j
      have hmul : (2 : R) * A i j = 0 := by
        calc (2 : R) * A i j = A i j + A i j := by ring
          _ = -A i j + A i j := by rw [hij]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp hmul).resolve_left h2
    · intro h; rw [h, neg_zero]
  simp only [neg_eq_self, true_and, and_true]

lemma parityCond_true_iff_of_two_ne_zero [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {M : GLThreeSector p q r R} :
    parityCond (threeSectorFrame p q r R) true M ↔
      blkpp M = 0 ∧ blkpm M = 0 ∧ blk00 M = 0 ∧ blkmp M = 0 ∧ blkmm M = 0 := by
  unfold parityCond
  simp only [↓reduceIte]
  rw [Gamma5_conj_block3]
  conv_lhs => rhs; rw [← block3_eta M]
  rw [block3_neg, block3_inj]
  have eq_neg_self : ∀ {α β : Type} (A : Matrix α β R), A = -A ↔ A = 0 := by
    intro α β A
    constructor
    · intro h
      ext i j
      have hij : A i j = -A i j := congrFun (congrFun h i) j
      have hmul : (2 : R) * A i j = 0 := by
        calc (2 : R) * A i j = A i j + A i j := by ring
          _ = A i j + (-A i j) := by conv_rhs => rhs; rw [← hij]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp hmul).resolve_left h2
    · intro h; rw [h, neg_zero]
  simp only [eq_neg_self]
  tauto

end GradeSubmodules

end Block3

section SupertraceBracket

variable {p q r : ℕ} {R : Type uR} [CommRing R]

/-- Universal supertrace vanishing of `superBracket` on `Γ₅`-homogeneous elements. -/
theorem supertraceThreeSector_superBracket_eq_zero (p₁ p₂ : Bool)
    {X Y : GLThreeSector p q r R}
    (hp₁ : parityCond (threeSectorFrame p q r R) p₁ X)
    (hp₂ : parityCond (threeSectorFrame p q r R) p₂ Y) :
    supertraceThreeSector (gradedBracket true p₁ p₂ X Y) = 0 := by
  set G := (threeSectorFrame p q r R).Gamma5
  have hGsq : G * G = 1 := (threeSectorFrame p q r R).Gamma5_sq
  have hcomm_even : ∀ {Z : GLThreeSector p q r R},
      G * Z * G = Z → G * Z = Z * G := by
    intro Z hZ
    calc G * Z = (G * Z * G) * G := by rw [mul_assoc (G * Z), hGsq, mul_one]
      _ = Z * G := by rw [hZ]
  have hcomm_odd : ∀ {Z : GLThreeSector p q r R},
      G * Z * G = -Z → G * Z = -(Z * G) := by
    intro Z hZ
    calc G * Z = (G * Z * G) * G := by rw [mul_assoc (G * Z), hGsq, mul_one]
      _ = (-Z) * G := by rw [hZ]
      _ = -(Z * G) := by rw [neg_mul]
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.commutator SupergradedBracket.anticommutator supertraceThreeSector
  cases p₁ <;> cases p₂
  · dsimp
    rw [mul_sub, Matrix.trace_sub]
    have hX : G * X = X * G := hcomm_even hp₁
    rw [← mul_assoc G X Y, hX, mul_assoc X G Y, Matrix.trace_mul_comm X (G * Y),
      ← mul_assoc G Y X, sub_self]
  · dsimp
    rw [mul_sub, Matrix.trace_sub]
    have hX : G * X = X * G := hcomm_even hp₁
    rw [← mul_assoc G X Y, hX, mul_assoc X G Y, Matrix.trace_mul_comm X (G * Y),
      ← mul_assoc G Y X, sub_self]
  · dsimp
    rw [mul_sub, Matrix.trace_sub]
    have hY : G * Y = Y * G := hcomm_even hp₂
    rw [← mul_assoc G Y X, hY, mul_assoc Y G X, Matrix.trace_mul_comm Y (G * X),
      ← mul_assoc G X Y, sub_self]
  · dsimp
    rw [mul_add, Matrix.trace_add]
    have hX : G * X = -(X * G) := hcomm_odd hp₁
    rw [← mul_assoc G X Y, hX, neg_mul, Matrix.trace_neg, mul_assoc X G Y,
      Matrix.trace_mul_comm X (G * Y), ← mul_assoc G Y X, neg_add_cancel]

end SupertraceBracket

/-! ### Dimension / Basis Helper via `LinearEquiv` -/

section DimHelpers

noncomputable def basisOfEquiv {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype ι] (e : E ≃ₗ[K] (ι → K)) : Module.Basis ι K E :=
  letI := Classical.decEq ι
  Module.Basis.ofEquivFun e

theorem basisOfEquiv_linearIndependent {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype ι] (e : E ≃ₗ[K] (ι → K)) :
    LinearIndependent K (basisOfEquiv e) :=
  (basisOfEquiv e).linearIndependent

theorem basisOfEquiv_span_eq_top {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype ι] (e : E ≃ₗ[K] (ι → K)) :
    Submodule.span K (Set.range (basisOfEquiv e)) = ⊤ :=
  (basisOfEquiv e).span_eq

private theorem finrank_of_equiv_fin {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {d : ℕ} (e : E ≃ₗ[K] (Fin d → K)) : Module.finrank K E = d := by
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem finrank_of_equiv_fintype {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype ι] (e : E ≃ₗ[K] (ι → K)) :
    Module.finrank K E = Fintype.card ι := by
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

end DimHelpers

/-! ## 2. Family 1: `sl(4|1) ≅ su(2,2|1)` (`(2|1|2)`, dim `24 = 4 ⊕ 4 ⊕ 8 ⊕ 4 ⊕ 4`) -/

section Family1_Sl41

/-- Submodule of `gl(2|1|2)` over `ℂ` consisting of supertraceless matrices (`sl(4|1)`). -/
def sl41Submodule : Submodule ℂ (GLThreeSector 2 1 2 ℂ) where
  carrier := { M | supertraceThreeSector M = 0 }
  zero_mem' := supertraceThreeSector_zero
  add_mem' {X Y} hX hY := by
    change supertraceThreeSector (X + Y) = 0
    rw [supertraceThreeSector_add, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change supertraceThreeSector (c • X) = 0
    rw [supertraceThreeSector_smul, hX, mul_zero]

lemma mem_sl41Submodule_iff (M : GLThreeSector 2 1 2 ℂ) :
    M ∈ sl41Submodule ↔
      Matrix.trace (blkpp M) - Matrix.trace (blk00 M) + Matrix.trace (blkmm M) = 0 := by
  change supertraceThreeSector M = 0 ↔ _
  rw [supertraceThreeSector_eq_blk]

lemma sl41_gradeP2_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ sl41Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP2 X ∈ sl41Submodule := by
  change supertraceThreeSector ((threeSectorFrame 2 1 2 ℂ).gradeP2 X) = 0
  rw [gradeP2_block3, supertraceThreeSector_block3]
  simp

lemma sl41_gradeP1_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ sl41Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP1 X ∈ sl41Submodule := by
  change supertraceThreeSector ((threeSectorFrame 2 1 2 ℂ).gradeP1 X) = 0
  rw [gradeP1_block3, supertraceThreeSector_block3]
  simp

lemma sl41_grade0_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ sl41Submodule) :
    (threeSectorFrame 2 1 2 ℂ).grade0 X ∈ sl41Submodule := by
  change supertraceThreeSector ((threeSectorFrame 2 1 2 ℂ).grade0 X) = 0
  rw [grade0_block3, supertraceThreeSector_block3]
  rw [mem_sl41Submodule_iff] at hX
  exact hX

lemma sl41_gradeM1_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ sl41Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM1 X ∈ sl41Submodule := by
  change supertraceThreeSector ((threeSectorFrame 2 1 2 ℂ).gradeM1 X) = 0
  rw [gradeM1_block3, supertraceThreeSector_block3]
  simp

lemma sl41_gradeM2_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ sl41Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM2 X ∈ sl41Submodule := by
  change supertraceThreeSector ((threeSectorFrame 2 1 2 ℂ).gradeM2 X) = 0
  rw [gradeM2_block3, supertraceThreeSector_block3]
  simp

lemma sl41_bracket_mem (p q : Bool) {X Y : GLThreeSector 2 1 2 ℂ}
    (_ : X ∈ sl41Submodule) (_ : Y ∈ sl41Submodule)
    (hp : parityCond (threeSectorFrame 2 1 2 ℂ) p X)
    (hq : parityCond (threeSectorFrame 2 1 2 ℂ) q Y) :
    gradedBracket true p q X Y ∈ sl41Submodule :=
  supertraceThreeSector_superBracket_eq_zero p q hp hq

/-- `sl(4|1)` as a `FiveGradedObj ℂ` (`isSuperalgebra = true`). -/
def sl41Obj : FiveGradedObj ℂ :=
  subalgebraThreeSectorObj 2 1 2 ℂ true sl41Submodule
    sl41_gradeP2_mem sl41_gradeP1_mem sl41_grade0_mem sl41_gradeM1_mem sl41_gradeM2_mem
    sl41_bracket_mem

/-- Canonical `ThreeSectorRealization` of `sl41Obj` inside `gl(2|1|2)`. -/
def sl41Realization : ThreeSectorRealization sl41Obj 2 1 2 :=
  subalgebraThreeSectorRealization 2 1 2 ℂ true sl41Submodule
    sl41_gradeP2_mem sl41_gradeP1_mem sl41_grade0_mem sl41_gradeM1_mem sl41_gradeM2_mem
    sl41_bracket_mem

/-! ### Explicit Pauli Matrices & `sl(4|1)` Generators -/

def pauli0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauli0
  | 1 => pauli1
  | 2 => pauli2
  | 3 => pauli3

theorem pauli1_pauli2_ne : pauli1 * pauli2 ≠ pauli2 * pauli1 := by
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp only [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add] at h00
  have hI2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h00
  exact Complex.I_ne_zero ((mul_eq_zero.mp hI2).resolve_left two_ne_zero)

def pauliSucc : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauli1
  | 1 => pauli2
  | 2 => pauli3

/-- 5-grading Cartan operator `Z_grade = P₊ - P₋ = diag(1, 1, 0, -1, -1)` in `sl(4|1)`. -/
def sl41Z_grade : GLThreeSector 2 1 2 ℂ := Z_grade 2 1 2 ℂ

/-- Chiral `ℤ₂` parity involution `Γ₅ = P₊ - P₀ + P₋ = diag(1, 1, -1, 1, 1)`. -/
def sl41Gamma5 : GLThreeSector 2 1 2 ℂ := Gamma5 2 1 2 ℂ

/-- Chiral `U(1)_R` charge `R_chiral = diag(1/3, 1/3, 4/3, 1/3, 1/3) ∈ g₀ ∩ sl(4|1)`. -/
def sl41R_chiral : GLThreeSector 2 1 2 ℂ :=
  block3 ((1 / 3 : ℂ) • 1) 0 0 0 ((4 / 3 : ℂ) • 1) 0 0 0 ((1 / 3 : ℂ) • 1)

/-- Cartan rotation generator `J₃ = diag(σ₃, 0₁, σ₃) ∈ g₀ ∩ sl(4|1)`. -/
def sl41J3 : GLThreeSector 2 1 2 ℂ :=
  block3 pauli3 0 0 0 0 0 0 0 pauli3

/-- Cartan boost generator `K₃ = diag(i σ₃, 0₁, -i σ₃) ∈ g₀ ∩ sl(4|1)`. -/
def sl41K3 : GLThreeSector 2 1 2 ℂ :=
  block3 (Complex.I • pauli3) 0 0 0 0 0 0 0 ((-Complex.I) • pauli3)

/-- Left-chiral supercharge `Q_a = E_{a, 2} ∈ P₊ g P₀ ⊂ g₊₁`. -/
def sl41Q (a : Fin 2) : GLThreeSector 2 1 2 ℂ :=
  block3 0 (Matrix.of fun i _ => if i = a then 1 else 0) 0 0 0 0 0 0 0

/-- Right-chiral supercharge `Q̄_b = E_{2, 3+b} ∈ P₀ g P₋ ⊂ g₊₁`. -/
def sl41Qb (b : Fin 2) : GLThreeSector 2 1 2 ℂ :=
  block3 0 0 0 0 0 (Matrix.of fun _ j => if j = b then 1 else 0) 0 0 0

/-- Translation generator `P_μ = blk_{P₊P₋}(σ_μ) ∈ g₊₂`. -/
def sl41P (μ : Fin 4) : GLThreeSector 2 1 2 ℂ :=
  block3 0 0 (pauli μ) 0 0 0 0 0 0

lemma sl41Z_grade_mem : sl41Z_grade ∈ sl41Submodule := by
  rw [sl41Z_grade, Z_grade_eq_block3, mem_sl41Submodule_iff]
  simp

lemma sl41R_chiral_mem : sl41R_chiral ∈ sl41Submodule := by
  rw [sl41R_chiral, mem_sl41Submodule_iff]
  simp only [blkpp_block3, blk00_block3, blkmm_block3, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  norm_num

lemma sl41J3_mem : sl41J3 ∈ sl41Submodule := by
  rw [sl41J3, mem_sl41Submodule_iff]
  simp [pauli3, Matrix.trace]

lemma sl41K3_mem : sl41K3 ∈ sl41Submodule := by
  rw [sl41K3, mem_sl41Submodule_iff]
  simp [pauli3, Matrix.trace]

lemma sl41Q_mem (a : Fin 2) : sl41Q a ∈ sl41Submodule := by
  rw [sl41Q, mem_sl41Submodule_iff]; simp

lemma sl41Qb_mem (b : Fin 2) : sl41Qb b ∈ sl41Submodule := by
  rw [sl41Qb, mem_sl41Submodule_iff]; simp

lemma sl41P_mem (μ : Fin 4) : sl41P μ ∈ sl41Submodule := by
  rw [sl41P, mem_sl41Submodule_iff]; simp

lemma sl41Z_grade_mem_grade0 : sl41Z_grade ∈ grade0Submodule 2 1 2 ℂ := by
  rw [sl41Z_grade, Z_grade_eq_block3, mem_grade0Submodule_iff]; simp

lemma sl41R_chiral_mem_grade0 : sl41R_chiral ∈ grade0Submodule 2 1 2 ℂ := by
  rw [sl41R_chiral, mem_grade0Submodule_iff]; simp

lemma sl41J3_mem_grade0 : sl41J3 ∈ grade0Submodule 2 1 2 ℂ := by
  rw [sl41J3, mem_grade0Submodule_iff]; simp

lemma sl41K3_mem_grade0 : sl41K3 ∈ grade0Submodule 2 1 2 ℂ := by
  rw [sl41K3, mem_grade0Submodule_iff]; simp

lemma sl41Q_mem_gradeP1 (a : Fin 2) : sl41Q a ∈ gradeP1Submodule 2 1 2 ℂ := by
  rw [sl41Q, mem_gradeP1Submodule_iff]; simp

lemma sl41Qb_mem_gradeP1 (b : Fin 2) : sl41Qb b ∈ gradeP1Submodule 2 1 2 ℂ := by
  rw [sl41Qb, mem_gradeP1Submodule_iff]; simp

lemma sl41P_mem_gradeP2 (μ : Fin 4) : sl41P μ ∈ gradeP2Submodule 2 1 2 ℂ := by
  rw [sl41P, mem_gradeP2Submodule_iff]; simp

/-! ### Commutation & Super-Bracket Relations in `sl(4|1)` -/

theorem sl41_J3_K3_comm : SupergradedBracket.commutator sl41J3 sl41K3 = 0 := by
  unfold SupergradedBracket.commutator sl41J3 sl41K3
  simp [block3_mul]

theorem sl41_J3_Z_grade_comm : SupergradedBracket.commutator sl41J3 sl41Z_grade = 0 := by
  unfold SupergradedBracket.commutator sl41J3 sl41Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem sl41_K3_Z_grade_comm : SupergradedBracket.commutator sl41K3 sl41Z_grade = 0 := by
  unfold SupergradedBracket.commutator sl41K3 sl41Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem sl41_R_chiral_Q (a : Fin 2) :
    SupergradedBracket.commutator sl41R_chiral (sl41Q a) = -sl41Q a := by
  unfold SupergradedBracket.commutator sl41R_chiral sl41Q
  rw [block3_mul, block3_mul, block3_sub, block3_neg, block3_inj]
  refine ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  ext i j
  fin_cases j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
  by_cases h : i = a
  · simp [h]; norm_num
  · simp [h]

theorem sl41_R_chiral_Qb (b : Fin 2) :
    SupergradedBracket.commutator sl41R_chiral (sl41Qb b) = sl41Qb b := by
  unfold SupergradedBracket.commutator sl41R_chiral sl41Qb
  rw [block3_mul, block3_mul, block3_sub, block3_inj]
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
  ext i j
  fin_cases i
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
  by_cases h : j = b
  · simp [h]; norm_num
  · simp [h]

theorem sl41_R_chiral_P (μ : Fin 4) :
    SupergradedBracket.commutator sl41R_chiral (sl41P μ) = 0 := by
  unfold SupergradedBracket.commutator sl41R_chiral sl41P
  simp [block3_mul]

theorem sl41_Q_Q_anticomm (a a' : Fin 2) :
    SupergradedBracket.anticommutator (sl41Q a) (sl41Q a') = 0 := by
  unfold SupergradedBracket.anticommutator sl41Q
  rw [block3_mul, block3_mul, block3_add]
  simp

theorem sl41_Qb_Qb_anticomm (b b' : Fin 2) :
    SupergradedBracket.anticommutator (sl41Qb b) (sl41Qb b') = 0 := by
  unfold SupergradedBracket.anticommutator sl41Qb
  rw [block3_mul, block3_mul, block3_add]
  simp

theorem sl41_P_Q_comm (μ : Fin 4) (a : Fin 2) :
    SupergradedBracket.commutator (sl41P μ) (sl41Q a) = 0 := by
  unfold SupergradedBracket.commutator sl41P sl41Q
  rw [block3_mul, block3_mul, block3_sub]
  simp

theorem sl41_P_Qb_comm (μ : Fin 4) (b : Fin 2) :
    SupergradedBracket.commutator (sl41P μ) (sl41Qb b) = 0 := by
  unfold SupergradedBracket.commutator sl41P sl41Qb
  rw [block3_mul, block3_mul, block3_sub]
  simp

theorem sl41_P_mul_eq_zero (μ ν : Fin 4) : sl41P μ * sl41P ν = 0 := by
  unfold sl41P
  rw [block3_mul]
  simp

theorem sl41_Q_Qb_anticomm_mem_span_P (a b : Fin 2) :
    SupergradedBracket.anticommutator (sl41Q a) (sl41Qb b) ∈
      Submodule.span ℂ (Set.range sl41P) := by
  have hp0 : sl41P 0 ∈ Submodule.span ℂ (Set.range sl41P) := Submodule.subset_span ⟨0, rfl⟩
  have hp1 : sl41P 1 ∈ Submodule.span ℂ (Set.range sl41P) := Submodule.subset_span ⟨1, rfl⟩
  have hp2 : sl41P 2 ∈ Submodule.span ℂ (Set.range sl41P) := Submodule.subset_span ⟨2, rfl⟩
  have hp3 : sl41P 3 ∈ Submodule.span ℂ (Set.range sl41P) := Submodule.subset_span ⟨3, rfl⟩
  fin_cases a <;> fin_cases b <;> dsimp
  · have hEq : SupergradedBracket.anticommutator (sl41Q 0) (sl41Qb 0) =
        (1 / 2 : ℂ) • (sl41P 0 + sl41P 3) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases i <;> fin_cases j <;>
          (simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, pauli, pauli0, pauli3,
            block3, Matrix.mul_apply, Fintype.sum_sum_type]; first | done | norm_num)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp0 hp3)
  · have hEq : SupergradedBracket.anticommutator (sl41Q 0) (sl41Qb 1) =
        (1 / 2 : ℂ) • (sl41P 1 + Complex.I • sl41P 2) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases i <;> fin_cases j <;>
          (simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, pauli, pauli1, pauli2,
            block3, Matrix.mul_apply, Fintype.sum_sum_type]; first | done | norm_num)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp1 (Submodule.smul_mem _ _ hp2))
  · have hEq : SupergradedBracket.anticommutator (sl41Q 1) (sl41Qb 0) =
        (1 / 2 : ℂ) • (sl41P 1 - Complex.I • sl41P 2) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases i <;> fin_cases j <;>
          (simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, pauli, pauli1, pauli2,
            block3, Matrix.mul_apply, Fintype.sum_sum_type]; first | done | norm_num)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hp1 (Submodule.smul_mem _ _ hp2))
  · have hEq : SupergradedBracket.anticommutator (sl41Q 1) (sl41Qb 1) =
        (1 / 2 : ℂ) • (sl41P 0 - sl41P 3) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases i <;> fin_cases j <;>
          (simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, pauli, pauli0, pauli3,
            block3, Matrix.mul_apply, Fintype.sum_sum_type]; first | done | norm_num)
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [SupergradedBracket.anticommutator, sl41Q, sl41Qb, sl41P, block3, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hp0 hp3)

theorem sl41_noncommutative :
    ∃ A B : GLThreeSector 2 1 2 ℂ, A ∈ sl41Submodule ∧ B ∈ sl41Submodule ∧ A * B ≠ B * A := by
  refine ⟨sl41Q 0, sl41Qb 0, sl41Q_mem 0, sl41Qb_mem 0, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inr (Sum.inr 0))
  have hAB : (sl41Q 0 * sl41Qb 0) (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 1 := by
    simp [sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  have hBA : (sl41Qb 0 * sl41Q 0) (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 0 := by
    simp [sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-! ### Per-Grade `Module.finrank` Split `4 ⊕ 4 ⊕ 8 ⊕ 4 ⊕ 4 = 24` for `sl(4|1)` -/

noncomputable def sl41GradeP2Equiv :
    ↥(sl41Submodule ⊓ gradeP2Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blkpm M.1 ij.1 ij.2
  invFun c := ⟨block3 0 0 (Matrix.of fun i j => c (i, j)) 0 0 0 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_sl41Submodule_iff]; simp,
       by rw [mem_gradeP2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeP2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rcases hM with ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩
    rw [h1, h2, h4, h5, h6, h7, h8, h9]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sl41GradeM2Equiv :
    ↥(sl41Submodule ⊓ gradeM2Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blkmp M.1 ij.1 ij.2
  invFun c := ⟨block3 0 0 0 0 0 0 (Matrix.of fun i j => c (i, j)) 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_sl41Submodule_iff]; simp,
       by rw [mem_gradeM2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeM2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rcases hM with ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩
    rw [h1, h2, h3, h4, h5, h6, h8, h9]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def sl41GradeP1Equiv :
    ↥(sl41Submodule ⊓ gradeP1Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) where
  toFun M k := match k with
    | Sum.inl i => blkp0 M.1 i 0
    | Sum.inr j => blk0m M.1 0 j
  invFun c := ⟨block3 0 (Matrix.of fun i _ => c (Sum.inl i)) 0
      0 0 (Matrix.of fun _ j => c (Sum.inr j)) 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_sl41Submodule_iff]; simp,
       by rw [mem_gradeP1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeP1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rcases hM with ⟨h1, h3, h4, h5, h7, h8, h9⟩
    rw [h1, h3, h4, h5, h7, h8, h9]
    have hp0 : (Matrix.of fun (i : Fin 2) (_ : Fin 1) => blkp0 M.1 i 0) = blkp0 M.1 := by
      ext i j; fin_cases j; rfl
    have h0m : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0m M.1 0 j) = blk0m M.1 := by
      ext i j; fin_cases i; rfl
    change block3 0 (Matrix.of fun i _ => blkp0 M.1 i 0) 0 0 0
      (Matrix.of fun _ j => blk0m M.1 0 j) 0 0 0 = _
    rw [hp0, h0m]
  right_inv c := by
    funext k
    rcases k with i | j <;> rfl
  map_add' X Y := by
    funext k
    rcases k with i | j <;> rfl
  map_smul' r X := by
    funext k
    rcases k with i | j <;> rfl

noncomputable def sl41GradeM1Equiv :
    ↥(sl41Submodule ⊓ gradeM1Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) where
  toFun M k := match k with
    | Sum.inl j => blk0p M.1 0 j
    | Sum.inr i => blkm0 M.1 i 0
  invFun c := ⟨block3 0 0 0 (Matrix.of fun _ j => c (Sum.inl j)) 0 0
      0 (Matrix.of fun i _ => c (Sum.inr i)) 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_sl41Submodule_iff]; simp,
       by rw [mem_gradeM1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeM1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rcases hM with ⟨h1, h2, h3, h5, h6, h7, h9⟩
    rw [h1, h2, h3, h5, h6, h7, h9]
    have h0p : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0p M.1 0 j) = blk0p M.1 := by
      ext i j; fin_cases i; rfl
    have hm0 : (Matrix.of fun (i : Fin 2) (_ : Fin 1) => blkm0 M.1 i 0) = blkm0 M.1 := by
      ext i j; fin_cases j; rfl
    change block3 0 0 0 (Matrix.of fun _ j => blk0p M.1 0 j) 0 0 0
      (Matrix.of fun i _ => blkm0 M.1 i 0) 0 = _
    rw [h0p, hm0]
  right_inv c := by
    funext k
    rcases k with j | i <;> rfl
  map_add' X Y := by
    funext k
    rcases k with j | i <;> rfl
  map_smul' r X := by
    funext k
    rcases k with j | i <;> rfl

noncomputable def sl41Grade0Equiv :
    ↥(sl41Submodule ⊓ grade0Submodule 2 1 2 ℂ) ≃ₗ[ℂ]
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ) where
  toFun M k := match k with
    | Sum.inl ij => blkpp M.1 ij.1 ij.2
    | Sum.inr ij => blkmm M.1 ij.1 ij.2
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (Sum.inl (i, j))
    let Amm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (Sum.inr (i, j))
    let A00 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => Matrix.trace App + Matrix.trace Amm
    ⟨block3 App 0 0 0 A00 0 0 0 Amm,
      Submodule.mem_inf.mpr
        ⟨by
          rw [mem_sl41Submodule_iff]
          simp [A00, Matrix.trace],
         by rw [mem_grade0Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hsl := (mem_sl41Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hM := mem_grade0Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rcases hM with ⟨h2, h3, h4, h6, h7, h8⟩
    rw [h2, h3, h4, h6, h7, h8]
    have h00eq : (Matrix.of fun (_ _ : Fin 1) =>
        Matrix.trace (blkpp M.1) + Matrix.trace (blkmm M.1)) = blk00 M.1 := by
      ext i j
      fin_cases i; fin_cases j
      change Matrix.trace (blkpp M.1) + Matrix.trace (blkmm M.1) = blk00 M.1 0 0
      have h00 : Matrix.trace (blk00 M.1) = blk00 M.1 0 0 := by simp [Matrix.trace]
      rw [← h00]
      linear_combination hsl
    change block3 (blkpp M.1) 0 0 0
      (Matrix.of fun _ _ => Matrix.trace (blkpp M.1) + Matrix.trace (blkmm M.1)) 0 0 0 (blkmm M.1) = _
    rw [h00eq]
  right_inv c := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  map_add' X Y := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  map_smul' r X := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

noncomputable def sl41TotalEquiv :
    ↥sl41Submodule ≃ₗ[ℂ]
      ((Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕
        (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ) where
  toFun M k := match k with
    | Sum.inl ij => blkmp M.1 ij.1 ij.2
    | Sum.inr (Sum.inl (Sum.inl j)) => blk0p M.1 0 j
    | Sum.inr (Sum.inl (Sum.inr i)) => blkm0 M.1 i 0
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ij))) => blkpp M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr ij))) => blkmm M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) => blkp0 M.1 i 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) => blk0m M.1 0 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ij))) => blkpm M.1 ij.1 ij.2
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j)))))
    let Amm : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inl (Sum.inr (i, j)))))
    let A00 : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun _ _ => Matrix.trace App + Matrix.trace Amm
    ⟨block3
      App
      (Matrix.of fun i _ => c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))))
      (Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))
      (Matrix.of fun _ j => c (Sum.inr (Sum.inl (Sum.inl j))))
      A00
      (Matrix.of fun _ j => c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))))
      (Matrix.of fun i j => c (Sum.inl (i, j)))
      (Matrix.of fun i _ => c (Sum.inr (Sum.inl (Sum.inr i))))
      Amm,
      by
        rw [mem_sl41Submodule_iff]
        simp [A00, Matrix.trace]⟩
  left_inv M := by
    apply Subtype.ext
    have hsl := (mem_sl41Submodule_iff M.1).mp M.2
    conv_rhs => rw [← block3_eta M.1]
    rw [block3_inj]
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, rfl, ?_, rfl⟩
    · ext i j; fin_cases j; rfl
    · ext i j; fin_cases i; rfl
    · ext i j
      fin_cases i; fin_cases j
      change Matrix.trace (blkpp M.1) + Matrix.trace (blkmm M.1) = blk00 M.1 0 0
      have h00 : Matrix.trace (blk00 M.1) = blk00 M.1 0 0 := by simp [Matrix.trace]
      rw [← h00]
      linear_combination hsl
    · ext i j; fin_cases i; rfl
    · ext i j; fin_cases j; rfl
  right_inv c := by
    funext k
    rcases k with ⟨i, j⟩ | (⟨j | i⟩ | (⟨⟨i, j⟩ | ⟨i, j⟩⟩ | (⟨i | j⟩ | ⟨i, j⟩))) <;> rfl
  map_add' X Y := by
    funext k
    rcases k with ⟨i, j⟩ | (⟨j | i⟩ | (⟨⟨i, j⟩ | ⟨i, j⟩⟩ | (⟨i | j⟩ | ⟨i, j⟩))) <;> rfl
  map_smul' r X := by
    funext k
    rcases k with ⟨i, j⟩ | (⟨j | i⟩ | (⟨⟨i, j⟩ | ⟨i, j⟩⟩ | (⟨i | j⟩ | ⟨i, j⟩))) <;> rfl

theorem finrank_sl41_gradeM2 :
    Module.finrank ℂ ↥(sl41Submodule ⊓ gradeM2Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype sl41GradeM2Equiv]
  decide

theorem finrank_sl41_gradeM1 :
    Module.finrank ℂ ↥(sl41Submodule ⊓ gradeM1Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype sl41GradeM1Equiv]
  decide

theorem finrank_sl41_grade0 :
    Module.finrank ℂ ↥(sl41Submodule ⊓ grade0Submodule 2 1 2 ℂ) = 8 := by
  rw [finrank_of_equiv_fintype sl41Grade0Equiv]
  decide

theorem finrank_sl41_gradeP1 :
    Module.finrank ℂ ↥(sl41Submodule ⊓ gradeP1Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype sl41GradeP1Equiv]
  decide

theorem finrank_sl41_gradeP2 :
    Module.finrank ℂ ↥(sl41Submodule ⊓ gradeP2Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype sl41GradeP2Equiv]
  decide

theorem finrank_sl41 : Module.finrank ℂ sl41Submodule = 24 := by
  rw [finrank_of_equiv_fintype sl41TotalEquiv]
  decide

noncomputable def sl41GradeM2Basis := basisOfEquiv sl41GradeM2Equiv
noncomputable def sl41GradeM1Basis := basisOfEquiv sl41GradeM1Equiv
noncomputable def sl41Grade0Basis := basisOfEquiv sl41Grade0Equiv
noncomputable def sl41GradeP1Basis := basisOfEquiv sl41GradeP1Equiv
noncomputable def sl41GradeP2Basis := basisOfEquiv sl41GradeP2Equiv
noncomputable def sl41TotalBasis := basisOfEquiv sl41TotalEquiv

theorem sl41GradeM2_linearIndependent : LinearIndependent ℂ sl41GradeM2Basis :=
  sl41GradeM2Basis.linearIndependent
theorem sl41GradeM2_span_eq_top : Submodule.span ℂ (Set.range sl41GradeM2Basis) = ⊤ :=
  sl41GradeM2Basis.span_eq
theorem sl41GradeM1_linearIndependent : LinearIndependent ℂ sl41GradeM1Basis :=
  sl41GradeM1Basis.linearIndependent
theorem sl41GradeM1_span_eq_top : Submodule.span ℂ (Set.range sl41GradeM1Basis) = ⊤ :=
  sl41GradeM1Basis.span_eq
theorem sl41Grade0_linearIndependent : LinearIndependent ℂ sl41Grade0Basis :=
  sl41Grade0Basis.linearIndependent
theorem sl41Grade0_span_eq_top : Submodule.span ℂ (Set.range sl41Grade0Basis) = ⊤ :=
  sl41Grade0Basis.span_eq
theorem sl41GradeP1_linearIndependent : LinearIndependent ℂ sl41GradeP1Basis :=
  sl41GradeP1Basis.linearIndependent
theorem sl41GradeP1_span_eq_top : Submodule.span ℂ (Set.range sl41GradeP1Basis) = ⊤ :=
  sl41GradeP1Basis.span_eq
theorem sl41GradeP2_linearIndependent : LinearIndependent ℂ sl41GradeP2Basis :=
  sl41GradeP2Basis.linearIndependent
theorem sl41GradeP2_span_eq_top : Submodule.span ℂ (Set.range sl41GradeP2Basis) = ⊤ :=
  sl41GradeP2Basis.span_eq
theorem sl41Total_linearIndependent : LinearIndependent ℂ sl41TotalBasis :=
  sl41TotalBasis.linearIndependent
theorem sl41Total_span_eq_top : Submodule.span ℂ (Set.range sl41TotalBasis) = ⊤ :=
  sl41TotalBasis.span_eq

/-! ### `su(2,2|1)` Real Form and Complexification Span (`sl(4|1) ≅ su(2,2|1) ⊗ ℂ`) -/

/-- Graded super-adjoint on `gl(2|1|2)`: `(M‡)_{ij} = (-i)^{|i|≠|j|} conj(M_{ji})`. -/
def superAdjoint212 (M : GLThreeSector 2 1 2 ℂ) : GLThreeSector 2 1 2 ℂ :=
  block3
    (blkpp M)ᴴ ((-Complex.I) • (blk0p M)ᴴ) (blkmp M)ᴴ
    ((-Complex.I) • (blkp0 M)ᴴ) (blk00 M)ᴴ ((-Complex.I) • (blkm0 M)ᴴ)
    (blkpm M)ᴴ ((-Complex.I) • (blk0m M)ᴴ) (blkmm M)ᴴ

/-- Indefinite conformal Hermitian form `H_{2,2|1}` on `(2|1|2)`. -/
def H221 : GLThreeSector 2 1 2 ℂ :=
  block3 0 0 1 0 1 0 1 0 0

lemma H221_sq : H221 * H221 = 1 := by
  unfold H221
  rw [block3_mul]
  simp [block3_one]

lemma superAdjoint212_invol (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 (superAdjoint212 M) = M := by
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I,
    neg_neg, smul_smul, Matrix.conjTranspose_conjTranspose]
  have hII : (-Complex.I) * Complex.I = 1 := by
    calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  simp only [hII, one_smul]
  exact block3_eta M

lemma superAdjoint212_add (X Y : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 (X + Y) = superAdjoint212 X + superAdjoint212 Y := by
  unfold superAdjoint212
  rw [block3_add, block3_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm,
      Matrix.conjTranspose_apply] <;> (first | done | ring)

lemma superAdjoint212_neg (X : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 (-X) = -superAdjoint212 X := by
  unfold superAdjoint212
  rw [block3_neg, block3_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm,
      Matrix.conjTranspose_apply]

lemma superAdjoint212_smul (c : ℂ) (X : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 (c • X) = (starRingEnd ℂ c) • superAdjoint212 X := by
  unfold superAdjoint212
  rw [block3_smul, block3_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;>
    simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm,
      Matrix.conjTranspose_apply] <;> (first | done | ring)

lemma superAdjoint212_H221 : superAdjoint212 H221 = H221 := by
  unfold superAdjoint212 H221
  simp

lemma superAdjoint212_mul_even_left {X Y : GLThreeSector 2 1 2 ℂ}
    (hX : parityCond (threeSectorFrame 2 1 2 ℂ) false X) :
    superAdjoint212 (X * Y) = superAdjoint212 Y * superAdjoint212 X := by
  have hblk := (parityCond_false_iff_of_two_ne_zero (two_ne_zero)).mp hX
  rcases hblk with ⟨hp0, h0p, h0m, hm0⟩
  have hX' : X = block3 (blkpp X) 0 (blkpm X) 0 (blk00 X) 0 (blkmp X) 0 (blkmm X) := by
    conv_lhs => rw [← block3_eta X, hp0, h0p, h0m, hm0]
  have hY' : Y = block3 (blkpp Y) (blkp0 Y) (blkpm Y)
      (blk0p Y) (blk00 Y) (blk0m Y) (blkmp Y) (blkm0 Y) (blkmm Y) := (block3_eta Y).symm
  rw [hX', hY', block3_mul]
  unfold superAdjoint212
  rw [block3_mul]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, hp0, h0p, h0m, hm0,
    Matrix.conjTranspose_zero, smul_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_mul, mul_zero, add_zero, zero_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, smul_add,
    Matrix.mul_smul, Matrix.smul_mul]

lemma superAdjoint212_mul_even_right {X Y : GLThreeSector 2 1 2 ℂ}
    (hY : parityCond (threeSectorFrame 2 1 2 ℂ) false Y) :
    superAdjoint212 (X * Y) = superAdjoint212 Y * superAdjoint212 X := by
  have hblk := (parityCond_false_iff_of_two_ne_zero (two_ne_zero)).mp hY
  rcases hblk with ⟨hp0, h0p, h0m, hm0⟩
  have hX' : X = block3 (blkpp X) (blkp0 X) (blkpm X)
      (blk0p X) (blk00 X) (blk0m X) (blkmp X) (blkm0 X) (blkmm X) := (block3_eta X).symm
  have hY' : Y = block3 (blkpp Y) 0 (blkpm Y) 0 (blk00 Y) 0 (blkmp Y) 0 (blkmm Y) := by
    conv_lhs => rw [← block3_eta Y, hp0, h0p, h0m, hm0]
  rw [hX', hY', block3_mul]
  unfold superAdjoint212
  rw [block3_mul]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, hp0, h0p, h0m, hm0,
    Matrix.conjTranspose_zero, smul_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_mul, mul_zero, add_zero, zero_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, smul_add,
    Matrix.mul_smul, Matrix.smul_mul]

lemma superAdjoint212_mul_odd_odd {X Y : GLThreeSector 2 1 2 ℂ}
    (hX : parityCond (threeSectorFrame 2 1 2 ℂ) true X)
    (hY : parityCond (threeSectorFrame 2 1 2 ℂ) true Y) :
    superAdjoint212 (X * Y) = -(superAdjoint212 Y * superAdjoint212 X) := by
  have hblkX := (parityCond_true_iff_of_two_ne_zero (two_ne_zero)).mp hX
  have hblkY := (parityCond_true_iff_of_two_ne_zero (two_ne_zero)).mp hY
  rcases hblkX with ⟨hppX, hpmX, h00X, hmpX, hmmX⟩
  rcases hblkY with ⟨hppY, hpmY, h00Y, hmpY, hmmY⟩
  have hX' : X = block3 0 (blkp0 X) 0 (blk0p X) 0 (blk0m X) 0 (blkm0 X) 0 := by
    conv_lhs => rw [← block3_eta X, hppX, hpmX, h00X, hmpX, hmmX]
  have hY' : Y = block3 0 (blkp0 Y) 0 (blk0p Y) 0 (blk0m Y) 0 (blkm0 Y) 0 := by
    conv_lhs => rw [← block3_eta Y, hppY, hpmY, h00Y, hmpY, hmmY]
  rw [hX', hY', block3_mul]
  unfold superAdjoint212
  rw [block3_mul, block3_neg]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    hppX, hpmX, h00X, hmpX, hmmX, hppY, hpmY, h00Y, hmpY, hmmY,
    Matrix.conjTranspose_zero, smul_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_mul, mul_zero, add_zero, zero_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, neg_zero]
  have hII : (-Complex.I) * (-Complex.I) = -1 := by
    calc (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  simp only [hII, neg_one_smul, neg_neg, neg_add_rev]
  rw [block3_inj]
  refine ⟨rfl, rfl, rfl, rfl, add_comm _ _, rfl, rfl, rfl, rfl⟩

/-- Real-form Lie superalgebra `su(2,2|1)` inside `gl(2|1|2)` over `ℝ`. -/
def su221Submodule : Submodule ℝ (GLThreeSector 2 1 2 ℂ) where
  carrier := { M | supertraceThreeSector M = 0 ∧ superAdjoint212 M * H221 + H221 * M = 0 }
  zero_mem' := ⟨supertraceThreeSector_zero, by
    have hz : superAdjoint212 0 = 0 := by
      have := superAdjoint212_smul 0 (0 : GLThreeSector 2 1 2 ℂ)
      simpa using this
    simp [hz]⟩
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · rw [supertraceThreeSector_add, hX.1, hY.1, add_zero]
    · rw [superAdjoint212_add, add_mul, mul_add]
      calc (superAdjoint212 X * H221 + superAdjoint212 Y * H221) + (H221 * X + H221 * Y)
          = (superAdjoint212 X * H221 + H221 * X) + (superAdjoint212 Y * H221 + H221 * Y) := by
            abel
        _ = 0 + 0 := by rw [hX.2, hY.2]
        _ = 0 := add_zero 0
  smul_mem' r {X} hX := by
    refine ⟨?_, ?_⟩
    · change supertraceThreeSector ((r : ℂ) • X) = 0
      rw [supertraceThreeSector_smul, hX.1, mul_zero]
    · change superAdjoint212 ((r : ℂ) • X) * H221 + H221 * ((r : ℂ) • X) = 0
      rw [superAdjoint212_smul, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        hX.2, smul_zero]

theorem su221_mem_sl41 {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    M ∈ sl41Submodule :=
  hM.1

private lemma superAdjoint212_gradeP2 (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 ((threeSectorFrame 2 1 2 ℂ).gradeP2 M) =
      (threeSectorFrame 2 1 2 ℂ).gradeM2 (superAdjoint212 M) := by
  rw [gradeP2_block3]
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_zero, smul_zero]
  rw [gradeM2_block3]
  simp [superAdjoint212]

private lemma superAdjoint212_gradeM2 (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 ((threeSectorFrame 2 1 2 ℂ).gradeM2 M) =
      (threeSectorFrame 2 1 2 ℂ).gradeP2 (superAdjoint212 M) := by
  rw [gradeM2_block3]
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_zero, smul_zero]
  rw [gradeP2_block3]
  simp [superAdjoint212]

private lemma superAdjoint212_gradeP1 (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 ((threeSectorFrame 2 1 2 ℂ).gradeP1 M) =
      (threeSectorFrame 2 1 2 ℂ).gradeM1 (superAdjoint212 M) := by
  rw [gradeP1_block3]
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_zero, smul_zero]
  rw [gradeM1_block3]
  simp [superAdjoint212]

private lemma superAdjoint212_gradeM1 (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 ((threeSectorFrame 2 1 2 ℂ).gradeM1 M) =
      (threeSectorFrame 2 1 2 ℂ).gradeP1 (superAdjoint212 M) := by
  rw [gradeM1_block3]
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_zero, smul_zero]
  rw [gradeP1_block3]
  simp [superAdjoint212]

private lemma superAdjoint212_grade0 (M : GLThreeSector 2 1 2 ℂ) :
    superAdjoint212 ((threeSectorFrame 2 1 2 ℂ).grade0 M) =
      (threeSectorFrame 2 1 2 ℂ).grade0 (superAdjoint212 M) := by
  rw [grade0_block3]
  unfold superAdjoint212
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    Matrix.conjTranspose_zero, smul_zero]
  rw [grade0_block3]
  simp [superAdjoint212]

lemma mem_su221Submodule_iff (M : GLThreeSector 2 1 2 ℂ) :
    M ∈ su221Submodule ↔
      Matrix.trace (blkpp M) - Matrix.trace (blk00 M) + Matrix.trace (blkmm M) = 0 ∧
      (blkmp M)ᴴ + blkmp M = 0 ∧
      (-Complex.I) • (blk0p M)ᴴ + blkm0 M = 0 ∧
      (blkpp M)ᴴ + blkmm M = 0 ∧
      (blk00 M)ᴴ + blk00 M = 0 ∧
      (-Complex.I) • (blkp0 M)ᴴ + blk0m M = 0 ∧
      (blkpm M)ᴴ + blkpm M = 0 := by
  change (supertraceThreeSector M = 0 ∧ superAdjoint212 M * H221 + H221 * M = 0) ↔ _
  rw [supertraceThreeSector_eq_blk]
  have hmat : superAdjoint212 M * H221 + H221 * M = 0 ↔
      (blkmp M)ᴴ + blkmp M = 0 ∧
      (-Complex.I) • (blk0p M)ᴴ + blkm0 M = 0 ∧
      (blkpp M)ᴴ + blkmm M = 0 ∧
      (-Complex.I) • (blkm0 M)ᴴ + blk0p M = 0 ∧
      (blk00 M)ᴴ + blk00 M = 0 ∧
      (-Complex.I) • (blkp0 M)ᴴ + blk0m M = 0 ∧
      (blkmm M)ᴴ + blkpp M = 0 ∧
      (-Complex.I) • (blk0m M)ᴴ + blkp0 M = 0 ∧
      (blkpm M)ᴴ + blkpm M = 0 := by
    have hM : M = block3 (blkpp M) (blkp0 M) (blkpm M) (blk0p M) (blk00 M) (blk0m M)
        (blkmp M) (blkm0 M) (blkmm M) := (block3_eta M).symm
    conv_lhs => rw [hM]
    unfold superAdjoint212 H221
    simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
      blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3]
    rw [block3_mul, block3_mul, block3_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.one_mul, Matrix.mul_one, one_mul, mul_one, add_zero, zero_add]
    rw [← block3_zero (p := 2) (q := 1) (r := 2) (R := ℂ), block3_inj]
  rw [hmat]
  constructor
  · rintro ⟨htr, h1, h2, h3, _, h5, h6, _, _, h9⟩
    exact ⟨htr, h1, h2, h3, h5, h6, h9⟩
  · rintro ⟨htr, h1, h2, h3, h5, h6, h9⟩
    have h4 : (-Complex.I) • (blkm0 M)ᴴ + blk0p M = 0 := by
      have h2' := congrArg Matrix.conjTranspose h2
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        map_neg, Complex.conj_I, neg_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] at h2'
      have h2'' := congrArg (fun X => (-Complex.I) • X) h2'
      simp only [smul_add, smul_smul, smul_zero] at h2''
      have hII : (-Complex.I) * Complex.I = 1 := by
        calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by norm_num
      rw [hII, one_smul, add_comm] at h2''
      exact h2''
    have h7 : (blkmm M)ᴴ + blkpp M = 0 := by
      have h3' := congrArg Matrix.conjTranspose h3
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm] using h3'
    have h8 : (-Complex.I) • (blk0m M)ᴴ + blkp0 M = 0 := by
      have h6' := congrArg Matrix.conjTranspose h6
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        map_neg, Complex.conj_I, neg_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] at h6'
      have h6'' := congrArg (fun X => (-Complex.I) • X) h6'
      simp only [smul_add, smul_smul, smul_zero] at h6''
      have hII : (-Complex.I) * Complex.I = 1 := by
        calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by norm_num
      rw [hII, one_smul, add_comm] at h6''
      exact h6''
    exact ⟨htr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem su221_gradeP2_mem {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP2 M ∈ su221Submodule := by
  have h := (mem_su221Submodule_iff M).mp hM
  rw [gradeP2_block3, mem_su221Submodule_iff]
  simp [h.2.2.2.2.2.2]

theorem su221_gradeP1_mem {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP1 M ∈ su221Submodule := by
  have h := (mem_su221Submodule_iff M).mp hM
  rw [gradeP1_block3, mem_su221Submodule_iff]
  simpa using h.2.2.2.2.2.1

theorem su221_grade0_mem {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    (threeSectorFrame 2 1 2 ℂ).grade0 M ∈ su221Submodule := by
  have h := (mem_su221Submodule_iff M).mp hM
  rw [grade0_block3, mem_su221Submodule_iff]
  refine ⟨?_, by simp, by simp, ?_, ?_, by simp, by simp⟩
  · simpa using h.1
  · simpa using h.2.2.2.1
  · simpa using h.2.2.2.2.1

theorem su221_gradeM1_mem {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM1 M ∈ su221Submodule := by
  have h := (mem_su221Submodule_iff M).mp hM
  rw [gradeM1_block3, mem_su221Submodule_iff]
  simpa using h.2.2.1

theorem su221_gradeM2_mem {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ su221Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM2 M ∈ su221Submodule := by
  have h := (mem_su221Submodule_iff M).mp hM
  rw [gradeM2_block3, mem_su221Submodule_iff]
  simp [h.2.1]

theorem su221_bracket_mem (p q : Bool) {X Y : GLThreeSector 2 1 2 ℂ}
    (hX : X ∈ su221Submodule) (hY : Y ∈ su221Submodule)
    (hp : parityCond (threeSectorFrame 2 1 2 ℂ) p X)
    (hq : parityCond (threeSectorFrame 2 1 2 ℂ) q Y) :
    gradedBracket true p q X Y ∈ su221Submodule := by
  refine ⟨supertraceThreeSector_superBracket_eq_zero p q hp hq, ?_⟩
  have hXH : superAdjoint212 X * H221 = -(H221 * X) := eq_neg_of_add_eq_zero_left hX.2
  have hYH : superAdjoint212 Y * H221 = -(H221 * Y) := eq_neg_of_add_eq_zero_left hY.2
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.commutator SupergradedBracket.anticommutator
  have hsub : ∀ A B : GLThreeSector 2 1 2 ℂ,
      superAdjoint212 (A - B) = superAdjoint212 A - superAdjoint212 B := by
    intro A B; rw [sub_eq_add_neg, superAdjoint212_add, superAdjoint212_neg, ← sub_eq_add_neg]
  cases p <;> cases q
  · dsimp
    rw [hsub, superAdjoint212_mul_even_left hp, superAdjoint212_mul_even_right hp]
    rw [sub_mul, mul_assoc, hXH, mul_assoc, hYH, mul_neg, mul_neg,
      ← mul_assoc (superAdjoint212 Y), hYH, ← mul_assoc (superAdjoint212 X), hXH]
    noncomm_ring
  · dsimp
    rw [hsub, superAdjoint212_mul_even_left hp, superAdjoint212_mul_even_right hp]
    rw [sub_mul, mul_assoc, hXH, mul_assoc, hYH, mul_neg, mul_neg,
      ← mul_assoc (superAdjoint212 Y), hYH, ← mul_assoc (superAdjoint212 X), hXH]
    noncomm_ring
  · dsimp
    rw [hsub, superAdjoint212_mul_even_right hq, superAdjoint212_mul_even_left hq]
    rw [sub_mul, mul_assoc, hXH, mul_assoc, hYH, mul_neg, mul_neg,
      ← mul_assoc (superAdjoint212 Y), hYH, ← mul_assoc (superAdjoint212 X), hXH]
    noncomm_ring
  · dsimp
    rw [superAdjoint212_add, superAdjoint212_mul_odd_odd hp hq, superAdjoint212_mul_odd_odd hq hp]
    rw [add_mul, neg_mul, neg_mul, mul_assoc, hXH, mul_assoc, hYH, mul_neg, mul_neg,
      ← mul_assoc (superAdjoint212 Y), hYH, ← mul_assoc (superAdjoint212 X), hXH]
    noncomm_ring

theorem sl41Z_grade_mem_su221 : sl41Z_grade ∈ su221Submodule := by
  rw [sl41Z_grade, Z_grade_eq_block3, mem_su221Submodule_iff]
  simp

theorem sl41I_J3_mem_su221 : (Complex.I : ℂ) • sl41J3 ∈ su221Submodule := by
  rw [sl41J3, block3_smul, mem_su221Submodule_iff]
  refine ⟨?_, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · simp [pauli3, Matrix.trace]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.conjTranspose_apply]

theorem sl41I_K3_mem_su221 : (Complex.I : ℂ) • sl41K3 ∈ su221Submodule := by
  rw [sl41K3, block3_smul, mem_su221Submodule_iff]
  refine ⟨?_, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · simp [pauli3, Matrix.trace]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli3, Matrix.conjTranspose_apply, Complex.conj_I, Complex.I_mul_I]

theorem sl41I_R_chiral_mem_su221 : (Complex.I : ℂ) • sl41R_chiral ∈ su221Submodule := by
  rw [sl41R_chiral, block3_smul, mem_su221Submodule_iff]
  refine ⟨?_, by simp, by simp, ?_, ?_, by simp, by simp⟩
  · simp only [blkpp_block3, blk00_block3, blkmm_block3, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

theorem sl41I_P_mem_su221 (μ : Fin 4) : (Complex.I : ℂ) • sl41P μ ∈ su221Submodule := by
  rw [sl41P, block3_smul, mem_su221Submodule_iff]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  simp only [blkpm_block3, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauli0, pauli1, pauli2, pauli3, Matrix.conjTranspose_apply]

theorem sl41Q_add_I_Qb_mem_su221 (a : Fin 2) :
    sl41Q a + (Complex.I : ℂ) • sl41Qb a ∈ su221Submodule := by
  rw [sl41Q, sl41Qb, block3_smul, block3_add, mem_su221Submodule_iff]
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, by simp⟩
  simp only [blkp0_block3, blk0m_block3, zero_add]
  ext i j
  fin_cases i; fin_cases j <;> fin_cases a <;> simp [Matrix.conjTranspose_apply]

theorem sl41I_Q_add_Qb_mem_su221 (a : Fin 2) :
    (Complex.I : ℂ) • sl41Q a + sl41Qb a ∈ su221Submodule := by
  rw [sl41Q, sl41Qb, block3_smul, block3_add, mem_su221Submodule_iff]
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, by simp⟩
  simp only [blkp0_block3, blk0m_block3, add_zero]
  ext i j
  fin_cases i; fin_cases j <;> fin_cases a <;> simp [Matrix.conjTranspose_apply, Complex.I_mul_I]

/-- Real-form involution `φ(M) = - H_{2,2|1} M‡ H_{2,2|1}` whose fixed-point set in `sl(4|1)`
is `su(2,2|1)`. -/
def su221Involution (M : GLThreeSector 2 1 2 ℂ) : GLThreeSector 2 1 2 ℂ :=
  -(H221 * superAdjoint212 M * H221)

private lemma H221_superAdjoint212_H221 (M : GLThreeSector 2 1 2 ℂ) :
    H221 * superAdjoint212 M * H221 =
      block3 (blkmm M)ᴴ ((-Complex.I) • (blk0m M)ᴴ) (blkpm M)ᴴ
             ((-Complex.I) • (blkm0 M)ᴴ) (blk00 M)ᴴ ((-Complex.I) • (blkp0 M)ᴴ)
             (blkmp M)ᴴ ((-Complex.I) • (blk0p M)ᴴ) (blkpp M)ᴴ := by
  unfold H221 superAdjoint212
  rw [block3_mul, block3_mul, block3_inj]
  simp [Matrix.mul_smul]

private lemma supertraceThreeSector_su221Involution (M : GLThreeSector 2 1 2 ℂ) :
    supertraceThreeSector (su221Involution M) = -(starRingEnd ℂ (supertraceThreeSector M)) := by
  unfold su221Involution
  rw [supertraceThreeSector_neg, supertraceThreeSector_eq_blk, supertraceThreeSector_eq_blk,
    H221_superAdjoint212_H221]
  simp only [blkpp_block3, blk00_block3, blkmm_block3, Matrix.trace_conjTranspose,
    map_add, map_sub, Complex.star_def]
  ring

theorem su221_complex_decomp {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ sl41Submodule) :
    ∃ M₁ M₂ : GLThreeSector 2 1 2 ℂ,
      M₁ ∈ su221Submodule ∧ M₂ ∈ su221Submodule ∧ M = M₁ + Complex.I • M₂ := by
  have htr : supertraceThreeSector M = 0 := hM
  have htr_inv : supertraceThreeSector (su221Involution M) = 0 := by
    rw [supertraceThreeSector_su221Involution, htr, map_zero, neg_zero]
  have hH_inv : ∀ X : GLThreeSector 2 1 2 ℂ,
      superAdjoint212 (su221Involution X) = -(H221 * X * H221) := by
    intro X
    unfold su221Involution
    rw [superAdjoint212_neg, superAdjoint212_mul_even_right, superAdjoint212_mul_even_left,
      superAdjoint212_H221, superAdjoint212_invol]
    · simp only [mul_assoc]
    · rw [parityCond_false_iff_of_two_ne_zero two_ne_zero]
      simp [H221]
    · rw [parityCond_false_iff_of_two_ne_zero two_ne_zero]
      simp [H221]
  have hM1_mem : (1 / 2 : ℂ) • (M + su221Involution M) ∈ su221Submodule := by
    refine ⟨?_, ?_⟩
    · rw [supertraceThreeSector_smul, supertraceThreeSector_add, htr, htr_inv, add_zero, mul_zero]
    · rw [superAdjoint212_smul, superAdjoint212_add, hH_inv M]
      have hconj : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        simp [map_ofNat]
      rw [hconj, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      have hzero : (superAdjoint212 M + -(H221 * M * H221)) * H221 +
          H221 * (M + su221Involution M) = 0 := by
        unfold su221Involution
        have hH1 : ∀ A : GLThreeSector 2 1 2 ℂ, (H221 * A * H221) * H221 = H221 * A := fun A => by
          rw [mul_assoc, H221_sq, mul_one]
        have hH2 : ∀ A : GLThreeSector 2 1 2 ℂ, H221 * (H221 * A * H221) = A * H221 := fun A => by
          rw [← mul_assoc H221, ← mul_assoc H221, H221_sq, one_mul]
        rw [add_mul, neg_mul, hH1, mul_add, mul_neg, hH2]
        abel
      rw [hzero, smul_zero]
  have hM2_mem : (-Complex.I / 2 : ℂ) • (M - su221Involution M) ∈ su221Submodule := by
    refine ⟨?_, ?_⟩
    · rw [supertraceThreeSector_smul, supertraceThreeSector_sub, htr, htr_inv, sub_zero, mul_zero]
    · have hsub : superAdjoint212 (M - su221Involution M) =
          superAdjoint212 M - superAdjoint212 (su221Involution M) := by
        rw [sub_eq_add_neg, superAdjoint212_add, superAdjoint212_neg, ← sub_eq_add_neg]
      rw [superAdjoint212_smul, hsub, hH_inv M]
      have hconj : starRingEnd ℂ (-Complex.I / 2 : ℂ) = -(-Complex.I / 2 : ℂ) := by
        simp [map_div₀, Complex.conj_I, map_ofNat]
        ring
      rw [hconj, neg_smul, neg_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, ← smul_add]
      have hzero : -((superAdjoint212 M - -(H221 * M * H221)) * H221) +
          H221 * (M - su221Involution M) = 0 := by
        unfold su221Involution
        have hH1 : ∀ A : GLThreeSector 2 1 2 ℂ, (H221 * A * H221) * H221 = H221 * A := fun A => by
          rw [mul_assoc, H221_sq, mul_one]
        have hH2 : ∀ A : GLThreeSector 2 1 2 ℂ, H221 * (H221 * A * H221) = A * H221 := fun A => by
          rw [← mul_assoc H221, ← mul_assoc H221, H221_sq, one_mul]
        rw [sub_neg_eq_add, add_mul, hH1, neg_add_rev, sub_eq_add_neg, neg_neg, mul_add, hH2]
        abel
      rw [hzero, smul_zero]
  refine ⟨(1 / 2 : ℂ) • (M + su221Involution M), (-Complex.I / 2 : ℂ) • (M - su221Involution M),
    hM1_mem, hM2_mem, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hII : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 1 / 2 := by norm_num
  calc M i j = (1 / 2 : ℂ) * (M i j + su221Involution M i j) +
        (1 / 2 : ℂ) * (M i j - su221Involution M i j) := by ring
    _ = (1 / 2 : ℂ) * (M i j + su221Involution M i j) +
        Complex.I * ((-Complex.I / 2 : ℂ) * (M i j - su221Involution M i j)) := by
        rw [← mul_assoc, hII]

theorem su221_span_complex :
    Submodule.span ℂ (su221Submodule : Set (GLThreeSector 2 1 2 ℂ)) = sl41Submodule := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro M hM
    exact su221_mem_sl41 hM
  · intro M hM
    rcases su221_complex_decomp hM with ⟨M₁, M₂, hM₁, hM₂, rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span hM₁)
      (Submodule.smul_mem _ Complex.I (Submodule.subset_span hM₂))

end Family1_Sl41

/-! ## 3. Family 2: `{0, +1, +2}` Weyl Super-Poincaré Subalgebra (`(2|1|2)`, dim `14 = 0 ⊕ 0 ⊕ 6 ⊕ 4 ⊕ 4`) -/

section Family2_SuperPoincare

/-- Weyl `N = 1` Lorentz rotation generators `J_k^{Weyl} = (1/2) diag(σ_k, 0₁, σ_k)`. -/
def weylJ (k : Fin 3) : GLThreeSector 2 1 2 ℂ :=
  block3 ((1 / 2 : ℂ) • pauliSucc k) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • pauliSucc k)

/-- Weyl `N = 1` Lorentz boost generators `K_k^{Weyl} = (-i/2) diag(σ_k, 0₁, -σ_k)`. -/
def weylK (k : Fin 3) : GLThreeSector 2 1 2 ℂ :=
  block3 ((-Complex.I / 2 : ℂ) • pauliSucc k) 0 0 0 0 0 0 0 ((Complex.I / 2 : ℂ) • pauliSucc k)

def J3_weyl : GLThreeSector 2 1 2 ℂ := weylJ 2
def K3_weyl : GLThreeSector 2 1 2 ℂ := weylK 2

theorem sl41J3_eq_two_smul_J3_weyl : sl41J3 = (2 : ℂ) • J3_weyl := by
  unfold sl41J3 J3_weyl weylJ
  rw [block3_smul]
  simp [pauliSucc, smul_smul]

theorem sl41K3_eq_neg_two_smul_K3_weyl : sl41K3 = (-2 : ℂ) • K3_weyl := by
  unfold sl41K3 K3_weyl weylK
  rw [block3_smul]
  simp only [pauliSucc, smul_smul, smul_zero]
  have h1 : (-2 : ℂ) * (-Complex.I / 2) = Complex.I := by ring
  have h2 : (-2 : ℂ) * (Complex.I / 2) = -Complex.I := by ring
  rw [h1, h2]

/-- `{0, +1, +2}` parabolic Weyl super-Poincaré submodule of `gl(2|1|2)`. -/
def superPoincareSubmodule : Submodule ℂ (GLThreeSector 2 1 2 ℂ) where
  carrier := { M | blk0p M = 0 ∧ blkm0 M = 0 ∧ blkmp M = 0 ∧ blk00 M = 0 ∧
    Matrix.trace (blkpp M) = 0 ∧ Matrix.trace (blkmm M) = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change blk0p X + blk0p Y = 0; rw [hX.1, hY.1, add_zero]
    · change blkm0 X + blkm0 Y = 0; rw [hX.2.1, hY.2.1, add_zero]
    · change blkmp X + blkmp Y = 0; rw [hX.2.2.1, hY.2.2.1, add_zero]
    · change blk00 X + blk00 Y = 0; rw [hX.2.2.2.1, hY.2.2.2.1, add_zero]
    · change Matrix.trace (blkpp X + blkpp Y) = 0
      rw [Matrix.trace_add, hX.2.2.2.2.1, hY.2.2.2.2.1, add_zero]
    · change Matrix.trace (blkmm X + blkmm Y) = 0
      rw [Matrix.trace_add, hX.2.2.2.2.2, hY.2.2.2.2.2, add_zero]
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change c • blk0p X = 0; rw [hX.1, smul_zero]
    · change c • blkm0 X = 0; rw [hX.2.1, smul_zero]
    · change c • blkmp X = 0; rw [hX.2.2.1, smul_zero]
    · change c • blk00 X = 0; rw [hX.2.2.2.1, smul_zero]
    · change Matrix.trace (c • blkpp X) = 0
      rw [Matrix.trace_smul, hX.2.2.2.2.1, smul_zero]
    · change Matrix.trace (c • blkmm X) = 0
      rw [Matrix.trace_smul, hX.2.2.2.2.2, smul_zero]

lemma mem_superPoincareSubmodule_iff (M : GLThreeSector 2 1 2 ℂ) :
    M ∈ superPoincareSubmodule ↔
      blk0p M = 0 ∧ blkm0 M = 0 ∧ blkmp M = 0 ∧ blk00 M = 0 ∧
      Matrix.trace (blkpp M) = 0 ∧ Matrix.trace (blkmm M) = 0 := Iff.rfl

theorem superPoincare_mem_sl41 {M : GLThreeSector 2 1 2 ℂ}
    (hM : M ∈ superPoincareSubmodule) : M ∈ sl41Submodule := by
  rw [mem_sl41Submodule_iff, hM.2.2.2.1, Matrix.trace_zero, hM.2.2.2.2.1, hM.2.2.2.2.2]
  norm_num

theorem superPoincare_gradeP2_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ superPoincareSubmodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP2 X ∈ superPoincareSubmodule := by
  rw [gradeP2_block3, mem_superPoincareSubmodule_iff]
  simp

theorem superPoincare_gradeP1_mem {X : GLThreeSector 2 1 2 ℂ} (_ : X ∈ superPoincareSubmodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP1 X ∈ superPoincareSubmodule := by
  rw [gradeP1_block3, mem_superPoincareSubmodule_iff]
  simp

theorem superPoincare_grade0_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ superPoincareSubmodule) :
    (threeSectorFrame 2 1 2 ℂ).grade0 X ∈ superPoincareSubmodule := by
  rw [grade0_block3, mem_superPoincareSubmodule_iff]
  simp [hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2]

theorem superPoincare_gradeM1_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ superPoincareSubmodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM1 X ∈ superPoincareSubmodule := by
  rw [gradeM1_block3, mem_superPoincareSubmodule_iff]
  simp [hX.1, hX.2.1]

theorem superPoincare_gradeM2_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ superPoincareSubmodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM2 X ∈ superPoincareSubmodule := by
  rw [gradeM2_block3, mem_superPoincareSubmodule_iff]
  simp [hX.2.2.1]

theorem superPoincare_bracket_mem (p q : Bool) {X Y : GLThreeSector 2 1 2 ℂ}
    (hX : X ∈ superPoincareSubmodule) (hY : Y ∈ superPoincareSubmodule)
    (hp : parityCond (threeSectorFrame 2 1 2 ℂ) p X)
    (hq : parityCond (threeSectorFrame 2 1 2 ℂ) q Y) :
    gradedBracket true p q X Y ∈ superPoincareSubmodule := by
  rcases hX with ⟨hX0p, hXm0, hXmp, hX00, hXtrp, hXtrm⟩
  rcases hY with ⟨hY0p, hYm0, hYmp, hY00, hYtrp, hYtrm⟩
  have hmul : ∀ A B : GLThreeSector 2 1 2 ℂ,
      blk0p A = 0 → blkm0 A = 0 → blkmp A = 0 → blk00 A = 0 →
      blk0p B = 0 → blkm0 B = 0 → blkmp B = 0 → blk00 B = 0 →
      blk0p (A * B) = 0 ∧ blkm0 (A * B) = 0 ∧ blkmp (A * B) = 0 ∧ blk00 (A * B) = 0 ∧
      blkpp (A * B) = blkpp A * blkpp B ∧ blkmm (A * B) = blkmm A * blkmm B := by
    intro A B hA0p hAm0 hAmp hA00 hB0p hBm0 hBmp hB00
    have hAB : A * B =
        block3 (blkpp A) (blkp0 A) (blkpm A) 0 0 (blk0m A) 0 0 (blkmm A) *
        block3 (blkpp B) (blkp0 B) (blkpm B) 0 0 (blk0m B) 0 0 (blkmm B) := by
      conv_lhs => rw [← block3_eta A, ← block3_eta B, hA0p, hAm0, hAmp, hA00, hB0p, hBm0, hBmp, hB00]
    rw [hAB, block3_mul]
    simp
  have hXY := hmul X Y hX0p hXm0 hXmp hX00 hY0p hYm0 hYmp hY00
  have hYX := hmul Y X hY0p hYm0 hYmp hY00 hX0p hXm0 hXmp hX00
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.commutator SupergradedBracket.anticommutator
  cases p <;> cases q
  · dsimp
    rw [mem_superPoincareSubmodule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change blk0p (X * Y) - blk0p (Y * X) = 0; rw [hXY.1, hYX.1, sub_zero]
    · change blkm0 (X * Y) - blkm0 (Y * X) = 0; rw [hXY.2.1, hYX.2.1, sub_zero]
    · change blkmp (X * Y) - blkmp (Y * X) = 0; rw [hXY.2.2.1, hYX.2.2.1, sub_zero]
    · change blk00 (X * Y) - blk00 (Y * X) = 0; rw [hXY.2.2.2.1, hYX.2.2.2.1, sub_zero]
    · change Matrix.trace (blkpp (X * Y) - blkpp (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.1, hYX.2.2.2.2.1, Matrix.trace_mul_comm, sub_self]
    · change Matrix.trace (blkmm (X * Y) - blkmm (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.2, hYX.2.2.2.2.2, Matrix.trace_mul_comm, sub_self]
  · dsimp
    have _ := (parityCond_false_iff_of_two_ne_zero two_ne_zero).mp hp
    have _ := (parityCond_true_iff_of_two_ne_zero two_ne_zero).mp hq
    rw [mem_superPoincareSubmodule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change blk0p (X * Y) - blk0p (Y * X) = 0; rw [hXY.1, hYX.1, sub_zero]
    · change blkm0 (X * Y) - blkm0 (Y * X) = 0; rw [hXY.2.1, hYX.2.1, sub_zero]
    · change blkmp (X * Y) - blkmp (Y * X) = 0; rw [hXY.2.2.1, hYX.2.2.1, sub_zero]
    · change blk00 (X * Y) - blk00 (Y * X) = 0; rw [hXY.2.2.2.1, hYX.2.2.2.1, sub_zero]
    · change Matrix.trace (blkpp (X * Y) - blkpp (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.1, hYX.2.2.2.2.1, Matrix.trace_mul_comm, sub_self]
    · change Matrix.trace (blkmm (X * Y) - blkmm (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.2, hYX.2.2.2.2.2, Matrix.trace_mul_comm, sub_self]
  · dsimp
    have _ := (parityCond_true_iff_of_two_ne_zero two_ne_zero).mp hp
    have _ := (parityCond_false_iff_of_two_ne_zero two_ne_zero).mp hq
    rw [mem_superPoincareSubmodule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change blk0p (X * Y) - blk0p (Y * X) = 0; rw [hXY.1, hYX.1, sub_zero]
    · change blkm0 (X * Y) - blkm0 (Y * X) = 0; rw [hXY.2.1, hYX.2.1, sub_zero]
    · change blkmp (X * Y) - blkmp (Y * X) = 0; rw [hXY.2.2.1, hYX.2.2.1, sub_zero]
    · change blk00 (X * Y) - blk00 (Y * X) = 0; rw [hXY.2.2.2.1, hYX.2.2.2.1, sub_zero]
    · change Matrix.trace (blkpp (X * Y) - blkpp (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.1, hYX.2.2.2.2.1, Matrix.trace_mul_comm, sub_self]
    · change Matrix.trace (blkmm (X * Y) - blkmm (Y * X)) = 0
      rw [Matrix.trace_sub, hXY.2.2.2.2.2, hYX.2.2.2.2.2, Matrix.trace_mul_comm, sub_self]
  · dsimp
    have hXp := (parityCond_true_iff_of_two_ne_zero two_ne_zero).mp hp
    have hYq := (parityCond_true_iff_of_two_ne_zero two_ne_zero).mp hq
    rw [mem_superPoincareSubmodule_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change blk0p (X * Y) + blk0p (Y * X) = 0; rw [hXY.1, hYX.1, add_zero]
    · change blkm0 (X * Y) + blkm0 (Y * X) = 0; rw [hXY.2.1, hYX.2.1, add_zero]
    · change blkmp (X * Y) + blkmp (Y * X) = 0; rw [hXY.2.2.1, hYX.2.2.1, add_zero]
    · change blk00 (X * Y) + blk00 (Y * X) = 0; rw [hXY.2.2.2.1, hYX.2.2.2.1, add_zero]
    · change Matrix.trace (blkpp (X * Y) + blkpp (Y * X)) = 0
      rw [Matrix.trace_add, hXY.2.2.2.2.1, hYX.2.2.2.2.1, hXp.1, hYq.1, zero_mul, Matrix.trace_zero,
        add_zero]
    · change Matrix.trace (blkmm (X * Y) + blkmm (Y * X)) = 0
      rw [Matrix.trace_add, hXY.2.2.2.2.2, hYX.2.2.2.2.2, hXp.2.2.2.2, hYq.2.2.2.2, zero_mul,
        Matrix.trace_zero, add_zero]

/-- `{0, +1, +2}` Weyl super-Poincaré algebra as a `FiveGradedObj ℂ` (`isSuperalgebra = true`). -/
def superPoincareObj : FiveGradedObj ℂ :=
  subalgebraThreeSectorObj 2 1 2 ℂ true superPoincareSubmodule
    superPoincare_gradeP2_mem superPoincare_gradeP1_mem superPoincare_grade0_mem
    superPoincare_gradeM1_mem superPoincare_gradeM2_mem superPoincare_bracket_mem

/-- Canonical `ThreeSectorRealization` of `superPoincareObj` inside `gl(2|1|2)`. -/
def superPoincareRealization : ThreeSectorRealization superPoincareObj 2 1 2 :=
  subalgebraThreeSectorRealization 2 1 2 ℂ true superPoincareSubmodule
    superPoincare_gradeP2_mem superPoincare_gradeP1_mem superPoincare_grade0_mem
    superPoincare_gradeM1_mem superPoincare_gradeM2_mem superPoincare_bracket_mem

/-- Injective `FiveGradedHom` embedding `{0,+1,+2}` super-Poincaré into `sl(4|1)`. -/
def superPoincareToSl41 : superPoincareObj ⟶ sl41Obj where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 1 2 ℂ)
  map_sub := superPoincare_mem_sl41
  map_gradeP2 := fun _ => rfl
  map_gradeP1 := fun _ => rfl
  map_grade0 := fun _ => rfl
  map_gradeM1 := fun _ => rfl
  map_gradeM2 := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

theorem superPoincareToSl41_injective : Function.Injective superPoincareToSl41.toNonUnitalAlgHom :=
  Function.injective_id

theorem sl41Z_grade_not_mem_superPoincare : sl41Z_grade ∉ superPoincareSubmodule := by
  intro h
  have htr := h.2.2.2.2.1
  rw [sl41Z_grade, Z_grade_eq_block3, blkpp_block3, Matrix.trace_one, Fintype.card_fin] at htr
  norm_num at htr

theorem sl41R_chiral_not_mem_superPoincare : sl41R_chiral ∉ superPoincareSubmodule := by
  intro h
  have h00 := h.2.2.2.1
  rw [sl41R_chiral, blk00_block3] at h00
  have h0 := congrFun (congrFun h00 0) 0
  simp [Matrix.one_apply] at h0

lemma weylJ_mem_superPoincare (k : Fin 3) : weylJ k ∈ superPoincareSubmodule := by
  rw [weylJ, mem_superPoincareSubmodule_iff]
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
  · fin_cases k <;> simp [pauliSucc, pauli1, pauli2, pauli3, Matrix.trace]

lemma weylK_mem_superPoincare (k : Fin 3) : weylK k ∈ superPoincareSubmodule := by
  rw [weylK, mem_superPoincareSubmodule_iff]
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
  · fin_cases k <;> simp [pauliSucc, pauli1, pauli2, pauli3, Matrix.trace]

lemma sl41Q_mem_superPoincare (a : Fin 2) : sl41Q a ∈ superPoincareSubmodule := by
  rw [sl41Q, mem_superPoincareSubmodule_iff]; simp

lemma sl41Qb_mem_superPoincare (b : Fin 2) : sl41Qb b ∈ superPoincareSubmodule := by
  rw [sl41Qb, mem_superPoincareSubmodule_iff]; simp

lemma sl41P_mem_superPoincare (μ : Fin 4) : sl41P μ ∈ superPoincareSubmodule := by
  rw [sl41P, mem_superPoincareSubmodule_iff]; simp

theorem weyl_J3_K3_comm : SupergradedBracket.commutator J3_weyl K3_weyl = 0 := by
  unfold SupergradedBracket.commutator J3_weyl K3_weyl weylJ weylK
  simp [block3_mul, smul_smul, mul_comm]

private lemma pauli_comm_01 :
    pauli1 * pauli2 - pauli2 * pauli1 = (2 * Complex.I) • pauli3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two];
     first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))

private lemma pauli_comm_12 :
    pauli2 * pauli3 - pauli3 * pauli2 = (2 * Complex.I) • pauli1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two];
     first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))

private lemma pauli_comm_20 :
    pauli3 * pauli1 - pauli1 * pauli3 = (2 * Complex.I) • pauli2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two];
     first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))

theorem weyl_so13_relations :
    SupergradedBracket.commutator (weylJ 0) (weylJ 1) = Complex.I • weylJ 2 ∧
    SupergradedBracket.commutator (weylJ 1) (weylJ 2) = Complex.I • weylJ 0 ∧
    SupergradedBracket.commutator (weylJ 2) (weylJ 0) = Complex.I • weylJ 1 ∧
    SupergradedBracket.commutator (weylJ 0) (weylK 1) = Complex.I • weylK 2 ∧
    SupergradedBracket.commutator (weylJ 1) (weylK 2) = Complex.I • weylK 0 ∧
    SupergradedBracket.commutator (weylJ 2) (weylK 0) = Complex.I • weylK 1 ∧
    SupergradedBracket.commutator (weylK 0) (weylK 1) = (-Complex.I) • weylJ 2 ∧
    SupergradedBracket.commutator (weylK 1) (weylK 2) = (-Complex.I) • weylJ 0 ∧
    SupergradedBracket.commutator (weylK 2) (weylK 0) = (-Complex.I) • weylJ 1 := by
  have hdiag : ∀ (a b c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A * B - B * A = c • C →
      (a • A) * (b • B) - (b • B) * (a • A) = (a * b * c) • C := by
    intro a b c A B C hABC
    calc (a • A) * (b • B) - (b • B) * (a • A)
        = (a * b) • (A * B - B * A) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, mul_comm b a, ← smul_sub]
      _ = (a * b * c) • C := by rw [hABC, smul_smul]
  have hJJ : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A * B - B * A = (2 * Complex.I) • C →
      SupergradedBracket.commutator
          (block3 (p := 2) (q := 1) (r := 2) ((1 / 2 : ℂ) • A) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • A))
          (block3 (p := 2) (q := 1) (r := 2) ((1 / 2 : ℂ) • B) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • B)) =
        Complex.I • block3 (p := 2) (q := 1) (r := 2)
          ((1 / 2 : ℂ) • C) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • C) := by
    intro A B C hABC
    unfold SupergradedBracket.commutator
    rw [block3_mul, block3_mul, block3_sub, block3_smul, block3_inj]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, sub_self]
    have hs : ((1 / 2 : ℂ) * (1 / 2 : ℂ) * (2 * Complex.I)) • C = (Complex.I * (1 / 2 : ℂ)) • C := by
      congr 1; ring
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩ <;>
    · rw [hdiag (1 / 2) (1 / 2) (2 * Complex.I) A B C hABC, smul_smul, ← hs]
  have hJK : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A * B - B * A = (2 * Complex.I) • C →
      SupergradedBracket.commutator
          (block3 (p := 2) (q := 1) (r := 2) ((1 / 2 : ℂ) • A) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • A))
          (block3 (p := 2) (q := 1) (r := 2) ((-Complex.I / 2 : ℂ) • B) 0 0 0 0 0 0 0 ((Complex.I / 2 : ℂ) • B)) =
        Complex.I • block3 (p := 2) (q := 1) (r := 2)
          ((-Complex.I / 2 : ℂ) • C) 0 0 0 0 0 0 0 ((Complex.I / 2 : ℂ) • C) := by
    intro A B C hABC
    unfold SupergradedBracket.commutator
    rw [block3_mul, block3_mul, block3_sub, block3_smul, block3_inj]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, sub_self]
    have hs1 : ((1 / 2 : ℂ) * (-Complex.I / 2) * (2 * Complex.I)) • C =
        (Complex.I * (-Complex.I / 2)) • C := by
      congr 1; ring
    have hs2 : ((1 / 2 : ℂ) * (Complex.I / 2) * (2 * Complex.I)) • C =
        (Complex.I * (Complex.I / 2)) • C := by
      congr 1; ring
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · rw [hdiag (1 / 2) (-Complex.I / 2) (2 * Complex.I) A B C hABC, smul_smul, ← hs1]
    · rw [hdiag (1 / 2) (Complex.I / 2) (2 * Complex.I) A B C hABC, smul_smul, ← hs2]
  have hKK : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℂ),
      A * B - B * A = (2 * Complex.I) • C →
      SupergradedBracket.commutator
          (block3 (p := 2) (q := 1) (r := 2) ((-Complex.I / 2 : ℂ) • A) 0 0 0 0 0 0 0 ((Complex.I / 2 : ℂ) • A))
          (block3 (p := 2) (q := 1) (r := 2) ((-Complex.I / 2 : ℂ) • B) 0 0 0 0 0 0 0 ((Complex.I / 2 : ℂ) • B)) =
        (-Complex.I) • block3 (p := 2) (q := 1) (r := 2)
          ((1 / 2 : ℂ) • C) 0 0 0 0 0 0 0 ((1 / 2 : ℂ) • C) := by
    intro A B C hABC
    unfold SupergradedBracket.commutator
    rw [block3_mul, block3_mul, block3_sub, block3_smul, block3_inj]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero, sub_self]
    have hs1 : ((-Complex.I / 2 : ℂ) * (-Complex.I / 2) * (2 * Complex.I)) • C =
        ((-Complex.I) * (1 / 2 : ℂ)) • C := by
      congr 1
      calc (-Complex.I / 2 : ℂ) * (-Complex.I / 2) * (2 * Complex.I)
          = (Complex.I * Complex.I) * (Complex.I / 2) := by ring
        _ = (-Complex.I) * (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    have hs2 : ((Complex.I / 2 : ℂ) * (Complex.I / 2) * (2 * Complex.I)) • C =
        ((-Complex.I) * (1 / 2 : ℂ)) • C := by
      congr 1
      calc (Complex.I / 2 : ℂ) * (Complex.I / 2) * (2 * Complex.I)
          = (Complex.I * Complex.I) * (Complex.I / 2) := by ring
        _ = (-Complex.I) * (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · rw [hdiag (-Complex.I / 2) (-Complex.I / 2) (2 * Complex.I) A B C hABC, smul_smul, ← hs1]
    · rw [hdiag (Complex.I / 2) (Complex.I / 2) (2 * Complex.I) A B C hABC, smul_smul, ← hs2]
  dsimp only [weylJ, weylK, pauliSucc]
  exact ⟨hJJ _ _ _ pauli_comm_01, hJJ _ _ _ pauli_comm_12, hJJ _ _ _ pauli_comm_20,
         hJK _ _ _ pauli_comm_01, hJK _ _ _ pauli_comm_12, hJK _ _ _ pauli_comm_20,
         hKK _ _ _ pauli_comm_01, hKK _ _ _ pauli_comm_12, hKK _ _ _ pauli_comm_20⟩

theorem superPoincareSubmodule_eq_span :
    superPoincareSubmodule =
      Submodule.span ℂ
        (Set.range weylJ ∪ Set.range weylK ∪ Set.range sl41Q ∪ Set.range sl41Qb ∪ Set.range sl41P) := by
  apply le_antisymm
  · intro M hM
    set S := Submodule.span ℂ
      (Set.range weylJ ∪ Set.range weylK ∪ Set.range sl41Q ∪ Set.range sl41Qb ∪ Set.range sl41P)
    have hweylJ : ∀ k : Fin 3, weylJ k ∈ S := fun k =>
      Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩))))
    have hweylK : ∀ k : Fin 3, weylK k ∈ S := fun k =>
      Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))))
    have hslQ : ∀ a : Fin 2, sl41Q a ∈ S := fun a =>
      Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
    have hslQb : ∀ b : Fin 2, sl41Qb b ∈ S := fun b =>
      Submodule.subset_span (Or.inl (Or.inr ⟨b, rfl⟩))
    have hslP : ∀ μ : Fin 4, sl41P μ ∈ S := fun μ =>
      Submodule.subset_span (Or.inr ⟨μ, rfl⟩)
    let Jplus (k : Fin 3) : GLThreeSector 2 1 2 ℂ := weylJ k + Complex.I • weylK k
    let Jminus (k : Fin 3) : GLThreeSector 2 1 2 ℂ := weylJ k - Complex.I • weylK k
    have hJp_mem : ∀ k, Jplus k ∈ S := fun k =>
      Submodule.add_mem _ (hweylJ k) (Submodule.smul_mem _ _ (hweylK k))
    have hJm_mem : ∀ k, Jminus k ∈ S := fun k =>
      Submodule.sub_mem _ (hweylJ k) (Submodule.smul_mem _ _ (hweylK k))
    have hJp_eq : ∀ k, Jplus k = block3 (pauliSucc k) 0 0 0 0 0 0 0 0 := by
      intro k
      dsimp only [Jplus, weylJ, weylK]
      rw [block3_smul, block3_add, block3_inj]
      refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc (1 / 2 : ℂ) * pauliSucc k i j + Complex.I * ((-Complex.I / 2) * pauliSucc k i j)
            = ((1 / 2 : ℂ) - (Complex.I * Complex.I) / 2) * pauliSucc k i j := by ring
          _ = pauliSucc k i j := by rw [Complex.I_mul_I]; ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc (1 / 2 : ℂ) * pauliSucc k i j + Complex.I * ((Complex.I / 2) * pauliSucc k i j)
            = ((1 / 2 : ℂ) + (Complex.I * Complex.I) / 2) * pauliSucc k i j := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
    have hJm_eq : ∀ k, Jminus k = block3 0 0 0 0 0 0 0 0 (pauliSucc k) := by
      intro k
      dsimp only [Jminus, weylJ, weylK]
      rw [block3_smul, block3_sub, block3_inj]
      refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      · ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        calc (1 / 2 : ℂ) * pauliSucc k i j - Complex.I * ((-Complex.I / 2) * pauliSucc k i j)
            = ((1 / 2 : ℂ) + (Complex.I * Complex.I) / 2) * pauliSucc k i j := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      · ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        calc (1 / 2 : ℂ) * pauliSucc k i j - Complex.I * ((Complex.I / 2) * pauliSucc k i j)
            = ((1 / 2 : ℂ) - (Complex.I * Complex.I) / 2) * pauliSucc k i j := by ring
          _ = pauliSucc k i j := by rw [Complex.I_mul_I]; ring
    have hMblk := hM
    let Mpp := blkpp M 0 0 • Jplus 2 + ((blkpp M 0 1 + blkpp M 1 0) / 2) • Jplus 0 +
      (Complex.I * (blkpp M 0 1 - blkpp M 1 0) / 2) • Jplus 1
    let Mmm := blkmm M 0 0 • Jminus 2 + ((blkmm M 0 1 + blkmm M 1 0) / 2) • Jminus 0 +
      (Complex.I * (blkmm M 0 1 - blkmm M 1 0) / 2) • Jminus 1
    let Mp0 := blk0m M 0 0 • sl41Qb 0 + blk0m M 0 1 • sl41Qb 1 +
      blkp0 M 0 0 • sl41Q 0 + blkp0 M 1 0 • sl41Q 1
    let Mpm := ((blkpm M 0 0 + blkpm M 1 1) / 2) • sl41P 0 +
      ((blkpm M 0 1 + blkpm M 1 0) / 2) • sl41P 1 +
      (Complex.I * (blkpm M 0 1 - blkpm M 1 0) / 2) • sl41P 2 +
      ((blkpm M 0 0 - blkpm M 1 1) / 2) • sl41P 3
    have hdecomp : M = Mpp + Mmm + Mp0 + Mpm := by
      have htrpp : blkpp M 1 1 = -blkpp M 0 0 := by
        have ht := hMblk.2.2.2.2.1
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
        exact eq_neg_of_add_eq_zero_right ht
      have htrmm : blkmm M 1 1 = -blkmm M 0 0 := by
        have ht := hMblk.2.2.2.2.2
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
        exact eq_neg_of_add_eq_zero_right ht
      conv_lhs => rw [← block3_eta M, hMblk.1, hMblk.2.1, hMblk.2.2.1, hMblk.2.2.2.1]
      dsimp only [Mpp, Mmm, Mp0, Mpm]
      rw [hJp_eq 0, hJp_eq 1, hJp_eq 2, hJm_eq 0, hJm_eq 1, hJm_eq 2]
      unfold sl41Q sl41Qb sl41P
      simp only [block3_smul, block3_add, smul_zero, add_zero, zero_add]
      rw [block3_inj]
      refine ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          (simp [pauliSucc, pauli1, pauli2, pauli3, htrpp];
           first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · ext i j; fin_cases i <;> fin_cases j <;>
          (simp [pauli, pauli0, pauli1, pauli2, pauli3];
           first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · ext i j; fin_cases i <;> fin_cases j <;>
          (simp [pauliSucc, pauli1, pauli2, pauli3, htrmm];
           first | done | (ring_nf; try rw [Complex.I_sq]; first | done | ring))
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hJp_mem 2)) (Submodule.smul_mem _ _ (hJp_mem 0)))
        (Submodule.smul_mem _ _ (hJp_mem 1))
    · exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hJm_mem 2)) (Submodule.smul_mem _ _ (hJm_mem 0)))
        (Submodule.smul_mem _ _ (hJm_mem 1))
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hslQb 0)) (Submodule.smul_mem _ _ (hslQb 1)))
        (Submodule.smul_mem _ _ (hslQ 0))) (Submodule.smul_mem _ _ (hslQ 1))
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hslP 0)) (Submodule.smul_mem _ _ (hslP 1)))
        (Submodule.smul_mem _ _ (hslP 2))) (Submodule.smul_mem _ _ (hslP 3))
  · rw [Submodule.span_le]
    rintro x ((((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨b, rfl⟩) | ⟨μ, rfl⟩)
    · exact weylJ_mem_superPoincare k
    · exact weylK_mem_superPoincare k
    · exact sl41Q_mem_superPoincare a
    · exact sl41Qb_mem_superPoincare b
    · exact sl41P_mem_superPoincare μ

theorem superPoincare_noncommutative :
    ∃ A B : GLThreeSector 2 1 2 ℂ,
      A ∈ superPoincareSubmodule ∧ B ∈ superPoincareSubmodule ∧ A * B ≠ B * A := by
  refine ⟨sl41Q 0, sl41Qb 0, sl41Q_mem_superPoincare 0, sl41Qb_mem_superPoincare 0, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inr (Sum.inr 0))
  have hAB : (sl41Q 0 * sl41Qb 0) (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 1 := by
    simp [sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  have hBA : (sl41Qb 0 * sl41Q 0) (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 0 := by
    simp [sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-! ### Per-Grade `Module.finrank` Split `0 ⊕ 0 ⊕ 6 ⊕ 4 ⊕ 4 = 14` for Super-Poincaré -/

theorem superPoincare_gradeM2_eq_bot :
    superPoincareSubmodule ⊓ gradeM2Submodule 2 1 2 ℂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro M hM
  have hsp := (Submodule.mem_inf.mp hM).1
  have hm2 := mem_gradeM2Submodule_iff.mp (Submodule.mem_inf.mp hM).2
  rw [← block3_eta M, hm2.1, hm2.2.1, hm2.2.2.1, hm2.2.2.2.1, hm2.2.2.2.2.1, hm2.2.2.2.2.2.1,
    hsp.2.2.1, hm2.2.2.2.2.2.2.1, hm2.2.2.2.2.2.2.2, block3_zero]

theorem superPoincare_gradeM1_eq_bot :
    superPoincareSubmodule ⊓ gradeM1Submodule 2 1 2 ℂ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro M hM
  have hsp := (Submodule.mem_inf.mp hM).1
  have hm1 := mem_gradeM1Submodule_iff.mp (Submodule.mem_inf.mp hM).2
  rw [← block3_eta M, hm1.1, hm1.2.1, hm1.2.2.1, hsp.1, hm1.2.2.2.1, hm1.2.2.2.2.1,
    hm1.2.2.2.2.2.1, hsp.2.1, hm1.2.2.2.2.2.2, block3_zero]

theorem finrank_superPoincare_gradeM2 :
    Module.finrank ℂ ↥(superPoincareSubmodule ⊓ gradeM2Submodule 2 1 2 ℂ) = 0 := by
  rw [superPoincare_gradeM2_eq_bot, finrank_bot]

theorem finrank_superPoincare_gradeM1 :
    Module.finrank ℂ ↥(superPoincareSubmodule ⊓ gradeM1Submodule 2 1 2 ℂ) = 0 := by
  rw [superPoincare_gradeM1_eq_bot, finrank_bot]

noncomputable def superPoincareGrade0Equiv :
    ↥(superPoincareSubmodule ⊓ grade0Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 3 ⊕ Fin 3 → ℂ) where
  toFun M k := match k with
    | Sum.inl 0 => blkpp M.1 0 0
    | Sum.inl 1 => blkpp M.1 0 1
    | Sum.inl 2 => blkpp M.1 1 0
    | Sum.inr 0 => blkmm M.1 0 0
    | Sum.inr 1 => blkmm M.1 0 1
    | Sum.inr 2 => blkmm M.1 1 0
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ :=
      !![c (Sum.inl 0), c (Sum.inl 1); c (Sum.inl 2), -c (Sum.inl 0)]
    let Amm : Matrix (Fin 2) (Fin 2) ℂ :=
      !![c (Sum.inr 0), c (Sum.inr 1); c (Sum.inr 2), -c (Sum.inr 0)]
    ⟨block3 App 0 0 0 0 0 0 0 Amm,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_superPoincareSubmodule_iff]; simp [App, Amm, Matrix.trace],
         by rw [mem_grade0Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hsp := (Submodule.mem_inf.mp M.2).1
    have hg0 := mem_grade0Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg0.1, hg0.2.1, hg0.2.2.1, hsp.2.2.2.1, hg0.2.2.2.1, hg0.2.2.2.2.1, hg0.2.2.2.2.2]
    have hpp11 : blkpp M.1 1 1 = -blkpp M.1 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace] using hsp.2.2.2.2.1)
    have hmm11 : blkmm M.1 1 1 = -blkmm M.1 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace] using hsp.2.2.2.2.2)
    rw [block3_inj]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hpp11]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hmm11]
  right_inv c := by
    funext k
    rcases k with i | i <;> fin_cases i <;> rfl
  map_add' X Y := by
    funext k
    rcases k with i | i <;> fin_cases i <;> rfl
  map_smul' r X := by
    funext k
    rcases k with i | i <;> fin_cases i <;> rfl

noncomputable def superPoincareGradeP1Equiv :
    ↥(superPoincareSubmodule ⊓ gradeP1Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) where
  toFun M k := match k with
    | Sum.inl i => blkp0 M.1 i 0
    | Sum.inr j => blk0m M.1 0 j
  invFun c := ⟨block3 0 (Matrix.of fun i _ => c (Sum.inl i)) 0
      0 0 (Matrix.of fun _ j => c (Sum.inr j)) 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_superPoincareSubmodule_iff]; simp,
       by rw [mem_gradeP1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeP1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2]
    have hp0 : (Matrix.of fun (i : Fin 2) (_ : Fin 1) => blkp0 M.1 i 0) = blkp0 M.1 := by
      ext i j; fin_cases j; rfl
    have h0m : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0m M.1 0 j) = blk0m M.1 := by
      ext i j; fin_cases i; rfl
    change block3 0 (Matrix.of fun i _ => blkp0 M.1 i 0) 0 0 0
      (Matrix.of fun _ j => blk0m M.1 0 j) 0 0 0 = _
    rw [hp0, h0m]
  right_inv c := by funext k; rcases k with i | j <;> rfl
  map_add' X Y := by funext k; rcases k with i | j <;> rfl
  map_smul' r X := by funext k; rcases k with i | j <;> rfl

noncomputable def superPoincareGradeP2Equiv :
    ↥(superPoincareSubmodule ⊓ gradeP2Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blkpm M.1 ij.1 ij.2
  invFun c := ⟨block3 0 0 (Matrix.of fun i j => c (i, j)) 0 0 0 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_superPoincareSubmodule_iff]; simp,
       by rw [mem_gradeP2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_gradeP2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def superPoincareTotalEquiv :
    ↥superPoincareSubmodule ≃ₗ[ℂ]
      ((Fin 3 ⊕ Fin 3) ⊕ (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ) where
  toFun M k := match k with
    | Sum.inl (Sum.inl 0) => blkpp M.1 0 0
    | Sum.inl (Sum.inl 1) => blkpp M.1 0 1
    | Sum.inl (Sum.inl 2) => blkpp M.1 1 0
    | Sum.inl (Sum.inr 0) => blkmm M.1 0 0
    | Sum.inl (Sum.inr 1) => blkmm M.1 0 1
    | Sum.inl (Sum.inr 2) => blkmm M.1 1 0
    | Sum.inr (Sum.inl (Sum.inl i)) => blkp0 M.1 i 0
    | Sum.inr (Sum.inl (Sum.inr j)) => blk0m M.1 0 j
    | Sum.inr (Sum.inr ij) => blkpm M.1 ij.1 ij.2
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ :=
      !![c (Sum.inl (Sum.inl 0)), c (Sum.inl (Sum.inl 1));
         c (Sum.inl (Sum.inl 2)), -c (Sum.inl (Sum.inl 0))]
    let Amm : Matrix (Fin 2) (Fin 2) ℂ :=
      !![c (Sum.inl (Sum.inr 0)), c (Sum.inl (Sum.inr 1));
         c (Sum.inl (Sum.inr 2)), -c (Sum.inl (Sum.inr 0))]
    ⟨block3 App
      (Matrix.of fun i _ => c (Sum.inr (Sum.inl (Sum.inl i))))
      (Matrix.of fun i j => c (Sum.inr (Sum.inr (i, j))))
      0 0 (Matrix.of fun _ j => c (Sum.inr (Sum.inl (Sum.inr j)))) 0 0 Amm,
      by rw [mem_superPoincareSubmodule_iff]; simp [App, Amm, Matrix.trace]⟩
  left_inv M := by
    apply Subtype.ext
    have hsp := M.2
    conv_rhs => rw [← block3_eta M.1]
    rw [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1]
    have hpp11 : blkpp M.1 1 1 = -blkpp M.1 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace] using hsp.2.2.2.2.1)
    have hmm11 : blkmm M.1 1 1 = -blkmm M.1 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace] using hsp.2.2.2.2.2)
    rw [block3_inj]
    refine ⟨?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hpp11]
    · ext i j; fin_cases j; rfl
    · ext i j; fin_cases i; rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hmm11]
  right_inv c := by
    funext k
    rcases k with (i | i) | ((i | j) | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
  map_add' X Y := by
    funext k
    rcases k with (i | i) | ((i | j) | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
  map_smul' r X := by
    funext k
    rcases k with (i | i) | ((i | j) | ⟨i, j⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

theorem finrank_superPoincare_grade0 :
    Module.finrank ℂ ↥(superPoincareSubmodule ⊓ grade0Submodule 2 1 2 ℂ) = 6 := by
  rw [finrank_of_equiv_fintype superPoincareGrade0Equiv]
  decide

theorem finrank_superPoincare_gradeP1 :
    Module.finrank ℂ ↥(superPoincareSubmodule ⊓ gradeP1Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype superPoincareGradeP1Equiv]
  decide

theorem finrank_superPoincare_gradeP2 :
    Module.finrank ℂ ↥(superPoincareSubmodule ⊓ gradeP2Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype superPoincareGradeP2Equiv]
  decide

theorem finrank_superPoincare : Module.finrank ℂ superPoincareSubmodule = 14 := by
  rw [finrank_of_equiv_fintype superPoincareTotalEquiv]
  decide

noncomputable def superPoincareGrade0Basis := basisOfEquiv superPoincareGrade0Equiv
noncomputable def superPoincareGradeP1Basis := basisOfEquiv superPoincareGradeP1Equiv
noncomputable def superPoincareGradeP2Basis := basisOfEquiv superPoincareGradeP2Equiv
noncomputable def superPoincareTotalBasis := basisOfEquiv superPoincareTotalEquiv

theorem superPoincareGrade0_linearIndependent : LinearIndependent ℂ superPoincareGrade0Basis :=
  superPoincareGrade0Basis.linearIndependent
theorem superPoincareGrade0_span_eq_top :
    Submodule.span ℂ (Set.range superPoincareGrade0Basis) = ⊤ :=
  superPoincareGrade0Basis.span_eq
theorem superPoincareGradeP1_linearIndependent : LinearIndependent ℂ superPoincareGradeP1Basis :=
  superPoincareGradeP1Basis.linearIndependent
theorem superPoincareGradeP1_span_eq_top :
    Submodule.span ℂ (Set.range superPoincareGradeP1Basis) = ⊤ :=
  superPoincareGradeP1Basis.span_eq
theorem superPoincareGradeP2_linearIndependent : LinearIndependent ℂ superPoincareGradeP2Basis :=
  superPoincareGradeP2Basis.linearIndependent
theorem superPoincareGradeP2_span_eq_top :
    Submodule.span ℂ (Set.range superPoincareGradeP2Basis) = ⊤ :=
  superPoincareGradeP2Basis.span_eq
theorem superPoincareTotal_linearIndependent : LinearIndependent ℂ superPoincareTotalBasis :=
  superPoincareTotalBasis.linearIndependent
theorem superPoincareTotal_span_eq_top :
    Submodule.span ℂ (Set.range superPoincareTotalBasis) = ⊤ :=
  superPoincareTotalBasis.span_eq

end Family2_SuperPoincare

/-! ## 4. Orthosymplectic Supertranspose & Families 3 (`osp(1|4)`) and 4 (`osp(2|4)`) -/

section Supertranspose

variable {p q r : ℕ} {R : Type uR} [CommRing R]

/-- Block-wise supertranspose on `gl(p | q | r)` where `p, r` are even sectors and `q` is odd. -/
def supertranspose (M : GLThreeSector p q r R) : GLThreeSector p q r R :=
  block3
    (blkpp M)ᵀ (blk0p M)ᵀ (blkmp M)ᵀ
    (-(blkp0 M)ᵀ) (blk00 M)ᵀ (-(blkm0 M)ᵀ)
    (blkpm M)ᵀ (blk0m M)ᵀ (blkmm M)ᵀ

lemma supertranspose_add (X Y : GLThreeSector p q r R) :
    supertranspose (X + Y) = supertranspose X + supertranspose Y := by
  unfold supertranspose
  rw [block3_add]
  congr 1 <;> ext i j <;>
    simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm] <;> ring

lemma supertranspose_neg (X : GLThreeSector p q r R) :
    supertranspose (-X) = -supertranspose X := by
  unfold supertranspose
  rw [block3_neg]
  congr 1 <;> ext i j <;>
    simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm]

lemma supertranspose_sub (X Y : GLThreeSector p q r R) :
    supertranspose (X - Y) = supertranspose X - supertranspose Y := by
  rw [sub_eq_add_neg, supertranspose_add, supertranspose_neg, ← sub_eq_add_neg]

lemma supertranspose_smul (c : R) (X : GLThreeSector p q r R) :
    supertranspose (c • X) = c • supertranspose X := by
  unfold supertranspose
  rw [block3_smul]
  congr 1 <;> ext i j <;>
    simp [blkpp, blkp0, blkpm, blk0p, blk00, blk0m, blkmp, blkm0, blkmm]

lemma supertranspose_mul_even_left [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {X Y : GLThreeSector p q r R}
    (hX : parityCond (threeSectorFrame p q r R) false X) :
    supertranspose (X * Y) = supertranspose Y * supertranspose X := by
  have hblk := (parityCond_false_iff_of_two_ne_zero h2).mp hX
  rcases hblk with ⟨hp0, h0p, h0m, hm0⟩
  have hX' : X = block3 (blkpp X) 0 (blkpm X) 0 (blk00 X) 0 (blkmp X) 0 (blkmm X) := by
    conv_lhs => rw [← block3_eta X, hp0, h0p, h0m, hm0]
  have hY' : Y = block3 (blkpp Y) (blkp0 Y) (blkpm Y)
      (blk0p Y) (blk00 Y) (blk0m Y) (blkmp Y) (blkm0 Y) (blkmm Y) := (block3_eta Y).symm
  rw [hX', hY', block3_mul]
  unfold supertranspose
  rw [block3_mul, block3_inj]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, hp0, h0p, h0m, hm0,
    Matrix.transpose_zero, neg_zero, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
    add_zero, zero_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, neg_add_rev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact add_comm _ _

lemma supertranspose_mul_even_right [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {X Y : GLThreeSector p q r R}
    (hY : parityCond (threeSectorFrame p q r R) false Y) :
    supertranspose (X * Y) = supertranspose Y * supertranspose X := by
  have hblk := (parityCond_false_iff_of_two_ne_zero h2).mp hY
  rcases hblk with ⟨hp0, h0p, h0m, hm0⟩
  have hX' : X = block3 (blkpp X) (blkp0 X) (blkpm X)
      (blk0p X) (blk00 X) (blk0m X) (blkmp X) (blkm0 X) (blkmm X) := (block3_eta X).symm
  have hY' : Y = block3 (blkpp Y) 0 (blkpm Y) 0 (blk00 Y) 0 (blkmp Y) 0 (blkmm Y) := by
    conv_lhs => rw [← block3_eta Y, hp0, h0p, h0m, hm0]
  rw [hX', hY', block3_mul]
  unfold supertranspose
  rw [block3_mul, block3_inj]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, hp0, h0p, h0m, hm0,
    Matrix.transpose_zero, neg_zero, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
    add_zero, zero_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, neg_add_rev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact add_comm _ _

lemma supertranspose_mul_odd_odd [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    {X Y : GLThreeSector p q r R}
    (hX : parityCond (threeSectorFrame p q r R) true X)
    (hY : parityCond (threeSectorFrame p q r R) true Y) :
    supertranspose (X * Y) = -(supertranspose Y * supertranspose X) := by
  have hblkX := (parityCond_true_iff_of_two_ne_zero h2).mp hX
  have hblkY := (parityCond_true_iff_of_two_ne_zero h2).mp hY
  rcases hblkX with ⟨hppX, hpmX, h00X, hmpX, hmmX⟩
  rcases hblkY with ⟨hppY, hpmY, h00Y, hmpY, hmmY⟩
  have hX' : X = block3 0 (blkp0 X) 0 (blk0p X) 0 (blk0m X) 0 (blkm0 X) 0 := by
    conv_lhs => rw [← block3_eta X, hppX, hpmX, h00X, hmpX, hmmX]
  have hY' : Y = block3 0 (blkp0 Y) 0 (blk0p Y) 0 (blk0m Y) 0 (blkm0 Y) 0 := by
    conv_lhs => rw [← block3_eta Y, hppY, hpmY, h00Y, hmpY, hmmY]
  rw [hX', hY', block3_mul]
  unfold supertranspose
  rw [block3_mul, block3_neg, block3_inj]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3,
    hppX, hpmX, h00X, hmpX, hmmX, hppY, hpmY, h00Y, hmpY, hmmY,
    Matrix.transpose_zero, neg_zero, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
    add_zero, zero_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, neg_add_rev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact add_comm _ _

theorem orthosymplectic_bracket_mem [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    (G : GLThreeSector p q r R) (p₁ p₂ : Bool) {X Y : GLThreeSector p q r R}
    (hX : supertranspose X * G + G * X = 0)
    (hY : supertranspose Y * G + G * Y = 0)
    (hp₁ : parityCond (threeSectorFrame p q r R) p₁ X)
    (hp₂ : parityCond (threeSectorFrame p q r R) p₂ Y) :
    supertranspose (gradedBracket true p₁ p₂ X Y) * G +
      G * gradedBracket true p₁ p₂ X Y = 0 := by
  have hXG : supertranspose X * G = -(G * X) := eq_neg_of_add_eq_zero_left hX
  have hYG : supertranspose Y * G = -(G * Y) := eq_neg_of_add_eq_zero_left hY
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.commutator SupergradedBracket.anticommutator
  cases p₁ <;> cases p₂
  · dsimp
    rw [supertranspose_sub, supertranspose_mul_even_left h2 hp₁,
      supertranspose_mul_even_right h2 hp₁, sub_mul, mul_assoc, hXG, mul_assoc, hYG,
      mul_neg, mul_neg, ← mul_assoc (supertranspose Y), hYG, ← mul_assoc (supertranspose X), hXG]
    noncomm_ring
  · dsimp
    rw [supertranspose_sub, supertranspose_mul_even_left h2 hp₁,
      supertranspose_mul_even_right h2 hp₁, sub_mul, mul_assoc, hXG, mul_assoc, hYG,
      mul_neg, mul_neg, ← mul_assoc (supertranspose Y), hYG, ← mul_assoc (supertranspose X), hXG]
    noncomm_ring
  · dsimp
    rw [supertranspose_sub, supertranspose_mul_even_right h2 hp₂,
      supertranspose_mul_even_left h2 hp₂, sub_mul, mul_assoc, hXG, mul_assoc, hYG,
      mul_neg, mul_neg, ← mul_assoc (supertranspose Y), hYG, ← mul_assoc (supertranspose X), hXG]
    noncomm_ring
  · dsimp
    rw [supertranspose_add, supertranspose_mul_odd_odd h2 hp₁ hp₂,
      supertranspose_mul_odd_odd h2 hp₂ hp₁, add_mul, neg_mul, neg_mul, mul_assoc, hXG,
      mul_assoc, hYG, mul_neg, mul_neg, ← mul_assoc (supertranspose Y), hYG,
      ← mul_assoc (supertranspose X), hXG]
    noncomm_ring

end Supertranspose

section Family3_Osp14

/-- Orthosymplectic bilinear form `G_{osp}` on `(2|1|2)`. -/
def G_osp : GLThreeSector 2 1 2 ℂ :=
  block3 0 0 1 0 1 0 (-1) 0 0

/-- Orthosymplectic Lie superalgebra `osp(1|4) ⊂ sl(4|1)` over `ℂ`. -/
def osp14Submodule : Submodule ℂ (GLThreeSector 2 1 2 ℂ) where
  carrier := { M | supertranspose M * G_osp + G_osp * M = 0 }
  zero_mem' := by
    have hz : supertranspose (0 : GLThreeSector 2 1 2 ℂ) = 0 := by
      have := supertranspose_smul (0 : ℂ) (0 : GLThreeSector 2 1 2 ℂ)
      simpa using this
    simp [hz]
  add_mem' {X Y} hX hY := by
    change supertranspose (X + Y) * G_osp + G_osp * (X + Y) = 0
    rw [supertranspose_add, add_mul, mul_add]
    calc (supertranspose X * G_osp + supertranspose Y * G_osp) + (G_osp * X + G_osp * Y)
        = (supertranspose X * G_osp + G_osp * X) + (supertranspose Y * G_osp + G_osp * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change supertranspose (c • X) * G_osp + G_osp * (c • X) = 0
    rw [supertranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

lemma mem_osp14Submodule_iff (M : GLThreeSector 2 1 2 ℂ) :
    M ∈ osp14Submodule ↔
      blkmm M = -(blkpp M)ᵀ ∧ blk00 M = 0 ∧
      blkpm M = (blkpm M)ᵀ ∧ blkmp M = (blkmp M)ᵀ ∧
      blkp0 M = (blk0m M)ᵀ ∧ blkm0 M = -(blk0p M)ᵀ := by
  change supertranspose M * G_osp + G_osp * M = 0 ↔ _
  have hmat : supertranspose M * G_osp + G_osp * M = 0 ↔
      -(blkmp M)ᵀ + blkmp M = 0 ∧
      (blk0p M)ᵀ + blkm0 M = 0 ∧
      (blkpp M)ᵀ + blkmm M = 0 ∧
      (blkm0 M)ᵀ + blk0p M = 0 ∧
      (blk00 M)ᵀ + blk00 M = 0 ∧
      -(blkp0 M)ᵀ + blk0m M = 0 ∧
      -(blkmm M)ᵀ - blkpp M = 0 ∧
      (blk0m M)ᵀ - blkp0 M = 0 ∧
      (blkpm M)ᵀ - blkpm M = 0 := by
    have hM : M = block3 (blkpp M) (blkp0 M) (blkpm M) (blk0p M) (blk00 M) (blk0m M)
        (blkmp M) (blkm0 M) (blkmm M) := (block3_eta M).symm
    conv_lhs => rw [hM]
    unfold supertranspose G_osp
    simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
      blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3]
    rw [block3_mul, block3_mul, block3_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add, sub_eq_add_neg]
    rw [← block3_zero (p := 2) (q := 1) (r := 2) (R := ℂ), block3_inj]
  rw [hmat]
  constructor
  · rintro ⟨h1, h2, h3, _, h5, _, _, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact eq_neg_of_add_eq_zero_right h3
    · ext i j; fin_cases i; fin_cases j
      have h00 := congrFun (congrFun h5 0) 0
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h00
      have h20 : (2 : ℂ) * blk00 M 0 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp h20).resolve_left two_ne_zero
    · exact (sub_eq_zero.mp h9).symm
    · exact (eq_of_neg_add_eq_zero h1).symm
    · exact (sub_eq_zero.mp h8).symm
    · exact eq_neg_of_add_eq_zero_right h2
  · rintro ⟨hmm, h00, hpm, hmp, hp0, hm0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hmp, neg_add_cancel]
    · rw [hm0, add_neg_cancel]
    · rw [hmm, add_neg_cancel]
    · rw [hm0, Matrix.transpose_neg, Matrix.transpose_transpose, neg_add_cancel]
    · rw [h00, Matrix.transpose_zero, add_zero]
    · rw [hp0, Matrix.transpose_transpose, neg_add_cancel]
    · rw [hmm, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg, sub_self]
    · rw [hp0, sub_self]
    · rw [← hpm, sub_self]

theorem osp14_mem_sl41 {M : GLThreeSector 2 1 2 ℂ} (hM : M ∈ osp14Submodule) :
    M ∈ sl41Submodule := by
  have h := (mem_osp14Submodule_iff M).mp hM
  rw [mem_sl41Submodule_iff, h.1, h.2.1, Matrix.trace_neg, Matrix.trace_transpose,
    Matrix.trace_zero, sub_zero, add_neg_cancel]

theorem osp14_gradeP2_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ osp14Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP2 X ∈ osp14Submodule := by
  have h := (mem_osp14Submodule_iff X).mp hX
  rw [gradeP2_block3, mem_osp14Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, true_and, and_true]
  exact h.2.2.1

theorem osp14_gradeP1_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ osp14Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeP1 X ∈ osp14Submodule := by
  have h := (mem_osp14Submodule_iff X).mp hX
  rw [gradeP1_block3, mem_osp14Submodule_iff]
  simp [h.2.2.2.2.1]

theorem osp14_grade0_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ osp14Submodule) :
    (threeSectorFrame 2 1 2 ℂ).grade0 X ∈ osp14Submodule := by
  have h := (mem_osp14Submodule_iff X).mp hX
  rw [grade0_block3, mem_osp14Submodule_iff]
  simp [h.1, h.2.1]

theorem osp14_gradeM1_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ osp14Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM1 X ∈ osp14Submodule := by
  have h := (mem_osp14Submodule_iff X).mp hX
  rw [gradeM1_block3, mem_osp14Submodule_iff]
  simp [h.2.2.2.2.2]

theorem osp14_gradeM2_mem {X : GLThreeSector 2 1 2 ℂ} (hX : X ∈ osp14Submodule) :
    (threeSectorFrame 2 1 2 ℂ).gradeM2 X ∈ osp14Submodule := by
  have h := (mem_osp14Submodule_iff X).mp hX
  rw [gradeM2_block3, mem_osp14Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, true_and, and_true]
  exact h.2.2.2.1

theorem osp14_bracket_mem (p q : Bool) {X Y : GLThreeSector 2 1 2 ℂ}
    (hX : X ∈ osp14Submodule) (hY : Y ∈ osp14Submodule)
    (hp : parityCond (threeSectorFrame 2 1 2 ℂ) p X)
    (hq : parityCond (threeSectorFrame 2 1 2 ℂ) q Y) :
    gradedBracket true p q X Y ∈ osp14Submodule :=
  orthosymplectic_bracket_mem two_ne_zero G_osp p q hX hY hp hq

/-- `osp(1|4) ⊂ sl(4|1)` as a `FiveGradedObj ℂ` (`isSuperalgebra = true`). -/
def osp14Obj : FiveGradedObj ℂ :=
  subalgebraThreeSectorObj 2 1 2 ℂ true osp14Submodule
    osp14_gradeP2_mem osp14_gradeP1_mem osp14_grade0_mem osp14_gradeM1_mem osp14_gradeM2_mem
    osp14_bracket_mem

/-- Canonical `ThreeSectorRealization` of `osp14Obj` inside `gl(2|1|2)`. -/
def osp14Realization : ThreeSectorRealization osp14Obj 2 1 2 :=
  subalgebraThreeSectorRealization 2 1 2 ℂ true osp14Submodule
    osp14_gradeP2_mem osp14_gradeP1_mem osp14_grade0_mem osp14_gradeM1_mem osp14_gradeM2_mem
    osp14_bracket_mem

/-- Injective `FiveGradedHom` embedding `osp(1|4)` into `sl(4|1)`. -/
def osp14ToSl41 : osp14Obj ⟶ sl41Obj where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 1 2 ℂ)
  map_sub := osp14_mem_sl41
  map_gradeP2 := fun _ => rfl
  map_gradeP1 := fun _ => rfl
  map_grade0 := fun _ => rfl
  map_gradeM1 := fun _ => rfl
  map_gradeM2 := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

theorem osp14ToSl41_injective : Function.Injective osp14ToSl41.toNonUnitalAlgHom :=
  Function.injective_id

/-- Odd-odd anticommutator of `g₊₁` elements in `osp(1|4)` lands in `Sym²(ℂ²) = g₊₂ ∩ osp(1|4)`. -/
theorem osp14_gradeP1_anticomm_mem_gradeP2 {M N : GLThreeSector 2 1 2 ℂ}
    (hM : M ∈ osp14Submodule) (hMg : M ∈ gradeP1Submodule 2 1 2 ℂ)
    (hN : N ∈ osp14Submodule) (hNg : N ∈ gradeP1Submodule 2 1 2 ℂ) :
    SupergradedBracket.anticommutator M N ∈ osp14Submodule ⊓ gradeP2Submodule 2 1 2 ℂ ∧
      blkpm (SupergradedBracket.anticommutator M N) =
        (blkpm (SupergradedBracket.anticommutator M N))ᵀ := by
  have hMp := parityCond_gradeP1 (threeSectorFrame 2 1 2 ℂ) M
  rw [hMg] at hMp
  have hNp := parityCond_gradeP1 (threeSectorFrame 2 1 2 ℂ) N
  rw [hNg] at hNp
  have hbr : SupergradedBracket.anticommutator M N ∈ osp14Submodule :=
    osp14_bracket_mem true true hM hN hMp hNp
  have hMblk := mem_gradeP1Submodule_iff.mp hMg
  have hNblk := mem_gradeP1Submodule_iff.mp hNg
  have hMN : SupergradedBracket.anticommutator M N =
      block3 0 0 (blkp0 M * blk0m N + blkp0 N * blk0m M) 0 0 0 0 0 0 := by
    unfold SupergradedBracket.anticommutator
    have hM' : M = block3 0 (blkp0 M) 0 0 0 (blk0m M) 0 0 0 := by
      conv_lhs => rw [← block3_eta M, hMblk.1, hMblk.2.1, hMblk.2.2.1, hMblk.2.2.2.1,
        hMblk.2.2.2.2.1, hMblk.2.2.2.2.2.1, hMblk.2.2.2.2.2.2]
    have hN' : N = block3 0 (blkp0 N) 0 0 0 (blk0m N) 0 0 0 := by
      conv_lhs => rw [← block3_eta N, hNblk.1, hNblk.2.1, hNblk.2.2.1, hNblk.2.2.2.1,
        hNblk.2.2.2.2.1, hNblk.2.2.2.2.2.1, hNblk.2.2.2.2.2.2]
    rw [hM', hN', block3_mul, block3_mul, block3_add]
    simp
  have hg2 : SupergradedBracket.anticommutator M N ∈ gradeP2Submodule 2 1 2 ℂ := by
    rw [hMN, mem_gradeP2Submodule_iff]; simp
  refine ⟨Submodule.mem_inf.mpr ⟨hbr, hg2⟩, ?_⟩
  exact ((mem_osp14Submodule_iff _).mp hbr).2.2.1

/-- `osp(1|4)` Cartan rotation generator `J₃^{osp} = diag(σ₃, 0₁, -σ₃) ∈ g₀ ∩ osp(1|4)`. -/
def J3_osp : GLThreeSector 2 1 2 ℂ :=
  block3 pauli3 0 0 0 0 0 0 0 (-pauli3)

/-- `osp(1|4)` odd supercharges `Q_a^{osp} = Q_a + Q̄_a ∈ g₊₁ ∩ osp(1|4)`. -/
def osp14Q (a : Fin 2) : GLThreeSector 2 1 2 ℂ :=
  sl41Q a + sl41Qb a

theorem sl41Z_grade_mem_osp14 : sl41Z_grade ∈ osp14Submodule := by
  rw [sl41Z_grade, Z_grade_eq_block3, mem_osp14Submodule_iff]
  simp

theorem J3_osp_mem_osp14 : J3_osp ∈ osp14Submodule := by
  rw [J3_osp, mem_osp14Submodule_iff]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

theorem sl41K3_mem_osp14 : sl41K3 ∈ osp14Submodule := by
  rw [sl41K3, mem_osp14Submodule_iff]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

theorem osp14Q_mem_osp14 (a : Fin 2) : osp14Q a ∈ osp14Submodule := by
  rw [osp14Q, sl41Q, sl41Qb, block3_add, mem_osp14Submodule_iff]
  simp only [blkmm_block3, blkpp_block3, blk00_block3, blkpm_block3, blkmp_block3,
    blkp0_block3, blk0m_block3, blkm0_block3, blk0p_block3, add_zero, zero_add,
    Matrix.transpose_zero, neg_zero, true_and, and_true]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem osp14Q_mem_gradeP1 (a : Fin 2) : osp14Q a ∈ gradeP1Submodule 2 1 2 ℂ := by
  unfold osp14Q
  exact Submodule.add_mem _ (sl41Q_mem_gradeP1 a) (sl41Qb_mem_gradeP1 a)

theorem osp14_J3_K3_comm : SupergradedBracket.commutator J3_osp sl41K3 = 0 := by
  unfold SupergradedBracket.commutator J3_osp sl41K3
  simp [block3_mul]

theorem osp14_J3_Z_grade_comm : SupergradedBracket.commutator J3_osp sl41Z_grade = 0 := by
  unfold SupergradedBracket.commutator J3_osp sl41Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem osp14_K3_Z_grade_comm : SupergradedBracket.commutator sl41K3 sl41Z_grade = 0 :=
  sl41_K3_Z_grade_comm

/-- Ambient `R_chiral` relations on split chiral components of `osp14Q a` and on `g₊₂`. -/
theorem osp14_ambient_R_chiral_relations (a : Fin 2)
    {P : GLThreeSector 2 1 2 ℂ} (hP : P ∈ gradeP2Submodule 2 1 2 ℂ) :
    osp14Q a = sl41Q a + sl41Qb a ∧
    SupergradedBracket.commutator sl41R_chiral (sl41Q a) = -sl41Q a ∧
    SupergradedBracket.commutator sl41R_chiral (sl41Qb a) = sl41Qb a ∧
    SupergradedBracket.commutator sl41R_chiral P = 0 := by
  refine ⟨rfl, sl41_R_chiral_Q a, sl41_R_chiral_Qb a, ?_⟩
  have hPblk := mem_gradeP2Submodule_iff.mp hP
  unfold SupergradedBracket.commutator sl41R_chiral
  conv_lhs =>
    arg 1; arg 2; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  conv_lhs =>
    arg 2; arg 1; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  simp [block3_mul]

theorem osp14_noncommutative :
    ∃ A B : GLThreeSector 2 1 2 ℂ,
      A ∈ osp14Submodule ∧ B ∈ osp14Submodule ∧ A * B ≠ B * A := by
  refine ⟨sl41Z_grade, osp14Q 0, sl41Z_grade_mem_osp14, osp14Q_mem_osp14 0, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inr (Sum.inl 0))
  have hAB : (sl41Z_grade * osp14Q 0) (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 1 := by
    simp [sl41Z_grade, Z_grade, SplitPeirceFrame.Z_grade, threeSectorFrame, sectorPp, sectorPm,
      osp14Q, sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  have hBA : (osp14Q 0 * sl41Z_grade) (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 0 := by
    simp [sl41Z_grade, Z_grade, SplitPeirceFrame.Z_grade, threeSectorFrame, sectorPp, sectorPm,
      osp14Q, sl41Q, sl41Qb, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-! ### Per-Grade `Module.finrank` Split `3 ⊕ 2 ⊕ 4 ⊕ 2 ⊕ 3 = 14` for `osp(1|4)` -/

private def sym2OfVec {R : Type uR} (a00 a01 a11 : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a00, a01; a01, a11]

@[simp] private lemma sym2OfVec_transpose {R : Type uR} (a00 a01 a11 : R) :
    (sym2OfVec a00 a01 a11)ᵀ = sym2OfVec a00 a01 a11 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

noncomputable def osp14GradeP2Equiv :
    ↥(osp14Submodule ⊓ gradeP2Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M k := match k with
    | 0 => blkpm M.1 0 0
    | 1 => blkpm M.1 0 1
    | 2 => blkpm M.1 1 1
  invFun c := ⟨block3 0 0 (sym2OfVec (c 0) (c 1) (c 2)) 0 0 0 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_osp14Submodule_iff]; simp,
       by rw [mem_gradeP2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h10 : blkpm M.1 1 0 = blkpm M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, h10]
  right_inv c := by funext k; fin_cases k <;> rfl
  map_add' X Y := by funext k; fin_cases k <;> rfl
  map_smul' r X := by funext k; fin_cases k <;> rfl

noncomputable def osp14GradeM2Equiv :
    ↥(osp14Submodule ⊓ gradeM2Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M k := match k with
    | 0 => blkmp M.1 0 0
    | 1 => blkmp M.1 0 1
    | 2 => blkmp M.1 1 1
  invFun c := ⟨block3 0 0 0 0 0 0 (sym2OfVec (c 0) (c 1) (c 2)) 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_osp14Submodule_iff]; simp,
       by rw [mem_gradeM2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    have h10 : blkmp M.1 1 0 = blkmp M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, h10]
  right_inv c := by funext k; fin_cases k <;> rfl
  map_add' X Y := by funext k; fin_cases k <;> rfl
  map_smul' r X := by funext k; fin_cases k <;> rfl

noncomputable def osp14GradeP1Equiv :
    ↥(osp14Submodule ⊓ gradeP1Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M j := blk0m M.1 0 j
  invFun c :=
    let A0m : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j => c j
    ⟨block3 0 A0mᵀ 0 0 0 A0m 0 0 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp14Submodule_iff]; simp,
         by rw [mem_gradeP1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hosp.2.2.2.2.1]
    have h0m : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0m M.1 0 j) = blk0m M.1 := by
      ext i j; fin_cases i; rfl
    change block3 0 (Matrix.of fun _ j => blk0m M.1 0 j)ᵀ 0 0 0
      (Matrix.of fun _ j => blk0m M.1 0 j) 0 0 0 = _
    rw [h0m]
  right_inv c := by funext j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def osp14GradeM1Equiv :
    ↥(osp14Submodule ⊓ gradeM1Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M j := blk0p M.1 0 j
  invFun c :=
    let A0p : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j => c j
    ⟨block3 0 0 0 A0p 0 0 0 (-A0pᵀ) 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp14Submodule_iff]; simp,
         by rw [mem_gradeM1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hosp.2.2.2.2.2]
    have h0p : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0p M.1 0 j) = blk0p M.1 := by
      ext i j; fin_cases i; rfl
    change block3 0 0 0 (Matrix.of fun _ j => blk0p M.1 0 j) 0 0 0
      (-(Matrix.of fun _ j => blk0p M.1 0 j)ᵀ) 0 = _
    rw [h0p]
  right_inv c := by funext j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def osp14Grade0Equiv :
    ↥(osp14Submodule ⊓ grade0Submodule 2 1 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blkpp M.1 ij.1 ij.2
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (i, j)
    ⟨block3 App 0 0 0 0 0 0 0 (-Appᵀ),
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp14Submodule_iff]; simp,
         by rw [mem_grade0Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_grade0Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hosp.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, hosp.1]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def osp14TotalEquiv :
    ↥osp14Submodule ≃ₗ[ℂ]
      (Fin 3 ⊕ Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ Fin 2 ⊕ Fin 3 → ℂ) where
  toFun M k := match k with
    | Sum.inl 0 => blkmp M.1 0 0
    | Sum.inl 1 => blkmp M.1 0 1
    | Sum.inl 2 => blkmp M.1 1 1
    | Sum.inr (Sum.inl j) => blk0p M.1 0 j
    | Sum.inr (Sum.inr (Sum.inl ij)) => blkpp M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => blk0m M.1 0 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))) => blkpm M.1 0 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))) => blkpm M.1 0 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))) => blkpm M.1 1 1
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inl (i, j))))
    let A0p : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun _ j => c (Sum.inr (Sum.inl j))
    let A0m : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun _ j => c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    let Apm := sym2OfVec (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))))
                         (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))))
                         (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))))
    let Amp := sym2OfVec (c (Sum.inl 0)) (c (Sum.inl 1)) (c (Sum.inl 2))
    ⟨block3 App A0mᵀ Apm A0p 0 A0m Amp (-A0pᵀ) (-Appᵀ),
      by rw [mem_osp14Submodule_iff]; simp [Apm, Amp]⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp14Submodule_iff M.1).mp M.2
    conv_rhs => rw [← block3_eta M.1]
    rw [hosp.1, hosp.2.1, hosp.2.2.2.2.1, hosp.2.2.2.2.2]
    have h0p : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0p M.1 0 j) = blk0p M.1 := by
      ext i j; fin_cases i; rfl
    have h0m : (Matrix.of fun (_ : Fin 1) (j : Fin 2) => blk0m M.1 0 j) = blk0m M.1 := by
      ext i j; fin_cases i; rfl
    have hpm10 : blkpm M.1 1 0 = blkpm M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    have hmp10 : blkmp M.1 1 0 = blkmp M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    have hpm : sym2OfVec (blkpm M.1 0 0) (blkpm M.1 0 1) (blkpm M.1 1 1) = blkpm M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, hpm10]
    have hmp : sym2OfVec (blkmp M.1 0 0) (blkmp M.1 0 1) (blkmp M.1 1 1) = blkmp M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, hmp10]
    rw [block3_inj]
    refine ⟨rfl, ?_, hpm, h0p, rfl, h0m, hmp, ?_, rfl⟩
    · rw [h0m]
    · rw [h0p]
  right_inv c := by
    funext k
    rcases k with k | (j | (⟨i, j⟩ | (j | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl
  map_add' X Y := by
    funext k
    rcases k with k | (j | (⟨i, j⟩ | (j | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl
  map_smul' r X := by
    funext k
    rcases k with k | (j | (⟨i, j⟩ | (j | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

theorem finrank_osp14_gradeM2 :
    Module.finrank ℂ ↥(osp14Submodule ⊓ gradeM2Submodule 2 1 2 ℂ) = 3 := by
  rw [finrank_of_equiv_fintype osp14GradeM2Equiv]; decide

theorem finrank_osp14_gradeM1 :
    Module.finrank ℂ ↥(osp14Submodule ⊓ gradeM1Submodule 2 1 2 ℂ) = 2 := by
  rw [finrank_of_equiv_fintype osp14GradeM1Equiv]; decide

theorem finrank_osp14_grade0 :
    Module.finrank ℂ ↥(osp14Submodule ⊓ grade0Submodule 2 1 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype osp14Grade0Equiv]; decide

theorem finrank_osp14_gradeP1 :
    Module.finrank ℂ ↥(osp14Submodule ⊓ gradeP1Submodule 2 1 2 ℂ) = 2 := by
  rw [finrank_of_equiv_fintype osp14GradeP1Equiv]; decide

theorem finrank_osp14_gradeP2 :
    Module.finrank ℂ ↥(osp14Submodule ⊓ gradeP2Submodule 2 1 2 ℂ) = 3 := by
  rw [finrank_of_equiv_fintype osp14GradeP2Equiv]; decide

theorem finrank_osp14 : Module.finrank ℂ osp14Submodule = 14 := by
  rw [finrank_of_equiv_fintype osp14TotalEquiv]; decide

noncomputable def osp14GradeM2Basis := basisOfEquiv osp14GradeM2Equiv
noncomputable def osp14GradeM1Basis := basisOfEquiv osp14GradeM1Equiv
noncomputable def osp14Grade0Basis := basisOfEquiv osp14Grade0Equiv
noncomputable def osp14GradeP1Basis := basisOfEquiv osp14GradeP1Equiv
noncomputable def osp14GradeP2Basis := basisOfEquiv osp14GradeP2Equiv
noncomputable def osp14TotalBasis := basisOfEquiv osp14TotalEquiv

theorem osp14GradeM2_linearIndependent : LinearIndependent ℂ osp14GradeM2Basis :=
  osp14GradeM2Basis.linearIndependent
theorem osp14GradeM2_span_eq_top : Submodule.span ℂ (Set.range osp14GradeM2Basis) = ⊤ :=
  osp14GradeM2Basis.span_eq
theorem osp14GradeM1_linearIndependent : LinearIndependent ℂ osp14GradeM1Basis :=
  osp14GradeM1Basis.linearIndependent
theorem osp14GradeM1_span_eq_top : Submodule.span ℂ (Set.range osp14GradeM1Basis) = ⊤ :=
  osp14GradeM1Basis.span_eq
theorem osp14Grade0_linearIndependent : LinearIndependent ℂ osp14Grade0Basis :=
  osp14Grade0Basis.linearIndependent
theorem osp14Grade0_span_eq_top : Submodule.span ℂ (Set.range osp14Grade0Basis) = ⊤ :=
  osp14Grade0Basis.span_eq
theorem osp14GradeP1_linearIndependent : LinearIndependent ℂ osp14GradeP1Basis :=
  osp14GradeP1Basis.linearIndependent
theorem osp14GradeP1_span_eq_top : Submodule.span ℂ (Set.range osp14GradeP1Basis) = ⊤ :=
  osp14GradeP1Basis.span_eq
theorem osp14GradeP2_linearIndependent : LinearIndependent ℂ osp14GradeP2Basis :=
  osp14GradeP2Basis.linearIndependent
theorem osp14GradeP2_span_eq_top : Submodule.span ℂ (Set.range osp14GradeP2Basis) = ⊤ :=
  osp14GradeP2Basis.span_eq
theorem osp14Total_linearIndependent : LinearIndependent ℂ osp14TotalBasis :=
  osp14TotalBasis.linearIndependent
theorem osp14Total_span_eq_top : Submodule.span ℂ (Set.range osp14TotalBasis) = ⊤ :=
  osp14TotalBasis.span_eq

end Family3_Osp14

/-! ## 5. Family 4: `osp(2|4)` (`(2|2|2)`, dim `19 = 3 ⊕ 4 ⊕ 5 ⊕ 4 ⊕ 3`) -/

section Family4_Osp24

def eta0C : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma eta0C_transpose : eta0Cᵀ = eta0C := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma eta0C_sq : eta0C * eta0C = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta0C, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthosymplectic bilinear form `G_{osp(2|4)}` on `(2|2|2)`. -/
def G_osp24 : GLThreeSector 2 2 2 ℂ :=
  block3 0 0 1 0 eta0C 0 (-1) 0 0

/-- Orthosymplectic Lie superalgebra `osp(2|4)` over `ℂ` (`p₀ : 1 → 2`). -/
def osp24Submodule : Submodule ℂ (GLThreeSector 2 2 2 ℂ) where
  carrier := { M | supertranspose M * G_osp24 + G_osp24 * M = 0 }
  zero_mem' := by
    have hz : supertranspose (0 : GLThreeSector 2 2 2 ℂ) = 0 := by
      have := supertranspose_smul (0 : ℂ) (0 : GLThreeSector 2 2 2 ℂ)
      simpa using this
    simp [hz]
  add_mem' {X Y} hX hY := by
    change supertranspose (X + Y) * G_osp24 + G_osp24 * (X + Y) = 0
    rw [supertranspose_add, add_mul, mul_add]
    calc (supertranspose X * G_osp24 + supertranspose Y * G_osp24) + (G_osp24 * X + G_osp24 * Y)
        = (supertranspose X * G_osp24 + G_osp24 * X) + (supertranspose Y * G_osp24 + G_osp24 * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change supertranspose (c • X) * G_osp24 + G_osp24 * (c • X) = 0
    rw [supertranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

private lemma so11C_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Aᵀ * eta0C + eta0C * A = 0 ↔
      A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = -A 0 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      eta0C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h00 h01 h11
    have h10_0 : A 1 0 = 0 := by
      have h2 : (2 : ℂ) * A 1 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h01_0 : A 0 1 = 0 := by
      have h2 : (2 : ℂ) * A 0 1 = 0 := by linear_combination h11
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact ⟨h01_0, h10_0, eq_neg_of_add_eq_zero_right (by linear_combination h01)⟩
  · rintro ⟨h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        eta0C, Matrix.vecMul, dotProduct, h01, h10, h11]; first | done | ring)

lemma mem_osp24Submodule_iff (M : GLThreeSector 2 2 2 ℂ) :
    M ∈ osp24Submodule ↔
      blkmm M = -(blkpp M)ᵀ ∧
      blk00 M 0 1 = 0 ∧ blk00 M 1 0 = 0 ∧ blk00 M 1 1 = -blk00 M 0 0 ∧
      blkpm M = (blkpm M)ᵀ ∧ blkmp M = (blkmp M)ᵀ ∧
      blkp0 M = (blk0m M)ᵀ * eta0C ∧ blkm0 M = -((blk0p M)ᵀ * eta0C) := by
  change supertranspose M * G_osp24 + G_osp24 * M = 0 ↔ _
  have hmat : supertranspose M * G_osp24 + G_osp24 * M = 0 ↔
      -(blkmp M)ᵀ + blkmp M = 0 ∧
      (blk0p M)ᵀ * eta0C + blkm0 M = 0 ∧
      (blkpp M)ᵀ + blkmm M = 0 ∧
      (blkm0 M)ᵀ + eta0C * blk0p M = 0 ∧
      (blk00 M)ᵀ * eta0C + eta0C * blk00 M = 0 ∧
      -(blkp0 M)ᵀ + eta0C * blk0m M = 0 ∧
      -(blkmm M)ᵀ - blkpp M = 0 ∧
      (blk0m M)ᵀ * eta0C - blkp0 M = 0 ∧
      (blkpm M)ᵀ - blkpm M = 0 := by
    have hM : M = block3 (blkpp M) (blkp0 M) (blkpm M) (blk0p M) (blk00 M) (blk0m M)
        (blkmp M) (blkm0 M) (blkmm M) := (block3_eta M).symm
    conv_lhs => rw [hM]
    unfold supertranspose G_osp24
    simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
      blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3]
    rw [block3_mul, block3_mul, block3_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add]
    rw [← block3_zero (p := 2) (q := 2) (r := 2) (R := ℂ), block3_inj]
    simp only [sub_eq_add_neg]
  rw [hmat, so11C_iff (blk00 M)]
  constructor
  · rintro ⟨h1, h2, h3, _, ⟨h5a, h5b, h5c⟩, _, _, h8, h9⟩
    exact ⟨eq_neg_of_add_eq_zero_right h3, h5a, h5b, h5c,
      (sub_eq_zero.mp h9).symm, (eq_of_neg_add_eq_zero h1).symm,
      (sub_eq_zero.mp h8).symm, eq_neg_of_add_eq_zero_right h2⟩
  · rintro ⟨hmm, h00a, h00b, h00c, hpm, hmp, hp0, hm0⟩
    refine ⟨?_, ?_, ?_, ?_, ⟨h00a, h00b, h00c⟩, ?_, ?_, ?_, ?_⟩
    · rw [← hmp, neg_add_cancel]
    · rw [hm0, add_neg_cancel]
    · rw [hmm, add_neg_cancel]
    · simp [hm0, Matrix.neg_mul, eta0C_transpose, eta0C_sq, ← mul_assoc]
    · simp [hp0, eta0C_transpose, eta0C_sq, ← mul_assoc]
    · simp [hmm]
    · simp [hp0]
    · simp [← hpm]

theorem osp24_gradeP2_mem {X : GLThreeSector 2 2 2 ℂ} (hX : X ∈ osp24Submodule) :
    (threeSectorFrame 2 2 2 ℂ).gradeP2 X ∈ osp24Submodule := by
  have h := (mem_osp24Submodule_iff X).mp hX
  rw [gradeP2_block3, mem_osp24Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
  exact h.2.2.2.2.1

theorem osp24_gradeP1_mem {X : GLThreeSector 2 2 2 ℂ} (hX : X ∈ osp24Submodule) :
    (threeSectorFrame 2 2 2 ℂ).gradeP1 X ∈ osp24Submodule := by
  have h := (mem_osp24Submodule_iff X).mp hX
  rw [gradeP1_block3, mem_osp24Submodule_iff]
  simp [h.2.2.2.2.2.2.1]

theorem osp24_grade0_mem {X : GLThreeSector 2 2 2 ℂ} (hX : X ∈ osp24Submodule) :
    (threeSectorFrame 2 2 2 ℂ).grade0 X ∈ osp24Submodule := by
  have h := (mem_osp24Submodule_iff X).mp hX
  rw [grade0_block3, mem_osp24Submodule_iff]
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]

theorem osp24_gradeM1_mem {X : GLThreeSector 2 2 2 ℂ} (hX : X ∈ osp24Submodule) :
    (threeSectorFrame 2 2 2 ℂ).gradeM1 X ∈ osp24Submodule := by
  have h := (mem_osp24Submodule_iff X).mp hX
  rw [gradeM1_block3, mem_osp24Submodule_iff]
  simp [h.2.2.2.2.2.2.2]

theorem osp24_gradeM2_mem {X : GLThreeSector 2 2 2 ℂ} (hX : X ∈ osp24Submodule) :
    (threeSectorFrame 2 2 2 ℂ).gradeM2 X ∈ osp24Submodule := by
  have h := (mem_osp24Submodule_iff X).mp hX
  rw [gradeM2_block3, mem_osp24Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
  exact h.2.2.2.2.2.1

theorem osp24_bracket_mem (p q : Bool) {X Y : GLThreeSector 2 2 2 ℂ}
    (hX : X ∈ osp24Submodule) (hY : Y ∈ osp24Submodule)
    (hp : parityCond (threeSectorFrame 2 2 2 ℂ) p X)
    (hq : parityCond (threeSectorFrame 2 2 2 ℂ) q Y) :
    gradedBracket true p q X Y ∈ osp24Submodule :=
  orthosymplectic_bracket_mem two_ne_zero G_osp24 p q hX hY hp hq

/-- `osp(2|4)` as a `FiveGradedObj ℂ` (`(2|2|2)`, `isSuperalgebra = true`). -/
def osp24Obj : FiveGradedObj ℂ :=
  subalgebraThreeSectorObj 2 2 2 ℂ true osp24Submodule
    osp24_gradeP2_mem osp24_gradeP1_mem osp24_grade0_mem osp24_gradeM1_mem osp24_gradeM2_mem
    osp24_bracket_mem

/-- Canonical `ThreeSectorRealization` of `osp24Obj` inside `gl(2|2|2)`. -/
def osp24Realization : ThreeSectorRealization osp24Obj 2 2 2 :=
  subalgebraThreeSectorRealization 2 2 2 ℂ true osp24Submodule
    osp24_gradeP2_mem osp24_gradeP1_mem osp24_grade0_mem osp24_gradeM1_mem osp24_gradeM2_mem
    osp24_bracket_mem

def osp24Z_grade : GLThreeSector 2 2 2 ℂ := Z_grade 2 2 2 ℂ

/-- Intrinsic chiral charge `R_chiral = diag(0₂, σ₃, 0₂) ∈ so(2) ⊂ g₀ ∩ osp(2|4)`. -/
def osp24R_chiral : GLThreeSector 2 2 2 ℂ :=
  block3 0 0 0 0 pauli3 0 0 0 0

def J3_osp24 : GLThreeSector 2 2 2 ℂ :=
  block3 pauli3 0 0 0 0 0 0 0 (-pauli3)

def K3_osp24 : GLThreeSector 2 2 2 ℂ :=
  block3 (Complex.I • pauli3) 0 0 0 0 0 0 0 ((-Complex.I) • pauli3)

def osp24Q (a : Fin 2) : GLThreeSector 2 2 2 ℂ :=
  let A0m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = a then 1 else 0
  block3 0 (A0mᵀ * eta0C) 0 0 0 A0m 0 0 0

def osp24Qb (a : Fin 2) : GLThreeSector 2 2 2 ℂ :=
  let A0m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = a then 1 else 0
  block3 0 (A0mᵀ * eta0C) 0 0 0 A0m 0 0 0

def osp24P (μ : Fin 3) : GLThreeSector 2 2 2 ℂ :=
  match μ with
  | 0 => block3 0 0 (sym2OfVec 1 0 0) 0 0 0 0 0 0
  | 1 => block3 0 0 (sym2OfVec 0 0 1) 0 0 0 0 0 0
  | 2 => block3 0 0 (sym2OfVec 0 1 0) 0 0 0 0 0 0

theorem osp24Z_grade_mem : osp24Z_grade ∈ osp24Submodule := by
  rw [osp24Z_grade, Z_grade_eq_block3, mem_osp24Submodule_iff]
  simp

theorem osp24R_chiral_mem : osp24R_chiral ∈ osp24Submodule := by
  rw [osp24R_chiral, mem_osp24Submodule_iff]
  simp [pauli3]

theorem osp24R_chiral_mem_grade0 : osp24R_chiral ∈ grade0Submodule 2 2 2 ℂ := by
  rw [osp24R_chiral, mem_grade0Submodule_iff]; simp

theorem J3_osp24_mem : J3_osp24 ∈ osp24Submodule := by
  rw [J3_osp24, mem_osp24Submodule_iff]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

theorem K3_osp24_mem : K3_osp24 ∈ osp24Submodule := by
  rw [K3_osp24, mem_osp24Submodule_iff]
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

theorem osp24Q_mem (a : Fin 2) : osp24Q a ∈ osp24Submodule := by
  rw [osp24Q, mem_osp24Submodule_iff]; simp

theorem osp24Qb_mem (a : Fin 2) : osp24Qb a ∈ osp24Submodule := by
  rw [osp24Qb, mem_osp24Submodule_iff]; simp

theorem osp24P_mem (μ : Fin 3) : osp24P μ ∈ osp24Submodule := by
  fin_cases μ <;> dsimp [osp24P] <;> rw [mem_osp24Submodule_iff] <;> simp

theorem osp24_J3_K3_comm : SupergradedBracket.commutator J3_osp24 K3_osp24 = 0 := by
  unfold SupergradedBracket.commutator J3_osp24 K3_osp24
  simp [block3_mul]

theorem osp24_J3_Z_grade_comm : SupergradedBracket.commutator J3_osp24 osp24Z_grade = 0 := by
  unfold SupergradedBracket.commutator J3_osp24 osp24Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem osp24_K3_Z_grade_comm : SupergradedBracket.commutator K3_osp24 osp24Z_grade = 0 := by
  unfold SupergradedBracket.commutator K3_osp24 osp24Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem osp24_R_chiral_Q (a : Fin 2) :
    SupergradedBracket.commutator osp24R_chiral (osp24Q a) = -osp24Q a := by
  unfold SupergradedBracket.commutator osp24R_chiral osp24Q
  rw [block3_mul, block3_mul, block3_sub, block3_neg, block3_inj]
  refine ⟨by simp, ?_, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul, pauli3, eta0C, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, if_true, if_false,
        zero_mul, mul_zero, one_mul, mul_one, neg_zero, add_zero, zero_add, sub_zero, zero_sub] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.zero_apply,
        pauli3, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, if_true, if_false, zero_mul, mul_zero, one_mul, mul_one,
        neg_zero, add_zero, zero_add, sub_zero, zero_sub] <;>
      norm_num

theorem osp24_R_chiral_Qb (a : Fin 2) :
    SupergradedBracket.commutator osp24R_chiral (osp24Qb a) = osp24Qb a := by
  unfold SupergradedBracket.commutator osp24R_chiral osp24Qb
  rw [block3_mul, block3_mul, block3_sub, block3_inj]
  refine ⟨by simp, ?_, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, pauli3, eta0C,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, if_true, if_false, zero_mul, mul_zero, one_mul, mul_one,
        add_zero, zero_add, sub_zero, zero_sub] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, pauli3,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, if_true, if_false, zero_mul, mul_zero, one_mul, mul_one,
        add_zero, zero_add, sub_zero, zero_sub] <;>
      norm_num

theorem osp24_R_chiral_gradeP2 {P : GLThreeSector 2 2 2 ℂ}
    (hP : P ∈ gradeP2Submodule 2 2 2 ℂ) :
    SupergradedBracket.commutator osp24R_chiral P = 0 := by
  have hPblk := mem_gradeP2Submodule_iff.mp hP
  unfold SupergradedBracket.commutator osp24R_chiral
  conv_lhs =>
    arg 1; arg 2; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  conv_lhs =>
    arg 2; arg 1; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  simp [block3_mul]

theorem osp24_R_chiral_P (μ : Fin 3) :
    SupergradedBracket.commutator osp24R_chiral (osp24P μ) = 0 := by
  apply osp24_R_chiral_gradeP2
  fin_cases μ <;> dsimp [osp24P] <;> rw [mem_gradeP2Submodule_iff] <;> simp

theorem osp24_noncommutative :
    ∃ A B : GLThreeSector 2 2 2 ℂ,
      A ∈ osp24Submodule ∧ B ∈ osp24Submodule ∧ A * B ≠ B * A := by
  refine ⟨osp24R_chiral, osp24Q 0, osp24R_chiral_mem, osp24Q_mem 0, ?_⟩
  intro hEq
  have hComm : SupergradedBracket.commutator osp24R_chiral (osp24Q 0) = 0 := sub_eq_zero.mpr hEq
  rw [osp24_R_chiral_Q 0] at hComm
  have hEntry := congrFun (congrFun hComm (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inr 0))
  simp [osp24Q, block3] at hEntry

/-! ### Per-Grade `Module.finrank` Split `3 ⊕ 4 ⊕ 5 ⊕ 4 ⊕ 3 = 19` for `osp(2|4)` -/

noncomputable def osp24GradeP2Equiv :
    ↥(osp24Submodule ⊓ gradeP2Submodule 2 2 2 ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M k := match k with
    | 0 => blkpm M.1 0 0
    | 1 => blkpm M.1 0 1
    | 2 => blkpm M.1 1 1
  invFun c := ⟨block3 0 0 (sym2OfVec (c 0) (c 1) (c 2)) 0 0 0 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_osp24Submodule_iff]; simp,
       by rw [mem_gradeP2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h10 : blkpm M.1 1 0 = blkpm M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, h10]
  right_inv c := by funext k; fin_cases k <;> rfl
  map_add' X Y := by funext k; fin_cases k <;> rfl
  map_smul' r X := by funext k; fin_cases k <;> rfl

noncomputable def osp24GradeM2Equiv :
    ↥(osp24Submodule ⊓ gradeM2Submodule 2 2 2 ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M k := match k with
    | 0 => blkmp M.1 0 0
    | 1 => blkmp M.1 0 1
    | 2 => blkmp M.1 1 1
  invFun c := ⟨block3 0 0 0 0 0 0 (sym2OfVec (c 0) (c 1) (c 2)) 0 0,
    Submodule.mem_inf.mpr
      ⟨by rw [mem_osp24Submodule_iff]; simp,
       by rw [mem_gradeM2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    have h10 : blkmp M.1 1 0 = blkmp M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, h10]
  right_inv c := by funext k; fin_cases k <;> rfl
  map_add' X Y := by funext k; fin_cases k <;> rfl
  map_smul' r X := by funext k; fin_cases k <;> rfl

noncomputable def osp24GradeP1Equiv :
    ↥(osp24Submodule ⊓ gradeP1Submodule 2 2 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blk0m M.1 ij.1 ij.2
  invFun c :=
    let A0m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (i, j)
    ⟨block3 0 (A0mᵀ * eta0C) 0 0 0 A0m 0 0 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp24Submodule_iff]; simp,
         by rw [mem_gradeP1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hosp.2.2.2.2.2.2.1]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def osp24GradeM1Equiv :
    ↥(osp24Submodule ⊓ gradeM1Submodule 2 2 2 ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun M ij := blk0p M.1 ij.1 ij.2
  invFun c :=
    let A0p : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (i, j)
    ⟨block3 0 0 0 A0p 0 0 0 (-(A0pᵀ * eta0C)) 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp24Submodule_iff]; simp,
         by rw [mem_gradeM1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hosp.2.2.2.2.2.2.2]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def osp24Grade0Equiv :
    ↥(osp24Submodule ⊓ grade0Submodule 2 2 2 ℂ) ≃ₗ[ℂ]
      ((Fin 2 × Fin 2) ⊕ Unit → ℂ) where
  toFun M k := match k with
    | Sum.inl ij => blkpp M.1 ij.1 ij.2
    | Sum.inr () => blk00 M.1 0 0
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => c (Sum.inl (i, j))
    let A00 : Matrix (Fin 2) (Fin 2) ℂ := c (Sum.inr ()) • pauli3
    ⟨block3 App 0 0 0 A00 0 0 0 (-Appᵀ),
      Submodule.mem_inf.mpr
        ⟨by rw [mem_osp24Submodule_iff]; simp [A00, pauli3],
         by rw [mem_grade0Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_grade0Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, hosp.1]
    rw [block3_inj]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli3, hosp.2.1, hosp.2.2.1, hosp.2.2.2.1]
  right_inv c := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩
    · rfl
    · simp [pauli3]
  map_add' X Y := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩ <;> rfl
  map_smul' r X := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩ <;> rfl

noncomputable def osp24TotalEquiv :
    ↥osp24Submodule ≃ₗ[ℂ]
      (Fin 3 ⊕ (Fin 2 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Unit) ⊕ (Fin 2 × Fin 2) ⊕ Fin 3 → ℂ) where
  toFun M k := match k with
    | Sum.inl 0 => blkmp M.1 0 0
    | Sum.inl 1 => blkmp M.1 0 1
    | Sum.inl 2 => blkmp M.1 1 1
    | Sum.inr (Sum.inl ij) => blk0p M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ij))) => blkpp M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))) => blk00 M.1 0 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ij))) => blk0m M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))) => blkpm M.1 0 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))) => blkpm M.1 0 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))) => blkpm M.1 1 1
  invFun c :=
    let App : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j)))))
    let A00 : Matrix (Fin 2) (Fin 2) ℂ :=
      c (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))) • pauli3
    let A0p : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inl (i, j)))
    let A0m : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    let Apm := sym2OfVec (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))))
                         (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))))
                         (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))))
    let Amp := sym2OfVec (c (Sum.inl 0)) (c (Sum.inl 1)) (c (Sum.inl 2))
    ⟨block3 App (A0mᵀ * eta0C) Apm A0p A00 A0m Amp (-(A0pᵀ * eta0C)) (-Appᵀ),
      by rw [mem_osp24Submodule_iff]; simp [A00, pauli3, Apm, Amp]⟩
  left_inv M := by
    apply Subtype.ext
    have hosp := (mem_osp24Submodule_iff M.1).mp M.2
    conv_rhs => rw [← block3_eta M.1]
    rw [hosp.1, hosp.2.2.2.2.2.2.1, hosp.2.2.2.2.2.2.2]
    have hpm10 : blkpm M.1 1 0 = blkpm M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    have hmp10 : blkmp M.1 1 0 = blkmp M.1 0 1 := by
      have h := congrFun (congrFun hosp.2.2.2.2.2.1 1) 0
      simpa [Matrix.transpose_apply] using h
    have hpm : sym2OfVec (blkpm M.1 0 0) (blkpm M.1 0 1) (blkpm M.1 1 1) = blkpm M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, hpm10]
    have hmp : sym2OfVec (blkmp M.1 0 0) (blkmp M.1 0 1) (blkmp M.1 1 1) = blkmp M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OfVec, hmp10]
    have h00 : (blk00 M.1 0 0) • pauli3 = blk00 M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli3, hosp.2.1, hosp.2.2.1, hosp.2.2.2.1]
    rw [block3_inj]
    exact ⟨rfl, rfl, hpm, rfl, h00, rfl, hmp, rfl, rfl⟩
  right_inv c := by
    funext k
    rcases k with k | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · simp [pauli3]
    · rfl
    · fin_cases k <;> rfl
  map_add' X Y := by
    funext k
    rcases k with k | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl
  map_smul' r X := by
    funext k
    rcases k with k | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | k)))
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

theorem finrank_osp24_gradeM2 :
    Module.finrank ℂ ↥(osp24Submodule ⊓ gradeM2Submodule 2 2 2 ℂ) = 3 := by
  rw [finrank_of_equiv_fintype osp24GradeM2Equiv]; decide

theorem finrank_osp24_gradeM1 :
    Module.finrank ℂ ↥(osp24Submodule ⊓ gradeM1Submodule 2 2 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype osp24GradeM1Equiv]; decide

theorem finrank_osp24_grade0 :
    Module.finrank ℂ ↥(osp24Submodule ⊓ grade0Submodule 2 2 2 ℂ) = 5 := by
  rw [finrank_of_equiv_fintype osp24Grade0Equiv]; decide

theorem finrank_osp24_gradeP1 :
    Module.finrank ℂ ↥(osp24Submodule ⊓ gradeP1Submodule 2 2 2 ℂ) = 4 := by
  rw [finrank_of_equiv_fintype osp24GradeP1Equiv]; decide

theorem finrank_osp24_gradeP2 :
    Module.finrank ℂ ↥(osp24Submodule ⊓ gradeP2Submodule 2 2 2 ℂ) = 3 := by
  rw [finrank_of_equiv_fintype osp24GradeP2Equiv]; decide

theorem finrank_osp24 : Module.finrank ℂ osp24Submodule = 19 := by
  rw [finrank_of_equiv_fintype osp24TotalEquiv]; decide

noncomputable def osp24GradeM2Basis := basisOfEquiv osp24GradeM2Equiv
noncomputable def osp24GradeM1Basis := basisOfEquiv osp24GradeM1Equiv
noncomputable def osp24Grade0Basis := basisOfEquiv osp24Grade0Equiv
noncomputable def osp24GradeP1Basis := basisOfEquiv osp24GradeP1Equiv
noncomputable def osp24GradeP2Basis := basisOfEquiv osp24GradeP2Equiv
noncomputable def osp24TotalBasis := basisOfEquiv osp24TotalEquiv

theorem osp24GradeM2_linearIndependent : LinearIndependent ℂ osp24GradeM2Basis :=
  osp24GradeM2Basis.linearIndependent
theorem osp24GradeM2_span_eq_top : Submodule.span ℂ (Set.range osp24GradeM2Basis) = ⊤ :=
  osp24GradeM2Basis.span_eq
theorem osp24GradeM1_linearIndependent : LinearIndependent ℂ osp24GradeM1Basis :=
  osp24GradeM1Basis.linearIndependent
theorem osp24GradeM1_span_eq_top : Submodule.span ℂ (Set.range osp24GradeM1Basis) = ⊤ :=
  osp24GradeM1Basis.span_eq
theorem osp24Grade0_linearIndependent : LinearIndependent ℂ osp24Grade0Basis :=
  osp24Grade0Basis.linearIndependent
theorem osp24Grade0_span_eq_top : Submodule.span ℂ (Set.range osp24Grade0Basis) = ⊤ :=
  osp24Grade0Basis.span_eq
theorem osp24GradeP1_linearIndependent : LinearIndependent ℂ osp24GradeP1Basis :=
  osp24GradeP1Basis.linearIndependent
theorem osp24GradeP1_span_eq_top : Submodule.span ℂ (Set.range osp24GradeP1Basis) = ⊤ :=
  osp24GradeP1Basis.span_eq
theorem osp24GradeP2_linearIndependent : LinearIndependent ℂ osp24GradeP2Basis :=
  osp24GradeP2Basis.linearIndependent
theorem osp24GradeP2_span_eq_top : Submodule.span ℂ (Set.range osp24GradeP2Basis) = ⊤ :=
  osp24GradeP2Basis.span_eq
theorem osp24Total_linearIndependent : LinearIndependent ℂ osp24TotalBasis :=
  osp24TotalBasis.linearIndependent
theorem osp24Total_span_eq_top : Submodule.span ℂ (Set.range osp24TotalBasis) = ⊤ :=
  osp24TotalBasis.span_eq

end Family4_Osp24

/-! ## 6. Family 5: `so(5,5)` Parabolic 5-Grading (`(4|2|4)`, dim `45 = 6 ⊕ 8 ⊕ 17 ⊕ 8 ⊕ 6`) -/

section Family5_So55

def eta0R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

lemma eta0R_transpose : eta0Rᵀ = eta0R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma eta0R_sq : eta0R * eta0R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta0R, Matrix.mul_apply, Fin.sum_univ_two]

/-- Hyperbolic `(5,5)` split-signature metric `G_{5,5}` on `(4|2|4)`. -/
def G55 : GLThreeSector 4 2 4 ℝ :=
  block3 0 0 1 0 eta0R 0 1 0 0

/-- Parabolic 5-graded real Lie algebra `so(5,5)` inside `gl(4|2|4)`. -/
def so55Submodule : Submodule ℝ (GLThreeSector 4 2 4 ℝ) where
  carrier := { M | Mᵀ * G55 + G55 * M = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * G55 + G55 * (X + Y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc (Xᵀ * G55 + Yᵀ * G55) + (G55 * X + G55 * Y)
        = (Xᵀ * G55 + G55 * X) + (Yᵀ * G55 + G55 * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * G55 + G55 * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

private lemma so11R_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Aᵀ * eta0R + eta0R * A = 0 ↔
      A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = -A 0 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      eta0R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h00 h01 h11
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        eta0R, Matrix.vecMul, dotProduct, h01, h10, h11]; first | done | ring)

lemma mem_so55Submodule_iff (M : GLThreeSector 4 2 4 ℝ) :
    M ∈ so55Submodule ↔
      blkmm M = -(blkpp M)ᵀ ∧
      blk00 M 0 1 = 0 ∧ blk00 M 1 0 = 0 ∧ blk00 M 1 1 = -blk00 M 0 0 ∧
      blkpm M = -(blkpm M)ᵀ ∧ blkmp M = -(blkmp M)ᵀ ∧
      blkp0 M = -((blk0m M)ᵀ * eta0R) ∧ blkm0 M = -((blk0p M)ᵀ * eta0R) := by
  change Mᵀ * G55 + G55 * M = 0 ↔ _
  have hmat : Mᵀ * G55 + G55 * M = 0 ↔
      (blkmp M)ᵀ + blkmp M = 0 ∧
      (blk0p M)ᵀ * eta0R + blkm0 M = 0 ∧
      (blkpp M)ᵀ + blkmm M = 0 ∧
      (blkm0 M)ᵀ + eta0R * blk0p M = 0 ∧
      (blk00 M)ᵀ * eta0R + eta0R * blk00 M = 0 ∧
      (blkp0 M)ᵀ + eta0R * blk0m M = 0 ∧
      (blkmm M)ᵀ + blkpp M = 0 ∧
      (blk0m M)ᵀ * eta0R + blkp0 M = 0 ∧
      (blkpm M)ᵀ + blkpm M = 0 := by
    have hM : M = block3 (blkpp M) (blkp0 M) (blkpm M) (blk0p M) (blk00 M) (blk0m M)
        (blkmp M) (blkm0 M) (blkmm M) := (block3_eta M).symm
    conv_lhs => rw [hM]
    unfold G55
    rw [block3_transpose, block3_mul, block3_mul, block3_add]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    rw [← block3_zero (p := 4) (q := 2) (r := 4) (R := ℝ), block3_inj]
  rw [hmat, so11R_iff (blk00 M)]
  constructor
  · rintro ⟨h1, h2, h3, _, ⟨h5a, h5b, h5c⟩, _, _, h8, h9⟩
    exact ⟨eq_neg_of_add_eq_zero_right h3, h5a, h5b, h5c,
      eq_neg_of_add_eq_zero_right h9, eq_neg_of_add_eq_zero_right h1,
      eq_neg_of_add_eq_zero_right h8, eq_neg_of_add_eq_zero_right h2⟩
  · rintro ⟨hmm, h00a, h00b, h00c, hpm, hmp, hp0, hm0⟩
    refine ⟨?_, ?_, ?_, ?_, ⟨h00a, h00b, h00c⟩, ?_, ?_, ?_, ?_⟩
    · conv_lhs => arg 2; rw [hmp]
      rw [add_neg_cancel]
    · simp [hm0]
    · simp [hmm]
    · conv_lhs => arg 1; arg 1; rw [hm0]
      simp [eta0R_transpose, eta0R_sq, ← mul_assoc]
    · conv_lhs => arg 1; arg 1; rw [hp0]
      simp [eta0R_transpose, eta0R_sq, ← mul_assoc]
    · simp [hmm]
    · simp [hp0]
    · conv_lhs => arg 2; rw [hpm]
      rw [add_neg_cancel]

theorem so55_gradeP2_mem {X : GLThreeSector 4 2 4 ℝ} (hX : X ∈ so55Submodule) :
    (threeSectorFrame 4 2 4 ℝ).gradeP2 X ∈ so55Submodule := by
  have h := (mem_so55Submodule_iff X).mp hX
  rw [gradeP2_block3, mem_so55Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
  exact h.2.2.2.2.1

theorem so55_gradeP1_mem {X : GLThreeSector 4 2 4 ℝ} (hX : X ∈ so55Submodule) :
    (threeSectorFrame 4 2 4 ℝ).gradeP1 X ∈ so55Submodule := by
  have h := (mem_so55Submodule_iff X).mp hX
  rw [gradeP1_block3, mem_so55Submodule_iff]
  simp [h.2.2.2.2.2.2.1]

theorem so55_grade0_mem {X : GLThreeSector 4 2 4 ℝ} (hX : X ∈ so55Submodule) :
    (threeSectorFrame 4 2 4 ℝ).grade0 X ∈ so55Submodule := by
  have h := (mem_so55Submodule_iff X).mp hX
  rw [grade0_block3, mem_so55Submodule_iff]
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]

theorem so55_gradeM1_mem {X : GLThreeSector 4 2 4 ℝ} (hX : X ∈ so55Submodule) :
    (threeSectorFrame 4 2 4 ℝ).gradeM1 X ∈ so55Submodule := by
  have h := (mem_so55Submodule_iff X).mp hX
  rw [gradeM1_block3, mem_so55Submodule_iff]
  simp [h.2.2.2.2.2.2.2]

theorem so55_gradeM2_mem {X : GLThreeSector 4 2 4 ℝ} (hX : X ∈ so55Submodule) :
    (threeSectorFrame 4 2 4 ℝ).gradeM2 X ∈ so55Submodule := by
  have h := (mem_so55Submodule_iff X).mp hX
  rw [gradeM2_block3, mem_so55Submodule_iff]
  simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
    blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
    neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
  exact h.2.2.2.2.2.1

theorem so55_bracket_mem (p q : Bool) {X Y : GLThreeSector 4 2 4 ℝ}
    (hX : X ∈ so55Submodule) (hY : Y ∈ so55Submodule)
    (_ : parityCond (threeSectorFrame 4 2 4 ℝ) p X)
    (_ : parityCond (threeSectorFrame 4 2 4 ℝ) q Y) :
    gradedBracket false p q X Y ∈ so55Submodule := by
  have hXG : Xᵀ * G55 = -(G55 * X) := eq_neg_of_add_eq_zero_left hX
  have hYG : Yᵀ * G55 = -(G55 * Y) := eq_neg_of_add_eq_zero_left hY
  change (X * Y - Y * X)ᵀ * G55 + G55 * (X * Y - Y * X) = 0
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, mul_assoc, hXG, mul_assoc, hYG,
    mul_neg, mul_neg, ← mul_assoc Yᵀ, hYG, ← mul_assoc Xᵀ, hXG]
  noncomm_ring

/-- Parabolic 5-graded `so(5,5)` as a `FiveGradedObj ℝ` (`(4|2|4)`, `isSuperalgebra = false`). -/
def so55Obj : FiveGradedObj ℝ :=
  subalgebraThreeSectorObj 4 2 4 ℝ false so55Submodule
    so55_gradeP2_mem so55_gradeP1_mem so55_grade0_mem so55_gradeM1_mem so55_gradeM2_mem
    so55_bracket_mem

/-- Canonical `ThreeSectorRealization` of `so55Obj` inside `gl(4|2|4)`. -/
def so55Realization : ThreeSectorRealization so55Obj 4 2 4 :=
  subalgebraThreeSectorRealization 4 2 4 ℝ false so55Submodule
    so55_gradeP2_mem so55_gradeP1_mem so55_grade0_mem so55_gradeM1_mem so55_gradeM2_mem
    so55_bracket_mem

/-! ### Explicit `so(5,5)` Generators: `so(1,3) ⊂ g₀`, Chiral Spinors `⊂ g₊₁`, Null Bivectors `⊂ g₊₂` -/

def so55Z_grade : GLThreeSector 4 2 4 ℝ := Z_grade 4 2 4 ℝ

def so55R_chiral : GLThreeSector 4 2 4 ℝ :=
  block3 0 0 0 0 !![1, 0; 0, -1] 0 0 0 0

def minkowskiEtaMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

def lorRot12 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

def lorRot23 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def lorRot31 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0]

def lorBoost01 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def lorBoost02 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

def lorBoost03 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

def IsInSO13Mat (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Xᵀ * minkowskiEtaMat + minkowskiEtaMat * X = 0

theorem lorRot12_mem_so13 : IsInSO13Mat lorRot12 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorRot12, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorRot23_mem_so13 : IsInSO13Mat lorRot23 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorRot23, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorRot31_mem_so13 : IsInSO13Mat lorRot31 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorRot31, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost01_mem_so13 : IsInSO13Mat lorBoost01 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorBoost01, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost02_mem_so13 : IsInSO13Mat lorBoost02 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorBoost02, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost03_mem_so13 : IsInSO13Mat lorBoost03 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lorBoost03, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorRot12_lorRot23_ne : lorRot12 * lorRot23 ≠ lorRot23 * lorRot12 := by
  intro hEq
  have h13 := congrFun (congrFun hEq 1) 3
  simp [lorRot12, lorRot23, Matrix.mul_apply, Fin.sum_univ_four] at h13

theorem so13_commutator_closed {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : IsInSO13Mat X) (hY : IsInSO13Mat Y) :
    IsInSO13Mat (X * Y - Y * X) := by
  have hXη : Xᵀ * minkowskiEtaMat = -(minkowskiEtaMat * X) := eq_neg_of_add_eq_zero_left hX
  have hYη : Yᵀ * minkowskiEtaMat = -(minkowskiEtaMat * Y) := eq_neg_of_add_eq_zero_left hY
  unfold IsInSO13Mat
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, mul_assoc, hXη, mul_assoc, hYη,
    mul_neg, mul_neg, ← mul_assoc Yᵀ, hYη, ← mul_assoc Xᵀ, hXη]
  noncomm_ring

/-- Embedding `gl(4, ℝ) ↪ g₀ ∩ so(5,5)` via `A ↦ diag(A, 0₂, -Aᵀ)`. -/
def so55LorentzEmbed (A : Matrix (Fin 4) (Fin 4) ℝ) : GLThreeSector 4 2 4 ℝ :=
  block3 A 0 0 0 0 0 0 0 (-Aᵀ)

theorem so55LorentzEmbed_mem (A : Matrix (Fin 4) (Fin 4) ℝ) :
    so55LorentzEmbed A ∈ so55Submodule := by
  rw [so55LorentzEmbed, mem_so55Submodule_iff]; simp

theorem so55LorentzEmbed_mem_grade0 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    so55LorentzEmbed A ∈ grade0Submodule 4 2 4 ℝ := by
  rw [so55LorentzEmbed, mem_grade0Submodule_iff]; simp

theorem so55LorentzEmbed_commutator (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    SupergradedBracket.commutator (so55LorentzEmbed A) (so55LorentzEmbed B) =
      so55LorentzEmbed (A * B - B * A) := by
  unfold SupergradedBracket.commutator so55LorentzEmbed
  rw [block3_mul, block3_mul, block3_sub, block3_inj]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  simp only [zero_mul, mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    Matrix.transpose_sub, Matrix.transpose_mul]
  abel

def lorRot12_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorRot12
def lorRot23_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorRot23
def lorRot31_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorRot31
def lorBoost01_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorBoost01
def lorBoost02_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorBoost02
def lorBoost03_emb : GLThreeSector 4 2 4 ℝ := so55LorentzEmbed lorBoost03

def so55J3 : GLThreeSector 4 2 4 ℝ := lorRot12_emb
def so55K3 : GLThreeSector 4 2 4 ℝ := lorBoost03_emb

theorem so55Z_grade_mem : so55Z_grade ∈ so55Submodule := by
  rw [so55Z_grade, Z_grade_eq_block3, mem_so55Submodule_iff]; simp

theorem so55R_chiral_mem : so55R_chiral ∈ so55Submodule := by
  rw [so55R_chiral, mem_so55Submodule_iff]; simp

theorem so55_J3_K3_comm : SupergradedBracket.commutator so55J3 so55K3 = 0 := by
  unfold so55J3 so55K3 lorRot12_emb lorBoost03_emb
  rw [so55LorentzEmbed_commutator]
  have h0 : lorRot12 * lorBoost03 - lorBoost03 * lorRot12 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lorRot12, lorBoost03, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h0]
  unfold so55LorentzEmbed
  simp

theorem so55_J3_Z_grade_comm : SupergradedBracket.commutator so55J3 so55Z_grade = 0 := by
  unfold SupergradedBracket.commutator so55J3 lorRot12_emb so55LorentzEmbed so55Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

theorem so55_K3_Z_grade_comm : SupergradedBracket.commutator so55K3 so55Z_grade = 0 := by
  unfold SupergradedBracket.commutator so55K3 lorBoost03_emb so55LorentzEmbed so55Z_grade
  rw [Z_grade_eq_block3]
  simp [block3_mul]

/-- Chiral spinor generators `Q_k ∈ g₊₁ ∩ so(5,5)` with `[R_chiral, Q_k] = -Q_k`. -/
def so55Q (k : Fin 4) : GLThreeSector 4 2 4 ℝ :=
  let A0m : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = k then 1 else 0
  block3 0 (-(A0mᵀ * eta0R)) 0 0 0 A0m 0 0 0

/-- Conjugate chiral spinor generators `Q̄_k ∈ g₊₁ ∩ so(5,5)` with `[R_chiral, Q̄_k] = +Q̄_k`. -/
def so55Qb (k : Fin 4) : GLThreeSector 4 2 4 ℝ :=
  let A0m : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = k then 1 else 0
  block3 0 (-(A0mᵀ * eta0R)) 0 0 0 A0m 0 0 0

theorem so55Q_mem (k : Fin 4) : so55Q k ∈ so55Submodule := by
  rw [so55Q, mem_so55Submodule_iff]; simp

theorem so55Q_mem_gradeP1 (k : Fin 4) : so55Q k ∈ gradeP1Submodule 4 2 4 ℝ := by
  rw [so55Q, mem_gradeP1Submodule_iff]; simp

theorem so55Qb_mem (k : Fin 4) : so55Qb k ∈ so55Submodule := by
  rw [so55Qb, mem_so55Submodule_iff]; simp

theorem so55Qb_mem_gradeP1 (k : Fin 4) : so55Qb k ∈ gradeP1Submodule 4 2 4 ℝ := by
  rw [so55Qb, mem_gradeP1Submodule_iff]; simp

theorem so55_R_chiral_Q (k : Fin 4) :
    SupergradedBracket.commutator so55R_chiral (so55Q k) = -so55Q k := by
  unfold SupergradedBracket.commutator so55R_chiral so55Q
  rw [block3_mul, block3_mul, block3_sub, block3_neg, block3_inj]
  refine ⟨by simp, ?_, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [eta0R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail, Matrix.of_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.vecHead, Matrix.vecTail, Matrix.of_apply]

theorem so55_R_chiral_Qb (k : Fin 4) :
    SupergradedBracket.commutator so55R_chiral (so55Qb k) = so55Qb k := by
  unfold SupergradedBracket.commutator so55R_chiral so55Qb
  rw [block3_mul, block3_mul, block3_sub, block3_inj]
  refine ⟨by simp, ?_, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [eta0R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail, Matrix.of_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.vecHead, Matrix.vecTail, Matrix.of_apply]

private def skewBasis4 (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0

private lemma skewBasis4_skew {a b : Fin 4} (hab : a ≠ b) :
    skewBasis4 a b = -(skewBasis4 a b)ᵀ := by
  ext i j
  simp only [Matrix.neg_apply, Matrix.transpose_apply, skewBasis4, Matrix.of_apply]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp [hab, hab.symm]
  · by_cases h2 : i = b ∧ j = a
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hab, hab.symm]
    · have h1' : ¬(j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬(j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

/-- Six null-bivector generators in `g₊₂ ∩ so(5,5)` (`∧²(ℝ⁴)`). -/
def so55P (k : Fin 6) : GLThreeSector 4 2 4 ℝ :=
  match k with
  | 0 => block3 0 0 (skewBasis4 0 1) 0 0 0 0 0 0
  | 1 => block3 0 0 (skewBasis4 0 2) 0 0 0 0 0 0
  | 2 => block3 0 0 (skewBasis4 0 3) 0 0 0 0 0 0
  | 3 => block3 0 0 (skewBasis4 1 2) 0 0 0 0 0 0
  | 4 => block3 0 0 (skewBasis4 1 3) 0 0 0 0 0 0
  | 5 => block3 0 0 (skewBasis4 2 3) 0 0 0 0 0 0

theorem so55P_mem (k : Fin 6) : so55P k ∈ so55Submodule := by
  have hcase : ∀ {a b : Fin 4}, a ≠ b →
      block3 (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 (skewBasis4 a b) 0 0 0 0 0 0 ∈ so55Submodule := by
    intro a b hab
    rw [mem_so55Submodule_iff]
    simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
      blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
      neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
    exact skewBasis4_skew hab
  fin_cases k <;> dsimp [so55P] <;> exact hcase (Fin.ne_of_lt (by norm_num))

theorem so55P_mem_gradeP2 (k : Fin 6) : so55P k ∈ gradeP2Submodule 4 2 4 ℝ := by
  fin_cases k <;> dsimp [so55P] <;> rw [mem_gradeP2Submodule_iff] <;> simp

theorem so55_R_chiral_gradeP2 {P : GLThreeSector 4 2 4 ℝ}
    (hP : P ∈ gradeP2Submodule 4 2 4 ℝ) :
    SupergradedBracket.commutator so55R_chiral P = 0 := by
  have hPblk := mem_gradeP2Submodule_iff.mp hP
  unfold SupergradedBracket.commutator so55R_chiral
  conv_lhs =>
    arg 1; arg 2; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  conv_lhs =>
    arg 2; arg 1; rw [← block3_eta P, hPblk.1, hPblk.2.1, hPblk.2.2.1, hPblk.2.2.2.1,
      hPblk.2.2.2.2.1, hPblk.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.1, hPblk.2.2.2.2.2.2.2]
  simp [block3_mul]

theorem so55_R_chiral_P (k : Fin 6) :
    SupergradedBracket.commutator so55R_chiral (so55P k) = 0 :=
  so55_R_chiral_gradeP2 (so55P_mem_gradeP2 k)

theorem so55_P_mul_eq_zero (a b : Fin 6) : so55P a * so55P b = 0 := by
  have hPa := so55P_mem_gradeP2 a
  have hPb := so55P_mem_gradeP2 b
  change (threeSectorFrame 4 2 4 ℝ).gradeP2 (so55P a) = so55P a at hPa
  change (threeSectorFrame 4 2 4 ℝ).gradeP2 (so55P b) = so55P b at hPb
  rw [← hPa, ← hPb, SplitPeirceFrame.gradeP2_mul_eq_zero]

theorem so55_noncommutative :
    ∃ A B : GLThreeSector 4 2 4 ℝ,
      A ∈ so55Submodule ∧ B ∈ so55Submodule ∧ A * B ≠ B * A := by
  refine ⟨lorRot12_emb, lorRot23_emb, so55LorentzEmbed_mem _, so55LorentzEmbed_mem _, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl 1)) (Sum.inl 3)
  have hAB : (lorRot12_emb * lorRot23_emb) (Sum.inl 1) (Sum.inl 3) = 1 := by
    simp [lorRot12_emb, lorRot23_emb, so55LorentzEmbed, lorRot12, lorRot23, block3,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hBA : (lorRot23_emb * lorRot12_emb) (Sum.inl 1) (Sum.inl 3) = 0 := by
    simp [lorRot12_emb, lorRot23_emb, so55LorentzEmbed, lorRot12, lorRot23, block3,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-! ### Per-Grade `Module.finrank` Split `6 ⊕ 8 ⊕ 17 ⊕ 8 ⊕ 6 = 45` for `so(5,5)` -/

private abbrev Skew4Idx : Type := { p : Fin 4 × Fin 4 // p.1 < p.2 }

private def skew4OfFun (c : Skew4Idx → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if h1 : i < j then c ⟨(i, j), h1⟩
    else if h2 : j < i then -c ⟨(j, i), h2⟩
    else 0

private lemma skew4OfFun_skew (c : Skew4Idx → ℝ) :
    skew4OfFun c = -(skew4OfFun c)ᵀ := by
  ext i j
  simp only [skew4OfFun, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hji : ¬(j < i) := not_lt.mpr (le_of_lt hij)
    simp [hij, hji]
  · simp
  · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hij)
    simp [hij, hnot]

private lemma skew4OfFun_apply_lt (c : Skew4Idx → ℝ) (p : Skew4Idx) :
    skew4OfFun c p.1.1 p.1.2 = c p := by
  simp [skew4OfFun, p.2]

private lemma skew4OfFun_eq_self {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A = -Aᵀ) :
    skew4OfFun (fun p : Skew4Idx => A p.1.1 p.1.2) = A := by
  ext i j
  simp only [skew4OfFun, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij]
  · have hii : A i i = -A i i := by
      simpa [Matrix.neg_apply, Matrix.transpose_apply] using congrFun (congrFun hA i) i
    simp [show A i i = 0 by linarith]
  · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hij)
    have hij' : A i j = -A j i := by
      simpa [Matrix.neg_apply, Matrix.transpose_apply] using congrFun (congrFun hA i) j
    simp [hnot, hij, hij']

noncomputable def so55GradeP2Equiv :
    ↥(so55Submodule ⊓ gradeP2Submodule 4 2 4 ℝ) ≃ₗ[ℝ] (Skew4Idx → ℝ) where
  toFun M p := blkpm M.1 p.1.1 p.1.2
  invFun c := ⟨block3 0 0 (skew4OfFun c) 0 0 0 0 0 0,
    Submodule.mem_inf.mpr
      ⟨by
        rw [mem_so55Submodule_iff]
        simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
          blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
          neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
        exact skew4OfFun_skew c,
       by rw [mem_gradeP2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    exact ⟨rfl, rfl, skew4OfFun_eq_self hso.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
  right_inv c := by funext p; exact skew4OfFun_apply_lt c p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def so55GradeM2Equiv :
    ↥(so55Submodule ⊓ gradeM2Submodule 4 2 4 ℝ) ≃ₗ[ℝ] (Skew4Idx → ℝ) where
  toFun M p := blkmp M.1 p.1.1 p.1.2
  invFun c := ⟨block3 0 0 0 0 0 0 (skew4OfFun c) 0 0,
    Submodule.mem_inf.mpr
      ⟨by
        rw [mem_so55Submodule_iff]
        simp only [blkpp_block3, blkp0_block3, blkpm_block3, blk0p_block3, blk00_block3,
          blk0m_block3, blkmp_block3, blkm0_block3, blkmm_block3, Matrix.transpose_zero,
          neg_zero, Matrix.zero_apply, Matrix.zero_mul, true_and, and_true]
        exact skew4OfFun_skew c,
       by rw [mem_gradeM2Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM2Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2]
    rw [block3_inj]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, skew4OfFun_eq_self hso.2.2.2.2.2.1, rfl, rfl⟩
  right_inv c := by funext p; exact skew4OfFun_apply_lt c p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def so55GradeP1Equiv :
    ↥(so55Submodule ⊓ gradeP1Submodule 4 2 4 ℝ) ≃ₗ[ℝ] (Fin 2 × Fin 4 → ℝ) where
  toFun M ij := blk0m M.1 ij.1 ij.2
  invFun c :=
    let A0m : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => c (i, j)
    ⟨block3 0 (-(A0mᵀ * eta0R)) 0 0 0 A0m 0 0 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_so55Submodule_iff]; simp,
         by rw [mem_gradeP1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeP1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hso.2.2.2.2.2.2.1]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def so55GradeM1Equiv :
    ↥(so55Submodule ⊓ gradeM1Submodule 4 2 4 ℝ) ≃ₗ[ℝ] (Fin 2 × Fin 4 → ℝ) where
  toFun M ij := blk0p M.1 ij.1 ij.2
  invFun c :=
    let A0p : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => c (i, j)
    ⟨block3 0 0 0 A0p 0 0 0 (-(A0pᵀ * eta0R)) 0,
      Submodule.mem_inf.mpr
        ⟨by rw [mem_so55Submodule_iff]; simp,
         by rw [mem_gradeM1Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_gradeM1Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2,
      hso.2.2.2.2.2.2.2]
    rfl
  right_inv c := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pauli3R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem pauli3R_eta0R_ne : pauli3R * eta0R ≠ eta0R * pauli3R := by
  intro hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp [pauli3R, eta0R, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

noncomputable def so55Grade0Equiv :
    ↥(so55Submodule ⊓ grade0Submodule 4 2 4 ℝ) ≃ₗ[ℝ]
      ((Fin 4 × Fin 4) ⊕ Unit → ℝ) where
  toFun M k := match k with
    | Sum.inl ij => blkpp M.1 ij.1 ij.2
    | Sum.inr () => blk00 M.1 0 0
  invFun c :=
    let App : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => c (Sum.inl (i, j))
    let A00 : Matrix (Fin 2) (Fin 2) ℝ := c (Sum.inr ()) • pauli3R
    ⟨block3 App 0 0 0 A00 0 0 0 (-Appᵀ),
      Submodule.mem_inf.mpr
        ⟨by rw [mem_so55Submodule_iff]; simp [A00, pauli3R],
         by rw [mem_grade0Submodule_iff]; simp⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp (Submodule.mem_inf.mp M.2).1
    have hg := mem_grade0Submodule_iff.mp (Submodule.mem_inf.mp M.2).2
    conv_rhs => rw [← block3_eta M.1]
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, hso.1]
    rw [block3_inj]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli3R, hso.2.1, hso.2.2.1, hso.2.2.2.1]
  right_inv c := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩
    · rfl
    · simp [pauli3R]
  map_add' X Y := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩ <;> rfl
  map_smul' r X := by
    funext k
    rcases k with ⟨i, j⟩ | ⟨⟩ <;> rfl

noncomputable def so55TotalEquiv :
    ↥so55Submodule ≃ₗ[ℝ]
      (Skew4Idx ⊕ (Fin 2 × Fin 4) ⊕ ((Fin 4 × Fin 4) ⊕ Unit) ⊕ (Fin 2 × Fin 4) ⊕ Skew4Idx → ℝ) where
  toFun M k := match k with
    | Sum.inl p => blkmp M.1 p.1.1 p.1.2
    | Sum.inr (Sum.inl ij) => blk0p M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ij))) => blkpp M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr ()))) => blk00 M.1 0 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ij))) => blk0m M.1 ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => blkpm M.1 p.1.1 p.1.2
  invFun c :=
    let App : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j)))))
    let A00 : Matrix (Fin 2) (Fin 2) ℝ :=
      c (Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))) • pauli3R
    let A0p : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inl (i, j)))
    let A0m : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of fun i j => c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    let Apm := skew4OfFun fun p => c (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
    let Amp := skew4OfFun fun p => c (Sum.inl p)
    ⟨block3 App (-(A0mᵀ * eta0R)) Apm A0p A00 A0m Amp (-(A0pᵀ * eta0R)) (-Appᵀ),
      by
        rw [mem_so55Submodule_iff]
        refine ⟨by simp, by simp [A00, pauli3R], by simp [A00, pauli3R],
          by simp [A00, pauli3R], ?_, ?_, by simp, by simp⟩
        · simpa using skew4OfFun_skew fun p => c (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
        · simpa using skew4OfFun_skew fun p => c (Sum.inl p)⟩
  left_inv M := by
    apply Subtype.ext
    have hso := (mem_so55Submodule_iff M.1).mp M.2
    conv_rhs => rw [← block3_eta M.1]
    rw [hso.1, hso.2.2.2.2.2.2.1, hso.2.2.2.2.2.2.2]
    have h00 : (blk00 M.1 0 0) • pauli3R = blk00 M.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli3R, hso.2.1, hso.2.2.1, hso.2.2.2.1]
    rw [block3_inj]
    exact ⟨rfl, rfl, skew4OfFun_eq_self hso.2.2.2.2.1, rfl, h00, rfl,
      skew4OfFun_eq_self hso.2.2.2.2.2.1, rfl, rfl⟩
  right_inv c := by
    funext k
    rcases k with p | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | p)))
    · dsimp only; rw [blkmp_block3]; exact skew4OfFun_apply_lt _ p
    · rfl
    · rfl
    · simp [pauli3R]
    · rfl
    · dsimp only; rw [blkpm_block3]; exact skew4OfFun_apply_lt _ p
  map_add' X Y := by
    funext k
    rcases k with p | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | p))) <;> rfl
  map_smul' r X := by
    funext k
    rcases k with p | (⟨i, j⟩ | ((⟨i, j⟩ | ⟨⟩) | (⟨i, j⟩ | p))) <;> rfl

theorem finrank_so55_gradeM2 :
    Module.finrank ℝ ↥(so55Submodule ⊓ gradeM2Submodule 4 2 4 ℝ) = 6 := by
  rw [finrank_of_equiv_fintype so55GradeM2Equiv]; decide

theorem finrank_so55_gradeM1 :
    Module.finrank ℝ ↥(so55Submodule ⊓ gradeM1Submodule 4 2 4 ℝ) = 8 := by
  rw [finrank_of_equiv_fintype so55GradeM1Equiv]; decide

theorem finrank_so55_grade0 :
    Module.finrank ℝ ↥(so55Submodule ⊓ grade0Submodule 4 2 4 ℝ) = 17 := by
  rw [finrank_of_equiv_fintype so55Grade0Equiv]; decide

theorem finrank_so55_gradeP1 :
    Module.finrank ℝ ↥(so55Submodule ⊓ gradeP1Submodule 4 2 4 ℝ) = 8 := by
  rw [finrank_of_equiv_fintype so55GradeP1Equiv]; decide

theorem finrank_so55_gradeP2 :
    Module.finrank ℝ ↥(so55Submodule ⊓ gradeP2Submodule 4 2 4 ℝ) = 6 := by
  rw [finrank_of_equiv_fintype so55GradeP2Equiv]; decide

theorem finrank_so55 : Module.finrank ℝ so55Submodule = 45 := by
  rw [finrank_of_equiv_fintype so55TotalEquiv]; decide

noncomputable def so55GradeM2Basis := basisOfEquiv so55GradeM2Equiv
noncomputable def so55GradeM1Basis := basisOfEquiv so55GradeM1Equiv
noncomputable def so55Grade0Basis := basisOfEquiv so55Grade0Equiv
noncomputable def so55GradeP1Basis := basisOfEquiv so55GradeP1Equiv
noncomputable def so55GradeP2Basis := basisOfEquiv so55GradeP2Equiv
noncomputable def so55TotalBasis := basisOfEquiv so55TotalEquiv

theorem so55GradeM2_linearIndependent : LinearIndependent ℝ so55GradeM2Basis :=
  so55GradeM2Basis.linearIndependent
theorem so55GradeM2_span_eq_top : Submodule.span ℝ (Set.range so55GradeM2Basis) = ⊤ :=
  so55GradeM2Basis.span_eq
theorem so55GradeM1_linearIndependent : LinearIndependent ℝ so55GradeM1Basis :=
  so55GradeM1Basis.linearIndependent
theorem so55GradeM1_span_eq_top : Submodule.span ℝ (Set.range so55GradeM1Basis) = ⊤ :=
  so55GradeM1Basis.span_eq
theorem so55Grade0_linearIndependent : LinearIndependent ℝ so55Grade0Basis :=
  so55Grade0Basis.linearIndependent
theorem so55Grade0_span_eq_top : Submodule.span ℝ (Set.range so55Grade0Basis) = ⊤ :=
  so55Grade0Basis.span_eq
theorem so55GradeP1_linearIndependent : LinearIndependent ℝ so55GradeP1Basis :=
  so55GradeP1Basis.linearIndependent
theorem so55GradeP1_span_eq_top : Submodule.span ℝ (Set.range so55GradeP1Basis) = ⊤ :=
  so55GradeP1Basis.span_eq
theorem so55GradeP2_linearIndependent : LinearIndependent ℝ so55GradeP2Basis :=
  so55GradeP2Basis.linearIndependent
theorem so55GradeP2_span_eq_top : Submodule.span ℝ (Set.range so55GradeP2Basis) = ⊤ :=
  so55GradeP2Basis.span_eq
theorem so55Total_linearIndependent : LinearIndependent ℝ so55TotalBasis :=
  so55TotalBasis.linearIndependent
theorem so55Total_span_eq_top : Submodule.span ℝ (Set.range so55TotalBasis) = ⊤ :=
  so55TotalBasis.span_eq

end Family5_So55

end InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies

