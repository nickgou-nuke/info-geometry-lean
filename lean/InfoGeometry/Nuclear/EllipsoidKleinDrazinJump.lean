/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace InfoGeometry.Nuclear.EllipsoidKleinDrazinJump

/-!
## 1. Drazin Inverse, Uniqueness, and Exact Drazin Index in an Arbitrary Monoid
-/

/-- `IsDrazinAt X Xd k` states that `Xd` satisfies Drazin's axioms for `X` at degree `k`:
    1. `X * Xd = Xd * X` (commutativity)
    2. `Xd * X * Xd = Xd` (outer reflexivity)
    3. `X ^ (k + 1) * Xd = X ^ k` (power absorption at degree `k`). -/
structure IsDrazinAt {R : Type*} [Monoid R] (X Xd : R) (k : ℕ) : Prop where
  comm : X * Xd = Xd * X
  outer : Xd * X * Xd = Xd
  absorb : X ^ (k + 1) * Xd = X ^ k

/-- `X` admits a Drazin inverse at degree `k` (`ind(X) ≤ k`). -/
def HasDrazinBound {R : Type*} [Monoid R] (X : R) (k : ℕ) : Prop :=
  ∃ Xd : R, IsDrazinAt X Xd k

/-- `k` is the exact (minimal) Drazin index of `X` (`ind(X) = k`). -/
def HasExactDrazinIndex {R : Type*} [Monoid R] (X : R) (k : ℕ) : Prop :=
  HasDrazinBound X k ∧ ∀ m < k, ¬ HasDrazinBound X m

theorem IsDrazinAt.succ {R : Type*} [Monoid R] {X Xd : R} {k : ℕ}
    (h : IsDrazinAt X Xd k) : IsDrazinAt X Xd (k + 1) where
  comm := h.comm
  outer := h.outer
  absorb := by
    calc X ^ (k + 2) * Xd
      _ = (X ^ (k + 1) * X) * Xd := by rw [pow_succ X (k + 1)]
      _ = X ^ (k + 1) * (X * Xd) := mul_assoc (X ^ (k + 1)) X Xd
      _ = X ^ (k + 1) * (Xd * X) := by rw [h.comm]
      _ = (X ^ (k + 1) * Xd) * X := (mul_assoc (X ^ (k + 1)) Xd X).symm
      _ = X ^ k * X := by rw [h.absorb]
      _ = X ^ (k + 1) := (pow_succ X k).symm

theorem IsDrazinAt.add_right {R : Type*} [Monoid R] {X Xd : R} {k : ℕ}
    (h : IsDrazinAt X Xd k) : ∀ d : ℕ, IsDrazinAt X Xd (k + d)
  | 0 => h
  | d + 1 => (h.add_right d).succ

section DrazinUniqueness

private lemma pow_succ_left {R : Type*} [Monoid R] (a : R) :
    ∀ n : ℕ, a ^ (n + 1) = a * a ^ n
  | 0 => by rw [Nat.zero_add, pow_one, pow_zero, mul_one]
  | n + 1 =>
    calc a ^ (n + 1 + 1)
      _ = a ^ (n + 1) * a := pow_succ a (n + 1)
      _ = (a * a ^ n) * a := by rw [pow_succ_left a n]
      _ = a * (a ^ n * a) := mul_assoc a (a ^ n) a
      _ = a * a ^ (n + 1) := by rw [← pow_succ a n]

private lemma comm_pow_left {R : Type*} [Monoid R] {a b : R} (h : a * b = b * a) :
    ∀ n : ℕ, a ^ n * b = b * a ^ n
  | 0 => by rw [pow_zero, one_mul, mul_one]
  | n + 1 =>
    calc a ^ (n + 1) * b
      _ = (a ^ n * a) * b := by rw [pow_succ a n]
      _ = a ^ n * (a * b) := mul_assoc (a ^ n) a b
      _ = a ^ n * (b * a) := by rw [h]
      _ = (a ^ n * b) * a := (mul_assoc (a ^ n) b a).symm
      _ = (b * a ^ n) * a := by rw [comm_pow_left h n]
      _ = b * (a ^ n * a) := mul_assoc b (a ^ n) a
      _ = b * a ^ (n + 1) := by rw [← pow_succ a n]

private lemma IsDrazinAt.eq_pow_mul_pow {R : Type*} [Monoid R] {X Y : R} {k : ℕ}
    (h : IsDrazinAt X Y k) : ∀ n : ℕ, Y = X ^ n * Y ^ (n + 1)
  | 0 => by rw [pow_zero, Nat.zero_add, pow_one, one_mul]
  | n + 1 => by
    symm
    calc X ^ (n + 1) * Y ^ (n + 2)
      _ = (X ^ n * X) * (Y * Y ^ (n + 1)) := by rw [pow_succ X n, pow_succ_left Y (n + 1)]
      _ = (X ^ n * X) * (Y * (Y * Y ^ n)) := by rw [pow_succ_left Y n]
      _ = X ^ n * (X * (Y * (Y * Y ^ n))) := mul_assoc (X ^ n) X (Y * (Y * Y ^ n))
      _ = X ^ n * ((X * Y) * (Y * Y ^ n)) := by rw [← mul_assoc X Y (Y * Y ^ n)]
      _ = X ^ n * (((X * Y) * Y) * Y ^ n) := by rw [← mul_assoc (X * Y) Y (Y ^ n)]
      _ = X ^ n * (((Y * X) * Y) * Y ^ n) := by rw [h.comm]
      _ = X ^ n * (Y * Y ^ n) := by rw [h.outer]
      _ = X ^ n * Y ^ (n + 1) := by rw [← pow_succ_left Y n]
      _ = Y := (h.eq_pow_mul_pow n).symm

private lemma IsDrazinAt.eq_pow_mul_pow_right {R : Type*} [Monoid R] {X Z : R} {k : ℕ}
    (h : IsDrazinAt X Z k) : ∀ n : ℕ, Z = Z ^ (n + 1) * X ^ n
  | 0 => by rw [Nat.zero_add, pow_one, pow_zero, mul_one]
  | n + 1 => by
    symm
    calc Z ^ (n + 2) * X ^ (n + 1)
      _ = (Z ^ (n + 1) * Z) * (X * X ^ n) := by rw [pow_succ Z (n + 1), pow_succ_left X n]
      _ = ((Z ^ n * Z) * Z) * (X * X ^ n) := by rw [pow_succ Z n]
      _ = (Z ^ n * (Z * Z)) * (X * X ^ n) := by rw [mul_assoc (Z ^ n) Z Z]
      _ = Z ^ n * ((Z * Z) * (X * X ^ n)) := mul_assoc (Z ^ n) (Z * Z) (X * X ^ n)
      _ = Z ^ n * (((Z * Z) * X) * X ^ n) := by rw [← mul_assoc (Z * Z) X (X ^ n)]
      _ = Z ^ n * ((Z * (Z * X)) * X ^ n) := by rw [mul_assoc Z Z X]
      _ = Z ^ n * ((Z * (X * Z)) * X ^ n) := by rw [← h.comm]
      _ = Z ^ n * (((Z * X) * Z) * X ^ n) := by rw [← mul_assoc Z X Z]
      _ = Z ^ n * (Z * X ^ n) := by rw [h.outer]
      _ = (Z ^ n * Z) * X ^ n := (mul_assoc (Z ^ n) Z (X ^ n)).symm
      _ = Z ^ (n + 1) * X ^ n := by rw [← pow_succ Z n]
      _ = Z := (h.eq_pow_mul_pow_right n).symm

private lemma IsDrazinAt.absorb_iter_right {R : Type*} [Monoid R] {X Y : R} {m : ℕ}
    (hY : IsDrazinAt X Y m) : ∀ r : ℕ, (X ^ r * X ^ m) * Y ^ r = X ^ m
  | 0 => by rw [pow_zero, one_mul, pow_zero, mul_one]
  | r + 1 =>
    calc (X ^ (r + 1) * X ^ m) * Y ^ (r + 1)
      _ = ((X ^ r * X) * X ^ m) * (Y * Y ^ r) := by rw [pow_succ X r, pow_succ_left Y r]
      _ = (X ^ r * (X * X ^ m)) * (Y * Y ^ r) := by rw [mul_assoc (X ^ r) X (X ^ m)]
      _ = (X ^ r * X ^ (m + 1)) * (Y * Y ^ r) := by rw [← pow_succ_left X m]
      _ = X ^ r * (X ^ (m + 1) * (Y * Y ^ r)) := mul_assoc (X ^ r) (X ^ (m + 1)) (Y * Y ^ r)
      _ = X ^ r * ((X ^ (m + 1) * Y) * Y ^ r) := by rw [← mul_assoc (X ^ (m + 1)) Y (Y ^ r)]
      _ = X ^ r * (X ^ m * Y ^ r) := by rw [hY.absorb]
      _ = (X ^ r * X ^ m) * Y ^ r := (mul_assoc (X ^ r) (X ^ m) (Y ^ r)).symm
      _ = X ^ m := hY.absorb_iter_right r

private lemma IsDrazinAt.absorb_iter_left {R : Type*} [Monoid R] {X Z : R} {m : ℕ}
    (hZ : IsDrazinAt X Z m) : ∀ r : ℕ, Z ^ r * (X ^ m * X ^ r) = X ^ m
  | 0 => by rw [pow_zero, one_mul, pow_zero, mul_one]
  | r + 1 =>
    calc Z ^ (r + 1) * (X ^ m * X ^ (r + 1))
      _ = (Z ^ r * Z) * (X ^ m * (X * X ^ r)) := by rw [pow_succ Z r, pow_succ_left X r]
      _ = (Z ^ r * Z) * ((X ^ m * X) * X ^ r) := by rw [← mul_assoc (X ^ m) X (X ^ r)]
      _ = (Z ^ r * Z) * (X ^ (m + 1) * X ^ r) := by rw [← pow_succ X m]
      _ = Z ^ r * (Z * (X ^ (m + 1) * X ^ r)) := mul_assoc (Z ^ r) Z (X ^ (m + 1) * X ^ r)
      _ = Z ^ r * ((Z * X ^ (m + 1)) * X ^ r) := by rw [← mul_assoc Z (X ^ (m + 1)) (X ^ r)]
      _ = Z ^ r * ((X ^ (m + 1) * Z) * X ^ r) := by rw [← comm_pow_left hZ.comm (m + 1)]
      _ = Z ^ r * (X ^ m * X ^ r) := by rw [hZ.absorb]
      _ = X ^ m := hZ.absorb_iter_left r

/-- **Drazin's Uniqueness Theorem (1958):** The Drazin inverse is unique independent of index. -/
theorem IsDrazinAt.unique {R : Type*} [Monoid R] {X Y Z : R} {j k : ℕ}
    (hY : IsDrazinAt X Y j) (hZ : IsDrazinAt X Z k) : Y = Z := by
  let m := j + k
  have hYm : IsDrazinAt X Y m := hY.add_right k
  have hZm : IsDrazinAt X Z m := by
    simpa only [m, Nat.add_comm] using hZ.add_right j
  have hpow : X ^ m * X ^ (m + 1) = X ^ (m + 1) * X ^ m := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  calc Y
    _ = X ^ m * Y ^ (m + 1) := hYm.eq_pow_mul_pow m
    _ = (Z ^ (m + 1) * (X ^ m * X ^ (m + 1))) * Y ^ (m + 1) :=
        congrArg (· * Y ^ (m + 1)) (hZm.absorb_iter_left (m + 1)).symm
    _ = (Z ^ (m + 1) * (X ^ (m + 1) * X ^ m)) * Y ^ (m + 1) :=
        congrArg (fun t => (Z ^ (m + 1) * t) * Y ^ (m + 1)) hpow
    _ = Z ^ (m + 1) * ((X ^ (m + 1) * X ^ m) * Y ^ (m + 1)) :=
        mul_assoc (Z ^ (m + 1)) (X ^ (m + 1) * X ^ m) (Y ^ (m + 1))
    _ = Z ^ (m + 1) * X ^ m :=
        congrArg (Z ^ (m + 1) * ·) (hYm.absorb_iter_right (m + 1))
    _ = Z := (hZm.eq_pow_mul_pow_right m).symm

end DrazinUniqueness

/-!
## 2. Plücker Null Cone (`p₀₁ = 0`), `2 × 2` Cayley–Hamilton, and the Index `1 → 2` Jump
-/

structure PluckerCoords (K : Type*) where
  p01 : K
  p02 : K
  p03 : K
  p12 : K
  p13 : K
  p23 : K
  deriving DecidableEq, Repr

def kleinQuadric {K : Type*} [CommRing K] (p : PluckerCoords K) : Prop :=
  p.p01 * p.p23 - p.p02 * p.p13 + p.p03 * p.p12 = 0

/-- Graph Plücker lift on the infinity-twistor affine chart `p₂₃ = 1`. -/
def graphPlucker {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) : PluckerCoords K where
  p01 := X.det
  p02 := -X 0 1
  p03 := X 0 0
  p12 := -X 1 1
  p13 := X 1 0
  p23 := 1

@[simp] lemma graphPlucker_p01 {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    (graphPlucker X).p01 = X.det := rfl

lemma graphPlucker_p03_sub_p12 {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    (graphPlucker X).p03 - (graphPlucker X).p12 = X.trace := by
  simp only [graphPlucker, Matrix.trace_fin_two, sub_neg_eq_add]

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨n + 2, h⟩ => omega

/-- `2 × 2` Cayley–Hamilton identity: `X² - Tr(X) X + det(X) I₂ = 0`. -/
theorem cayley_hamilton_fin_two {K : Type*} [CommRing K] (X : Matrix (Fin 2) (Fin 2) K) :
    X ^ 2 - X.trace • X + X.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two] <;>
    ring

/-- On the Plücker null cone `p₀₁ = det X = 0`, Cayley–Hamilton collapses to `X² = Tr(X) • X`. -/
theorem sq_eq_trace_smul_of_det_eq_zero {K : Type*} [CommRing K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) :
    X ^ 2 = X.trace • X := by
  have hch := cayley_hamilton_fin_two X
  rw [hdet, zero_smul, add_zero, sub_eq_zero] at hch
  exact hch

/-! ### 2A. Off the Null Cone (`p₀₁ = det X ≠ 0`): Exact Drazin Index `0` -/

noncomputable def offConeInverse {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.det)⁻¹ • (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X)

theorem not_hasDrazinBound_zero_of_det_eq_zero {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) :
    ¬ HasDrazinBound X 0 := by
  rintro ⟨Xd, hd⟩
  have habs : X * Xd = 1 := by
    simpa only [Nat.zero_add, pow_one, pow_zero] using hd.absorb
  have h1 : (X * Xd).det = (1 : Matrix (Fin 2) (Fin 2) K).det := congrArg Matrix.det habs
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem hasExactDrazinIndex_zero_iff_det_ne_zero {K : Type*} [Field K]
    (X : Matrix (Fin 2) (Fin 2) K) :
    HasExactDrazinIndex X 0 ↔ X.det ≠ 0 := by
  constructor
  · rintro ⟨h0, _⟩ hdet
    exact not_hasDrazinBound_zero_of_det_eq_zero hdet h0
  · intro hdet
    have hmul_r : X * (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X) =
        X.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
              Matrix.det_fin_two] <;>
        ring
    have hmul_l : (X.trace • (1 : Matrix (Fin 2) (Fin 2) K) - X) * X =
        X.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
              Matrix.det_fin_two] <;>
        ring
    have hr : X * offConeInverse X = 1 := by
      unfold offConeInverse
      rw [mul_smul_comm, hmul_r, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hl : offConeInverse X * X = 1 := by
      unfold offConeInverse
      rw [smul_mul_assoc, hmul_l, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    refine ⟨⟨offConeInverse X, ?_⟩, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    exact
      { comm := hr.trans hl.symm
        outer := by rw [hl, one_mul]
        absorb := by simpa only [Nat.zero_add, pow_one, pow_zero] using hr }

/-! ### 2B. Smooth Plücker Null Shells (`p₀₁ = 0`, `Tr X ≠ 0`): Exact Drazin Index `1` -/

/-- Group / Drazin inverse `X^D = (Tr X)⁻² X` on smooth null-cone shells. -/
noncomputable def smoothShellDrazin {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.trace ^ 2)⁻¹ • X

/-- Rank-1 Drazin spectral projector `P_X = X X^D = (Tr X)⁻¹ X` (`ellipsoidNullShellProj`). -/
noncomputable def smoothShellProj {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  (X.trace)⁻¹ • X

private lemma scalar_drazin_outer {K : Type*} [Field K] {τ : K} (hτ : τ ≠ 0) :
    (((τ ^ 2)⁻¹ * τ) * (τ ^ 2)⁻¹) * τ = (τ ^ 2)⁻¹ := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  calc (((τ ^ 2)⁻¹ * τ) * (τ ^ 2)⁻¹) * τ
    _ = (τ ^ 2)⁻¹ * ((τ ^ 2)⁻¹ * (τ * τ)) := by ring
    _ = (τ ^ 2)⁻¹ * ((τ ^ 2)⁻¹ * τ ^ 2) := by rw [← sq]
    _ = (τ ^ 2)⁻¹ * 1 := by rw [inv_mul_cancel₀ hτ2]
    _ = (τ ^ 2)⁻¹ := by rw [mul_one]

private lemma scalar_drazin_proj {K : Type*} [Field K] {τ : K} (hτ : τ ≠ 0) :
    (τ ^ 2)⁻¹ * τ = τ⁻¹ := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  calc (τ ^ 2)⁻¹ * τ
    _ = (τ ^ 2)⁻¹ * (τ * 1) := by rw [mul_one]
    _ = (τ ^ 2)⁻¹ * (τ * (τ * τ⁻¹)) := by rw [mul_inv_cancel₀ hτ]
    _ = ((τ ^ 2)⁻¹ * (τ * τ)) * τ⁻¹ := by ring
    _ = ((τ ^ 2)⁻¹ * τ ^ 2) * τ⁻¹ := by rw [← sq]
    _ = 1 * τ⁻¹ := by rw [inv_mul_cancel₀ hτ2]
    _ = τ⁻¹ := by rw [one_mul]

private lemma scalar_neck_eq_iff {R a b c : ℝ} :
    R ^ 2 + a ^ 2 - b ^ 2 - c ^ 2 = 0 ↔ b ^ 2 + c ^ 2 - a ^ 2 = R ^ 2 := by
  constructor <;> intro h <;> linarith

theorem isDrazinAt_smoothShell {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace ≠ 0) :
    IsDrazinAt X (smoothShellDrazin X) 1 := by
  have hXX : X * X = X.trace • X := by
    rw [← sq]
    exact sq_eq_trace_smul_of_det_eq_zero hdet
  have hτ2 : X.trace ^ 2 ≠ 0 := pow_ne_zero 2 htr
  refine { comm := ?_, outer := ?_, absorb := ?_ }
  · unfold smoothShellDrazin
    rw [mul_smul_comm, smul_mul_assoc]
  · unfold smoothShellDrazin
    rw [smul_mul_assoc, hXX, smul_smul, smul_mul_assoc, mul_smul_comm, hXX, smul_smul, smul_smul]
    rw [scalar_drazin_outer htr]
  · unfold smoothShellDrazin
    rw [pow_one, sq, mul_smul_comm, hXX, smul_mul_assoc, hXX, smul_smul, smul_smul]
    have hscalar : ((X.trace ^ 2)⁻¹ * X.trace) * X.trace = 1 := by
      rw [mul_assoc, ← sq, inv_mul_cancel₀ hτ2]
    rw [hscalar, one_smul]

/-- **Smooth Null-Shell Theorem:** Every `2 × 2` matrix on `p₀₁ = 0` with `Tr X ≠ 0`
    has **exact Drazin index `1`**. -/
theorem hasExactDrazinIndex_one_of_smoothNullShell {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace ≠ 0) :
    HasExactDrazinIndex X 1 := by
  refine ⟨⟨smoothShellDrazin X, isDrazinAt_smoothShell hdet htr⟩, ?_⟩
  intro m hm
  have hm0 : m = 0 := Nat.lt_one_iff.mp hm
  rw [hm0]
  exact not_hasDrazinBound_zero_of_det_eq_zero hdet

theorem smoothShellProj_eq_mul_drazin {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace ≠ 0) :
    X * smoothShellDrazin X = smoothShellProj X := by
  have hXX : X * X = X.trace • X := by
    rw [← sq]
    exact sq_eq_trace_smul_of_det_eq_zero hdet
  unfold smoothShellDrazin smoothShellProj
  rw [mul_smul_comm, hXX, smul_smul, scalar_drazin_proj htr]

theorem smoothShellProj_idem {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace ≠ 0) :
    smoothShellProj X * smoothShellProj X = smoothShellProj X := by
  have hXX : X * X = X.trace • X := by
    rw [← sq]
    exact sq_eq_trace_smul_of_det_eq_zero hdet
  unfold smoothShellProj
  rw [smul_mul_assoc, mul_smul_comm, hXX, smul_smul, smul_smul]
  have hscalar : ((X.trace)⁻¹ * (X.trace)⁻¹) * X.trace = (X.trace)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ htr, mul_one]
  rw [hscalar]

theorem trace_smoothShellProj {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (htr : X.trace ≠ 0) :
    (smoothShellProj X).trace = 1 := by
  simp only [smoothShellProj, Matrix.trace_fin_two, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add, ← Matrix.trace_fin_two, inv_mul_cancel₀ htr]

theorem det_smoothShellProj {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) :
    (smoothShellProj X).det = 0 := by
  have hfactor : (smoothShellProj X).det = ((X.trace)⁻¹ ^ 2) * X.det := by
    simp only [smoothShellProj, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfactor, hdet, mul_zero]

/-- The isolated zero matrix (cone apex `X = 0`) also has exact Drazin index `1` (`0² * 0 = 0¹`),
    with unique Drazin inverse `0` and trace-`0` projector. -/
theorem hasExactDrazinIndex_one_zero {K : Type*} [Field K] :
    HasExactDrazinIndex (0 : Matrix (Fin 2) (Fin 2) K) 1 := by
  have h0 : IsDrazinAt (0 : Matrix (Fin 2) (Fin 2) K) 0 1 :=
    { comm := rfl
      outer := by rw [zero_mul, zero_mul]
      absorb := by rw [mul_zero, pow_one] }
  have hdet0 : (0 : Matrix (Fin 2) (Fin 2) K).det = 0 := by
    simp
  refine ⟨⟨0, h0⟩, ?_⟩
  intro m hm
  have hm0 : m = 0 := Nat.lt_one_iff.mp hm
  rw [hm0]
  exact not_hasDrazinBound_zero_of_det_eq_zero hdet0

/-! ### 2C. Split Scission Cone (`p₀₁ = 0`, `Tr X = 0`, `X ≠ 0`): Jump to Index `2` & Jordan `J₂` -/

/-- Canonical `2 × 2` nilpotent Jordan block `J₂` of index `2`. -/
def jordanNilpotent2 (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

/-- On the split scission cone (`det X = 0`, `Tr X = 0`), `X` is nilpotent (`X² = 0`). -/
theorem sq_eq_zero_of_scissionCone {K : Type*} [CommRing K]
    {X : Matrix (Fin 2) (Fin 2) K} (hdet : X.det = 0) (htr : X.trace = 0) :
    X ^ 2 = 0 := by
  rw [sq_eq_trace_smul_of_det_eq_zero hdet, htr, zero_smul]

theorem isDrazinAt_two_zero_of_sq_eq_zero {R : Type*} [Semiring R]
    {X : R} (hsq : X ^ 2 = 0) :
    IsDrazinAt X 0 2 where
  comm := by rw [mul_zero, zero_mul]
  outer := by rw [zero_mul, zero_mul]
  absorb := by rw [mul_zero, hsq]

theorem not_hasDrazinBound_zero_of_sq_eq_zero {R : Type*} [Semiring R]
    {X : R} (hsq : X ^ 2 = 0) (hne : X ≠ 0) :
    ¬ HasDrazinBound X 0 := by
  rintro ⟨Xd, hd⟩
  have habs : X * Xd = 1 := by
    simpa only [Nat.zero_add, pow_one, pow_zero] using hd.absorb
  have hX0 : X = 0 := by
    calc X
      _ = X * 1 := (mul_one X).symm
      _ = X * (X * Xd) := by rw [habs]
      _ = (X * X) * Xd := (mul_assoc X X Xd).symm
      _ = X ^ 2 * Xd := by rw [← sq]
      _ = 0 * Xd := by rw [hsq]
      _ = 0 := zero_mul Xd
  exact hne hX0

theorem not_hasDrazinBound_one_of_sq_eq_zero {R : Type*} [Semiring R]
    {X : R} (hsq : X ^ 2 = 0) (hne : X ≠ 0) :
    ¬ HasDrazinBound X 1 := by
  rintro ⟨Xd, hd⟩
  have habs : X ^ 2 * Xd = X := by
    simpa only [pow_one] using hd.absorb
  rw [hsq, zero_mul] at habs
  exact hne habs.symm

/-- **Split Scission Cone Index-2 Jump:** Every non-zero `2 × 2` matrix on `p₀₁ = 0` with
    `Tr X = 0` jumps strictly to **exact Drazin index `2`**, with unique Drazin inverse `0`. -/
theorem hasExactDrazinIndex_two_of_splitScissionCone {K : Type*} [CommRing K]
    {X : Matrix (Fin 2) (Fin 2) K}
    (hdet : X.det = 0) (htr : X.trace = 0) (hne : X ≠ 0) :
    HasExactDrazinIndex X 2 := by
  have hsq : X ^ 2 = 0 := sq_eq_zero_of_scissionCone hdet htr
  refine ⟨⟨0, isDrazinAt_two_zero_of_sq_eq_zero hsq⟩, ?_⟩
  intro m hm
  match m with
  | 0 => exact not_hasDrazinBound_zero_of_sq_eq_zero hsq hne
  | 1 => exact not_hasDrazinBound_one_of_sq_eq_zero hsq hne
  | n + 2 => omega

theorem unique_drazin_eq_zero_of_splitScissionCone {K : Type*} [CommRing K]
    {X Xd : Matrix (Fin 2) (Fin 2) K} {k : ℕ}
    (hdet : X.det = 0) (htr : X.trace = 0) (hd : IsDrazinAt X Xd k) :
    Xd = 0 :=
  hd.unique (isDrazinAt_two_zero_of_sq_eq_zero (sq_eq_zero_of_scissionCone hdet htr))

/-- **Jordan Block Conjugacy:** Every matrix on the split scission cone (`det X = 0`, `Tr X = 0`,
    `X ≠ 0`) is conjugate in `GL₂(K)` to the nilpotent Jordan block `J₂ = !![0, 1; 0, 0]`. -/
theorem similar_to_jordanNilpotent2_of_splitScissionCone {K : Type*} [Field K]
    {X : Matrix (Fin 2) (Fin 2) K}
    (hdet : X.det = 0) (htr : X.trace = 0) (hne : X ≠ 0) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) * X * (↑P : Matrix (Fin 2) (Fin 2) K) =
        jordanNilpotent2 K := by
  have htr0 : X 0 0 + X 1 1 = 0 := by rwa [Matrix.trace_fin_two] at htr
  have hd : X 1 1 = -X 0 0 := by linear_combination htr0
  have hdet0 : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet
  have habc : X 0 0 ^ 2 + X 0 1 * X 1 0 = 0 := by
    rw [hd] at hdet0
    linear_combination -hdet0
  by_cases hb : X 0 1 = 0
  · have ha2 : X 0 0 * X 0 0 = 0 := by
      rw [hb, zero_mul, add_zero, sq] at habc
      exact habc
    have ha0 : X 0 0 = 0 := mul_self_eq_zero.mp ha2
    have hd0 : X 1 1 = 0 := by rw [hd, ha0, neg_zero]
    have hc : X 1 0 ≠ 0 := by
      intro hc0
      apply hne
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [ha0, hb, hc0, hd0]
    let Pval : Matrix (Fin 2) (Fin 2) K := !![0, 1; X 1 0, 0]
    let Pinv : Matrix (Fin 2) (Fin 2) K := !![0, (X 1 0)⁻¹; 1, 0]
    have hval_inv : Pval * Pinv = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hc]
    have hinv_val : Pinv * Pval = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hc]
    have hXP : X * Pval = Pval * jordanNilpotent2 K := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two, ha0, hb, hd0]
    refine ⟨⟨Pval, Pinv, hval_inv, hinv_val⟩, ?_⟩
    change Pinv * X * Pval = jordanNilpotent2 K
    calc Pinv * X * Pval
      _ = Pinv * (X * Pval) := mul_assoc Pinv X Pval
      _ = Pinv * (Pval * jordanNilpotent2 K) := by rw [hXP]
      _ = (Pinv * Pval) * jordanNilpotent2 K := (mul_assoc Pinv Pval (jordanNilpotent2 K)).symm
      _ = 1 * jordanNilpotent2 K := by rw [hinv_val]
      _ = jordanNilpotent2 K := one_mul (jordanNilpotent2 K)
  · let Pval : Matrix (Fin 2) (Fin 2) K := !![X 0 1, 0; -X 0 0, 1]
    let Pinv : Matrix (Fin 2) (Fin 2) K := !![(X 0 1)⁻¹, 0; X 0 0 * (X 0 1)⁻¹, 1]
    have hval_inv : Pval * Pinv = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hb]
    have hinv_val : Pinv * Pval = 1 := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hb]
    have hXP : X * Pval = Pval * jordanNilpotent2 K := by
      ext i j
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      · simp [Pval, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Pval, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Pval, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two, hd]
        linear_combination habc
      · simp [Pval, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two, hd]
    refine ⟨⟨Pval, Pinv, hval_inv, hinv_val⟩, ?_⟩
    change Pinv * X * Pval = jordanNilpotent2 K
    calc Pinv * X * Pval
      _ = Pinv * (X * Pval) := mul_assoc Pinv X Pval
      _ = Pinv * (Pval * jordanNilpotent2 K) := by rw [hXP]
      _ = (Pinv * Pval) * jordanNilpotent2 K := (mul_assoc Pinv Pval (jordanNilpotent2 K)).symm
      _ = 1 * jordanNilpotent2 K := by rw [hinv_val]
      _ = jordanNilpotent2 K := one_mul (jordanNilpotent2 K)

/-- **Master Plücker Null-Cone Drazin Trichotomy (`p₀₁ = 0`):**
    1. `p₀₃ - p₁₂ ≠ 0`: smooth shell, exact Drazin index `1`, trace-`1` projector `smoothShellProj X`.
    2. `p₀₃ - p₁₂ = 0 ∧ X ≠ 0`: split scission cone, exact Drazin index `2`, `X² = 0`, `X ~ J₂`.
    3. `p₀₃ - p₁₂ = 0 ∧ X = 0`: isolated cone apex, exact Drazin index `1`, zero projector. -/
theorem pluckerNullCone_drazin_trichotomy {K : Type*} [Field K]
    (X : Matrix (Fin 2) (Fin 2) K) (hp01 : (graphPlucker X).p01 = 0) :
    ((graphPlucker X).p03 - (graphPlucker X).p12 ≠ 0 ∧
      HasExactDrazinIndex X 1 ∧ (smoothShellProj X).trace = 1) ∨
    ((graphPlucker X).p03 - (graphPlucker X).p12 = 0 ∧ X ≠ 0 ∧
      HasExactDrazinIndex X 2 ∧ X ^ 2 = 0 ∧
      ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) K) * X * (↑P : Matrix (Fin 2) (Fin 2) K) =
          jordanNilpotent2 K) ∨
    ((graphPlucker X).p03 - (graphPlucker X).p12 = 0 ∧ X = 0 ∧
      HasExactDrazinIndex X 1) := by
  have hdet : X.det = 0 := hp01
  by_cases htr : X.trace = 0
  · have hp_tr : (graphPlucker X).p03 - (graphPlucker X).p12 = 0 := by
      rw [graphPlucker_p03_sub_p12, htr]
    by_cases hne : X = 0
    · refine Or.inr (Or.inr ⟨hp_tr, hne, ?_⟩)
      rw [hne]
      exact hasExactDrazinIndex_one_zero
    · exact Or.inr (Or.inl
        ⟨hp_tr, hne, hasExactDrazinIndex_two_of_splitScissionCone hdet htr hne,
         sq_eq_zero_of_scissionCone hdet htr,
         similar_to_jordanNilpotent2_of_splitScissionCone hdet htr hne⟩)
  · have hp_tr : (graphPlucker X).p03 - (graphPlucker X).p12 ≠ 0 := by
      rwa [graphPlucker_p03_sub_p12]
    exact Or.inl
      ⟨hp_tr, hasExactDrazinIndex_one_of_smoothNullShell hdet htr, trace_smoothShellProj htr⟩

/-!
## 3. Nuclear Soldering Contrast: Hermitian Vertex Collapse vs. Split-Neck `1 → 2` Jump
-/

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  | ⟨n + 3, h⟩ => omega

/-- Hermitian Minkowski Pauli soldering `X ∈ Herm₂(ℂ)`. -/
def spacetimeSolder (x0 : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x0 : ℂ) + (u 2 : ℂ), (u 0 : ℂ) - Complex.I * (u 1 : ℂ);
     (u 0 : ℂ) + Complex.I * (u 1 : ℂ), (x0 : ℂ) - (u 2 : ℂ)]

@[simp] lemma spacetimeSolder_00 (x0 : ℝ) (u : Fin 3 → ℝ) :
    spacetimeSolder x0 u 0 0 = (x0 : ℂ) + (u 2 : ℂ) := rfl
@[simp] lemma spacetimeSolder_01 (x0 : ℝ) (u : Fin 3 → ℝ) :
    spacetimeSolder x0 u 0 1 = (u 0 : ℂ) - Complex.I * (u 1 : ℂ) := rfl
@[simp] lemma spacetimeSolder_10 (x0 : ℝ) (u : Fin 3 → ℝ) :
    spacetimeSolder x0 u 1 0 = (u 0 : ℂ) + Complex.I * (u 1 : ℂ) := rfl
@[simp] lemma spacetimeSolder_11 (x0 : ℝ) (u : Fin 3 → ℝ) :
    spacetimeSolder x0 u 1 1 = (x0 : ℂ) - (u 2 : ℂ) := rfl

theorem trace_spacetimeSolder (x0 : ℝ) (u : Fin 3 → ℝ) :
    (spacetimeSolder x0 u).trace = ((2 * x0 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, spacetimeSolder_00, spacetimeSolder_11]
  push_cast
  ring

theorem det_spacetimeSolder (x0 : ℝ) (u : Fin 3 → ℝ) :
    (spacetimeSolder x0 u).det =
      ((x0 ^ 2 - (u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, spacetimeSolder_00, spacetimeSolder_11,
      spacetimeSolder_01, spacetimeSolder_10]
  push_cast
  linear_combination ((u 1 : ℂ) ^ 2) * Complex.I_sq

/-- **Hermitian No-Go for Index 2:** On `Herm₂(ℂ)`, `det X = 0` and `Tr X = 0` force `X = 0`,
    so every point on the Hermitian Plücker null cone retains Drazin index `1`. -/
theorem spacetimeSolder_eq_zero_of_null_and_traceless {x0 : ℝ} {u : Fin 3 → ℝ}
    (hdet : (spacetimeSolder x0 u).det = 0) (htr : (spacetimeSolder x0 u).trace = 0) :
    spacetimeSolder x0 u = 0 := by
  have h2x0 : 2 * x0 = 0 := by
    rw [trace_spacetimeSolder, ← Complex.ofReal_zero, Complex.ofReal_inj] at htr
    exact htr
  have hx0 : x0 = 0 := by linarith
  have hnorm : x0 ^ 2 - (u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2 = 0 := by
    rw [det_spacetimeSolder, ← Complex.ofReal_zero, Complex.ofReal_inj] at hdet
    exact hdet
  rw [hx0] at hnorm
  have hu0_sq : (u 0) * (u 0) = 0 := by
    have h : (u 0) ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    rwa [sq] at h
  have hu1_sq : (u 1) * (u 1) = 0 := by
    have h : (u 1) ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    rwa [sq] at h
  have hu2_sq : (u 2) * (u 2) = 0 := by
    have h : (u 2) ^ 2 = 0 := by linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    rwa [sq] at h
  have hu0 : u 0 = 0 := mul_self_eq_zero.mp hu0_sq
  have hu1 : u 1 = 0 := mul_self_eq_zero.mp hu1_sq
  have hu2 : u 2 = 0 := mul_self_eq_zero.mp hu2_sq
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [spacetimeSolder_00, spacetimeSolder_01, spacetimeSolder_10, spacetimeSolder_11,
          hx0, hu0, hu1, hu2]

theorem spacetimeSolder_nullCone_hasExactDrazinIndex_one {x0 : ℝ} {u : Fin 3 → ℝ}
    (hp01 : (graphPlucker (spacetimeSolder x0 u)).p01 = 0) :
    HasExactDrazinIndex (spacetimeSolder x0 u) 1 := by
  by_cases htr : (spacetimeSolder x0 u).trace = 0
  · rw [spacetimeSolder_eq_zero_of_null_and_traceless hp01 htr]
    exact hasExactDrazinIndex_one_zero
  · exact hasExactDrazinIndex_one_of_smoothNullShell hp01 htr

/-- **Split-Signature Scission Soldering (`M₂(ℝ) ⊂ 𝒬₄`):**
    On the Plücker null cone `p₀₁ = 0`, `splitScissionSolder R L x` cuts out the scission
    hyperboloid neck `(Lx)₁² + (Lx)₂² - (Lx)₀² = R²` with waist radius `|R|`. -/
def splitScissionSolder (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let u := L.mulVec x
  !![R + u 2, u 1 + u 0;
     u 1 - u 0, R - u 2]

@[simp] lemma splitScissionSolder_00 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    splitScissionSolder R L x 0 0 = R + L.mulVec x 2 := rfl
@[simp] lemma splitScissionSolder_01 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    splitScissionSolder R L x 0 1 = L.mulVec x 1 + L.mulVec x 0 := rfl
@[simp] lemma splitScissionSolder_10 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    splitScissionSolder R L x 1 0 = L.mulVec x 1 - L.mulVec x 0 := rfl
@[simp] lemma splitScissionSolder_11 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    splitScissionSolder R L x 1 1 = R - L.mulVec x 2 := rfl

theorem trace_splitScissionSolder (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (splitScissionSolder R L x).trace = 2 * R := by
  rw [Matrix.trace_fin_two, splitScissionSolder_00, splitScissionSolder_11]
  ring

theorem det_splitScissionSolder (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (splitScissionSolder R L x).det =
      R ^ 2 + (L.mulVec x 0) ^ 2 - (L.mulVec x 1) ^ 2 - (L.mulVec x 2) ^ 2 := by
  rw [Matrix.det_fin_two, splitScissionSolder_00, splitScissionSolder_11,
      splitScissionSolder_01, splitScissionSolder_10]
  ring

theorem nullCone_splitScissionSolder_iff (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (graphPlucker (splitScissionSolder R L x)).p01 = 0 ↔
      (L.mulVec x 1) ^ 2 + (L.mulVec x 2) ^ 2 - (L.mulVec x 0) ^ 2 = R ^ 2 := by
  rw [graphPlucker_p01, det_splitScissionSolder]
  exact scalar_neck_eq_iff

/-- **Open Scission Neck (`R ≠ 0`):** Smooth hyperboloid waist has **exact Drazin index `1`**. -/
theorem splitScissionNeck_hasExactDrazinIndex_one {R : ℝ} (hR : R ≠ 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hneck : (L.mulVec x 1) ^ 2 + (L.mulVec x 2) ^ 2 - (L.mulVec x 0) ^ 2 = R ^ 2) :
    HasExactDrazinIndex (splitScissionSolder R L x) 1 := by
  have hdet : (splitScissionSolder R L x).det = 0 :=
    (nullCone_splitScissionSolder_iff R L x).mpr hneck
  have htr : (splitScissionSolder R L x).trace ≠ 0 := by
    rw [trace_splitScissionSolder]
    exact mul_ne_zero two_ne_zero hR
  exact hasExactDrazinIndex_one_of_smoothNullShell hdet htr

theorem splitScissionCone_ne_zero (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hu : L.mulVec x ≠ 0) :
    splitScissionSolder 0 L x ≠ 0 := by
  intro hzero
  apply hu
  have h00 : splitScissionSolder 0 L x 0 0 = 0 := by rw [hzero]; rfl
  have h01 : splitScissionSolder 0 L x 0 1 = 0 := by rw [hzero]; rfl
  have h10 : splitScissionSolder 0 L x 1 0 = 0 := by rw [hzero]; rfl
  rw [splitScissionSolder_00, zero_add] at h00
  rw [splitScissionSolder_01] at h01
  rw [splitScissionSolder_10] at h10
  have hu0 : L.mulVec x 0 = 0 := by linarith
  have hu1 : L.mulVec x 1 = 0 := by linarith
  ext k
  rcases fin3_cases k with rfl | rfl | rfl
  · exact hu0
  · exact hu1
  · exact h00

/-- **Pinched Scission Cone (`R = 0`, `Lx ≠ 0`):** As the neck waist pinches to zero, every
    non-apex cone point jumps to **exact Drazin index `2`** and Jordan block `J₂`. -/
theorem splitScissionCone_drazinJump_two (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hcone : (L.mulVec x 1) ^ 2 + (L.mulVec x 2) ^ 2 - (L.mulVec x 0) ^ 2 = 0)
    (hu : L.mulVec x ≠ 0) :
    HasExactDrazinIndex (splitScissionSolder 0 L x) 2 ∧
      (splitScissionSolder 0 L x) ^ 2 = 0 ∧
      ∃ P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * splitScissionSolder 0 L x *
          (↑P : Matrix (Fin 2) (Fin 2) ℝ) = jordanNilpotent2 ℝ := by
  have hdet : (splitScissionSolder 0 L x).det = 0 := by
    have hcone' : (L.mulVec x 1) ^ 2 + (L.mulVec x 2) ^ 2 - (L.mulVec x 0) ^ 2 = 0 ^ 2 := by
      simpa using hcone
    exact (nullCone_splitScissionSolder_iff 0 L x).mpr hcone'
  have htr : (splitScissionSolder 0 L x).trace = 0 := by
    rw [trace_splitScissionSolder, mul_zero]
  have hne : splitScissionSolder 0 L x ≠ 0 := splitScissionCone_ne_zero L x hu
  exact ⟨hasExactDrazinIndex_two_of_splitScissionCone hdet htr hne,
         sq_eq_zero_of_scissionCone hdet htr,
         similar_to_jordanNilpotent2_of_splitScissionCone hdet htr hne⟩

/-- Lower-triangular companion `E₁₀` for the non-commutativity witness. -/
def jordanLower2 (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 0; 1, 0]

/-- Constructive non-commutativity witness for `Matrix (Fin 2) (Fin 2) K` over any field. -/
theorem jordanNilpotent2_noncomm_witness_field {K : Type*} [Field K] :
    jordanNilpotent2 K * jordanLower2 K ≠ jordanLower2 K * jordanNilpotent2 K := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [jordanNilpotent2, jordanLower2, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Existential non-commutativity witness for `Matrix (Fin 2) (Fin 2) K` over any field. -/
theorem matrix_fin_two_noncomm_exists {K : Type*} [Field K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A :=
  ⟨jordanNilpotent2 K, jordanLower2 K, jordanNilpotent2_noncomm_witness_field⟩

/-- Constructive non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem jordanNilpotent2_noncomm_witness_real :
    jordanNilpotent2 ℝ * jordanLower2 ℝ ≠ jordanLower2 ℝ * jordanNilpotent2 ℝ :=
  jordanNilpotent2_noncomm_witness_field

/-- Constructive non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem jordanNilpotent2_noncomm_witness_complex :
    jordanNilpotent2 ℂ * jordanLower2 ℂ ≠ jordanLower2 ℂ * jordanNilpotent2 ℂ :=
  jordanNilpotent2_noncomm_witness_field

/-- Constructive inhabitant witness for `IsDrazinAt` on the index-2 Jordan block. -/
theorem sampleJordanIsDrazinAt : IsDrazinAt (jordanNilpotent2 ℝ) 0 2 :=
  isDrazinAt_two_zero_of_sq_eq_zero (by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [sq, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two])

/-- Constructive inhabitant witness for `PluckerCoords` on the null cone. -/
def sampleNullPluckerCoords : PluckerCoords ℝ :=
  graphPlucker (jordanNilpotent2 ℝ)

end InfoGeometry.Nuclear.EllipsoidKleinDrazinJump
