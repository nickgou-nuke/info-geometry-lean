/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Peirce Jordan Pairs, Corner TROs, and Linking-Algebra Fullness

This module formalizes Priorities 5–6 of the Barbilian–Peirce dossier:

1. **Rectangular Jordan pair on off-diagonal Peirce corners** (`PAQ`, `QAP`):
   * `InCorner10 P x` (`P x (1 - P) = x`) and `InCorner01 P y` (`(1 - P) y P = y`) are
     square-zero under multiplication (`x * z = 0`, `y * w = 0`), while the nested
     commutator reproduces the symmetric Jordan triple `[[x, y], z] = x y z + z y x`.
   * Both corners are closed under `jordanTriple` and satisfy the associative
     Jordan-pair axiom **(JP1)** identically in any unital ring.
2. **Ternary ring of operators (TRO) & linking algebra**:
   * In a `*`-ring with self-adjoint projection `P`, `PAQ` is closed under
     `x * star y * z`, with inner products landing in `P A P` and `(1 - P) A (1 - P)`,
     giving closure under `2 × 2` linking-matrix multiplication.
   * Fullness counterexample: the central projection `(1, 0) : ℝ × ℝ` has nonzero
     complementary corners `P` and `1 - P`, yet `PAQ = {0}`, so `span(X X*) = {0} ≠ P A P`.
-/

namespace InfoGeometry.Algebra.PeirceJordanPairTRO

section JordanPair

variable {A : Type*} [Ring A]

/-- Element of the `(1, 0)` Peirce corner `P A (1 - P)`. -/
def InCorner10 (P x : A) : Prop := P * x * (1 - P) = x

/-- Element of the `(0, 1)` Peirce corner `(1 - P) A P`. -/
def InCorner01 (P y : A) : Prop := (1 - P) * y * P = y

/-- Rectangular Jordan triple product `T(x, y, z) = x y z + z y x`. -/
def jordanTriple (x y z : A) : A := x * y * z + z * y * x

theorem P_mul_of_corner10 {P x : A} (hP : P * P = P) (hx : InCorner10 P x) :
    P * x = x := by
  calc
    P * x = P * (P * x * (1 - P)) := by rw [hx]
    _ = (P * P) * x * (1 - P) := by noncomm_ring
    _ = P * x * (1 - P) := by rw [hP]
    _ = x := hx

theorem mul_one_sub_of_corner10 {P x : A} (hP : P * P = P) (hx : InCorner10 P x) :
    x * (1 - P) = x := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - 2 * P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  calc
    x * (1 - P) = (P * x * (1 - P)) * (1 - P) := by rw [hx]
    _ = P * x * ((1 - P) * (1 - P)) := by noncomm_ring
    _ = P * x * (1 - P) := by rw [hQ]
    _ = x := hx

theorem one_sub_mul_of_corner10 {P x : A} (hP : P * P = P) (hx : InCorner10 P x) :
    (1 - P) * x = 0 := by
  calc
    (1 - P) * x = (1 - P) * (P * x) := by rw [P_mul_of_corner10 hP hx]
    _ = (P - P * P) * x := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, zero_mul]

theorem mul_P_of_corner10 {P x : A} (hP : P * P = P) (hx : InCorner10 P x) :
    x * P = 0 := by
  calc
    x * P = (x * (1 - P)) * P := by rw [mul_one_sub_of_corner10 hP hx]
    _ = x * (P - P * P) := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, mul_zero]

theorem one_sub_mul_of_corner01 {P y : A} (hP : P * P = P) (hy : InCorner01 P y) :
    (1 - P) * y = y := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - 2 * P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  calc
    (1 - P) * y = (1 - P) * ((1 - P) * y * P) := by rw [hy]
    _ = ((1 - P) * (1 - P)) * y * P := by noncomm_ring
    _ = (1 - P) * y * P := by rw [hQ]
    _ = y := hy

theorem mul_P_of_corner01 {P y : A} (hP : P * P = P) (hy : InCorner01 P y) :
    y * P = y := by
  calc
    y * P = ((1 - P) * y * P) * P := by rw [hy]
    _ = (1 - P) * y * (P * P) := by noncomm_ring
    _ = (1 - P) * y * P := by rw [hP]
    _ = y := hy

theorem P_mul_of_corner01 {P y : A} (hP : P * P = P) (hy : InCorner01 P y) :
    P * y = 0 := by
  calc
    P * y = P * ((1 - P) * y) := by rw [one_sub_mul_of_corner01 hP hy]
    _ = (P - P * P) * y := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, zero_mul]

theorem corner10_mul_eq_zero {P x z : A} (hP : P * P = P)
    (hx : InCorner10 P x) (hz : InCorner10 P z) : x * z = 0 := by
  calc
    x * z = (x * (1 - P)) * (P * z) := by
          rw [mul_one_sub_of_corner10 hP hx, P_mul_of_corner10 hP hz]
    _ = x * ((P - P * P) * z) := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, zero_mul, mul_zero]

theorem corner01_mul_eq_zero {P y w : A} (hP : P * P = P)
    (hy : InCorner01 P y) (hw : InCorner01 P w) : y * w = 0 := by
  calc
    y * w = (y * P) * ((1 - P) * w) := by
          rw [mul_P_of_corner01 hP hy, one_sub_mul_of_corner01 hP hw]
    _ = y * ((P - P * P) * w) := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, zero_mul, mul_zero]

/-- Nested Lie commutator of Peirce corners equals the Jordan triple:
`[[x, y], z] = x y z + z y x`. -/
theorem commutator_commutator_eq_jordanTriple {P x y z : A} (hP : P * P = P)
    (hx : InCorner10 P x) (hz : InCorner10 P z) :
    (x * y - y * x) * z - z * (x * y - y * x) = jordanTriple x y z := by
  have hxz : x * z = 0 := corner10_mul_eq_zero hP hx hz
  have hzx : z * x = 0 := corner10_mul_eq_zero hP hz hx
  dsimp [jordanTriple]
  calc
    (x * y - y * x) * z - z * (x * y - y * x)
        = x * y * z - y * (x * z) - (z * x) * y + z * y * x := by noncomm_ring
    _ = x * y * z - y * 0 - 0 * y + z * y * x := by rw [hxz, hzx]
    _ = x * y * z + z * y * x := by noncomm_ring

theorem jordanTriple_mem_corner10 {P x y z : A} (hP : P * P = P)
    (hx : InCorner10 P x) (hz : InCorner10 P z) :
    InCorner10 P (jordanTriple x y z) := by
  have h1 : P * (x * y * z) * (1 - P) = x * y * z := by
    calc
      P * (x * y * z) * (1 - P) = ((P * x) * y) * (z * (1 - P)) := by noncomm_ring
      _ = x * y * z := by rw [P_mul_of_corner10 hP hx, mul_one_sub_of_corner10 hP hz]
  have h2 : P * (z * y * x) * (1 - P) = z * y * x := by
    calc
      P * (z * y * x) * (1 - P) = ((P * z) * y) * (x * (1 - P)) := by noncomm_ring
      _ = z * y * x := by rw [P_mul_of_corner10 hP hz, mul_one_sub_of_corner10 hP hx]
  dsimp [InCorner10, jordanTriple]
  rw [mul_add, add_mul, h1, h2]

theorem jordanTriple_mem_corner01 {P y x w : A} (hP : P * P = P)
    (hy : InCorner01 P y) (hw : InCorner01 P w) :
    InCorner01 P (jordanTriple y x w) := by
  have h1 : (1 - P) * (y * x * w) * P = y * x * w := by
    calc
      (1 - P) * (y * x * w) * P = (((1 - P) * y) * x) * (w * P) := by noncomm_ring
      _ = y * x * w := by rw [one_sub_mul_of_corner01 hP hy, mul_P_of_corner01 hP hw]
  have h2 : (1 - P) * (w * x * y) * P = w * x * y := by
    calc
      (1 - P) * (w * x * y) * P = (((1 - P) * w) * x) * (y * P) := by noncomm_ring
      _ = w * x * y := by rw [one_sub_mul_of_corner01 hP hw, mul_P_of_corner01 hP hy]
  dsimp [InCorner01, jordanTriple]
  rw [mul_add, add_mul, h1, h2]

theorem jordanTriple_symm (x y z : A) :
    jordanTriple x y z = jordanTriple z y x := by
  dsimp [jordanTriple]
  rw [add_comm]

/-- Fundamental Jordan-pair identity **(JP1)**:
`{x, y, {u, v, z}} - {u, v, {x, y, z}} = {{x, y, u}, v, z} - {u, {v, x, y}, z}`. -/
theorem jordanTriple_JP1 (x y u v z : A) :
    jordanTriple x y (jordanTriple u v z) - jordanTriple u v (jordanTriple x y z) =
      jordanTriple (jordanTriple x y u) v z - jordanTriple u (jordanTriple v x y) z := by
  dsimp [jordanTriple]
  noncomm_ring

end JordanPair

/-! ### 2. Corner TRO and Linking Algebra -/

section CornerTRO

variable {A : Type*} [Ring A] [StarRing A]

theorem star_mem_corner01_of_corner10 {P x : A} (hP_star : star P = P)
    (hx : InCorner10 P x) : InCorner01 P (star x) := by
  dsimp [InCorner01]
  have h := congrArg star hx
  simpa [InCorner10, star_mul, star_sub, star_one, hP_star, mul_assoc] using h

theorem tro_triple_mem_corner10 {P x y z : A} (hP : P * P = P)
    (hx : InCorner10 P x) (hz : InCorner10 P z) :
    InCorner10 P (x * star y * z) := by
  dsimp [InCorner10]
  rw [← mul_assoc P (x * star y) z, ← mul_assoc P x (star y), P_mul_of_corner10 hP hx,
    mul_assoc (x * star y) z (1 - P), mul_one_sub_of_corner10 hP hz]

theorem leftInner_mem_diag11 {P x y : A} (hP : P * P = P) (hP_star : star P = P)
    (hx : InCorner10 P x) (hy : InCorner10 P y) :
    P * (x * star y) * P = x * star y := by
  have hy' : InCorner01 P (star y) := star_mem_corner01_of_corner10 hP_star hy
  calc
    P * (x * star y) * P = (P * x) * (star y * P) := by noncomm_ring
    _ = x * star y := by rw [P_mul_of_corner10 hP hx, mul_P_of_corner01 hP hy']

theorem rightInner_mem_diag00 {P x y : A} (hP : P * P = P) (hP_star : star P = P)
    (hx : InCorner10 P x) (hy : InCorner10 P y) :
    (1 - P) * (star x * y) * (1 - P) = star x * y := by
  have hx' : InCorner01 P (star x) := star_mem_corner01_of_corner10 hP_star hx
  calc
    (1 - P) * (star x * y) * (1 - P) = ((1 - P) * star x) * (y * (1 - P)) := by
          noncomm_ring
    _ = star x * y := by rw [one_sub_mul_of_corner01 hP hx', mul_one_sub_of_corner10 hP hy]

/-- `2 × 2` Brown–Green–Rieffel linking matrix `[[a, x], [y*, b]]`. -/
def linkingMat (a b x y : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![a, x], ![star y, b]]

theorem linkingMat_mul (a₁ b₁ x₁ y₁ a₂ b₂ x₂ y₂ : A) :
    linkingMat a₁ b₁ x₁ y₁ * linkingMat a₂ b₂ x₂ y₂ =
      ![![a₁ * a₂ + x₁ * star y₂, a₁ * x₂ + x₁ * b₂],
        ![star y₁ * a₂ + b₁ * star y₂, star y₁ * x₂ + b₁ * b₂]] := by
  have h := Matrix.two_mul_expl (linkingMat a₁ b₁ x₁ y₁) (linkingMat a₂ b₂ x₂ y₂)
  ext i j
  fin_cases i <;> fin_cases j
  · change (linkingMat a₁ b₁ x₁ y₁ * linkingMat a₂ b₂ x₂ y₂) 0 0 = _
    rw [h.1]; simp [linkingMat]
  · change (linkingMat a₁ b₁ x₁ y₁ * linkingMat a₂ b₂ x₂ y₂) 0 1 = _
    rw [h.2.1]; simp [linkingMat]
  · change (linkingMat a₁ b₁ x₁ y₁ * linkingMat a₂ b₂ x₂ y₂) 1 0 = _
    rw [h.2.2.1]; simp [linkingMat]
  · change (linkingMat a₁ b₁ x₁ y₁ * linkingMat a₂ b₂ x₂ y₂) 1 1 = _
    rw [h.2.2.2]; simp [linkingMat]

end CornerTRO

/-! ### 3. Central-projection non-fullness witness on `ℝ × ℝ` -/

section NonFullWitness

/-- Central idempotent `(1, 0) : ℝ × ℝ`. -/
def centralProj : ℝ × ℝ := ((1 : ℝ), (0 : ℝ))

theorem centralProj_idem : centralProj * centralProj = centralProj := by
  ext <;> simp [centralProj]

theorem centralProj_star : star centralProj = centralProj := by
  ext <;> simp [centralProj]

theorem centralProj_nonzero : centralProj ≠ 0 ∧ 1 - centralProj ≠ 0 := by
  constructor
  · intro h; have := congrArg Prod.fst h; simp [centralProj] at this
  · intro h; have := congrArg Prod.snd h; simp [centralProj] at this

/-- Every element in the corner `centralProj * x * (1 - centralProj)` vanishes,
witnessing failure of fullness `span(X X*) = P (ℝ × ℝ) P`. -/
theorem centralProj_corner_eq_zero {x : ℝ × ℝ} (hx : InCorner10 centralProj x) :
    x = 0 := by
  have h1 : (centralProj * x * (1 - centralProj)).1 = 0 := by
    simp [centralProj]
  have h2 : (centralProj * x * (1 - centralProj)).2 = 0 := by
    simp [centralProj]
  rw [hx] at h1 h2
  exact Prod.ext h1 h2

end NonFullWitness

end InfoGeometry.Algebra.PeirceJordanPairTRO
