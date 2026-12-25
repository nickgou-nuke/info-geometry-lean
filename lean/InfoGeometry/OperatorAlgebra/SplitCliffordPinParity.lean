/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Split-Krein Clifford `Cl(N, N)` Parity (`Spin(N,N)` vs `Pin^-(N,N)`) & Kantor–Tanaka 5-Grading

Purely noncommutative, division-free formalization over arbitrary associative rings
`[Ring A]` and `*`-rings `[Ring A] [StarRing A]`:

1. **Real CAR Quadratures $\to$ Split-Krein Clifford Algebra `Cl(N, N)`**:
   From fermionic modes `c, cdag` satisfying `c² = 0`, `cdag² = 0`, `c * cdag + cdag * c = 1`,
   the unnormalized Majorana quadratures `x = c + cdag`, `y = c - cdag` obey exact split-Krein
   Clifford relations `x² = +1`, `y² = -1`, `x * y + y * x = 0`, and the single-mode number-parity
   involution `γ = x * y = cdag * c - c * cdag` satisfies `γ² = 1` and anticommutes with `x, y`.
2. **`Spin(N, N)` vs `Pin^-(N, N)` Parity Closure & Chart-Free Geodesic Conjugation**:
   Even products preserve the total Fock parity `Γ`, and conjugation `R ↦ u R u⁻¹` by any
   invertible element preserves `R² = R` (no reference-chart Thouless singularity) and
   number-parity symmetry whenever `u` lies in the even `Spin` component (`Γ u = u Γ`).
3. **Exact Kantor–Tanaka / Freudenthal 5-Grading Quintic Identity**:
   On any `ThreePeircePartition` `(P₁, P₂, P₃)` in `[Ring A]`, the grading element `H₅ = P₃ - P₁`
   acts on `g_k` with exact eigenvalue `k ∈ {-2, -1, 0, +1, +2}`, proving the universal
   quintic minimal polynomial `ad_{H₅}⁵ - 5 ad_{H₅}³ + 4 ad_{H₅} = 0`.
-/

namespace InfoGeometry.OperatorAlgebra.SplitCliffordPinParity

open RecursivePeirceTowerFiveGrading

/-! ## Part 1: Fermionic CAR Quadratures and Split Clifford `Cl(N, N)` -/

/-- A single canonical anticommutation relation (CAR) fermionic mode in a ring `A`. -/
structure CARMode (A : Type*) [Ring A] where
  c : A
  cdag : A
  c_sq : c * c = 0
  cdag_sq : cdag * cdag = 0
  anticomm : c * cdag + cdag * c = 1

namespace CARMode

variable {A : Type*} [Ring A] (m : CARMode A)

/-- Positive-signature real Majorana quadrature `x = c + c†` (`x² = +1`). -/
def quadX : A := m.c + m.cdag

/-- Negative-signature real Majorana quadrature `y = c - c†` (`y² = -1`). -/
def quadY : A := m.c - m.cdag

/-- Single-mode number-parity operator `γ = x * y = c† c - c c† = 1 - 2 c c†` (`γ² = 1`). -/
def parityGamma : A := m.quadX * m.quadY

theorem quadX_sq : m.quadX * m.quadX = 1 := by
  dsimp only [quadX]
  calc
    (m.c + m.cdag) * (m.c + m.cdag)
        = (m.c * m.c) + (m.c * m.cdag + m.cdag * m.c) + (m.cdag * m.cdag) := by noncomm_ring
    _ = 0 + 1 + 0 := by rw [m.c_sq, m.anticomm, m.cdag_sq]
    _ = 1 := by simp

theorem quadY_sq : m.quadY * m.quadY = -1 := by
  dsimp only [quadY]
  calc
    (m.c - m.cdag) * (m.c - m.cdag)
        = (m.c * m.c) - (m.c * m.cdag + m.cdag * m.c) + (m.cdag * m.cdag) := by noncomm_ring
    _ = 0 - 1 + 0 := by rw [m.c_sq, m.anticomm, m.cdag_sq]
    _ = -1 := by simp

theorem quadX_quadY_anticomm : m.quadX * m.quadY + m.quadY * m.quadX = 0 := by
  dsimp only [quadX, quadY]
  calc
    (m.c + m.cdag) * (m.c - m.cdag) + (m.c - m.cdag) * (m.c + m.cdag)
        = 2 * (m.c * m.c) - 2 * (m.cdag * m.cdag) := by noncomm_ring
    _ = 0 := by rw [m.c_sq, m.cdag_sq]; simp

theorem parityGamma_eq : m.parityGamma = m.cdag * m.c - m.c * m.cdag := by
  dsimp only [parityGamma, quadX, quadY]
  calc
    (m.c + m.cdag) * (m.c - m.cdag)
        = (m.c * m.c) - (m.cdag * m.cdag) + (m.cdag * m.c - m.c * m.cdag) := by noncomm_ring
    _ = 0 - 0 + (m.cdag * m.c - m.c * m.cdag) := by rw [m.c_sq, m.cdag_sq]
    _ = m.cdag * m.c - m.c * m.cdag := by simp

theorem parityGamma_sq : m.parityGamma * m.parityGamma = 1 := by
  have hxy : m.quadY * m.quadX = -(m.quadX * m.quadY) :=
    eq_neg_of_add_eq_zero_right m.quadX_quadY_anticomm
  dsimp only [parityGamma]
  calc
    (m.quadX * m.quadY) * (m.quadX * m.quadY)
        = m.quadX * (m.quadY * m.quadX) * m.quadY := by noncomm_ring
    _ = m.quadX * (-(m.quadX * m.quadY)) * m.quadY := by rw [hxy]
    _ = -((m.quadX * m.quadX) * (m.quadY * m.quadY)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [m.quadX_sq, m.quadY_sq]
    _ = 1 := by simp

theorem parityGamma_anticomm_quadX :
    m.parityGamma * m.quadX = -m.quadX * m.parityGamma := by
  have hxy : m.quadY * m.quadX = -(m.quadX * m.quadY) :=
    eq_neg_of_add_eq_zero_right m.quadX_quadY_anticomm
  dsimp only [parityGamma]
  calc
    (m.quadX * m.quadY) * m.quadX = m.quadX * (m.quadY * m.quadX) := by rw [mul_assoc]
    _ = m.quadX * (-(m.quadX * m.quadY)) := by rw [hxy]
    _ = -(m.quadX * (m.quadX * m.quadY)) := by simp only [mul_neg]
    _ = (-m.quadX) * (m.quadX * m.quadY) := by simp only [neg_mul]

theorem parityGamma_anticomm_quadY :
    m.parityGamma * m.quadY = -m.quadY * m.parityGamma := by
  have hxy : m.quadY * m.quadX = -(m.quadX * m.quadY) :=
    eq_neg_of_add_eq_zero_right m.quadX_quadY_anticomm
  dsimp only [parityGamma]
  calc
    (m.quadX * m.quadY) * m.quadY = m.quadX * (m.quadY * m.quadY) := by rw [mul_assoc]
    _ = -m.quadX := by rw [m.quadY_sq, mul_neg_one]
    _ = -((-m.quadY * m.quadY) * m.quadX) := by
          have hy : -m.quadY * m.quadY = 1 := by rw [neg_mul, m.quadY_sq, neg_neg]
          rw [hy, one_mul]
    _ = m.quadY * (m.quadY * m.quadX) := by noncomm_ring
    _ = m.quadY * (-(m.quadX * m.quadY)) := by rw [hxy]
    _ = (-m.quadY) * (m.quadX * m.quadY) := by noncomm_ring

end CARMode

section MultiModeCAR

variable {A : Type*} [Ring A]

/-- Two distinct modes anticommute across all `(c, cdag)` pairs, hence their split
Clifford quadratures `quadX, quadY` satisfy `Cl(N, N)` orthogonality. -/
theorem cross_quadX_anticomm (m₁ m₂ : CARMode A)
    (hcc : m₁.c * m₂.c + m₂.c * m₁.c = 0)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdc : m₁.cdag * m₂.c + m₂.c * m₁.cdag = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    m₁.quadX * m₂.quadX + m₂.quadX * m₁.quadX = 0 := by
  dsimp only [CARMode.quadX]
  calc
    (m₁.c + m₁.cdag) * (m₂.c + m₂.cdag) + (m₂.c + m₂.cdag) * (m₁.c + m₁.cdag)
        = (m₁.c * m₂.c + m₂.c * m₁.c) + (m₁.c * m₂.cdag + m₂.cdag * m₁.c) +
            (m₁.cdag * m₂.c + m₂.c * m₁.cdag) + (m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag) := by
          noncomm_ring
    _ = 0 := by rw [hcc, hcd, hdc, hdd]; simp

theorem cross_quadY_anticomm (m₁ m₂ : CARMode A)
    (hcc : m₁.c * m₂.c + m₂.c * m₁.c = 0)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdc : m₁.cdag * m₂.c + m₂.c * m₁.cdag = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    m₁.quadY * m₂.quadY + m₂.quadY * m₁.quadY = 0 := by
  dsimp only [CARMode.quadY]
  calc
    (m₁.c - m₁.cdag) * (m₂.c - m₂.cdag) + (m₂.c - m₂.cdag) * (m₁.c - m₁.cdag)
        = (m₁.c * m₂.c + m₂.c * m₁.c) - (m₁.c * m₂.cdag + m₂.cdag * m₁.c) -
            (m₁.cdag * m₂.c + m₂.c * m₁.cdag) + (m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag) := by
          noncomm_ring
    _ = 0 := by rw [hcc, hcd, hdc, hdd]; simp

theorem cross_quadXY_anticomm (m₁ m₂ : CARMode A)
    (hcc : m₁.c * m₂.c + m₂.c * m₁.c = 0)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdc : m₁.cdag * m₂.c + m₂.c * m₁.cdag = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    m₁.quadX * m₂.quadY + m₂.quadY * m₁.quadX = 0 := by
  dsimp only [CARMode.quadX, CARMode.quadY]
  calc
    (m₁.c + m₁.cdag) * (m₂.c - m₂.cdag) + (m₂.c - m₂.cdag) * (m₁.c + m₁.cdag)
        = (m₁.c * m₂.c + m₂.c * m₁.c) - (m₁.c * m₂.cdag + m₂.cdag * m₁.c) +
            (m₁.cdag * m₂.c + m₂.c * m₁.cdag) - (m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag) := by
          noncomm_ring
    _ = 0 := by rw [hcc, hcd, hdc, hdd]; simp

end MultiModeCAR

/-! ## Part 2: `Spin(N, N)` vs `Pin^-(N, N)` Parity Closure & Geodesic Conjugation -/

section PinParityAndGeodesic

variable {A : Type*} [Ring A]

/-- Product of two odd-parity (`Pin^-`) elements commutes with parity `Γ` (`Spin` even sector). -/
theorem even_comm_of_odd_anticomm {Γ g₁ g₂ : A}
    (h₁ : Γ * g₁ = -g₁ * Γ) (h₂ : Γ * g₂ = -g₂ * Γ) :
    Γ * (g₁ * g₂) = (g₁ * g₂) * Γ := by
  calc
    Γ * (g₁ * g₂) = (Γ * g₁) * g₂ := by rw [mul_assoc]
    _ = (-g₁ * Γ) * g₂ := by rw [h₁]
    _ = -(g₁ * (Γ * g₂)) := by noncomm_ring
    _ = -(g₁ * (-g₂ * Γ)) := by rw [h₂]
    _ = (g₁ * g₂) * Γ := by noncomm_ring

/-- Even `Spin` sector closure under multiplication. -/
theorem spin_mul_closed {Γ u v : A}
    (hu : Γ * u = u * Γ) (hv : Γ * v = v * Γ) :
    Γ * (u * v) = (u * v) * Γ := by
  rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]

/-- Chart-free geodesic conjugation preserves projector idempotency `R² = R`. -/
theorem conj_idem (u : Aˣ) {R : A} (hR : R * R = R) :
    ((u : A) * R * ((u⁻¹ : Aˣ) : A)) * ((u : A) * R * ((u⁻¹ : Aˣ) : A)) =
      (u : A) * R * ((u⁻¹ : Aˣ) : A) := by
  have hinv : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := Units.inv_mul u
  calc
    ((u : A) * R * ((u⁻¹ : Aˣ) : A)) * ((u : A) * R * ((u⁻¹ : Aˣ) : A))
        = (u : A) * R * (((u⁻¹ : Aˣ) : A) * (u : A)) * R * ((u⁻¹ : Aˣ) : A) := by
          noncomm_ring
    _ = (u : A) * (R * R) * ((u⁻¹ : Aˣ) : A) := by rw [hinv, mul_one]; noncomm_ring
    _ = (u : A) * R * ((u⁻¹ : Aˣ) : A) := by rw [hR]

/-- Unitary geodesic conjugation preserves self-adjointness `star R = R`. -/
theorem conj_star_of_unitary [StarRing A] {u R : A} (hR : star R = R) :
    star (u * R * star u) = u * R * star u := by
  simp only [star_mul, star_star, hR, mul_assoc]

/-- Even `Spin` conjugation topologically locks parity symmetry `Γ R = R Γ`. -/
theorem conj_comm_parity (u : Aˣ) {Γ R : A}
    (hu : Γ * (u : A) = (u : A) * Γ) (hR : Γ * R = R * Γ) :
    Γ * ((u : A) * R * ((u⁻¹ : Aˣ) : A)) = ((u : A) * R * ((u⁻¹ : Aˣ) : A)) * Γ := by
  have hinv_left : ((u⁻¹ : Aˣ) : A) * Γ * (u : A) = Γ := by
    calc
      ((u⁻¹ : Aˣ) : A) * Γ * (u : A) = ((u⁻¹ : Aˣ) : A) * (Γ * (u : A)) := by rw [mul_assoc]
      _ = ((u⁻¹ : Aˣ) : A) * ((u : A) * Γ) := by rw [hu]
      _ = (((u⁻¹ : Aˣ) : A) * (u : A)) * Γ := by rw [← mul_assoc]
      _ = Γ := by rw [Units.inv_mul, one_mul]
  have hinv : Γ * ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * Γ := by
    calc
      Γ * ((u⁻¹ : Aˣ) : A) = (Γ * ((u⁻¹ : Aˣ) : A)) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
            rw [Units.mul_inv, mul_one]
      _ = Γ * (((u⁻¹ : Aˣ) : A) * (u : A)) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = Γ * 1 * ((u⁻¹ : Aˣ) : A) := by rw [Units.inv_mul]
      _ = ((((u⁻¹ : Aˣ) : A) * (u : A)) * Γ) * ((u⁻¹ : Aˣ) : A) := by
            rw [mul_one, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Aˣ) : A) * (Γ * (u : A)) * ((u⁻¹ : Aˣ) : A) := by rw [hu]; noncomm_ring
      _ = ((u⁻¹ : Aˣ) : A) * Γ * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by noncomm_ring
      _ = ((u⁻¹ : Aˣ) : A) * Γ := by rw [Units.mul_inv, mul_one]
  calc
    Γ * ((u : A) * R * ((u⁻¹ : Aˣ) : A))
        = (Γ * (u : A)) * R * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
    _ = ((u : A) * Γ) * R * ((u⁻¹ : Aˣ) : A) := by rw [hu]
    _ = (u : A) * (Γ * R) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
    _ = (u : A) * (R * Γ) * ((u⁻¹ : Aˣ) : A) := by rw [hR]
    _ = (u : A) * R * (Γ * ((u⁻¹ : Aˣ) : A)) := by noncomm_ring
    _ = (u : A) * R * (((u⁻¹ : Aˣ) : A) * Γ) := by rw [hinv]
    _ = ((u : A) * R * ((u⁻¹ : Aˣ) : A)) * Γ := by noncomm_ring

end PinParityAndGeodesic

/-! ## Part 3: Universal Kantor–Tanaka 5-Grading Quintic Identity -/

section KantorTanaka

open RecursivePeirceTowerFiveGrading.ThreePeircePartition

variable {A : Type*} [Ring A] (T : ThreePeircePartition A)

/-- Kantor–Tanaka grading element `H₅ = P₃ - P₁` of a 3-part Peirce partition. -/
def gradingH5 : A := T.P₃ - T.P₁

/-- Adjoint grading derivation `ad_{H₅}(X) = [H₅, X] = H₅ * X - X * H₅`. -/
def adH5 (X : A) : A := gradingH5 T * X - X * gradingH5 T

private lemma P₁_mul_P₁_mul (y : A) : T.P₁ * (T.P₁ * y) = T.P₁ * y := by rw [← mul_assoc, T.idem₁]
private lemma P₂_mul_P₂_mul (y : A) : T.P₂ * (T.P₂ * y) = T.P₂ * y := by rw [← mul_assoc, T.idem₂]
private lemma P₃_mul_P₃_mul (y : A) : T.P₃ * (T.P₃ * y) = T.P₃ * y := by rw [← mul_assoc, T.idem₃]
private lemma P₁_mul_P₂_mul (y : A) : T.P₁ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₁₂, zero_mul]
private lemma P₂_mul_P₁_mul (y : A) : T.P₂ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₂₁, zero_mul]
private lemma P₁_mul_P₃_mul (y : A) : T.P₁ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₁₃, zero_mul]
private lemma P₃_mul_P₁_mul (y : A) : T.P₃ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₃₁, zero_mul]
private lemma P₂_mul_P₃_mul (y : A) : T.P₂ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₂₃, zero_mul]
private lemma P₃_mul_P₂_mul (y : A) : T.P₃ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₃₂, zero_mul]

theorem adH5_add (X Y : A) : adH5 T (X + Y) = adH5 T X + adH5 T Y := by
  dsimp only [adH5]
  noncomm_ring

theorem adH5_sub (X Y : A) : adH5 T (X - Y) = adH5 T X - adH5 T Y := by
  dsimp only [adH5]
  noncomm_ring

theorem adH5_neg (X : A) : adH5 T (-X) = -adH5 T X := by
  dsimp only [adH5]
  noncomm_ring

theorem adH5_natMul (k : ℕ) (X : A) : adH5 T ((k : A) * X) = (k : A) * adH5 T X := by
  dsimp only [adH5]
  have hcomm : gradingH5 T * (k : A) = (k : A) * gradingH5 T :=
    (Nat.cast_comm k (gradingH5 T)).symm
  calc
    gradingH5 T * ((k : A) * X) - ((k : A) * X) * gradingH5 T
        = (gradingH5 T * (k : A)) * X - (k : A) * (X * gradingH5 T) := by noncomm_ring
    _ = (k : A) * (gradingH5 T * X - X * gradingH5 T) := by rw [hcomm]; noncomm_ring

private lemma adH5_two (X : A) : adH5 T (2 * X) = 2 * adH5 T X := by
  have h := adH5_natMul T 2 X
  simpa using h

theorem adH5_grade0 (X : A) : adH5 T (T.grade0 X) = 0 := by
  have hl : gradingH5 T * T.grade0 X = T.P₃ * X * T.P₃ - T.P₁ * X * T.P₁ := by
    dsimp only [gradingH5, grade0]
    calc
      (T.P₃ - T.P₁) * (T.P₁ * X * T.P₁ + T.P₂ * X * T.P₂ + T.P₃ * X * T.P₃)
          = (T.P₃ * T.P₁) * X * T.P₁ + (T.P₃ * T.P₂) * X * T.P₂ + (T.P₃ * T.P₃) * X * T.P₃ -
              (T.P₁ * T.P₁) * X * T.P₁ - (T.P₁ * T.P₂) * X * T.P₂ - (T.P₁ * T.P₃) * X * T.P₃ := by
            noncomm_ring
      _ = T.P₃ * X * T.P₃ - T.P₁ * X * T.P₁ := by
            rw [T.orth₃₁, T.orth₃₂, T.idem₃, T.idem₁, T.orth₁₂, T.orth₁₃]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  have hr : T.grade0 X * gradingH5 T = T.P₃ * X * T.P₃ - T.P₁ * X * T.P₁ := by
    dsimp only [gradingH5, grade0]
    calc
      (T.P₁ * X * T.P₁ + T.P₂ * X * T.P₂ + T.P₃ * X * T.P₃) * (T.P₃ - T.P₁)
          = T.P₁ * X * (T.P₁ * T.P₃) + T.P₂ * X * (T.P₂ * T.P₃) + T.P₃ * X * (T.P₃ * T.P₃) -
              T.P₁ * X * (T.P₁ * T.P₁) - T.P₂ * X * (T.P₂ * T.P₁) - T.P₃ * X * (T.P₃ * T.P₁) := by
            noncomm_ring
      _ = T.P₃ * X * T.P₃ - T.P₁ * X * T.P₁ := by
            rw [T.orth₁₃, T.orth₂₃, T.idem₃, T.idem₁, T.orth₂₁, T.orth₃₁]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  dsimp only [adH5]
  rw [hl, hr, sub_self]

theorem adH5_gradePos1 (X : A) : adH5 T (T.gradePos1 X) = T.gradePos1 X := by
  have hl : gradingH5 T * T.gradePos1 X = T.P₃ * X * T.P₂ := by
    dsimp only [gradingH5, gradePos1]
    calc
      (T.P₃ - T.P₁) * (T.P₂ * X * T.P₁ + T.P₃ * X * T.P₂)
          = (T.P₃ * T.P₂) * X * T.P₁ + (T.P₃ * T.P₃) * X * T.P₂ -
              (T.P₁ * T.P₂) * X * T.P₁ - (T.P₁ * T.P₃) * X * T.P₂ := by noncomm_ring
      _ = T.P₃ * X * T.P₂ := by
            rw [T.orth₃₂, T.idem₃, T.orth₁₂, T.orth₁₃]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  have hr : T.gradePos1 X * gradingH5 T = -(T.P₂ * X * T.P₁) := by
    dsimp only [gradingH5, gradePos1]
    calc
      (T.P₂ * X * T.P₁ + T.P₃ * X * T.P₂) * (T.P₃ - T.P₁)
          = T.P₂ * X * (T.P₁ * T.P₃) + T.P₃ * X * (T.P₂ * T.P₃) -
              T.P₂ * X * (T.P₁ * T.P₁) - T.P₃ * X * (T.P₂ * T.P₁) := by noncomm_ring
      _ = -(T.P₂ * X * T.P₁) := by
            rw [T.orth₁₃, T.orth₂₃, T.idem₁, T.orth₂₁]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  dsimp only [adH5]
  rw [hl, hr]
  dsimp only [gradePos1]
  abel

theorem adH5_gradeNeg1 (X : A) : adH5 T (T.gradeNeg1 X) = -T.gradeNeg1 X := by
  have hl : gradingH5 T * T.gradeNeg1 X = -(T.P₁ * X * T.P₂) := by
    dsimp only [gradingH5, gradeNeg1]
    calc
      (T.P₃ - T.P₁) * (T.P₁ * X * T.P₂ + T.P₂ * X * T.P₃)
          = (T.P₃ * T.P₁) * X * T.P₂ + (T.P₃ * T.P₂) * X * T.P₃ -
              (T.P₁ * T.P₁) * X * T.P₂ - (T.P₁ * T.P₂) * X * T.P₃ := by noncomm_ring
      _ = -(T.P₁ * X * T.P₂) := by
            rw [T.orth₃₁, T.orth₃₂, T.idem₁, T.orth₁₂]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  have hr : T.gradeNeg1 X * gradingH5 T = T.P₂ * X * T.P₃ := by
    dsimp only [gradingH5, gradeNeg1]
    calc
      (T.P₁ * X * T.P₂ + T.P₂ * X * T.P₃) * (T.P₃ - T.P₁)
          = T.P₁ * X * (T.P₂ * T.P₃) + T.P₂ * X * (T.P₃ * T.P₃) -
              T.P₁ * X * (T.P₂ * T.P₁) - T.P₂ * X * (T.P₃ * T.P₁) := by noncomm_ring
      _ = T.P₂ * X * T.P₃ := by
            rw [T.orth₂₃, T.idem₃, T.orth₂₁, T.orth₃₁]
            simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  dsimp only [adH5]
  rw [hl, hr]
  dsimp only [gradeNeg1]
  abel

theorem adH5_gradePos2 (X : A) : adH5 T (T.gradePos2 X) = 2 * T.gradePos2 X := by
  dsimp only [adH5, gradingH5, gradePos2]
  calc
    (T.P₃ - T.P₁) * (T.P₃ * X * T.P₁) - (T.P₃ * X * T.P₁) * (T.P₃ - T.P₁)
        = (T.P₃ * T.P₃) * X * T.P₁ - (T.P₁ * T.P₃) * X * T.P₁ -
            T.P₃ * X * (T.P₁ * T.P₃) + T.P₃ * X * (T.P₁ * T.P₁) := by noncomm_ring
    _ = 2 * (T.P₃ * X * T.P₁) := by
          rw [T.idem₃, T.orth₁₃, T.idem₁]
          noncomm_ring

theorem adH5_gradeNeg2 (X : A) : adH5 T (T.gradeNeg2 X) = -(2 * T.gradeNeg2 X) := by
  dsimp only [adH5, gradingH5, gradeNeg2]
  calc
    (T.P₃ - T.P₁) * (T.P₁ * X * T.P₃) - (T.P₁ * X * T.P₃) * (T.P₃ - T.P₁)
        = (T.P₃ * T.P₁) * X * T.P₃ - (T.P₁ * T.P₁) * X * T.P₃ -
            T.P₁ * X * (T.P₃ * T.P₃) + T.P₁ * X * (T.P₃ * T.P₁) := by noncomm_ring
    _ = -(2 * (T.P₁ * X * T.P₃)) := by
          rw [T.orth₃₁, T.idem₁, T.idem₃]
          noncomm_ring

private def kantorPoly (Y : A) : A :=
  adH5 T (adH5 T (adH5 T (adH5 T (adH5 T Y)))) -
    5 * adH5 T (adH5 T (adH5 T Y)) + 4 * adH5 T Y

private lemma adH5_zero : adH5 T (0 : A) = 0 := by
  dsimp only [adH5]
  simp only [mul_zero, zero_mul, sub_zero]

private lemma kantorPoly_add (X Y : A) :
    kantorPoly T (X + Y) = kantorPoly T X + kantorPoly T Y := by
  dsimp only [kantorPoly]
  simp only [adH5_add T]
  noncomm_ring

private lemma kantorPoly_grade0 (X : A) : kantorPoly T (T.grade0 X) = 0 := by
  dsimp only [kantorPoly]
  simp only [adH5_grade0 T, adH5_zero T, mul_zero, sub_zero, add_zero]

private lemma kantorPoly_gradePos1 (X : A) : kantorPoly T (T.gradePos1 X) = 0 := by
  dsimp only [kantorPoly]
  simp only [adH5_gradePos1 T]
  noncomm_ring

private lemma kantorPoly_gradeNeg1 (X : A) : kantorPoly T (T.gradeNeg1 X) = 0 := by
  dsimp only [kantorPoly]
  simp only [adH5_gradeNeg1 T, adH5_neg T]
  noncomm_ring

private lemma kantorPoly_gradePos2 (X : A) : kantorPoly T (T.gradePos2 X) = 0 := by
  dsimp only [kantorPoly]
  simp only [adH5_gradePos2 T, adH5_two T]
  noncomm_ring

private lemma kantorPoly_gradeNeg2 (X : A) : kantorPoly T (T.gradeNeg2 X) = 0 := by
  dsimp only [kantorPoly]
  simp only [adH5_gradeNeg2 T, adH5_neg T, adH5_two T]
  noncomm_ring

/-- **Exact Universal Kantor–Tanaka 5-Grading Minimal Polynomial Identity**:
For every 3-part orthogonal Peirce partition in `[Ring A]` and every `X : A`,
`ad_{H₅}⁵(X) - 5 ad_{H₅}³(X) + 4 ad_{H₅}(X) = 0`. -/
theorem kantor_tanaka_quintic (X : A) :
    adH5 T (adH5 T (adH5 T (adH5 T (adH5 T X)))) -
      5 * adH5 T (adH5 T (adH5 T X)) + 4 * adH5 T X = 0 := by
  change kantorPoly T X = 0
  rw [← T.fiveGrading_decomp X]
  simp only [kantorPoly_add T, kantorPoly_gradeNeg2 T, kantorPoly_gradeNeg1 T,
    kantorPoly_grade0 T, kantorPoly_gradePos1 T, kantorPoly_gradePos2 T, add_zero]

end KantorTanaka

end InfoGeometry.OperatorAlgebra.SplitCliffordPinParity
