/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Arithmetic.AdelicTensorMeasurement

/-- Two readings of the same input. A zero divisor in the coefficient
makes the second input only partially recoverable. -/
def readout {R : Type*} [CommRing R] (a : R) (x : R × R) : R × R :=
  (x.1, x.1 + a * x.2)

theorem readout_zero {R : Type*} [CommRing R] (a : R) (x : R × R) :
    readout a x = (0, 0) ↔ x.1 = 0 ∧ a * x.2 = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1 = 0 at h₁
    change x.1 + a * x.2 = 0 at h₂
    exact ⟨h₁, by simpa [h₁] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    simp [readout, h₁, h₂]

theorem readout_injective {K : Type*} [Field K] (a : K) (ha : a ≠ 0) :
    Function.Injective (readout a) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x.1 = y.1 at h₁
  change x.1 + a * x.2 = y.1 + a * y.2 at h₂
  rw [h₁] at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ ha (add_left_cancel h₂))

theorem readout_bad_prime {p : ℕ} (a : ZMod p) (ha : a = 0) (x y : ZMod p) :
    readout a (x, y) = (x, x) := by simp [readout, ha]

/-- At modulus 9, the two readings occupy precisely 27 of 81 pairs.
A finite exact check, not an asymptotic comparison theorem. -/
def modNineImage : Finset (ZMod 9 × ZMod 9) :=
  Finset.univ.image (readout (3 : ZMod 9))

set_option maxRecDepth 10000 in
theorem modNine_image_card : modNineImage.card = 27 := by
  decide

/-- Integer divisibility lowers to the determinant at every prime via
the appropriate residue-field homomorphism. -/
def readoutMatrix {R : Type*} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 1, a]

theorem det_readoutMatrix {R : Type*} [CommRing R] (a : R) :
    (readoutMatrix a).det = a := by
  simp [readoutMatrix, Matrix.det_fin_two]

theorem det_readout_modThree :
    (readoutMatrix (3 : ZMod 3)).det = 0 := by
  rw [det_readoutMatrix]
  decide

/-- The two-row Archimedean determinant bound is an exact Gram identity. -/
theorem gram_determinant_identity (a b c d : ℝ) :
    (a * a + b * b) * (c * c + d * d) = (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 := by ring

theorem determinant_squared_le_row_norms (a b c d : ℝ) :
    (a * d - b * c) ^ 2 ≤ (a * a + b * b) * (c * c + d * d) := by
  rw [gram_determinant_identity]
  linarith only [sq_nonneg (a * c + b * d)]

/-- Finite product-divisor comparison. The simultaneous divisibility
certificate must be supplied (it is not inferred from arbitrary local
rank losses). -/
theorem certified_divisor_budget (D q : ℕ) (hD : 0 < D) (hq : q ∣ D)
    (B : ℝ) (hB : (D : ℝ) ≤ B) : (q : ℝ) ≤ B := by
  exact le_trans (by exact_mod_cast Nat.le_of_dvd hD hq) hB

/-- Integral absolute determinant comparison plus Euclidean row bound. -/
theorem certified_squared_budget (a b c d : ℤ) (q : ℕ)
    (hD : 0 < (a * d - b * c).natAbs)
    (hq : q ∣ (a * d - b * c).natAbs)
    (habs : ((a * d - b * c).natAbs : ℝ) = |(a : ℝ) * d - (b : ℝ) * c|) :
    (q : ℝ) ^ 2 ≤
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
  have hle : q ≤ (a * d - b * c).natAbs := Nat.le_of_dvd hD hq
  have hle' : (q : ℝ) ≤ ((a * d - b * c).natAbs : ℝ) := by exact_mod_cast hle
  have hn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  rw [habs] at hle'
  calc
    (q : ℝ) ^ 2 ≤ |(a : ℝ) * d - (b : ℝ) * c| ^ 2 := by
      exact pow_le_pow_left₀ hn hle' 2
    _ = ((a : ℝ) * d - (b : ℝ) * c) ^ 2 := sq_abs _
    _ ≤ _ := by
      simpa only [pow_two] using determinant_squared_le_row_norms
        (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)

end InfoGeometry.Arithmetic.AdelicTensorMeasurement
