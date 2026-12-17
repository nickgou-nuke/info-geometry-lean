/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Dirac Clifford Square Root of Elliptic Diffusion, Takabayasi Spin Fierz Identity, and Fisher `√ρ` Linearization

This module formalizes the mathematical spine unifying Dirac's Clifford factorization,
Takabayasi spin-fluid vorticity, and Fisher–Rao probability square-root linearization:

1. **Noncommutative Pauli–Lichnerowicz Square (`pauliSlashOp_sq_lichnerowicz`)**:
   Over any unital ring `[Ring A]` with a central element `I_A` (`I_A * I_A = -1`),
   `(pauliSlashOp I_A π)² = diag(π₀² + π₁² + π₂²) + diag(I_A) * pauliSlashOp I_A (opCurl π)`,
   isolating the exact commutator curvature/vorticity `opCurl π = ![π₁π₂ - π₂π₁, ...]`.
   When the momentum components commute (`pauliSlashOp_sq_flat`), it collapses to pure Laplacian
   `diag(π₀² + π₁² + π₂²)`.
2. **Full `4×4` Noncommutative Dirac Operator Square Root (`diracOp4_sq`)**:
   Over `Fin 2 ⊕ Fin 2`, squares `diracOp4 I_A π m` to diagonal `m² + π₀² + π₁² + π₂²` plus
   the Lichnerowicz spin-curvature block when `m` commutes with `(π, I_A)`.
3. **Complex Pauli Algebra & Takabayasi Spin-Norm Fierz Identity (`takabayasi_spin_norm_sq`)**:
   Proves `(σ·u)(σ·v) = (u·v) I + i σ·(u × v)` (`pauliSlashC_mul`) and the exact Takabayasi
   hydrodynamic Fierz identity `S_x(ψ)² + S_y(ψ)² + S_z(ψ)² = ρ(ψ)²` for every 2-spinor `ψ`.
4. **Fisher–Rao Square-Root Linearization (`fisher_rao_sqrt_linearization`)**:
   For `ξ(x) = √(ρ(x))` (`0 < ρ x`), `4 (dξ/dx)² = (dρ/dx)² / ρ(x)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.DiracCliffordDiffusionTakabayasi

noncomputable section

section NoncommutativeDiracLichnerowicz

variable {A : Type*} [Ring A]

/-- Noncommutative `2×2` Pauli contraction `σ₀ π₀ + σ₁ π₁ + σ₂ π₂` with central imaginary
    unit `I_A` (`I_A * I_A = -1`), index ordering `(x, y, z) ↔ (0, 1, 2)`. -/
def pauliSlashOp (I_A : A) (π : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A :=
  !![π 2, π 0 - I_A * π 1;
     π 0 + I_A * π 1, -π 2]

/-- Operator commutator curl / vorticity vector `[πᵢ, πⱼ]` in `Fin 3 → A`. -/
def opCurl (π : Fin 3 → A) : Fin 3 → A :=
  ![π 1 * π 2 - π 2 * π 1, π 2 * π 0 - π 0 * π 2, π 0 * π 1 - π 1 * π 0]

/-- **Noncommutative Lichnerowicz–Pauli Curvature Formula** over `[Ring A]`:
    `(σ·π)² = (π₀² + π₁² + π₂²) I₂ + I_A (σ · [π × π])`. -/
theorem pauliSlashOp_sq_lichnerowicz (I_A : A) (hI_sq : I_A * I_A = -1)
    (hI_comm : ∀ x : A, x * I_A = I_A * x) (π : Fin 3 → A) :
    pauliSlashOp I_A π * pauliSlashOp I_A π =
      !![π 0 * π 0 + π 1 * π 1 + π 2 * π 2, 0;
         0, π 0 * π 0 + π 1 * π 1 + π 2 * π 2] +
        !![I_A, 0; 0, I_A] * pauliSlashOp I_A (opCurl π) := by
  have hc0 : π 0 * I_A = I_A * π 0 := hI_comm (π 0)
  have hc1 : π 1 * I_A = I_A * π 1 := hI_comm (π 1)
  have hc2 : π 2 * I_A = I_A * π 2 := hI_comm (π 2)
  ext i j
  match i, j with
  | 0, 0 =>
      simp only [pauliSlashOp, opCurl, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Fin.isValue, zero_mul, add_zero]
      calc
        π 2 * π 2 + (π 0 - I_A * π 1) * (π 0 + I_A * π 1)
          = π 0 * π 0 + (π 0 * (I_A * π 1) - I_A * (π 1 * π 0)) -
              (I_A * (π 1 * I_A)) * π 1 + π 2 * π 2 := by noncomm_ring
        _ = π 0 * π 0 + (I_A * (π 0 * π 1) - I_A * (π 1 * π 0)) -
              ((I_A * I_A) * π 1) * π 1 + π 2 * π 2 := by
            rw [← mul_assoc (π 0), hc0, hc1]; noncomm_ring
        _ = π 0 * π 0 + π 1 * π 1 + π 2 * π 2 + I_A * (π 0 * π 1 - π 1 * π 0) := by
            rw [hI_sq]
            noncomm_ring
  | 0, 1 =>
      simp only [pauliSlashOp, opCurl, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Fin.isValue, zero_add, zero_mul, add_zero]
      have hrhs : I_A * ((π 1 * π 2 - π 2 * π 1) - I_A * (π 2 * π 0 - π 0 * π 2)) =
          (π 2 * π 0 - π 0 * π 2) + I_A * (π 1 * π 2 - π 2 * π 1) := by
        rw [mul_sub, ← mul_assoc, hI_sq]
        noncomm_ring
      calc
        π 2 * (π 0 - I_A * π 1) + (π 0 - I_A * π 1) * -π 2
          = (π 2 * π 0 - π 0 * π 2) - (π 2 * I_A) * π 1 + I_A * (π 1 * π 2) := by
            noncomm_ring
        _ = (π 2 * π 0 - π 0 * π 2) + I_A * (π 1 * π 2 - π 2 * π 1) := by
            rw [hc2]
            noncomm_ring
        _ = I_A * ((π 1 * π 2 - π 2 * π 1) - I_A * (π 2 * π 0 - π 0 * π 2)) := hrhs.symm
  | 1, 0 =>
      simp only [pauliSlashOp, opCurl, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Fin.isValue, zero_add, zero_mul, add_zero]
      have hrhs : I_A * ((π 1 * π 2 - π 2 * π 1) + I_A * (π 2 * π 0 - π 0 * π 2)) =
          -(π 2 * π 0 - π 0 * π 2) + I_A * (π 1 * π 2 - π 2 * π 1) := by
        rw [mul_add, ← mul_assoc, hI_sq]
        noncomm_ring
      calc
        (π 0 + I_A * π 1) * π 2 + -π 2 * (π 0 + I_A * π 1)
          = -(π 2 * π 0 - π 0 * π 2) + I_A * (π 1 * π 2) - (π 2 * I_A) * π 1 := by
            noncomm_ring
        _ = -(π 2 * π 0 - π 0 * π 2) + I_A * (π 1 * π 2 - π 2 * π 1) := by
            rw [hc2]
            noncomm_ring
        _ = I_A * ((π 1 * π 2 - π 2 * π 1) + I_A * (π 2 * π 0 - π 0 * π 2)) := hrhs.symm
  | 1, 1 =>
      simp only [pauliSlashOp, opCurl, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Fin.isValue, zero_mul, zero_add]
      calc
        (π 0 + I_A * π 1) * (π 0 - I_A * π 1) + -π 2 * -π 2
          = π 0 * π 0 - (π 0 * I_A) * π 1 + I_A * (π 1 * π 0) -
              (I_A * (π 1 * I_A)) * π 1 + π 2 * π 2 := by noncomm_ring
        _ = π 0 * π 0 - I_A * (π 0 * π 1) + I_A * (π 1 * π 0) -
              ((I_A * I_A) * π 1) * π 1 + π 2 * π 2 := by
            rw [hc0, hc1]; noncomm_ring
        _ = π 0 * π 0 + π 1 * π 1 + π 2 * π 2 + I_A * -(π 0 * π 1 - π 1 * π 0) := by
            rw [hI_sq]
            noncomm_ring

theorem opCurl_zero_of_comm (π : Fin 3 → A)
    (h01 : π 0 * π 1 = π 1 * π 0)
    (h12 : π 1 * π 2 = π 2 * π 1)
    (h20 : π 2 * π 0 = π 0 * π 2) :
    opCurl π = 0 := by
  funext k
  match k with
  | 0 => simp [opCurl, h12]
  | 1 => simp [opCurl, h20]
  | 2 => simp [opCurl, h01]

theorem pauliSlashOp_sq_flat (I_A : A) (hI_sq : I_A * I_A = -1)
    (hI_comm : ∀ x : A, x * I_A = I_A * x) (π : Fin 3 → A)
    (h01 : π 0 * π 1 = π 1 * π 0)
    (h12 : π 1 * π 2 = π 2 * π 1)
    (h20 : π 2 * π 0 = π 0 * π 2) :
    pauliSlashOp I_A π * pauliSlashOp I_A π =
      !![π 0 * π 0 + π 1 * π 1 + π 2 * π 2, 0;
         0, π 0 * π 0 + π 1 * π 1 + π 2 * π 2] := by
  rw [pauliSlashOp_sq_lichnerowicz I_A hI_sq hI_comm π, opCurl_zero_of_comm π h01 h12 h20]
  have hzero : pauliSlashOp I_A (0 : Fin 3 → A) = 0 := by
    ext i j
    match i, j with
    | 0, 0 => simp [pauliSlashOp]
    | 0, 1 => simp [pauliSlashOp]
    | 1, 0 => simp [pauliSlashOp]
    | 1, 1 => simp [pauliSlashOp]
  rw [hzero, mul_zero, add_zero]

/-- `4×4` Dirac operator `β m + α · π` in Pauli–Dirac block form over `[Ring A]`. -/
def diracOp4 (I_A : A) (π : Fin 3 → A) (m : A) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks !![m, 0; 0, m] (pauliSlashOp I_A π) (pauliSlashOp I_A π) !![-m, 0; 0, -m]

/-- Exact `4×4` Dirac operator square root identity: off-diagonal blocks vanish whenever `m`
    commutes with `(π, I_A)` and diagonal blocks equal `m² I₂ + (σ·π)²`. -/
theorem diracOp4_sq (I_A : A) (hI_sq : I_A * I_A = -1)
    (hI_comm : ∀ x : A, x * I_A = I_A * x) (π : Fin 3 → A) (m : A)
    (hmπ : ∀ k : Fin 3, m * π k = π k * m) :
    let D2 :=
      !![m * m + π 0 * π 0 + π 1 * π 1 + π 2 * π 2, 0;
         0, m * m + π 0 * π 0 + π 1 * π 1 + π 2 * π 2] +
        !![I_A, 0; 0, I_A] * pauliSlashOp I_A (opCurl π)
    diracOp4 I_A π m * diracOp4 I_A π m = Matrix.fromBlocks D2 0 0 D2 := by
  intro D2
  have hMS : !![m, 0; 0, m] * pauliSlashOp I_A π = pauliSlashOp I_A π * !![m, 0; 0, m] := by
    ext i j
    match i, j with
    | 0, 0 => simp [pauliSlashOp, hmπ 2]
    | 0, 1 =>
        simp only [pauliSlashOp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, add_zero, mul_zero, zero_add]
        rw [mul_sub, sub_mul, hmπ 0, ← mul_assoc m I_A (π 1), hI_comm m,
          mul_assoc I_A m (π 1), hmπ 1, mul_assoc I_A (π 1) m]
    | 1, 0 =>
        simp only [pauliSlashOp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, add_zero, mul_zero, zero_add]
        rw [mul_add, add_mul, hmπ 0, ← mul_assoc m I_A (π 1), hI_comm m,
          mul_assoc I_A m (π 1), hmπ 1, mul_assoc I_A (π 1) m]
    | 1, 1 => simp [pauliSlashOp, hmπ 2]
  have hnegM : !![(-m : A), 0; 0, -m] = -(!![m, 0; 0, m]) := by
    ext i j
    match i, j with
    | 0, 0 => simp
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => simp
  have hM2 : !![m, 0; 0, m] * !![m, 0; 0, m] = !![m * m, 0; 0, m * m] := by
    ext i j
    match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hD2_eq : !![m, 0; 0, m] * !![m, 0; 0, m] + pauliSlashOp I_A π * pauliSlashOp I_A π = D2 := by
    rw [hM2, pauliSlashOp_sq_lichnerowicz I_A hI_sq hI_comm π, ← add_assoc]
    congr 1
    ext i j
    match i, j with
    | 0, 0 => simp [add_assoc]
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => simp [add_assoc]
  unfold diracOp4
  rw [Matrix.fromBlocks_multiply, hnegM]
  simp only [neg_mul, mul_neg, neg_neg, hMS, add_neg_cancel]
  rw [add_comm (pauliSlashOp I_A π * pauliSlashOp I_A π), hD2_eq]

end NoncommutativeDiracLichnerowicz

section ComplexPauliTakabayasi

/-- Complex `2×2` Pauli contraction `σ · u`. -/
def pauliSlashC (u : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliSlashOp Complex.I u

/-- Complex 3D cross product `u × v`. -/
def cross3C (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Standard complex Pauli vector product `(σ·u)(σ·v) = (u·v) I + i σ·(u × v)`. -/
theorem pauliSlashC_mul (u v : Fin 3 → ℂ) :
    pauliSlashC u * pauliSlashC v =
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • pauliSlashC (cross3C u v) := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [pauliSlashC, pauliSlashOp, cross3C, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
  | 0, 1 =>
      simp [pauliSlashC, pauliSlashOp, cross3C, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
      ring
  | 1, 0 =>
      simp [pauliSlashC, pauliSlashOp, cross3C, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
      ring
  | 1, 1 =>
      simp [pauliSlashC, pauliSlashOp, cross3C, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]

/-- Spinor density `ρ(ψ) = ψ₀* ψ₀ + ψ₁* ψ₁`. -/
def spinorDensity (ψ : Fin 2 → ℂ) : ℂ :=
  star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1

/-- Takabayasi spin vector x-component `ψ† σ₁ ψ`. -/
def takabayasiSx (ψ : Fin 2 → ℂ) : ℂ :=
  star (ψ 0) * ψ 1 + star (ψ 1) * ψ 0

/-- Takabayasi spin vector y-component `ψ† σ₂ ψ`. -/
def takabayasiSy (ψ : Fin 2 → ℂ) : ℂ :=
  -Complex.I * (star (ψ 0) * ψ 1) + Complex.I * (star (ψ 1) * ψ 0)

/-- Takabayasi spin vector z-component `ψ† σ₃ ψ`. -/
def takabayasiSz (ψ : Fin 2 → ℂ) : ℂ :=
  star (ψ 0) * ψ 0 - star (ψ 1) * ψ 1

/-- **Takabayasi Spin-Norm Fierz Identity**: for every 2-component spinor `ψ`,
    `S_x(ψ)² + S_y(ψ)² + S_z(ψ)² = ρ(ψ)²`. -/
theorem takabayasi_spin_norm_sq (ψ : Fin 2 → ℂ) :
    (takabayasiSx ψ) ^ 2 + (takabayasiSy ψ) ^ 2 + (takabayasiSz ψ) ^ 2 =
      (spinorDensity ψ) ^ 2 := by
  unfold takabayasiSx takabayasiSy takabayasiSz spinorDensity
  ring_nf
  simp [Complex.I_sq]

end ComplexPauliTakabayasi

section FisherRaoSqrtLinearization

/-- **Fisher–Rao Flat-Sphere Linearization (`ξ = √ρ`)**:
    For any differentiable positive density `0 < ρ x`,
    `4 (d(√ρ)/dx)² = (dρ/dx)² / ρ(x)`. -/
theorem fisher_rao_sqrt_linearization (ρ : ℝ → ℝ) (x : ℝ)
    (hdiff : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    4 * (deriv (fun t => Real.sqrt (ρ t)) x) ^ 2 = (deriv ρ x) ^ 2 / ρ x := by
  have hd : HasDerivAt (fun t => Real.sqrt (ρ t))
      (deriv ρ x / (2 * Real.sqrt (ρ x))) x :=
    hdiff.hasDerivAt.sqrt (ne_of_gt hpos)
  have hsq : Real.sqrt (ρ x) ^ 2 = ρ x := Real.sq_sqrt (le_of_lt hpos)
  rw [hd.deriv, div_pow, mul_pow, hsq]
  field_simp [ne_of_gt hpos]
  ring

end FisherRaoSqrtLinearization

end

end InfoGeometry.Physics.DiracCliffordDiffusionTakabayasi
