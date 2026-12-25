/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import InfoGeometry.Topology.MobiusGeometry
import InfoGeometry.QuantumGeometry.Projective.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sheet DeWitt–Peirce Split, Bloch–Peirce Projectors, and Projective Ray Invariance

This module bridges the complex-analytic Majorana/logarithmic monodromy layer
(`PuncturedCelestialDeRhamMonodromy`), the noncommutative `ChiralPeirceSystem`
(`DeWittPeirceSuperalgebra`), homogeneous `CP1` coordinates (`MobiusGeometry`),
and the `U(1)` quotient `ProjectiveSpace H` (`QuantumGeometry.Projective.Quotient`):

1. **Two-Sheet Swap `ChiralPeirceSystem` on `M₂(ℂ)`**:
   - `twoSheetSwapChiralPeirce` realizes the sheet-diagonal Peirce split
     `PL = !![1, 0; 0, 0]`, `PR = !![0, 0; 0, 1]` on `Matrix (Fin 2) (Fin 2) ℂ`,
     intertwined by the sheet-exchange involution `twoSheetSwapMat = !![0, 1; 1, 0]`.
   - `matrix2_complex_noncomm_witness` supplies the explicit `M₂(ℂ)` noncommutativity
     witness `∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X`.
2. **Bloch–Peirce Projectors on `ℂ` and `CP1`**:
   - Affine `blochPeircePlus z`, `blochPeirceMinus z` and homogeneous `blochPeircePlusHom`,
     `blochPeirceMinusHom`, `blochPeircePlusCP1`, `blochPeirceMinusCP1`.
   - `blochPeirce_laws` and `blochPeirceChiralSystem`: `P₊² = P₊`, `P₋² = P₋`,
     `P₊ P₋ = 0`, `P₊ + P₋ = 1`, `P₊ᴴ = P₊`, `P₋ᴴ = P₋`.
   - `blochPeirce_grading_eq_pauli`: exact Pauli decomposition
     `P₊(z) - P₋(z) = n_x σ_x + n_y σ_y + n_z σ_z` with stereographic Bloch coordinates.
   - `blochPeirce_cp1_equiv_invariant`: invariance under `CP1.equiv`.
3. **Projective-Ray Invariance of Logarithmic Derivatives**:
   - `rayNormalizedState` embeds any nonzero state `ψ : H` into `NormalizedState H`,
     inducing `toProjective (rayNormalizedState ψ hψ) : ProjectiveSpace H`.
   - `projectiveRayLogDeriv` and `projectiveSpace_ray_logDeriv_invariant` over
     `H = EuclideanSpace ℂ (Fin (n + 1))` prove that for any homogeneous degree-`1`
     functional `P : H → ℂ → ℂ` (`P (c • ψ) z = c * P ψ z`), `logDeriv (P ψ)` depends
     only on the projective ray `toProjective (rayNormalizedState ψ hψ)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebra.TwoSheetDeWittPeirceProjectiveBridge

open Complex Matrix
open scoped ComplexConjugate Matrix InnerProductSpace
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
open InfoGeometry.QuantumGeometry.Projective

section TwoSheetSwapPeirce

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Sheet-exchange involution `σ_x` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def twoSheetSwapMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Canonical two-sheet DeWitt–Peirce system on `Matrix (Fin 2) (Fin 2) ℂ`
with sheet projectors `P_L = diag(1, 0)` and `P_R = diag(0, 1)`. -/
@[instance_reducible]
def twoSheetSwapChiralPeirce : ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) ℂ) where
  PL := !![1, 0; 0, 0]
  PR := !![0, 0; 0, 1]
  h_PL_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_PR_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_sum := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  h_PL_PR := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma twoSheetSwapChiralPeirce_PL :
    twoSheetSwapChiralPeirce.PL = !![(1 : ℂ), 0; 0, 0] := rfl

lemma twoSheetSwapChiralPeirce_PR :
    twoSheetSwapChiralPeirce.PR = !![(0 : ℂ), 0; 0, 1] := rfl

theorem twoSheetSwapMat_sq : twoSheetSwapMat * twoSheetSwapMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoSheetSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem twoSheetSwapMat_hermitian : twoSheetSwapMatᴴ = twoSheetSwapMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoSheetSwapMat, Matrix.conjTranspose_apply]

theorem twoSheetSwapMat_conj_PL :
    twoSheetSwapMat * twoSheetSwapChiralPeirce.PL * twoSheetSwapMat =
      twoSheetSwapChiralPeirce.PR := by
  rw [twoSheetSwapChiralPeirce_PL, twoSheetSwapChiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoSheetSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem twoSheetSwapMat_conj_PR :
    twoSheetSwapMat * twoSheetSwapChiralPeirce.PR * twoSheetSwapMat =
      twoSheetSwapChiralPeirce.PL := by
  rw [twoSheetSwapChiralPeirce_PL, twoSheetSwapChiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoSheetSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem twoSheetSwapMat_anticomm_G :
    let G0 := G (S := twoSheetSwapChiralPeirce)
    twoSheetSwapMat * G0 + G0 * twoSheetSwapMat = 0 := by
  intro G0
  dsimp [G0, G]
  rw [twoSheetSwapChiralPeirce_PL, twoSheetSwapChiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoSheetSwapMat]

theorem twoSheetSwap_body_soul_bivector (X : Matrix (Fin 2) (Fin 2) ℂ) :
    letI := twoSheetSwapChiralPeirce
    let G0 := G (A := Matrix (Fin 2) (Fin 2) ℂ)
    comm G0 twoSheetSwapMat = (2 : Matrix (Fin 2) (Fin 2) ℂ) * (G0 * twoSheetSwapMat) ∧
    body ((G0 * twoSheetSwapMat) * body X * (twoSheetSwapMat * G0)) =
      (G0 * twoSheetSwapMat) * body X * (twoSheetSwapMat * G0) ∧
    soul ((G0 * twoSheetSwapMat) * soul X * (twoSheetSwapMat * G0)) =
      (G0 * twoSheetSwapMat) * soul X * (twoSheetSwapMat * G0) := by
  let _ := twoSheetSwapChiralPeirce
  have hAnti : G (S := twoSheetSwapChiralPeirce) * twoSheetSwapMat +
      twoSheetSwapMat * G (S := twoSheetSwapChiralPeirce) = 0 := by
    rw [add_comm]
    exact twoSheetSwapMat_anticomm_G
  refine ⟨(@bivector_from_noncomm_obstruction _ _ twoSheetSwapChiralPeirce
    twoSheetSwapMat hAnti).1, ?_⟩
  exact @bivector_preserves_body_and_soul _ _ twoSheetSwapChiralPeirce
    twoSheetSwapMat twoSheetSwapMat twoSheetSwapMat_sq twoSheetSwapMat_sq
    twoSheetSwapMat_conj_PL X

end TwoSheetSwapPeirce

section BlochPeirceProjectors

/-- Pauli `σ_x` matrix on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def blochPauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli `σ_y` matrix on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def blochPauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ_z` matrix on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def blochPauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

private lemma one_add_normSq_pos_real (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

private lemma one_add_normSq_complex_ne_zero (z : ℂ) :
    (1 + Complex.normSq z : ℂ) ≠ 0 := by
  exact_mod_cast (one_add_normSq_pos_real z).ne'

private lemma normSq_add_pos_of_ne {z₁ z₂ : ℂ} (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    0 < Complex.normSq z₁ + Complex.normSq z₂ := by
  rcases hz with h1 | h2
  · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg z₂]
  · linarith [Complex.normSq_nonneg z₁, Complex.normSq_pos.mpr h2]

private lemma normSq_add_complex_ne_zero {z₁ z₂ : ℂ} (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    (Complex.normSq z₁ + Complex.normSq z₂ : ℂ) ≠ 0 := by
  exact_mod_cast (normSq_add_pos_of_ne hz).ne'

/-- Affine rank-1 Bloch–Peirce projector `P₊(z)` on `ℂ`. -/
def blochPeircePlus (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + Complex.normSq z : ℂ)⁻¹) •
    !![1, star z; z, (Complex.normSq z : ℂ)]

/-- Complementary affine Bloch–Peirce projector `P₋(z) = I₂ - P₊(z)` on `ℂ`. -/
def blochPeirceMinus (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + Complex.normSq z : ℂ)⁻¹) •
    !![(Complex.normSq z : ℂ), -star z; -z, 1]

/-- Homogeneous Bloch–Peirce projector `P₊(z₁, z₂)` on `ℂ × ℂ`. -/
def blochPeircePlusHom (v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Complex.normSq v.1 + Complex.normSq v.2 : ℂ)⁻¹) •
    !![(Complex.normSq v.2 : ℂ), v.2 * star v.1; star v.2 * v.1, (Complex.normSq v.1 : ℂ)]

/-- Complementary homogeneous Bloch–Peirce projector `P₋(z₁, z₂)` on `ℂ × ℂ`. -/
def blochPeirceMinusHom (v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Complex.normSq v.1 + Complex.normSq v.2 : ℂ)⁻¹) •
    !![(Complex.normSq v.1 : ℂ), -(v.2 * star v.1); -(star v.2 * v.1), (Complex.normSq v.2 : ℂ)]

/-- Homogeneous Bloch–Peirce projector `P₊([z₁ : z₂])` on `CP1`. -/
def blochPeircePlusCP1 (p : InfoGeometry.CP1) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochPeircePlusHom (p.z1, p.z2)

/-- Complementary homogeneous Bloch–Peirce projector `P₋([z₁ : z₂])` on `CP1`. -/
def blochPeirceMinusCP1 (p : InfoGeometry.CP1) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochPeirceMinusHom (p.z1, p.z2)

private lemma mul_conj_eq_normSq (z : ℂ) :
    z * starRingEnd ℂ z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

private lemma conj_mul_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma cancel_normSq_mul {l d a : ℂ} (hl : l ≠ 0) (hd : d ≠ 0) :
    (l * d)⁻¹ * (l * a) = d⁻¹ * a := by
  field_simp [hl, hd]

theorem blochPeircePlus_sq (z : ℂ) :
    blochPeircePlus z * blochPeircePlus z = blochPeircePlus z := by
  have hd : (1 + Complex.normSq z : ℂ) ≠ 0 := one_add_normSq_complex_ne_zero z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeircePlus, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hd]
    rw [conj_mul_eq_normSq]
  · field_simp [hd]
  · field_simp [hd]
  · field_simp [hd]
    rw [mul_conj_eq_normSq]
    ring

theorem blochPeirceMinus_sq (z : ℂ) :
    blochPeirceMinus z * blochPeirceMinus z = blochPeirceMinus z := by
  have hd : (1 + Complex.normSq z : ℂ) ≠ 0 := one_add_normSq_complex_ne_zero z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeirceMinus, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hd]
    rw [conj_mul_eq_normSq]
    ring
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring
  · field_simp [hd]
    rw [mul_conj_eq_normSq]
    ring

theorem blochPeircePlus_add_minus (z : ℂ) :
    blochPeircePlus z + blochPeirceMinus z = 1 := by
  have hd : (1 + Complex.normSq z : ℂ) ≠ 0 := one_add_normSq_complex_ne_zero z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeircePlus, blochPeirceMinus, Matrix.add_apply]
  · field_simp [hd]
  · field_simp [hd]
    ring

theorem blochPeircePlus_mul_minus (z : ℂ) :
    blochPeircePlus z * blochPeirceMinus z = 0 := by
  have hd : (1 + Complex.normSq z : ℂ) ≠ 0 := one_add_normSq_complex_ne_zero z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeircePlus, blochPeirceMinus, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hd]
    rw [conj_mul_eq_normSq]
    ring
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring
  · field_simp [hd]
    rw [mul_conj_eq_normSq]
    ring

theorem blochPeircePlus_hermitian (z : ℂ) :
    (blochPeircePlus z)ᴴ = blochPeircePlus z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeircePlus, Matrix.conjTranspose_apply, Complex.conj_ofReal]

theorem blochPeirceMinus_hermitian (z : ℂ) :
    (blochPeirceMinus z)ᴴ = blochPeirceMinus z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeirceMinus, Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- The affine Bloch–Peirce projectors `(P₊(z), P₋(z))` form a `ChiralPeirceSystem`
on `Matrix (Fin 2) (Fin 2) ℂ` for every `z : ℂ`. -/
@[instance_reducible]
def blochPeirceChiralSystem (z : ℂ) :
    ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) ℂ) where
  PL := blochPeircePlus z
  PR := blochPeirceMinus z
  h_PL_sq := blochPeircePlus_sq z
  h_PR_sq := blochPeirceMinus_sq z
  h_sum := blochPeircePlus_add_minus z
  h_PL_PR := blochPeircePlus_mul_minus z

/-- Complete DeWitt–Peirce and Hermitian projector laws for `blochPeircePlus z` and
`blochPeirceMinus z`. -/
theorem blochPeirce_laws (z : ℂ) :
    blochPeircePlus z * blochPeircePlus z = blochPeircePlus z ∧
    blochPeirceMinus z * blochPeirceMinus z = blochPeirceMinus z ∧
    blochPeircePlus z * blochPeirceMinus z = 0 ∧
    blochPeircePlus z + blochPeirceMinus z = 1 ∧
    (blochPeircePlus z)ᴴ = blochPeircePlus z ∧
    (blochPeirceMinus z)ᴴ = blochPeirceMinus z :=
  ⟨blochPeircePlus_sq z, blochPeirceMinus_sq z, blochPeircePlus_mul_minus z,
    blochPeircePlus_add_minus z, blochPeircePlus_hermitian z, blochPeirceMinus_hermitian z⟩

/-- **Exact Bloch–Peirce Pauli Grading Identity**:
`P₊(z) - P₋(z) = n_x σ_x + n_y σ_y + n_z σ_z` for the stereographic Bloch vector
`n(z) = (2 Re z, 2 Im z, 1 - |z|²) / (1 + |z|²)`. -/
theorem blochPeirce_grading_eq_pauli (z : ℂ) :
    let denom : ℝ := 1 + Complex.normSq z
    let nx : ℝ := 2 * z.re / denom
    let ny : ℝ := 2 * z.im / denom
    let nz : ℝ := (1 - Complex.normSq z) / denom
    blochPeircePlus z - blochPeirceMinus z =
      (nx : ℂ) • blochPauliX + (ny : ℂ) • blochPauliY + (nz : ℂ) • blochPauliZ := by
  intro denom nx ny nz
  have hd : (1 + Complex.normSq z : ℂ) ≠ 0 := one_add_normSq_complex_ne_zero z
  have hconj : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hreim : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochPeircePlus, blochPeirceMinus, blochPauliX, blochPauliY, blochPauliZ,
      denom, nx, ny, nz]
  · field_simp [hd]
  · field_simp [hd]
    nth_rw 1 [hconj]
    ring
  · field_simp [hd]
    nth_rw 1 [hreim]
    ring
  · field_simp [hd]
    ring

theorem blochPeircePlusHom_smul {v : ℂ × ℂ} (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) {lam : ℂ} (hlam : lam ≠ 0) :
    blochPeircePlusHom (lam * v.1, lam * v.2) = blochPeircePlusHom v := by
  have hd : (Complex.normSq v.1 + Complex.normSq v.2 : ℂ) ≠ 0 :=
    normSq_add_complex_ne_zero hv
  have hl_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam
  have hl_ne : (Complex.normSq lam : ℂ) ≠ 0 := by exact_mod_cast hl_pos.ne'
  have hcross1 :
      lam * v.2 * (starRingEnd ℂ lam * starRingEnd ℂ v.1) =
        (Complex.normSq lam : ℂ) * (v.2 * starRingEnd ℂ v.1) := by
    calc
      lam * v.2 * (starRingEnd ℂ lam * starRingEnd ℂ v.1)
          = (lam * starRingEnd ℂ lam) * (v.2 * starRingEnd ℂ v.1) := by ring
      _ = (Complex.normSq lam : ℂ) * (v.2 * starRingEnd ℂ v.1) := by rw [mul_conj_eq_normSq]
  have hcross2 :
      starRingEnd ℂ lam * starRingEnd ℂ v.2 * (lam * v.1) =
        (Complex.normSq lam : ℂ) * (starRingEnd ℂ v.2 * v.1) := by
    calc
      starRingEnd ℂ lam * starRingEnd ℂ v.2 * (lam * v.1)
          = (starRingEnd ℂ lam * lam) * (starRingEnd ℂ v.2 * v.1) := by ring
      _ = (Complex.normSq lam : ℂ) * (starRingEnd ℂ v.2 * v.1) := by rw [conj_mul_eq_normSq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochPeircePlusHom] <;> rw [← mul_add]
  · exact cancel_normSq_mul hl_ne hd
  · rw [hcross1]
    exact cancel_normSq_mul hl_ne hd
  · rw [hcross2]
    exact cancel_normSq_mul hl_ne hd
  · exact cancel_normSq_mul hl_ne hd

theorem blochPeirceMinusHom_smul {v : ℂ × ℂ} (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) {lam : ℂ} (hlam : lam ≠ 0) :
    blochPeirceMinusHom (lam * v.1, lam * v.2) = blochPeirceMinusHom v := by
  have hd : (Complex.normSq v.1 + Complex.normSq v.2 : ℂ) ≠ 0 :=
    normSq_add_complex_ne_zero hv
  have hl_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam
  have hl_ne : (Complex.normSq lam : ℂ) ≠ 0 := by exact_mod_cast hl_pos.ne'
  have hcross1 :
      lam * v.2 * (starRingEnd ℂ lam * starRingEnd ℂ v.1) =
        (Complex.normSq lam : ℂ) * (v.2 * starRingEnd ℂ v.1) := by
    calc
      lam * v.2 * (starRingEnd ℂ lam * starRingEnd ℂ v.1)
          = (lam * starRingEnd ℂ lam) * (v.2 * starRingEnd ℂ v.1) := by ring
      _ = (Complex.normSq lam : ℂ) * (v.2 * starRingEnd ℂ v.1) := by rw [mul_conj_eq_normSq]
  have hcross2 :
      starRingEnd ℂ lam * starRingEnd ℂ v.2 * (lam * v.1) =
        (Complex.normSq lam : ℂ) * (starRingEnd ℂ v.2 * v.1) := by
    calc
      starRingEnd ℂ lam * starRingEnd ℂ v.2 * (lam * v.1)
          = (starRingEnd ℂ lam * lam) * (starRingEnd ℂ v.2 * v.1) := by ring
      _ = (Complex.normSq lam : ℂ) * (starRingEnd ℂ v.2 * v.1) := by rw [conj_mul_eq_normSq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochPeirceMinusHom] <;> rw [← mul_add]
  · exact cancel_normSq_mul hl_ne hd
  · rw [hcross1]
    exact cancel_normSq_mul hl_ne hd
  · rw [hcross2]
    exact cancel_normSq_mul hl_ne hd
  · exact cancel_normSq_mul hl_ne hd

/-- Both homogeneous Bloch–Peirce projectors `P₊` and `P₋` are invariant under
`CP1.equiv` projective equivalence. -/
theorem blochPeirce_cp1_equiv_invariant {p q : InfoGeometry.CP1}
    (hpq : InfoGeometry.CP1.equiv p q) :
    blochPeircePlusCP1 p = blochPeircePlusCP1 q ∧
      blochPeirceMinusCP1 p = blochPeirceMinusCP1 q := by
  rcases hpq with ⟨lam, hlam, hz1, hz2⟩
  have hp_pair : (p.z1, p.z2) = (lam * q.z1, lam * q.z2) := Prod.ext hz1 hz2
  refine ⟨?_, ?_⟩
  · unfold blochPeircePlusCP1
    rw [hp_pair]
    exact blochPeircePlusHom_smul (v := (q.z1, q.z2)) q.not_both_zero hlam
  · unfold blochPeirceMinusCP1
    rw [hp_pair]
    exact blochPeirceMinusHom_smul (v := (q.z1, q.z2)) q.not_both_zero hlam

/-- On the finite chart `p.z2 ≠ 0`, `blochPeircePlusCP1 p` and `blochPeirceMinusCP1 p`
equal the affine `blochPeircePlus (p.z1 / p.z2)` and `blochPeirceMinus (p.z1 / p.z2)`. -/
theorem blochPeirceCP1_eq_affine (p : InfoGeometry.CP1) (hz2 : p.z2 ≠ 0) :
    blochPeircePlusCP1 p = blochPeircePlus (p.z1 / p.z2) ∧
      blochPeirceMinusCP1 p = blochPeirceMinus (p.z1 / p.z2) := by
  let q : InfoGeometry.CP1 :=
    { z1 := p.z1 / p.z2
      z2 := 1
      not_both_zero := Or.inr one_ne_zero }
  have hpq : InfoGeometry.CP1.equiv p q := by
    refine ⟨p.z2, hz2, ?_, ?_⟩
    · simp [q, mul_div_cancel₀ p.z1 hz2]
    · simp [q]
  have hinv := blochPeirce_cp1_equiv_invariant hpq
  have hq_plus : blochPeircePlusCP1 q = blochPeircePlus (p.z1 / p.z2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochPeircePlusCP1, blochPeircePlusHom, blochPeircePlus, q, add_comm]
  have hq_minus : blochPeirceMinusCP1 q = blochPeirceMinus (p.z1 / p.z2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochPeirceMinusCP1, blochPeirceMinusHom, blochPeirceMinus, q, add_comm]
  exact ⟨hinv.1.trans hq_plus, hinv.2.trans hq_minus⟩

/-- At the South Pole `p.z2 = 0` (`∞` on `CP1`), `P₊ = diag(0, 1)`, `P₋ = diag(1, 0)`,
and `P₊ - P₋ = -σ_z`. -/
theorem blochPeirceCP1_at_infty (p : InfoGeometry.CP1) (hz2 : p.z2 = 0) :
    blochPeircePlusCP1 p = !![0, 0; 0, 1] ∧
      blochPeirceMinusCP1 p = !![1, 0; 0, 0] ∧
      blochPeircePlusCP1 p - blochPeirceMinusCP1 p = -blochPauliZ := by
  have hz1 : p.z1 ≠ 0 := p.not_both_zero.resolve_right (not_not.mpr hz2)
  have hns : (Complex.normSq p.z1 : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hz1).ne'
  have hplus : blochPeircePlusCP1 p = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochPeircePlusCP1, blochPeircePlusHom, hz2, hns]
  have hminus : blochPeirceMinusCP1 p = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochPeirceMinusCP1, blochPeirceMinusHom, hz2, hns]
  refine ⟨hplus, hminus, ?_⟩
  rw [hplus, hminus]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochPauliZ]

private lemma blochPeirceHom_sq_and_ortho (v : ℂ × ℂ) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    blochPeircePlusHom v * blochPeircePlusHom v = blochPeircePlusHom v ∧
    blochPeirceMinusHom v * blochPeirceMinusHom v = blochPeirceMinusHom v ∧
    blochPeircePlusHom v * blochPeirceMinusHom v = 0 ∧
    blochPeircePlusHom v + blochPeirceMinusHom v = 1 ∧
    (blochPeircePlusHom v)ᴴ = blochPeircePlusHom v ∧
    (blochPeirceMinusHom v)ᴴ = blochPeirceMinusHom v := by
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := hv.resolve_right (not_not.mpr hv2)
    have hns : (Complex.normSq v.1 : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.mpr hv1).ne'
    have hplus : blochPeircePlusHom v = !![0, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blochPeircePlusHom, hv2, hns]
    have hminus : blochPeirceMinusHom v = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blochPeirceMinusHom, hv2, hns]
    rw [hplus, hminus]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · let p : InfoGeometry.CP1 := { z1 := v.1, z2 := v.2, not_both_zero := hv }
    obtain ⟨hp, hm⟩ := blochPeirceCP1_eq_affine p hv2
    change blochPeircePlusHom v = blochPeircePlus (v.1 / v.2) at hp
    change blochPeirceMinusHom v = blochPeirceMinus (v.1 / v.2) at hm
    rw [hp, hm]
    exact blochPeirce_laws (v.1 / v.2)

/-- The homogeneous Bloch–Peirce projectors `(P₊(p), P₋(p))` form a `ChiralPeirceSystem`
on `Matrix (Fin 2) (Fin 2) ℂ` for every `p : CP1`. -/
@[instance_reducible]
def blochPeirceCP1ChiralSystem (p : InfoGeometry.CP1) :
    ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) ℂ) where
  PL := blochPeircePlusCP1 p
  PR := blochPeirceMinusCP1 p
  h_PL_sq := (blochPeirceHom_sq_and_ortho (p.z1, p.z2) p.not_both_zero).1
  h_PR_sq := (blochPeirceHom_sq_and_ortho (p.z1, p.z2) p.not_both_zero).2.1
  h_sum := (blochPeirceHom_sq_and_ortho (p.z1, p.z2) p.not_both_zero).2.2.2.1
  h_PL_PR := (blochPeirceHom_sq_and_ortho (p.z1, p.z2) p.not_both_zero).2.2.1

theorem blochPeirceCP1_laws (p : InfoGeometry.CP1) :
    blochPeircePlusCP1 p * blochPeircePlusCP1 p = blochPeircePlusCP1 p ∧
    blochPeirceMinusCP1 p * blochPeirceMinusCP1 p = blochPeirceMinusCP1 p ∧
    blochPeircePlusCP1 p * blochPeirceMinusCP1 p = 0 ∧
    blochPeircePlusCP1 p + blochPeirceMinusCP1 p = 1 ∧
    (blochPeircePlusCP1 p)ᴴ = blochPeircePlusCP1 p ∧
    (blochPeirceMinusCP1 p)ᴴ = blochPeirceMinusCP1 p :=
  blochPeirceHom_sq_and_ortho (p.z1, p.z2) p.not_both_zero

end BlochPeirceProjectors

section ProjectiveRayLogDerivInvariance

/-- Canonical normalized representative `‖ψ‖⁻¹ • ψ` of any nonzero Hilbert vector `ψ : H`. -/
def rayNormalizedState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) (hψ : ψ ≠ 0) : NormalizedState H where
  vec := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  norm_sq := by
    have hnorm_ne : (‖ψ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ)
    have hself : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [inner_smul_left, inner_smul_right, hself, Complex.conj_ofReal, Complex.ofReal_inv]
    field_simp [hnorm_ne]

/-- Scaling a nonzero vector `ψ` by any `c : ℂˣ` (`c ≠ 0`) lands on the exact same
`U(1)` quotient point in `ProjectiveSpace H`. -/
theorem toProjective_rayNormalizedState_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : H) (hψ : ψ ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    toProjective (rayNormalizedState (c • ψ) (smul_ne_zero hc hψ)) =
      toProjective (rayNormalizedState ψ hψ) := by
  apply Quotient.sound
  refine ⟨(‖c‖ : ℂ) / c, ?_, ?_⟩
  · have hcnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hcc : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    rw [map_div₀, Complex.conj_ofReal]
    calc
      ((‖c‖ : ℂ) / starRingEnd ℂ c) * ((‖c‖ : ℂ) / c)
          = (‖c‖ : ℂ) ^ 2 / (starRingEnd ℂ c * c) := by ring
      _ = (‖c‖ : ℂ) ^ 2 / (‖c‖ : ℂ) ^ 2 := by rw [hcc]
      _ = 1 := div_self (pow_ne_zero 2 hcnorm_ne)
  · simp only [rayNormalizedState]
    have hnorm_smul : ‖c • ψ‖ = ‖c‖ * ‖ψ‖ := norm_smul c ψ
    have hnorm_ne : (‖ψ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ)
    have hcnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    rw [smul_smul, smul_smul]
    congr 1
    rw [hnorm_smul]
    push_cast
    field_simp [hc, hnorm_ne, hcnorm_ne]

/-- Two nonzero Hilbert vectors project to the same point of `ProjectiveSpace H` if and
only if they differ by a nonzero complex scalar. -/
theorem toProjective_rayNormalizedState_eq_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ₁ ψ₂ : H) (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0) :
    toProjective (rayNormalizedState ψ₁ h₁) = toProjective (rayNormalizedState ψ₂ h₂) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ψ₂ = c • ψ₁ := by
  constructor
  · intro heq
    have hrel : U1Rel (rayNormalizedState ψ₁ h₁) (rayNormalizedState ψ₂ h₂) :=
      Quotient.exact heq
    rcases hrel with ⟨u, hu, hvec⟩
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, mul_zero] at hu
      exact zero_ne_one hu
    have hnorm₁ : (‖ψ₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₁)
    have hnorm₂ : (‖ψ₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₂)
    refine ⟨(‖ψ₂‖ : ℂ) * u * (‖ψ₁‖⁻¹ : ℂ), ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero hnorm₂ hu_ne) (inv_ne_zero hnorm₁)
    · have hvec' : ((‖ψ₂‖⁻¹ : ℝ) : ℂ) • ψ₂ = u • (((‖ψ₁‖⁻¹ : ℝ) : ℂ) • ψ₁) := hvec
      calc
        ψ₂ = (‖ψ₂‖ : ℂ) • (((‖ψ₂‖⁻¹ : ℝ) : ℂ) • ψ₂) := by
          rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hnorm₂, one_smul]
        _ = (‖ψ₂‖ : ℂ) • (u • (((‖ψ₁‖⁻¹ : ℝ) : ℂ) • ψ₁)) := by rw [hvec']
        _ = ((‖ψ₂‖ : ℂ) * u * (‖ψ₁‖⁻¹ : ℂ)) • ψ₁ := by
          rw [smul_smul, smul_smul, Complex.ofReal_inv, mul_assoc]
  · rintro ⟨c, hc, rfl⟩
    exact (toProjective_rayNormalizedState_smul ψ₁ h₁ c hc).symm

/-- Descended logarithmic derivative `logDeriv (P ψ)` on `ProjectiveSpace H` for any
homogeneous degree-1 functional `P : H → ℂ → ℂ`. -/
def projectiveRayLogDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H → ℂ → ℂ) (hP : ∀ (c : ℂ) (φ : H) (z : ℂ), P (c • φ) z = c * P φ z)
    (p : ProjectiveSpace H) (z : ℂ) : ℂ :=
  Quotient.lift (fun ψ : NormalizedState H => logDeriv (P ψ.vec) z)
    (by
      intro ψ₁ ψ₂ hrel
      rcases hrel with ⟨c, hc, hvec⟩
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, mul_zero] at hc
        exact zero_ne_one hc
      have hfun : P ψ₂.vec = fun w => c * P ψ₁.vec w := by
        ext w
        rw [hvec, hP c ψ₁.vec w]
      rw [hfun]
      exact (logDeriv_const_mul_invariant (P ψ₁.vec) c hc_ne z).symm)
    p

@[simp]
theorem projectiveRayLogDeriv_toProjective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H → ℂ → ℂ) (hP : ∀ (c : ℂ) (φ : H) (z : ℂ), P (c • φ) z = c * P φ z)
    (ψ : NormalizedState H) (z : ℂ) :
    projectiveRayLogDeriv P hP (toProjective ψ) z = logDeriv (P ψ.vec) z :=
  rfl

theorem projectiveRayLogDeriv_toProjective_rayNormalizedState
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H → ℂ → ℂ) (hP : ∀ (c : ℂ) (φ : H) (z : ℂ), P (c • φ) z = c * P φ z)
    (ψ : H) (hψ : ψ ≠ 0) (z : ℂ) :
    projectiveRayLogDeriv P hP (toProjective (rayNormalizedState ψ hψ)) z =
      logDeriv (P ψ) z := by
  rw [projectiveRayLogDeriv_toProjective]
  have hnorm_ne : ((‖ψ‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_inv]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ))
  have hfun : P (rayNormalizedState ψ hψ).vec = fun w => ((‖ψ‖⁻¹ : ℝ) : ℂ) * P ψ w := by
    ext w
    exact hP ((‖ψ‖⁻¹ : ℝ) : ℂ) ψ w
  rw [hfun]
  exact logDeriv_const_mul_invariant (P ψ) ((‖ψ‖⁻¹ : ℝ) : ℂ) hnorm_ne z

/-- **Projective-Ray Invariance over `H = EuclideanSpace ℂ (Fin (n + 1))`**:
For any homogeneous degree-1 functional `P : H → ℂ → ℂ` (`P (c • ψ) z = c * P ψ z`),
`logDeriv (P ψ)` depends only on the projective ray `toProjective (rayNormalizedState ψ hψ)`
in `ProjectiveSpace H`. -/
theorem projectiveSpace_ray_logDeriv_invariant (n : ℕ)
    (P : EuclideanSpace ℂ (Fin (n + 1)) → ℂ → ℂ)
    (hP : ∀ (c : ℂ) (φ : EuclideanSpace ℂ (Fin (n + 1))) (z : ℂ),
      P (c • φ) z = c * P φ z)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin (n + 1))} (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0)
    (hray : toProjective (rayNormalizedState ψ₁ h₁) =
      toProjective (rayNormalizedState ψ₂ h₂)) (z : ℂ) :
    logDeriv (P ψ₁) z = logDeriv (P ψ₂) z := by
  rw [← projectiveRayLogDeriv_toProjective_rayNormalizedState P hP ψ₁ h₁ z,
    ← projectiveRayLogDeriv_toProjective_rayNormalizedState P hP ψ₂ h₂ z, hray]

end ProjectiveRayLogDerivInvariance

end InfoGeometry.Algebra.TwoSheetDeWittPeirceProjectiveBridge

end noncomputable section
