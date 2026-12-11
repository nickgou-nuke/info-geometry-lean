/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad
import InfoGeometry.Canonical.HestenesEvenPauliEquiv

/-!
# Twin-Tetrad Normalized Current, Clifford Frame Determinant, and Bohm Density Separation

Connects `TwinSpinorNewmanPenroseTetrad` (`ell`, `nvec`, `minkDot`, `np_inner_products`)
and `HestenesEvenPauliEquiv.clPlusPauliAlgEquiv` (`Cl⁺(1,3) ≃ M₂(ℂ)`) to the
normalized Dirac current `T = (ℓ + n) / 2`:

1. `z = ⟨Φ, Ψ⟩`, `s = -Re z`, `p = -Im z`, `s² + p² = |z|²`.
2. Native even-Clifford preimage `twinPairClifford Φ Ψ : HestenesCl14.ClPlus14`
   maps under `clPlusToPauli` to the spin frame `[Ψ, spinFlip Φ]` with
   determinant `zOverlap Φ Ψ`, hence `Complex.normSq (det ...) = s² + p²`.
3. `minkDot T T = |⟨Φ, Ψ⟩|²` (`T² = |z|²`).
4. `T⁰ = (‖Ψ‖² + ‖Φ‖²) / 2`.
5. Strict separation of the three density candidates `|z|²`, `|z|`, and `T⁰`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.TwinTetradNormalizedCurrentBridge

open Matrix
open InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad

/-! ## 1. Overlap invariants `z`, `s`, `p`, Clifford spin frame, and `T = (ℓ + n)/2` -/

def zOverlap (Φ Ψ : Fin 2 → ℂ) : ℂ :=
  star Φ ⬝ᵥ Ψ

def sScalar (Φ Ψ : Fin 2 → ℂ) : ℝ :=
  -(zOverlap Φ Ψ).re

def pPseudoscalar (Φ Ψ : Fin 2 → ℂ) : ℝ :=
  -(zOverlap Φ Ψ).im

def normalizedCurrent (Φ Ψ : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  (ell Ψ μ + nvec Φ μ) / 2

/-- Spin-frame matrix `[Ψ, spinFlip Φ]` in `M₂(ℂ) = HestenesPauliSheetBridge.Sheet`. -/
def twinSpinFrame (Φ Ψ : Fin 2 → ℂ) : HestenesPauliSheetBridge.Sheet :=
  !![Ψ 0, -starRingEnd ℂ (Φ 1); Ψ 1, starRingEnd ℂ (Φ 0)]

/-- Native even spacetime Clifford spinor `twinPairClifford Φ Ψ : Cl⁺(1,3)` via
the repository's `HestenesEvenPauliEquiv.clPlusPauliAlgEquiv.symm`. -/
def twinPairClifford (Φ Ψ : Fin 2 → ℂ) : HestenesCl14.ClPlus14 :=
  HestenesEvenPauliEquiv.clPlusPauliAlgEquiv.symm (twinSpinFrame Φ Ψ)

private lemma scalar_re_im_sq (a b : ℝ) : (-a) ^ 2 + (-b) ^ 2 = a * a + b * b := by
  ring

private lemma scalar_mink_half_sum (L0 L1 L2 L3 N0 N1 N2 N3 : ℂ)
    (hLL : L0 * L0 - L1 * L1 - L2 * L2 - L3 * L3 = 0)
    (hNN : N0 * N0 - N1 * N1 - N2 * N2 - N3 * N3 = 0) :
    ((L0 + N0) / 2) * ((L0 + N0) / 2) - ((L1 + N1) / 2) * ((L1 + N1) / 2) -
        ((L2 + N2) / 2) * ((L2 + N2) / 2) - ((L3 + N3) / 2) * ((L3 + N3) / 2) =
      (L0 * N0 - L1 * N1 - L2 * N2 - L3 * N3) / 2 := by
  calc
    ((L0 + N0) / 2) * ((L0 + N0) / 2) - ((L1 + N1) / 2) * ((L1 + N1) / 2) -
        ((L2 + N2) / 2) * ((L2 + N2) / 2) - ((L3 + N3) / 2) * ((L3 + N3) / 2)
        = (L0 * L0 - L1 * L1 - L2 * L2 - L3 * L3) / 4 +
            (N0 * N0 - N1 * N1 - N2 * N2 - N3 * N3) / 4 +
            (L0 * N0 - L1 * N1 - L2 * N2 - L3 * N3) / 2 := by ring
    _ = (L0 * N0 - L1 * N1 - L2 * N2 - L3 * N3) / 2 := by rw [hLL, hNN]; ring

/-- Closed non-commutativity witness for `HestenesPauliSheetBridge.Sheet = M₂(ℂ)`. -/
theorem sheet_pauli_noncomm_witness :
    HestenesEvenPauliEquiv.pauli3 * HestenesEvenPauliEquiv.pauli1 ≠
      HestenesEvenPauliEquiv.pauli1 * HestenesEvenPauliEquiv.pauli3 := by
  intro hEq
  have h01 := congrArg (fun M : HestenesPauliSheetBridge.Sheet => M 0 1) hEq
  simp [HestenesEvenPauliEquiv.pauli3, HestenesEvenPauliEquiv.pauli1,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem sScalar_sq_add_pPseudoscalar_sq (Φ Ψ : Fin 2 → ℂ) :
    sScalar Φ Ψ ^ 2 + pPseudoscalar Φ Ψ ^ 2 = Complex.normSq (zOverlap Φ Ψ) := by
  unfold sScalar pPseudoscalar
  rw [Complex.normSq_apply]
  exact scalar_re_im_sq (zOverlap Φ Ψ).re (zOverlap Φ Ψ).im

/-- Determinant of the even-Clifford spinor's Pauli representative equals `zOverlap Φ Ψ`,
so its squared norm equals `sScalar² + pPseudoscalar²`. -/
theorem det_clPlusToPauli_twinPairClifford (Φ Ψ : Fin 2 → ℂ) :
    Matrix.det (HestenesPauliSheetBridge.clPlusToPauli (twinPairClifford Φ Ψ)) =
      zOverlap Φ Ψ ∧
    Complex.normSq (Matrix.det (HestenesPauliSheetBridge.clPlusToPauli (twinPairClifford Φ Ψ))) =
      sScalar Φ Ψ ^ 2 + pPseudoscalar Φ Ψ ^ 2 := by
  have hmap : HestenesPauliSheetBridge.clPlusToPauli (twinPairClifford Φ Ψ) =
      twinSpinFrame Φ Ψ :=
    HestenesEvenPauliEquiv.clPlusPauliAlgEquiv.apply_symm_apply _
  have hdet : Matrix.det (twinSpinFrame Φ Ψ) = zOverlap Φ Ψ := by
    simp [twinSpinFrame, zOverlap, Matrix.det_fin_two, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, mul_comm]
  rw [hmap, hdet]
  exact ⟨rfl, (sScalar_sq_add_pPseudoscalar_sq Φ Ψ).symm⟩

/-- **Normalized Current Magnitude Identity (`T² = |z|²`):**
using `np_inner_products` (`ell² = 0`, `nvec² = 0`, `minkDot ell nvec = 2 |z|²`),
`minkDot T T = |⟨Φ, Ψ⟩|²`. -/
theorem normalizedCurrent_minkSq (Φ Ψ : Fin 2 → ℂ) :
    minkDot (normalizedCurrent Φ Ψ) (normalizedCurrent Φ Ψ) =
      (Complex.normSq (zOverlap Φ Ψ) : ℂ) := by
  have hnp := np_inner_products Φ Ψ
  have hLL : minkDot (ell Ψ) (ell Ψ) = 0 := hnp.1
  have hNN : minkDot (nvec Φ) (nvec Φ) = 0 := hnp.2.1
  have hLN : minkDot (ell Ψ) (nvec Φ) = 2 * (Complex.normSq (zOverlap Φ Ψ) : ℂ) := hnp.2.2.2.2.2.2.2.2.1
  unfold minkDot at hLL hNN hLN ⊢
  dsimp [normalizedCurrent]
  rw [scalar_mink_half_sum _ _ _ _ _ _ _ _ hLL hNN, hLN]
  ring

/-- **Normalized Observer Density Identity (`T⁰ = (‖Ψ‖² + ‖Φ‖²) / 2`).** -/
theorem normalizedCurrent_zero_component (Φ Ψ : Fin 2 → ℂ) :
    (normalizedCurrent Φ Ψ 0).re =
      ((Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1)) +
        (Complex.normSq (Φ 0) + Complex.normSq (Φ 1))) / 2 := by
  have hn := nvec_eq_bar_current Φ 0
  unfold normalizedCurrent
  rw [hn]
  simp [ell, pauli, pauliBar, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Pi.star_apply, Complex.normSq_apply]

/-! ## 2. Strict separation of `|z|²`, `|z|`, and `T⁰` as Bohm density candidates -/

/-- On orthogonal normalized spinors `Φ = ![1, 0]`, `Ψ = ![0, 1]`,
both overlap invariants vanish (`|z|² = 0`, `|z| = 0`) while `T⁰ = 1 ≠ 0`. -/
theorem orthogonal_spinors_zero_overlap_nonzero_T0 :
    let Φ : Fin 2 → ℂ := ![1, 0]
    let Ψ : Fin 2 → ℂ := ![0, 1]
    Complex.normSq (zOverlap Φ Ψ) = 0 ∧
    Real.sqrt (Complex.normSq (zOverlap Φ Ψ)) = 0 ∧
    (normalizedCurrent Φ Ψ 0).re = 1 := by
  intro Φ Ψ
  have hz : Complex.normSq (zOverlap Φ Ψ) = 0 := by
    simp [zOverlap, Φ, Ψ, dotProduct, Fin.sum_univ_two]
  refine ⟨hz, by rw [hz, Real.sqrt_zero], ?_⟩
  rw [normalizedCurrent_zero_component]
  simp [Φ, Ψ]

/-- On scaled parallel spinors `Φ = Ψ = ![2, 0]`, `|z|² = 16` whereas `|z| = 4 = T⁰`. -/
theorem parallel_scaled_spinors_sep_normSq_and_norm :
    let Φ : Fin 2 → ℂ := ![2, 0]
    Complex.normSq (zOverlap Φ Φ) = 16 ∧
    Real.sqrt (Complex.normSq (zOverlap Φ Φ)) = 4 ∧
    (normalizedCurrent Φ Φ 0).re = 4 := by
  intro Φ
  have hz : zOverlap Φ Φ = 4 := by
    simp [zOverlap, Φ, dotProduct, Fin.sum_univ_two]
    rw [map_ofNat]
    norm_num
  have hns : Complex.normSq (zOverlap Φ Φ) = 16 := by
    rw [hz]
    norm_num [Complex.normSq_apply]
  refine ⟨hns, ?_, ?_⟩
  · rw [hns]
    norm_num
  · rw [normalizedCurrent_zero_component]
    simp [Φ]
    norm_num

end InfoGeometry.Canonical.TwinTetradNormalizedCurrentBridge
