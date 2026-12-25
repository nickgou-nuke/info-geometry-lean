/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Super-Metriplectic Mirror Involution & Kato ISB Readout Bridge

Lifts the coordinate-free 5-graded mirror involution and Kato overlap
(`InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB`) onto the
real Nambu `2n × 2n` super-metriplectic manifold
(`InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian`), over `NambuMat n`:

1. **`MirrorInvolutionMetriplecticCovariance`**:
   - Isospin/mirror involution covariance (`Tᵀ = T`, `T * T = 1`) of the Frobenius
     inner product (`frobInner_conj_invariant`), Lie–Poisson reversible bracket
     (`liePoisson_conj_equivariant`), and GENERIC Casimir invariance
     (`liePoisson_mirror_invariant_zero_of_comm`).

2. **`KatoMirrorDisplacementAndISBReadout`**:
   - Exact trace–Kato identity `‖δR‖_F² = Tr(mirrorKatoOverlap T R₊ R₋)` for
     symmetric density projectors (`mirrorDisplacement`), nonnegativity of the Kato
     trace defect, exact annihilation of mirror-even observables `T O T = O` at zero
     displacement, and the division-free Morrison–Kaufman Cauchy–Schwarz ISB bound
     `(⟨O, R₊⟩_F - ⟨O, R₋⟩_F)² ≤ ⟨O, O⟩_F · Tr(Υ_T)`.
-/

namespace InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorInvolutionBridge

open Matrix
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB

section MirrorInvolutionMetriplecticCovariance

/-- Conjugation by a symmetric mirror involution (`Tᵀ = T`, `T * T = 1`) preserves the
Frobenius inner product on `NambuMat n`. -/
theorem frobInner_conj_invariant {n : ℕ} (T A B : NambuMat n)
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) :
    frobInner (T * A * T) (T * B * T) = frobInner A B := by
  unfold frobInner
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hT_symm]
  have hmul : T * (Aᵀ * T) * (T * B * T) = T * (Aᵀ * B) * T := by
    calc
      T * (Aᵀ * T) * (T * B * T)
          = T * Aᵀ * (T * T) * B * T := by noncomm_ring
      _ = T * Aᵀ * 1 * B * T := by rw [hT_sq]
      _ = T * (Aᵀ * B) * T := by noncomm_ring
  rw [hmul, Matrix.trace_mul_comm (T * (Aᵀ * B)) T, ← Matrix.mul_assoc, hT_sq, Matrix.one_mul]

/-- The Lie–Poisson reversible bracket on `NambuMat n` is equivariant under mirror involution
conjugation `X ↦ T * X * T` whenever `T * T = 1`. -/
theorem liePoisson_conj_equivariant {n : ℕ} (T R A B : NambuMat n) (hT_sq : T * T = 1) :
    liePoisson (T * R * T) (T * A * T) (T * B * T) = liePoisson R A B := by
  unfold liePoisson
  have hmat :
      (T * R * T) * ((T * A * T) * (T * B * T) - (T * B * T) * (T * A * T)) =
        T * (R * (A * B - B * A)) * T := by
    calc
      (T * R * T) * ((T * A * T) * (T * B * T) - (T * B * T) * (T * A * T))
          = T * R * (T * T) * A * (T * T) * B * T -
              T * R * (T * T) * B * (T * T) * A * T := by noncomm_ring
      _ = T * R * 1 * A * 1 * B * T - T * R * 1 * B * 1 * A * T := by rw [hT_sq]
      _ = T * (R * (A * B - B * A)) * T := by noncomm_ring
  rw [hmat, Matrix.trace_mul_comm (T * (R * (A * B - B * A))) T, ← Matrix.mul_assoc, hT_sq,
    Matrix.one_mul]

/-- Frobenius pairing against a mirror-even observable (`T * O * T = O`) is invariant under
mirror conjugation of the state matrix. -/
theorem frobInner_mirror_even_conj {n : ℕ} (T O A : NambuMat n)
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hO : T * O * T = O) :
    frobInner O (T * A * T) = frobInner O A := by
  calc
    frobInner O (T * A * T) = frobInner (T * O * T) (T * A * T) := by rw [hO]
    _ = frobInner O A := frobInner_conj_invariant T O A hT_symm hT_sq

/-- First GENERIC Casimir degeneracy lifts covariantly across mirror-conjugated Nambu manifolds. -/
theorem liePoisson_mirror_invariant_zero_of_comm {n : ℕ} {T R A : NambuMat n}
    (hT_sq : T * T = 1) (hcomm : R * A = A * R) (B : NambuMat n) :
    liePoisson (T * R * T) (T * A * T) (T * B * T) = 0 := by
  rw [liePoisson_conj_equivariant T R A B hT_sq, liePoisson_eq_zero_of_comm_left hcomm B]

end MirrorInvolutionMetriplecticCovariance

section KatoMirrorDisplacementAndISBReadout

/-- Grassmannian mirror tangent displacement `δR = R₊ - T R₋ T` on `NambuMat n`. -/
def mirrorDisplacement {n : ℕ} (T R_plus R_minus : NambuMat n) : NambuMat n :=
  R_plus - T * R_minus * T

/-- Mirror displacement preserves matrix symmetry whenever `T`, `R₊`, and `R₋` are symmetric. -/
theorem mirrorDisplacement_transpose {n : ℕ} {T R_plus R_minus : NambuMat n}
    (hT : Tᵀ = T) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus) :
    (mirrorDisplacement T R_plus R_minus)ᵀ = mirrorDisplacement T R_plus R_minus := by
  unfold mirrorDisplacement
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hT, hRp, hRm,
    ← Matrix.mul_assoc]

/-- Exact trace identity equating squared Frobenius norm of `δR` to `Tr(mirrorKatoOverlap T R₊ R₋)`. -/
theorem frobInner_mirrorDisplacement_eq_trace_kato {n : ℕ} {T R_plus R_minus : NambuMat n}
    (hT : Tᵀ = T) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus) :
    frobInner (mirrorDisplacement T R_plus R_minus) (mirrorDisplacement T R_plus R_minus) =
      (mirrorKatoOverlap T R_plus R_minus).trace := by
  unfold frobInner
  rw [mirrorDisplacement_transpose hT hRp hRm]
  unfold mirrorDisplacement mirrorKatoOverlap
  rfl

/-- Nonnegativity of `Tr(mirrorKatoOverlap T R₊ R₋)` for symmetric Grassmannian projectors. -/
theorem trace_mirrorKatoOverlap_nonneg {n : ℕ} {T R_plus R_minus : NambuMat n}
    (hT : Tᵀ = T) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus) :
    0 ≤ (mirrorKatoOverlap T R_plus R_minus).trace := by
  rw [← frobInner_mirrorDisplacement_eq_trace_kato hT hRp hRm]
  exact frobInner_self_nonneg (mirrorDisplacement T R_plus R_minus)

/-- Exact mirror invariance `T * R₋ * T = R₊` annihilates the Grassmannian displacement `δR`. -/
theorem mirrorDisplacement_zero_of_exact_symmetry {n : ℕ} {T R_plus R_minus : NambuMat n}
    (hsym : T * R_minus * T = R_plus) :
    mirrorDisplacement T R_plus R_minus = 0 := by
  unfold mirrorDisplacement
  rw [hsym, sub_self]

/-- For any mirror-even observable `O` (`T O T = O`), the mirror expectation asymmetry equals its
Frobenius pairing with the Grassmannian displacement `δR`. -/
theorem mirrorReadoutDiff_eq_frobInner_displacement {n : ℕ} {T O R_plus R_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hO : T * O * T = O) :
    frobInner O R_plus - frobInner O R_minus =
      frobInner O (mirrorDisplacement T R_plus R_minus) := by
  rw [← frobInner_mirror_even_conj T O R_minus hT_symm hT_sq hO]
  unfold frobInner mirrorDisplacement
  rw [Matrix.mul_sub, Matrix.trace_sub]

/-- Exact mirror invariance forces identical readouts across the mirror pair for every mirror-even
observable `O`. -/
theorem mirrorReadoutDiff_eq_zero_of_exact_symmetry {n : ℕ} {T O R_plus R_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hO : T * O * T = O)
    (hsym : T * R_minus * T = R_plus) :
    frobInner O R_plus = frobInner O R_minus := by
  have h := mirrorReadoutDiff_eq_frobInner_displacement hT_symm hT_sq hO
    (R_plus := R_plus) (R_minus := R_minus)
  rw [mirrorDisplacement_zero_of_exact_symmetry hsym] at h
  unfold frobInner at h
  simp only [Matrix.mul_zero, Matrix.trace_zero] at h
  exact sub_eq_zero.mp h

/-- Quantitative Cauchy–Schwarz / Morrison–Kaufman bound controlling any mirror-even observable
asymmetry by the Kato overlap trace `(⟨O, R₊⟩_F - ⟨O, R₋⟩_F)² ≤ ⟨O, O⟩_F · Tr(Υ_T)`. -/
theorem mirrorReadoutDiff_sq_le_frob_mul_trace_kato {n : ℕ} {T O R_plus R_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus)
    (hO : T * O * T = O) :
    (frobInner O R_plus - frobInner O R_minus) ^ 2 ≤
      frobInner O O * (mirrorKatoOverlap T R_plus R_minus).trace := by
  rw [mirrorReadoutDiff_eq_frobInner_displacement hT_symm hT_sq hO,
    ← frobInner_mirrorDisplacement_eq_trace_kato hT_symm hRp hRm]
  have hpsd := morrisonMetric_psd (frobeniusMetric n) O (mirrorDisplacement T R_plus R_minus)
  unfold morrisonMetric frobeniusMetric at hpsd
  dsimp at hpsd
  rw [frobInner_comm (mirrorDisplacement T R_plus R_minus) O] at hpsd
  have hsq :
      frobInner O (mirrorDisplacement T R_plus R_minus) ^ 2 =
        frobInner O (mirrorDisplacement T R_plus R_minus) *
          frobInner O (mirrorDisplacement T R_plus R_minus) :=
    sq (frobInner O (mirrorDisplacement T R_plus R_minus))
  linarith [hpsd, hsq]

end KatoMirrorDisplacementAndISBReadout

end InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorInvolutionBridge
