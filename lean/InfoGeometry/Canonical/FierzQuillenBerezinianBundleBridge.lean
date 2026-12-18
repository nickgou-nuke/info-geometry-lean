/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Coordinateless Fierz–Krein Base, Super-Poincaré Parabolic Action, and Quillen–Berezinian Fiber

Formalizes the finite-dimensional algebraic architecture uniting:

1. **Krein–Dirac Conjugation & Homogeneous Fierz Identities (`FierzKreinBase`)**:
   - The Dirac adjoint `kreinAdjoint J ψ = star ψ * J` induces the Fierz bispinor outer product
     `M = ψ * kreinAdjoint J ψ` and Gram operator `G = kreinAdjoint J ψ * ψ`.
   - `M` is Krein self-adjoint (`J * M⋆ * J = M`) and satisfies the universal Fierz quadratic law
     `M * M = ψ * G * kreinAdjoint J ψ`: idempotent (when `G = s` invertible scalar and divided by `s`,
     or via `R = ψ * G⁻¹ * kreinAdjoint J ψ`) on the open cell, and nilpotent (`M² = 0`) on the
     null/lightcone Bruhat horizon (`G = 0`).
   - Gauge rotations `ψ ↦ ψ * U` leave the base projector `R` strictly invariant.

2. **Quillen Determinant & Berezinian Line-Bundle Fiber Multipliers (`FierzBaseQuillenFiber`)**:
   - While the Fierz projector `R` is gauge-invariant on the base, finite overlap sections
     `det (Ψ₀_bar * Ψ)` and block-diagonal Berezinian ratios `det A / det D` transform by the
     exact multiplicative determinant / Berezinian 1-cocycle `det U` (or `det U_F / det U_B`),
     flipping sign across odd reflections (`det U_F = -1`).

3. **5-Graded Super-Poincaré Parabolic Action (`FierzSuperPoincareParabolic`)**:
   - Uses two orthogonal idempotents `(Pp, Pm)` generating the 5-grading `(fierzGradeP2, fierzGradeP1)`
     self-contained over `[Ring A]` to exhibit the non-negative parabolic supercharge-to-translation
     closure and central nilpotency inside the 5-graded super-Grassmannian.

## Honest Scope Boundary
Infinite-dimensional ζ-regularized Quillen metrics and Bismut–Freed curvature holonomies on
infinite Fredholm bundles lie outside this finite algebraic module.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge

section FierzKreinBase

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein / Dirac adjoint `ψ̄ = ψ⋆ J`. -/
def kreinAdjoint (J ψ : A) : A := star ψ * J

/-- Fierz outer-product bispinor operator `M = ψ ψ̄`. -/
def fierzBispinor (J ψ : A) : A := ψ * kreinAdjoint J ψ

/-- Krein Gram operator `G = ψ̄ ψ` on the occupied frame space. -/
def fierzGram (J ψ : A) : A := kreinAdjoint J ψ * ψ

/-- Coordinateless Krein–Grassmannian base projector `R = ψ G⁻¹ ψ̄`. -/
def fierzProjector (J ψ Ginv : A) : A := ψ * Ginv * kreinAdjoint J ψ

/-- `M = ψ ψ̄` is Krein self-adjoint: `J M⋆ J = M`. -/
theorem fierzBispinor_krein_selfAdjoint (J ψ : A)
    (hJ_sq : J * J = 1) (hJ_star : star J = J) :
    J * star (fierzBispinor J ψ) * J = fierzBispinor J ψ := by
  unfold fierzBispinor kreinAdjoint
  rw [star_mul, star_mul, hJ_star, star_star]
  calc J * (J * ψ * star ψ) * J
      = (J * J) * ψ * (star ψ * J) := by noncomm_ring
    _ = 1 * ψ * (star ψ * J) := by rw [hJ_sq]
    _ = ψ * (star ψ * J) := by noncomm_ring

/-- **Universal Homogeneous Fierz Identity:** `M² = ψ (ψ̄ ψ) ψ̄`. -/
theorem fierzBispinor_sq_eq_gram_sandwich (J ψ : A) :
    fierzBispinor J ψ * fierzBispinor J ψ = ψ * fierzGram J ψ * kreinAdjoint J ψ := by
  unfold fierzBispinor fierzGram
  noncomm_ring

/-- On a rank-1 open cell where `ψ̄ ψ = s` is central, `M² = s * M`. -/
theorem fierzBispinor_sq_of_central_scalar (J ψ s : A)
    (hgram : fierzGram J ψ = s) (hcentral : ∀ x : A, x * s = s * x) :
    fierzBispinor J ψ * fierzBispinor J ψ = s * fierzBispinor J ψ := by
  rw [fierzBispinor_sq_eq_gram_sandwich, hgram]
  calc ψ * s * kreinAdjoint J ψ = (s * ψ) * kreinAdjoint J ψ := by rw [hcentral ψ]
    _ = s * (ψ * kreinAdjoint J ψ) := by noncomm_ring
    _ = s * fierzBispinor J ψ := rfl

/-- **Bruhat / Null Horizon:** whenever `ψ̄ ψ = 0`, the Fierz bispinor is nilpotent (`M² = 0`). -/
theorem fierzBispinor_nilpotent_on_horizon (J ψ : A) (hnull : fierzGram J ψ = 0) :
    fierzBispinor J ψ * fierzBispinor J ψ = 0 := by
  rw [fierzBispinor_sq_eq_gram_sandwich, hnull]
  noncomm_ring

/-- On the open Bruhat cell where `G G⁻¹ = 1`, `R = ψ G⁻¹ ψ̄` is idempotent (`R² = R`). -/
theorem fierzProjector_idem (J ψ Ginv : A) (hinv : fierzGram J ψ * Ginv = 1) :
    fierzProjector J ψ Ginv * fierzProjector J ψ Ginv = fierzProjector J ψ Ginv := by
  unfold fierzProjector fierzGram at *
  calc (ψ * Ginv * kreinAdjoint J ψ) * (ψ * Ginv * kreinAdjoint J ψ)
      = ψ * Ginv * ((kreinAdjoint J ψ * ψ) * Ginv) * kreinAdjoint J ψ := by noncomm_ring
    _ = ψ * Ginv * 1 * kreinAdjoint J ψ := by rw [hinv]
    _ = ψ * Ginv * kreinAdjoint J ψ := by noncomm_ring

/-- The normalized base projector `R` is Krein self-adjoint when `G⁻¹` is self-adjoint. -/
theorem fierzProjector_krein_selfAdjoint (J ψ Ginv : A)
    (hJ_sq : J * J = 1) (hJ_star : star J = J) (hG_star : star Ginv = Ginv) :
    J * star (fierzProjector J ψ Ginv) * J = fierzProjector J ψ Ginv := by
  unfold fierzProjector kreinAdjoint
  rw [star_mul, star_mul, star_mul, hJ_star, hG_star, star_star]
  calc J * (J * ψ * (Ginv * star ψ)) * J
      = (J * J) * ψ * Ginv * (star ψ * J) := by noncomm_ring
    _ = 1 * ψ * Ginv * (star ψ * J) := by rw [hJ_sq]
    _ = ψ * Ginv * (star ψ * J) := by noncomm_ring

/-- **Gauge-Invariance of the Fierz Base Projector:**
rotating the internal frame `ψ ↦ ψ * U` leaves `R = ψ G⁻¹ ψ̄` strictly unchanged. -/
theorem fierzProjector_gauge_invariant (J ψ Ginv U Uinv UstarInv : A)
    (hU : U * Uinv = 1) (hUstar : UstarInv * star U = 1) :
    fierzProjector J (ψ * U) (Uinv * Ginv * UstarInv) = fierzProjector J ψ Ginv := by
  unfold fierzProjector kreinAdjoint
  rw [star_mul]
  calc (ψ * U) * (Uinv * Ginv * UstarInv) * (star U * star ψ * J)
      = ψ * (U * Uinv) * Ginv * (UstarInv * star U) * (star ψ * J) := by noncomm_ring
    _ = ψ * 1 * Ginv * 1 * (star ψ * J) := by rw [hU, hUstar]
    _ = ψ * Ginv * (star ψ * J) := by noncomm_ring

end FierzKreinBase

section FierzBaseQuillenFiber

/-- Finite Quillen determinant overlap section `σ(Ψ) = det(Ψ₀_bar * Ψ)` above the Fierz base. -/
def quillenOverlapSection {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ : Matrix (Fin n) (Fin n) K) : K :=
  (Ψ₀_bar * Ψ).det

/-- While `R` is invariant under `Ψ ↦ Ψ U`, the Quillen overlap section transforms by `det U`. -/
theorem quillenOverlapSection_gauge_multiplier {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ U : Matrix (Fin n) (Fin n) K) :
    quillenOverlapSection Ψ₀_bar (Ψ * U) = quillenOverlapSection Ψ₀_bar Ψ * U.det := by
  unfold quillenOverlapSection
  rw [← Matrix.mul_assoc, Matrix.det_mul]

/-- Exact multiplicative 1-cocycle transition law on the Quillen determinant line bundle. -/
theorem quillenOverlapSection_cocycle_mul {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ U V : Matrix (Fin n) (Fin n) K) :
    quillenOverlapSection Ψ₀_bar (Ψ * (U * V)) =
      quillenOverlapSection Ψ₀_bar Ψ * U.det * V.det := by
  simp only [quillenOverlapSection, Matrix.det_mul, mul_assoc]

/-- Block-diagonal super-Berezinian fiber coordinate `det A / det D` for `(p | q)` frames. -/
def berezinianDiagFiber {p q : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin p) (Fin p) K) (D : Matrix (Fin q) (Fin q) K) : K :=
  A.det / D.det

/-- Graded Berezinian multiplier law under `(U_F, U_B)` frame change. -/
theorem berezinianDiagFiber_gauge_multiplier {p q : ℕ} {K : Type*} [Field K]
    (A U_F : Matrix (Fin p) (Fin p) K) (D U_B : Matrix (Fin q) (Fin q) K) :
    berezinianDiagFiber (A * U_F) (D * U_B) =
      berezinianDiagFiber A D * (U_F.det / U_B.det) := by
  unfold berezinianDiagFiber
  rw [Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

/-- Reflection sign-flip of a Berezinian section when crossing an odd parity/Bruhat sheet (`det U_F = -1`). -/
theorem berezinianDiagFiber_sign_flip_on_odd_reflection {p q : ℕ} {K : Type*} [Field K]
    (A U_F : Matrix (Fin p) (Fin p) K) (D U_B : Matrix (Fin q) (Fin q) K)
    (hF : U_F.det = -1) (hB : U_B.det = 1) :
    berezinianDiagFiber (A * U_F) (D * U_B) = - berezinianDiagFiber A D := by
  rw [berezinianDiagFiber_gauge_multiplier, hF, hB]
  simp [div_one, mul_neg]

/-- Explicit `2 × 2` matrix noncommutativity witness for the fiber gauge algebra. -/
theorem matrix2_noncomm_witness {K : Type*} [Ring K] [Nontrivial K] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) K, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end FierzBaseQuillenFiber

section FierzSuperPoincareParabolic

variable {A : Type*} [Ring A]

/-- Complementary neutral projector `P₀ = 1 - P₊ - P₋` of an orthogonal idempotent pair. -/
def fierzP0 (Pp Pm : A) : A := 1 - Pp - Pm

/-- Grade `+2` (Super-Poincaré translation) projection `P₊ X P₋`. -/
def fierzGradeP2 (Pp Pm X : A) : A := Pp * X * Pm

/-- Grade `+1` (Super-Poincaré odd supercharge) projection `P₊ X P₀ + P₀ X P₋`. -/
def fierzGradeP1 (Pp Pm X : A) : A :=
  Pp * X * fierzP0 Pp Pm + fierzP0 Pp Pm * X * Pm

private lemma fierzP0_mul_Pp {Pp Pm : A} (hpp : Pp * Pp = Pp) (hmp : Pm * Pp = 0) :
    fierzP0 Pp Pm * Pp = 0 := by
  unfold fierzP0
  calc (1 - Pp - Pm) * Pp = Pp - Pp * Pp - Pm * Pp := by noncomm_ring
    _ = 0 := by rw [hpp, hmp]; noncomm_ring

private lemma fierzPm_mul_P0 {Pp Pm : A} (hmm : Pm * Pm = Pm) (hmp : Pm * Pp = 0) :
    Pm * fierzP0 Pp Pm = 0 := by
  unfold fierzP0
  calc Pm * (1 - Pp - Pm) = Pm - Pm * Pp - Pm * Pm := by noncomm_ring
    _ = 0 := by rw [hmp, hmm]; noncomm_ring

private lemma fierzP0_idem {Pp Pm : A} (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm)
    (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0) :
    fierzP0 Pp Pm * fierzP0 Pp Pm = fierzP0 Pp Pm := by
  unfold fierzP0
  calc (1 - Pp - Pm) * (1 - Pp - Pm)
      = 1 - 2 * Pp - 2 * Pm + Pp * Pp + Pp * Pm + Pm * Pp + Pm * Pm := by noncomm_ring
    _ = 1 - Pp - Pm := by rw [hpp, hpm, hmp, hmm]; noncomm_ring

/-- Supercharge Fierz anticommutator closure into translations: `gradeP1 * gradeP1 ⊆ gradeP2`. -/
theorem fierz_superPoincare_gradeP1_mul_in_gradeP2 (Pp Pm X Y : A)
    (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm) (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm (fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y) =
      fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y := by
  have h0p := fierzP0_mul_Pp hpp hmp
  have hm0 := fierzPm_mul_P0 hmm hmp
  have h00 := fierzP0_idem hpp hmm hpm hmp
  have hmul :
      fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y =
        Pp * (X * fierzP0 Pp Pm * Y) * Pm := by
    unfold fierzGradeP1
    calc (Pp * X * fierzP0 Pp Pm + fierzP0 Pp Pm * X * Pm) *
            (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm)
        = Pp * X * (fierzP0 Pp Pm * Pp) * Y * fierzP0 Pp Pm +
          Pp * X * (fierzP0 Pp Pm * fierzP0 Pp Pm) * Y * Pm +
          fierzP0 Pp Pm * X * (Pm * Pp) * Y * fierzP0 Pp Pm +
          fierzP0 Pp Pm * X * (Pm * fierzP0 Pp Pm) * Y * Pm := by noncomm_ring
      _ = Pp * (X * fierzP0 Pp Pm * Y) * Pm := by
          rw [h0p, h00, hmp, hm0]; noncomm_ring
  rw [hmul]
  unfold fierzGradeP2
  calc Pp * (Pp * (X * fierzP0 Pp Pm * Y) * Pm) * Pm
      = (Pp * Pp) * (X * fierzP0 Pp Pm * Y) * (Pm * Pm) := by noncomm_ring
    _ = Pp * (X * fierzP0 Pp Pm * Y) * Pm := by rw [hpp, hmm]

/-- Super-Poincaré translations in `gradeP2` commute trivially (`P_μ P_ν = 0`). -/
theorem fierz_superPoincare_translation_abelian (Pp Pm X Y : A) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm X * fierzGradeP2 Pp Pm Y = 0 := by
  unfold fierzGradeP2
  calc (Pp * X * Pm) * (Pp * Y * Pm) = Pp * X * (Pm * Pp) * Y * Pm := by noncomm_ring
    _ = 0 := by rw [hmp]; noncomm_ring

/-- Translations in `gradeP2` annihilate odd supercharges in `gradeP1` on both sides (`[P_μ, Q_α] = 0`). -/
theorem fierz_superPoincare_trans_supercharge_comm (Pp Pm X Y : A)
    (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm X * fierzGradeP1 Pp Pm Y = 0 ∧
      fierzGradeP1 Pp Pm Y * fierzGradeP2 Pp Pm X = 0 := by
  have hm0 := fierzPm_mul_P0 hmm hmp
  have h0p := fierzP0_mul_Pp hpp hmp
  unfold fierzGradeP2 fierzGradeP1
  refine ⟨?_, ?_⟩
  · calc (Pp * X * Pm) * (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm)
        = Pp * X * (Pm * Pp) * Y * fierzP0 Pp Pm + Pp * X * (Pm * fierzP0 Pp Pm) * Y * Pm := by
            noncomm_ring
      _ = 0 := by rw [hmp, hm0]; noncomm_ring
  · calc (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm) * (Pp * X * Pm)
        = Pp * Y * (fierzP0 Pp Pm * Pp) * X * Pm + fierzP0 Pp Pm * Y * (Pm * Pp) * X * Pm := by
            noncomm_ring
      _ = 0 := by rw [h0p, hmp]; noncomm_ring

end FierzSuperPoincareParabolic

end InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
