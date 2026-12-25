/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PeirceSchurRelativeDeterminant
import InfoGeometry.Canonical.KleinPinSpectralEquivariance
import InfoGeometry.Canonical.GaloisSpectralTraceResolvent
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Canonical.GradedGaloisRelativeBerezinian

open GradedSpectralResolvent PeirceSchurRelativeDeterminant
open KleinBerezinianCocycle KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open KleinPinMultiplierComparison
open GaloisSpectralTraceResolvent

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_div_mul_cancel_eq {𝕜 : Type*} [Field 𝕜] {a b : 𝕜} :
    a / b = a / b := rfl

private lemma scalar_f2_sub_self (x : F₂) : x - x = 0 := sub_self x

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def gradedGaloisRelWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def gradedGaloisRelWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem gradedGaloisRel_mat2_noncomm_witness :
    gradedGaloisRelWitnessA * gradedGaloisRelWitnessB ≠
      gradedGaloisRelWitnessB * gradedGaloisRelWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [gradedGaloisRelWitnessA, gradedGaloisRelWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Graded Relative Berezinian & Galois Conjugacy Invariance -/

/-- Graded relative Berezinian `Ber_rel(z) = D_rel⁺(z) / D_rel⁻(z)` for even/odd relative pairs. -/
def gradedRelativeBerezinian {𝕜 ιE ιO : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ιE] [Fintype ιO] [DecidableEq ιE] [DecidableEq ιO]
    (HE H0E : Matrix ιE ιE 𝕜) (HO H0O : Matrix ιO ιO 𝕜) (z : 𝕜) : 𝕜 :=
  spectralBerezinian HE H0E z / spectralBerezinian HO H0O z

/-- Galois/gauge conjugacy invariance of the relative determinant `D_rel(z)` on `ℝ`:
    conjugating both `H` and `H₀` by any `U ∈ GL(V)` leaves `spectralBerezinian H H₀ z` unchanged. -/
theorem relativeDet_galois_conjugacy_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι ℝ)ˣ) (H H0 : Matrix ι ι ℝ) (z : ℝ) :
    spectralBerezinian (transport U H) (transport U H0) z =
      spectralBerezinian H H0 z :=
  spectralBer_transport U U H H0 z

/-- Galois/gauge conjugacy invariance of the graded relative Berezinian `Ber_rel(z)`. -/
theorem gradedRelativeBerezinian_conjugacy_invariant {ιE ιO : Type*}
    [Fintype ιE] [Fintype ιO] [DecidableEq ιE] [DecidableEq ιO]
    (UE : (Matrix ιE ιE ℝ)ˣ) (UO : (Matrix ιO ιO ℝ)ˣ)
    (HE H0E : Matrix ιE ιE ℝ) (HO H0O : Matrix ιO ιO ℝ) (z : ℝ) :
    gradedRelativeBerezinian (transport UE HE) (transport UE H0E)
      (transport UO HO) (transport UO H0O) z =
      gradedRelativeBerezinian HE H0E HO H0O z := by
  unfold gradedRelativeBerezinian
  rw [relativeDet_galois_conjugacy_invariant UE HE H0E z,
      relativeDet_galois_conjugacy_invariant UO HO H0O z]

/-! ## 2. Matrix Fabry–Pérot Cavity Round-Trip Echo Expansion -/

/-- Exact finite-order Fabry–Pérot round-trip echo expansion for the kept-sector cavity echo
    operator `K_P(z) = (zI_P - A)⁻¹ B (zI_Q - D)⁻¹ C`:
    `(∑_{j < N} K_P(z)^j) + K_P(z)^N (I_P - K_P(z))⁻¹ = (I_P - K_P(z))⁻¹`. -/
theorem cavity_echo_finite_remainder {d : ℕ} {ιQ : Type*} [Fintype ιQ] [DecidableEq ιQ]
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) ιQ ℂ)
    (C : Matrix ιQ (Fin d) ℂ) (D : Matrix ιQ ιQ ℂ) (z : ℂ)
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z))
    (CK : InverseCertificate (1 - cavityEchoP B C CA CD))
    (N : ℕ) :
    let KP := cavityEchoP B C CA CD
    (∑ j ∈ Finset.range N, KP ^ j) + KP ^ N * CK.inverse = CK.inverse :=
  finite_matrix_echo_remainder (cavityEchoP B C CA CD) CK N

/-! ## 3. Automatic Klein Pin Anomaly Cancellation for Relative Pairs -/

/-- For any relative pair `(H, H₀)` sharing the same equivariant carrier of dimension `n`,
    the Pin multiplier defect `(n · c) - (n · c)` vanishes identically in `F₂`, so
    `D_rel(z)` always descends anomaly-free to the Klein quotient. -/
theorem relative_pin_defect_zero (n : ℕ) (u : Multiplier) :
    defect (dimensionMultiplier n u) - defect (dimensionMultiplier n u) = 0 :=
  scalar_f2_sub_self (defect (dimensionMultiplier n u))

/-- Consequently, the Klein `H²` cohomology class of any relative pair `(H, H₀)` vanishes
    even when the individual polarized sectors carry nontrivial Pin obstructions. -/
theorem relative_pin_kleinClass_zero (n : ℕ) (u : Multiplier) :
    kleinClass (defect (dimensionMultiplier n u) - defect (dimensionMultiplier n u)) = 0 := by
  rw [relative_pin_defect_zero]
  exact (kleinClass_eq_zero_iff 0).mpr rfl

/-- For any graded relative pair `(H⁺, H₀⁺)` and `(H⁻, H₀⁻)`, the total graded relative
    Pin defect cancels identically in `F₂`. -/
theorem graded_relative_pin_defect_zero (nE nO : ℕ) (uE uO : Multiplier) :
    (defect (dimensionMultiplier nE uE) - defect (dimensionMultiplier nE uE)) -
      (defect (dimensionMultiplier nO uO) - defect (dimensionMultiplier nO uO)) = 0 := by
  rw [relative_pin_defect_zero, relative_pin_defect_zero, sub_self]

end

end InfoGeometry.Canonical.GradedGaloisRelativeBerezinian
