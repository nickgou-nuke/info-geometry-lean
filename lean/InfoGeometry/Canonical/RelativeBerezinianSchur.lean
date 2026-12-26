/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RelativeDistributionalSpectralShift
import InfoGeometry.Canonical.PeirceSpectralSurvival

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.RelativeBerezinianSchur
open Matrix GradedSpectralResolvent VirtualSpectralMeasure RelativeDistributionalSpectralShift
open PeirceSpectralSurvival KleinPinSpectralEquivariance KleinEquivariantMaurerCartan DrazinPeirceSpectralResolvent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def relativeBer (E E₀ : Matrix ι ι ℝ) (O O₀ : Matrix κ κ ℝ) (z : ℝ) : ℝ :=
  spectralBerezinian E O z / spectralBerezinian E₀ O₀ z

theorem relative_cocycle_regular (E E₀ E₁ : Matrix ι ι ℝ) (O O₀ O₁ : Matrix κ κ ℝ) (z : ℝ)
    (h : spectralBerezinian E₀ O₀ z ≠ 0) :
    relativeBer E E₀ O O₀ z * relativeBer E₀ E₁ O₀ O₁ z = relativeBer E E₁ O O₁ z := by
  unfold relativeBer
  field_simp [h]

theorem relative_grade_swap (E E₀ : Matrix ι ι ℝ) (O O₀ : Matrix κ κ ℝ) (z : ℝ) :
    relativeBer O O₀ E E₀ z = (relativeBer E E₀ O O₀ z)⁻¹ := by
  unfold relativeBer
  rw [grade_swap E O z, grade_swap E₀ O₀ z, inv_div]
  simp [div_eq_mul_inv, mul_comm]

theorem relative_transport (U U₀ : (Matrix ι ι ℝ)ˣ) (V V₀ : (Matrix κ κ ℝ)ˣ)
    (E E₀ : Matrix ι ι ℝ) (O O₀ : Matrix κ κ ℝ) (z : ℝ) :
    relativeBer (transport U E) (transport U₀ E₀) (transport V O) (transport V₀ O₀) z =
      relativeBer E E₀ O O₀ z := by
  simp [relativeBer, spectralBer_transport]

theorem relative_log_deriv (E E₀ : Matrix ι ι ℝ) (O O₀ : Matrix κ κ ℝ) (z : ℝ)
    (CE : InverseCertificate (pencil E z)) (CE₀ : InverseCertificate (pencil E₀ z))
    (CO : InverseCertificate (pencil O z)) (CO₀ : InverseCertificate (pencil O₀ z)) :
    HasDerivAt (fun t => Real.log (relativeBer E E₀ O O₀ t))
      (supertrace CE.inverse CO.inverse - supertrace CE₀.inverse CO₀.inverse) z := by
  have h₁ : spectralBerezinian E O z ≠ 0 := div_ne_zero CE.det_ne_zero CO.det_ne_zero
  have h₀ : spectralBerezinian E₀ O₀ z ≠ 0 := div_ne_zero CE₀.det_ne_zero CO₀.det_ne_zero
  have hd := (real_logBer_deriv E O z CE CO).sub (real_logBer_deriv E₀ O₀ z CE₀ CO₀)
  apply hd.congr_of_eventuallyEq
  have e₁ := (spectralBerezinian_deriv E O z CE CO).continuousAt.eventually_ne h₁
  have e₀ := (spectralBerezinian_deriv E₀ O₀ z CE₀ CO₀).continuousAt.eventually_ne h₀
  filter_upwards [e₁,e₀] with t ht ht₀
  exact Real.log_div ht ht₀

/-- Resolvent difference expressed by the actual perturbation, not an inverse at a pole. -/
theorem perturbation_resolvent (H H₀ : Matrix ι ι ℝ) (z : ℝ)
    (C : InverseCertificate (pencil H z)) (C₀ : InverseCertificate (pencil H₀ z)) :
    C.inverse-C₀.inverse = C.inverse*(H-H₀)*C₀.inverse := by
  have hh : H-H₀ = pencil H₀ z - pencil H z := by unfold pencil; abel
  rw [hh, Matrix.mul_sub, Matrix.sub_mul, mul_assoc C.inverse (pencil H₀ z), C₀.right,
    C.left, mul_one, one_mul]

theorem relative_diagonal_log_deriv (e r : ι → ℝ) (o s : κ → ℝ) (z : ℝ)
    (he : ∀ i, z ≠ e i) (hr : ∀ i, z ≠ r i)
    (ho : ∀ j, z ≠ o j) (hs : ∀ j, z ≠ s j) :
    HasDerivAt (fun t => Real.log (relativeBer (diagonal e) (diagonal r) (diagonal o) (diagonal s) t))
      (gradedResolvent (relative (virtualSpectrum e o) (virtualSpectrum r s)) z) z := by
  have h := relative_log_deriv (diagonal e) (diagonal r) (diagonal o) (diagonal s) z
    (diagonalCertificate e z he) (diagonalCertificate r z hr)
    (diagonalCertificate o z ho) (diagonalCertificate s z hs)
  simpa [relative, gradedResolvent, pairing_virtual, supertrace, diagonalCertificate] using h

/-- Drazin subtraction on both sides of the relative determinant:
stable resolvents plus the relative signed centralizer pole. -/
private lemma scalar_supertrace_drazin_shift (se se0 so so0 re re0 ro ro0 zinv : ℝ) :
    (se + zinv * re + -(so + zinv * ro)) + -((se0 + zinv * re0) + -(so0 + zinv * ro0)) =
      (se + -so) + -(se0 + -so0) + (zinv * re + zinv * -ro + zinv * -(re0 + -ro0)) := by
  ring

theorem relative_drazin_log_deriv (E E₀ : Matrix ι ι ℝ) (O O₀ : Matrix κ κ ℝ)
    (DE : DrazinPeirceSpectralResolvent.DrazinWitness E)
    (DE₀ : DrazinPeirceSpectralResolvent.DrazinWitness E₀)
    (DO : DrazinPeirceSpectralResolvent.DrazinWitness O)
    (DO₀ : DrazinPeirceSpectralResolvent.DrazinWitness O₀)
    (z : ℝ) (hz : z ≠ 0)
    (SE SE₀ : Matrix ι ι ℝ) (SO SO₀ : Matrix κ κ ℝ)
    (he : SE * pencil E z = DE.stable) (he' : pencil E z * SE = DE.stable)
    (hr : SE₀ * pencil E₀ z = DE₀.stable) (hr' : pencil E₀ z * SE₀ = DE₀.stable)
    (ho : SO * pencil O z = DO.stable) (ho' : pencil O z * SO = DO.stable)
    (hs : SO₀ * pencil O₀ z = DO₀.stable) (hs' : pencil O₀ z * SO₀ = DO₀.stable) :
    HasDerivAt (fun t => Real.log (relativeBer E E₀ O O₀ t))
      (supertrace SE SO - supertrace SE₀ SO₀ +
        z⁻¹ * (supertrace DE.radical DO.radical - supertrace DE₀.radical DO₀.radical)) z := by
  have hh := relative_log_deriv E E₀ O O₀ z
    (drazinResolventCertificate E DE z hz SE he he')
    (drazinResolventCertificate E₀ DE₀ z hz SE₀ hr hr')
    (drazinResolventCertificate O DO z hz SO ho ho')
    (drazinResolventCertificate O₀ DO₀ z hz SO₀ hs hs')
  apply hh.congr_deriv
  unfold supertrace
  simp only [DrazinPeirceSpectralResolvent.drazin_resolvent_trace, mul_add, sub_eq_add_neg]
  exact scalar_supertrace_drazin_shift _ _ _ _ _ _ _ _ _

/-- Schur/Birman–Schwinger finite perturbation determinant, normalized against
the uncoupled diagonal pencils. Both diagonal inverses are certified. -/
theorem relative_block_det (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (CA : InverseCertificate A) (CD : InverseCertificate D) :
    (Matrix.fromBlocks A B C D).det / (A.det * D.det) =
      (1-CA.inverse*B*CD.inverse*C).det := by
  rw [schur_spectral_factor A B C D CD]
  have h : effectiveBlock A B C D CD = A*(1-CA.inverse*B*CD.inverse*C) := by
    unfold effectiveBlock
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, CA.right, Matrix.one_mul]
  rw [h, Matrix.det_mul]
  field_simp [CA.det_ne_zero, CD.det_ne_zero]

end InfoGeometry.Canonical.RelativeBerezinianSchur
