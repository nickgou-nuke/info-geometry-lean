/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false

/-!
# Transversality for the Craik--Criminale amplitude equations

This owner isolates one exact Hilbert-space mechanism used by the
Craik--Criminale wave ansatz.  For the linear wavevector and amplitude
transport equations, it computes the derivative of their pairing as the
pressure defect.  Choosing the pressure coefficient to cancel that defect
makes the pairing stationary.  The theorem is local in time and makes no
assertion about global Euler regularity or finite-time singularity formation.
-/

namespace InfoGeometry.Analysis.CraikCriminaleTransversality

open InnerProductSpace

/-
#### BUCKET 1: CLOSED FINITE THEOREMS
The pressure-coefficient identity is proved for every real inner-product
space and continuous linear map, under the stated nonzero-vector condition.

#### BUCKET 2: CONDITIONAL THEOREMS FROM EXPLICIT HYPOTHESES
The pairing derivative identities assume the two pointwise derivative
equations for the wavevector and amplitude.  Those equations are hypotheses
of the theorem, not fields hidden inside a dynamics structure.

#### BUCKET 3: OPEN CLOSURE DEBT
The Euler PDE ansatz, its spatial pressure construction, and any global
singularity or regularity conclusion are not proved by this owner.
-/

/-- The pressure coefficient selected by the transverse Craik--Criminale
amplitude equation. -/
noncomputable def wavePressureCoeff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →L[ℝ] H) (k a : H) : ℝ :=
  2 * inner ℝ k (D a) / ‖k‖ ^ 2

/-- The defining quotient cancels the pressure defect whenever the wavevector
is nonzero. -/
theorem wavePressureCoeff_mul_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →L[ℝ] H) (k a : H) (hk : k ≠ 0) :
    wavePressureCoeff D k a * ‖k‖ ^ 2 = 2 * inner ℝ k (D a) := by
  unfold wavePressureCoeff
  have hnorm : ‖k‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  field_simp

/-- Along the Craik--Criminale transport equations, the derivative of the
wavevector--amplitude pairing is exactly the pressure defect
`p * ‖k‖^2 - 2 ⟪k, D a⟫`. -/
theorem hasDerivAt_pairing_pressure_defect
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : H →L[ℝ] H) (k a : ℝ → H) (p t : ℝ)
    (hk : HasDerivAt k (-(D.adjoint (k t))) t)
    (ha : HasDerivAt a (-D (a t) + p • k t) t) :
    HasDerivAt (fun s => inner ℝ (k s) (a s))
      (p * ‖k t‖ ^ 2 - 2 * inner ℝ (k t) (D (a t))) t := by
  have hpair := HasDerivAt.inner ℝ hk ha
  have hadj : inner ℝ (D.adjoint (k t)) (a t) =
      inner ℝ (k t) (D (a t)) := by
    simpa using (D.adjoint_inner_left (a t) (k t))
  have hself : inner ℝ (k t) (k t) = ‖k t‖ ^ 2 := by
    exact real_inner_self_eq_norm_sq (k t)
  convert hpair using 1
  · rw [inner_add_right, inner_neg_right, inner_smul_right,
      inner_neg_left, hadj, hself]
    ring

/-- With the pressure coefficient defined by its explicit quotient, the
wavevector--amplitude pairing has zero derivative at every time where the
transport equations hold and the wavevector is nonzero. -/
theorem hasDerivAt_pairing_eq_zero_of_wavePressureCoeff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : H →L[ℝ] H) (k a : ℝ → H) (t : ℝ)
    (hk : HasDerivAt k (-(D.adjoint (k t))) t)
    (ha : HasDerivAt a
      (-D (a t) + wavePressureCoeff D (k t) (a t) • k t) t)
    (hknz : k t ≠ 0) :
    HasDerivAt (fun s => inner ℝ (k s) (a s)) 0 t := by
  have h := hasDerivAt_pairing_pressure_defect D k a
    (wavePressureCoeff D (k t) (a t)) t hk ha
  have hcoeff := wavePressureCoeff_mul_norm_sq D (k t) (a t) hknz
  have hzero : wavePressureCoeff D (k t) (a t) * ‖k t‖ ^ 2 -
      2 * inner ℝ (k t) (D (a t)) = 0 := by rw [hcoeff]; ring
  simpa [hzero] using h

end InfoGeometry.Analysis.CraikCriminaleTransversality
