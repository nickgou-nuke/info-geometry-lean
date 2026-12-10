/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.FiniteMatrixJacobiDerivative
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

namespace InfoGeometry.Analysis.NoncommutativeJacobiLiouvilleFlow

open scoped Matrix

/-- Along a differentiable curve that is locally unitary, the analytic right
logarithmic velocity `U† U'` is skew-adjoint. This uses an actual derivative
and the local unitary equation; it does not identify the quantity with a
scattering time delay or assert spectral-shift results. -/
theorem hasDerivAt_unitary_right_logarithmic_velocity_skew
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [StarRing B]
    [StarModule ℝ B] [ContinuousStar B]
    {U : ℝ → B} {U' : B} {t : ℝ}
    (hU : HasDerivAt U U' t)
    (hunitary : ∀ᶠ s in nhds t, star (U s) * U s = 1) :
    star (star (U t) * U') = -(star (U t) * U') := by
  have hstar : HasDerivAt (fun s => star (U s)) (star U') t := hU.star
  have hprod : HasDerivAt (fun s => star (U s) * U s)
      (star U' * U t + star (U t) * U') t := hstar.mul hU
  have hconst : HasDerivAt (fun _ : ℝ => (1 : B)) 0 t := hasDerivAt_const t 1
  have hEq : (fun s => star (U s) * U s) =ᶠ[nhds t] fun _ : ℝ => (1 : B) := by
    filter_upwards [hunitary] with s hs
    exact hs
  have hsame : HasDerivAt (fun s => star (U s) * U s) 0 t :=
    hconst.congr_of_eventuallyEq hEq
  have hzero : star U' * U t + star (U t) * U' = 0 := hprod.unique hsame
  calc
    star (star (U t) * U') = star U' * U t := by rw [star_mul, star_star]
    _ = -(star (U t) * U') := eq_neg_of_add_eq_zero_left hzero

/-- The right logarithmic velocity of a product is the sum of the first
velocity and the second velocity conjugated by the first curve. -/
theorem rightLogVelocity_mul
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {X Y : ℝ → B} {x' y' : B} {t : ℝ}
    (hX : HasDerivAt X x' t) (hY : HasDerivAt Y y' t)
    (hx : IsUnit (X t)) (hy : IsUnit (Y t)) :
    deriv (fun s => X s * Y s) t * Ring.inverse (X t * Y t) =
      x' * Ring.inverse (X t) + X t * (y' * Ring.inverse (Y t)) * Ring.inverse (X t) := by
  rw [(hX.fun_mul hY).deriv, Ring.inverse_mul (Or.inl hx), add_mul]
  simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ hy]

/-- In a normed algebra with differentiable inversion on units, the Riccati
equation for `Xdot * X⁻¹` is equivalent to the linear equation for `Xddot`.
Taking `Xdot = deriv X` gives a second-order equation for `X`. The coefficient
acts on the left. -/
theorem hasDerivAt_rightLogVelocity_riccati_iff
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [HasSummableGeomSeries B]
    {X Xdot : ℝ → B} {Xddot P : B} {t : ℝ}
    (hX : HasDerivAt X (Xdot t) t) (hXdot : HasDerivAt Xdot Xddot t)
    (hunit : IsUnit (X t)) :
    let A : ℝ → B := fun s => Xdot s * Ring.inverse (X s)
    HasDerivAt A (-(A t * A t) - P) t ↔ Xddot + P * X t = 0 := by
  intro A
  have hInv : HasDerivAt (fun s => Ring.inverse (X s))
      (-(Ring.inverse (X t) * Xdot t * Ring.inverse (X t))) t := by
    rcases hunit with ⟨u, hu⟩
    have hval : Ring.inverse (X t) = (↑u⁻¹ : B) := by
      rw [← hu, Ring.inverse_unit]
    simpa [hval, mul_assoc, Function.comp_def] using
      (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hX hu
  have hA : HasDerivAt A (Xddot * Ring.inverse (X t) - A t * A t) t := by
    simpa [A, mul_neg, mul_assoc, sub_eq_add_neg] using hXdot.fun_mul hInv
  have hleft := Ring.inverse_mul_cancel (X t) hunit
  have hright := Ring.mul_inverse_cancel (X t) hunit
  constructor
  · intro h
    have heq : Xddot * Ring.inverse (X t) = -P := by
      have he := hA.unique h
      calc
        _ = (Xddot * Ring.inverse (X t) - A t * A t) + A t * A t := by abel
        _ = (-(A t * A t) - P) + A t * A t := congrArg (· + A t * A t) he
        _ = -P := by abel
    have he := congrArg (fun z => z * X t) heq
    have hddot : Xddot = -(P * X t) := by
      simpa only [mul_assoc, hleft, mul_one, neg_mul] using he
    rw [hddot, neg_add_cancel]
  · intro h
    have hddot := eq_neg_of_add_eq_zero_left h
    have heq : Xddot * Ring.inverse (X t) = -P := by
      rw [hddot, neg_mul, mul_assoc, hright, mul_one]
    rw [heq] at hA
    exact hA.congr_deriv (by abel)

/-- For the expansion `Θ = 2 * logDeriv ρ`, the scalar focusing equation is
equivalent to the linear equation for `ρ` at any point where `ρ` is nonzero. -/
theorem hasDerivAt_expansion_riccati_iff
    {ρ : ℝ → ℝ} {ρddot P t : ℝ} (hρ : DifferentiableAt ℝ ρ t)
    (hρdot : HasDerivAt (deriv ρ) ρddot t) (hne : ρ t ≠ 0) :
    let Θ : ℝ → ℝ := fun s => 2 * logDeriv ρ s
    HasDerivAt Θ (-(1 / 2 : ℝ) * (Θ t) ^ 2 - 2 * P) t ↔
      ρddot + P * ρ t = 0 := by
  intro Θ
  let A : ℝ → ℝ := logDeriv ρ
  have hRic : HasDerivAt A (-(A t * A t) - P) t ↔ ρddot + P * ρ t = 0 := by
    simpa only [A, Ring.inverse_eq_inv, ← div_eq_mul_inv, ← logDeriv_apply] using
      (hasDerivAt_rightLogVelocity_riccati_iff hρ.hasDerivAt hρdot (isUnit_iff_ne_zero.mpr hne)
        (P := P))
  constructor
  · intro h
    apply hRic.mp
    have hhalf := h.const_mul (1 / 2 : ℝ)
    have hfun : (fun s => (1 / 2 : ℝ) * Θ s) = A := by
      funext s
      dsimp [Θ, A]
      ring
    rw [hfun] at hhalf
    apply hhalf.congr_deriv
    dsimp [Θ, A]
    ring
  · intro h
    apply ((hRic.mpr h).const_mul (2 : ℝ)).congr_deriv
    dsimp [Θ, A]
    ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/--
Trace-cyclicity for the left-generator conjugate `U⁻¹ * (A * U)`.

This is the noncommutative readout step: the trace collapses the similarity
conjugate to the bare generator without any commuting property.
-/
theorem trace_conjugate_left_generator
    (U A : Matrix n n ℝ) (hU : IsUnit U) :
    Matrix.trace (U⁻¹ * (A * U)) = Matrix.trace A := by
  have hdetU : IsUnit U.det :=
    (Matrix.isUnit_iff_isUnit_det U).mp hU
  calc
    Matrix.trace (U⁻¹ * (A * U))
        = Matrix.trace ((U⁻¹ * A) * U) := by
            rw [mul_assoc]
    _ = Matrix.trace ((U * U⁻¹) * A) := by
          exact Matrix.trace_mul_cycle (U⁻¹) A U
    _ = Matrix.trace ((1 : Matrix n n ℝ) * A) := by
          have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdetU
          rw [hmul]
    _ = Matrix.trace A := by simp

/--
Jacobi--Liouville determinant derivative for a noncommutative left-generator
matrix path `U' = A(t) * U(t)`.

No commuting property is used.  The determinant derivative is reduced to the
generator trace only after the similarity-conjugate trace is collapsed by
cyclicity.
-/
theorem hasDerivAt_det_of_left_generator
    {U A : ℝ → Matrix n n ℝ} {t : ℝ}
    (hU : ∀ i j : n, HasDerivAt (fun u : ℝ => U u i j) ((A t * U t) i j) t)
    (hInv : IsUnit (U t)) :
    HasDerivAt
      (fun u : ℝ => (U u).det)
      ((U t).det * Matrix.trace (A t))
      t := by
  have hdet :=
    InfoGeometry.Analysis.FiniteMatrixJacobiDerivative.hasDerivAt_det_of_hasDerivAt_matrix
      (J := U) (Jdot := A t * U t) (t := t) hU hInv
  have htrace :
      Matrix.trace ((U t)⁻¹ * (A t * U t)) = Matrix.trace (A t) := by
    simpa [mul_assoc] using
      trace_conjugate_left_generator (U := U t) (A := A t) hInv
  simpa [htrace, mul_assoc] using hdet

/--
Determinant flow readout for a noncommutative generator path.

This is the exact operator-level Liouville/Jacobi statement:
the determinant derivative is the determinant times the generator trace.
-/
theorem det_derivative_left_generator
    {U A : ℝ → Matrix n n ℝ} {t : ℝ}
    (hU : ∀ i j : n, HasDerivAt (fun u : ℝ => U u i j) ((A t * U t) i j) t)
    (hInv : IsUnit (U t)) :
    deriv (fun u : ℝ => (U u).det) t =
      (U t).det * Matrix.trace (A t) :=
  (hasDerivAt_det_of_left_generator (U := U) (A := A) (t := t) hU hInv).deriv

/-- The noncommutative left-generator determinant law projects to Mathlib's
scalar logarithmic derivative. Invertibility is used only to ensure the
determinant denominator is nonzero. -/
theorem logDeriv_det_of_left_generator
    {U A : ℝ → Matrix n n ℝ} {t : ℝ}
    (hU : ∀ i j : n, HasDerivAt (fun u : ℝ => U u i j) ((A t * U t) i j) t)
    (hInv : IsUnit (U t)) :
    logDeriv (fun u : ℝ => (U u).det) t = Matrix.trace (A t) := by
  rw [logDeriv_apply, det_derivative_left_generator (U := U) (A := A) hU hInv]
  have hdet : (U t).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (U t)).mp hInv |>.ne_zero
  field_simp [hdet]

end InfoGeometry.Analysis.NoncommutativeJacobiLiouvilleFlow
