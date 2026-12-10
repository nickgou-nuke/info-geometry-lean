/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ComplexMatrixJacobi
import InfoGeometry.Analysis.NoncommutativeJacobiLiouvilleFlow
import InfoGeometry.Physics.ApolloniusCayleyScatteringBridge
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

open Real Complex
open scoped Topology

noncomputable section

namespace InfoGeometry.Physics.WignerSmithKrein

/-!
# Wigner–Smith logarithmic velocity and a scalar Cayley model

A differentiable unitary curve has a skew-adjoint left logarithmic velocity.
Multiplication by the complex scalar `-I` produces a self-adjoint operator.
For the existing scalar Cayley model, this expression in the real parameter
equals `1 / (1 / 4 + t ^ 2)`, with explicit bounds and symmetry below.
-/

/-- The scalar Casimir parameter of the Cayley model:
    $\lambda(t) = 1/4 + t^2$. -/
def casimirEigenvalue (t : ℝ) : ℝ :=
  1 / 4 + t ^ 2

/-- The Wigner-Smith quantum time delay functional:
    $\tau(t) = \frac{1}{1/4 + t^2}$. -/
def wignerSmithTimeDelay (t : ℝ) : ℝ :=
  1 / casimirEigenvalue t

section UnitaryCurve

variable {A : Type*} [NormedRing A] [StarRing A] [ContinuousStar A]
  [NormedAlgebra ℝ A] [StarModule ℝ A]

/-- In units with `ℏ = 1`, the Wigner–Smith expression of a differentiable
unitary curve is self-adjoint. The real parameter represents energy in a scattering model. -/
theorem isSelfAdjoint_wignerSmith_of_hasDerivAt [Module ℂ A] [StarModule ℂ A]
    {U : ℝ → A} {v : A} {t : ℝ} (hU : HasDerivAt U v t)
    (hunit : ∀ᶠ s in 𝓝 t, star (U s) * U s = 1) :
    IsSelfAdjoint ((-Complex.I) • (star (U t) * v)) := by
  apply isSelfAdjoint_smul_of_mem_skewAdjoint
  · change star (-Complex.I) = -(-Complex.I)
    simp
  · change star (star (U t) * v) = -(star (U t) * v)
    exact InfoGeometry.Analysis.NoncommutativeJacobiLiouvilleFlow.hasDerivAt_unitary_right_logarithmic_velocity_skew
      hU hunit

end UnitaryCurve

open scoped Matrix.Norms.L2Operator in
/-- The trace of the finite-channel Wigner–Smith operator is the logarithmic
velocity of the determinant multiplied by `-I`, in units with `ℏ = 1`. -/
theorem trace_wignerSmith_eq_neg_I_mul_logDeriv_det
    {n : Type*} [Fintype n] [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {v : Matrix n n ℂ} {t : ℝ}
    (hU : HasDerivAt U v t) (hunitary : U t ∈ unitary (Matrix n n ℂ)) :
    Matrix.trace ((-Complex.I) • (star (U t) * v)) =
      -Complex.I * logDeriv (fun s => (U s).det) t := by
  have hEntries (i j : n) : HasDerivAt (fun s => U s i j) (v i j) t :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hU
  have hUnit : IsUnit (U t) := Unitary.isUnit_coe (U := ⟨U t, hunitary⟩)
  have hdetUnit := (Matrix.isUnit_iff_isUnit_det (U t)).mp hUnit
  have hinv : (U t)⁻¹ = star (U t) := by
    rw [← one_mul ((U t)⁻¹), ← Unitary.star_mul_self_of_mem hunitary,
      mul_assoc, Matrix.mul_nonsing_inv _ hdetUnit, mul_one]
  have hdet := InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hUnit
  rw [Matrix.trace_smul, smul_eq_mul, logDeriv_apply, hdet.deriv, hinv,
    mul_comm ((U t).det), mul_div_cancel_right₀ _ hdetUnit.ne_zero]

/-- 🏆 THEOREM 1: Casimir strictly positive for all $t \in \mathbb{R}$. -/
theorem casimir_pos (t : ℝ) :
    0 < casimirEigenvalue t := by
  dsimp [casimirEigenvalue]
  have h_sq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

/-- 🏆 THEOREM 2: Casimir non-zero for all $t \in \mathbb{R}$. -/
theorem casimir_ne_zero (t : ℝ) :
    casimirEigenvalue t ≠ 0 :=
  ne_of_gt (casimir_pos t)

/-- The existing Cayley scattering amplitude has the stated scalar Wigner–Smith
delay when differentiated in its real parameter, with `ℏ = 1`. -/
theorem boundarySMatrix_wignerSmith (t : ℝ) :
    -Complex.I * logDeriv ApolloniusCayleyScattering.boundarySMatrix t =
      (wignerSmithTimeDelay t : ℂ) := by
  let f : ℝ → ℂ := fun s => 1 / 2 + Complex.I * (s : ℂ)
  let g : ℝ → ℂ := fun s => 1 / 2 - Complex.I * (s : ℂ)
  have hI : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have hf := hI.const_add (1 / 2 : ℂ)
  have hg := hI.const_sub (1 / 2 : ℂ)
  have hf' : HasDerivAt f Complex.I t := hf
  have hg' : HasDerivAt g (-Complex.I) t := hg
  have hg0 : g t ≠ 0 := ApolloniusCayleyScattering.denom_ne_zero t
  have hf0 : f t ≠ 0 := by
    intro h
    apply hg0
    have hconj : starRingEnd ℂ (f t) = g t := ApolloniusCayleyScattering.conj_denom t
    rw [← hconj, h, map_zero]
  have hprod : f t * g t = (casimirEigenvalue t : ℂ) := by
    dsimp [f, g, casimirEigenvalue]
    push_cast
    linear_combination -(t : ℂ) ^ 2 * Complex.I_mul_I
  have hsum : g t + f t = 1 := by
    dsimp [f, g]
    ring
  change -Complex.I * logDeriv (f / g) t = _
  rw [logDeriv_div t hf0 hg0 hf'.differentiableAt hg'.differentiableAt,
    logDeriv_apply, logDeriv_apply, hf'.deriv, hg'.deriv]
  have hquot : Complex.I / f t - -Complex.I / g t =
      Complex.I * (g t + f t) / (f t * g t) := by
    field_simp [hf0, hg0]
    ring
  rw [hquot, hsum, mul_one, hprod, ← mul_div_assoc, neg_mul, Complex.I_mul_I, neg_neg]
  simp [wignerSmithTimeDelay]

/-- 🏆 THEOREM 3: Exact reciprocal Casimir coupling:
    $\tau(t) \cdot \lambda(t) = 1$. -/
theorem wigner_smith_casimir_product (t : ℝ) :
    wignerSmithTimeDelay t * casimirEigenvalue t = 1 := by
  dsimp [wignerSmithTimeDelay]
  exact div_mul_cancel₀ 1 (casimir_ne_zero t)

/-- The model delay takes its maximum value at zero. -/
theorem wigner_smith_zero :
    wignerSmithTimeDelay 0 = 4 := by
  dsimp [wignerSmithTimeDelay, casimirEigenvalue]
  norm_num

/-- The model delay is even in the real parameter. -/
theorem wigner_smith_neg (t : ℝ) :
    wignerSmithTimeDelay (-t) = wignerSmithTimeDelay t := by
  dsimp [wignerSmithTimeDelay, casimirEigenvalue]
  ring

/-- Strict positivity of the Cayley model delay:
    $\tau(t) > 0$. -/
theorem wigner_smith_pos (t : ℝ) :
    0 < wignerSmithTimeDelay t := by
  dsimp [wignerSmithTimeDelay]
  exact one_div_pos.mpr (casimir_pos t)

/-- Upper bound for the Cayley model delay:
    For all $t \in \mathbb{R}$, $\tau(t) \le 4$. -/
theorem wigner_smith_le_four (t : ℝ) :
    wignerSmithTimeDelay t ≤ 4 := by
  dsimp [wignerSmithTimeDelay, casimirEigenvalue]
  have h_den : 1 / 4 ≤ 1 / 4 + t ^ 2 := by
    have h_sq : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  have h_pos : 0 < (1 / 4 : ℝ) := by norm_num
  have h_inv := one_div_le_one_div_of_le h_pos h_den
  norm_num at h_inv
  rwa [one_div]

/-- 🏆 THEOREM 8: Strict monotonicity:
    For $0 \le t_1 < t_2$, $\tau(t_2) < \tau(t_1)$. -/
theorem wigner_smith_strict_anti_mono {t1 t2 : ℝ} (h1 : 0 ≤ t1) (h12 : t1 < t2) :
    wignerSmithTimeDelay t2 < wignerSmithTimeDelay t1 := by
  dsimp [wignerSmithTimeDelay, casimirEigenvalue]
  have h_sq : t1 ^ 2 < t2 ^ 2 := by
    exact pow_lt_pow_left₀ h12 h1 (by decide)
  have h_den : 1 / 4 + t1 ^ 2 < 1 / 4 + t2 ^ 2 := by linarith
  have h_pos1 : 0 < 1 / 4 + t1 ^ 2 := by
    have h_sq1 : 0 ≤ t1 ^ 2 := sq_nonneg t1
    linarith
  exact one_div_lt_one_div_of_lt h_pos1 h_den

/-- The scalar Cayley model's normalization, symmetry, bounds, and monotonicity. -/
theorem certified_wigner_smith_krein_synthesis (t : ℝ) :
    (wignerSmithTimeDelay 0 = 4) ∧
    (wignerSmithTimeDelay (-t) = wignerSmithTimeDelay t) ∧
    (wignerSmithTimeDelay t * casimirEigenvalue t = 1) ∧
    (0 < wignerSmithTimeDelay t) ∧
    (wignerSmithTimeDelay t ≤ 4) ∧
    (∀ {t1 t2 : ℝ}, 0 ≤ t1 → t1 < t2 → wignerSmithTimeDelay t2 < wignerSmithTimeDelay t1) :=
  ⟨wigner_smith_zero,
   wigner_smith_neg t,
   wigner_smith_casimir_product t,
   wigner_smith_pos t,
   wigner_smith_le_four t,
   fun h1 h12 => wigner_smith_strict_anti_mono h1 h12⟩

#print axioms certified_wigner_smith_krein_synthesis

end InfoGeometry.Physics.WignerSmithKrein
