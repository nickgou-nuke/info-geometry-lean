/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.FiniteTomitaKuboMori

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.QuantumEntropyDualLogMean
open ModularLogarithmicMean FaithfulModularDrazin FiniteTomitaKuboMori
open Matrix
open scoped BigOperators

/-- Scalar entropy primitive (linear term chosen so its derivative is log). -/
def entropy (a : ℝ) : ℝ := a * Real.log a - a
def bregman (a b : ℝ) : ℝ := entropy a - entropy b - Real.log b * (a-b)

theorem entropy_derivative {a : ℝ} (ha : 0 < a) :
    HasDerivAt entropy (Real.log a) a := by
  unfold entropy
  convert (((hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne')).sub (hasDerivAt_id a)) using 1
  · rfl
  · simp [id, mul_inv_cancel₀ ha.ne']

theorem entropy_hessian {a : ℝ} (ha : 0 < a) :
    HasDerivAt (deriv entropy) a⁻¹ a := by
  apply (Real.hasDerivAt_log ha.ne').congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact (entropy_derivative (show 0 < x from hx)).deriv

theorem entropy_cubic {a : ℝ} (ha : 0 < a) :
    HasDerivAt (deriv (deriv entropy)) (-(a^2)⁻¹) a := by
  have hh := (hasDerivAt_id a).inv ha.ne'
  apply (show HasDerivAt (fun x : ℝ => x⁻¹) (-(a^2)⁻¹) a by
    convert hh using 1 <;> first | rfl | simp [id, div_eq_mul_inv])
    |>.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact (entropy_hessian (show 0 < x from hx)).deriv

theorem bregman_formula {a b : ℝ} :
    bregman a b = a*Real.log a-a*Real.log b-a+b := by
  unfold bregman entropy
  ring

theorem bregman_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ bregman a b := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h := mul_le_mul_of_nonneg_left hh ha.le
  rw [Real.log_div hb.ne' ha.ne'] at h
  have he : a*(b/a-1)=b-a := by field_simp [ha.ne']
  rw [he] at h
  rw [bregman_formula]
  linarith

theorem jeffreys_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bregman a b + bregman b a = (a-b)^2 / logMean a b := by
  have h := logMean_mul_logdiff ha hb
  have hn := (logMean_pos (a := a) hb).ne'
  apply (mul_right_cancel₀ hn)
  unfold bregman
  field_simp [hn]
  linear_combination (a-b)*h

/-- Real matrix of the logarithm's divided difference in a faithful eigenbasis. -/
def logHessian {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun ij => (logMean (p ij.1) (p ij.2))⁻¹)

theorem inverse_logMean_divided {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    (logMean a b)⁻¹ = (Real.log a-Real.log b)/(a-b) := by
  rw [logMean_formula ha hb h, inv_div]

theorem logHessian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) : (logHessian p).PosDef := by
  rw [logHessian, Matrix.posDef_diagonal_iff]
  exact fun ij => inv_pos.mpr (logMean_pos (hp ij.2))

theorem logHessian_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    logHessian p * kuboMatrix p = 1 ∧ kuboMatrix p * logHessian p = 1 := by
  exact ⟨(kuboCertificate p hp).left, (kuboCertificate p hp).right⟩

theorem logHessian_centralizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    logHessian p * zeroProjector p =
      diagonal (fun ij : Mode ι => (p ij.2)⁻¹) * zeroProjector p := by
  unfold logHessian zeroProjector
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ij
  by_cases h : gap p ij = 0
  · simp [h, gap, logMean, show Real.log (p ij.1)-Real.log (p ij.2)=0 from h]
  · simp [h]

def entropyAction {ι : Type*} (p : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (logMean (p i) (p j))⁻¹ * X i j

theorem entropy_susceptibility_inverse {ι : Type*} (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix ι ι ℝ) :
    entropyAction p (kuboAction p X) = X ∧ kuboAction p (entropyAction p X) = X := by
  constructor <;> ext i j <;> simp [entropyAction, kuboAction, ← mul_assoc,
    (logMean_pos (a := p i) (hp j)).ne']

/-- Divided difference of the logarithm, including the coinciding eigenvalues. -/
theorem logMean_inverse_dslope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logMean a b)⁻¹ = dslope Real.log b a := by
  by_cases h : a=b
  · subst a
    rw [logMean_same]
    simp [dslope, (Real.hasDerivAt_log hb.ne').deriv]
  · rw [inverse_logMean_divided ha hb h, dslope_of_ne _ h, slope_def_field]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real finite relative entropy in two spectral frames. The overlap
weights are squared entries of an orthogonal change of basis. -/
def spectralBregman (p q : ι → ℝ) (W : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, (W i j)^2 * bregman (p i) (q j)

theorem spectral_bregman_nonneg (p q : ι → ℝ) (W : Matrix ι ι ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) : 0 ≤ spectralBregman p q W := by
  unfold spectralBregman
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (bregman_nonneg (hp i) (hq j))

theorem spectral_bregman_trace (p q : ι → ℝ) (W : Matrix ι ι ℝ)
    (hrow : W*Wᵀ=1) (hcol : Wᵀ*W=1) :
    spectralBregman p q W =
      ((diagonal p) * (diagonal (fun i => Real.log (p i)) -
        W * diagonal (fun j => Real.log (q j)) * Wᵀ) -
        diagonal p + W * diagonal q * Wᵀ).trace := by
  have rsum (i : ι) : (∑ j, (W i j)^2) = 1 := by
    have hh := congrArg (fun A : Matrix ι ι ℝ => A i i) hrow
    simpa [Matrix.mul_apply, pow_two] using hh
  have csum (j : ι) : (∑ i, (W i j)^2) = 1 := by
    have hh := congrArg (fun A : Matrix ι ι ℝ => A j j) hcol
    simpa [Matrix.mul_apply, pow_two] using hh
  have hsplit (i j : ι) :
      (W i j)^2 * bregman (p i) (q j) =
        (W i j)^2*(p i*Real.log (p i)-p i) -
          p i*((W i j)*Real.log (q j)*W i j) + (W i j)^2*q j := by
    rw [bregman_formula]
    ring
  unfold spectralBregman
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, rsum, one_mul]
  have hqsum : (∑ i, ∑ j, (W i j)^2*q j) = ∑ j, q j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, csum, one_mul]
  rw [hqsum]
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Matrix.trace_mul_comm (W*diagonal q) Wᵀ, ← Matrix.mul_assoc Wᵀ W (diagonal q), hcol,
    Matrix.one_mul, Matrix.trace_diagonal]
  have htrace : (diagonal p * ((W * diagonal (fun j => Real.log (q j))) * Wᵀ)).trace =
      ∑ i, p i * ∑ j, W i j * Real.log (q j) * W i j := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [htrace]
  ring

/-- Actual trace relative-entropy positivity in arbitrary relative orthogonal
eigenframes, without imposing commutation between the two states. -/
theorem spectral_trace_bregman_nonneg (p q : ι → ℝ) (W : Matrix ι ι ℝ)
    (hrow : W*Wᵀ=1) (hcol : Wᵀ*W=1) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    0 ≤ ((diagonal p) * (diagonal (fun i => Real.log (p i)) -
        W * diagonal (fun j => Real.log (q j)) * Wᵀ) -
        diagonal p + W * diagonal q * Wᵀ).trace := by
  rw [← spectral_bregman_trace p q W hrow hcol]
  exact spectral_bregman_nonneg p q W hp hq

/-- Pointwise cubic resolvent trace before integration. Cyclicity makes
this trilinear expression symmetric even in noncommuting directions. -/
def cubicIntegrand (R X Y Z : Matrix ι ι ℝ) : ℝ :=
  -((X*R*Y*R*Z*R).trace+(X*R*Z*R*Y*R).trace)

theorem cubic_swap_last (R X Y Z : Matrix ι ι ℝ) :
    cubicIntegrand R X Y Z = cubicIntegrand R X Z Y := by
  unfold cubicIntegrand
  rw [add_comm]

theorem cubic_swap_first (R X Y Z : Matrix ι ι ℝ) :
    cubicIntegrand R X Y Z = cubicIntegrand R Y X Z := by
  unfold cubicIntegrand
  have h1 : (X*R*Y*R*Z*R).trace = (Y*R*Z*R*X*R).trace := by
    calc
      _ = ((X*R)*(Y*R*Z*R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y*R*Z*R)*(X*R)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : (X*R*Z*R*Y*R).trace = (Y*R*X*R*Z*R).trace := by
    calc
      _ = ((X*R*Z*R)*(Y*R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y*R)*(X*R*Z*R)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h1,h2,add_comm]

end InfoGeometry.Canonical.QuantumEntropyDualLogMean
