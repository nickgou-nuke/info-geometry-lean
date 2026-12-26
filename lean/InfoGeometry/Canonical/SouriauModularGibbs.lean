/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance
import InfoGeometry.Canonical.GradedSpectralResolvent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauModularGibbs
open SouriauFiniteGibbsEquivariance Matrix
open scoped BigOperators
variable {X : Type*} [Fintype X] [Nonempty X]

def costRay (C A : X → ℝ) (t : ℝ) (x : X) : ℝ := C x + t * A x
def modularEnergy (C : X → ℝ) (x : X) : ℝ := -Real.log (probability C x)
def centered (C A : X → ℝ) (x : X) : ℝ := A x - expectation C A
def relativeEigenvalue (C : X → ℝ) (x y : X) : ℝ := probability C x / probability C y

theorem probability_pos (C : X → ℝ) (x : X) : 0 < probability C x :=
  div_pos (Real.exp_pos _) (partition_pos C)

theorem modular_energy_formula (C : X → ℝ) (x : X) :
    modularEnergy C x = C x + Real.log (partition C) := by
  unfold modularEnergy probability
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos C).ne', Real.log_exp]
  ring

theorem modular_energy_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x+c) (x : X) :
    modularEnergy D (e x) = modularEnergy C x := by
  unfold modularEnergy
  rw [probability_transport C D e c h]

theorem relative_modular_log (C : X → ℝ) (x y : X) :
    -Real.log (relativeEigenvalue C x y) = C x - C y := by
  unfold relativeEigenvalue
  rw [Real.log_div (probability_pos C x).ne' (probability_pos C y).ne']
  have hx := modular_energy_formula C x
  have hy := modular_energy_formula C y
  unfold modularEnergy at hx hy
  linarith

theorem relative_modular_inverse (C : X → ℝ) (x y : X) :
    relativeEigenvalue C x y * relativeEigenvalue C y x = 1 := by
  unfold relativeEigenvalue
  field_simp [(probability_pos C x).ne', (probability_pos C y).ne']

theorem partition_ray_derivative (C A : X → ℝ) :
    HasDerivAt (fun t : ℝ => partition (costRay C A t))
      (-(∑ x, Real.exp (-C x) * A x)) 0 := by
  unfold partition
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro x _
  have h := ((((hasDerivAt_id (0:ℝ)).mul_const (A x)).const_add (C x)).neg).exp
  convert h using 1
  · rfl
  · simp

theorem massieu_ray_derivative (C A : X → ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (partition (costRay C A t)))
      (-expectation C A) 0 := by
  have hz : partition (costRay C A 0) = partition C := by
    congr 1
    funext x
    simp [costRay]
  have h := (partition_ray_derivative C A).log (by rw [hz]; exact (partition_pos C).ne')
  rw [hz] at h
  convert h using 1
  unfold expectation probability
  simp only [div_eq_mul_inv, neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem modular_score_derivative (C A : X → ℝ) (x : X) :
    HasDerivAt (fun t : ℝ => modularEnergy (costRay C A t) x) (centered C A x) 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).mul_const (A x)).const_add (C x)).add
    (massieu_ray_derivative C A)
  convert h using 1
  · funext t
    rw [modular_energy_formula]
    rfl
  · simp [centered]
    ring

theorem centered_mean_zero (C A : X → ℝ) : expectation C (centered C A) = 0 := by
  unfold expectation centered
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, probability_sum, one_mul]
  unfold expectation
  exact sub_self _

theorem covariance_centered (C A B : X → ℝ) :
    covariance C A B = expectation C (fun x => centered C A x * centered C B x) := by
  unfold covariance
  let m := expectation C A
  let n := expectation C B
  change expectation C (fun x => A x * B x) - m*n =
    ∑ x, probability C x * ((A x-m)*(B x-n))
  have hh (x : X) : probability C x * ((A x-m)*(B x-n)) =
      probability C x * (A x*B x) - n*(probability C x*A x) -
        m*(probability C x*B x) + (m*n)*probability C x := by ring
  simp_rw [hh]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, probability_sum]
  change expectation C (fun x => A x * B x) - m*n =
    expectation C (fun x => A x * B x) - n*m - m*n + m*n*1
  ring

theorem covariance_positive (C A : X → ℝ) : 0 ≤ covariance C A A := by
  rw [covariance_centered]
  unfold expectation
  exact Finset.sum_nonneg fun x _ => mul_nonneg (probability_pos C x).le (mul_self_nonneg _)

theorem covariance_strict_pos (C A : X → ℝ) (x : X) (hx : centered C A x ≠ 0) :
    0 < covariance C A A := by
  rw [covariance_centered]
  unfold expectation
  exact lt_of_lt_of_le (mul_pos (probability_pos C x) (mul_self_pos.mpr hx))
    (Finset.single_le_sum (fun y _ => mul_nonneg (probability_pos C y).le
      (mul_self_nonneg (centered C A y))) (Finset.mem_univ x))

theorem exp_neg_modular_energy (C : X → ℝ) (x : X) :
    Real.exp (-modularEnergy C x) = probability C x := by
  unfold modularEnergy
  rw [neg_neg, Real.exp_log (probability_pos C x)]

theorem probability_ray_derivative (C A : X → ℝ) (x : X) :
    HasDerivAt (fun t : ℝ => probability (costRay C A t) x)
      (-probability C x * centered C A x) 0 := by
  have hh := ((modular_score_derivative C A x).neg).exp
  convert hh using 1
  · funext t
    change probability (costRay C A t) x = Real.exp (-modularEnergy (costRay C A t) x)
    rw [exp_neg_modular_energy]
  · change -probability C x * centered C A x = Real.exp (-modularEnergy (costRay C A 0) x) * -centered C A x
    rw [exp_neg_modular_energy]
    have hz : costRay C A 0 = C := by funext y; simp [costRay]
    rw [hz]
    ring

theorem expectation_ray_derivative (C A B : X → ℝ) :
    HasDerivAt (fun t : ℝ => expectation (costRay C A t) B)
      (-covariance C A B) 0 := by
  have hh : HasDerivAt (fun t : ℝ => expectation (costRay C A t) B)
      (∑ x, (-probability C x * centered C A x)*B x) 0 := by
    unfold expectation
    apply HasDerivAt.fun_sum
    intro x _
    exact (probability_ray_derivative C A x).mul_const (B x)
  convert hh using 1
  unfold covariance centered expectation
  let m := ∑ x, probability C x * A x
  change -(∑ x, probability C x * (A x * B x) - m * ∑ x, probability C x * B x) =
    ∑ x, -probability C x * (A x-m)*B x
  have hterm (x : X) : -probability C x * (A x-m)*B x =
      -(probability C x*(A x*B x)) + m*(probability C x*B x) := by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem massieu_ray_derivative_at (C A : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (partition (costRay C A s)))
      (-expectation (costRay C A t) A) t := by
  have hh := (massieu_ray_derivative (costRay C A t) A).comp_of_eq t
    ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  simp only [mul_one] at hh
  convert hh using 1
  funext s
  congr 2
  funext x
  simp [costRay]
  ring

theorem massieu_ray_hessian (C A : X → ℝ) :
    HasDerivAt (deriv (fun s : ℝ => Real.log (partition (costRay C A s))))
      (covariance C A A) 0 := by
  have hh : deriv (fun s : ℝ => Real.log (partition (costRay C A s))) =
      fun t => -expectation (costRay C A t) A :=
    funext fun t => (massieu_ray_derivative_at C A t).deriv
  rw [hh]
  convert (expectation_ray_derivative C A A).neg using 1
  ring

variable [DecidableEq X]
/-- Finite diagonal density and energy operators. -/
def densityMatrix (C : X → ℝ) : Matrix X X ℝ := diagonal (probability C)
def modularMatrix (C : X → ℝ) : Matrix X X ℝ := diagonal (modularEnergy C)
theorem density_trace (C : X → ℝ) : (densityMatrix C).trace = 1 := by
  simp [densityMatrix, probability_sum]
theorem density_det_pos (C : X → ℝ) : 0 < (densityMatrix C).det := by
  rw [densityMatrix, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => probability_pos C i

theorem relative_modular_matrix_action (C : X → ℝ) (A : Matrix X X ℝ) (x y : X) :
    (modularMatrix C * A - A * modularMatrix C) x y = (C x-C y)*A x y := by
  simp [modularMatrix, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    modular_energy_formula]
  ring

end InfoGeometry.Canonical.SouriauModularGibbs
