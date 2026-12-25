/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeExponentialHessian
import InfoGeometry.Canonical.Berezinian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
namespace InfoGeometry.Canonical.PrimeExponentialHessian

open Filter Set
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.Berezinian
open scoped Topology

namespace PrimeFamily
variable (P : PrimeFamily)

/-- Global inverse chosen on the image of the mean map; off-image values
are deliberately irrelevant. -/
def inverseMean : ℝ → ℝ := Function.invFun P.mean

theorem inverse_mean (t : ℝ) : P.inverseMean (P.mean t) = t :=
  Function.leftInverse_invFun P.mean_strictMono.injective t

theorem mean_strictDeriv (t : ℝ) : HasStrictDerivAt P.mean (P.hessian t) t :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Eventually.of_forall P.mean_derivative) (P.hessian_derivative t).continuousAt

theorem inverse_derivative (t : ℝ) :
    HasDerivAt P.inverseMean (P.hessian t)⁻¹ (P.mean t) :=
  ((P.mean_strictDeriv t).to_local_left_inverse (ne_of_gt (P.hessian_pos t))
    (Eventually.of_forall P.inverse_mean)).hasDerivAt

/-- Legendre-Fenchel potential on the attainable expectation coordinates. -/
def dualPotential (η : ℝ) := η * P.inverseMean η - P.potential (P.inverseMean η)

theorem dual_at_mean (t : ℝ) : P.dualPotential (P.mean t) = P.dualValue t := by
  unfold dualPotential dualValue
  rw [P.inverse_mean, mul_comm]

theorem dual_derivative (t : ℝ) : HasDerivAt P.dualPotential t (P.mean t) := by
  have hi := P.inverse_derivative t
  have hp := (P.potential_derivative (P.inverseMean (P.mean t))).comp (P.mean t) hi
  rw [P.inverse_mean] at hp
  have hh := ((hasDerivAt_id (P.mean t)).mul hi).sub hp
  convert hh using 1
  · rfl
  change t = 1 * P.inverseMean (P.mean t) + P.mean t * (P.hessian t)⁻¹ -
    P.mean t * (P.hessian t)⁻¹
  rw [P.inverse_mean]
  ring

/-- Convert any fact at every natural parameter to a local fact in the
expectation chart using the actual inverse function theorem. -/
theorem eventually_at_mean (t : ℝ) {Q : ℝ → Prop} (h : ∀ s, Q (P.mean s)) :
    ∀ᶠ η in 𝓝 (P.mean t), Q η := by
  rw [← (P.mean_strictDeriv t).map_nhds_eq (ne_of_gt (P.hessian_pos t))]
  exact Filter.eventually_map.2 (Eventually.of_forall h)

theorem dual_second_derivative (t : ℝ) :
    HasDerivAt (deriv P.dualPotential) (P.hessian t)⁻¹ (P.mean t) := by
  apply (P.inverse_derivative t).congr_of_eventuallyEq
  apply P.eventually_at_mean t
  intro s
  rw [P.inverse_mean, (P.dual_derivative s).deriv]

def dualHessian (η : ℝ) := deriv (deriv P.dualPotential) η

theorem dual_hessian_inverse (t : ℝ) : P.dualHessian (P.mean t) = (P.hessian t)⁻¹ :=
  (P.dual_second_derivative t).deriv

def logHessian (t : ℝ) := Real.log (P.hessian t)

def connection (t : ℝ) := P.cumulant3 t / P.hessian t

def curvature (t : ℝ) :=
  P.cumulant4 t / P.hessian t - (P.cumulant3 t / P.hessian t)^2

theorem log_hessian_derivative (t : ℝ) :
    HasDerivAt P.logHessian (P.connection t) t :=
  (P.hessian_derivative t).log (ne_of_gt (P.hessian_pos t))

theorem connection_derivative (t : ℝ) :
    HasDerivAt P.connection (P.curvature t) t := by
  have hh := (P.cumulant3_derivative t).div (P.hessian_derivative t)
    (ne_of_gt (P.hessian_pos t))
  convert hh using 1
  · rfl
  unfold curvature
  have hz : P.hessian t ≠ 0 := ne_of_gt (P.hessian_pos t)
  field_simp

theorem log_hessian_curvature (t : ℝ) :
    deriv (deriv P.logHessian) t = P.curvature t := by
  have h : deriv P.logHessian = P.connection :=
    funext (fun z => (P.log_hessian_derivative z).deriv)
  rw [h, (P.connection_derivative t).deriv]

/-- Pullback of the dual Hessian to the same natural coordinate. -/
def pulledDualLog (t : ℝ) := Real.log (P.dualHessian (P.mean t))

theorem pulledDualLog_eq : P.pulledDualLog = fun t => -P.logHessian t := by
  funext t
  rw [pulledDualLog, P.dual_hessian_inverse, Real.log_inv, logHessian]

theorem pulledDual_curvature (t : ℝ) :
    deriv (deriv P.pulledDualLog) t = -P.curvature t := by
  have h (s : ℝ) : HasDerivAt P.pulledDualLog (-P.connection s) s := by
    rw [P.pulledDualLog_eq]
    exact (P.log_hessian_derivative s).neg
  have he : deriv P.pulledDualLog = fun s => -P.connection s :=
    funext (fun s => (h s).deriv)
  rw [he]
  exact ((P.connection_derivative t).neg).deriv

/-- Expectation-coordinate derivative of log of the dual Hessian. -/
def dualLogHessian (η : ℝ) := Real.log (P.dualHessian η)

theorem dual_log_first (t : ℝ) :
    HasDerivAt P.dualLogHessian (-P.connection t * (P.hessian t)⁻¹) (P.mean t) := by
  have hh := ((P.log_hessian_derivative (P.inverseMean (P.mean t))).neg).comp
    (P.mean t) (P.inverse_derivative t)
  rw [P.inverse_mean] at hh
  apply hh.congr_of_eventuallyEq
  apply P.eventually_at_mean t
  intro s
  change P.dualLogHessian (P.mean s) = -P.logHessian (P.inverseMean (P.mean s))
  rw [P.inverse_mean, dualLogHessian, P.dual_hessian_inverse, Real.log_inv, logHessian]

def dualLogCurvature (t : ℝ) :=
  -P.cumulant4 t / P.hessian t ^ 3 +
    2 * P.cumulant3 t ^ 2 / P.hessian t ^ 4

/-- This is the second derivative in the expectation coordinate, not the
same-coordinate pullback above. The extra chain-rule term is essential. -/
theorem dual_log_curvature (t : ℝ) :
    deriv (deriv P.dualLogHessian) (P.mean t) = P.dualLogCurvature t := by
  have he : deriv P.dualLogHessian =ᶠ[𝓝 (P.mean t)]
      (fun η => -P.connection (P.inverseMean η) * (P.hessian (P.inverseMean η))⁻¹) := by
    apply P.eventually_at_mean t
    intro s
    rw [(P.dual_log_first s).deriv]
    simp only [P.inverse_mean]
  have hh' : HasDerivAt
      (fun η => -P.connection (P.inverseMean η) * (P.hessian (P.inverseMean η))⁻¹)
        (P.dualLogCurvature t) (P.mean t) := by
    -- use the derivative at the actual inverse-chart point
    have hc' := (P.connection_derivative (P.inverseMean (P.mean t))).neg.mul
      ((P.hessian_derivative (P.inverseMean (P.mean t))).inv
        (ne_of_gt (P.hessian_pos _)))
    have hh'' := hc'.comp (P.mean t) (P.inverse_derivative t)
    rw [P.inverse_mean] at hh''
    convert hh'' using 1
    · rfl
    change P.dualLogCurvature t =
      (-P.curvature t * (P.hessian t)⁻¹ + (-P.connection t) *
        (-P.cumulant3 t / P.hessian t ^ 2)) * (P.hessian t)⁻¹
    unfold dualLogCurvature curvature connection
    have hz : P.hessian t ≠ 0 := ne_of_gt (P.hessian_pos t)
    field_simp
    ring
  exact (hh'.congr_of_eventuallyEq he).deriv

end PrimeFamily

/-- Scalar graded Hessian Berezinian on a common natural parameter. -/
def hessianBer (P Q : PrimeFamily) (t : ℝ) : ℝ :=
  ber (P.hessian t) (Q.hessian t) (ne_of_gt (Q.hessian_pos t))

def logBer (P Q : PrimeFamily) (t : ℝ) := Real.log (hessianBer P Q t)

def berConnection (P Q : PrimeFamily) (t : ℝ) := P.connection t - Q.connection t

def berCurvature (P Q : PrimeFamily) (t : ℝ) := P.curvature t - Q.curvature t

theorem ber_log_eq (P Q : PrimeFamily) (t : ℝ) :
    logBer P Q t = P.logHessian t - Q.logHessian t := by
  unfold logBer hessianBer ber PrimeFamily.logHessian
  exact Real.log_div (ne_of_gt (P.hessian_pos t)) (ne_of_gt (Q.hessian_pos t))

theorem ber_connection (P Q : PrimeFamily) (t : ℝ) :
    HasDerivAt (logBer P Q) (berConnection P Q t) t := by
  have hh := (P.log_hessian_derivative t).sub (Q.log_hessian_derivative t)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (fun s => ber_log_eq P Q s))

theorem ber_curvature (P Q : PrimeFamily) (t : ℝ) :
    HasDerivAt (berConnection P Q) (berCurvature P Q t) t :=
  (P.connection_derivative t).sub (Q.connection_derivative t)

theorem ber_curvature_comparison (P Q : PrimeFamily) (t : ℝ) :
    deriv (deriv (logBer P Q)) t = berCurvature P Q t := by
  have h : deriv (logBer P Q) = berConnection P Q :=
    funext (fun s => (ber_connection P Q s).deriv)
  rw [h, (ber_curvature P Q t).deriv]

def dualBer (P Q : PrimeFamily) (t : ℝ) : ℝ :=
  ber (P.dualHessian (P.mean t)) (Q.dualHessian (Q.mean t))
    (by rw [Q.dual_hessian_inverse]; exact inv_ne_zero (ne_of_gt (Q.hessian_pos t)))

theorem dualBer_reciprocal (P Q : PrimeFamily) (t : ℝ) :
    dualBer P Q t = (hessianBer P Q t)⁻¹ := by
  unfold dualBer hessianBer ber
  rw [P.dual_hessian_inverse, Q.dual_hessian_inverse]
  field_simp [ne_of_gt (P.hessian_pos t), ne_of_gt (Q.hessian_pos t)]

theorem dualBer_curvature_comparison (P Q : PrimeFamily) (t : ℝ) :
    deriv (deriv (fun s => Real.log (dualBer P Q s))) t = -berCurvature P Q t := by
  have h (s : ℝ) : HasDerivAt (fun z => Real.log (dualBer P Q z))
      (-berConnection P Q s) s := by
    apply ((ber_connection P Q s).neg).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => by
      change Real.log (dualBer P Q z) = -Real.log (hessianBer P Q z)
      rw [dualBer_reciprocal, Real.log_inv])
  have he : deriv (fun s => Real.log (dualBer P Q s)) = fun s => -berConnection P Q s :=
    funext (fun s => (h s).deriv)
  rw [he]
  exact ((ber_curvature P Q t).neg).deriv

end InfoGeometry.Canonical.PrimeExponentialHessian
