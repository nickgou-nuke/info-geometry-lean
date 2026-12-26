/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PeirceQuantumGeometricTensor
import InfoGeometry.Physics.ConfluentOnsagerWeilPolarization

/-!
# Cartan Projected Maurer-Cartan Curvature, de Rham Closedness, and BKM Metric Pullback

Unifies:
1. `PeirceQuantumGeometricTensor` (`qgt`, `qgtSym`, `qgtSkew`, `qgtCurvature`)
2. Cartan's projected Maurer-Cartan equation for an idempotent `P^2 = P`, `Q = 1 - P`:
   - `cartan_maurerCartan_projected_curvature`: flatness `dΘ + Θ ∧ Θ = 0` projects to
     `F_P(X, Y) = -(P Θ(X) Q * Q Θ(Y) P - P Θ(Y) Q * Q Θ(X) P) = -qgtCurvature P (Θ X) (Θ Y)`.
   - `cartan_soldering_qgt_identification`: `e₊(X) * e₋(Y) = qgt P (Θ X) (Θ Y)`,
     splitting into the symmetric soldering metric `qgtSym` and skew curvature `qgtSkew`.
3. `maurerCartan_trace_curvature_vanishes`: for matrix-valued flat `Θ`,
   `Tr(dΘ(X, Y)) = 0` (de Rham closedness of `Tr(Θ)`).
4. `soldering_bkm_metric_pullback`: pulling back `ConfluentOnsagerWeilPolarization.bkmForm rho`
   along the soldering map `e(x) = Q * Θ(x) * P` yields a symmetric PSD Riemannian metric.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.PeirceQuantumGeometricTensor
open InfoGeometry.Canonical.ReflectionWeilPolarization
open InfoGeometry.Canonical.HermitianBKMSynthesis KuboMoriBogoliubov
open InfoGeometry.Physics.ConfluentOnsagerWeilPolarization
open InfoGeometry.Physics.GeneralizedWeilBilinear
open scoped BigOperators

section CartanProjectedCurvature

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Horizontal connection component `ω(X) = P * θ * P`. -/
def connProj (P θ : A) : A := P * θ * P

/-- Upper-off-diagonal soldering component `e₊(X) = P * θ * (1 - P)`. -/
def solderPos (P θ : A) : A := P * θ * (1 - P)

/-- Lower-off-diagonal soldering component `e₋(X) = (1 - P) * θ * P`. -/
def solderNeg (P θ : A) : A := (1 - P) * θ * P

omit [Algebra ℝ A] in
/-- Soldering contraction `e₊(X) * e₋(Y)` equals `qgt P (Θ X) (Θ Y)` for `P^2 = P`. -/
theorem cartan_soldering_qgt_identification (P θ₁ θ₂ : A) (hP : P * P = P) :
    solderPos P θ₁ * solderNeg P θ₂ = qgt P θ₁ θ₂ := by
  unfold solderPos solderNeg qgt
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  calc (P * θ₁ * (1 - P)) * ((1 - P) * θ₂ * P)
      = P * θ₁ * ((1 - P) * (1 - P)) * θ₂ * P := by noncomm_ring
    _ = P * θ₁ * (1 - P) * θ₂ * P := by rw [hQ]

omit [Algebra ℝ A] in
/-- **Cartan's Projected Maurer-Cartan Curvature Equation:**
From flatness `dΘ + [Θ, Θ] = 0` (i.e. `dΘXY + θX * θY - θY * θX = 0`), projecting onto `P`
(`P * dΘXY * P + ωX * ωY - ωY * ωX`) equals `-qgtCurvature P θX θY`. -/
theorem cartan_maurerCartan_projected_curvature
    (P θX θY dΘXY : A) (hP : P * P = P)
    (hflat : dΘXY + (θX * θY - θY * θX) = 0) :
    P * dΘXY * P + (connProj P θX * connProj P θY - connProj P θY * connProj P θX) =
      -qgtCurvature P θX θY := by
  have hd : dΘXY = -(θX * θY - θY * θX) := eq_neg_of_add_eq_zero_left hflat
  rw [hd]
  unfold connProj qgtCurvature qgt
  have hsplit : ∀ a b : A,
      P * (a * b) * P =
        (P * a * P) * (P * b * P) + P * a * (1 - P) * b * P := by
    intro a b
    calc P * (a * b) * P
        = P * a * (P + (1 - P)) * b * P := by
          have h1 : P + (1 - P) = 1 := by abel
          rw [h1, mul_one]; noncomm_ring
      _ = P * a * P * b * P + P * a * (1 - P) * b * P := by noncomm_ring
      _ = (P * a * P) * (P * b * P) + P * a * (1 - P) * b * P := by
          have hPa : P * a * P * b * P = (P * a * P) * (P * b * P) := by
            calc P * a * P * b * P = P * a * (P * P) * b * P := by rw [hP]
              _ = (P * a * P) * (P * b * P) := by noncomm_ring
          rw [hPa]
  calc P * (-(θX * θY - θY * θX)) * P +
        (P * θX * P * (P * θY * P) - P * θY * P * (P * θX * P))
      = -(P * (θX * θY) * P - P * (θY * θX) * P) +
        (P * θX * P * (P * θY * P) - P * θY * P * (P * θX * P)) := by noncomm_ring
    _ = -(((P * θX * P) * (P * θY * P) + P * θX * (1 - P) * θY * P) -
          ((P * θY * P) * (P * θX * P) + P * θY * (1 - P) * θX * P)) +
        (P * θX * P * (P * θY * P) - P * θY * P * (P * θX * P)) := by
          rw [hsplit θX θY, hsplit θY θX]
    _ = -(P * θX * (1 - P) * θY * P - P * θY * (1 - P) * θX * P) := by noncomm_ring

/-- Decomposition of the soldering contraction `e₊(X) * e₋(Y)` into the symmetric
    metric tensor `qgtSym` and antisymmetric curvature `qgtSkew`. -/
theorem cartan_soldering_metric_curvature_split (P θX θY : A) (hP : P * P = P) :
    solderPos P θX * solderNeg P θY = qgtSym P θX θY + qgtSkew P θX θY := by
  rw [cartan_soldering_qgt_identification P θX θY hP, qgt_decomp]

end CartanProjectedCurvature

section DeRhamClosednessAndBKMPullback

/-- **de Rham Closedness of the Maurer-Cartan Trace:**
For any flat matrix-valued 1-form `dΘXY + θX * θY - θY * θX = 0`, `Tr(dΘXY) = 0`. -/
theorem maurerCartan_trace_curvature_vanishes
    {n : Type*} [Fintype n] [DecidableEq n]
    (θX θY dΘXY : Matrix n n ℂ)
    (hflat : dΘXY + (θX * θY - θY * θX) = 0) :
    dΘXY.trace = 0 := by
  have hd : dΘXY = -(θX * θY - θY * θX) := eq_neg_of_add_eq_zero_left hflat
  rw [hd, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_mul_comm θX θY, sub_self, neg_zero]

/-- **BKM Soldering Metric Pullback:**
Pulling back `bkmForm rho` along the soldering linear map `e : V →ₗ[ℝ] Matrix n n ℂ`
(`e(x) = (1 - P) * Θ(x) * P`) gives a symmetric, positive-semidefinite Riemannian metric. -/
def solderingBKMMetric
    {n : Type*} [Fintype n] [DecidableEq n]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : FaithfulDensityState n)
    (solder : V →ₗ[ℝ] Matrix n n ℂ) : Form V :=
  pullback (bkmForm rho) solder

theorem solderingBKMMetric_symm
    {n : Type*} [Fintype n] [DecidableEq n]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : FaithfulDensityState n)
    (solder : V →ₗ[ℝ] Matrix n n ℂ) (x y : V) :
    solderingBKMMetric rho solder x y = solderingBKMMetric rho solder y x :=
  pullback_symm (bkmForm rho) (bkm_symm rho) solder x y

theorem solderingBKMMetric_psd
    {n : Type*} [Fintype n] [DecidableEq n]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : FaithfulDensityState n)
    (solder : V →ₗ[ℝ] Matrix n n ℂ) (x : V) :
    0 ≤ solderingBKMMetric rho solder x x := by
  by_cases hx : solder x = 0
  · change 0 ≤ realBKM rho (solder x) (solder x)
    rw [hx, realBKM_zero]
  · exact (realBKM_pos rho (solder x) hx).le

end DeRhamClosednessAndBKMPullback

end InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
