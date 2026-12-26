/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
import InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import InfoGeometry.Canonical.ReflectionWeilPolarization

/-!
# Algebraic Cartan Structural Equations, Supertrace Closedness, and BKM Unification

Formalizes the complete noncommutative algebraic Cartan–Maurer–Cartan–BKM–Radon–Nikodym
chain over unrestricted associative rings and matrix algebras:

1. **Algebraic Inverse-Derivative & Directional Maurer–Cartan Structural Equation (`Ring A`)**:
   - `inv_deriv_of_product_rule`: from `F * Finv = 1`, `Finv * F = 1`, and the Leibniz rule
     `dF * Finv + F * dFinv = 0`, we derive `dFinv = -Finv * dF * Finv`.
   - `algebraic_maurerCartan_structural_equation`: for directional Maurer–Cartan evaluations
     `θX = Finv * dFX`, `θY = Finv * dFY` and mixed partial commutativity `d2FXY = d2FYX`,
     cross-terms cancel identically in any associative ring `A`, yielding
     `dΘ(X, Y) + (θX * θY - θY * θX) = 0`.
2. **Supertrace 1-Form de Rham Closedness (`Matrix n n ℂ`)**:
   - `maurerCartan_trace_closed_of_mixed_partials` and `maurerCartan_supertrace_closed`:
     matrix trace cyclicity kills the commutator `[θX, θY]`, so the supertrace 2-form
     `Tr(dΘ₀(X, Y)) - Tr(dΘ₁(X, Y)) = 0` is strictly closed.
3. **Peirce Projection, Soldering, & Quantum Geometric Tensor**:
   - `algebraic_cartan_projected_qgt_curvature`: combines the derived Maurer–Cartan
     structural equation directly with `cartan_maurerCartan_projected_curvature` and
     `cartan_soldering_metric_curvature_split`.
4. **BKM Soldering Metric: Strict Positivity & Polarization Recovery**:
   - `solderingBKMMetric_pos_iff_offFiber`: strict positivity
     `0 < solderingBKMMetric rho solder x x ↔ solder x ≠ 0`, tying non-degeneracy directly
     to gauge displacement `(1 - P) * Θ(x) * P ≠ 0` out of the observable fiber.
   - `solderingBKMMetric_polarization`: exact polarization identity
     `g(x, y) = (1 / 4) * (g(x + y, x + y) - g(x - y, x - y))`.
5. **Master Unification with Negative Log Radon–Nikodym Potential**:
   - `algebraic_cartan_maurerCartan_bkm_radonNikodym_unification`: unites the algebraic
     Maurer–Cartan equation, supertrace closedness, QGT curvature/metric splitting,
     BKM soldered metric (symmetry, PSD, strict positivity, polarization), and the
     unrestricted modular Berezinian / negative log Radon–Nikodym identity
     `log |Ber(exp (-K))| = -Re(Str(K))`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.PeirceQuantumGeometricTensor
open InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
open InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.ConfluentOnsagerWeilPolarization
open InfoGeometry.Physics.GeneralizedWeilBilinear
open KuboMoriBogoliubov
open scoped BigOperators

section AssociativeRingMaurerCartan

variable {A : Type*} [Ring A]

/-- Directional Maurer–Cartan evaluation `Θ(X) = F⁻¹ * ∂_X F` in an associative ring `A`. -/
def mcEval (Finv dF : A) : A := Finv * dF

/-- Directional derivative `∂_X (Θ(Y)) = ∂_X(F⁻¹) * ∂_Y F + F⁻¹ * ∂_X ∂_Y F`. -/
def mcDirDeriv (Finv dFX dFY d2FXY : A) : A :=
  -(Finv * dFX * Finv) * dFY + Finv * d2FXY

/-- Exterior derivative `dΘ(X, Y) = ∂_X(Θ(Y)) - ∂_Y(Θ(X))` in an associative ring `A`. -/
def mcExtDeriv (Finv dFX dFY d2FXY d2FYX : A) : A :=
  mcDirDeriv Finv dFX dFY d2FXY - mcDirDeriv Finv dFY dFX d2FYX

/-- **Algebraic Inverse-Derivative Identity:** in any associative ring `A`, if `F * Finv = 1`,
    `Finv * F = 1`, and `dF * Finv + F * dFinv = 0`, then `dFinv = -Finv * dF * Finv`. -/
theorem inv_deriv_of_product_rule (F Finv dF dFinv : A)
    (hL : Finv * F = 1) (hprod : dF * Finv + F * dFinv = 0) :
    dFinv = -Finv * dF * Finv := by
  have h1 : F * dFinv = -(dF * Finv) := eq_neg_of_add_eq_zero_right hprod
  calc dFinv = (Finv * F) * dFinv := by rw [hL, one_mul]
    _ = Finv * (F * dFinv) := by rw [mul_assoc]
    _ = Finv * (-(dF * Finv)) := by rw [h1]
    _ = -Finv * dF * Finv := by noncomm_ring

/-- **Algebraic Cartan–Maurer–Cartan Structural Equation:** in any unrestricted associative
    ring `A`, mixed partial commutativity `d2FXY = d2FYX` cancels the second-order cross-terms
    and yields `dΘ(X, Y) + [Θ(X), Θ(Y)] = 0`. -/
theorem algebraic_maurerCartan_structural_equation
    (Finv dFX dFY d2FXY d2FYX : A) (hmix : d2FXY = d2FYX) :
    mcExtDeriv Finv dFX dFY d2FXY d2FYX +
      (mcEval Finv dFX * mcEval Finv dFY - mcEval Finv dFY * mcEval Finv dFX) = 0 := by
  unfold mcExtDeriv mcDirDeriv mcEval
  rw [hmix]
  noncomm_ring

/-- **Derived Peirce-Projected Curvature–QGT Identity:** combining the derived algebraic
    Maurer–Cartan structural equation with an idempotent `P^2 = P` identifies the projected
    Cartan curvature with `-qgtCurvature` and splits the soldering contraction into
    `qgtSym + qgtSkew`. -/
theorem algebraic_cartan_projected_qgt_curvature
    [Algebra ℝ A]
    (P Finv dFX dFY d2FXY d2FYX : A) (hP : P * P = P) (hmix : d2FXY = d2FYX) :
    (P * mcExtDeriv Finv dFX dFY d2FXY d2FYX * P +
      (connProj P (mcEval Finv dFX) * connProj P (mcEval Finv dFY) -
        connProj P (mcEval Finv dFY) * connProj P (mcEval Finv dFX)) =
      -qgtCurvature P (mcEval Finv dFX) (mcEval Finv dFY)) ∧
    (solderPos P (mcEval Finv dFX) * solderNeg P (mcEval Finv dFY) =
      qgtSym P (mcEval Finv dFX) (mcEval Finv dFY) +
        qgtSkew P (mcEval Finv dFX) (mcEval Finv dFY)) := by
  have hflat := algebraic_maurerCartan_structural_equation Finv dFX dFY d2FXY d2FYX hmix
  exact ⟨cartan_maurerCartan_projected_curvature P (mcEval Finv dFX) (mcEval Finv dFY)
      (mcExtDeriv Finv dFX dFY d2FXY d2FYX) hP hflat,
    cartan_soldering_metric_curvature_split P (mcEval Finv dFX) (mcEval Finv dFY) hP⟩

end AssociativeRingMaurerCartan

section SupertraceDeRhamClosedness

/-- **de Rham Closedness of Matrix Maurer–Cartan Trace:** derived directly from mixed partial
    commutativity `d2FXY = d2FYX` and trace cyclicity. -/
theorem maurerCartan_trace_closed_of_mixed_partials
    {n : Type*} [Fintype n] [DecidableEq n]
    (Finv dFX dFY d2FXY d2FYX : Matrix n n ℂ) (hmix : d2FXY = d2FYX) :
    (mcExtDeriv Finv dFX dFY d2FXY d2FYX).trace = 0 :=
  maurerCartan_trace_curvature_vanishes (mcEval Finv dFX) (mcEval Finv dFY)
    (mcExtDeriv Finv dFX dFY d2FXY d2FYX)
    (algebraic_maurerCartan_structural_equation Finv dFX dFY d2FXY d2FYX hmix)

/-- **de Rham Closedness of the Supertrace 1-Form:** for any graded matrix pair `(F₀, F₁)`
    with mixed partial commutativity on both sectors, `d(Str Θ)(X, Y) = 0`. -/
theorem maurerCartan_supertrace_closed
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX : Matrix n₀ n₀ ℂ)
    (F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX : Matrix n₁ n₁ ℂ)
    (hmix₀ : d2F₀XY = d2F₀YX) (hmix₁ : d2F₁XY = d2F₁YX) :
    (mcExtDeriv F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX).trace -
      (mcExtDeriv F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX).trace = 0 := by
  rw [maurerCartan_trace_closed_of_mixed_partials F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX hmix₀,
    maurerCartan_trace_closed_of_mixed_partials F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX hmix₁,
    sub_zero]

end SupertraceDeRhamClosedness

section BKMSolderingStrictPositivityAndPolarization

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Strict Positivity via Off-Fiber Gauge Displacement:**
`solderingBKMMetric rho solder x x > 0` holds if and only if the soldered gauge
displacement `solder x` out of the observable fiber is nonzero. -/
theorem solderingBKMMetric_pos_iff_offFiber
    (rho : FaithfulDensityState n) (solder : V →ₗ[ℝ] Matrix n n ℂ) (x : V) :
    0 < solderingBKMMetric rho solder x x ↔ solder x ≠ 0 := by
  change 0 < realBKM rho (solder x) (solder x) ↔ solder x ≠ 0
  constructor
  · intro hpos hz
    rw [hz] at hpos
    have h0 : realBKM rho (0 : Matrix n n ℂ) 0 = 0 := by
      change bkmForm rho 0 0 = 0
      simp
    rw [h0] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · intro hne
    exact realBKM_pos rho (solder x) hne

/-- Linear map packaging the lower-off-diagonal Peirce soldering `(1 - P) * Θ(x) * P`. -/
def peirceSolderMap
    (P : Matrix n n ℂ) (theta : V →ₗ[ℝ] Matrix n n ℂ) :
    V →ₗ[ℝ] Matrix n n ℂ where
  toFun x := (1 - P) * theta x * P
  map_add' x y := by simp [map_add, mul_add, add_mul]
  map_smul' a x := by simp [map_smul]

@[simp]
theorem peirceSolderMap_apply
    (P : Matrix n n ℂ) (theta : V →ₗ[ℝ] Matrix n n ℂ) (x : V) :
    peirceSolderMap P theta x = solderNeg P (theta x) := rfl

/-- For the Peirce soldering map `x ↦ (1 - P) * Θ(x) * P`, the BKM metric is strictly
    positive on `x` iff `(1 - P) * Θ(x) * P ≠ 0`. -/
theorem peirceSolderingBKMMetric_pos_iff
    (rho : FaithfulDensityState n) (P : Matrix n n ℂ)
    (theta : V →ₗ[ℝ] Matrix n n ℂ) (x : V) :
    0 < solderingBKMMetric rho (peirceSolderMap P theta) x x ↔
      (1 - P) * theta x * P ≠ 0 :=
  solderingBKMMetric_pos_iff_offFiber rho (peirceSolderMap P theta) x

/-- **Exact Polarization Recovery for the Soldered BKM Metric:**
recovering the bilinear cross-response `g(x, y)` from quadratic energies
`q(z) = g(z, z)`. -/
theorem solderingBKMMetric_polarization
    (rho : FaithfulDensityState n) (solder : V →ₗ[ℝ] Matrix n n ℂ) (x y : V) :
    solderingBKMMetric rho solder x y =
      (1 / 4 : ℝ) *
        (solderingBKMMetric rho solder (x + y) (x + y) -
          solderingBKMMetric rho solder (x - y) (x - y)) := by
  have hsym : bkmForm rho (solder y) (solder x) = bkmForm rho (solder x) (solder y) :=
    solderingBKMMetric_symm rho solder y x
  have hadd :
      solderingBKMMetric rho solder (x + y) (x + y) =
        solderingBKMMetric rho solder x x +
          (solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y) +
          solderingBKMMetric rho solder y y := by
    simp only [solderingBKMMetric,
      InfoGeometry.Canonical.ReflectionWeilPolarization.pullback_apply,
      map_add, LinearMap.add_apply]
    rw [hsym]
    abel
  have hsub :
      solderingBKMMetric rho solder (x - y) (x - y) =
        solderingBKMMetric rho solder x x -
          (solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y) +
          solderingBKMMetric rho solder y y := by
    simp only [solderingBKMMetric,
      InfoGeometry.Canonical.ReflectionWeilPolarization.pullback_apply,
      map_sub, LinearMap.sub_apply]
    rw [hsym]
    abel
  rw [hadd, hsub]
  have hdiff :
      (solderingBKMMetric rho solder x x +
          (solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y) +
          solderingBKMMetric rho solder y y) -
        (solderingBKMMetric rho solder x x -
          (solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y) +
          solderingBKMMetric rho solder y y) =
        (4 : ℝ) * solderingBKMMetric rho solder x y := by
    have h4 : (4 : ℝ) * solderingBKMMetric rho solder x y =
        solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y +
          (solderingBKMMetric rho solder x y + solderingBKMMetric rho solder x y) := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, add_mul, two_mul]
    rw [h4]
    abel
  rw [hdiff, ← mul_assoc]
  norm_num

end BKMSolderingStrictPositivityAndPolarization

section MasterUnification

/-- **Master Algebraic Cartan–Maurer–Cartan–QGT–BKM–Radon–Nikodym Unification Theorem:**
Simultaneously certifies all five layers without toy/commutative assumptions:
1. Noncommutative algebraic Maurer–Cartan equation from mixed partial commutativity;
2. Supertrace 1-form de Rham closedness `Tr(dΘ₀) - Tr(dΘ₁) = 0`;
3. Peirce-projected Cartan curvature = `-qgtCurvature` and soldering = `qgtSym + qgtSkew`;
4. Soldered BKM metric symmetry, PSD, strict positivity ↔ off-fiber gauge displacement
   `(1 - P) * Θ(x) * P ≠ 0`, and exact polarization recovery;
5. Negative log Radon–Nikodym modular Berezinian identity `log |Ber(exp (-K))| = -Re(Str(K))`. -/
theorem algebraic_cartan_maurerCartan_bkm_radonNikodym_unification
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Matrix n₀ n₀ ℂ) (hP : P * P = P)
    (F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX : Matrix n₀ n₀ ℂ)
    (F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX : Matrix n₁ n₁ ℂ)
    (hmix₀ : d2F₀XY = d2F₀YX) (hmix₁ : d2F₁XY = d2F₁YX)
    (rho : FaithfulDensityState n₀) (theta : V →ₗ[ℝ] Matrix n₀ n₀ ℂ) (x y : V)
    (K₀ : Matrix n₀ n₀ ℂ) (K₁ : Matrix n₁ n₁ ℂ) :
    (mcExtDeriv F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX +
        (mcEval F₀inv dF₀X * mcEval F₀inv dF₀Y -
          mcEval F₀inv dF₀Y * mcEval F₀inv dF₀X) = 0) ∧
      ((mcExtDeriv F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX).trace -
        (mcExtDeriv F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX).trace = 0) ∧
      (P * mcExtDeriv F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX * P +
          (connProj P (mcEval F₀inv dF₀X) * connProj P (mcEval F₀inv dF₀Y) -
            connProj P (mcEval F₀inv dF₀Y) * connProj P (mcEval F₀inv dF₀X)) =
        -qgtCurvature P (mcEval F₀inv dF₀X) (mcEval F₀inv dF₀Y)) ∧
      (solderPos P (mcEval F₀inv dF₀X) * solderNeg P (mcEval F₀inv dF₀Y) =
        qgtSym P (mcEval F₀inv dF₀X) (mcEval F₀inv dF₀Y) +
          qgtSkew P (mcEval F₀inv dF₀X) (mcEval F₀inv dF₀Y)) ∧
      (solderingBKMMetric rho (peirceSolderMap P theta) x y =
        solderingBKMMetric rho (peirceSolderMap P theta) y x) ∧
      (0 ≤ solderingBKMMetric rho (peirceSolderMap P theta) x x) ∧
      (0 < solderingBKMMetric rho (peirceSolderMap P theta) x x ↔
        (1 - P) * theta x * P ≠ 0) ∧
      (solderingBKMMetric rho (peirceSolderMap P theta) x y =
        (1 / 4 : ℝ) *
          (solderingBKMMetric rho (peirceSolderMap P theta) (x + y) (x + y) -
            solderingBKMMetric rho (peirceSolderMap P theta) (x - y) (x - y))) ∧
      (Real.log (‖(NormedSpace.exp (-K₀)).det‖ / ‖(NormedSpace.exp (-K₁)).det‖) =
        -((K₀.trace - K₁.trace).re)) := by
  have hproj := algebraic_cartan_projected_qgt_curvature P F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX hP hmix₀
  exact ⟨algebraic_maurerCartan_structural_equation F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX hmix₀,
    maurerCartan_supertrace_closed F₀inv dF₀X dF₀Y d2F₀XY d2F₀YX
      F₁inv dF₁X dF₁Y d2F₁XY d2F₁YX hmix₀ hmix₁,
    hproj.1,
    hproj.2,
    solderingBKMMetric_symm rho (peirceSolderMap P theta) x y,
    solderingBKMMetric_psd rho (peirceSolderMap P theta) x,
    peirceSolderingBKMMetric_pos_iff rho P theta x,
    solderingBKMMetric_polarization rho (peirceSolderMap P theta) x y,
    modular_supertrace_eq_logBerezinian K₀ K₁⟩

end MasterUnification

end InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification
