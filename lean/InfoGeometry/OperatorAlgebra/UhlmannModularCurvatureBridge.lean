/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tomita–Takesaki Modular BKM Kernel & Uhlmann Frame-Dragging Curvature Bridge

This module complements `EguchiMetricsAndDualFlatCurvature` (`R⁰(X, Y) = -[K_X, K_Y]`),
`NoncommutativeUhlmannSLDLaxClosure` (`uhlmannProj`, horizontal/vertical decomposition),
and `KuboMoriBogoliubovMetric` with two zero-duplication formal bridges:

1. **Tomita–Takesaki Modular Operator BKM Kernel (`bkmModularKernel Δ`)**:
   `bkmModularKernel Δ := if Δ = 1 then 1 else (Δ - 1) / Real.log Δ`
   - `bkmModularKernel_pos`: strictly positive for all `0 < Δ`.
   - `bkmModularKernel_recip`: exact Petz modular symmetry
     `bkmModularKernel Δ⁻¹ = Δ⁻¹ * bkmModularKernel Δ`.
   - `bkmModularKernel_eq_integral`: exact modular integral identity
     `∫ s in 0..1, Δ ^ s = bkmModularKernel Δ`.
   - `bkmModularKernel_mul_left_eq_logMean`: relates relative modular eigenvalues `Δ = q / p`
     directly to the Kubo–Mori–Bogoliubov logarithmic mean `(q - p) / (log q - log p)`.
2. **Uhlmann Horizontal-Lift Non-Integrability & Gauge-Covariant Curvature 2-Form**:
   Over any `[Ring A] [StarRing A]`, Hermitian horizontal lifts `L₁, L₂` (`star L = L`) have
   strictly skew-adjoint commutators `star [L₁, L₂] = -[L₁, L₂]` in the vertical gauge
   algebra `𝔲(n)`, and the non-abelian curvature 2-form `F(dA, A₁, A₂) := dA + [A₁, A₂]`
   transforms covariantly under invertible frame transformations `U⁻¹ · F · U` with
   Maurer–Cartan flatness iff `dA = -[A₁, A₂]`.
3. **Constructive 2×2 Non-Abelian Frame-Dragging Witness** via Pauli matrices `σ_z, σ_x`
   showing `[σ_z, σ_x] ≠ 0` and `star [σ_z, σ_x] = -[σ_z, σ_x]`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.UhlmannModularCurvatureBridge

section ModularBKMKernel

open Real intervalIntegral

/-- Petz / Tomita–Takesaki operator-monotone modular function for the BKM metric:
`f_BKM(Δ) = (Δ - 1) / log Δ` for `Δ ≠ 1`, and `1` at `Δ = 1`. -/
def bkmModularKernel (Δ : ℝ) : ℝ :=
  if Δ = 1 then 1 else (Δ - 1) / Real.log Δ

@[simp] theorem bkmModularKernel_one : bkmModularKernel 1 = 1 := by
  simp [bkmModularKernel]

/-- Strict positivity of `f_BKM(Δ)` on the positive modular cone `0 < Δ`. -/
theorem bkmModularKernel_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < bkmModularKernel Δ := by
  by_cases h1 : Δ = 1
  · simp [bkmModularKernel, h1]
  · unfold bkmModularKernel
    rw [ite_eq_right h1]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (Real.log_neg hΔ hlt)
    · exact div_pos (sub_pos.mpr hgt) (Real.log_pos hgt)

/-- Exact Petz symmetry under modular inversion `Δ ↦ Δ⁻¹`:
`f_BKM(Δ⁻¹) = Δ⁻¹ * f_BKM(Δ)`. -/
theorem bkmModularKernel_recip {Δ : ℝ} (hΔ : 0 < Δ) :
    bkmModularKernel Δ⁻¹ = Δ⁻¹ * bkmModularKernel Δ := by
  by_cases h1 : Δ = 1
  · subst h1
    simp [bkmModularKernel]
  · have hinv1 : Δ⁻¹ ≠ 1 := by
      intro heq
      apply h1
      calc
        Δ = (Δ⁻¹)⁻¹ := (inv_inv Δ).symm
        _ = (1 : ℝ)⁻¹ := by rw [heq]
        _ = 1 := inv_one
    have hlog : Real.log Δ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hΔ h1
    unfold bkmModularKernel
    rw [ite_eq_right hinv1, ite_eq_right h1, Real.log_inv]
    field_simp [hΔ.ne', hlog]
    ring

/-- Integral representation of the Tomita–Takesaki BKM kernel:
`∫ s in 0..1, Δ ^ s = f_BKM(Δ)` for all `0 < Δ`. -/
theorem bkmModularKernel_eq_integral {Δ : ℝ} (hΔ : 0 < Δ) :
    (∫ s in (0 : ℝ)..1, Δ ^ s) = bkmModularKernel Δ := by
  by_cases h1 : Δ = 1
  · subst h1
    simp [bkmModularKernel]
  · have hlog : Real.log Δ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hΔ h1
    have hfun : (fun s : ℝ => Δ ^ s) = fun s : ℝ => Real.exp (Real.log Δ * s) := by
      funext s
      rw [Real.rpow_def_of_pos hΔ, mul_comm]
    rw [hfun, intervalIntegral.integral_comp_mul_left (f := Real.exp) hlog, integral_exp]
    unfold bkmModularKernel
    rw [ite_eq_right h1, mul_one, mul_zero, Real.exp_log hΔ, Real.exp_zero, smul_eq_mul,
      inv_mul_eq_div]

/-- Bridge from relative modular eigenvalue ratio `Δ = q / p` to the Kubo–Mori–Bogoliubov
logarithmic mean weight: `p * f_BKM(q / p) = (q - p) / (log q - log p)`. -/
theorem bkmModularKernel_mul_left_eq_logMean {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    p * bkmModularKernel (q / p) = (q - p) / (Real.log q - Real.log p) := by
  have hdiv1 : q / p ≠ 1 := by
    intro h
    apply hpq
    have := (div_eq_one_iff_eq hp.ne').mp h
    exact this.symm
  have hlog : Real.log q - Real.log p ≠ 0 := by
    intro h
    apply hpq
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq) (sub_eq_zero.mp h).symm
  unfold bkmModularKernel
  rw [ite_eq_right hdiv1, Real.log_div hq.ne' hp.ne']
  field_simp [hp.ne', hlog]

end ModularBKMKernel

section UhlmannHolonomyCurvature

variable {A : Type*} [Ring A] [StarRing A]

/-- Lie commutator `[X, Y] = X * Y - Y * X`. -/
def comm (X Y : A) : A := X * Y - Y * X

/-- Horizontal-lift non-integrability: the commutator of two Hermitian Uhlmann horizontal lifts
(`star L₁ = L₁`, `star L₂ = L₂`) is strictly skew-adjoint (`star [L₁, L₂] = -[L₁, L₂]`),
landing directly in the vertical gauge algebra `𝔲(n)`. -/
theorem uhlmann_horizontal_comm_skewAdjoint (L₁ L₂ : A)
    (h₁ : star L₁ = L₁) (h₂ : star L₂ = L₂) :
    star (comm L₁ L₂) = -comm L₁ L₂ := by
  unfold comm
  rw [star_sub, star_mul, star_mul, h₁, h₂]
  noncomm_ring

omit [StarRing A] in
theorem uhlmann_horizontal_comm_zero_of_commute (L₁ L₂ : A)
    (hcomm : L₁ * L₂ = L₂ * L₁) :
    comm L₁ L₂ = 0 := by
  unfold comm
  rw [hcomm, sub_self]

/-- Algebraic non-abelian Uhlmann curvature 2-form `F = dA + [A₁, A₂]`. -/
def curvature2Form (dA A₁ A₂ : A) : A := dA + comm A₁ A₂

omit [StarRing A] in
/-- Gauge covariance of `F = dA + [A₁, A₂]` under any invertible frame change `U`
(`Uinv * U = 1`, `U * Uinv = 1`). -/
theorem curvature2Form_conj_covariant (U Uinv dA A₁ A₂ : A)
    (hU : U * Uinv = 1) :
    curvature2Form (Uinv * dA * U) (Uinv * A₁ * U) (Uinv * A₂ * U) =
      Uinv * curvature2Form dA A₁ A₂ * U := by
  unfold curvature2Form comm
  calc
    Uinv * dA * U + (Uinv * A₁ * U * (Uinv * A₂ * U) - Uinv * A₂ * U * (Uinv * A₁ * U))
        = Uinv * dA * U +
            (Uinv * A₁ * (U * Uinv) * A₂ * U - Uinv * A₂ * (U * Uinv) * A₁ * U) := by
          simp only [mul_assoc]
    _ = Uinv * dA * U + (Uinv * A₁ * 1 * A₂ * U - Uinv * A₂ * 1 * A₁ * U) := by
          rw [hU]
    _ = Uinv * (dA + (A₁ * A₂ - A₂ * A₁)) * U := by
          simp only [mul_one]
          noncomm_ring

omit [StarRing A] in
/-- Maurer–Cartan flatness characterization: zero Uhlmann frame-dragging curvature iff
`dA = -[A₁, A₂]`. -/
theorem curvature2Form_flat_iff (dA A₁ A₂ : A) :
    curvature2Form dA A₁ A₂ = 0 ↔ dA = -comm A₁ A₂ := by
  unfold curvature2Form
  exact add_eq_zero_iff_eq_neg

end UhlmannHolonomyCurvature

section ConstructiveFrameDraggingWitness

abbrev PauliMat2 := Matrix (Fin 2) (Fin 2) ℝ

def pauliZ2 : PauliMat2 := !![1, 0; 0, -1]
def pauliX2 : PauliMat2 := !![0, 1; 1, 0]

theorem pauliZ2_selfAdjoint : star pauliZ2 = pauliZ2 := by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ2]

theorem pauliX2_selfAdjoint : star pauliX2 = pauliX2 := by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX2]

/-- Constructive non-vanishing Uhlmann horizontal-lift commutator `[σ_z, σ_x] ≠ 0`,
witnessing genuine non-abelian frame-dragging curvature on `2×2` Hermitian generators. -/
theorem uhlmann_comm_witness_ne_zero : comm pauliZ2 pauliX2 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : PauliMat2 => M 0 1) h
  norm_num [comm, pauliZ2, pauliX2, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem uhlmann_comm_witness_skew :
    star (comm pauliZ2 pauliX2) = -comm pauliZ2 pauliX2 :=
  uhlmann_horizontal_comm_skewAdjoint pauliZ2 pauliX2 pauliZ2_selfAdjoint pauliX2_selfAdjoint

end ConstructiveFrameDraggingWitness

end InfoGeometry.OperatorAlgebra.UhlmannModularCurvatureBridge
