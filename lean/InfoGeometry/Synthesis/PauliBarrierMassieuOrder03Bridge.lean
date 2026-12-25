/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.PlatonicUnificationBridge
import InfoGeometry.Convex.BipolarLogitBarrierDuality
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.HessianCurvatureJordan
import InfoGeometry.Synthesis.RieffelVanDaeleHalmosBogoliubovBridge
import InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Log-Barrier vs. Fermionic Massieu Free Entropy (Orders 0–3 Bridge)

Complements and bridges existing verified InfoGeometry owners without duplicating
their constructions:
* `PlatonicUnificationBridge.pauliBarrierPotential`
* `BipolarLogitBarrierDuality.{intervalBarrier, intervalBarrierGradient, intervalBarrierHessian, logitCoordinate}`
* `LogDetSelfConcordantBarrier.{hessianPhi, thirdDerivPhi, paraKahlerBarrierHess, paraKahlerBarrierThird}`
* `ErlangenLogPotentialOrder01.{hatPhi, negLogDetReal, negLogDetMat, thermalMassieu}`
* `ErlangenMetricAndKahlersOrder2.dikinMetric`
* `HessianCurvatureJordan.{skewnessTensorRaw, has_deriv_at_dikin_metric}`
* `RieffelVanDaeleHalmosBogoliubovBridge.{massieuFreeEntropy, fermiOccupation}`
* `SouriauMassieuLogSumExpFisher.amari_massieu_eq_logSumExp`

## Contents
1. **Pauli Log-Barrier** `Φ_Pauli(R) = -ln det(R (I - R))` on `0 ≺ R ≺ I`:
   - Matrix Orders 0–3 (`pauliBarrierGrad`, `pauliBarrierMetric ≥ 0`, `pauliBarrierCubic`
     with exact `-2` and `+2` signs, contrasting with the `-1/2` normalization of
     `parakahlerHalfCubic`) via `HasDerivAt` / Fréchet calculus.
   - 1D & diagonal spectral Orders 0–3, Nesterov self-concordance `|D³Φ| ≤ 2 (D²Φ)^(3/2)`,
     and singular boundary blow-up (`Filter.Tendsto` as `x → 0⁺` and `x → 1⁻`).
2. **Fermionic Massieu Free Entropy** `Ψ_FD(h) = Tr ln(I + exp(-h))`:
   - 1D Orders 0–3 (`HasDerivAt` orders 1–3), Fisher positivity, exact Legendre duality
     `ψ_FD(h) = s(r(h)) - h r(h)`, and `logit(r(h)) = -h`.
   - Noncommuting eigenbasis/Duhamel BKM Fisher quadratic form `fermionicBKMFisher`
     with strict positivity, exact 1D Duhamel kernel proof, and explicit `2 × 2`
     noncommutativity witness `[h, Δ] ≠ 0` separating it from the commuting trace.
   - Order-3 symmetric 2nd divided-difference tensor reducing diagonally to
     `-∑ rᵢ(1 - rᵢ)(1 - 2rᵢ) Δᵢᵢ³`.
   - Smooth `T → 0` (`β → ∞`) asymptotics (`ψ_FD(β h) / β → max (-h) 0`) contrasting
     with Pauli barrier blow-up, plus explicit separation from Gibbs `thermalMassieu`.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology Interval

open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.Nuclear.PlatonicUnificationBridge
open InfoGeometry.Convex.BipolarLogitBarrierDuality
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.HessianCurvatureJordan
open InfoGeometry.Synthesis.RieffelVanDaeleHalmosBogoliubovBridge
open InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher

namespace InfoGeometry.Synthesis.PauliBarrierMassieuOrder03Bridge

/-! ## Part 1: Pauli Log-Barrier (Matrix + 1D/Spectral Orders 0–3 & Boundary Blow-Up) -/

section PauliBarrierMatrix

variable {n : ℕ}

/-- Matrix Pauli log-barrier equals sum of negative log-determinants when `0 < det(R)` and `0 < det(I - R)`. -/
theorem pauliBarrier_eq_neg_log_det_add (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : 0 < R.det) (hIR : 0 < (1 - R).det) :
    pauliBarrierPotential R = negLogDetMat R + negLogDetMat (1 - R) := by
  unfold pauliBarrierPotential negLogDetMat
  rw [Matrix.det_mul, Real.log_mul hR.ne' hIR.ne', neg_add]

/-- On `0 ≺ R ≺ I`, `pauliBarrierPotential` equals `Tr(hatPhi R) + Tr(hatPhi (I - R))`. -/
theorem pauliBarrier_eq_trace_hatPhi (R IR : SPD n) (hIR : IR.mat = 1 - R.mat) :
    pauliBarrierPotential R.mat =
      Matrix.trace (hatPhi R) + Matrix.trace (hatPhi IR) := by
  have h1 : negLogDetMat R.mat = negLogDetReal R := rfl
  have h2 : negLogDetMat (1 - R.mat) = negLogDetReal IR := by
    rw [← hIR]; rfl
  rw [pauliBarrier_eq_neg_log_det_add R.mat R.det_pos (by rw [← hIR]; exact IR.det_pos)]
  rw [h1, h2, ← trace_hat_phi_eq_neg_log_det R, ← trace_hat_phi_eq_neg_log_det IR]

/-- Order-1 directional derivative of `pauliBarrierPotential`:
`DΦ_Pauli(R)[V] = Tr(((I - R)⁻¹ - R⁻¹) V)`. -/
def pauliBarrierGrad (R V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (((1 - R)⁻¹ - R⁻¹) * V)

/-- Order-2 Hessian bilinear form of `pauliBarrierPotential`:
`D²Φ_Pauli(R)[V, W] = Tr(R⁻¹ V R⁻¹ W + (I - R)⁻¹ V (I - R)⁻¹ W)`. -/
def pauliBarrierMetric (R V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (R⁻¹ * V * R⁻¹ * W + (1 - R)⁻¹ * V * (1 - R)⁻¹ * W)

/-- Order-3 polarized symmetric trilinear derivative of `pauliBarrierPotential`:
`D³Φ_Pauli(R)[U, V, W] = skewnessTensorRaw R⁻¹ U V W - skewnessTensorRaw (1 - R)⁻¹ U V W`.
On the diagonal `U = V = W`, this has exact signs `-2` on `(R⁻¹ V)³` and `+2` on `((I - R)⁻¹ V)³`. -/
def pauliBarrierCubic (R U V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  skewnessTensorRaw R⁻¹ U V W - skewnessTensorRaw (1 - R)⁻¹ U V W

/-- Diagonal Order-3 directional derivative `D³Φ_Pauli(R)[V, V, V]` with exact `-2` and `+2` signs. -/
def pauliBarrierCubicDiag (R V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -2 * Matrix.trace ((R⁻¹ * V) * (R⁻¹ * V) * (R⁻¹ * V)) +
    2 * Matrix.trace (((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V))

/-- Para-Kähler half-cubic normalization used by `parakahler_cubic_value`:
`Tr((R⁻¹ V)³) - Tr(((I - R)⁻¹ V)³) = -(1/2) D³Φ_Pauli(R)[V, V, V]`. -/
def parakahlerHalfCubic (R V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace ((R⁻¹ * V) * (R⁻¹ * V) * (R⁻¹ * V)) -
    Matrix.trace (((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V))

theorem pauliBarrierCubic_diag_eq (R V : Matrix (Fin n) (Fin n) ℝ) :
    pauliBarrierCubic R V V V = pauliBarrierCubicDiag R V := by
  unfold pauliBarrierCubic skewnessTensorRaw pauliBarrierCubicDiag
  rw [Matrix.trace_add, Matrix.trace_add]
  have h1 : R⁻¹ * V * R⁻¹ * V * R⁻¹ * V = (R⁻¹ * V) * (R⁻¹ * V) * (R⁻¹ * V) := by
    noncomm_ring
  have h2 : (1 - R)⁻¹ * V * (1 - R)⁻¹ * V * (1 - R)⁻¹ * V =
      ((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V) * ((1 - R)⁻¹ * V) := by
    noncomm_ring
  rw [h1, h2]
  rw [← two_mul, ← two_mul, neg_mul, sub_neg_eq_add]

theorem parakahlerHalfCubic_eq_neg_half (R V : Matrix (Fin n) (Fin n) ℝ) :
    parakahlerHalfCubic R V = -(1 / 2 : ℝ) * pauliBarrierCubicDiag R V := by
  unfold parakahlerHalfCubic pauliBarrierCubicDiag
  simp only [mul_add, ← mul_assoc]
  norm_num
  rw [sub_eq_add_neg]

theorem pauliBarrierMetric_eq_dikin_add (R IR : SPD n) (hIR : IR.mat = 1 - R.mat)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliBarrierMetric R.mat V W = dikinMetric R V W + dikinMetric IR V W := by
  unfold pauliBarrierMetric dikinMetric
  rw [Matrix.trace_add, ← hIR]

theorem pauliBarrierMetric_symm (R : Matrix (Fin n) (Fin n) ℝ)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliBarrierMetric R V W = pauliBarrierMetric R W V := by
  unfold pauliBarrierMetric
  rw [Matrix.trace_add, Matrix.trace_add]
  have h1 : Matrix.trace (R⁻¹ * V * R⁻¹ * W) = Matrix.trace (R⁻¹ * W * R⁻¹ * V) :=
    hessianPhi_symm R⁻¹ V W
  have h2 : Matrix.trace ((1 - R)⁻¹ * V * (1 - R)⁻¹ * W) =
      Matrix.trace ((1 - R)⁻¹ * W * (1 - R)⁻¹ * V) :=
    hessianPhi_symm (1 - R)⁻¹ V W
  rw [h1, h2]

theorem pauliBarrierMetric_nonneg (R IR : SPD n) (hIR : IR.mat = 1 - R.mat)
    (V : SymmMat n) :
    0 ≤ pauliBarrierMetric R.mat V.1 V.1 := by
  rw [pauliBarrierMetric_eq_dikin_add R IR hIR V.1 V.1]
  exact add_nonneg (dikin_metric_nonneg R V) (dikin_metric_nonneg IR V)

theorem pauliBarrierMetric_pos (R IR : SPD n) (hIR : IR.mat = 1 - R.mat)
    (V : SymmMat n) (hV : V.1 ≠ 0) :
    0 < pauliBarrierMetric R.mat V.1 V.1 := by
  rw [pauliBarrierMetric_eq_dikin_add R IR hIR V.1 V.1]
  exact add_pos (dikin_metric_pos R V hV) (dikin_metric_pos IR V hV)

/-- Order-1 `HasDerivAt` for `pauliBarrierPotential` along `R + t • V` at `t = 0`. -/
theorem hasDerivAt_pauliBarrierPotential {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : 0 < R.det) (hIR : 0 < (1 - R).det) (V : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => pauliBarrierPotential (R + t • V))
      (pauliBarrierGrad R V) 0 := by
  have hopen : IsOpen {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det ∧ 0 < (1 - A).det} := by
    let g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun A => 1 - A
    have hg : Continuous g := continuous_const.sub continuous_id
    have h1 : IsOpen {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det} :=
      (isOpen_Ioi (a := (0 : ℝ))).preimage differentiable_det_real.continuous
    have h2 : IsOpen {A : Matrix (Fin n) (Fin n) ℝ | 0 < (1 - A).det} :=
      (isOpen_Ioi (a := (0 : ℝ))).preimage (differentiable_det_real.continuous.comp hg)
    exact h1.inter h2
  have hmem : {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det ∧ 0 < (1 - A).det} ∈ 𝓝 R :=
    hopen.mem_nhds ⟨hR, hIR⟩
  have hline : HasDerivAt (fun t : ℝ => R + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add R
  have hcont : ContinuousAt (fun t : ℝ => R + t • V) 0 := hline.continuousAt
  have hev : (fun t : ℝ => pauliBarrierPotential (R + t • V)) =ᶠ[𝓝 0]
      fun t : ℝ => negLogDetMat (R + t • V) + negLogDetMat (1 - (R + t • V)) := by
    filter_upwards [hcont.preimage_mem_nhds (by simpa using hmem)] with t ht
    exact pauliBarrier_eq_neg_log_det_add (R + t • V) ht.1 ht.2
  have hd1 : HasDerivAt (fun t : ℝ => negLogDetMat (R + t • V))
      (-Matrix.trace (R⁻¹ * V)) 0 := by
    have hF := (has_fderiv_at_neg_log_det_pos_det hR).comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [Function.comp_def, koszul_one_form_apply] using hF
  have hlineIR := hline.const_sub (1 : Matrix (Fin n) (Fin n) ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => negLogDetMat (1 - (R + t • V)))
      (-Matrix.trace ((1 - R)⁻¹ * (-V))) 0 := by
    have hF := (has_fderiv_at_neg_log_det_pos_det hIR).comp_hasDerivAt_of_eq 0 hlineIR (by simp)
    simpa [Function.comp_def, koszul_one_form_apply] using hF
  have hsum := hd1.add hd2
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold pauliBarrierGrad
  rw [Matrix.mul_neg, Matrix.trace_neg, neg_neg, sub_mul, Matrix.trace_sub, neg_add_eq_sub]

private lemma has_fderiv_at_mat_inv_local {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) X := by
  rcases hX with ⟨u, rfl⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u)

/-- Order-2 `HasDerivAt` for `pauliBarrierGrad (R + t • U) V` at `t = 0`. -/
theorem hasDerivAt_pauliBarrierGrad {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) (hIR : IsUnit (1 - R)) (U V : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => pauliBarrierGrad (R + t • U) V)
      (pauliBarrierMetric R U V) 0 := by
  let evalV : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip V)
  have hInv := has_fderiv_at_mat_inv_local hR
  have hInvIR := has_fderiv_at_mat_inv_local hIR
  have hline : HasDerivAt (fun t : ℝ => R + t • U) U 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U).const_add R
  have hlineIR := hline.const_sub (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdR := hInv.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hdIR := hInvIR.comp_hasDerivAt_of_eq 0 hlineIR (by simp)
  have hdiff := hdIR.sub hdR
  have hmul := evalV.hasFDerivAt.comp_hasDerivAt 0 hdiff
  have heq_fn : (fun t : ℝ => pauliBarrierGrad (R + t • U) V) =
      fun t : ℝ => evalV ((1 - (R + t • U))⁻¹ - (R + t • U)⁻¹) := by
    funext t; rfl
  rw [heq_fn]
  refine hmul.congr_deriv ?_
  unfold pauliBarrierMetric
  simp only [evalV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  have hmat : (-((1 - R)⁻¹ * (-U) * (1 - R)⁻¹) - -(R⁻¹ * U * R⁻¹)) * V =
      R⁻¹ * U * R⁻¹ * V + (1 - R)⁻¹ * U * (1 - R)⁻¹ * V := by
    noncomm_ring
  rw [hmat]

/-- Order-3 `HasDerivAt` for `pauliBarrierMetric (R + t • U) V W` at `t = 0`:
equals `pauliBarrierCubic R U V W`. -/
theorem hasDerivAt_pauliBarrierMetric {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hIR : (1 - R).PosDef) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => pauliBarrierMetric (R + t • U) V W)
      (pauliBarrierCubic R U V W) 0 := by
  have hd1 := has_deriv_at_dikin_metric hR U V W
  have hd2_base := has_deriv_at_dikin_metric hIR (-U) V W
  have heq2 : (fun t : ℝ => Matrix.trace ((1 - (R + t • U))⁻¹ * V * (1 - (R + t • U))⁻¹ * W)) =
      (fun t : ℝ => Matrix.trace (((1 - R) + t • (-U))⁻¹ * V * ((1 - R) + t • (-U))⁻¹ * W)) := by
    funext t
    have hsub : 1 - (R + t • U) = (1 - R) + t • (-U) := by
      rw [smul_neg, ← sub_eq_add_neg]; abel
    rw [hsub]
  have hd2 : HasDerivAt
      (fun t : ℝ => Matrix.trace ((1 - (R + t • U))⁻¹ * V * (1 - (R + t • U))⁻¹ * W))
      (skewnessTensorRaw (1 - R)⁻¹ (-U) V W) 0 := by
    rw [heq2]; exact hd2_base
  have heq_sum : (fun t : ℝ => pauliBarrierMetric (R + t • U) V W) =
      (fun t : ℝ => Matrix.trace ((R + t • U)⁻¹ * V * (R + t • U)⁻¹ * W) +
        Matrix.trace ((1 - (R + t • U))⁻¹ * V * (1 - (R + t • U))⁻¹ * W)) := by
    funext t; unfold pauliBarrierMetric; exact Matrix.trace_add _ _
  rw [heq_sum]
  refine (hd1.add hd2).congr_deriv ?_
  unfold pauliBarrierCubic skewnessTensorRaw
  have hneg : (1 - R)⁻¹ * (-U) * (1 - R)⁻¹ * V * (1 - R)⁻¹ * W +
      (1 - R)⁻¹ * V * (1 - R)⁻¹ * (-U) * (1 - R)⁻¹ * W =
      -((1 - R)⁻¹ * U * (1 - R)⁻¹ * V * (1 - R)⁻¹ * W +
        (1 - R)⁻¹ * V * (1 - R)⁻¹ * U * (1 - R)⁻¹ * W) := by
    noncomm_ring
  rw [hneg, Matrix.trace_neg]
  ring

end PauliBarrierMatrix

section PauliBarrier1DAndSpectral

/-- 1D Pauli log-barrier, reusing `BipolarLogitBarrierDuality.intervalBarrier`. -/
abbrev pauliBarrier1D : ℝ → ℝ := intervalBarrier
abbrev pauliBarrierGrad1D : ℝ → ℝ := intervalBarrierGradient
abbrev pauliBarrierHess1D : ℝ → ℝ := intervalBarrierHessian

/-- 1D Order-3 Pauli log-barrier derivative `-2 / x^3 + 2 / (1 - x)^3`. -/
def pauliBarrierCubic1D (x : ℝ) : ℝ :=
  -2 / x ^ 3 + 2 / (1 - x) ^ 3

theorem pauliBarrierCubic1D_eq_paraKahlerBarrierThird (x : ℝ) :
    pauliBarrierCubic1D x = paraKahlerBarrierThird x := by
  unfold pauliBarrierCubic1D paraKahlerBarrierThird
  ring

theorem hasDerivAt_pauliBarrier1D {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt pauliBarrier1D (pauliBarrierGrad1D x) x :=
  hasDerivAt_intervalBarrier hx0 hx1

theorem hasDerivAt_pauliBarrierGrad1D {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt pauliBarrierGrad1D (pauliBarrierHess1D x) x :=
  hasDerivAt_intervalBarrierGradient hx0 hx1

theorem hasDerivAt_pauliBarrierHess1D {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt pauliBarrierHess1D (pauliBarrierCubic1D x) x := by
  have hx : x ≠ 0 := hx0.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  unfold pauliBarrierHess1D intervalBarrierHessian
  simp_rw [one_div]
  have hpow1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hd1 := hpow1.inv (pow_ne_zero 2 hx)
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hpow2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (2 * (1 - x) * (-1)) x :=
    ((hasDerivAt_pow 2 (1 - x)).comp x hsub).congr_deriv (by norm_num)
  have hd2 := hpow2.inv (pow_ne_zero 2 h1x)
  refine (hd1.add hd2).congr_deriv ?_
  unfold pauliBarrierCubic1D
  field_simp [hx, h1x]

theorem pauliBarrierHess1D_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < pauliBarrierHess1D x :=
  intervalBarrierHessian_pos hx0 hx1

theorem pauliBarrier1D_self_concordant_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (pauliBarrierCubic1D x) ^ 2 ≤ 4 * (pauliBarrierHess1D x) ^ 3 := by
  rw [pauliBarrierCubic1D_eq_paraKahlerBarrierThird]
  exact paraKahler_barrier_self_concordant_sq hx0 hx1

theorem pauliBarrier1D_self_concordant {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    |pauliBarrierCubic1D x| ≤ 2 * (pauliBarrierHess1D x) ^ (3 / 2 : ℝ) := by
  have hsq := pauliBarrier1D_self_concordant_sq hx0 hx1
  have hhess : 0 ≤ pauliBarrierHess1D x := (pauliBarrierHess1D_pos hx0 hx1).le
  have hrpow : (2 * (pauliBarrierHess1D x) ^ (3 / 2 : ℝ)) ^ 2 =
      4 * (pauliBarrierHess1D x) ^ 3 := by
    rw [mul_pow, rpow_three_halves_eq_mul_sqrt _ hhess]
    have hmul : (pauliBarrierHess1D x * Real.sqrt (pauliBarrierHess1D x)) ^ 2 =
        (pauliBarrierHess1D x) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hhess]
      ring
    rw [hmul]
    norm_num
  have hle_sq : pauliBarrierCubic1D x ^ 2 ≤ (2 * (pauliBarrierHess1D x) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hrpow]; exact hsq
  have hnonneg : 0 ≤ 2 * (pauliBarrierHess1D x) ^ (3 / 2 : ℝ) := by positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle_sq hnonneg)

/-- Singular boundary blow-up as `x → 0⁺`: `pauliBarrier1D x → +∞`. -/
theorem pauliBarrier1D_tendsto_zero_right :
    Filter.Tendsto pauliBarrier1D (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Filter.Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Filter.Tendsto (fun x : ℝ => -Real.log (1 - x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
      ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).continuousWithinAt.tendsto.mono_right (by simp)
    have hlog := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hsub
    simpa [Real.log_one] using hlog.neg
  have heq : pauliBarrier1D = fun x : ℝ => -Real.log x + -Real.log (1 - x) := by
    funext x
    simp [pauliBarrier1D, intervalBarrier, leftSheetBarrier, rightSheetBarrier,
      InfoGeometry.Convex.SelfConcordantLogBarrier.logBarrier]
  rw [heq]
  exact Filter.Tendsto.atTop_add h1 h2

/-- Singular boundary blow-up as `x → 1⁻`: `pauliBarrier1D x → +∞`, by reflection `1 - x`. -/
theorem pauliBarrier1D_tendsto_one_left :
    Filter.Tendsto pauliBarrier1D (𝓝[<] (1 : ℝ)) atTop := by
  have hsymm : pauliBarrier1D = fun x : ℝ => pauliBarrier1D (1 - x) := by
    funext x; exact (intervalBarrier_one_sub x).symm
  rw [hsymm]
  have hmap : Filter.Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · let g : ℝ → ℝ := fun x => 1 - x
      have hg : Continuous g := continuous_const.sub continuous_id
      have h := hg.continuousWithinAt (s := Set.Iio (1 : ℝ)) (x := (1 : ℝ))
      simpa [g] using h.tendsto
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      exact sub_pos.mpr hx
  exact pauliBarrier1D_tendsto_zero_right.comp hmap

/-- Diagonal spectral evaluation of `pauliBarrierPotential` on `0 < rᵢ < 1`. -/
theorem pauliBarrier_diagonal {n : ℕ} (r : Fin n → ℝ)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    pauliBarrierPotential (Matrix.diagonal r) = ∑ i : Fin n, pauliBarrier1D (r i) := by
  have hdet1 : 0 < (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hr0 i
  have h1m : 1 - Matrix.diagonal r = Matrix.diagonal (fun i => 1 - r i) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hdet2 : 0 < (1 - Matrix.diagonal r).det := by
    rw [h1m, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => sub_pos.mpr (hr1 i)
  rw [pauliBarrier_eq_neg_log_det_add _ hdet1 hdet2]
  unfold negLogDetMat
  rw [h1m, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [Real.log_prod (fun i _ => (hr0 i).ne'), Real.log_prod (fun i _ => (sub_pos.mpr (hr1 i)).ne')]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pauliBarrier1D, intervalBarrier, leftSheetBarrier, rightSheetBarrier,
    InfoGeometry.Convex.SelfConcordantLogBarrier.logBarrier]

private lemma inv_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  have hunit : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  calc (Matrix.diagonal d)⁻¹
      = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) := by
          rw [hmul, mul_one]
    _ = ((Matrix.diagonal d)⁻¹ * Matrix.diagonal d) * Matrix.diagonal (fun i => (d i)⁻¹) := by
          rw [mul_assoc]
    _ = Matrix.diagonal (fun i => (d i)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hunit, one_mul]

/-- Diagonal spectral evaluation of Orders 1–3 (`pauliBarrierGrad`, `pauliBarrierMetric`, `pauliBarrierCubicDiag`). -/
theorem pauliBarrier_orders123_diagonal {n : ℕ} (r v w : Fin n → ℝ)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    pauliBarrierGrad (Matrix.diagonal r) (Matrix.diagonal v) =
      ∑ i : Fin n, pauliBarrierGrad1D (r i) * v i ∧
    pauliBarrierMetric (Matrix.diagonal r) (Matrix.diagonal v) (Matrix.diagonal w) =
      ∑ i : Fin n, pauliBarrierHess1D (r i) * v i * w i ∧
    pauliBarrierCubicDiag (Matrix.diagonal r) (Matrix.diagonal v) =
      ∑ i : Fin n, pauliBarrierCubic1D (r i) * v i ^ 3 := by
  have h1m : 1 - Matrix.diagonal r = Matrix.diagonal (fun i => 1 - r i) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hRinv : (Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun i => (r i)⁻¹) :=
    inv_diagonal_eq r (fun i => (hr0 i).ne')
  have hIRinv : (1 - Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun i => (1 - r i)⁻¹) := by
    rw [h1m]
    exact inv_diagonal_eq (fun i => 1 - r i) (fun i => (sub_pos.mpr (hr1 i)).ne')
  refine ⟨?_, ?_, ?_⟩
  · unfold pauliBarrierGrad pauliBarrierGrad1D intervalBarrierGradient
    rw [hRinv, hIRinv]
    have hsub : Matrix.diagonal (fun i => (1 - r i)⁻¹) - Matrix.diagonal (fun i => (r i)⁻¹) =
        Matrix.diagonal (fun i => -(r i)⁻¹ + (1 - r i)⁻¹) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]; ring
    rw [hsub, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  · unfold pauliBarrierMetric pauliBarrierHess1D intervalBarrierHessian
    rw [hRinv, hIRinv]
    simp only [Matrix.diagonal_mul_diagonal]
    have hadd : Matrix.diagonal (fun i => (r i)⁻¹ * v i * (r i)⁻¹ * w i) +
        Matrix.diagonal (fun i => (1 - r i)⁻¹ * v i * (1 - r i)⁻¹ * w i) =
        Matrix.diagonal (fun i => (1 / r i ^ 2 + 1 / (1 - r i) ^ 2) * v i * w i) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      field_simp [(hr0 i).ne', (sub_pos.mpr (hr1 i)).ne']
    rw [hadd, Matrix.trace_diagonal]
  · unfold pauliBarrierCubicDiag pauliBarrierCubic1D
    rw [hRinv, hIRinv]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [(hr0 i).ne', (sub_pos.mpr (hr1 i)).ne']

/-- Spectral Nesterov self-concordance for diagonal `R = diag(r)` (`0 < rᵢ < 1`) and `V = diag(v)`:
`|D³Φ_Pauli(R)[V,V,V]| ≤ 2 (D²Φ_Pauli(R)[V,V])^(3/2)`. -/
theorem pauliBarrier_diagonal_self_concordant {n : ℕ} (r v : Fin n → ℝ)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    |pauliBarrierCubicDiag (Matrix.diagonal r) (Matrix.diagonal v)| ≤
      2 * (pauliBarrierMetric (Matrix.diagonal r) (Matrix.diagonal v) (Matrix.diagonal v)) ^ (3 / 2 : ℝ) := by
  have h123 := pauliBarrier_orders123_diagonal r v v hr0 hr1
  rw [h123.2.2, h123.2.1]
  have hterm : ∀ i : Fin n,
      |pauliBarrierCubic1D (r i) * v i ^ 3| ≤
        2 * (pauliBarrierHess1D (r i) * v i * v i) ^ (3 / 2 : ℝ) := by
    intro i
    have hsc := pauliBarrier1D_self_concordant (hr0 i) (hr1 i)
    have hhess_pos := (pauliBarrierHess1D_pos (hr0 i) (hr1 i)).le
    have hv_abs : |v i ^ 3| = (v i ^ 2) ^ (3 / 2 : ℝ) := abs_cube_eq_sq_rpow_three_halves (v i)
    rw [abs_mul, hv_abs]
    have hprod : pauliBarrierHess1D (r i) * v i * v i = pauliBarrierHess1D (r i) * v i ^ 2 := by
      rw [sq, mul_assoc]
    rw [hprod, Real.mul_rpow hhess_pos (sq_nonneg (v i))]
    calc |pauliBarrierCubic1D (r i)| * (v i ^ 2) ^ (3 / 2 : ℝ)
        ≤ (2 * (pauliBarrierHess1D (r i)) ^ (3 / 2 : ℝ)) * (v i ^ 2) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsc (Real.rpow_nonneg (sq_nonneg _) _)
      _ = 2 * ((pauliBarrierHess1D (r i)) ^ (3 / 2 : ℝ) * (v i ^ 2) ^ (3 / 2 : ℝ)) :=
          mul_assoc _ _ _
  calc |∑ i : Fin n, pauliBarrierCubic1D (r i) * v i ^ 3|
      ≤ ∑ i : Fin n, |pauliBarrierCubic1D (r i) * v i ^ 3| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 2 * (pauliBarrierHess1D (r i) * v i * v i) ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i : Fin n, (pauliBarrierHess1D (r i) * v i * v i) ^ (3 / 2 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (∑ i : Fin n, pauliBarrierHess1D (r i) * v i * v i) ^ (3 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine finset_sum_rpow_three_halves_le Finset.univ _ fun i _ => ?_
        have hp : 0 ≤ pauliBarrierHess1D (r i) := (pauliBarrierHess1D_pos (hr0 i) (hr1 i)).le
        have hsq : pauliBarrierHess1D (r i) * v i * v i = pauliBarrierHess1D (r i) * v i ^ 2 := by ring
        rw [hsq]
        exact mul_nonneg hp (sq_nonneg _)

end PauliBarrier1DAndSpectral

/-! ## Part 2: Fermionic Massieu Free Entropy `Ψ_FD` (Orders 0–3, Legendre, Duhamel BKM, Limits, Gibbs Separation) -/

section FermionicMassieu1D

/-- 1D Fermionic Massieu free entropy `ψ_FD(h) = ln(1 + exp(-h))`, reusing
`RieffelVanDaeleHalmosBogoliubovBridge.massieuFreeEntropy 1 h`. -/
def fermionicMassieu1D (h : ℝ) : ℝ :=
  massieuFreeEntropy 1 h

/-- 1D Fermi–Dirac occupation `r(h) = (1 + exp h)⁻¹ = exp(-h) / (1 + exp(-h))`,
reusing `RieffelVanDaeleHalmosBogoliubovBridge.fermiOccupation 1 h`. -/
def fermiOccupation1D (h : ℝ) : ℝ :=
  fermiOccupation 1 h

def fermionicGrad1D (h : ℝ) : ℝ :=
  -fermiOccupation1D h

def fermionicFisher1D (h : ℝ) : ℝ :=
  fermiOccupation1D h * (1 - fermiOccupation1D h)

def fermionicCubic1D (h : ℝ) : ℝ :=
  -fermiOccupation1D h * (1 - fermiOccupation1D h) * (1 - 2 * fermiOccupation1D h)

/-- Binary von Neumann / Fermi entropy `s(r) = -r ln r - (1 - r) ln(1 - r)`. -/
def binaryFermiEntropy (r : ℝ) : ℝ :=
  -r * Real.log r - (1 - r) * Real.log (1 - r)

lemma fermiOccupation1D_eq_inv (h : ℝ) :
    fermiOccupation1D h = (1 + Real.exp h)⁻¹ := by
  unfold fermiOccupation1D fermiOccupation
  have h2 : 1 + Real.exp h ≠ 0 := by positivity
  rw [neg_one_mul, Real.exp_neg]
  field_simp [h2]
  ring

lemma one_sub_fermiOccupation1D (h : ℝ) :
    1 - fermiOccupation1D h = Real.exp h / (1 + Real.exp h) := by
  rw [fermiOccupation1D_eq_inv]
  have h2 : 1 + Real.exp h ≠ 0 := by positivity
  field_simp [h2]
  ring

lemma fermiOccupation1D_pos (h : ℝ) : 0 < fermiOccupation1D h := by
  rw [fermiOccupation1D_eq_inv]
  positivity

lemma fermiOccupation1D_lt_one (h : ℝ) : fermiOccupation1D h < 1 := by
  rw [← sub_pos, one_sub_fermiOccupation1D]
  positivity

theorem fermiOccupation1D_strictAnti : StrictAnti fermiOccupation1D := by
  intro a b hab
  rw [fermiOccupation1D_eq_inv, fermiOccupation1D_eq_inv]
  exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.mpr hab])

theorem fermionicFisher1D_pos (h : ℝ) : 0 < fermionicFisher1D h := by
  unfold fermionicFisher1D
  exact mul_pos (fermiOccupation1D_pos h) (sub_pos.mpr (fermiOccupation1D_lt_one h))

/-- Order-1 `HasDerivAt` of `fermionicMassieu1D`, bridging `massieuFreeEntropy_hasDerivAt_gap`. -/
theorem hasDerivAt_fermionicMassieu1D (h : ℝ) :
    HasDerivAt fermionicMassieu1D (fermionicGrad1D h) h := by
  have hd := massieuFreeEntropy_hasDerivAt_gap 1 h
  change HasDerivAt (fun g => massieuFreeEntropy 1 g) (fermionicGrad1D h) h
  exact hd.congr_deriv (by simp [fermionicGrad1D, fermiOccupation1D])

/-- Order-2 `HasDerivAt` of `fermionicGrad1D`. -/
theorem hasDerivAt_fermionicGrad1D (h : ℝ) :
    HasDerivAt fermionicGrad1D (fermionicFisher1D h) h := by
  have heq : fermionicGrad1D = fun t : ℝ => -(1 + Real.exp t)⁻¹ := by
    funext t; unfold fermionicGrad1D; rw [fermiOccupation1D_eq_inv]
  rw [heq]
  have hsum : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp h) h :=
    ((hasDerivAt_const h (1 : ℝ)).add (Real.hasDerivAt_exp h)).congr_deriv (by ring)
  have hpos : 1 + Real.exp h ≠ 0 := by positivity
  have hinv := (hsum.inv hpos).neg
  refine hinv.congr_deriv ?_
  unfold fermionicFisher1D
  rw [fermiOccupation1D_eq_inv]
  field_simp [hpos]
  ring

/-- Order-3 `HasDerivAt` of `fermionicFisher1D`. -/
theorem hasDerivAt_fermionicFisher1D (h : ℝ) :
    HasDerivAt fermionicFisher1D (fermionicCubic1D h) h := by
  have heq : fermionicFisher1D = fun t : ℝ => (1 + Real.exp t)⁻¹ * (1 - (1 + Real.exp t)⁻¹) := by
    funext t; unfold fermionicFisher1D; rw [fermiOccupation1D_eq_inv]
  rw [heq]
  have hsum : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp h) h :=
    ((hasDerivAt_const h (1 : ℝ)).add (Real.hasDerivAt_exp h)).congr_deriv (by ring)
  have hpos : 1 + Real.exp h ≠ 0 := by positivity
  have hr : HasDerivAt (fun t : ℝ => (1 + Real.exp t)⁻¹) (-Real.exp h / (1 + Real.exp h) ^ 2) h :=
    hsum.inv hpos
  have h1mr : HasDerivAt (fun t : ℝ => 1 - (1 + Real.exp t)⁻¹)
      (0 - (-Real.exp h / (1 + Real.exp h) ^ 2)) h :=
    (hasDerivAt_const h (1 : ℝ)).sub hr
  have hprod := hr.mul h1mr
  refine hprod.congr_deriv ?_
  unfold fermionicCubic1D
  rw [fermiOccupation1D_eq_inv]
  field_simp [hpos]
  ring

/-- Bridge to `SouriauMassieuLogSumExpFisher.amari_massieu_eq_logSumExp`:
`fermionicMassieu1D h = logSumExp ![1, 1] ![0, 1] (-h)`. -/
theorem fermionicMassieu1D_eq_logSumExp (h : ℝ) :
    fermionicMassieu1D h =
      InfoGeometry.Analytic.logSumExp (![1, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) (-h) := by
  rw [← amari_massieu_eq_logSumExp (-h)]
  unfold fermionicMassieu1D massieuFreeEntropy InfoGeometry.Canonical.AmariBinarySimplexBridge.massieu
  simp

/-- Exact 1D logit–Fermi duality: `logitCoordinate (fermiOccupation1D h) = -h`. -/
theorem logitCoordinate_fermiOccupation1D (h : ℝ) :
    logitCoordinate (fermiOccupation1D h) = -h := by
  unfold logitCoordinate
  rw [one_sub_fermiOccupation1D, fermiOccupation1D_eq_inv]
  have hpos : 1 + Real.exp h ≠ 0 := by positivity
  rw [Real.log_inv, Real.log_div (Real.exp_ne_zero h) hpos, Real.log_exp]
  ring

/-- **1D Legendre Identity**: `ψ_FD(h) = s(r(h)) - h r(h)`. -/
theorem fermionicMassieu1D_legendre (h : ℝ) :
    fermionicMassieu1D h =
      binaryFermiEntropy (fermiOccupation1D h) - h * fermiOccupation1D h := by
  unfold fermionicMassieu1D massieuFreeEntropy binaryFermiEntropy
  rw [neg_one_mul, one_sub_fermiOccupation1D, fermiOccupation1D_eq_inv]
  have hpos : 1 + Real.exp h ≠ 0 := by positivity
  rw [Real.log_inv, Real.log_div (Real.exp_ne_zero h) hpos, Real.log_exp]
  have hexp_pos : 1 + Real.exp (-h) = (1 + Real.exp h) / Real.exp h := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero h]
    ring
  rw [hexp_pos, Real.log_div hpos (Real.exp_ne_zero h), Real.log_exp]
  field_simp [hpos]
  ring

end FermionicMassieu1D

section FermionicMassieuMatrixAndDuhamel

variable {n : ℕ}

/-- Fermi–Dirac density operator `R(h) = (I + exp h)⁻¹`. -/
def fermionicOccMat (h : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + NormedSpace.exp h)⁻¹

/-- Fermionic Massieu free entropy for symmetric `h`: `Ψ_FD(h) = ∑ᵢ ln(1 + exp(-εᵢ))`. -/
def fermionicMassieuMat (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm) : ℝ :=
  ∑ i : Fin n, fermionicMassieu1D ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvalues i)

private lemma unitary_exp_conj (U : unitary (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((U : Matrix (Fin n) (Fin n) ℝ) * A * star (U : Matrix (Fin n) (Fin n) ℝ)) =
      (U : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp A * star (U : Matrix (Fin n) (Fin n) ℝ) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨U, star (U : Matrix (Fin n) (Fin n) ℝ),
      Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩
  simpa [u] using (NormedSpace.exp_units_conj u A)

private lemma norm_exp_diagonal (d : Fin n → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
  ext i j
  let entryCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hsum : Summable (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • (Matrix.diagonal d) ^ k) :=
    NormedSpace.expSeries_summable' (Matrix.diagonal d)
  change entryCLM (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (Matrix.diagonal d) ^ k) =
    Matrix.diagonal (fun m => Real.exp (d m)) i j
  rw [entryCLM.map_tsum hsum]
  have hterm : (fun k : ℕ => entryCLM ((Nat.factorial k : ℝ)⁻¹ • (Matrix.diagonal d) ^ k)) =
      fun k : ℕ => if i = j then (Nat.factorial k : ℝ)⁻¹ * (d i) ^ k else 0 := by
    funext k
    simp only [entryCLM, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_pow]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
    simp [smul_eq_mul]
  · simp [hij]

/-- Spectral equivalence: `fermionicMassieuMat h hh = Tr(CFC.log(I + exp(-h)))`. -/
theorem fermionicMassieuMat_eq_trace_cfc_log (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm) :
    fermionicMassieuMat h hh = Matrix.trace (CFC.log (1 + NormedSpace.exp (-h))) := by
  have hh_herm : h.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hh
  let U := (hh_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hh_herm.eigenvectorUnitary
  have hneg_spec : -h = U * Matrix.diagonal (fun i => -(hh_herm.eigenvalues i)) * star U := by
    have h1 : h = U * Matrix.diagonal hh_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hh_herm.spectral_theorem
    calc -h = -(U * Matrix.diagonal hh_herm.eigenvalues * star U) := congrArg Neg.neg h1
      _ = U * (-Matrix.diagonal hh_herm.eigenvalues) * star U := by noncomm_ring
      _ = U * Matrix.diagonal (fun i => -(hh_herm.eigenvalues i)) * star U := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hexp_spec : NormedSpace.exp (-h) =
      U * Matrix.diagonal (fun i => Real.exp (-(hh_herm.eigenvalues i))) * star U := by
    rw [hneg_spec, unitary_exp_conj hh_herm.eigenvectorUnitary, norm_exp_diagonal]
  have hIpE_spec : 1 + NormedSpace.exp (-h) =
      U * Matrix.diagonal (fun i => 1 + Real.exp (-(hh_herm.eigenvalues i))) * star U := by
    rw [hexp_spec]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * 1 * star U := by rw [mul_one, hUU]
    conv_lhs => rw [h1]
    have hadd : (1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.diagonal (fun i => Real.exp (-(hh_herm.eigenvalues i))) =
        Matrix.diagonal (fun i => 1 + Real.exp (-(hh_herm.eigenvalues i))) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [← hadd]
    noncomm_ring
  have hIpE_pd : (1 + NormedSpace.exp (-h)).PosDef := by
    rw [hIpE_spec]
    have hdiag_pd : (Matrix.diagonal (fun i => 1 + Real.exp (-(hh_herm.eigenvalues i)))).PosDef :=
      Matrix.PosDef.diagonal fun i => by positivity
    have hinj : Function.Injective (star U).mulVec :=
      Matrix.mulVec_injective_of_isUnit ⟨⟨star U, U, Unitary.coe_star_mul_self _, hUU⟩, rfl⟩
    have hsim : U * Matrix.diagonal (fun i => 1 + Real.exp (-(hh_herm.eigenvalues i))) * star U =
        (star U)ᴴ * Matrix.diagonal (fun i => 1 + Real.exp (-(hh_herm.eigenvalues i))) * star U := by
      simp [Matrix.star_eq_conjTranspose]
    rw [hsim]
    exact hdiag_pd.conjTranspose_mul_mul_same hinj
  rw [trace_cfc_log_eq_log_det (1 + NormedSpace.exp (-h)) hIpE_pd, hIpE_spec]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU, Matrix.det_one, one_mul]
  rw [Matrix.det_diagonal, Real.log_prod (fun i _ => by positivity)]
  unfold fermionicMassieuMat fermionicMassieu1D massieuFreeEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Noncommuting Fermionic BKM Fisher kernel:
`K_FD(e1, e2) = (r(e1) - r(e2)) / (e2 - e1)` for `e1 ≠ e2`, and `r(e1)(1 - r(e1))` for `e1 = e2`. -/
def fermionicBKMKernel (e1 e2 : ℝ) : ℝ :=
  if e1 = e2 then fermionicFisher1D e1
  else (fermiOccupation1D e1 - fermiOccupation1D e2) / (e2 - e1)

theorem fermionicBKMKernel_symm (e1 e2 : ℝ) :
    fermionicBKMKernel e1 e2 = fermionicBKMKernel e2 e1 := by
  unfold fermionicBKMKernel
  by_cases h : e1 = e2
  · subst h; simp
  · have h' : e2 ≠ e1 := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hne : e2 - e1 ≠ 0 := sub_ne_zero.mpr h'
    have hne' : e1 - e2 ≠ 0 := sub_ne_zero.mpr h
    field_simp [hne, hne']
    ring

theorem fermionicBKMKernel_pos (e1 e2 : ℝ) : 0 < fermionicBKMKernel e1 e2 := by
  unfold fermionicBKMKernel
  split_ifs with h
  · exact fermionicFisher1D_pos e1
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos (sub_pos.mpr (fermiOccupation1D_strictAnti hlt)) (sub_pos.mpr hlt)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (fermiOccupation1D_strictAnti hgt)) (sub_neg.mpr hgt)

/-- **Exact 1D Duhamel Integral Identity for `fermionicBKMKernel`**:
`∫₀¹ r₁^s (1 - r₁)^(1 - s) r₂^(1 - s) (1 - r₂)^s ds = fermionicBKMKernel e1 e2`. -/
theorem duhamel_integral_eq_fermionicBKMKernel (e1 e2 : ℝ) :
    (∫ s in (0 : ℝ)..1,
      (fermiOccupation1D e1) ^ s * (1 - fermiOccupation1D e1) ^ (1 - s) *
        (fermiOccupation1D e2) ^ (1 - s) * (1 - fermiOccupation1D e2) ^ s) =
      fermionicBKMKernel e1 e2 := by
  have hr1 : 0 < fermiOccupation1D e1 := fermiOccupation1D_pos e1
  have hr2 : 0 < fermiOccupation1D e2 := fermiOccupation1D_pos e2
  have hexp1 : 0 < Real.exp e1 := Real.exp_pos e1
  have hexp2 : 0 < Real.exp e2 := Real.exp_pos e2
  have h1mr1 : 1 - fermiOccupation1D e1 = Real.exp e1 * fermiOccupation1D e1 := by
    rw [one_sub_fermiOccupation1D, fermiOccupation1D_eq_inv]; ring
  have h1mr2 : 1 - fermiOccupation1D e2 = Real.exp e2 * fermiOccupation1D e2 := by
    rw [one_sub_fermiOccupation1D, fermiOccupation1D_eq_inv]; ring
  have h_integrand : ∀ s : ℝ,
      (fermiOccupation1D e1) ^ s * (1 - fermiOccupation1D e1) ^ (1 - s) *
        (fermiOccupation1D e2) ^ (1 - s) * (1 - fermiOccupation1D e2) ^ s =
        (fermiOccupation1D e1 * fermiOccupation1D e2 * Real.exp e1) *
          Real.exp ((e2 - e1) * s) := by
    intro s
    rw [h1mr1, h1mr2]
    rw [Real.mul_rpow hexp1.le hr1.le, Real.mul_rpow hexp2.le hr2.le]
    have hpow1 : (fermiOccupation1D e1) ^ s * (fermiOccupation1D e1) ^ (1 - s) =
        fermiOccupation1D e1 := by
      rw [← Real.rpow_add hr1]; simp
    have hpow2 : (fermiOccupation1D e2) ^ (1 - s) * (fermiOccupation1D e2) ^ s =
        fermiOccupation1D e2 := by
      rw [← Real.rpow_add hr2]; simp
    have hexp_a : (Real.exp e1) ^ (1 - s) = Real.exp (e1 * (1 - s)) :=
      (Real.exp_mul e1 (1 - s)).symm
    have hexp_b : (Real.exp e2) ^ s = Real.exp (e2 * s) :=
      (Real.exp_mul e2 s).symm
    calc (fermiOccupation1D e1) ^ s * ((Real.exp e1) ^ (1 - s) * (fermiOccupation1D e1) ^ (1 - s)) *
          (fermiOccupation1D e2) ^ (1 - s) * ((Real.exp e2) ^ s * (fermiOccupation1D e2) ^ s)
        = ((fermiOccupation1D e1) ^ s * (fermiOccupation1D e1) ^ (1 - s)) *
            ((fermiOccupation1D e2) ^ (1 - s) * (fermiOccupation1D e2) ^ s) *
            ((Real.exp e1) ^ (1 - s) * (Real.exp e2) ^ s) := by ring
      _ = fermiOccupation1D e1 * fermiOccupation1D e2 *
            (Real.exp (e1 * (1 - s)) * Real.exp (e2 * s)) := by rw [hpow1, hpow2, hexp_a, hexp_b]
      _ = fermiOccupation1D e1 * fermiOccupation1D e2 * Real.exp (e1 * (1 - s) + e2 * s) := by
            rw [← Real.exp_add]
      _ = (fermiOccupation1D e1 * fermiOccupation1D e2 * Real.exp e1) *
            Real.exp ((e2 - e1) * s) := by
            have hlin : e1 * (1 - s) + e2 * s = e1 + (e2 - e1) * s := by ring
            rw [hlin, Real.exp_add]; ring
  simp_rw [h_integrand, intervalIntegral.integral_const_mul]
  unfold fermionicBKMKernel
  by_cases heq : e1 = e2
  · subst heq
    simp [fermionicFisher1D, h1mr1]
    ring
  · simp only [heq, ↓reduceIte]
    have hc : e2 - e1 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.exp ((e2 - e1) * t) / (e2 - e1))
          (Real.exp ((e2 - e1) * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => (e2 - e1) * t) (e2 - e1) s := by
        simpa using (hasDerivAt_id s).const_mul (e2 - e1)
      have hdiv := hlin.exp.div_const (e2 - e1)
      refine hdiv.congr_deriv ?_
      field_simp [hc]
    have hint : (∫ s in (0 : ℝ)..1, Real.exp ((e2 - e1) * s)) =
        (Real.exp (e2 - e1) - 1) / (e2 - e1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      simp [sub_div]
    rw [hint, fermiOccupation1D_eq_inv, fermiOccupation1D_eq_inv]
    have hp1 : 1 + Real.exp e1 ≠ 0 := by positivity
    have hp2 : 1 + Real.exp e2 ≠ 0 := by positivity
    have hexp_sub : Real.exp e1 * Real.exp (e2 - e1) = Real.exp e2 := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + Real.exp e1)⁻¹ * (1 + Real.exp e2)⁻¹ * Real.exp e1 *
          ((Real.exp (e2 - e1) - 1) / (e2 - e1))
        = (Real.exp e1 * Real.exp (e2 - e1) - Real.exp e1) /
            ((1 + Real.exp e1) * (1 + Real.exp e2) * (e2 - e1)) := by
          field_simp [hp1, hp2, hc]
      _ = (Real.exp e2 - Real.exp e1) / ((1 + Real.exp e1) * (1 + Real.exp e2) * (e2 - e1)) := by
          rw [hexp_sub]
      _ = ((1 + Real.exp e1)⁻¹ - (1 + Real.exp e2)⁻¹) / (e2 - e1) := by
          field_simp [hp1, hp2, hc]; ring

/-- Noncommuting Fermionic BKM Fisher bilinear form in the eigenbasis of symmetric `h`. -/
def fermionicBKMFisher (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm)
    (Δ₁ Δ₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let hh_herm := Matrix.isHermitian_iff_isSymm.mpr hh
  ∑ i : Fin n, ∑ j : Fin n,
    fermionicBKMKernel (hh_herm.eigenvalues i) (hh_herm.eigenvalues j) *
      (star (hh_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Δ₁ *
        (hh_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i *
      (star (hh_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Δ₂ *
        (hh_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i

theorem fermionicBKMFisher_symm (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm)
    (Δ₁ Δ₂ : Matrix (Fin n) (Fin n) ℝ) :
    fermionicBKMFisher h hh Δ₁ Δ₂ = fermionicBKMFisher h hh Δ₂ Δ₁ := by
  unfold fermionicBKMFisher
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

theorem fermionicBKMFisher_nonneg (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm)
    (Δ : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ fermionicBKMFisher h hh Δ Δ := by
  unfold fermionicBKMFisher
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (fermionicBKMKernel_pos _ _).le (mul_self_nonneg _)

private lemma double_sum_kernel_mul_sq_pos {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, 0 < K i j) (Dt : Matrix (Fin n) (Fin n) ℝ) (hDt : Dt ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, K i j * Dt j i * Dt j i := by
  have hne : ∃ j i : Fin n, Dt j i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hDt (Matrix.ext hall)
  rcases hne with ⟨j₀, i₀, hji⟩
  have hle1 : K i₀ j₀ * Dt j₀ i₀ * Dt j₀ i₀ ≤ ∑ j : Fin n, K i₀ j * Dt j i₀ * Dt j i₀ :=
    Finset.single_le_sum (f := fun j : Fin n => K i₀ j * Dt j i₀ * Dt j i₀)
      (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => by rw [mul_assoc]; exact mul_nonneg (hK i₀ j).le (mul_self_nonneg _))
      (Finset.mem_univ j₀)
  have hle2 : (∑ j : Fin n, K i₀ j * Dt j i₀ * Dt j i₀) ≤
      ∑ i : Fin n, ∑ j : Fin n, K i j * Dt j i * Dt j i :=
    Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, K i j * Dt j i * Dt j i)
      (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => Finset.sum_nonneg fun j _ => by
        rw [mul_assoc]; exact mul_nonneg (hK i j).le (mul_self_nonneg _))
      (Finset.mem_univ i₀)
  have hpos : 0 < K i₀ j₀ * Dt j₀ i₀ * Dt j₀ i₀ := by
    rw [mul_assoc]; exact mul_pos (hK i₀ j₀) (mul_self_pos.mpr hji)
  exact lt_of_lt_of_le hpos (hle1.trans hle2)

theorem fermionicBKMFisher_pos (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm)
    {Δ : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ ≠ 0) :
    0 < fermionicBKMFisher h hh Δ Δ := by
  unfold fermionicBKMFisher
  dsimp only
  refine double_sum_kernel_mul_sq_pos _ (fun _ _ => fermionicBKMKernel_pos _ _) _ ?_
  intro h0
  have hUU : ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self (Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary
  apply hΔ
  calc Δ = (((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        star ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) * Δ *
        (((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        star ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hUU, one_mul, mul_one]
    _ = ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (star ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Δ *
          ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        star ((Matrix.isHermitian_iff_isSymm.mpr hh).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Explicit `2 × 2` Noncommutativity Witness (`[h, Δ] ≠ 0`)**:
For `h = diag(-1, 1)` and `Δ = [[0, 1], [1, 0]]`, `h * Δ ≠ Δ * h`, and the true
noncommuting BKM Fisher value strictly exceeds the naive commuting formula `Tr(R (I - R) Δ²)`. -/
theorem fermionicBKMFisher_noncomm_witness_2x2 :
    let h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![fermiOccupation1D (-1), fermiOccupation1D 1]
    h * Δ ≠ Δ * h ∧
      Matrix.trace (R * (1 - R) * Δ * Δ) <
        (fermiOccupation1D (-1) - fermiOccupation1D 1) ∧
      Matrix.trace (R * (1 - R) * Δ * Δ) <
        (∫ s in (0 : ℝ)..1,
          2 * ((fermiOccupation1D (-1)) ^ s * (1 - fermiOccupation1D (-1)) ^ (1 - s) *
            (fermiOccupation1D 1) ^ (1 - s) * (1 - fermiOccupation1D 1) ^ s)) := by
  intro h Δ R
  have hnc : h * Δ ≠ Δ * h := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    norm_num [h, Δ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have htr : Matrix.trace (R * (1 - R) * Δ * Δ) =
      fermiOccupation1D (-1) * (1 - fermiOccupation1D (-1)) +
        fermiOccupation1D 1 * (1 - fermiOccupation1D 1) := by
    have hD2 : Δ * Δ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Δ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [mul_assoc (R * (1 - R)) Δ Δ, hD2, mul_one]
    simp [R, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hr_m1 : fermiOccupation1D (-1) = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [fermiOccupation1D_eq_inv, Real.exp_neg]
    have hpos : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hpos1 : Real.exp 1 + 1 ≠ 0 := by positivity
    field_simp [hpos, hpos1]
  have hr_p1 : fermiOccupation1D 1 = 1 / (Real.exp 1 + 1) := by
    rw [fermiOccupation1D_eq_inv]; ring
  have hdiff_gt : Matrix.trace (R * (1 - R) * Δ * Δ) <
      fermiOccupation1D (-1) - fermiOccupation1D 1 := by
    rw [htr, hr_m1, hr_p1]
    have hden : 0 < (Real.exp 1 + 1) ^ 2 := by positivity
    have hsub : (Real.exp 1 / (Real.exp 1 + 1) - 1 / (Real.exp 1 + 1)) -
        (Real.exp 1 / (Real.exp 1 + 1) * (1 - Real.exp 1 / (Real.exp 1 + 1)) +
          1 / (Real.exp 1 + 1) * (1 - 1 / (Real.exp 1 + 1))) =
        (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 + 1) ^ 2 := by
      field_simp [hden.ne']; ring
    rw [← sub_pos, hsub]
    refine div_pos ?_ hden
    nlinarith [he_gt]
  have hint_eq : (∫ s in (0 : ℝ)..1,
      2 * ((fermiOccupation1D (-1)) ^ s * (1 - fermiOccupation1D (-1)) ^ (1 - s) *
        (fermiOccupation1D 1) ^ (1 - s) * (1 - fermiOccupation1D 1) ^ s)) =
      fermiOccupation1D (-1) - fermiOccupation1D 1 := by
    rw [intervalIntegral.integral_const_mul, duhamel_integral_eq_fermionicBKMKernel]
    unfold fermionicBKMKernel
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hne, ↓reduceIte]
    ring
  refine ⟨hnc, hdiff_gt, ?_⟩
  rw [hint_eq]
  exact hdiff_gt

/-- Symmetric 2nd divided difference of `fermiOccupation1D` for Order-3 Fermionic Amari skewness. -/
def fermionicDivDiff2 (e1 e2 e3 : ℝ) : ℝ :=
  if e1 = e2 then
    if e2 = e3 then
      (1 / 2 : ℝ) * fermiOccupation1D e1 * (1 - fermiOccupation1D e1) * (1 - 2 * fermiOccupation1D e1)
    else
      ((fermiOccupation1D e1 - fermiOccupation1D e3) / (e1 - e3) -
        (-fermiOccupation1D e1 * (1 - fermiOccupation1D e1))) / (e3 - e1)
  else if e2 = e3 then
    ((fermiOccupation1D e1 - fermiOccupation1D e2) / (e1 - e2) -
      (-fermiOccupation1D e2 * (1 - fermiOccupation1D e2))) / (e1 - e2)
  else if e1 = e3 then
    ((fermiOccupation1D e1 - fermiOccupation1D e2) / (e1 - e2) -
      (-fermiOccupation1D e1 * (1 - fermiOccupation1D e1))) / (e2 - e1)
  else
    ((fermiOccupation1D e1 - fermiOccupation1D e2) / (e1 - e2) -
      (fermiOccupation1D e2 - fermiOccupation1D e3) / (e2 - e3)) / (e1 - e3)

/-- Order-3 Fermionic Amari skewness tensor in the eigenbasis of symmetric `h`:
`D³Ψ_FD(h)[Δ₁, Δ₂, Δ₃] = -2 ∑_{i,j,k} r[εᵢ, εⱼ, εₖ] Δ̃₁(k,i) Δ̃₂(i,j) Δ̃₃(j,k)`. -/
def fermionicAmariCubic (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.IsSymm)
    (Δ₁ Δ₂ Δ₃ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let hh_herm := Matrix.isHermitian_iff_isSymm.mpr hh
  let U : Matrix (Fin n) (Fin n) ℝ := hh_herm.eigenvectorUnitary
  let D1 := star U * Δ₁ * U
  let D2 := star U * Δ₂ * U
  let D3 := star U * Δ₃ * U
  (-2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    fermionicDivDiff2 (hh_herm.eigenvalues i) (hh_herm.eigenvalues j) (hh_herm.eigenvalues k) *
      D1 k i * D2 i j * D3 j k

/-- On the commuting diagonal `(e, d)`, `fermionicDivDiff2 e_i e_i e_i` reduces to
`-(1/2) * fermionicCubic1D e_i`, so `-2 * ∑ i, fermionicDivDiff2 e_i e_i e_i * (d i)^3 = ∑ i, fermionicCubic1D (e i) * (d i)^3`. -/
theorem fermionicCubic_diagonal_formula (e d : Fin n → ℝ) :
    -2 * ∑ i : Fin n, fermionicDivDiff2 (e i) (e i) (e i) * (d i) ^ 3 =
      ∑ i : Fin n, fermionicCubic1D (e i) * (d i) ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fermionicDivDiff2 fermionicCubic1D
  simp only [↓reduceIte]
  ring

end FermionicMassieuMatrixAndDuhamel

section ZeroTemperatureAndGibbsSeparation

/-- Smooth `T → 0` (`β → ∞`) limit of `fermionicMassieu1D (β * h) / β` for `h < 0`:
converges to `-h = |h|`, contrasting with the Pauli barrier blow-up. -/
theorem fermionicMassieu1D_zero_temp_neg {h : ℝ} (hh : h < 0) :
    Filter.Tendsto (fun β : ℝ => fermionicMassieu1D (β * h) / β) atTop (𝓝 (-h)) := by
  have hbound : ∀ᶠ β : ℝ in atTop,
      -h ≤ fermionicMassieu1D (β * h) / β ∧
        fermionicMassieu1D (β * h) / β ≤ -h + Real.log 2 / β := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have hneg_le : 0 ≤ -(β * h) := by nlinarith
    have hexp_ge : 1 ≤ Real.exp (-(β * h)) := Real.one_le_exp hneg_le
    have hlog_eq : fermionicMassieu1D (β * h) =
        -(β * h) + Real.log (1 + Real.exp (β * h)) := by
      unfold fermionicMassieu1D massieuFreeEntropy
      rw [neg_one_mul]
      have hfac : 1 + Real.exp (-(β * h)) = Real.exp (-(β * h)) * (1 + Real.exp (β * h)) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        simp [add_comm]
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have hrem_nonneg : 0 ≤ Real.log (1 + Real.exp (β * h)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (β * h)])
    have hrem_le : Real.log (1 + Real.exp (β * h)) ≤ Real.log 2 := by
      apply Real.log_le_log (by positivity)
      have hbh_neg : β * h ≤ 0 := by nlinarith
      linarith [Real.exp_le_one_iff.mpr hbh_neg]
    rw [hlog_eq, add_div]
    have hdiv : -(β * h) / β = -h := by field_simp [hβ.ne']
    rw [hdiv]
    constructor
    · linarith [div_nonneg hrem_nonneg hβ.le]
    · linarith [div_le_div_of_nonneg_right hrem_le hβ.le]
  have hlo : Filter.Tendsto (fun _ : ℝ => -h) atTop (𝓝 (-h)) := tendsto_const_nhds
  have hhi : Filter.Tendsto (fun β : ℝ => -h + Real.log 2 / β) atTop (𝓝 (-h)) := by
    have hz : Filter.Tendsto (fun β : ℝ => Real.log 2 / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hlo.add hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbound.mono fun _ hp => hp.1) (hbound.mono fun _ hp => hp.2)

/-- Smooth `T → 0` (`β → ∞`) limit of `fermionicMassieu1D (β * h)` for `h > 0`:
converges smoothly to `0`. -/
theorem fermionicMassieu1D_zero_temp_pos {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun β : ℝ => fermionicMassieu1D (β * h)) atTop (𝓝 0) := by
  have heq : (fun β : ℝ => fermionicMassieu1D (β * h)) =
      fun β : ℝ => Real.log (1 + Real.exp (-(β * h))) := by
    funext β; simp [fermionicMassieu1D, massieuFreeEntropy]
  rw [heq]
  have hneg : Filter.Tendsto (fun β : ℝ => -(β * h)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hh)
  have hexp : Filter.Tendsto (fun β : ℝ => Real.exp (-(β * h))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hadd : Filter.Tendsto (fun β : ℝ => 1 + Real.exp (-(β * h))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hlog := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hadd
  simpa [Function.comp_def, Real.log_one] using hlog

/-- Contrast: while `fermionicMassieu1D (β * h) → 0` smoothly as `β → ∞` for `h > 0`,
`pauliBarrier1D (fermiOccupation1D (β * h)) → +∞`. -/
theorem pauliBarrier_blowup_at_fermi_zero_temp_pos {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun β : ℝ => pauliBarrier1D (fermiOccupation1D (β * h))) atTop atTop := by
  have hocc_tend : Filter.Tendsto (fun β : ℝ => fermiOccupation1D (β * h)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have heq : (fun β : ℝ => fermiOccupation1D (β * h)) =
          fun β : ℝ => (1 + Real.exp (β * h))⁻¹ := by
        funext β; exact fermiOccupation1D_eq_inv (β * h)
      rw [heq]
      have hexp : Filter.Tendsto (fun β : ℝ => Real.exp (β * h)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hh)
      exact Filter.Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_left _ (1 : ℝ) hexp)
    · exact Filter.Eventually.of_forall fun β => fermiOccupation1D_pos (β * h)
  exact pauliBarrier1D_tendsto_zero_right.comp hocc_tend

/-- **Explicit Separation from Gibbs `thermalMassieu` (1D, `h = 0`)**:
`fermionicMassieu1D 0 = log 2 ≠ 0 = thermalMassieu (0 : Matrix (Fin 1) (Fin 1) ℝ)`. -/
theorem fermionic_vs_gibbs_separation_1d :
    fermionicMassieu1D 0 = Real.log 2 ∧
      thermalMassieu (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∧
      fermionicMassieu1D 0 ≠ thermalMassieu (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hfd : fermionicMassieu1D 0 = Real.log 2 := by
    unfold fermionicMassieu1D massieuFreeEntropy
    norm_num
  have hgibbs : thermalMassieu (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    unfold thermalMassieu InfoGeometry.Thermo.RealMatrixGibbs.massieu
      InfoGeometry.Thermo.RealMatrixGibbs.partition
    rw [neg_zero, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨hfd, hgibbs, ?_⟩
  rw [hfd, hgibbs]
  exact hne

/-- **Explicit Separation from Gibbs `thermalMassieu` (2 × 2, `h = 0`)**:
`fermionicMassieuMat 0 = 2 * log 2 ≠ log 2 = thermalMassieu (0 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem fermionic_vs_gibbs_separation_2x2 :
    let hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.transpose_zero
    fermionicMassieuMat (0 : Matrix (Fin 2) (Fin 2) ℝ) hzero = 2 * Real.log 2 ∧
      thermalMassieu (0 : Matrix (Fin 2) (Fin 2) ℝ) = Real.log 2 ∧
      fermionicMassieuMat (0 : Matrix (Fin 2) (Fin 2) ℝ) hzero ≠
        thermalMassieu (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro hzero
  have hfd : fermionicMassieuMat (0 : Matrix (Fin 2) (Fin 2) ℝ) hzero =
      2 * Real.log 2 := by
    rw [fermionicMassieuMat_eq_trace_cfc_log _ hzero, neg_zero,
      NormedSpace.exp_zero]
    have h2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1).PosDef :=
      Matrix.PosDef.one.add Matrix.PosDef.one
    rw [trace_cfc_log_eq_log_det _ h2]
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
    rw [h11, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow]
    norm_num
  have hgibbs : thermalMassieu (0 : Matrix (Fin 2) (Fin 2) ℝ) = Real.log 2 := by
    unfold thermalMassieu InfoGeometry.Thermo.RealMatrixGibbs.massieu
      InfoGeometry.Thermo.RealMatrixGibbs.partition
    rw [neg_zero, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hne : 2 * Real.log 2 ≠ Real.log 2 := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨hfd, hgibbs, ?_⟩
  rw [hfd, hgibbs]
  exact hne

end ZeroTemperatureAndGibbsSeparation

section AxiomAudit

#print axioms pauliBarrier_eq_neg_log_det_add
#print axioms pauliBarrier_eq_trace_hatPhi
#print axioms pauliBarrierCubic_diag_eq
#print axioms parakahlerHalfCubic_eq_neg_half
#print axioms pauliBarrierMetric_nonneg
#print axioms pauliBarrierMetric_pos
#print axioms hasDerivAt_pauliBarrierPotential
#print axioms hasDerivAt_pauliBarrierGrad
#print axioms hasDerivAt_pauliBarrierMetric
#print axioms hasDerivAt_pauliBarrier1D
#print axioms hasDerivAt_pauliBarrierGrad1D
#print axioms hasDerivAt_pauliBarrierHess1D
#print axioms pauliBarrier1D_self_concordant
#print axioms pauliBarrier1D_tendsto_zero_right
#print axioms pauliBarrier1D_tendsto_one_left
#print axioms pauliBarrier_diagonal
#print axioms pauliBarrier_orders123_diagonal
#print axioms pauliBarrier_diagonal_self_concordant
#print axioms hasDerivAt_fermionicMassieu1D
#print axioms hasDerivAt_fermionicGrad1D
#print axioms hasDerivAt_fermionicFisher1D
#print axioms fermionicMassieu1D_eq_logSumExp
#print axioms fermionicMassieu1D_legendre
#print axioms fermionicMassieuMat_eq_trace_cfc_log
#print axioms duhamel_integral_eq_fermionicBKMKernel
#print axioms fermionicBKMFisher_nonneg
#print axioms fermionicBKMFisher_pos
#print axioms fermionicBKMFisher_noncomm_witness_2x2
#print axioms fermionicCubic_diagonal_formula
#print axioms fermionicMassieu1D_zero_temp_neg
#print axioms fermionicMassieu1D_zero_temp_pos
#print axioms pauliBarrier_blowup_at_fermi_zero_temp_pos
#print axioms fermionic_vs_gibbs_separation_1d
#print axioms fermionic_vs_gibbs_separation_2x2

end AxiomAudit

end InfoGeometry.Synthesis.PauliBarrierMassieuOrder03Bridge

end