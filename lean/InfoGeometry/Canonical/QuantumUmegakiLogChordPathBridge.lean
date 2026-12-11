/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge
import InfoGeometry.Canonical.BKMMetriplecticTrajectorySecondLaw
import InfoGeometry.Canonical.NoncommutativeGibbsFaithfulNormalizationBridge

set_option autoImplicit false
set_option maxHeartbeats 10000000

/-!
# Normalized exponential path along a finite Umegaki log chord

For faithful finite-dimensional density operators, this file proves the
endpoints of the affine logarithmic chord and differentiates its actual
normalized-exponential path at every parameter. The derivative is recorded in
the existing centered Kubo--Mori response form. At the initial parameter, its
mixture pairing is identified with the ambient inverse-Kubo--Mori pairing from
`NoncommutativeUmegakiBKMChordBridge` by using the trace-zero state tangent.
-/

noncomputable section

namespace InfoGeometry.Canonical.QuantumUmegakiLogChordPathBridge

open SouriauOnsagerBKM
open InfoGeometry.Canonical.BKMMetriplecticTrajectorySecondLaw
open InfoGeometry.Canonical.FiniteSelfAdjointGibbsStateBridge
open InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge
open InfoGeometry.Canonical.NoncommutativeGibbsExpectationBridge
open InfoGeometry.Canonical.NoncommutativeGibbsFaithfulNormalizationBridge
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix

variable {n : ℕ}

/-- Normalizing the exponential of a faithful density's logarithm recovers
that density. -/
theorem normalizedExponential_log_density
    (D : FaithfulDensityOperator n) :
    normalizedExponential (CFC.log D.rho) = D.rho := by
  unfold normalizedExponential
  rw [tracedExponential_apply, CFC.exp_log D.rho D.strictlyPositive]
  change (finiteOperatorTrace D.rho)⁻¹ • D.rho = D.rho
  rw [D.trace_one]
  simp

variable [Nonempty (Fin n)]

private lemma hasDerivAt_add_real_smul
    (B V : FiniteOperatorAlgebra n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => B + s • V) V t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h :
      (fun s : ℝ => s⁻¹ • ((B + (t + s) • V) - (B + t • V))) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun _ => V := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    rw [real_smul_eq_complex_smul, add_sub_add_left_eq_sub,
      real_smul_eq_complex_smul, real_smul_eq_complex_smul, Complex.ofReal_inv]
    have hsub : ((t + s : ℝ) : ℂ) • V - (t : ℂ) • V = (s : ℂ) • V := by
      rw [Complex.ofReal_add, add_smul (t : ℂ) (s : ℂ) V, add_sub_cancel_left]
    rw [hsub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs0), one_smul]
  exact tendsto_const_nhds.congr' h.symm

/-- The operator logarithm increment from `S` to `T`. -/
def logChord (S T : FaithfulDensityOperator n) : FiniteOperatorAlgebra n :=
  CFC.log T.rho - CFC.log S.rho

/-- Affine interpolation between the endpoint CFC logarithms. -/
def logChordPath (S T : FaithfulDensityOperator n) (t : ℝ) :
    FiniteOperatorAlgebra n :=
  CFC.log S.rho + t • logChord S T

theorem logChordPath_at_zero (S T : FaithfulDensityOperator n) :
    logChordPath S T 0 = CFC.log S.rho := by
  change CFC.log S.rho + (0 : ℝ) • logChord S T = CFC.log S.rho
  have hzero : (0 : ℝ) • logChord S T = 0 := by
    apply matrixOfOp_injective
    simp only [matrixOfOp_real_smul, matrixOfOp_zero]
    norm_num
  rw [hzero, add_zero]

theorem logChordPath_at_one (S T : FaithfulDensityOperator n) :
    logChordPath S T 1 = CFC.log T.rho := by
  simp only [logChordPath, logChord, one_smul]
  abel

theorem logChordPath_hasDerivAt_zero (S T : FaithfulDensityOperator n) :
    HasDerivAt (logChordPath S T) (logChord S T) 0 := by
  change HasDerivAt
    (fun t : ℝ => CFC.log S.rho + t • logChord S T)
    (logChord S T) 0
  exact hasDerivAt_add_real_smul (CFC.log S.rho) (logChord S T) 0

theorem logChordPath_isSelfAdjoint
    (S T : FaithfulDensityOperator n) (t : ℝ) :
    IsSelfAdjoint (logChordPath S T t) := by
  have hS : IsSelfAdjoint (CFC.log S.rho) := IsSelfAdjoint.cfc
  have hT : IsSelfAdjoint (CFC.log T.rho) := IsSelfAdjoint.cfc
  have hV : IsSelfAdjoint (logChord S T) := by
    rw [isSelfAdjoint_iff]
    change star (CFC.log T.rho - CFC.log S.rho) =
      CFC.log T.rho - CFC.log S.rho
    have hsub := (finiteOperatorStarRealCLM n).map_sub
      (CFC.log T.rho) (CFC.log S.rho)
    change star (CFC.log T.rho - CFC.log S.rho) =
      star (CFC.log T.rho) - star (CFC.log S.rho) at hsub
    rw [hsub, hT.star_eq, hS.star_eq]
  change IsSelfAdjoint (CFC.log S.rho + t • logChord S T)
  have hscaled : IsSelfAdjoint (t • logChord S T) := by
    rw [isSelfAdjoint_iff, real_smul_eq_complex_smul, star_smul,
      Complex.star_def, Complex.conj_ofReal, hV.star_eq]
  rw [isSelfAdjoint_iff]
  have hadd := (finiteOperatorStarRealCLM n).map_add
    (CFC.log S.rho) (t • logChord S T)
  rw [show star (CFC.log S.rho + t • logChord S T) =
    star (CFC.log S.rho) + star (t • logChord S T) from hadd,
    hS.star_eq, hscaled.star_eq]

noncomputable def logChordDensity
    (S T : FaithfulDensityOperator n) (t : ℝ) :
    FaithfulDensityOperator n :=
  faithfulGibbsDensity (logChordPath S T t)
    (logChordPath_isSelfAdjoint S T t)
    (tracedExponential_re_pos_of_isSelfAdjoint
      (logChordPath S T t) (logChordPath_isSelfAdjoint S T t))

/-- The actual logarithm of each normalized chord density is its affine
logarithmic exponent minus the real log-partition scalar. -/
theorem logChordDensity_log
    (S T : FaithfulDensityOperator n) (t : ℝ) :
    CFC.log (logChordDensity S T t).rho =
      logChordPath S T t -
        Real.log (gibbsPartitionReal (logChordPath S T t)) •
          (1 : FiniteOperatorAlgebra n) := by
  unfold logChordDensity
  exact faithfulGibbsDensity_log (logChordPath S T t)
    (logChordPath_isSelfAdjoint S T t)
    (tracedExponential_re_pos_of_isSelfAdjoint
      (logChordPath S T t) (logChordPath_isSelfAdjoint S T t))

/-- At an intermediate chord point, the residual logarithmic chord to the
endpoint is `(1 - t)` times the original chord, up to a central scalar. -/
theorem logChordDensity_to_endpoint_logChord
    (S T : FaithfulDensityOperator n) (t : ℝ) :
    InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChord
        (logChordDensity S T t) T =
      (1 - t) • logChord S T +
        Real.log (gibbsPartitionReal (logChordPath S T t)) •
          (1 : FiniteOperatorAlgebra n) := by
  rw [InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChord,
    logChordDensity_log]
  unfold logChordPath logChord
  module

/-- At every point of the affine logarithmic chord, the normalized
exponential has the existing centered Kubo--Mori response as its actual
derivative. -/
theorem normalizedExponential_logChord_hasDerivAt
    (S T : FaithfulDensityOperator n) (t : ℝ) :
    HasDerivAt (fun s => normalizedExponential (logChordPath S T s))
      ((logChordDensity S T t).kuboMoriTransform
        (logChord S T - finiteOperatorTrace
          ((logChordDensity S T t).rho * logChord S T) •
            (1 : FiniteOperatorAlgebra n))) t := by
  have hderiv := hasDerivAt_add_real_smul
    (CFC.log S.rho) (logChord S T) t
  have h := hasDerivAt_normalizedExponential
    (logChordPath S T) (logChordPath_isSelfAdjoint S T t) hderiv
  simpa only [logChordDensity] using h

noncomputable def logChordBaseDensity
    (S T : FaithfulDensityOperator n) : FaithfulDensityOperator n :=
  faithfulGibbsDensity (logChordPath S T 0)
    (by rw [logChordPath_at_zero]; exact IsSelfAdjoint.log)
    (by
      simpa [gibbsPartitionReal] using
        tracedExponential_re_pos_of_isSelfAdjoint (logChordPath S T 0)
          (by rw [logChordPath_at_zero]; exact IsSelfAdjoint.log))

theorem logChordPath_endDensity_eq
    (S T : FaithfulDensityOperator n) :
    normalizedExponential (logChordPath S T 1) = T.rho := by
  rw [logChordPath_at_one]
  exact normalizedExponential_log_density T

theorem logChordPath_startDensity_eq
    (S T : FaithfulDensityOperator n) :
    (logChordBaseDensity S T).rho = S.rho := by
  unfold logChordBaseDensity
  rw [faithfulGibbsDensity_rho_eq_normalizedExponential, logChordPath_at_zero]
  exact normalizedExponential_log_density S

/-- The actual normalized exponential path along the logarithmic chord has
the derivative supplied by the existing uncentered normalized Gibbs response
theorem. -/
theorem normalizedExponential_logChord_hasDerivAt_zero
    (S T : FaithfulDensityOperator n) :
    HasDerivAt (fun t => normalizedExponential (logChordPath S T t))
      ((logChordBaseDensity S T).kuboMoriTransform
        (logChord S T - finiteOperatorTrace
          ((logChordBaseDensity S T).rho * logChord S T) •
            (1 : FiniteOperatorAlgebra n))) 0 := by
  have hderiv := logChordPath_hasDerivAt_zero S T
  have hH : IsSelfAdjoint (logChordPath S T 0) := by
    rw [logChordPath_at_zero]
    exact IsSelfAdjoint.log
  have h := hasDerivAt_normalizedExponential
    (logChordPath S T) hH hderiv
  simpa only [logChordBaseDensity] using h

/-- On a mixture tangent, pairing with the actual normalized exponential
path derivative equals pairing with the ambient log-chord image. The scalar
centering term disappears because the mixture tangent has trace zero. -/
theorem normalizedExponential_logChord_derivative_pairing_eq_logChordImage
    (R S T : FaithfulDensityOperator n)
    (hpow : Continuous (logChordBaseDensity S T).rpow) :
    ambientInverseKuboMoriPairing (logChordBaseDensity S T) hpow
      (R.rho - (logChordBaseDensity S T).rho)
      ((logChordBaseDensity S T).kuboMoriTransform
        (logChord S T - finiteOperatorTrace
          ((logChordBaseDensity S T).rho * logChord S T) •
            (1 : FiniteOperatorAlgebra n))) =
    ambientInverseKuboMoriPairing (logChordBaseDensity S T) hpow
      (R.rho - (logChordBaseDensity S T).rho)
      (logChordImage (logChordBaseDensity S T) T) := by
  let D := logChordBaseDensity S T
  have hstart : D.rho = S.rho := logChordPath_startDensity_eq S T
  have hchord : logChord S T =
      InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChord D T := by
    change CFC.log T.rho - CFC.log S.rho =
      CFC.log T.rho - CFC.log D.rho
    rw [hstart]
  have hconstraints :=
    faithfulDensity_difference_selfAdjoint_traceZero R D
  have hstar : star (R.rho - D.rho) = R.rho - D.rho :=
    hconstraints.1.star_eq
  have htrace : finiteOperatorTrace (R.rho - D.rho) = 0 := hconstraints.2
  have hcenteredTrace (L : FiniteOperatorAlgebra n) (c : ℂ) :
      finiteOperatorTrace (star (R.rho - D.rho) *
          (L - c • (1 : FiniteOperatorAlgebra n))) =
        finiteOperatorTrace (star (R.rho - D.rho) * L) := by
    rw [hstar]
    rw [mul_sub]
    have hscalar :
        (R.rho - D.rho) * (c • (1 : FiniteOperatorAlgebra n)) =
          c • (R.rho - D.rho) := by
      rw [mul_smul_comm, mul_one]
    rw [hscalar]
    change (finiteOperatorTraceLinear n)
        ((R.rho - D.rho) * L - c • (R.rho - D.rho)) = _
    rw [(finiteOperatorTraceLinear n).map_sub,
      (finiteOperatorTraceLinear n).map_smul]
    simp only [finiteOperatorTraceLinear_apply]
    rw [htrace]
    simp
  simp only [ambientInverseKuboMoriPairing,
    InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChordImage]
  rw [D.inverseKuboMoriCLM_apply_transform hpow
      (logChord S T - finiteOperatorTrace (D.rho * logChord S T) •
        (1 : FiniteOperatorAlgebra n))]
  rw [D.inverseKuboMoriCLM_apply_transform hpow
      (InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChord D T)]
  rw [← hchord]
  exact hcenteredTrace (logChord S T)
    (finiteOperatorTrace (D.rho * logChord S T))

/-- At any chord parameter, the BKM pairing with the actual path velocity
and the pairing with the residual endpoint chord differ by the positive
scale `1 - t` (when `t < 1`). Trace-zero mixture tangents remove the central
normalization term. -/
theorem normalizedExponential_logChord_derivative_pairing_scale
    (R S T : FaithfulDensityOperator n) (t : ℝ)
    (hpow : Continuous (logChordDensity S T t).rpow) :
    ((1 - t : ℝ) : ℂ) *
        ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
          (R.rho - (logChordDensity S T t).rho)
          ((logChordDensity S T t).kuboMoriTransform
            (logChord S T - finiteOperatorTrace
              ((logChordDensity S T t).rho * logChord S T) •
                (1 : FiniteOperatorAlgebra n))) =
      ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
        (R.rho - (logChordDensity S T t).rho)
        (InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChordImage
          (logChordDensity S T t) T) := by
  let D := logChordDensity S T t
  let U := R.rho - D.rho
  let V := logChord S T
  have hconstraints := faithfulDensity_difference_selfAdjoint_traceZero R D
  have hstar : star U = U := by
    dsimp [U]
    exact hconstraints.1.star_eq
  have htrace : finiteOperatorTrace U = 0 := by
    dsimp [U]
    exact hconstraints.2
  have hcenteredTrace (L : FiniteOperatorAlgebra n) (c : ℂ) :
      finiteOperatorTrace (star U * (L - c • (1 : FiniteOperatorAlgebra n))) =
        finiteOperatorTrace (star U * L) := by
    rw [hstar, mul_sub]
    have hscalar : U * (c • (1 : FiniteOperatorAlgebra n)) = c • U := by
      rw [mul_smul_comm, mul_one]
    rw [hscalar]
    change (finiteOperatorTraceLinear n) (U * L - c • U) = _
    rw [(finiteOperatorTraceLinear n).map_sub,
      (finiteOperatorTraceLinear n).map_smul]
    simp only [finiteOperatorTraceLinear_apply, htrace, smul_eq_mul,
      mul_zero, sub_zero]
  have hscaledTrace (a b : ℝ) (L : FiniteOperatorAlgebra n) :
      finiteOperatorTrace (star U *
          (a • L + b • (1 : FiniteOperatorAlgebra n))) =
        ((a : ℂ) * finiteOperatorTrace (star U * L)) := by
    rw [mul_add]
    have hleft : star U * (a • L) = (a : ℂ) • (star U * L) := by
      rw [real_smul_eq_complex_smul, mul_smul_comm]
    have hright : star U * (b • (1 : FiniteOperatorAlgebra n)) =
        (b : ℂ) • star U := by
      rw [real_smul_eq_complex_smul, mul_smul_comm, mul_one]
    rw [hleft, hright]
    change (finiteOperatorTraceLinear n)
      ((a : ℂ) • (star U * L) + (b : ℂ) • star U) = _
    rw [(finiteOperatorTraceLinear n).map_add,
      (finiteOperatorTraceLinear n).map_smul,
      (finiteOperatorTraceLinear n).map_smul]
    simp only [finiteOperatorTraceLinear_apply, hstar, htrace,
      smul_eq_mul, mul_zero, add_zero]
  have hleft :
      ambientInverseKuboMoriPairing D hpow U
          (D.kuboMoriTransform
            (V - finiteOperatorTrace (D.rho * V) •
              (1 : FiniteOperatorAlgebra n))) =
        finiteOperatorTrace (star U * V) := by
    simp only [ambientInverseKuboMoriPairing]
    rw [D.inverseKuboMoriCLM_apply_transform hpow
      (V - finiteOperatorTrace (D.rho * V) •
        (1 : FiniteOperatorAlgebra n))]
    exact hcenteredTrace V (finiteOperatorTrace (D.rho * V))
  have hright :
      ambientInverseKuboMoriPairing D hpow U
          (InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChordImage D T) =
        ((1 - t : ℝ) : ℂ) * finiteOperatorTrace (star U * V) := by
    rw [InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.ambientPairing_logChordImage]
    rw [logChordDensity_to_endpoint_logChord]
    exact hscaledTrace (1 - t)
      (Real.log (gibbsPartitionReal (logChordPath S T t))) V
  change ((1 - t : ℝ) : ℂ) *
      ambientInverseKuboMoriPairing D hpow U
        (D.kuboMoriTransform
          (V - finiteOperatorTrace (D.rho * V) •
            (1 : FiniteOperatorAlgebra n))) =
    ambientInverseKuboMoriPairing D hpow U
      (InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChordImage D T)
  rw [hleft, hright]

/-- Before the terminal endpoint, orthogonality of a mixture tangent to the
actual path velocity is equivalent to orthogonality to the residual endpoint
log chord. -/
theorem normalizedExponential_logChord_derivative_orthogonal_iff_endpointChord
    (R S T : FaithfulDensityOperator n) (t : ℝ) (ht : t < 1)
    (hpow : Continuous (logChordDensity S T t).rpow) :
    ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
      (R.rho - (logChordDensity S T t).rho)
      ((logChordDensity S T t).kuboMoriTransform
        (logChord S T - finiteOperatorTrace
          ((logChordDensity S T t).rho * logChord S T) •
            (1 : FiniteOperatorAlgebra n))) = 0 ↔
      ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
        (R.rho - (logChordDensity S T t).rho)
        (InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge.logChordImage
          (logChordDensity S T t) T) = 0 := by
  have hscale := normalizedExponential_logChord_derivative_pairing_scale
    R S T t hpow
  have hnonzero : ((1 - t : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (Ne.symm (ne_of_lt ht)))
  constructor
  · intro hvelocity
    rw [← hscale]
    simp [hvelocity]
  · intro hchord
    have hmul : ((1 - t : ℝ) : ℂ) *
        ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
          (R.rho - (logChordDensity S T t).rho)
          ((logChordDensity S T t).kuboMoriTransform
            (logChord S T - finiteOperatorTrace
              ((logChordDensity S T t).rho * logChord S T) •
                (1 : FiniteOperatorAlgebra n))) = 0 := by
      rw [hscale, hchord]
    exact (mul_eq_zero.mp hmul).resolve_left hnonzero

/-- For every nonterminal parameter on the normalized log chord, additivity
of the finite-trace Umegaki readout is equivalent to orthogonality against the
actual normalized-exponential path velocity. -/
theorem finiteUmegakiTrace_additive_iff_pathDerivative_orthogonal_at
    (R S T : FaithfulDensityOperator n) (t : ℝ) (ht : t < 1)
    (hpow : Continuous (logChordDensity S T t).rpow) :
    (finiteUmegakiTrace R T =
      finiteUmegakiTrace R (logChordDensity S T t) +
        finiteUmegakiTrace (logChordDensity S T t) T) ↔
      ambientInverseKuboMoriPairing (logChordDensity S T t) hpow
        (R.rho - (logChordDensity S T t).rho)
        ((logChordDensity S T t).kuboMoriTransform
          (logChord S T - finiteOperatorTrace
            ((logChordDensity S T t).rho * logChord S T) •
              (1 : FiniteOperatorAlgebra n))) = 0 := by
  rw [finiteUmegakiTrace_additive_iff_ambientOrthogonal R
    (logChordDensity S T t) T hpow]
  exact (normalizedExponential_logChord_derivative_orthogonal_iff_endpointChord
    R S T t ht hpow).symm

/-- The finite-trace three-state decomposition is additive exactly when the
mixture tangent is BKM-orthogonal to the actual normalized exponential path
tangent at the log-chord base state. -/
theorem finiteUmegakiTrace_additive_iff_pathDerivative_orthogonal
    (R S T : FaithfulDensityOperator n)
    (hpow : Continuous (logChordBaseDensity S T).rpow) :
    (finiteUmegakiTrace R T =
      finiteUmegakiTrace R (logChordBaseDensity S T) +
        finiteUmegakiTrace (logChordBaseDensity S T) T) ↔
      ambientInverseKuboMoriPairing (logChordBaseDensity S T) hpow
        (R.rho - (logChordBaseDensity S T).rho)
        ((logChordBaseDensity S T).kuboMoriTransform
          (logChord S T - finiteOperatorTrace
            ((logChordBaseDensity S T).rho * logChord S T) •
              (1 : FiniteOperatorAlgebra n))) = 0 := by
  rw [finiteUmegakiTrace_additive_iff_ambientOrthogonal R
      (logChordBaseDensity S T) T hpow]
  rw [normalizedExponential_logChord_derivative_pairing_eq_logChordImage
      R S T hpow]

end InfoGeometry.Canonical.QuantumUmegakiLogChordPathBridge
