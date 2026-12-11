/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauOnsagerBKMRealForm
import InfoGeometry.Canonical.SouriauOnsagerBKMEquiv
import InfoGeometry.OperatorAlgebra.NoncommutativeRenyi
set_option autoImplicit false

/-!
# Finite Umegaki correction and the inverse Kubo--Mori transform

This owner identifies the three-state logarithmic correction for faithful
finite density operators with the trace pairing induced by the inverse
Kubo--Mori transform. The pairing is stated on the full finite operator
algebra. This file does not identify the log-chord image with a normalized
exponential path derivative or prove a global dual-flat structure.
-/

noncomputable section

namespace InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge

open SouriauOnsagerBKM
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
open InfoGeometry.OperatorAlgebra.NoncommutativeRenyi

variable {n : ℕ}

/-- Ambient inverse-Kubo--Mori pairing on the full finite operator algebra. -/
def ambientInverseKuboMoriPairing (D : FaithfulDensityOperator n)
    (hpow : Continuous D.rpow)
    (U V : FiniteOperatorAlgebra n) : ℂ :=
  finiteOperatorTrace
    (star U * D.inverseKuboMoriCLM hpow V)

/-- Logarithmic chord from the base state `D` to a second faithful density. -/
def logChord (D E : FaithfulDensityOperator n) : FiniteOperatorAlgebra n :=
  CFC.log E.rho - CFC.log D.rho

/-- The Kubo--Mori image of the logarithmic chord. This definition alone does
not assert a normalized exponential path derivative. -/
def logChordImage (D E : FaithfulDensityOperator n) :
    FiniteOperatorAlgebra n :=
  D.kuboMoriTransform (logChord D E)

/-- The ambient inverse-Kubo--Mori pairing with the logarithmic-chord image
reduces to the trace pairing against the logarithmic chord. -/
theorem ambientPairing_logChordImage
    (D E : FaithfulDensityOperator n)
    (hpow : Continuous D.rpow)
    (U : FiniteOperatorAlgebra n) :
    ambientInverseKuboMoriPairing D hpow U (logChordImage D E) =
      finiteOperatorTrace (star U * logChord D E) := by
  simp only [ambientInverseKuboMoriPairing, logChordImage]
  rw [D.inverseKuboMoriCLM_apply_transform hpow (logChord D E)]

/-- Three-state Umegaki correction in the existing finite trace convention. -/
def umegakiCrossTerm
    (R S T : FaithfulDensityOperator n) : ℂ :=
  finiteOperatorTrace
    ((R.rho - S.rho) * (CFC.log S.rho - CFC.log T.rho))

/-- The difference of two faithful density operators satisfies the two
algebraic constraints (self-adjointness and trace zero) of a mixture tangent. -/
theorem faithfulDensity_difference_selfAdjoint_traceZero
    (R S : FaithfulDensityOperator n) :
    IsSelfAdjoint (R.rho - S.rho) ∧
      finiteOperatorTrace (R.rho - S.rho) = 0 := by
  constructor
  · exact R.strictlyPositive.isSelfAdjoint.sub S.strictlyPositive.isSelfAdjoint
  · change (finiteOperatorTraceLinear n) (R.rho - S.rho) = 0
    rw [(finiteOperatorTraceLinear n).map_sub]
    change finiteOperatorTrace R.rho - finiteOperatorTrace S.rho = 0
    rw [R.trace_one, S.trace_one]
    norm_num

/-- When the first input is the mixture tangent between faithful density
operators, the ambient pairing with the log-chord image is the negative of
the three-state Umegaki correction. This identity does not assert that the
second input is tangent to the normalized density manifold. -/
theorem ambientPairing_logChordImage_eq_neg_crossTerm
    (R S T : FaithfulDensityOperator n)
    (hpow : Continuous S.rpow) :
    ambientInverseKuboMoriPairing S hpow (R.rho - S.rho)
        (logChordImage S T) =
      -umegakiCrossTerm R S T := by
  rw [ambientPairing_logChordImage S T hpow (R.rho - S.rho)]
  unfold logChord umegakiCrossTerm
  have hU : star (R.rho - S.rho) = R.rho - S.rho :=
    (R.strictlyPositive.isSelfAdjoint.sub
      S.strictlyPositive.isSelfAdjoint).star_eq
  rw [hU]
  have hleft :
      finiteOperatorTrace
          ((R.rho - S.rho) * (CFC.log T.rho - CFC.log S.rho)) =
        finiteOperatorTrace ((R.rho - S.rho) * CFC.log T.rho) -
          finiteOperatorTrace ((R.rho - S.rho) * CFC.log S.rho) := by
    rw [mul_sub]
    change (finiteOperatorTraceLinear n)
        ((R.rho - S.rho) * CFC.log T.rho -
          (R.rho - S.rho) * CFC.log S.rho) = _
    rw [(finiteOperatorTraceLinear n).map_sub]
    simp only [finiteOperatorTraceLinear_apply]
  have hright :
      finiteOperatorTrace
          ((R.rho - S.rho) * (CFC.log S.rho - CFC.log T.rho)) =
        finiteOperatorTrace ((R.rho - S.rho) * CFC.log S.rho) -
          finiteOperatorTrace ((R.rho - S.rho) * CFC.log T.rho) := by
    rw [mul_sub]
    change (finiteOperatorTraceLinear n)
        ((R.rho - S.rho) * CFC.log S.rho -
          (R.rho - S.rho) * CFC.log T.rho) = _
    rw [(finiteOperatorTraceLinear n).map_sub]
    simp only [finiteOperatorTraceLinear_apply]
  rw [hleft, hright]
  ring

/-- Finite trace readout of the existing ordered Umegaki kernel. -/
def finiteUmegakiTrace (R S : FaithfulDensityOperator n) : ℂ :=
  finiteOperatorTrace (umegakiKernel R.rho S.rho)

/-- The existing ordered three-state kernel identity after the finite trace. -/
theorem finiteUmegakiTrace_three_state
    (R S T : FaithfulDensityOperator n) :
    finiteUmegakiTrace R T =
      finiteUmegakiTrace R S + finiteUmegakiTrace S T +
        umegakiCrossTerm R S T := by
  unfold finiteUmegakiTrace umegakiCrossTerm
  rw [umegakiKernel_three_state]
  change finiteOperatorTraceLinear n
      (umegakiKernel R.rho S.rho + umegakiKernel S.rho T.rho +
        (R.rho - S.rho) * (CFC.log S.rho - CFC.log T.rho)) = _
  rw [map_add, map_add]
  rfl

/-- Additivity of the finite trace Umegaki readout is equivalent to vanishing
of the ambient inverse-Kubo--Mori pairing against the transformed log chord.
The pairing remains ambient; this does not assert an exponential-path tangent
identification. -/
theorem finiteUmegakiTrace_additive_iff_ambientOrthogonal
    (R S T : FaithfulDensityOperator n)
    (hpow : Continuous S.rpow) :
    (finiteUmegakiTrace R T =
      finiteUmegakiTrace R S + finiteUmegakiTrace S T) ↔
      ambientInverseKuboMoriPairing S hpow (R.rho - S.rho)
        (logChordImage S T) = 0 := by
  have hbridge := ambientPairing_logChordImage_eq_neg_crossTerm R S T hpow
  rw [finiteUmegakiTrace_three_state]
  constructor
  · intro hadd
    have hcross : umegakiCrossTerm R S T = 0 := by
      linear_combination hadd
    rw [hbridge, hcross]
    simp
  · intro horth
    have hcross : umegakiCrossTerm R S T = 0 := by
      rw [hbridge] at horth
      exact neg_eq_zero.mp horth
    rw [hcross, add_zero]

end InfoGeometry.Canonical.NoncommutativeUmegakiBKMChordBridge
