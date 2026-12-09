/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import InfoGeometry.OperatorAlgebra.PeirceSpine.Tetraktys
set_option autoImplicit false

namespace DetectorGeometry.QuantumProjectorField

section FieldProjectorSector

def singlesSector (ε k : ℝ) : ℝ := ε * (1 - k * ε)

def coincidenceSector (ε k : ℝ) : ℝ := k * ε ^ 2

theorem field_sector_conservation (ε k : ℝ) :
    singlesSector ε k + 2 * coincidenceSector ε k = ε * (1 + k * ε) := by
  simp [singlesSector, coincidenceSector]
  ring

end FieldProjectorSector

section SqrtCoordinateInversion

noncomputable def sqrtCoincidenceCoordinate (N : ℝ) : ℝ := Real.sqrt N

theorem square_root_inversion_parabola (N₀ ε k : ℝ) (hN₀ : 0 ≤ N₀)
    (hk : 0 ≤ k) :
    sqrtCoincidenceCoordinate (N₀ * k * ε ^ 2) ^ 2 = N₀ * k * ε ^ 2 := by
  simp only [sqrtCoincidenceCoordinate]
  apply Real.sq_sqrt
  exact mul_nonneg (mul_nonneg hN₀ hk) (sq_nonneg ε)

end SqrtCoordinateInversion

section RankOneSVDStructure

def rankOneElement (spaceFactor energyFactor : ℝ) : ℝ :=
  spaceFactor * energyFactor

theorem rank_one_factorization_identity (a b c d : ℝ) :
    rankOneElement a c * rankOneElement b d =
      rankOneElement b c * rankOneElement a d := by
  simp [rankOneElement]
  ring

def rankOneMatrix (u v : ℝ → ℝ) (i j : ℝ) : ℝ := u i * v j

theorem rank_one_matrix_minor (u v : ℝ → ℝ) (i₁ i₂ j₁ j₂ : ℝ) :
    rankOneMatrix u v i₁ j₁ * rankOneMatrix u v i₂ j₂ -
      rankOneMatrix u v i₁ j₂ * rankOneMatrix u v i₂ j₁ = 0 := by
  simp only [rankOneMatrix]
  ring

end RankOneSVDStructure

section FluxCorrelatorInvariance

noncomputable def fluxCorrelator (a V : ℝ) : ℝ := a * Real.sqrt V

theorem flux_correlator_invariant (s a V : ℝ) (hs : 0 < s) :
    fluxCorrelator ((Real.sqrt s)⁻¹ * a) (s * V) =
      fluxCorrelator a V := by
  simp only [fluxCorrelator]
  rw [Real.sqrt_mul (le_of_lt hs)]
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  calc
    (Real.sqrt s)⁻¹ * a * (Real.sqrt s * Real.sqrt V) =
        ((Real.sqrt s)⁻¹ * Real.sqrt s) * (a * Real.sqrt V) := by ring
    _ = a * Real.sqrt V := by rw [inv_mul_cancel₀ hsqrt]; ring

end FluxCorrelatorInvariance

open InfoGeometry.OperatorAlgebra.PeirceSpine

variable {B : Type*} [Ring B]

theorem evenGrade_idempotent {P : B} (hP : P * P = P) (X : B) :
    evenGrade P (evenGrade P X) = evenGrade P X := by
  peirce_nf hP

theorem genPhi_sq_eq_genV {P : B} (hP : P * P = P) (A C : B) :
    genPhi P A C * genPhi P A C = genV P A C := by
  peirce_nf hP

theorem peirce11_absorbed_by_P {P : B} (hP : P * P = P) (A C : B) :
    P * (conePlus P A * coneMinus P C) * P =
      conePlus P A * coneMinus P C := by
  peirce_nf hP

end DetectorGeometry.QuantumProjectorField
