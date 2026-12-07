/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge

/-!
# Two external Maxwell sources in the finite differential carrier

The electric and magnetic fields are independent inputs to the existing
`DifferentialCarrier`. The source equations are
`div E = rho_e`, `div B = rho_m`,
`curl B - dt E = j_e`, and `curl E + dt B = -j_m`.
Both continuity equations follow from these equations and commuting time
and spatial derivatives. Quarter-turn electric/magnetic exchange preserves
the system. Conservation is a conclusion, not an additional structure field.

This owner does not identify a fermionic axial current with a magnetic source.
It also does not assert existence of a smooth spacetime derivative instance:
the inherited carrier acts on `ℝ` itself. Independent fields are necessary
here because the single-potential readout already proves `div (curl A) = 0`.
-/

namespace InfoGeometry.Canonical.ZornDualMaxwellDifferential

open InfoGeometry.Algebra
open InfoGeometry.Canonical.ZornFiniteVectorCalculus
open InfoGeometry.Canonical.ZornMaxwellSourceReadout
open InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge

local notation "Vec3" => ZornVec3 ℝ

/-- Additivity already forces the inherited time derivative to preserve zero. -/
theorem timeDerivative_zero (D : DifferentialCarrier (R := ℝ)) :
    D.timeDerivative 0 = 0 := by
  have h := D.time_add 0 0
  simp only [zero_add] at h
  linarith

/-- The former extra `timeNeg` hypothesis follows from additivity. -/
theorem timeDerivative_neg (D : DifferentialCarrier (R := ℝ)) (x : ℝ) :
    D.timeDerivative (-x) = -D.timeDerivative x := by
  have h := D.time_add x (-x)
  rw [add_neg_cancel, timeDerivative_zero] at h
  linarith

private theorem spatialDerivative_sub
    (D : DifferentialCarrier (R := ℝ)) (i : Fin 3) (x y : ℝ) :
    D.spatialDerivative i (x - y) =
      D.spatialDerivative i x - D.spatialDerivative i y := by
  rw [sub_eq_add_neg, D.spatial_add, D.spatial_neg, sub_eq_add_neg]

theorem divergence_sub (D : DifferentialCarrier (R := ℝ)) (u v : Vec3) :
    divergence D (fun i => u i - v i) = divergence D u - divergence D v := by
  simp only [divergence, Fin.sum_univ_three, spatialDerivative_sub]
  ring

theorem divergence_neg (D : DifferentialCarrier (R := ℝ)) (v : Vec3) :
    divergence D (fun i => -v i) = -divergence D v := by
  simp only [divergence, Fin.sum_univ_three, D.spatial_neg]
  ring

theorem curl_neg (D : DifferentialCarrier (R := ℝ)) (v : Vec3) :
    curl D (fun i => -v i) = fun i => -curl D v i := by
  funext i
  fin_cases i <;> simp [curl, D.spatial_neg] <;> ring

/-- Conservation from the external Gauss and Ampere equations, for arbitrary
fields; no choice of potentials is required. -/
theorem fieldSource_conservation
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (S : MaxwellSource)
    (hρ : divergence D E = S.rho)
    (hj : ∀ i, curl D B i - D.timeDerivative (E i) = S.current i) :
    D.timeDerivative S.rho + divergence D S.current = 0 := by
  have hdiv := time_divergence_commute D (timeDerivative_neg D) hcomm E
  have hcurrent : S.current = fun i => curl D B i - D.timeDerivative (E i) :=
    funext (fun i => (hj i).symm)
  rw [← hρ, hdiv, hcurrent, divergence_sub, divergence_curl]
  ring

/-- The dual-source equations, with the magnetic-current sign fixed explicitly. -/
def dualMaxwellLaws
    (D : DifferentialCarrier (R := ℝ))
    (E B : Vec3) (electric magnetic : MaxwellSource) : Prop :=
  divergence D E = electric.rho ∧
    divergence D B = magnetic.rho ∧
    (∀ i, curl D B i - D.timeDerivative (E i) = electric.current i) ∧
    (∀ i, curl D E i + D.timeDerivative (B i) = -magnetic.current i)

/-- Both source continuity equations are derived from the dual Maxwell system. -/
theorem dualSource_conservation
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (electric magnetic : MaxwellSource)
    (h : dualMaxwellLaws D E B electric magnetic) :
    (D.timeDerivative electric.rho + divergence D electric.current = 0) ∧
      (D.timeDerivative magnetic.rho + divergence D magnetic.current = 0) := by
  rcases h with ⟨he, hm, ha, hf⟩
  constructor
  · exact fieldSource_conservation D hcomm E B electric he ha
  · apply fieldSource_conservation D hcomm B (fun i => -E i) magnetic hm
    intro i
    rw [curl_neg]
    have hfi := hf i
    change -curl D E i - D.timeDerivative (B i) = magnetic.current i
    linarith

/-- The actual magnetic continuity residual must vanish. This blocks
identifying a nonconserved axial source with the unchanged dual Maxwell
source; it does not force any mass or mixing parameter itself to vanish. -/
theorem magneticSource_continuityResidual_eq_zero
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (electric magnetic : MaxwellSource) (q : ℝ)
    (h : dualMaxwellLaws D E B electric magnetic)
    (hMix : D.timeDerivative magnetic.rho + divergence D magnetic.current = q) :
    q = 0 :=
  hMix.symm.trans (dualSource_conservation D hcomm E B electric magnetic h).2

/-- Sign reversal applies to both components of an external source. -/
def negSource (S : MaxwellSource) : MaxwellSource where
  rho := -S.rho
  current := fun i => -S.current i

/-- Quarter-turn exchange: `(E,B; e,m)` becomes `(B,-E; m,-e)`.
This symmetry requires no time/spatial commutation beyond the carrier laws. -/
theorem dualMaxwellLaws_quarterTurn
    (D : DifferentialCarrier (R := ℝ))
    (E B : Vec3) (electric magnetic : MaxwellSource)
    (h : dualMaxwellLaws D E B electric magnetic) :
    dualMaxwellLaws D B (fun i => -E i) magnetic (negSource electric) := by
  rcases h with ⟨he, hm, ha, hf⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · change divergence D (fun i => -E i) = -electric.rho
    rw [divergence_neg, he]
  · intro i
    rw [curl_neg]
    have hfi := hf i
    change -curl D E i - D.timeDerivative (B i) = magnetic.current i
    linarith
  · intro i
    change curl D B i + D.timeDerivative (-E i) = -(-electric.current i)
    rw [timeDerivative_neg, neg_neg]
    have hai := ha i
    linarith

end InfoGeometry.Canonical.ZornDualMaxwellDifferential
