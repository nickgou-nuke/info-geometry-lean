/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
import InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
import InfoGeometry.Recovered.MajoranaKMSState

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
open InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
open InfoGeometry.MajoranaKMSState

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ArchetypeCausalPoset

/-- Breathing causal cone operator: radial dilatation of the spherical causal
    cone via the loxodromic flow with boost parameter κ = 2π and twist ω = 0.
    At s = 0 it is the identity. Its fixed-vector subspace is proved below to
    equal the range of P₀. -/
def breathingCausalCone (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := loxodromicFlow s (2 * Real.pi : ℝ) 0

/-- The breathing family starts at the identity. -/
theorem breathingCone_zero : breathingCausalCone 0 = 1 := by
  exact loxodromicFlow_zero _ _

/-- The breathing family is a one-parameter matrix group. -/
theorem breathingCone_add (s₁ s₂ : ℝ) :
    breathingCausalCone (s₁ + s₂) = breathingCausalCone s₁ * breathingCausalCone s₂ := by
  exact loxodromicFlow_add s₁ s₂ (2 * Real.pi) 0

/-- The derivative of the breathing family at the identity is `2π K₃`,
    stated entrywise in the concrete matrix carrier. -/
theorem breathingCone_derivative_at_zero (i j : Fin 4) :
    HasDerivAt (fun s : ℝ => breathingCausalCone s i j)
      ((2 * Real.pi : ℝ) * K3 i j) 0 := by
  have h := loxodromicFlow_hasDerivAt (2 * Real.pi) 0 0 i j
  simpa [breathingCausalCone, loxodromicGen, loxodromicFlow_zero] using h

/-- The range of the transverse projector is the kernel of the boost generator.
    The separate theorem `breathingCone_fixed_iff_screen` identifies this with
    the fixed vectors of the full breathing family. -/
theorem breathingCone_centralizer_screen_eq_ker {v : Fin 4 → ℝ} :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ K3.mulVec v = 0 :=
  horizon_screen_range_iff_boost_kernel v

/-- Every vector in the transverse projector range is fixed by the breathing
    flow.  This is the forward fixed-screen statement for the concrete
    four-vector representation. -/
theorem breathingCone_screen_fixed {v : Fin 4 → ℝ}
    (hv : v ∈ LinearMap.range (Matrix.toLin' P0)) (s : ℝ) :
    (breathingCausalCone s).mulVec v = v := by
  rw [breathingCone_centralizer_screen_eq_ker] at hv
  have hK : K3.mulVec v = 0 := hv
  have hproj := projectors_idempotent
  have horth := projectors_orthogonal
  have hsum := projectors_sum_one
  have hk := boost_algebra.1
  have hp1 : P1.mulVec v = 0 := by
    have h := congrArg (fun w : Fin 4 → ℝ => P1.mulVec w) hK
    rw [Matrix.mulVec_mulVec] at h
    have hmat : P1 * K3 = P1 := by
      rw [hk, mul_sub, hproj.1, horth.1, sub_zero]
    rw [hmat] at h
    simpa using h
  have hp2 : P2.mulVec v = 0 := by
    have h := congrArg (fun w : Fin 4 → ℝ => P2.mulVec w) hK
    rw [Matrix.mulVec_mulVec] at h
    have hmat : P2 * K3 = -P2 := by
      rw [hk, mul_sub, hproj.2.1, horth.2.1, zero_sub]
    rw [hmat] at h
    rw [Matrix.mulVec_zero] at h
    have h' : -(P2.mulVec v) = 0 := by
      simpa only [Matrix.neg_mulVec] using h
    exact neg_eq_zero.mp h'
  have hp0 : P0.mulVec v = v := by
    have hvdecomp := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.mulVec v) hsum
    simp only [Matrix.add_mulVec, Matrix.one_mulVec] at hvdecomp
    rw [hp1, hp2, zero_add, add_zero] at hvdecomp
    exact hvdecomp
  rw [breathingCausalCone, loxodromicFlow]
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, hp1, hp2, hp0]

/-- The pointwise fixed vectors of the breathing family are exactly the
    transverse screen. The reverse implication uses the family values at
    `s = 1` and `s = -1` to isolate the two boost eigenspaces, then applies the
    existing screen/kernel theorem. -/
theorem breathingCone_fixed_iff_screen {v : Fin 4 → ℝ} :
    (∀ s : ℝ, (breathingCausalCone s).mulVec v = v) ↔
      v ∈ LinearMap.range (Matrix.toLin' P0) := by
  constructor
  · intro hfix
    rw [breathingCone_centralizer_screen_eq_ker]
    -- Subtract the fixed-vector equations at `s = 1` and `s = -1` to isolate
    -- the boost generator component.
    have hplus := hfix 1
    have hminus := hfix (-1)
    have hmul :
        (breathingCausalCone 1 - breathingCausalCone (-1)).mulVec v = 0 := by
      simp [Matrix.sub_mulVec, hplus, hminus]
    have hdiff : breathingCausalCone 1 - breathingCausalCone (-1) =
        (Real.exp (2 * Real.pi) - Real.exp (-(2 * Real.pi))) • K3 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [breathingCausalCone, loxodromicFlow, P1, P2, P0, J3, K3] <;> ring
    rw [hdiff, Matrix.smul_mulVec] at hmul
    have hne : Real.exp (2 * Real.pi) - Real.exp (-(2 * Real.pi)) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have harg := Real.exp_injective he
      nlinarith [Real.pi_pos]
    have hscale : (Real.exp (2 * Real.pi) - Real.exp (-(2 * Real.pi))) •
        (K3.mulVec v) = 0 := hmul
    exact (smul_eq_zero.mp hscale).resolve_left hne
  · intro hv s
    exact breathingCone_screen_fixed hv s

/-- In the specified finite matrix bases, conjugation carries the finite
    projector onto P₀. This is a projector identity, with no claim here that it
    identifies a state-space entropy leaf or a modular conjugation. -/
theorem breathingCone_majorana_carries_to_screen :
    majoranaToHorizonBasis * finiteProjector * horizonToMajoranaBasis = P0 :=
  finiteProjector_conjugates_to_horizonP0

/-- The two specified finite projectors have equal normalized matrix trace.
    This trace equality alone is not an entropy or equientropic-leaf theorem. -/
theorem breathingCone_equientropical_trace :
    Matrix.trace finiteProjector / 4 = Matrix.trace P0 / 4 :=
  normalizedTrace_finiteProjector_eq_horizonP0

end InfoGeometry.Canonical.ArchetypeCausalPoset
