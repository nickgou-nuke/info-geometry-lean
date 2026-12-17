/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Division-free Morrison mobility and metriplectic rates

For a real module `V`, a mobility is an actual linear map
`G : Module.Dual ℝ V →ₗ[ℝ] V`. Its native dual map is the bilinear pairing
`G.dualMap ξ ζ = ξ (G ζ)` on covectors. The construction

`morrisonOp G h ξ = h (G h) • G ξ - h (G ξ) • G h`

annihilates the energy covector without division or nondegeneracy assumptions.
Symmetry and positive semidefiniteness of `G.dualMap` give the corresponding
properties of the new mobility by Mathlib's bilinear Cauchy–Schwarz theorem.

The flow declarations describe vectors and their observable rates. The calculus
adapters use an independently supplied differentiable curve and differential;
they do not assert existence of an ODE solution or a geometric realization.

This source reconstructs the documented mathematical contracts of the missing
development. Its verification belongs to this new source revision.
-/

noncomputable section

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic

section AlgebraicMobility

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Morrison's energy-degenerate mobility, with no inverse energy factor. -/
def morrisonOp (G : Module.Dual ℝ V →ₗ[ℝ] V) (h : Module.Dual ℝ V) :
    Module.Dual ℝ V →ₗ[ℝ] V :=
  h (G h) • G - (G.dualMap h).smulRight (G h)

@[simp]
theorem morrisonOp_apply (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h ξ : Module.Dual ℝ V) :
    morrisonOp G h ξ = h (G h) • G ξ - h (G ξ) • G h :=
  rfl

/-- The energy covector lies in the kernel of the constructed mobility. -/
theorem morrisonOp_energy_degen (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h : Module.Dual ℝ V) : morrisonOp G h h = 0 := by
  simp only [morrisonOp_apply, sub_self]

/-- Every dissipative direction is annihilated by the energy covector. -/
theorem morrisonOp_energy_annihilates (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h ξ : Module.Dual ℝ V) : h (morrisonOp G h ξ) = 0 := by
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Symmetry of the original covector pairing passes to Morrison mobility. -/
theorem morrisonOp_symm (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h : Module.Dual ℝ V) (hG : G.dualMap.IsSymm) :
    (morrisonOp G h).dualMap.IsSymm := by
  refine ⟨fun ξ ζ => ?_⟩
  change ξ (morrisonOp G h ζ) = ζ (morrisonOp G h ξ)
  have hξζ : ξ (G ζ) = ζ (G ξ) := hG.eq ξ ζ
  have hξh : ξ (G h) = h (G ξ) := hG.eq ξ h
  have hζh : ζ (G h) = h (G ζ) := hG.eq ζ h
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  rw [hξζ, hξh, hζh]
  ring

/-- The diagonal pairing is the Gram determinant of the energy and force. -/
theorem morrisonOp_quadratic (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h ξ : Module.Dual ℝ V) (hG : G.dualMap.IsSymm) :
    ξ (morrisonOp G h ξ) = h (G h) * ξ (G ξ) - (h (G ξ)) ^ 2 := by
  have hξh : ξ (G h) = h (G ξ) := hG.eq ξ h
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  rw [hξh]
  ring

/-- Cauchy–Schwarz makes the constructed dissipation nonnegative. -/
theorem morrisonOp_nonneg (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h ξ : Module.Dual ℝ V) (hG : G.dualMap.IsPosSemidef) :
    0 ≤ ξ (morrisonOp G h ξ) := by
  rw [morrisonOp_quadratic G h ξ hG.isSymm]
  exact sub_nonneg.mpr
    (LinearMap.BilinForm.apply_sq_le_of_symm G.dualMap
      hG.isNonneg.nonneg hG.isSymm h ξ)

/-- Morrison mobility retains native positive semidefiniteness. -/
theorem morrisonOp_isPosSemidef (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h : Module.Dual ℝ V) (hG : G.dualMap.IsPosSemidef) :
    (morrisonOp G h).dualMap.IsPosSemidef where
  isSymm := morrisonOp_symm G h hG.isSymm
  isNonneg := ⟨fun ξ => morrisonOp_nonneg G h ξ hG⟩

/-- A zero energy diagonal in a positive semidefinite form kills its row. -/
theorem mobility_pair_eq_zero_of_energy_zero (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h ξ : Module.Dual ℝ V) (hG : G.dualMap.IsPosSemidef)
    (hh : h (G h) = 0) : h (G ξ) = 0 := by
  have hbound := LinearMap.BilinForm.apply_sq_le_of_symm G.dualMap
    hG.isNonneg.nonneg hG.isSymm h ξ
  have hsquare : (h (G ξ)) ^ 2 = 0 := by
    apply le_antisymm
    · simpa only [LinearMap.dualMap_apply, hh, zero_mul] using hbound
    · exact sq_nonneg _
  exact eq_zero_of_pow_eq_zero hsquare

/-- No division is needed at zero energy mobility: the whole operator vanishes. -/
theorem morrisonOp_eq_zero_of_energy_zero (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h : Module.Dual ℝ V) (hG : G.dualMap.IsPosSemidef)
    (hh : h (G h) = 0) : morrisonOp G h = 0 := by
  ext ξ
  simp only [morrisonOp_apply, hh,
    mobility_pair_eq_zero_of_energy_zero G h ξ hG hh,
    zero_smul, sub_self, LinearMap.zero_apply]

/-- A supplied reversible vector plus the constructed dissipative direction. -/
def metriplecticFlow (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V) : V :=
  vRev + morrisonOp G h s

/-- The dissipative summand contributes exactly zero energy rate. -/
theorem metriplecticFlow_energy_rate (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V) :
    h (metriplecticFlow G h s vRev) = h vRev := by
  simp only [metriplecticFlow, map_add,
    morrisonOp_energy_annihilates, add_zero]

/-- Entropy production is the reversible contribution plus the Gram determinant. -/
theorem metriplecticFlow_entropy_rate (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V) (hG : G.dualMap.IsSymm) :
    s (metriplecticFlow G h s vRev) =
      s vRev + (h (G h) * s (G s) - (h (G s)) ^ 2) := by
  simp only [metriplecticFlow, map_add, morrisonOp_quadratic G h s hG]

/-- Energy conservation requires energy compatibility of the reversible part. -/
theorem metriplecticFlow_first_law (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V) (hRev : h vRev = 0) :
    h (metriplecticFlow G h s vRev) = 0 := by
  rw [metriplecticFlow_energy_rate, hRev]

/-- The entropy rate is nonnegative when its reversible contribution is nonnegative. -/
theorem metriplecticFlow_second_law (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V)
    (hG : G.dualMap.IsPosSemidef) (hRev : 0 ≤ s vRev) :
    0 ≤ s (metriplecticFlow G h s vRev) := by
  change 0 ≤ s (vRev + morrisonOp G h s)
  rw [map_add]
  exact add_nonneg hRev (morrisonOp_nonneg G h s hG)

/-- The two rate laws with their separate reversible hypotheses. -/
theorem metriplecticFlow_first_second_laws (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev : V) (hG : G.dualMap.IsPosSemidef)
    (hEnergy : h vRev = 0) (hEntropy : 0 ≤ s vRev) :
    h (metriplecticFlow G h s vRev) = 0 ∧
      0 ≤ s (metriplecticFlow G h s vRev) :=
  ⟨metriplecticFlow_first_law G h s vRev hEnergy,
    metriplecticFlow_second_law G h s vRev hG hEntropy⟩

/-- A skew covector pairing supplies the reversible energy condition. -/
theorem skew_reversible_energy_zero (J : Module.Dual ℝ V →ₗ[ℝ] V)
    (h : Module.Dual ℝ V)
    (hJ : ∀ ξ ζ : Module.Dual ℝ V, ξ (J ζ) = -ζ (J ξ)) :
    h (J h) = 0 := by
  have hself := hJ h h
  linarith

/-- A Casimir entropy force supplies zero reversible entropy rate. -/
theorem skew_reversible_entropy_zero_of_casimir
    (J : Module.Dual ℝ V →ₗ[ℝ] V) (h s : Module.Dual ℝ V)
    (hJ : ∀ ξ ζ : Module.Dual ℝ V, ξ (J ζ) = -ζ (J ξ))
    (hs : J s = 0) : s (J h) = 0 := by
  rw [hJ s h, hs, map_zero, neg_zero]

/-- Skewness gives the first law; entropy compatibility remains explicit. -/
theorem metriplecticFlow_laws_of_skew
    (G J : Module.Dual ℝ V →ₗ[ℝ] V) (h s : Module.Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef)
    (hJ : ∀ ξ ζ : Module.Dual ℝ V, ξ (J ζ) = -ζ (J ξ))
    (hEntropy : 0 ≤ s (J h)) :
    h (metriplecticFlow G h s (J h)) = 0 ∧
      0 ≤ s (metriplecticFlow G h s (J h)) :=
  metriplecticFlow_first_second_laws G h s (J h) hG
    (skew_reversible_energy_zero J h hJ) hEntropy

/-- Radial dilation is added to the supplied reversible/source vector. -/
def radialMetriplecticFlow (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev W : V) (γ : ℝ) : V :=
  metriplecticFlow G h s (vRev + γ • W)

/-- The radial energy source is exactly `γ * h W`. -/
theorem radialMetriplecticFlow_energy_rate (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev W : V) (γ : ℝ) :
    h (radialMetriplecticFlow G h s vRev W γ) = h vRev + γ * h W := by
  simp only [radialMetriplecticFlow, metriplecticFlow_energy_rate,
    map_add, map_smul, smul_eq_mul]

/-- The radial entropy source and Gram determinant are separately visible. -/
theorem radialMetriplecticFlow_entropy_rate (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev W : V) (γ : ℝ) (hG : G.dualMap.IsSymm) :
    s (radialMetriplecticFlow G h s vRev W γ) =
      s vRev + γ * s W + (h (G h) * s (G s) - (h (G s)) ^ 2) := by
  simp only [radialMetriplecticFlow, metriplecticFlow_entropy_rate G h s _ hG,
    map_add, map_smul, smul_eq_mul]

/-- A nonnegative combined reversible/radial source preserves the entropy sign. -/
theorem radialMetriplecticFlow_second_law (G : Module.Dual ℝ V →ₗ[ℝ] V)
    (h s : Module.Dual ℝ V) (vRev W : V) (γ : ℝ)
    (hG : G.dualMap.IsPosSemidef) (hSource : 0 ≤ s vRev + γ * s W) :
    0 ≤ s (radialMetriplecticFlow G h s vRev W γ) := by
  apply metriplecticFlow_second_law G h s (vRev + γ • W) hG
  simpa only [map_add, map_smul, smul_eq_mul] using hSource

end AlgebraicMobility

section RealPlane

/-- The coordinate mobility on the real plane, acting on actual covectors. -/
def realPlaneMobility : Module.Dual ℝ (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (Module.Dual.eval ℝ (ℝ × ℝ) (1, 0)).prod
    (Module.Dual.eval ℝ (ℝ × ℝ) (0, 1))

@[simp]
theorem realPlaneMobility_apply (ξ : Module.Dual ℝ (ℝ × ℝ)) :
    realPlaneMobility ξ = (ξ (1, 0), ξ (0, 1)) :=
  rfl

private theorem realPlaneCovector_apply (ξ : Module.Dual ℝ (ℝ × ℝ))
    (v : ℝ × ℝ) : ξ v = v.1 * ξ (1, 0) + v.2 * ξ (0, 1) := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by
    ext <;> simp
  calc
    ξ v = ξ (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg ξ hv
    _ = v.1 * ξ (1, 0) + v.2 * ξ (0, 1) := by
      simp only [map_add, map_smul, smul_eq_mul]

/-- The native pairing becomes the ordinary coordinate dot product. -/
theorem realPlaneMobility_pairing (ξ ζ : Module.Dual ℝ (ℝ × ℝ)) :
    realPlaneMobility.dualMap ξ ζ =
      ξ (1, 0) * ζ (1, 0) + ξ (0, 1) * ζ (0, 1) := by
  change ξ (realPlaneMobility ζ) = _
  rw [realPlaneCovector_apply]
  simp only [realPlaneMobility_apply]
  ring

theorem realPlaneMobility_isPosSemidef : realPlaneMobility.dualMap.IsPosSemidef where
  isSymm := ⟨fun ξ ζ => by
    change realPlaneMobility.dualMap ξ ζ = realPlaneMobility.dualMap ζ ξ
    rw [realPlaneMobility_pairing, realPlaneMobility_pairing]
    ring⟩
  isNonneg := ⟨fun ξ => by
    rw [realPlaneMobility_pairing]
    exact add_nonneg (mul_self_nonneg (ξ (1, 0))) (mul_self_nonneg (ξ (0, 1)))⟩

/-- At energy `fst` and entropy `snd`, dissipation points along `(0,1)`. -/
theorem realPlane_morrison_entropy_direction :
    morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ)
      (LinearMap.snd ℝ ℝ ℝ) = (0, 1) := by
  simp [morrisonOp_apply, realPlaneMobility_apply]

theorem realPlane_morrison_entropy_rate :
    (LinearMap.snd ℝ ℝ ℝ)
      (morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ)
        (LinearMap.snd ℝ ℝ ℝ)) = 1 := by
  rw [realPlane_morrison_entropy_direction]
  rfl

theorem realPlane_morrison_entropy_pos :
    0 < (LinearMap.snd ℝ ℝ ℝ)
      (morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ)
        (LinearMap.snd ℝ ℝ ℝ)) := by
  rw [realPlane_morrison_entropy_rate]
  norm_num

/-- The positive example rules out universal collapse of the construction. -/
theorem realPlane_morrisonOp_ne_zero :
    morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) ≠ 0 := by
  intro hzero
  have hrate := realPlane_morrison_entropy_rate
  simp [hzero] at hrate

/-- The two observable rates for an arbitrary real-plane source `(a,b)`. -/
theorem realPlane_metriplectic_rates (a b : ℝ) :
    (LinearMap.fst ℝ ℝ ℝ)
        (metriplecticFlow realPlaneMobility (LinearMap.fst ℝ ℝ ℝ)
          (LinearMap.snd ℝ ℝ ℝ) (a, b)) = a ∧
      (LinearMap.snd ℝ ℝ ℝ)
        (metriplecticFlow realPlaneMobility (LinearMap.fst ℝ ℝ ℝ)
          (LinearMap.snd ℝ ℝ ℝ) (a, b)) = b + 1 := by
  simp [metriplecticFlow]

end RealPlane

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Chain-rule transport of the exact energy rate along a supplied curve. -/
theorem metriplecticFlow_hasDerivAt_energy
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h s : V →L[ℝ] ℝ) (vRev : V)
    (H : V → ℝ) (W : ℝ → V) (t : ℝ)
    (hH : HasFDerivAt H h (W t))
    (hW : HasDerivAt W
      (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) t) :
    HasDerivAt (H ∘ W) (h vRev) t := by
  have hrate : h (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) = h vRev :=
    metriplecticFlow_energy_rate G h.toLinearMap s.toLinearMap vRev
  exact (hH.comp_hasDerivAt t hW).congr_deriv hrate

/-- The exact entropy rate transports through the Fréchet chain rule along a
curve whose derivative is the specified metriplectic flow. -/
theorem metriplecticFlow_hasDerivAt_entropy
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h s : V →L[ℝ] ℝ) (vRev : V)
    (S : V → ℝ) (W : ℝ → V) (t : ℝ)
    (hG : G.dualMap.IsSymm)
    (hS : HasFDerivAt S s (W t))
    (hW : HasDerivAt W
      (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) t) :
    HasDerivAt (S ∘ W)
      (s vRev + (h (G h) * s (G s.toLinearMap) -
        (h (G s.toLinearMap)) ^ 2)) t := by
  have hchain := hS.comp_hasDerivAt t hW
  have hrate : s (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) =
      s vRev + (h (G h) * s (G s.toLinearMap) -
        (h (G s.toLinearMap)) ^ 2) :=
    metriplecticFlow_entropy_rate G h.toLinearMap s.toLinearMap vRev hG
  simpa only [hrate] using hchain

/-- A supplied curve has zero energy derivative under reversible compatibility. -/
theorem metriplecticFlow_deriv_energy_zero
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h s : V →L[ℝ] ℝ) (vRev : V)
    (H : V → ℝ) (W : ℝ → V) (t : ℝ)
    (hH : HasFDerivAt H h (W t))
    (hW : HasDerivAt W
      (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) t)
    (hRev : h vRev = 0) : deriv (H ∘ W) t = 0 := by
  rw [(metriplecticFlow_hasDerivAt_energy G h s vRev H W t hH hW).deriv, hRev]

/-- The entropy derivative has the proved sign along a supplied curve. -/
theorem metriplecticFlow_deriv_entropy_nonneg
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h s : V →L[ℝ] ℝ) (vRev : V)
    (S : V → ℝ) (W : ℝ → V) (t : ℝ)
    (hS : HasFDerivAt S s (W t))
    (hW : HasDerivAt W
      (metriplecticFlow G h.toLinearMap s.toLinearMap vRev) t)
    (hG : G.dualMap.IsPosSemidef) (hRev : 0 ≤ s vRev) :
    0 ≤ deriv (S ∘ W) t := by
  rw [(hS.comp_hasDerivAt t hW).deriv]
  exact metriplecticFlow_second_law G h.toLinearMap s.toLinearMap vRev hG hRev

end Calculus

end InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic
