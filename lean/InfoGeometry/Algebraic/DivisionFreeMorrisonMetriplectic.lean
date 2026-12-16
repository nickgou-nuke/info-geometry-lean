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

/-!
# Division-free Morrison mobility and conditional metriplectic balances

The carrier is a real module `V`, and the mobility is an actual linear map
`G : Module.Dual ℝ V →ₗ[ℝ] V`. Its native bilinear pairing is `G.dualMap`,
so `G.dualMap ξ η = ξ (G η)`. The Morrison correction is a linear map from
covectors to vectors, constructed without normalizing or dividing by the
energy pairing. Its symmetry and positivity use the corresponding native
Mathlib predicates on `G.dualMap`.

The rate statements retain the reversible contributions explicitly. In
particular, energy conservation requires reversible energy compatibility;
skewness alone does not make an arbitrary entropy a Casimir. Radial terms
are explicit sources. The calculus adapters concern a supplied differentiable
curve, and assert neither existence of that curve nor a Poisson or contact
structure.
-/

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic

open Module

noncomputable section

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The division-free Morrison correction to a dual-to-vector mobility. -/
def morrisonOp (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V) : Dual ℝ V →ₗ[ℝ] V :=
  h (G h) • G - (h.comp G).smulRight (G h)

@[simp]
theorem morrisonOp_apply (G : Dual ℝ V →ₗ[ℝ] V) (h ξ : Dual ℝ V) :
    morrisonOp G h ξ = h (G h) • G ξ - h (G ξ) • G h :=
  rfl

/-- The energy covector lies in the kernel, with no positivity assumption. -/
@[simp]
theorem morrisonOp_energy_degen (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V) :
    morrisonOp G h h = 0 := by
  simp only [morrisonOp_apply, sub_self]

/-- Energy annihilates every dissipative velocity, independently of symmetry. -/
@[simp]
theorem morrisonOp_energy_annihilates
    (G : Dual ℝ V →ₗ[ℝ] V) (h ξ : Dual ℝ V) :
    h (morrisonOp G h ξ) = 0 := by
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Symmetric native mobility pairings remain symmetric under the correction. -/
theorem morrisonOp_symm (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsSymm) : (morrisonOp G h).dualMap.IsSymm := by
  constructor
  intro ξ η
  change ξ (morrisonOp G h η) = η (morrisonOp G h ξ)
  have hξη : ξ (G η) = η (G ξ) := hG.eq ξ η
  have hξh : ξ (G h) = h (G ξ) := hG.eq ξ h
  have hηh : η (G h) = h (G η) := hG.eq η h
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  rw [hξη, hξh, hηh]
  ring

/-- The dissipative quadratic form is the two-by-two Gram determinant. -/
theorem morrisonOp_quadratic (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsSymm) (ξ : Dual ℝ V) :
    ξ (morrisonOp G h ξ) = h (G h) * ξ (G ξ) - (h (G ξ)) ^ 2 := by
  have hξh : ξ (G h) = h (G ξ) := hG.eq ξ h
  simp only [morrisonOp_apply, map_sub, map_smul, smul_eq_mul]
  rw [hξh]
  ring

/-- Native Cauchy--Schwarz gives nonnegative dissipation, also at zero energy pairing. -/
theorem morrisonOp_nonneg (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef) (ξ : Dual ℝ V) :
    0 ≤ ξ (morrisonOp G h ξ) := by
  rw [morrisonOp_quadratic G h hG.isSymm ξ]
  exact sub_nonneg.mpr
    (LinearMap.BilinForm.apply_sq_le_of_symm G.dualMap
      hG.isNonneg.nonneg hG.isSymm h ξ)

/-- The corrected dual pairing is natively symmetric and positive semidefinite. -/
theorem morrisonOp_isPosSemidef (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef) : (morrisonOp G h).dualMap.IsPosSemidef where
  isSymm := morrisonOp_symm G h hG.isSymm
  isNonneg := ⟨morrisonOp_nonneg G h hG⟩

/-- A zero diagonal of a positive semidefinite pairing forces all energy cross-pairings to vanish. -/
theorem mobility_pair_eq_zero_of_energy_zero
    (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef) (hh : h (G h) = 0) (ξ : Dual ℝ V) :
    h (G ξ) = 0 := by
  have hsq : (h (G ξ)) ^ 2 ≤ 0 := by
    simpa only [LinearMap.dualMap_apply, hh, zero_mul] using
      (LinearMap.BilinForm.apply_sq_le_of_symm G.dualMap
        hG.isNonneg.nonneg hG.isSymm h ξ)
  exact eq_zero_of_pow_eq_zero (le_antisymm hsq (sq_nonneg _))

/-- There is no singular normalization at zero energy pairing: the whole correction vanishes. -/
theorem morrisonOp_eq_zero_of_energy_zero
    (G : Dual ℝ V →ₗ[ℝ] V) (h : Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef) (hh : h (G h) = 0) :
    morrisonOp G h = 0 := by
  ext ξ
  change h (G h) • G ξ - h (G ξ) • G h = 0
  rw [hh, mobility_pair_eq_zero_of_energy_zero G h hG hh ξ]
  simp

/-- A reversible velocity plus a Morrison entropy velocity. -/
def metriplecticFlow (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V)
    (reversible : V) : V :=
  reversible + morrisonOp G h s

/-- The full energy rate is precisely the supplied reversible energy rate. -/
theorem metriplecticFlow_energy_rate
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V) :
    h (metriplecticFlow G h s reversible) = h reversible := by
  simp only [metriplecticFlow, map_add, morrisonOp_energy_annihilates, add_zero]

/-- Exact entropy balance for symmetric mobility. -/
theorem metriplecticFlow_entropy_rate
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V)
    (hG : G.dualMap.IsSymm) :
    s (metriplecticFlow G h s reversible) =
      s reversible + (h (G h) * s (G s) - (h (G s)) ^ 2) := by
  rw [metriplecticFlow, map_add, morrisonOp_quadratic G h hG s]

/-- First Law under the explicit reversible-energy compatibility hypothesis. -/
theorem metriplecticFlow_first_law
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V)
    (hrev : h reversible = 0) : h (metriplecticFlow G h s reversible) = 0 := by
  rw [metriplecticFlow_energy_rate, hrev]

/-- Second Law when the reversible entropy contribution is nonnegative. -/
theorem metriplecticFlow_second_law
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V)
    (hG : G.dualMap.IsPosSemidef) (hrev : 0 ≤ s reversible) :
    0 ≤ s (metriplecticFlow G h s reversible) := by
  rw [metriplecticFlow, map_add]
  exact add_nonneg hrev (morrisonOp_nonneg G h hG s)

/-- The two balance laws, with their logically independent reversible hypotheses. -/
theorem metriplecticFlow_first_second_laws
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V)
    (hG : G.dualMap.IsPosSemidef)
    (henergy : h reversible = 0) (hentropy : 0 ≤ s reversible) :
    h (metriplecticFlow G h s reversible) = 0 ∧
      0 ≤ s (metriplecticFlow G h s reversible) :=
  ⟨metriplecticFlow_first_law G h s reversible henergy,
    metriplecticFlow_second_law G h s reversible hG hentropy⟩

/-- Skewness annihilates the reversible energy rate; no Jacobi identity is used. -/
theorem skew_reversible_energy_zero (J : Dual ℝ V →ₗ[ℝ] V)
    (hJ : ∀ ξ η : Dual ℝ V, ξ (J η) = -η (J ξ)) (h : Dual ℝ V) :
    h (J h) = 0 := by
  have heq := hJ h h
  linarith

/-- The Casimir condition, together with skewness, annihilates the reversible entropy rate. -/
theorem skew_reversible_entropy_zero_of_casimir (J : Dual ℝ V →ₗ[ℝ] V)
    (hJ : ∀ ξ η : Dual ℝ V, ξ (J η) = -η (J ξ)) (h s : Dual ℝ V)
    (hs : J s = 0) : s (J h) = 0 := by
  rw [hJ s h, hs, map_zero, neg_zero]

/-- A skew reversible mobility with an entropy Casimir supplies both reversible compatibilities. -/
theorem metriplecticFlow_laws_of_skew
    (G J : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef)
    (hJ : ∀ ξ η : Dual ℝ V, ξ (J η) = -η (J ξ)) (hs : J s = 0) :
    h (metriplecticFlow G h s (J h)) = 0 ∧
      0 ≤ s (metriplecticFlow G h s (J h)) := by
  apply metriplecticFlow_first_second_laws G h s (J h) hG
  · exact skew_reversible_energy_zero J hJ h
  · exact le_of_eq (skew_reversible_entropy_zero_of_casimir J hJ h s hs).symm

/-- A radial source added to the previous velocity; this definition asserts no contact structure. -/
def radialMetriplecticFlow (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V)
    (reversible : V) (γ : ℝ) (W : V) : V :=
  metriplecticFlow G h s reversible + γ • W

/-- Radial dilation contributes the explicit energy source `γ * h W`. -/
theorem radialMetriplecticFlow_energy_rate
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V) (γ : ℝ) (W : V) :
    h (radialMetriplecticFlow G h s reversible γ W) = h reversible + γ * h W := by
  rw [radialMetriplecticFlow, map_add, metriplecticFlow_energy_rate, map_smul,
    smul_eq_mul]

/-- Radial dilation contributes the explicit entropy source `γ * s W`. -/
theorem radialMetriplecticFlow_entropy_rate
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V) (γ : ℝ) (W : V)
    (hG : G.dualMap.IsSymm) :
    s (radialMetriplecticFlow G h s reversible γ W) =
      s reversible + (h (G h) * s (G s) - (h (G s)) ^ 2) + γ * s W := by
  rw [radialMetriplecticFlow, map_add, metriplecticFlow_entropy_rate G h s reversible hG,
    map_smul, smul_eq_mul]

/-- A nonnegative combined reversible/radial entropy source preserves the Second Law. -/
theorem radialMetriplecticFlow_second_law
    (G : Dual ℝ V →ₗ[ℝ] V) (h s : Dual ℝ V) (reversible : V) (γ : ℝ) (W : V)
    (hG : G.dualMap.IsPosSemidef) (hsource : 0 ≤ s reversible + γ * s W) :
    0 ≤ s (radialMetriplecticFlow G h s reversible γ W) := by
  rw [radialMetriplecticFlow, map_add, metriplecticFlow, map_add, map_smul, smul_eq_mul]
  have hM := morrisonOp_nonneg G h hG s
  linarith

end Algebra

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The native Fréchet chain rule transports the exact energy balance to a supplied curve. -/
theorem metriplecticFlow_hasDerivAt_energy
    (G : Dual ℝ V →ₗ[ℝ] V) (H : V → ℝ) (W : ℝ → V)
    (h : V →L[ℝ] ℝ) (s : Dual ℝ V) (reversible : V) (t : ℝ)
    (hH : HasFDerivAt H h (W t))
    (hW : HasDerivAt W (metriplecticFlow G h.toLinearMap s reversible) t) :
    HasDerivAt (H ∘ W) (h reversible) t := by
  have hchain := hH.comp_hasDerivAt t hW
  have hrate : h (metriplecticFlow G h.toLinearMap s reversible) = h reversible :=
    metriplecticFlow_energy_rate G h.toLinearMap s reversible
  simpa only [hrate] using hchain

/-- Energy has zero time derivative when the supplied curve and reversible term are compatible. -/
theorem metriplecticFlow_deriv_energy_zero
    (G : Dual ℝ V →ₗ[ℝ] V) (H : V → ℝ) (W : ℝ → V)
    (h : V →L[ℝ] ℝ) (s : Dual ℝ V) (reversible : V) (t : ℝ)
    (hH : HasFDerivAt H h (W t))
    (hW : HasDerivAt W (metriplecticFlow G h.toLinearMap s reversible) t)
    (hrev : h reversible = 0) : deriv (H ∘ W) t = 0 :=
  (metriplecticFlow_hasDerivAt_energy G H W h s reversible t hH hW).deriv.trans hrev

/-- The exact entropy rate also transports through the native Fréchet chain rule. -/
theorem metriplecticFlow_hasDerivAt_entropy
    (G : Dual ℝ V →ₗ[ℝ] V) (S : V → ℝ) (W : ℝ → V)
    (h : Dual ℝ V) (s : V →L[ℝ] ℝ) (reversible : V) (t : ℝ)
    (hG : G.dualMap.IsSymm) (hS : HasFDerivAt S s (W t))
    (hW : HasDerivAt W (metriplecticFlow G h s.toLinearMap reversible) t) :
    HasDerivAt (S ∘ W)
      (s reversible + (h (G h) * s (G s.toLinearMap) - (h (G s.toLinearMap)) ^ 2)) t := by
  have hchain := hS.comp_hasDerivAt t hW
  have hrate : s (metriplecticFlow G h s.toLinearMap reversible) =
      s reversible + (h (G h) * s (G s.toLinearMap) - (h (G s.toLinearMap)) ^ 2) :=
    metriplecticFlow_entropy_rate G h s.toLinearMap reversible hG
  simpa only [hrate] using hchain

/-- The supplied differentiable curve has nonnegative entropy derivative under the same rate hypotheses. -/
theorem metriplecticFlow_deriv_entropy_nonneg
    (G : Dual ℝ V →ₗ[ℝ] V) (S : V → ℝ) (W : ℝ → V)
    (h : Dual ℝ V) (s : V →L[ℝ] ℝ) (reversible : V) (t : ℝ)
    (hG : G.dualMap.IsPosSemidef) (hS : HasFDerivAt S s (W t))
    (hW : HasDerivAt W (metriplecticFlow G h s.toLinearMap reversible) t)
    (hrev : 0 ≤ s reversible) : 0 ≤ deriv (S ∘ W) t := by
  rw [(hS.comp_hasDerivAt t hW).deriv]
  exact metriplecticFlow_second_law G h s.toLinearMap reversible hG hrev

end Calculus

section RealPlane

/-- A concrete dual-to-vector mobility on the real plane. -/
def realPlaneMobility : Dual ℝ (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun ξ := (ξ (1, 0), ξ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem realPlaneMobility_apply (ξ : Dual ℝ (ℝ × ℝ)) :
    realPlaneMobility ξ = (ξ (1, 0), ξ (0, 1)) :=
  rfl

private theorem realPlaneCovector_apply (ξ : Dual ℝ (ℝ × ℝ)) (x y : ℝ) :
    ξ (x, y) = x * ξ (1, 0) + y * ξ (0, 1) := by
  have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hxy, map_add, map_smul, map_smul]
  rfl

/-- The concrete pairing is the usual two-coordinate Gram pairing, on actual covectors. -/
theorem realPlaneMobility_pairing (ξ η : Dual ℝ (ℝ × ℝ)) :
    ξ (realPlaneMobility η) =
      ξ (1, 0) * η (1, 0) + ξ (0, 1) * η (0, 1) := by
  rw [realPlaneMobility_apply, realPlaneCovector_apply]
  ring

theorem realPlaneMobility_isPosSemidef : realPlaneMobility.dualMap.IsPosSemidef where
  isSymm := ⟨fun ξ η => by
    change ξ (realPlaneMobility η) = η (realPlaneMobility ξ)
    rw [realPlaneMobility_pairing, realPlaneMobility_pairing]
    ring⟩
  isNonneg := ⟨fun ξ => by
    change 0 ≤ ξ (realPlaneMobility ξ)
    rw [realPlaneMobility_pairing]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩

/-- Coordinate energy and entropy covectors give a nonzero dissipative direction. -/
theorem realPlane_morrison_entropy_direction :
    morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) =
      (0, 1) := by
  simp [morrisonOp_apply, realPlaneMobility_apply]

theorem realPlane_morrison_entropy_rate :
    LinearMap.snd ℝ ℝ ℝ
      (morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)) = 1 := by
  rw [realPlane_morrison_entropy_direction]
  rfl

theorem realPlane_morrison_entropy_pos :
    0 < LinearMap.snd ℝ ℝ ℝ
      (morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)) := by
  rw [realPlane_morrison_entropy_rate]
  norm_num

theorem realPlane_morrisonOp_ne_zero :
    morrisonOp realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) ≠ 0 := by
  intro hzero
  have hpos := realPlane_morrison_entropy_pos
  rw [hzero] at hpos
  simp at hpos

/-- A complete real-plane velocity with energy rate zero and entropy rate one. -/
theorem realPlane_metriplectic_rates :
    LinearMap.fst ℝ ℝ ℝ
      (metriplecticFlow realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) 0) = 0 ∧
    LinearMap.snd ℝ ℝ ℝ
      (metriplecticFlow realPlaneMobility (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) 0) = 1 := by
  simp [metriplecticFlow]

end RealPlane

end

end InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic
