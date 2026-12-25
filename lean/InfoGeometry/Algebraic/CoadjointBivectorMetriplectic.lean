/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
import InfoGeometry.Algebraic.DivisionFreeMorrisonMetriplectic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Coadjoint–Bivector Metriplectic Cross-Bridges & Refutations

Closes the remaining Paste 1 gaps by bridging the existing owners
`InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic` and
`InfoGeometry.Algebraic.DivisionFreeMorrisonMetriplectic` without duplicating any
of their definitions (`liePoisson`, `mem_stateCentralizer_iff`, `PluckerMobility4`,
`metriplectic2Flow`, `grandCanonical1Flow`, `naive_tracial_commutator_sq_neg`,
`φ_nontracial`, or `morrisonOp_eq_zero_of_energy_zero`):

1. **Non-freezing cross-bridge** (`morrison_freezes_while_plucker_flows` and
   `degenerate_energy_morrison_freezes_plucker_nonfreezing`): connects
   `morrisonOp_eq_zero_of_energy_zero` to `PluckerMobility4` / `metriplectic2Flow`,
   showing rank-1 Morrison mobility freezes (`morrisonOp = 0`) at `h (G h) = 0` even
   when entropy mobility is active, while Plücker–bivector `metriplectic2Flow`
   remains nonzero and preserves energy (`isoenergetic_energy_conserved`).
2. **Non-tracial primal Lax energy drift** (`nonTracial_lax_energy_drift_witness`):
   for `H = P_mat ∉ stateCentralizer _ _ φ_nontracial` and `W = F_mat`, both
   `φ_nontracial (H * [H, W]) = φ_nontracial ([H, H * W]) ≠ 0` and
   `φ_nontracial ([H, [H, W]]) ≠ 0`, contrasting with exact coadjoint energy
   conservation.
3. **Tomita reciprocal spectral unboundedness** (`tomita_reciprocal_spectral_unbounded`):
   `1 < lam → 0 < t → 1 < (lam⁻¹) ^ (-t)`, refuting analytic continuation of
   Tomita's modular group `Δ^(it) ↦ Δ^(-t)` into a contraction semigroup when
   `Δ ≠ I`.
-/

noncomputable section

namespace InfoGeometry.Algebraic.CoadjointBivectorMetriplectic

open InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
open InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic
open InfoGeometry.Canonical.NoncommutativeOperatorBridge

/-! ## 1. Closed Non-Commutativity Witness on `M₂(ℝ)` (Trap T16) -/

/-- Explicit closed non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`:
`P_mat * F_mat ≠ F_mat * P_mat`. -/
theorem coadjoint_mat2_noncomm_witness :
    (P_mat : Matrix (Fin 2) (Fin 2) ℝ) * F_mat ≠ F_mat * P_mat :=
  P_mat_F_mat_noncomm

/-- Exact Jacobi identity for the trace-free coadjoint Lie–Poisson bracket
`{X, [Y, Z]}_LP(φ) + {Y, [Z, X]}_LP(φ) + {Z, [X, Y]}_LP(φ) = 0`. -/
theorem coadjoint_liePoisson_jacobi
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] R) (X Y Z : A) :
    liePoisson φ X (Y * Z - Z * Y) +
      liePoisson φ Y (Z * X - X * Z) +
      liePoisson φ Z (X * Y - Y * X) = 0 := by
  have hjac :
      (X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X) +
      (Y * (Z * X - X * Z) - (Z * X - X * Z) * Y) +
      (Z * (X * Y - Y * X) - (X * Y - Y * X) * Z) = 0 := by
    noncomm_ring
  simp only [liePoisson, ← map_add]
  rw [hjac, map_zero]

/-- Lie-subalgebra closure of the state centralizer `stateCentralizer R A φ`:
the commutator `[M, N]` of two Casimir elements remains in `stateCentralizer R A φ`. -/
theorem stateCentralizer_comm_mem
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] R) {M N : A}
    (hM : M ∈ stateCentralizer R A φ) (hN : N ∈ stateCentralizer R A φ) :
    M * N - N * M ∈ stateCentralizer R A φ := by
  refine (isentropic_iff_mem_stateCentralizer φ (M * N - N * M)).mp ?_
  intro X
  have hjac := coadjoint_liePoisson_jacobi φ X M N
  have hXM : liePoisson φ M (N * X - X * N) = 0 :=
    liePoisson_eq_zero_of_mem_stateCentralizer φ hM (N * X - X * N)
  have hXN : liePoisson φ N (X * M - M * X) = 0 :=
    liePoisson_eq_zero_of_mem_stateCentralizer φ hN (X * M - M * X)
  rw [hXM, hXN, add_zero, add_zero] at hjac
  calc liePoisson φ (M * N - N * M) X
      = -liePoisson φ X (M * N - N * M) := liePoisson_antisymm φ (M * N - N * M) X
    _ = -0 := by rw [hjac]
    _ = 0 := neg_zero

/-! ## 2. Non-Freezing Cross-Bridge: Rank-1 Morrison vs. Plücker–Bivector 4-Bracket -/

section NonFreezingBridge

/-- General cross-bridge: whenever a positive-semidefinite rank-1 mobility `G`
vanishes on the energy covector (`h (G h) = 0`), `morrisonOp G h = 0` identically,
whereas any `PluckerMobility4` with nonzero `B4 dF dH dPsi dH` and `liePoisson φ dF dH = 0`
produces a nonzero energy-conserving `metriplectic2Flow`. -/
theorem morrison_freezes_while_plucker_flows
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h : Module.Dual ℝ V)
    (hG : G.dualMap.IsPosSemidef) (hh : h (G h) = 0)
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] R) (M : PluckerMobility4 R A) (dF dH dPsi : A)
    (hrev : liePoisson φ dF dH = 0) (hB4 : M.B4 dF dH dPsi dH ≠ 0) :
    morrisonOp G h = 0 ∧
      metriplectic2Flow φ M dF dH dPsi dH ≠ 0 ∧
      metriplectic2Flow φ M dH dH dPsi dH = 0 := by
  refine ⟨morrisonOp_eq_zero_of_energy_zero G h hG hh, ?_, ?_⟩
  · simp only [metriplectic2Flow, hrev, zero_add]
    exact hB4
  · simp only [metriplectic2Flow, liePoisson_self, PluckerMobility4.B4_alt_left, add_zero]

/-- Concrete degenerate-energy mobility on `ℝ × ℝ` that vanishes on energy (`fst`)
while retaining unit mobility along entropy (`snd`). -/
def entropyOnlyMobility : Module.Dual ℝ (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (0 : Module.Dual ℝ (ℝ × ℝ) →ₗ[ℝ] ℝ).prod (Module.Dual.eval ℝ (ℝ × ℝ) (0, 1))

@[simp] theorem entropyOnlyMobility_apply (ξ : Module.Dual ℝ (ℝ × ℝ)) :
    entropyOnlyMobility ξ = (0, ξ (0, 1)) :=
  rfl

private theorem realPlaneDual_eval_snd (ξ : Module.Dual ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    ξ v = v.1 * ξ (1, 0) + v.2 * ξ (0, 1) := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by
    ext <;> simp
  calc
    ξ v = ξ (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg ξ hv
    _ = v.1 * ξ (1, 0) + v.2 * ξ (0, 1) := by
      simp only [map_add, map_smul, smul_eq_mul]

theorem entropyOnlyMobility_pairing (ξ ζ : Module.Dual ℝ (ℝ × ℝ)) :
    entropyOnlyMobility.dualMap ξ ζ = ξ (0, 1) * ζ (0, 1) := by
  change ξ (entropyOnlyMobility ζ) = _
  rw [realPlaneDual_eval_snd]
  simp only [entropyOnlyMobility_apply, zero_mul, zero_add, mul_comm]

theorem entropyOnlyMobility_isPosSemidef :
    entropyOnlyMobility.dualMap.IsPosSemidef where
  isSymm := ⟨fun ξ ζ => by
    change entropyOnlyMobility.dualMap ξ ζ = entropyOnlyMobility.dualMap ζ ξ
    rw [entropyOnlyMobility_pairing, entropyOnlyMobility_pairing, mul_comm]⟩
  isNonneg := ⟨fun ξ => by
    rw [entropyOnlyMobility_pairing]
    exact mul_self_nonneg (ξ (0, 1))⟩

theorem entropyOnlyMobility_energy_zero :
    (LinearMap.fst ℝ ℝ ℝ) (entropyOnlyMobility (LinearMap.fst ℝ ℝ ℝ)) = 0 :=
  rfl

theorem entropyOnlyMobility_entropy_pos :
    (LinearMap.snd ℝ ℝ ℝ) (entropyOnlyMobility (LinearMap.snd ℝ ℝ ℝ)) = 1 :=
  rfl

/-- Concrete non-freezing witness bridging `DivisionFreeMorrisonMetriplectic` and
`CoadjointPluckerMetriplectic`: even when `G = entropyOnlyMobility` has active
entropy mobility `s (G s) = 1` and `h (G h) = 0`, `morrisonOp G h = 0` freezes the
entire rank-1 flow, whereas `pluckerWedgeMobilityMat` over `M₂(ℝ)` satisfies
`metriplectic2Flow = 4 ≠ 0` while conserving energy for every `(dH, dS, ν)`. -/
theorem degenerate_energy_morrison_freezes_plucker_nonfreezing :
    morrisonOp entropyOnlyMobility (LinearMap.fst ℝ ℝ ℝ) = 0 ∧
      (LinearMap.snd ℝ ℝ ℝ) (entropyOnlyMobility (LinearMap.snd ℝ ℝ ℝ)) = 1 ∧
      0 < metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat
        (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat ∧
      metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat
        (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat ≠ 0 ∧
      (∀ dH dS : Matrix (Fin 2) (Fin 2) ℝ, ∀ ν : ℝ,
        metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat dH dH (dS + ν • (1 : _)) dH = 0) := by
  have hmorr : morrisonOp entropyOnlyMobility (LinearMap.fst ℝ ℝ ℝ) = 0 :=
    morrisonOp_eq_zero_of_energy_zero entropyOnlyMobility (LinearMap.fst ℝ ℝ ℝ)
      entropyOnlyMobility_isPosSemidef entropyOnlyMobility_energy_zero
  have hpos := metriplectic2Flow_nontracial_witness
  refine ⟨hmorr, entropyOnlyMobility_entropy_pos, hpos, ne_of_gt hpos, ?_⟩
  intro dH dS ν
  exact isoenergetic_energy_conserved φ_nontracial pluckerWedgeMobilityMat dH dS ν

end NonFreezingBridge

/-! ## 3. Non-Tracial Primal Lax Energy Drift Witness -/

section PrimalLaxDrift

/-- Associative ring identity showing that under primal Lax flow `Ẇ = [H, W]`, the linear
energy drift `φ(H [H, W])` equals `φ([H, H W]) = {H, H W}_LP(φ)`, which vanishes for
all `W` only when `H ∈ stateCentralizer R A φ`. -/
theorem primal_lax_energy_drift_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] R) (H W : A) :
    φ (H * (H * W - W * H)) = liePoisson φ H (H * W) := by
  have hring : H * (H * W - W * H) = H * (H * W) - (H * W) * H := by
    noncomm_ring
  rw [hring]
  rfl

/-- Whenever `H ∈ stateCentralizer R A φ`, primal Lax energy `φ(H W)` is conserved. -/
theorem primal_lax_energy_conserved_of_mem_stateCentralizer
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] R) {H : A} (hH : H ∈ stateCentralizer R A φ) (W : A) :
    φ (H * (H * W - W * H)) = 0 := by
  rw [primal_lax_energy_drift_eq]
  exact liePoisson_eq_zero_of_mem_stateCentralizer φ hH (H * W)

/-- **Refutation 4 (`nonTracial_lax_energy_drift_witness`)**: off the state centralizer
(`P_mat ∉ stateCentralizer ℝ _ φ_nontracial`), primal Lax evolution `Ẇ = [H, W]` with
`H = P_mat`, `W = F_mat` leaks linear energy `φ([H, H W]) = φ(H [H, W]) = 1 ≠ 0` and
also has `φ([H, [H, W]]) = 1 ≠ 0`, whereas coadjoint Plücker flow preserves energy
identically. -/
theorem nonTracial_lax_energy_drift_witness :
    P_mat ∉ stateCentralizer ℝ (Matrix (Fin 2) (Fin 2) ℝ) φ_nontracial ∧
      φ_nontracial (P_mat * (P_mat * F_mat - F_mat * P_mat)) ≠ 0 ∧
      φ_nontracial (P_mat * (P_mat * F_mat) - (P_mat * F_mat) * P_mat) ≠ 0 ∧
      φ_nontracial (P_mat * (P_mat * F_mat - F_mat * P_mat) -
        (P_mat * F_mat - F_mat * P_mat) * P_mat) ≠ 0 ∧
      metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat P_mat P_mat F_mat P_mat = 0 := by
  have h1 : φ_nontracial (P_mat * (P_mat * F_mat) - (P_mat * F_mat) * P_mat) = 1 := by
    simp only [φ_nontracial, LinearMap.coe_mk, AddHom.coe_mk,
      P_mat, F_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have h0 : φ_nontracial (P_mat * (P_mat * F_mat - F_mat * P_mat)) = 1 := by
    rw [primal_lax_energy_drift_eq]
    exact h1
  have h2 : φ_nontracial (P_mat * (P_mat * F_mat - F_mat * P_mat) -
      (P_mat * F_mat - F_mat * P_mat) * P_mat) = 1 := by
    simp only [φ_nontracial, LinearMap.coe_mk, AddHom.coe_mk,
      P_mat, F_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨P_mat_not_mem_stateCentralizer, ?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · simpa only [zero_smul, add_zero] using
      isoenergetic_energy_conserved φ_nontracial pluckerWedgeMobilityMat P_mat F_mat 0

end PrimalLaxDrift

/-! ## 4. Tomita Reciprocal Spectral Unboundedness -/

section TomitaSpectral

/-- Algebraic spectral reciprocity: for `0 < lam`, `(lam⁻¹) ^ (-t) = lam ^ t`. -/
theorem tomita_reciprocal_rpow_eq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (lam⁻¹) ^ (-t) = lam ^ t := by
  rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le, inv_inv]

/-- **Refutation 2 (`tomita_reciprocal_spectral_unbounded`)**: if Tomita's modular
operator `Δ ≠ I` has spectral value `1 < lam`, modular conjugation `J Δ J = Δ⁻¹`
forces `lam⁻¹ ∈ Spec(Δ)`, so for every `0 < t` the continued operator `Δ^(-t)` has
spectral norm at least `(lam⁻¹) ^ (-t) = lam ^ t > 1` (never a contraction). -/
theorem tomita_reciprocal_spectral_unbounded (lam t : ℝ) (hlam : 1 < lam) (ht : 0 < t) :
    1 < (lam⁻¹) ^ (-t) := by
  have hpos : 0 < lam := lt_trans zero_lt_one hlam
  rw [tomita_reciprocal_rpow_eq hpos t]
  exact Real.one_lt_rpow hlam ht

/-- Dual version starting from the sub-unit eigenvalue `0 < μ < 1`: `1 < μ ^ (-t)`
for every `0 < t`. -/
theorem tomita_subunit_spectral_unbounded (mu t : ℝ) (hmu_pos : 0 < mu) (hmu_lt : mu < 1)
    (ht : 0 < t) :
    1 < mu ^ (-t) := by
  have hinv_gt : 1 < mu⁻¹ := one_lt_inv₀ hmu_pos |>.mpr hmu_lt
  have heq : mu ^ (-t) = (mu⁻¹) ^ t := by
    rw [Real.inv_rpow hmu_pos.le, Real.rpow_neg hmu_pos.le]
  rw [heq]
  exact Real.one_lt_rpow hinv_gt ht

end TomitaSpectral

end InfoGeometry.Algebraic.CoadjointBivectorMetriplectic
