/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CoarseGrainedEntropodynamicFibration
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import InfoGeometry.Canonical.JaynesLegendreDuality
import InfoGeometry.Physics.CoarseGrainedOrbitFibration
import InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coarse-Grained Souriau–Weyl Entropodynamic Bridge

This module bridges `InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics` with both
`InfoGeometry.Canonical.CoarseGrainedOrbitFibration` and
`InfoGeometry.Physics.CoarseGrainedOrbitFibration` without modifying either existing file.

Specifically, it establishes:
1. Exact identification of `Canonical.CoarseGrainedOrbitFibration.kuboResponse` /
   `densityMetric` with `SouriauWeylEntropodynamics.kuboResponseOp` / `densityMetricEntropo`,
   and `Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent` with `kuboResponseC`.
2. `coarseGrained_entropodynamic_foliation`: splitting any real density variation `δρ`
   via `orbitGenerator`, `centralizerPart`, `orbitPart`, `inverseResponse`, and `weylCenter`
   into three pairwise `densityMetric`-orthogonal components (coadjoint orbit `[A, ρ]`,
   iso-entropic horizontal `K_ρ(L_iso)`, and entropic dilatation `K_ρ(c • 1)` with
   `c = Tr(δρ)`).
3. `complex_orbit_fibration_entropodynamic_foliation`: refining the complex vertical/horizontal
   decomposition (`verticalOrbitTangent`, `horizontalBKMTangent`, `orbitGeneratorC`,
   `bkmGradientC`) by `weylCenter (densityMatC rho)` with exact orthogonality in the trace
   pairing, `hermitianBKM`, and the sesquilinear `densityMetricC`.
4. `diagonalPinch_commutes_weylCenter` and `coarseGraining_preserves_isoentropic_monotone`:
   compatibility of `CoarseGrainingMap.diagonalPinch`, `coarseGraining_bkm_monotone`, and
   `coarseGraining_ker_nested` with the Weyl-centered iso-entropic subspace
   `{X | Matrix.trace (rho.densityMatrix * X) = 0}`.
5. `coarseGrained_souriau_weyl_2x2_witness`: explicit non-uniform `2 × 2` witness
   `p = ![1/4, 3/4]`, `δρ = !![1, 1; 0, 2]` where all three components are non-zero and
   pairwise `densityMetric`-orthogonal.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge

open KuboMoriBogoliubov
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
open Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Operator & Metric Identifications -/

section Identifications

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact identification between `Canonical.CoarseGrainedOrbitFibration.kuboResponse`
and `SouriauWeylEntropodynamics.kuboResponseOp`. -/
theorem kuboResponse_eq_kuboResponseOp
    (rho : FaithfulDensityState n) (X : Matrix n n ℝ) :
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho X =
      kuboResponseOp rho X := rfl

/-- Exact identification between `Canonical.CoarseGrainedOrbitFibration.densityMetric`
and `SouriauWeylEntropodynamics.densityMetricEntropo`. -/
theorem densityMetric_eq_densityMetricEntropo
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) :
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho X Y =
      densityMetricEntropo rho X Y := rfl

/-- Exact identification between `Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent`
and `SouriauWeylEntropodynamics.kuboResponseC`. -/
theorem horizontalBKMTangent_eq_kuboResponseC
    (rho : FaithfulDensityState n) (L : Matrix n n ℂ) :
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho L =
      kuboResponseC rho L := rfl

end Identifications

/-! ## Section 2: Real Coarse-Grained Entropodynamic Foliation -/

section RealBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trace_densityMatrix_mul_inverseResponse_centralizerPart
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) :
    Matrix.trace (rho.densityMatrix *
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
        (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart
          rho.eigenvalues δρ)) =
      Matrix.trace δρ := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  have hdiag : rho.bkmWeight i i = rho.eigenvalues i := by
    simp [FaithfulDensityState.bkmWeight]
  simp only [Matrix.diag_apply, FaithfulDensityState.densityMatrix, Matrix.diagonal_mul,
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse,
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart,
    Matrix.of_apply, ↓reduceIte, hdiag]
  exact mul_div_cancel₀ _ (rho.p_pos i).ne'

private theorem kuboResponse_add
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) :
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho (X + Y) =
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho X +
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho Y := by
  ext i j
  simp only [InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse,
    Matrix.add_apply, Matrix.of_apply]
  ring

/-- **Real Coarse-Grained Entropodynamic Foliation Theorem:**
Connects `Canonical.CoarseGrainedOrbitFibration` (`orbitGenerator`, `centralizerPart`,
`orbitPart`, `inverseResponse`, `kuboResponse`, `densityMetric`) with `weylCenter`,
including `c = Matrix.trace δρ` and the traceless collapse `Matrix.trace δρ = 0 → L_dil = 0`. -/
theorem coarseGrained_entropodynamic_foliation
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) :
    let A := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitGenerator rho.eigenvalues δρ
    let L_tot := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
      (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ)
    let L_iso := weylCenter rho.densityMatrix L_tot
    let c := Matrix.trace (rho.densityMatrix * L_tot)
    let L_dil : Matrix n n ℝ := c • (1 : Matrix n n ℝ)
    let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
    let V_iso := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_iso
    let V_dil := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_dil
    Commute rho.densityMatrix L_iso ∧
    Matrix.trace (rho.densityMatrix * L_iso) = 0 ∧
    V_orb = InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitPart rho.eigenvalues δρ ∧
    V_iso + V_dil =
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ ∧
    δρ = V_orb + V_iso + V_dil ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_iso = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_dil = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_dil = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho δρ δρ =
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_orb +
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_iso +
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_dil V_dil ∧
    c = Matrix.trace δρ ∧
    (Matrix.trace δρ = 0 → L_dil = 0) := by
  intro A L_tot L_iso c L_dil V_orb V_iso V_dil
  have hcomm_tot : Commute rho.densityMatrix L_tot := by
    simpa [FaithfulDensityState.densityMatrix, L_tot] using
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.horizontal_score_commutes rho δρ
  have hcomm_iso : Commute rho.densityMatrix L_iso :=
    weylCenter_commute_of_commute hcomm_tot
  have hiso : Matrix.trace (rho.densityMatrix * L_iso) = 0 :=
    trace_mul_weylCenter_eq_zero rho.densityMatrix L_tot (trace_densityMatrix_eq_one rho)
  have hc_eq : c = Matrix.trace δρ :=
    trace_densityMatrix_mul_inverseResponse_centralizerPart rho δρ
  have hVorbs : V_orb =
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitPart rho.eigenvalues δρ := by
    simpa [V_orb, A, FaithfulDensityState.densityMatrix] using
      (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbit_part_commutator
        rho.eigenvalues δρ).symm
  have hsum_cent :
      V_iso + V_dil =
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ := by
    dsimp [V_iso, V_dil]
    rw [← kuboResponse_add]
    have hL : L_iso + L_dil = L_tot := by
      dsimp [L_iso, L_dil, c, weylCenter]
      abel
    rw [hL]
    exact InfoGeometry.Canonical.CoarseGrainedOrbitFibration.response_inverse rho _
  have hdecomp : δρ = V_orb + V_iso + V_dil := by
    rw [add_assoc, hVorbs, hsum_cent]
    unfold InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitPart
    abel
  obtain ⟨o1, o2, o3, _, _, _, hpyth⟩ :=
    entropodynamic_three_way_orthogonality rho A L_iso c hcomm_iso hiso
  have ho1 : InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_iso = 0 := by
    rw [densityMetric_eq_densityMetricEntropo]
    dsimp [V_orb, V_iso]
    rw [kuboResponse_eq_kuboResponseOp]
    exact o1
  have ho2 : InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_dil = 0 := by
    rw [densityMetric_eq_densityMetricEntropo]
    dsimp [V_orb, V_dil]
    rw [kuboResponse_eq_kuboResponseOp]
    exact o2
  have ho3 : InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_dil = 0 := by
    rw [densityMetric_eq_densityMetricEntropo]
    dsimp [V_iso, V_dil]
    rw [kuboResponse_eq_kuboResponseOp]
    exact o3
  have hpyth' :
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho δρ δρ =
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_orb +
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_iso +
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_dil V_dil := by
    simp only [densityMetric_eq_densityMetricEntropo]
    dsimp [V_orb, V_iso, V_dil] at hpyth ⊢
    simp only [kuboResponse_eq_kuboResponseOp]
    rw [hdecomp]
    dsimp [V_orb, V_iso, V_dil]
    simp only [kuboResponse_eq_kuboResponseOp]
    exact hpyth
  have htraceless : Matrix.trace δρ = 0 → L_dil = 0 := by
    intro htr
    have hc0 : c = 0 := hc_eq.trans htr
    dsimp [L_dil]
    rw [hc0, zero_smul]
  exact ⟨hcomm_iso, hiso, hVorbs, hsum_cent, hdecomp, ho1, ho2, ho3, hpyth', hc_eq, htraceless⟩

end RealBridge

/-! ## Section 3: Complex Orbit Fibration Entropodynamic Foliation -/

section ComplexBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trace_densityMatC_eq_one (rho : FaithfulDensityState n) :
    Matrix.trace (InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC rho) = 1 := by
  unfold InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC Matrix.trace
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
  rw [← Complex.ofReal_sum, rho.p_sum, Complex.ofReal_one]

private theorem trace_densityMatC_mul_bkmGradientC
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) :
    Matrix.trace (InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC rho *
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC rho δρ) =
      Matrix.trace δρ := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  have hdiag : rho.bkmWeight i i = rho.eigenvalues i := by
    simp [FaithfulDensityState.bkmWeight]
  have hp : (rho.eigenvalues i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rho.p_pos i).ne'
  simp only [Matrix.diag_apply, InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC,
    Matrix.diagonal_mul, InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC,
    Matrix.of_apply, ↓reduceIte, hdiag]
  exact mul_div_cancel₀ _ hp

private theorem horizontalBKMTangent_add
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho (X + Y) =
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho X +
        InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho Y := by
  ext i j
  simp only [InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent,
    Matrix.add_apply, Matrix.of_apply]
  ring

/-- **Complex Orbit Fibration Entropodynamic Foliation Theorem:**
Connects `Physics.CoarseGrainedOrbitFibration` (`verticalOrbitTangent`,
`horizontalBKMTangent`, `densityMatC`, `orbitGeneratorC`, `bkmGradientC`) with
`weylCenter (densityMatC rho)` and the sesquilinear `densityMetricC`. -/
theorem complex_orbit_fibration_entropodynamic_foliation
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) :
    let ρC := InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC rho
    let H := InfoGeometry.Physics.CoarseGrainedOrbitFibration.orbitGeneratorC rho δρ
    let L_tot := InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC rho δρ
    let L_iso := weylCenter ρC L_tot
    let c := Matrix.trace (ρC * L_tot)
    let L_dil : Matrix n n ℂ := c • (1 : Matrix n n ℂ)
    let V_orb := InfoGeometry.Physics.CoarseGrainedOrbitFibration.verticalOrbitTangent rho H
    let V_iso := InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho L_iso
    let V_dil := InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho L_dil
    Commute L_iso ρC ∧
    Matrix.trace (ρC * L_iso) = 0 ∧
    V_iso + V_dil =
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho L_tot ∧
    δρ = V_orb + V_iso + V_dil ∧
    c = Matrix.trace δρ ∧
    (Matrix.trace δρ = 0 → L_dil = 0) ∧
    Matrix.trace (V_orbᴴ * L_iso) = 0 ∧
    Matrix.trace (V_orbᴴ * V_iso) = 0 ∧
    Matrix.trace (V_orbᴴ * V_dil) = 0 ∧
    hermitianBKM rho V_orb L_iso = 0 ∧
    hermitianBKM rho V_orb L_dil = 0 ∧
    hermitianBKM rho L_iso L_dil = 0 ∧
    densityMetricC rho V_orb V_iso = 0 ∧
    densityMetricC rho V_orb V_dil = 0 ∧
    densityMetricC rho V_iso V_dil = 0 ∧
    densityMetricC rho δρ δρ =
      densityMetricC rho V_orb V_orb +
      densityMetricC rho V_iso V_iso +
      densityMetricC rho V_dil V_dil := by
  intro ρC H L_tot L_iso c L_dil V_orb V_iso V_dil
  have hcomm_tot : Commute L_tot ρC :=
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC_commute rho δρ
  have hcomm_iso_symm : Commute ρC L_iso :=
    weylCenter_commute_of_commute hcomm_tot.symm
  have hcomm_iso : Commute L_iso ρC := hcomm_iso_symm.symm
  have hcomm_dil : Commute L_dil ρC :=
    (Commute.one_left ρC).smul_left c
  have hiso : Matrix.trace (ρC * L_iso) = 0 :=
    trace_mul_weylCenter_eq_zero ρC L_tot (trace_densityMatC_eq_one rho)
  have hsum_hor :
      V_iso + V_dil =
        InfoGeometry.Physics.CoarseGrainedOrbitFibration.horizontalBKMTangent rho L_tot := by
    dsimp [V_iso, V_dil]
    rw [← horizontalBKMTangent_add]
    have hL : L_iso + L_dil = L_tot := by
      dsimp [L_iso, L_dil, c, weylCenter]
      abel
    rw [hL]
  have hdecomp : δρ = V_orb + V_iso + V_dil := by
    rw [add_assoc, hsum_hor]
    exact InfoGeometry.Physics.CoarseGrainedOrbitFibration.tangent_vertical_horizontal_decomp_eq
      rho δρ
  have hc_eq : c = Matrix.trace δρ :=
    trace_densityMatC_mul_bkmGradientC rho δρ
  have htraceless : Matrix.trace δρ = 0 → L_dil = 0 := by
    intro htr
    have hc0 : c = 0 := hc_eq.trans htr
    dsimp [L_dil]
    rw [hc0, zero_smul]
  have htr_iso : Matrix.trace (V_orbᴴ * L_iso) = 0 ∧ Matrix.trace (V_orbᴴ * V_iso) = 0 :=
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.vertical_bkm_orthogonal_to_commuting_horizontal
      rho H L_iso hcomm_iso
  have htr_dil : Matrix.trace (V_orbᴴ * V_dil) = 0 :=
    (InfoGeometry.Physics.CoarseGrainedOrbitFibration.vertical_bkm_orthogonal_to_commuting_horizontal
      rho H L_dil hcomm_dil).2
  have hρC : ρC = InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.densityMatC rho := rfl
  have hcomm_iso' :
      Commute (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.densityMatC rho) L_iso := by
    simpa [hρC] using hcomm_iso_symm
  have hiso' :
      Matrix.trace (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.densityMatC rho * L_iso) = 0 := by
    simpa [hρC] using hiso
  obtain ⟨dm1, dm2, dm3, hb1, hb2, hb3, hpyth⟩ :=
    entropodynamic_three_way_orthogonality_complex rho H L_iso c hcomm_iso' hiso'
  refine ⟨hcomm_iso, hiso, hsum_hor, hdecomp, hc_eq, htraceless,
    htr_iso.1, htr_iso.2, htr_dil, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hb1
  · exact hb2
  · exact hb3
  · dsimp [V_orb, V_iso]
    rw [horizontalBKMTangent_eq_kuboResponseC]
    exact dm1
  · dsimp [V_orb, V_dil]
    rw [horizontalBKMTangent_eq_kuboResponseC]
    exact dm2
  · dsimp [V_iso, V_dil]
    simp only [horizontalBKMTangent_eq_kuboResponseC]
    exact dm3
  · rw [hdecomp]
    dsimp [V_orb, V_iso, V_dil]
    simp only [horizontalBKMTangent_eq_kuboResponseC]
    exact hpyth

end ComplexBridge

/-! ## Section 4: Diagonal Pinching, Weyl Center, and Iso-Entropic Monotonicity -/

section CoarseGrainingWeylCompatibility

variable {n I : Type*} [Fintype n] [DecidableEq n]

private theorem trace_densityMatrix_mul_diagonalPinch
    (rho : FaithfulDensityState n) (X : Matrix n n ℝ) :
    Matrix.trace (rho.densityMatrix *
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n X) =
      Matrix.trace (rho.densityMatrix * X) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, FaithfulDensityState.densityMatrix, Matrix.diagonal_mul,
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_eq, Matrix.diag_apply]

/-- Diagonal pinching commutes strictly with Weyl centering `weylCenter rho.densityMatrix`. -/
theorem diagonalPinch_commutes_weylCenter
    (rho : FaithfulDensityState n) (X : Matrix n n ℝ) :
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n
        (weylCenter rho.densityMatrix X) =
      weylCenter rho.densityMatrix
        (InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n X) := by
  unfold weylCenter
  rw [map_sub, map_smul]
  have h1 :
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n
          (1 : Matrix n n ℝ) =
        (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear]
    · simp [InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear, hij]
  rw [h1, trace_densityMatrix_mul_diagonalPinch]

/-- Diagonal pinching preserves the Weyl-centered iso-entropic subspace
`{X | Matrix.trace (rho.densityMatrix * X) = 0}`. -/
theorem diagonalPinch_mem_weylCenteredSubspace
    (rho : FaithfulDensityState n) {X : Matrix n n ℝ}
    (hX : X ∈ {Y : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * Y) = 0}) :
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n X ∈
      {Y : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * Y) = 0} := by
  change Matrix.trace (rho.densityMatrix *
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n X) = 0
  rw [trace_densityMatrix_mul_diagonalPinch]
  exact hX

/-- **Coarse-Graining Preserves Iso-Entropic Monotonicity and Nested Kernels:**
Links `CoarseGrainingMap.diagonalPinch`, `coarseGraining_bkm_monotone`, and
`coarseGraining_ker_nested` with the Weyl-centered iso-entropic subspace
`{X | Matrix.trace (rho.densityMatrix * X) = 0}`. -/
theorem coarseGraining_preserves_isoentropic_monotone [Fintype I]
    (rho : FaithfulDensityState n) (F : I → Matrix n n ℝ) (v : I → ℝ) :
    let P := InfoGeometry.Physics.CoarseGrainedOrbitFibration.CoarseGrainingMap.diagonalPinch
      rho.eigenvalues rho.p_pos
    let F_iso : I → Matrix n n ℝ := fun i => weylCenter rho.densityMatrix (F i)
    let F_coarse : I → Matrix n n ℝ := fun i => P.proj (F_iso i)
    let S_iso := InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F_iso
    let S_coarse := InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F_coarse
    S_iso v ∈ {X : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * X) = 0} ∧
    S_coarse v ∈ {X : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * X) = 0} ∧
    F_coarse = (fun i => weylCenter rho.densityMatrix (P.proj (F i))) ∧
    InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric rho.eigenvalues F_coarse v v ≤
      InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric rho.eigenvalues F_iso v v ∧
    LinearMap.ker S_iso ≤ LinearMap.ker S_coarse ∧
    LinearMap.ker (InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric
        rho.eigenvalues F_iso) ≤
      LinearMap.ker (InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric
        rho.eigenvalues F_coarse) := by
  intro P F_iso F_coarse S_iso S_coarse
  have htr_F : ∀ i, Matrix.trace (rho.densityMatrix * F_iso i) = 0 := fun i =>
    trace_mul_weylCenter_eq_zero rho.densityMatrix (F i) (trace_densityMatrix_eq_one rho)
  have hS_iso_mem :
      S_iso v ∈ {X : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * X) = 0} := by
    change Matrix.trace (rho.densityMatrix *
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis F_iso v) = 0
    unfold InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis
    rw [Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_smul, Matrix.trace_smul, htr_F i, smul_zero]
  have hP_proj : ∀ X, P.proj X =
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n X := fun _ => rfl
  have hS_coarse_mem :
      S_coarse v ∈ {X : Matrix n n ℝ | Matrix.trace (rho.densityMatrix * X) = 0} := by
    change Matrix.trace (rho.densityMatrix *
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis F_coarse v) = 0
    rw [InfoGeometry.Physics.CoarseGrainedOrbitFibration.synthesis_coarseGrained_eq
      rho.eigenvalues P F_iso v, hP_proj]
    exact diagonalPinch_mem_weylCenteredSubspace rho hS_iso_mem
  have hcomm : F_coarse = (fun i => weylCenter rho.densityMatrix (P.proj (F i))) := by
    funext i
    exact diagonalPinch_commutes_weylCenter rho (F i)
  have hmono :=
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.coarseGraining_bkm_monotone
      rho.eigenvalues P F_iso v
  have hker :=
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.coarseGraining_ker_nested
      rho.eigenvalues P F_iso
  have hgram_ker :=
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.coarseGraining_gram_ker_nested
      rho.eigenvalues rho.p_pos P F_iso
  exact ⟨hS_iso_mem, hS_coarse_mem, hcomm, hmono, hker, hgram_ker⟩

end CoarseGrainingWeylCompatibility

/-! ## Section 5: Non-Trivial `2 × 2` Witness & Non-Commutativity Check -/

section ConcreteWitness

/-- Closed `2 × 2` real matrix non-commutativity witness for Trap T16 compliance. -/
theorem souriauWeylBridge_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Canonical.CoarseGrainedOrbitFibration.coarseGrainedOrbit_noncomm_witness_real

/-- Non-uniform `2 × 2` faithful density state `p = ![1/4, 3/4]`. -/
def nonUniformDensity2 : FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 4, 3 / 4]
  p_pos := by
    intro i
    fin_cases i <;> norm_num
  p_sum := by
    norm_num [Fin.sum_univ_two]

/-- **Explicit Non-Trivial `2 × 2` Witness:**
For `p = ![1/4, 3/4]` and `δρ = !![1, 1; 0, 2]`, all three entropodynamic components
(`V_orb`, `V_iso`, `V_dil`) are explicitly non-zero, sum to `δρ`, and are pairwise
`densityMetric`-orthogonal with exact Pythagorean energy splitting. -/
theorem coarseGrained_souriau_weyl_2x2_witness :
    let rho := nonUniformDensity2
    let δρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
    let A := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitGenerator rho.eigenvalues δρ
    let L_tot := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
      (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ)
    let L_iso := weylCenter rho.densityMatrix L_tot
    let c := Matrix.trace (rho.densityMatrix * L_tot)
    let L_dil : Matrix (Fin 2) (Fin 2) ℝ := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
    let V_iso := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_iso
    let V_dil := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_dil
    V_orb ≠ 0 ∧
    V_iso ≠ 0 ∧
    V_dil ≠ 0 ∧
    V_orb = !![0, 1; 0, 0] ∧
    V_iso = !![1 / 4, 0; 0, -(1 / 4)] ∧
    V_dil = !![3 / 4, 0; 0, 9 / 4] ∧
    δρ = V_orb + V_iso + V_dil ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_iso = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_dil = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_dil = 0 ∧
    InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho δρ δρ =
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_orb V_orb +
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_iso V_iso +
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric rho V_dil V_dil := by
  intro rho δρ A L_tot L_iso c L_dil V_orb V_iso V_dil
  obtain ⟨_, _, hVorb_part, _, hdecomp, ho1, ho2, ho3, hpyth, hc_eq, _⟩ :=
    coarseGrained_entropodynamic_foliation rho δρ
  have hc_val : c = 3 := by
    dsimp [c]
    rw [hc_eq]
    norm_num [Matrix.trace, Fin.sum_univ_two, δρ]
  have hVorb_val : V_orb = !![0, 1; 0, 0] := by
    dsimp [V_orb]
    rw [hVorb_part]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitPart,
        InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart,
        rho, nonUniformDensity2, δρ]);
      norm_num
  have hVdil_val : V_dil = !![3 / 4, 0; 0, 9 / 4] := by
    dsimp [V_dil, L_dil]
    rw [hc_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse,
        FaithfulDensityState.bkmWeight, rho, nonUniformDensity2] <;> norm_num
  have hViso_val : V_iso = !![1 / 4, 0; 0, -(1 / 4)] := by
    have hsum : V_iso = δρ - V_orb - V_dil := by
      rw [hdecomp]
      dsimp [V_orb, V_iso, V_dil]
      abel
    rw [hsum, hVorb_val, hVdil_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [δρ] <;> norm_num
  have hVorb_ne : V_orb ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    rw [hVorb_val] at h01
    norm_num at h01
  have hViso_ne : V_iso ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    rw [hViso_val] at h00
    norm_num at h00
  have hVdil_ne : V_dil ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    rw [hVdil_val] at h00
    norm_num at h00
  exact ⟨hVorb_ne, hViso_ne, hVdil_ne, hVorb_val, hViso_val, hVdil_val,
    hdecomp, ho1, ho2, ho3, hpyth⟩

end ConcreteWitness

/-! ## Section 6: Jaynes Legendre Duality & Coarse-Grained Entropodynamic Frame Bridge -/

section JaynesCoarseGrainedFoliationBridge

private theorem trace_mul_diagonalPinch_of_diag
    {n : Type*} [Fintype n] [DecidableEq n]
    (D Y : Matrix n n ℝ) (hD : ∀ i j : n, i ≠ j → D i j = 0) :
    Matrix.trace (D *
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n Y) =
      Matrix.trace (D * Y) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp [InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear]
  · intro j _ hji
    rw [hD i j hji.symm, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
  · intro j _ hji
    rw [hD i j hji.symm, zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem trace_diagonalPinch_mul_of_diag
    {n : Type*} [Fintype n] [DecidableEq n]
    (Y D : Matrix n n ℝ) (hD : ∀ i j : n, i ≠ j → D i j = 0) :
    Matrix.trace (
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n Y * D) =
      Matrix.trace (Y * D) := by
  rw [Matrix.trace_mul_comm, trace_mul_diagonalPinch_of_diag D Y hD, Matrix.trace_mul_comm]

/-- Diagonal pinching preserves `E.dilCoeff` whenever `E.L_dil` is diagonal. -/
theorem diagonalPinch_preserves_dilCoeff
    {n : Type*} [Fintype n] [DecidableEq n]
    (E : InfoGeometry.Canonical.EntropodynamicStateFrame n)
    (hLdiag : ∀ i j : n, i ≠ j → E.L_dil i j = 0)
    (Y : Matrix n n ℝ) :
    E.dilCoeff (InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n Y) =
      E.dilCoeff Y := by
  unfold InfoGeometry.Canonical.EntropodynamicStateFrame.dilCoeff
  rw [trace_mul_diagonalPinch_of_diag E.L_dil Y hLdiag]

/-- Matching `E.ρ` and `E.L_dil` to a Jaynes Gibbs state `ρ(β)` identifies `E.dilCoeff Y`
with the Jaynes first-law pairing and characterizes the iso-entropic horizontal hyperplane
`∑_a β_a Tr(Y * 𝒪_a) = 0` on traceless perturbations. -/
theorem entropodynamicStateFrame_jaynes_dilCoeff_eq
    {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (E : InfoGeometry.Canonical.EntropodynamicStateFrame n)
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hEρ : E.ρ = InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (hEL : E.L_dil =
      weylCenter E.ρ (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β))
    (Y : Matrix n n ℝ) :
    E.dilCoeff Y =
      (∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) -
        Matrix.trace Y *
          ∑ a : ι, β a *
            InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) /
        E.dilSusceptibility ∧
    (Matrix.trace Y = 0 →
      (E.dilCoeff Y = 0 ↔ ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) = 0) ∧
      (E.isoEntropicHorizontal Y = Y ↔
        ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) = 0)) := by
  have htr_H :
      Matrix.trace (E.ρ * InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β) =
        ∑ a : ι, β a *
          InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hEρ]
    unfold InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr_HY :
      Matrix.trace (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β * Y) =
        ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) := by
    rw [Matrix.trace_mul_comm]
    unfold InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr_LY :
      Matrix.trace (E.L_dil * Y) =
        ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) -
          Matrix.trace Y *
            ∑ a : ι, β a *
              InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hEL]
    unfold weylCenter
    rw [sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      htr_HY, htr_H, mul_comm (Matrix.trace Y)]
  have hdil_eq :
      E.dilCoeff Y =
        (∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) -
          Matrix.trace Y *
            ∑ a : ι, β a *
              InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) /
          E.dilSusceptibility := by
    unfold InfoGeometry.Canonical.EntropodynamicStateFrame.dilCoeff
    rw [htr_LY]
  refine ⟨hdil_eq, fun hTrY => ?_⟩
  have hχ : E.dilSusceptibility ≠ 0 := E.dil_susceptibility_ne_zero
  have hK_ne : E.K_dil ≠ 0 := by
    intro h0
    apply hχ
    unfold InfoGeometry.Canonical.EntropodynamicStateFrame.dilSusceptibility
    rw [h0, Matrix.mul_zero, Matrix.trace_zero]
  have hdil_zero : E.dilCoeff Y = 0 ↔ ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) = 0 := by
    rw [hdil_eq, hTrY, zero_mul, sub_zero, div_eq_zero_iff]
    simp [hχ]
  have hiso_iff : E.isoEntropicHorizontal Y = Y ↔ E.dilCoeff Y = 0 := by
    unfold InfoGeometry.Canonical.EntropodynamicStateFrame.isoEntropicHorizontal
    rw [sub_eq_self, smul_eq_zero]
    simp [hK_ne]
  exact ⟨hdil_zero, hiso_iff.trans hdil_zero⟩

/-- **Coarse-Grained Jaynes Foliation Bridge:**
Links `coarseGrained_entropodynamic_foliation` with `EntropodynamicStateFrame`,
`jaynes_equilibrium_legendre_identity`, orbit conservation of commuting observables,
traceless dilatation collapse, and diagonal-pinching invariance. -/
theorem coarseGrained_jaynes_foliation_bridge
    {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (rho : FaithfulDensityState n)
    (E : InfoGeometry.Canonical.EntropodynamicStateFrame n)
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (hEρ : E.ρ = rho.densityMatrix)
    (hEL : E.L_dil =
      weylCenter E.ρ (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β))
    (δρ : Matrix n n ℝ) :
    let A := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitGenerator rho.eigenvalues δρ
    let L_tot := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
      (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ)
    let L_iso := weylCenter rho.densityMatrix L_tot
    let c := Matrix.trace (rho.densityMatrix * L_tot)
    let L_dil : Matrix n n ℝ := c • (1 : Matrix n n ℝ)
    let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
    let V_iso := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_iso
    let V_dil := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_dil
    δρ = (A * E.ρ - E.ρ * A) + E.isoEntropicHorizontal (V_iso + V_dil) +
      E.dilCoeff (V_iso + V_dil) • E.K_dil ∧
    Matrix.trace ((A * E.ρ - E.ρ * A) * E.L_dil) = 0 ∧
    Matrix.trace (E.L_dil * E.isoEntropicHorizontal (V_iso + V_dil)) = 0 ∧
    (∀ a : ι, Commute rho.densityMatrix (𝒪 a) → Matrix.trace (V_orb * 𝒪 a) = 0) ∧
    (Matrix.trace δρ = 0 →
      V_dil = 0 ∧
      Matrix.trace V_iso = 0 ∧
      E.dilCoeff V_iso = (∑ a : ι, β a * Matrix.trace (V_iso * 𝒪 a)) / E.dilSusceptibility) ∧
    (∀ a : ι,
      Matrix.trace (rho.densityMatrix *
        InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n (𝒪 a)) =
        InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) ∧
    ((∀ i j : n, i ≠ j → E.L_dil i j = 0) → ∀ Y : Matrix n n ℝ,
      E.dilCoeff (InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n Y) =
        E.dilCoeff Y) ∧
    Matrix.trace (E.ρ *
      ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
        (1 : Matrix n n ℝ) -
        InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) =
      -InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β -
        ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
  intro A L_tot L_iso c L_dil V_orb V_iso V_dil
  obtain ⟨hcomm_iso, hiso, _, _, hdecomp, _, _, _, _, hc_eq, hLdil_zero⟩ :=
    coarseGrained_entropodynamic_foliation rho δρ
  have hsplit : δρ = (A * E.ρ - E.ρ * A) + (V_iso + V_dil) := by
    rw [hEρ, hdecomp, add_assoc]
  obtain ⟨hE1, hE2, hE3⟩ := E.three_way_foliation_decomposition δρ A (V_iso + V_dil) hsplit
  have hEρ_gibbs : E.ρ = InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β :=
    hEρ.trans hrho
  have hZ : InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := trace_densityMatrix_eq_one rho
    rw [hrho] at h1
    simp [InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  have horb_zero : ∀ a : ι, Commute rho.densityMatrix (𝒪 a) →
      Matrix.trace (V_orb * 𝒪 a) = 0 := fun a hcomm_a =>
    orbit_preserves_jaynesExpectation rho 𝒪 A a hcomm_a
  have htraceless :
      Matrix.trace δρ = 0 →
        V_dil = 0 ∧
        Matrix.trace V_iso = 0 ∧
        E.dilCoeff V_iso = (∑ a : ι, β a * Matrix.trace (V_iso * 𝒪 a)) / E.dilSusceptibility := by
    intro hTr
    have hVdil0 : V_dil = 0 := by
      dsimp [V_dil, L_dil]
      rw [hLdil_zero hTr]
      ext i j
      simp [InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse]
    have hViso_tr : Matrix.trace V_iso = 0 := by
      dsimp [V_iso]
      rw [kuboResponse_eq_kuboResponseOp, kuboResponseOp_commuting_eq_mul rho hcomm_iso]
      exact hiso
    have hdil :=
      (entropodynamicStateFrame_jaynes_dilCoeff_eq E 𝒪 β hEρ_gibbs hEL V_iso).1
    rw [hViso_tr, zero_mul, sub_zero] at hdil
    exact ⟨hVdil0, hViso_tr, hdil⟩
  have hpinch_exp : ∀ a : ι,
      Matrix.trace (rho.densityMatrix *
        InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n (𝒪 a)) =
        InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    intro a
    rw [trace_densityMatrix_mul_diagonalPinch, hrho]
    rfl
  have hpinch_dil :
      (∀ i j : n, i ≠ j → E.L_dil i j = 0) → ∀ Y : Matrix n n ℝ,
        E.dilCoeff (InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear n Y) =
          E.dilCoeff Y :=
    fun hLdiag Y => diagonalPinch_preserves_dilCoeff E hLdiag Y
  have hleg :
      Matrix.trace (E.ρ *
        ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
          (1 : Matrix n n ℝ) -
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) =
        -InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β -
          ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hEρ_gibbs]
    exact InfoGeometry.Canonical.JaynesLegendreDuality.jaynes_equilibrium_legendre_identity
      𝒪 β hZ _ rfl
  exact ⟨hE1, hE2, hE3, horb_zero, htraceless, hpinch_exp, hpinch_dil, hleg⟩

/-- Observable `𝒪₀ = diag(1, -1)` for the `Fin 2` non-uniform Jaynes–Souriau witness. -/
def jaynesObservableZ2 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![1, -1]]

/-- Lagrange multiplier `β₀ = (1/2) ln 3` realizing `p = ![1/4, 3/4]` as a Jaynes Gibbs
state of `jaynesObservableZ2`. -/
def jaynesBeta2 : Fin 1 → ℝ :=
  ![(1 / 2 : ℝ) * Real.log 3]

private theorem unnormalizedGibbs_jaynesZ2 :
    InfoGeometry.Canonical.JaynesLegendreDuality.unnormalizedGibbs
        jaynesObservableZ2 jaynesBeta2 =
      Matrix.diagonal
        ![Real.exp (-((1 / 2 : ℝ) * Real.log 3)), Real.exp ((1 / 2 : ℝ) * Real.log 3)] := by
  let b : ℝ := (1 / 2 : ℝ) * Real.log 3
  have hH :
      -(InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
          jaynesObservableZ2 jaynesBeta2) =
        Matrix.diagonal ![-b, b] := by
    unfold InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jaynesObservableZ2, jaynesBeta2, b]
  unfold InfoGeometry.Canonical.JaynesLegendreDuality.unnormalizedGibbs
  rw [hH, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ, b]

/-- Realization of `nonUniformDensity2.densityMatrix` (`p = ![1/4, 3/4]`) as the Jaynes
Gibbs state of `𝒪 = ![diag(1, -1)]` at `β = ![(1/2) ln 3]`. -/
theorem nonUniformDensity2_eq_jaynesGibbsState :
    nonUniformDensity2.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState
        jaynesObservableZ2 jaynesBeta2 := by
  let b : ℝ := (1 / 2 : ℝ) * Real.log 3
  let s : ℝ := Real.exp b
  have hs_pos : 0 < s := Real.exp_pos b
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 3 := by
    dsimp [s, b]
    rw [sq, ← Real.exp_add]
    have hadd : (1 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log 3 = Real.log 3 := by ring
    rw [hadd, Real.exp_log (by norm_num)]
  have hs_def : Real.exp b = s := rfl
  have hs_inv : Real.exp (2⁻¹ * Real.log 3) = s := by
    rw [← one_div]
  have hZ :
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn
          jaynesObservableZ2 jaynesBeta2 =
        4 / s := by
    unfold InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn
    rw [unnormalizedGibbs_jaynesZ2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change Real.exp (-b) + Real.exp b = 4 / s
    rw [Real.exp_neg, hs_def]
    apply eq_div_of_mul_eq hs_ne
    rw [add_mul, inv_mul_cancel₀ hs_ne, ← sq, hs_sq]
    norm_num
  unfold InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState
  rw [hZ, unnormalizedGibbs_jaynesZ2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonUniformDensity2, FaithfulDensityState.densityMatrix]
  · rw [Real.exp_neg, hs_inv, div_mul_eq_mul_div, mul_inv_cancel₀ hs_ne]
    norm_num
  · rw [hs_inv, div_mul_eq_mul_div, ← sq, hs_sq]

/-- Dual expectation coordinate `η₀ = -1/2` for the `Fin 2` non-uniform Jaynes Gibbs state. -/
theorem jaynesExpectation_nonUniformDensity2 :
    InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation
        jaynesObservableZ2 jaynesBeta2 0 = -(1 / 2 : ℝ) := by
  unfold InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation
  rw [← nonUniformDensity2_eq_jaynesGibbsState]
  simp [nonUniformDensity2, FaithfulDensityState.densityMatrix, jaynesObservableZ2,
    Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- Concrete `EntropodynamicStateFrame (Fin 2)` realizing the Jaynes–Souriau radial
dilatation generator `L_dil = weylCenter ρ (H(β))` at `p = ![1/4, 3/4]`. -/
def witnessJaynesSouriauFrame2 : InfoGeometry.Canonical.EntropodynamicStateFrame (Fin 2) where
  ρ := nonUniformDensity2.densityMatrix
  L_dil :=
    Matrix.diagonal
      ![(3 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log 3),
        -(1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log 3)]
  K_dil :=
    Matrix.diagonal
      ![(3 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.log 3),
        -(3 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.log 3)]
  ρ_trace_one := trace_densityMatrix_eq_one nonUniformDensity2
  L_dil_comm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformDensity2, FaithfulDensityState.densityMatrix,
        Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  K_dil_comm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformDensity2, FaithfulDensityState.densityMatrix,
        Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  dil_susceptibility_ne_zero := by
    have htr :
        Matrix.trace
          (Matrix.diagonal
              ![(3 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log 3),
                -(1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log 3)] *
            Matrix.diagonal
              ![(3 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.log 3),
                -(3 / 8 : ℝ) * ((1 / 2 : ℝ) * Real.log 3)]) =
          (3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.log 3) ^ 2 := by
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    rw [htr]
    have hlog : Real.log 3 ≠ 0 := by
      intro h
      have hexp := congrArg Real.exp h
      rw [Real.exp_log (by norm_num), Real.exp_zero] at hexp
      norm_num at hexp
    have hb : (1 / 2 : ℝ) * Real.log 3 ≠ 0 := mul_ne_zero (by norm_num) hlog
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)

/-- **Concrete `Fin 2` Non-Uniform Jaynes–Souriau Witness (`p = ![1/4, 3/4]`):**
Certifies the Jaynes realization `ρ = jaynesGibbsState ![diag(1, -1)] ![(1/2) ln 3]`,
`η₀ = -1/2`, exact identification of `witnessJaynesSouriauFrame2.L_dil` with
`weylCenter ρ (H(β))`, and explicit `dilCoeff` and `isoEntropicHorizontal` on
traceless perturbations. -/
theorem nonUniformDensity2_jaynes_souriau_witness :
    let E := witnessJaynesSouriauFrame2
    let b : ℝ := (1 / 2 : ℝ) * Real.log 3
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1]
    let Y_iso : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    nonUniformDensity2.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState
        ![Matrix.diagonal ![1, -1]] ![(1 / 2 : ℝ) * Real.log 3] ∧
    InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation
        ![Matrix.diagonal ![1, -1]] ![(1 / 2 : ℝ) * Real.log 3] 0 = -(1 / 2 : ℝ) ∧
    E.L_dil = weylCenter E.ρ
      (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
        jaynesObservableZ2 jaynesBeta2) ∧
    E.dilSusceptibility = (3 / 4 : ℝ) * b ^ 2 ∧
    Matrix.trace Y = 0 ∧
    E.dilCoeff Y = 8 / (3 * b) ∧
    E.dilCoeff Y ≠ 0 ∧
    E.isoEntropicHorizontal Y = !![0, 1; 0, 0] ∧
    Matrix.trace (E.L_dil * E.isoEntropicHorizontal Y) = 0 ∧
    Matrix.trace Y_iso = 0 ∧
    E.dilCoeff Y_iso = 0 ∧
    E.isoEntropicHorizontal Y_iso = Y_iso := by
  intro E b Y Y_iso
  have hlog : Real.log 3 ≠ 0 := by
    intro h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log (by norm_num), Real.exp_zero] at hexp
    norm_num at hexp
  have hb_ne : b ≠ 0 := mul_ne_zero (by norm_num) hlog
  have hEL :
      E.L_dil = weylCenter E.ρ
        (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
          jaynesObservableZ2 jaynesBeta2) := by
    unfold weylCenter InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, witnessJaynesSouriauFrame2, nonUniformDensity2,
        FaithfulDensityState.densityMatrix, jaynesObservableZ2, jaynesBeta2,
        Matrix.trace, Fin.sum_univ_two] <;> ring
  have hχ : E.dilSusceptibility = (3 / 4 : ℝ) * b ^ 2 := by
    unfold InfoGeometry.Canonical.EntropodynamicStateFrame.dilSusceptibility
    simp [E, witnessJaynesSouriauFrame2, Matrix.trace, Fin.sum_univ_two, b]
    ring
  have hTrY : Matrix.trace Y = 0 := by
    norm_num [Matrix.trace, Fin.sum_univ_two, Y]
  have hEρ : E.ρ = InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState
      jaynesObservableZ2 jaynesBeta2 := nonUniformDensity2_eq_jaynesGibbsState
  have hdil_pair :=
    entropodynamicStateFrame_jaynes_dilCoeff_eq E jaynesObservableZ2 jaynesBeta2 hEρ hEL Y
  have hdil_Y : E.dilCoeff Y = 8 / (3 * b) := by
    rw [hdil_pair.1, hTrY, zero_mul, sub_zero, hχ]
    simp only [Fin.sum_univ_one, jaynesBeta2, jaynesObservableZ2, Matrix.cons_val_zero]
    have htrY𝒪 : Matrix.trace (Y * Matrix.diagonal ![1, -1]) = 2 := by
      simp [Matrix.trace, Fin.sum_univ_two, Y, Matrix.vecMul_diagonal]
      norm_num
    rw [htrY𝒪]
    change b * 2 / ((3 / 4 : ℝ) * b ^ 2) = 8 / (3 * b)
    field_simp [hb_ne]
    ring
  have hdil_Y_ne : E.dilCoeff Y ≠ 0 := by
    rw [hdil_Y]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb_ne)
  have hiso_Y : E.isoEntropicHorizontal Y = !![0, 1; 0, 0] := by
    unfold InfoGeometry.Canonical.EntropodynamicStateFrame.isoEntropicHorizontal
    rw [hdil_Y]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, witnessJaynesSouriauFrame2, Y, b]
    · field_simp [hb_ne]
      ring
    · field_simp [hb_ne]
      ring
  have hperp_tr : Matrix.trace (E.L_dil * E.isoEntropicHorizontal Y) = 0 :=
    E.trace_L_dil_mul_isoEntropicHorizontal_eq_zero Y
  have hTrY_iso : Matrix.trace Y_iso = 0 := by
    norm_num [Matrix.trace, Fin.sum_univ_two, Y_iso]
  have hdil_iso_pair :=
    entropodynamicStateFrame_jaynes_dilCoeff_eq E jaynesObservableZ2 jaynesBeta2 hEρ hEL Y_iso
  have htr_Yiso_𝒪 : Matrix.trace (Y_iso * jaynesObservableZ2 0) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Y_iso, jaynesObservableZ2, Matrix.vecMul_diagonal]
  have hdil_Yiso : E.dilCoeff Y_iso = 0 := by
    rw [(hdil_iso_pair.2 hTrY_iso).1]
    simp [htr_Yiso_𝒪]
  have hiso_Yiso : E.isoEntropicHorizontal Y_iso = Y_iso := by
    rw [(hdil_iso_pair.2 hTrY_iso).2]
    simp [htr_Yiso_𝒪]
  exact ⟨nonUniformDensity2_eq_jaynesGibbsState, jaynesExpectation_nonUniformDensity2,
    hEL, hχ, hTrY, hdil_Y, hdil_Y_ne, hiso_Y, hperp_tr, hTrY_iso, hdil_Yiso, hiso_Yiso⟩

end JaynesCoarseGrainedFoliationBridge

end InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge
