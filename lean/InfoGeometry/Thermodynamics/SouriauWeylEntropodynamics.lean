/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MatrixDetExpTraceJacobi
import InfoGeometry.Canonical.JaynesLegendreDuality
import InfoGeometry.NCG.BerezinianSuperdeterminant
import InfoGeometry.GrandUnification.SupertraceBerezinianBridge
import InfoGeometry.Analysis.GradedExponentialTrace
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import InfoGeometry.Canonical.FiniteTomitaKuboMori
import InfoGeometry.Canonical.HermitianBKMSynthesis
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Souriau–Weyl Entropodynamics and Weyl–Berezinian Conformal Anomaly

This module formalizes:
1. The Weyl-centered observable `weylCenter ρ H = H - Tr(ρ * H) • 1`, its exact
   gauge invariance under central Weyl shifts `H ↦ H + c • 1` when `Tr(ρ) = 1`,
   and the Gibbs–Duhem contact condition `Tr(ρ * weylCenter ρ H) = 0`.
2. The three-way pairwise orthogonal entropodynamic foliation decomposing any
   faithful density perturbation into:
   - Souriau iso-entropic coadjoint orbit tangents `[A, ρ]` (or `-i [A, ρ]` over `ℂ`),
   - iso-entropic horizontal Kubo–Mori variations `K_ρ(L_iso)` with `[L_iso, ρ] = 0`
     and `Tr(ρ * L_iso) = 0`, and
   - the orthogonal entropic dilatation ray `K_ρ(c • 1)`,
   with exact pairwise orthogonality in both the inverse-BKM density metric
   (`densityMetricEntropo` / sesquilinear `densityMetricC`) and the observable
   BKM pairing (`kuboPair` / `hermitianBKM`).
3. The Weyl–Berezinian conformal anomaly law on `ℤ₂`-graded Gibbs states,
   bridging directly to `InfoGeometry.NCG.superTrace`, `InfoGeometry.NCG.berezinianBlockDiag`,
   and `InfoGeometry.GrandUnification.SupertraceBerezinianBridge.berezinianBlockDiag_exp_eq_exp_superTrace`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics

open KuboMoriBogoliubov
open InfoGeometry.Canonical.ModularLogarithmicMean
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Canonical.HermitianBKMSynthesis
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ## Section 1: Weyl Center, Exact Gauge Invariance, and Gibbs–Duhem Contact Condition -/

section WeylCenter

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- Weyl-gauge-invariant centered observable `H - Tr(ρ * H) • 1`. -/
def weylCenter (ρ H : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  H - (Matrix.trace (ρ * H)) • (1 : Matrix n n 𝕜)

/-- Exact Weyl gauge invariance: shifting `H ↦ H + c • 1` leaves `weylCenter ρ H`
strictly invariant whenever `Tr(ρ) = 1`. -/
theorem weylCenter_gauge_invariant
    (ρ H : Matrix n n 𝕜) (hTr : Matrix.trace ρ = 1) (c : 𝕜) :
    weylCenter ρ (H + c • (1 : Matrix n n 𝕜)) = weylCenter ρ H := by
  unfold weylCenter
  rw [mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul,
    hTr, smul_eq_mul, mul_one, add_smul]
  abel

/-- Gibbs–Duhem contact condition: `weylCenter ρ H` has zero `ρ`-expectation
whenever `Tr(ρ) = 1`. -/
theorem trace_mul_weylCenter_eq_zero
    (ρ H : Matrix n n 𝕜) (hTr : Matrix.trace ρ = 1) :
    Matrix.trace (ρ * weylCenter ρ H) = 0 := by
  unfold weylCenter
  rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hTr, smul_eq_mul, mul_one, sub_self]

/-- Centering preserves commutation with the density matrix `ρ`. -/
theorem weylCenter_commute_of_commute
    {ρ H : Matrix n n 𝕜} (h : Commute ρ H) :
    Commute ρ (weylCenter ρ H) := by
  unfold weylCenter
  exact h.sub_right ((Commute.one_right ρ).smul_right _)

end WeylCenter

section FaithfulWeylCompatibility

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A faithful density matrix has unit trace. -/
theorem trace_densityMatrix_eq_one (rho : FaithfulDensityState n) :
    Matrix.trace rho.densityMatrix = 1 := by
  simpa [FaithfulDensityState.densityMatrix, Matrix.trace] using rho.p_sum

/-- Inserting `1` on the left of `kuboPair` recovers the state expectation `Tr(ρ * Y)`. -/
theorem kuboPair_one_left (rho : FaithfulDensityState n) (Y : Matrix n n ℝ) :
    kuboPair rho.eigenvalues 1 Y = Matrix.trace (rho.densityMatrix * Y) := by
  unfold kuboPair hsPair InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
  rw [Fintype.sum_prod_type]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [FaithfulDensityState.densityMatrix, Matrix.diagonal_mul, logMean_same]
  · intro j _ hji
    simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Compatibility of `weylCenter` with `FaithfulDensityState` and `kuboPair`:
`kuboPair ρ 1 (weylCenter ρ H) = 0`. -/
theorem kuboPair_one_weylCenter_eq_zero
    (rho : FaithfulDensityState n) (H : Matrix n n ℝ) :
    kuboPair rho.eigenvalues 1 (weylCenter rho.densityMatrix H) = 0 := by
  rw [kuboPair_one_left]
  exact trace_mul_weylCenter_eq_zero rho.densityMatrix H (trace_densityMatrix_eq_one rho)

end FaithfulWeylCompatibility

/-! ## Section 2: Three-Way Pairwise Orthogonal Entropodynamic Foliation -/

section RealFoliation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Kubo–Mori–Bogoliubov response operator `K_ρ(L)_{ij} = c(p_j, p_i) L_{ij}`. -/
def kuboResponseOp (rho : FaithfulDensityState n) (L : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => rho.bkmWeight j i * L i j

/-- Inverse-BKM density-tangent metric on state variations. -/
def densityMetricEntropo (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, X j i * Y j i / rho.bkmWeight i j

theorem bkmWeight_eq_logMean (rho : FaithfulDensityState n) (i j : n) :
    rho.bkmWeight i j = logMean (rho.eigenvalues i) (rho.eigenvalues j) := by
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp [FaithfulDensityState.bkmWeight, hij, logMean_same]
  · simp only [FaithfulDensityState.bkmWeight, hij, ↓reduceIte]
    exact (logMean_formula (rho.p_pos i) (rho.p_pos j) hij).symm

/-- On observables commuting with `ρ`, `K_ρ(L) = ρ * L`. -/
theorem kuboResponseOp_commuting_eq_mul
    (rho : FaithfulDensityState n) {L : Matrix n n ℝ}
    (hL : Commute rho.densityMatrix L) :
    kuboResponseOp rho L = rho.densityMatrix * L := by
  ext i j
  have hh := congrArg (fun M : Matrix n n ℝ => M i j) hL.eq
  simp only [FaithfulDensityState.densityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  simp only [kuboResponseOp, Matrix.of_apply, FaithfulDensityState.densityMatrix,
    Matrix.diagonal_mul]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · have hw : rho.bkmWeight j i = rho.eigenvalues i := by
      simp [FaithfulDensityState.bkmWeight, hij]
    rw [hw]
  · have hdiff : (rho.eigenvalues i - rho.eigenvalues j) * L i j = 0 := by
      rw [sub_mul, hh, mul_comm (L i j), sub_self]
    have hzero : L i j = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hij)
    simp [hzero]

/-- `K_ρ(1) = ρ`. -/
theorem kuboResponseOp_one (rho : FaithfulDensityState n) :
    kuboResponseOp rho 1 = rho.densityMatrix := by
  rw [kuboResponseOp_commuting_eq_mul rho (Commute.one_right _), mul_one]

/-- The density-tangent metric evaluated on Kubo responses equals `kuboPair`. -/
theorem densityMetricEntropo_kuboResponseOp_eq_kuboPair
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) :
    densityMetricEntropo rho (kuboResponseOp rho X) (kuboResponseOp rho Y) =
      kuboPair rho.eigenvalues X Y := by
  unfold densityMetricEntropo kuboPair hsPair InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
  rw [Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hw_pos : rho.bkmWeight j i ≠ 0 := (rho.bkm_weight_pos j i).ne'
  simp only [kuboResponseOp, Matrix.of_apply]
  rw [bkmWeight_eq_logMean rho j i]
  have hsymm : logMean (rho.eigenvalues j) (rho.eigenvalues i) =
      logMean (rho.eigenvalues i) (rho.eigenvalues j) :=
    logMean_symm (rho.p_pos j) (rho.p_pos i)
  have hden : logMean (rho.eigenvalues j) (rho.eigenvalues i) ≠ 0 := by
    rw [← bkmWeight_eq_logMean rho j i]
    exact hw_pos
  calc
    logMean (rho.eigenvalues j) (rho.eigenvalues i) * X i j *
        (logMean (rho.eigenvalues j) (rho.eigenvalues i) * Y i j) /
        logMean (rho.eigenvalues j) (rho.eigenvalues i)
      = X i j * (logMean (rho.eigenvalues j) (rho.eigenvalues i) * Y i j) := by
          field_simp [hden]
    _ = X i j * (logMean (rho.eigenvalues i) (rho.eigenvalues j) * Y i j) := by
          rw [hsymm]

/-- Duality between the density-tangent metric and the trace pairing via `K_ρ`:
`g_ρ(X, K_ρ(L)) = Tr(Xᵀ * L)`. -/
theorem densityMetricEntropo_response
    (rho : FaithfulDensityState n) (X L : Matrix n n ℝ) :
    densityMetricEntropo rho X (kuboResponseOp rho L) = Matrix.trace (Xᵀ * L) := by
  unfold densityMetricEntropo Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hw_pos : rho.bkmWeight i j ≠ 0 := (rho.bkm_weight_pos i j).ne'
  simp only [kuboResponseOp, Matrix.of_apply, Matrix.transpose_apply]
  field_simp [hw_pos]

private theorem densityMetricEntropo_symm
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) :
    densityMetricEntropo rho X Y = densityMetricEntropo rho Y X := by
  unfold densityMetricEntropo
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (X j i) (Y j i)]

private theorem densityMetricEntropo_add_left
    (rho : FaithfulDensityState n) (X Y Z : Matrix n n ℝ) :
    densityMetricEntropo rho (X + Y) Z =
      densityMetricEntropo rho X Z + densityMetricEntropo rho Y Z := by
  unfold densityMetricEntropo
  simp only [Matrix.add_apply, add_mul, add_div, Finset.sum_add_distrib]

private theorem densityMetricEntropo_add_right
    (rho : FaithfulDensityState n) (X Y Z : Matrix n n ℝ) :
    densityMetricEntropo rho X (Y + Z) =
      densityMetricEntropo rho X Y + densityMetricEntropo rho X Z := by
  rw [densityMetricEntropo_symm, densityMetricEntropo_add_left,
    densityMetricEntropo_symm rho Y X, densityMetricEntropo_symm rho Z X]

private theorem densityMetricEntropo_commutator_commuting
    (rho : FaithfulDensityState n) (A L : Matrix n n ℝ)
    (hL : Commute rho.densityMatrix L) :
    densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
      (kuboResponseOp rho L) = 0 := by
  rw [densityMetricEntropo_response]
  have hrhoT : rho.densityMatrixᵀ = rho.densityMatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [FaithfulDensityState.densityMatrix]
    · simp [FaithfulDensityState.densityMatrix, hij, Ne.symm hij]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hrhoT,
    sub_mul, Matrix.trace_sub]
  have hcyc :
      Matrix.trace (rho.densityMatrix * Aᵀ * L) =
        Matrix.trace (Aᵀ * rho.densityMatrix * L) := by
    calc
      Matrix.trace (rho.densityMatrix * Aᵀ * L)
        = Matrix.trace (rho.densityMatrix * (Aᵀ * L)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Aᵀ * L) * rho.densityMatrix) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Aᵀ * (L * rho.densityMatrix)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (Aᵀ * (rho.densityMatrix * L)) := by rw [hL.eq]
      _ = Matrix.trace (Aᵀ * rho.densityMatrix * L) := by rw [Matrix.mul_assoc]
  rw [hcyc, sub_self]

private theorem kuboPair_commutator_commuting
    (rho : FaithfulDensityState n) (A L : Matrix n n ℝ)
    (hL : Commute rho.densityMatrix L) :
    kuboPair rho.eigenvalues (A * rho.densityMatrix - rho.densityMatrix * A) L = 0 := by
  unfold kuboPair hsPair InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
  apply Finset.sum_eq_zero
  intro ij _
  have hcomm := congrArg (fun M : Matrix n n ℝ => M ij.1 ij.2) hL.eq
  simp only [FaithfulDensityState.densityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
  simp only [Matrix.sub_apply, FaithfulDensityState.densityMatrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hij : rho.eigenvalues ij.1 = rho.eigenvalues ij.2
  · simp [hij, mul_comm]
  · have hdiff : (rho.eigenvalues ij.1 - rho.eigenvalues ij.2) * L ij.1 ij.2 = 0 := by
      rw [sub_mul, hcomm, mul_comm (L ij.1 ij.2), sub_self]
    have hzero : L ij.1 ij.2 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hij)
    simp [hzero]

/-- **Three-Way Pairwise Orthogonal Entropodynamic Foliation (Real Carrier):**
Separates Souriau iso-entropic coadjoint orbit tangents `[A, ρ]`, iso-entropic
horizontal charge variations `K_ρ(L_iso)`, and the orthogonal entropic dilatation
ray `K_ρ(c • 1)` with pairwise orthogonality in both `densityMetricEntropo` and
`kuboPair`, together with the exact Pythagorean identity. -/
theorem entropodynamic_three_way_orthogonality
    (rho : FaithfulDensityState n) (A L_iso : Matrix n n ℝ) (c : ℝ)
    (hcomm : Commute rho.densityMatrix L_iso)
    (hiso : Matrix.trace (rho.densityMatrix * L_iso) = 0) :
    let L_dil : Matrix n n ℝ := c • (1 : Matrix n n ℝ)
    let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
    let V_iso := kuboResponseOp rho L_iso
    let V_dil := kuboResponseOp rho L_dil
    let δρ := V_orb + V_iso + V_dil
    densityMetricEntropo rho V_orb V_iso = 0 ∧
    densityMetricEntropo rho V_orb V_dil = 0 ∧
    densityMetricEntropo rho V_iso V_dil = 0 ∧
    kuboPair rho.eigenvalues V_orb L_iso = 0 ∧
    kuboPair rho.eigenvalues V_orb L_dil = 0 ∧
    kuboPair rho.eigenvalues L_iso L_dil = 0 ∧
    densityMetricEntropo rho δρ δρ =
      densityMetricEntropo rho V_orb V_orb +
      densityMetricEntropo rho V_iso V_iso +
      densityMetricEntropo rho V_dil V_dil := by
  intro L_dil V_orb V_iso V_dil δρ
  have hcomm_dil : Commute rho.densityMatrix L_dil :=
    (Commute.one_right rho.densityMatrix).smul_right c
  have h1 : densityMetricEntropo rho V_orb V_iso = 0 :=
    densityMetricEntropo_commutator_commuting rho A L_iso hcomm
  have h2 : densityMetricEntropo rho V_orb V_dil = 0 :=
    densityMetricEntropo_commutator_commuting rho A L_dil hcomm_dil
  have h3 : densityMetricEntropo rho V_iso V_dil = 0 := by
    rw [densityMetricEntropo_kuboResponseOp_eq_kuboPair, kubo_pair_symm]
    change kuboPair rho.eigenvalues (c • (1 : Matrix n n ℝ)) L_iso = 0
    have hlin : kuboPair rho.eigenvalues (c • (1 : Matrix n n ℝ)) L_iso =
        c * kuboPair rho.eigenvalues 1 L_iso := by
      unfold kuboPair hsPair
      simp [Finset.mul_sum, mul_assoc]
    rw [hlin, kuboPair_one_left, hiso, mul_zero]
  have h4 : kuboPair rho.eigenvalues V_orb L_iso = 0 :=
    kuboPair_commutator_commuting rho A L_iso hcomm
  have h5 : kuboPair rho.eigenvalues V_orb L_dil = 0 :=
    kuboPair_commutator_commuting rho A L_dil hcomm_dil
  have h6 : kuboPair rho.eigenvalues L_iso L_dil = 0 := by
    rw [← densityMetricEntropo_kuboResponseOp_eq_kuboPair]
    exact h3
  have h1' : densityMetricEntropo rho V_iso V_orb = 0 := by
    rw [densityMetricEntropo_symm]; exact h1
  have h2' : densityMetricEntropo rho V_dil V_orb = 0 := by
    rw [densityMetricEntropo_symm]; exact h2
  have h3' : densityMetricEntropo rho V_dil V_iso = 0 := by
    rw [densityMetricEntropo_symm]; exact h3
  have hpyth :
      densityMetricEntropo rho δρ δρ =
        densityMetricEntropo rho V_orb V_orb +
        densityMetricEntropo rho V_iso V_iso +
        densityMetricEntropo rho V_dil V_dil := by
    dsimp [δρ]
    simp only [densityMetricEntropo_add_left, densityMetricEntropo_add_right,
      h1, h2, h3, h1', h2', h3', add_zero, zero_add]
  exact ⟨h1, h2, h3, h4, h5, h6, hpyth⟩

/-- **Constructive Three-Way Entropodynamic Decomposition:**
Every real matrix perturbation `δρ` splits constructively into
`δρ = [A, ρ] + K_ρ(L_iso) + K_ρ(c • 1)` with `L_iso = weylCenter ρ L_centralizer`,
`c = Tr(δρ)`, `[L_iso, ρ] = 0`, `Tr(ρ * L_iso) = 0`, and full pairwise orthogonality. -/
theorem entropodynamic_three_way_decomposition
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) :
    ∃ A L_centralizer : Matrix n n ℝ,
      let L_iso := weylCenter rho.densityMatrix L_centralizer
      let c := Matrix.trace δρ
      Commute rho.densityMatrix L_iso ∧
      Matrix.trace (rho.densityMatrix * L_iso) = 0 ∧
      δρ = (A * rho.densityMatrix - rho.densityMatrix * A) +
        kuboResponseOp rho L_iso +
        kuboResponseOp rho (c • (1 : Matrix n n ℝ)) ∧
      densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (kuboResponseOp rho L_iso) = 0 ∧
      densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (kuboResponseOp rho (c • (1 : Matrix n n ℝ))) = 0 ∧
      densityMetricEntropo rho (kuboResponseOp rho L_iso)
        (kuboResponseOp rho (c • (1 : Matrix n n ℝ))) = 0 ∧
      densityMetricEntropo rho δρ δρ =
        densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
          (A * rho.densityMatrix - rho.densityMatrix * A) +
        densityMetricEntropo rho (kuboResponseOp rho L_iso) (kuboResponseOp rho L_iso) +
        densityMetricEntropo rho (kuboResponseOp rho (c • (1 : Matrix n n ℝ)))
          (kuboResponseOp rho (c • (1 : Matrix n n ℝ))) := by
  let A : Matrix n n ℝ := Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then 0
    else δρ i j / (rho.eigenvalues j - rho.eigenvalues i)
  let L_cent : Matrix n n ℝ := Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then δρ i j / rho.bkmWeight j i
    else 0
  refine ⟨A, L_cent, ?_⟩
  intro L_iso c
  have hcomm_cent : Commute rho.densityMatrix L_cent := by
    rw [commute_iff_eq]
    ext i j
    simp only [FaithfulDensityState.densityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
      L_cent, Matrix.of_apply]
    by_cases hij : rho.eigenvalues i = rho.eigenvalues j
    · simp [hij, mul_comm]
    · simp [hij]
  have hcomm_iso : Commute rho.densityMatrix L_iso :=
    weylCenter_commute_of_commute hcomm_cent
  have hiso : Matrix.trace (rho.densityMatrix * L_iso) = 0 :=
    trace_mul_weylCenter_eq_zero rho.densityMatrix L_cent (trace_densityMatrix_eq_one rho)
  have htrace_cent : Matrix.trace (rho.densityMatrix * L_cent) = c := by
    unfold Matrix.trace c
    apply Finset.sum_congr rfl
    intro i _
    have hdiag : rho.bkmWeight i i = rho.eigenvalues i := by
      simp [FaithfulDensityState.bkmWeight]
    simp only [Matrix.diag_apply, FaithfulDensityState.densityMatrix, Matrix.diagonal_mul,
      L_cent, Matrix.of_apply, ↓reduceIte, hdiag]
    exact mul_div_cancel₀ _ (rho.p_pos i).ne'
  have hlin_sum :
      kuboResponseOp rho L_iso + kuboResponseOp rho (c • (1 : Matrix n n ℝ)) =
        kuboResponseOp rho L_cent := by
    ext i j
    have hiso_def : L_iso = L_cent - c • (1 : Matrix n n ℝ) := by
      dsimp [L_iso, weylCenter]
      rw [htrace_cent]
    rw [hiso_def]
    simp only [kuboResponseOp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply]
    ring
  have hdecomp :
      δρ = (A * rho.densityMatrix - rho.densityMatrix * A) +
        kuboResponseOp rho L_iso +
        kuboResponseOp rho (c • (1 : Matrix n n ℝ)) := by
    rw [add_assoc, hlin_sum]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, FaithfulDensityState.densityMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul, kuboResponseOp, A, L_cent, Matrix.of_apply]
    by_cases hij : rho.eigenvalues i = rho.eigenvalues j
    · rw [ite_eq_left hij, ite_eq_left hij]
      have hw : (rho.bkmWeight j i) ≠ 0 := (rho.bkm_weight_pos j i).ne'
      have hm : rho.bkmWeight j i * (δρ i j / rho.bkmWeight j i) = δρ i j :=
        mul_div_cancel₀ _ hw
      rw [hm]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, add_zero]
      have hdiff : rho.eigenvalues j - rho.eigenvalues i ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hij)
      calc
        δρ i j = δρ i j * ((rho.eigenvalues j - rho.eigenvalues i) /
            (rho.eigenvalues j - rho.eigenvalues i)) := by rw [div_self hdiff, mul_one]
        _ = δρ i j / (rho.eigenvalues j - rho.eigenvalues i) * rho.eigenvalues j -
              rho.eigenvalues i * (δρ i j / (rho.eigenvalues j - rho.eigenvalues i)) := by ring
  obtain ⟨o1, o2, o3, _, _, _, hpyth⟩ :=
    entropodynamic_three_way_orthogonality rho A L_iso c hcomm_iso hiso
  refine ⟨hcomm_iso, hiso, hdecomp, o1, o2, o3, ?_⟩
  simpa [← hdecomp] using hpyth

end RealFoliation

section ComplexFoliation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex diagonal density matrix `ρ = diag(p_1, ..., p_n)` over `ℂ`. -/
def densityMatC (rho : FaithfulDensityState n) : Matrix n n ℂ :=
  Matrix.diagonal fun i => (rho.eigenvalues i : ℂ)

/-- Complex Kubo–Mori response operator `K_ρ(L)_{ij} = c(p_j, p_i) L_{ij}`. -/
def kuboResponseC (rho : FaithfulDensityState n) (L : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (rho.bkmWeight j i : ℂ) * L i j

/-- Sesquilinear inverse-BKM density-tangent metric over `ℂ` (conjugate-linear in `X`,
linear in `Y`). -/
def densityMetricC (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) : ℂ :=
  ∑ i, ∑ j, star (X j i) * Y j i / (rho.bkmWeight i j : ℂ)

/-- Sesquilinear duality between `densityMetricC` and the Hermitian trace pairing via
`kuboResponseC`: `g_ρ(X, K_ρ(L)) = Tr(Xᴴ * L)`. -/
theorem densityMetricC_response
    (rho : FaithfulDensityState n) (X L : Matrix n n ℂ) :
    densityMetricC rho X (kuboResponseC rho L) = Matrix.trace (Xᴴ * L) := by
  unfold densityMetricC Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hw_pos : (rho.bkmWeight i j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rho.bkm_weight_pos i j).ne'
  simp only [kuboResponseC, Matrix.of_apply, Matrix.conjTranspose_apply]
  field_simp [hw_pos]

private lemma complex_star_mul_div_real (x y : ℂ) (r : ℝ) :
    star (star x * y / (r : ℂ)) = star y * x / (r : ℂ) := by
  simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem densityMetricC_symm
    (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    densityMetricC rho X Y = star (densityMetricC rho Y X) := by
  unfold densityMetricC
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complex_star_mul_div_real (Y j i) (X j i) (rho.bkmWeight i j)).symm

private theorem densityMetricC_add_left
    (rho : FaithfulDensityState n) (X Y Z : Matrix n n ℂ) :
    densityMetricC rho (X + Y) Z =
      densityMetricC rho X Z + densityMetricC rho Y Z := by
  unfold densityMetricC
  simp only [Matrix.add_apply, star_add, add_mul, add_div, Finset.sum_add_distrib]

private theorem densityMetricC_add_right
    (rho : FaithfulDensityState n) (X Y Z : Matrix n n ℂ) :
    densityMetricC rho X (Y + Z) =
      densityMetricC rho X Y + densityMetricC rho X Z := by
  unfold densityMetricC
  simp only [Matrix.add_apply, mul_add, add_div, Finset.sum_add_distrib]

private theorem commute_densityMatC_entry_zero
    (rho : FaithfulDensityState n) {L : Matrix n n ℂ}
    (hL : Commute (densityMatC rho) L) {i j : n}
    (hij : rho.eigenvalues i ≠ rho.eigenvalues j) : L i j = 0 := by
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) hL.eq
  simp only [densityMatC, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have hne : (rho.eigenvalues i : ℂ) - (rho.eigenvalues j : ℂ) ≠ 0 := by
    intro hz
    apply hij
    exact Complex.ofReal_injective (sub_eq_zero.mp hz)
  have hmul : ((rho.eigenvalues i : ℂ) - (rho.eigenvalues j : ℂ)) * L i j = 0 := by
    rw [sub_mul, hh, mul_comm (L i j), sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne

private theorem kuboResponseC_commuting_eq_mul
    (rho : FaithfulDensityState n) {L : Matrix n n ℂ}
    (hL : Commute (densityMatC rho) L) :
    kuboResponseC rho L = densityMatC rho * L := by
  ext i j
  simp only [kuboResponseC, Matrix.of_apply, densityMatC, Matrix.diagonal_mul]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · have hw : rho.bkmWeight j i = rho.eigenvalues i := by
      simp [FaithfulDensityState.bkmWeight, hij]
    rw [hw]
  · simp [commute_densityMatC_entry_zero rho hL hij]

omit [DecidableEq n] in
private theorem trace_conjTranspose_eq_star_trace (M : Matrix n n ℂ) :
    Matrix.trace Mᴴ = star (Matrix.trace M) := by
  unfold Matrix.trace
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.conjTranspose_apply]

private theorem densityMatC_conjTranspose (rho : FaithfulDensityState n) :
    (densityMatC rho)ᴴ = densityMatC rho := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [densityMatC]
  · simp [densityMatC, hij, Ne.symm hij]

private theorem densityMetricC_orbit_commuting
    (rho : FaithfulDensityState n) (A L : Matrix n n ℂ)
    (hL : Commute (densityMatC rho) L) :
    densityMetricC rho ((-Complex.I) • (A * densityMatC rho - densityMatC rho * A))
      (kuboResponseC rho L) = 0 := by
  rw [densityMetricC_response]
  have hconj :
      ((-Complex.I) • (A * densityMatC rho - densityMatC rho * A))ᴴ =
        Complex.I • (densityMatC rho * Aᴴ - Aᴴ * densityMatC rho) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, densityMatC_conjTranspose]
    simp
  rw [hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sub_mul, Matrix.trace_sub]
  have hcyc :
      Matrix.trace (densityMatC rho * Aᴴ * L) =
        Matrix.trace (Aᴴ * densityMatC rho * L) := by
    calc
      Matrix.trace (densityMatC rho * Aᴴ * L)
        = Matrix.trace (densityMatC rho * (Aᴴ * L)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Aᴴ * L) * densityMatC rho) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Aᴴ * (L * densityMatC rho)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (Aᴴ * (densityMatC rho * L)) := by rw [hL.eq]
      _ = Matrix.trace (Aᴴ * densityMatC rho * L) := by rw [Matrix.mul_assoc]
  rw [hcyc, sub_self, mul_zero]

private theorem hermitianBKM_orbit_commuting
    (rho : FaithfulDensityState n) (A L : Matrix n n ℂ)
    (hL : Commute (densityMatC rho) L) :
    hermitianBKM rho ((-Complex.I) • (A * densityMatC rho - densityMatC rho * A)) L = 0 := by
  rw [hermitian_entry_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : rho.eigenvalues j = rho.eigenvalues i
  · simp [densityMatC, hij, mul_comm]
  · simp [commute_densityMatC_entry_zero rho hL hij]

/-- **Three-Way Pairwise Orthogonal Entropodynamic Foliation (Complex `ℂ` Carrier):**
Sesquilinear density-metric orthogonality (`densityMetricC`) and Hermitian BKM
orthogonality (`hermitianBKM`) across the unitary orbit tangent `-i [A, ρ]`,
the iso-entropic horizontal tangent `K_ρ(L_iso)`, and the dilatation ray `K_ρ(c • 1)`. -/
theorem entropodynamic_three_way_orthogonality_complex
    (rho : FaithfulDensityState n) (A L_iso : Matrix n n ℂ) (c : ℂ)
    (hcomm : Commute (densityMatC rho) L_iso)
    (hiso : Matrix.trace (densityMatC rho * L_iso) = 0) :
    let L_dil : Matrix n n ℂ := c • (1 : Matrix n n ℂ)
    let V_orb := (-Complex.I) • (A * densityMatC rho - densityMatC rho * A)
    let V_iso := kuboResponseC rho L_iso
    let V_dil := kuboResponseC rho L_dil
    let δρ := V_orb + V_iso + V_dil
    densityMetricC rho V_orb V_iso = 0 ∧
    densityMetricC rho V_orb V_dil = 0 ∧
    densityMetricC rho V_iso V_dil = 0 ∧
    hermitianBKM rho V_orb L_iso = 0 ∧
    hermitianBKM rho V_orb L_dil = 0 ∧
    hermitianBKM rho L_iso L_dil = 0 ∧
    densityMetricC rho δρ δρ =
      densityMetricC rho V_orb V_orb +
      densityMetricC rho V_iso V_iso +
      densityMetricC rho V_dil V_dil := by
  intro L_dil V_orb V_iso V_dil δρ
  have hcomm_dil : Commute (densityMatC rho) L_dil :=
    (Commute.one_right (densityMatC rho)).smul_right c
  have h1 : densityMetricC rho V_orb V_iso = 0 :=
    densityMetricC_orbit_commuting rho A L_iso hcomm
  have h2 : densityMetricC rho V_orb V_dil = 0 :=
    densityMetricC_orbit_commuting rho A L_dil hcomm_dil
  have h3 : densityMetricC rho V_iso V_dil = 0 := by
    rw [densityMetricC_response]
    change Matrix.trace (V_isoᴴ * (c • (1 : Matrix n n ℂ))) = 0
    rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
      trace_conjTranspose_eq_star_trace]
    have hV : V_iso = densityMatC rho * L_iso := kuboResponseC_commuting_eq_mul rho hcomm
    rw [hV, hiso, star_zero, mul_zero]
  have h4 : hermitianBKM rho V_orb L_iso = 0 :=
    hermitianBKM_orbit_commuting rho A L_iso hcomm
  have h5 : hermitianBKM rho V_orb L_dil = 0 :=
    hermitianBKM_orbit_commuting rho A L_dil hcomm_dil
  have h6 : hermitianBKM rho L_iso L_dil = 0 := by
    rw [hermitian_entry_sum]
    have hsum :
        (∑ i, ∑ j, star (L_iso j i) * L_dil j i * (rho.bkmWeight i j : ℂ)) =
          c * star (Matrix.trace (densityMatC rho * L_iso)) := by
      unfold Matrix.trace
      rw [star_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · have hdiag : rho.bkmWeight i i = rho.eigenvalues i := by
          simp [FaithfulDensityState.bkmWeight]
        simp only [L_dil, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          hdiag, Matrix.diag_apply, densityMatC, Matrix.diagonal_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        ring
      · intro j _ hji
        dsimp [L_dil]
        simp [Matrix.one_apply_ne hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum, hiso, star_zero, mul_zero]
  have h1' : densityMetricC rho V_iso V_orb = 0 := by
    rw [densityMetricC_symm, h1, star_zero]
  have h2' : densityMetricC rho V_dil V_orb = 0 := by
    rw [densityMetricC_symm, h2, star_zero]
  have h3' : densityMetricC rho V_dil V_iso = 0 := by
    rw [densityMetricC_symm, h3, star_zero]
  have hpyth :
      densityMetricC rho δρ δρ =
        densityMetricC rho V_orb V_orb +
        densityMetricC rho V_iso V_iso +
        densityMetricC rho V_dil V_dil := by
    dsimp [δρ]
    simp only [densityMetricC_add_left, densityMetricC_add_right,
      h1, h2, h3, h1', h2', h3', add_zero, zero_add]
  exact ⟨h1, h2, h3, h4, h5, h6, hpyth⟩

end ComplexFoliation

/-! ## Section 3: Weyl–Berezinian Conformal Anomaly Law & Non-Trivial Witnesses -/

section WeylBerezinianAnomaly

/-- Grading operator `Γ = diag(1, -1)` on a `ℤ₂`-graded space `nP ⊕ nM`. -/
def gradedGamma (nP nM : Type*) [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM] :
    Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Graded supertrace `Str(M) = Tr(Γ * M)`. -/
def gradedSuperTrace {nP nM : Type*} [Fintype nP] [DecidableEq nP]
    [Fintype nM] [DecidableEq nM] (M : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ) : ℝ :=
  Matrix.trace (gradedGamma nP nM * M)

/-- Berezinian of the block-diagonal exponential `diag(exp A, exp D)`:
`Ber(diag(exp A, exp D)) = det(exp A) / det(exp D)`. -/
def gradedBerezinianExp {nP nM : Type*} [Fintype nP] [DecidableEq nP]
    [Fintype nM] [DecidableEq nM] (A : Matrix nP nP ℝ) (D : Matrix nM nM ℝ) : ℝ :=
  Matrix.det (NormedSpace.exp A) / Matrix.det (NormedSpace.exp D)

/-- Identification of `gradedSuperTrace` with `InfoGeometry.NCG.superTrace` on balanced
graded blocks `ι ⊕ ι`. -/
theorem gradedSuperTrace_eq_ncg_superTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    gradedSuperTrace M = InfoGeometry.NCG.superTrace M := rfl

/-- Identification of `gradedBerezinianExp` with `InfoGeometry.NCG.berezinianBlockDiag`. -/
theorem gradedBerezinianExp_eq_ncg_berezinianBlockDiag
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A D : Matrix ι ι ℝ) :
    gradedBerezinianExp A D =
      InfoGeometry.NCG.berezinianBlockDiag (NormedSpace.exp A) (NormedSpace.exp D)
        (Real.exp (-Matrix.trace D)) := by
  unfold gradedBerezinianExp InfoGeometry.NCG.berezinianBlockDiag
  rw [Matrix.det_exp_eq_exp_trace_real D, ← Real.exp_eq_exp_ℝ, Real.exp_neg, div_eq_mul_inv]

private theorem gradedSuperTrace_fromBlocks_diag
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (A : Matrix nP nP ℝ) (D : Matrix nM nM ℝ) :
    gradedSuperTrace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A - Matrix.trace D := by
  unfold gradedSuperTrace gradedGamma
  rw [Matrix.fromBlocks_multiply]
  simp only [one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, neg_mul]
  simp [Matrix.trace, sub_eq_add_neg]

/-- General Lie-to-group identity `Ber(exp(diag(A, D))) = exp(Str(diag(A, D)))`
on arbitrary asymmetric graded dimensions `nP ⊕ nM`. -/
theorem gradedBerezinianExp_eq_exp_superTrace
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (A : Matrix nP nP ℝ) (D : Matrix nM nM ℝ) :
    gradedBerezinianExp A D = Real.exp (gradedSuperTrace (Matrix.fromBlocks A 0 0 D)) := by
  unfold gradedBerezinianExp
  rw [Matrix.det_exp_eq_exp_trace_real A, Matrix.det_exp_eq_exp_trace_real D]
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_sub, gradedSuperTrace_fromBlocks_diag]

/-- `Str(1) = Tr(Γ) = |nP| - |nM|`. -/
theorem gradedSuperTrace_one_eq_trace_gamma
    (nP nM : Type*) [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM] :
    gradedSuperTrace (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ) = Matrix.trace (gradedGamma nP nM) ∧
      Matrix.trace (gradedGamma nP nM) = (Fintype.card nP : ℝ) - (Fintype.card nM : ℝ) := by
  constructor
  · simp [gradedSuperTrace]
  · simp [gradedGamma, Matrix.trace, sub_eq_add_neg]

/-- `Str(Γ) = Tr(1) = |nP| + |nM|`. -/
theorem gradedSuperTrace_gamma_eq_card_add
    (nP nM : Type*) [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM] :
    gradedSuperTrace (gradedGamma nP nM) = (Fintype.card nP : ℝ) + (Fintype.card nM : ℝ) := by
  unfold gradedSuperTrace gradedGamma
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.trace]

/-- Exact Gibbs operator rescaling under a central Weyl shift `H ↦ H + c • 1`:
`exp(-β (H + c • 1)) = exp(-β c) • exp(-β H)`. -/
theorem gibbs_weyl_shift_operator_rescale
    {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (β c : ℝ) :
    NormedSpace.exp ((-β) • (H + c • (1 : Matrix n n ℝ))) =
      Real.exp (-β * c) • NormedSpace.exp ((-β) • H) := by
  have hsplit : (-β) • (H + c • (1 : Matrix n n ℝ)) =
      (-β) • H + (-β * c) • (1 : Matrix n n ℝ) := by
    rw [smul_add, smul_smul]
  have hcomm : Commute ((-β) • H) ((-β * c) • (1 : Matrix n n ℝ)) :=
    (Commute.one_right ((-β) • H)).smul_right (-β * c)
  have hexp_scalar :
      NormedSpace.exp ((-β * c) • (1 : Matrix n n ℝ)) =
        Real.exp (-β * c) • (1 : Matrix n n ℝ) := by
    have hdiag : ((-β * c) • (1 : Matrix n n ℝ)) = Matrix.diagonal (fun _ => -β * c) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar, Matrix.mul_smul, Matrix.mul_one]

private lemma weyl_anomaly_trace_arith (β c nP nM tP tM : ℝ) :
    (-β) * (tP + c * nP) - (-β) * (tM + c * nM) =
      -β * c * (nP - nM) + ((-β) * tP - (-β) * tM) := by
  ring

private lemma chiral_anomaly_trace_arith (β c nP nM tP tM : ℝ) :
    (-β) * (tP + c * nP) - (-β) * (tM - c * nM) =
      -β * c * (nP + nM) + ((-β) * tP - (-β) * tM) := by
  ring

/-- **Weyl–Berezinian Conformal Anomaly Law:**
Under a uniform central Weyl shift `H_+ ↦ H_+ + c • 1`, `H_- ↦ H_- + c • 1`, the
graded Gibbs Berezinian rescales by `exp(-β * c * Str(1))` where `Str(1) = |nP| - |nM|`. -/
theorem weyl_berezinian_conformal_anomaly
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (H_P : Matrix nP nP ℝ) (H_M : Matrix nM nM ℝ) (β c : ℝ) :
    gradedBerezinianExp ((-β) • (H_P + c • (1 : Matrix nP nP ℝ)))
        ((-β) • (H_M + c • (1 : Matrix nM nM ℝ))) =
      Real.exp (-β * c * gradedSuperTrace (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ)) *
        gradedBerezinianExp ((-β) • H_P) ((-β) • H_M) := by
  rw [gradedBerezinianExp_eq_exp_superTrace, gradedBerezinianExp_eq_exp_superTrace,
    ← Real.exp_add]
  congr 1
  obtain ⟨h1, h2⟩ := gradedSuperTrace_one_eq_trace_gamma nP nM
  rw [h1, h2, gradedSuperTrace_fromBlocks_diag, gradedSuperTrace_fromBlocks_diag]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  exact weyl_anomaly_trace_arith β c (Fintype.card nP : ℝ) (Fintype.card nM : ℝ)
    (Matrix.trace H_P) (Matrix.trace H_M)

/-- **Balanced / SUSY Anomaly Cancellation:**
When `|nP| = |nM|`, `Str(1) = 0` and the graded Gibbs Berezinian is strictly invariant
under uniform central Weyl shifts `H ↦ H + c • 1`. -/
theorem weyl_berezinian_anomaly_vanishes_of_balanced
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_P H_M : Matrix ι ι ℝ) (β c : ℝ) :
    gradedBerezinianExp ((-β) • (H_P + c • (1 : Matrix ι ι ℝ)))
        ((-β) • (H_M + c • (1 : Matrix ι ι ℝ))) =
      gradedBerezinianExp ((-β) • H_P) ((-β) • H_M) := by
  rw [weyl_berezinian_conformal_anomaly]
  obtain ⟨h1, h2⟩ := gradedSuperTrace_one_eq_trace_gamma ι ι
  rw [h1, h2, sub_self, mul_zero, Real.exp_zero, one_mul]

/-- **Chiral Weyl-Shift Berezinian Anomaly:**
Under an axial/chiral shift `H_+ ↦ H_+ + c • 1`, `H_- ↦ H_- - c • 1`, the Berezinian
rescales by `exp(-β * c * Str(Γ))` where `Str(Γ) = |nP| + |nM|`. -/
theorem chiral_weyl_shift_berezinian_anomaly
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (H_P : Matrix nP nP ℝ) (H_M : Matrix nM nM ℝ) (β c : ℝ) :
    gradedBerezinianExp ((-β) • (H_P + c • (1 : Matrix nP nP ℝ)))
        ((-β) • (H_M - c • (1 : Matrix nM nM ℝ))) =
      Real.exp (-β * c * gradedSuperTrace (gradedGamma nP nM)) *
        gradedBerezinianExp ((-β) • H_P) ((-β) • H_M) := by
  rw [gradedBerezinianExp_eq_exp_superTrace, gradedBerezinianExp_eq_exp_superTrace,
    ← Real.exp_add, gradedSuperTrace_gamma_eq_card_add,
    gradedSuperTrace_fromBlocks_diag, gradedSuperTrace_fromBlocks_diag]
  congr 1
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one,
    smul_eq_mul]
  exact chiral_anomaly_trace_arith β c (Fintype.card nP : ℝ) (Fintype.card nM : ℝ)
    (Matrix.trace H_P) (Matrix.trace H_M)

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16 compliance). -/
theorem souriauWeyl_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-trivial unbalanced Weyl–Berezinian anomaly witness on `Fin 2 ⊕ Fin 1` with
`β = 1`, `c = 1`, showing the exact anomaly factor `Real.exp (-1) ≠ 1` on a genuine
non-diagonal `2 × 2` Hamiltonian `H_P`. -/
theorem weyl_berezinian_unbalanced_witness :
    ∃ (H_P : Matrix (Fin 2) (Fin 2) ℝ) (H_M : Matrix (Fin 1) (Fin 1) ℝ),
      gradedBerezinianExp ((-1 : ℝ) • (H_P + (1 : ℝ) • 1))
          ((-1 : ℝ) • (H_M + (1 : ℝ) • 1)) =
        Real.exp (-1) * gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) ∧
      Real.exp (-1) ≠ (1 : ℝ) ∧
      gradedBerezinianExp ((-1 : ℝ) • (H_P + (1 : ℝ) • 1))
          ((-1 : ℝ) • (H_M + (1 : ℝ) • 1)) ≠
        gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) := by
  let H_P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
  let H_M : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  have hanom :
      gradedBerezinianExp ((-1 : ℝ) • (H_P + (1 : ℝ) • 1))
          ((-1 : ℝ) • (H_M + (1 : ℝ) • 1)) =
        Real.exp (-1) * gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) := by
    have h := weyl_berezinian_conformal_anomaly H_P H_M 1 1
    obtain ⟨h1, h2⟩ := gradedSuperTrace_one_eq_trace_gamma (Fin 2) (Fin 1)
    have hnum :
        (-1 : ℝ) * 1 * ((Fintype.card (Fin 2) : ℝ) - (Fintype.card (Fin 1) : ℝ)) = -1 := by
      norm_num
    rw [h1, h2, hnum] at h
    exact h
  have hexp_ne : Real.exp (-1) ≠ (1 : ℝ) := by
    intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp, Real.log_one] at hlog
    norm_num at hlog
  refine ⟨H_P, H_M, hanom, hexp_ne, ?_⟩
  have hpos : 0 < gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) := by
    rw [gradedBerezinianExp_eq_exp_superTrace]
    exact Real.exp_pos _
  intro heq
  rw [hanom] at heq
  have hmul : (Real.exp (-1) - 1) *
      gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact heq
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact hexp_ne (sub_eq_zero.mp h0)
  · exact hpos.ne' h0

end WeylBerezinianAnomaly

/-! ## Section 4: Jaynes Legendre Duality Bridge to Souriau–Weyl Entropodynamics -/

section JaynesLegendreBridge

local instance instNormedAlgebraRatMatrixBridge {k : Type*} [Fintype k] [DecidableEq k] :
    NormedAlgebra ℚ (Matrix k k ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix k k ℝ)

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
private theorem trace_mul_modularGenerator
    (ρ : Matrix n n ℝ) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) :
    Matrix.trace (ρ * InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β) =
      ∑ a : ι, β a * Matrix.trace (ρ * 𝒪 a) := by
  unfold InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The Jaynes Gibbs state `ρ(β) = Z(β)⁻¹ • exp(-H(β))` commutes with its modular
generator `H(β) = ∑_a β_a 𝒪_a`. -/
theorem commute_jaynesGibbsState_modularGenerator
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) :
    Commute (InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
      (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β) := by
  let H := InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β
  have hcomm_neg : Commute (NormedSpace.exp (-H)) (-H) :=
    ((Commute.refl (-H)).exp_right).symm
  have hcomm_H : Commute (NormedSpace.exp (-H)) H := by
    simpa using hcomm_neg.neg_right
  exact hcomm_H.smul_left
    (InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β)⁻¹

/-- Centering the Jaynes modular generator `H(β)` at `ρ(β)` shifts by
`∑_a β_a η_a(β)`, expands as the `β`-weighted sum of Weyl-centered observables, and
satisfies the Gibbs–Duhem contact identity `Tr(ρ(β) * weylCenter ρ(β) H(β)) = 0`. -/
theorem weylCenter_modularGenerator_eq
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hZ : InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0) :
    let ρ := InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β
    let H := InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β
    weylCenter ρ H =
      H - (∑ a : ι, β a *
        InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) •
        (1 : Matrix n n ℝ) ∧
    weylCenter ρ H = ∑ a : ι, β a • weylCenter ρ (𝒪 a) ∧
    Matrix.trace (ρ * weylCenter ρ H) = 0 := by
  intro ρ H
  have htr_ρH : Matrix.trace (ρ * H) =
      ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a :=
    trace_mul_modularGenerator ρ 𝒪 β
  have h1 : weylCenter ρ H =
      H - (∑ a : ι, β a *
        InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) •
        (1 : Matrix n n ℝ) := by
    unfold weylCenter
    rw [htr_ρH]
  have h2 : weylCenter ρ H = ∑ a : ι, β a • weylCenter ρ (𝒪 a) := by
    rw [h1]
    dsimp [H, ρ]
    unfold weylCenter InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul]
  have h3 : Matrix.trace (ρ * weylCenter ρ H) = 0 :=
    trace_mul_weylCenter_eq_zero ρ H
      (InfoGeometry.Canonical.JaynesLegendreDuality.trace_jaynesGibbsState_eq_one 𝒪 β hZ)
  exact ⟨h1, h2, h3⟩

/-- First-order expectation variation `δη_a(Y) = Tr(Y * 𝒪_a)` along tangent `Y`. -/
def jaynesExpectationVariation
    (𝒪 : ι → Matrix n n ℝ) (Y : Matrix n n ℝ) (a : ι) : ℝ :=
  Matrix.trace (Y * 𝒪 a)

/-- Centered Jaynes radial score `weylCenter ρ (H(β))` generating the temperature flow. -/
def jaynesRadialScore
    (ρ : Matrix n n ℝ) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : Matrix n n ℝ :=
  weylCenter ρ (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)

/-- Jaynes radial dilatation coordinate `γ_jaynes(Y) = Tr(L_jaynes * Y) / χ_jaynes`. -/
def jaynesRadialDilatation
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (Y : Matrix n n ℝ) : ℝ :=
  Matrix.trace (jaynesRadialScore rho.densityMatrix 𝒪 β * Y) /
    densityMetricEntropo rho
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β))
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β))

/-- General first-law pairing between the centered Jaynes radial score and any
perturbation `Y` at a Jaynes Gibbs state `ρ(β)`. -/
theorem trace_jaynesRadialScore_mul_eq_first_law_general
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (Y : Matrix n n ℝ)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β) :
    Matrix.trace (jaynesRadialScore rho.densityMatrix 𝒪 β * Y) =
      ∑ a : ι, β a * (jaynesExpectationVariation 𝒪 Y a -
        Matrix.trace Y * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a) := by
  unfold jaynesRadialScore weylCenter jaynesExpectationVariation
  rw [sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hHY :
      Matrix.trace (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β * Y) =
        ∑ a : ι, β a * Matrix.trace (Y * 𝒪 a) := by
    rw [Matrix.trace_mul_comm]
    exact trace_mul_modularGenerator Y 𝒪 β
  have hρH :
      Matrix.trace (rho.densityMatrix *
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β) =
        ∑ a : ι, β a *
          InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hrho]
    exact trace_mul_modularGenerator _ 𝒪 β
  rw [hHY, hρH, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- First-law pairing on traceless perturbations (`Tr(Y) = 0`):
`Tr(L_jaynes * Y) = ∑_a β_a * δη_a(Y)`. -/
theorem trace_jaynesRadialScore_mul_eq_first_law
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (Y : Matrix n n ℝ)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (hTrY : Matrix.trace Y = 0) :
    Matrix.trace (jaynesRadialScore rho.densityMatrix 𝒪 β * Y) =
      ∑ a : ι, β a * jaynesExpectationVariation 𝒪 Y a := by
  rw [trace_jaynesRadialScore_mul_eq_first_law_general rho 𝒪 β Y hrho, hTrY]
  simp

/-- A traceless perturbation `Y` has vanishing Jaynes radial dilatation if and only if
it lies in the iso-entropic hyperplane `∑_a β_a * δη_a(Y) = 0`. -/
theorem jaynesRadialDilatation_eq_zero_iff_isoEntropic
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (Y : Matrix n n ℝ)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (hTrY : Matrix.trace Y = 0)
    (hχ : densityMetricEntropo rho
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β))
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β)) ≠ 0) :
    jaynesRadialDilatation rho 𝒪 β Y = 0 ↔
      ∑ a : ι, β a * jaynesExpectationVariation 𝒪 Y a = 0 := by
  unfold jaynesRadialDilatation
  rw [trace_jaynesRadialScore_mul_eq_first_law rho 𝒪 β Y hrho hTrY, div_eq_zero_iff]
  simp [hχ]

omit [Fintype ι] in
/-- Any Souriau coadjoint orbit tangent `[A, ρ]` annihilates the expectation variation
of every observable `𝒪_a` commuting with `ρ`. -/
theorem orbit_preserves_jaynesExpectation
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ)
    (A : Matrix n n ℝ) (a : ι)
    (hcomm : Commute rho.densityMatrix (𝒪 a)) :
    jaynesExpectationVariation 𝒪
      (A * rho.densityMatrix - rho.densityMatrix * A) a = 0 := by
  unfold jaynesExpectationVariation
  rw [sub_mul, Matrix.trace_sub]
  have hcyc :
      Matrix.trace ((A * rho.densityMatrix) * 𝒪 a) =
        Matrix.trace ((rho.densityMatrix * A) * 𝒪 a) := by
    calc
      Matrix.trace ((A * rho.densityMatrix) * 𝒪 a)
          = Matrix.trace (A * (rho.densityMatrix * 𝒪 a)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (A * (𝒪 a * rho.densityMatrix)) := by rw [hcomm.eq]
      _ = Matrix.trace ((A * 𝒪 a) * rho.densityMatrix) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (rho.densityMatrix * (A * 𝒪 a)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((rho.densityMatrix * A) * 𝒪 a) := by rw [Matrix.mul_assoc]
  rw [hcyc, sub_self]

private theorem densityMetricEntropo_smul_left
    (rho : FaithfulDensityState n) (c : ℝ) (X Y : Matrix n n ℝ) :
    densityMetricEntropo rho (c • X) Y = c * densityMetricEntropo rho X Y := by
  unfold densityMetricEntropo
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc c (X j i) (Y j i), mul_div_assoc c]

private theorem densityMetricEntropo_smul_right
    (rho : FaithfulDensityState n) (c : ℝ) (X Y : Matrix n n ℝ) :
    densityMetricEntropo rho X (c • Y) = c * densityMetricEntropo rho X Y := by
  rw [densityMetricEntropo_symm, densityMetricEntropo_smul_left, densityMetricEntropo_symm]

private theorem jaynesRadialScore_transpose
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (h𝒪_symm : ∀ a : ι, (𝒪 a)ᵀ = 𝒪 a) :
    (jaynesRadialScore rho.densityMatrix 𝒪 β)ᵀ = jaynesRadialScore rho.densityMatrix 𝒪 β := by
  unfold jaynesRadialScore weylCenter
    InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_smul, h𝒪_symm a]

/-- **Jaynes–Entropodynamic Foliation Match:**
Refines `entropodynamic_three_way_decomposition` at a Jaynes Gibbs state `ρ(β)` with
symmetric generators `(𝒪_a)ᵀ = 𝒪_a`: splits `V_iso` into the radial dilatation ray
`γ_jaynes • K_ρ(L_jaynes)` and the iso-entropic Jaynes hyperplane
`∑_a β_a * δη_a(V_iso_perp) = 0`, orthogonally in `densityMetricEntropo`, together with
the equilibrium Legendre transform identity `Tr(ρ(β) * ln ρ(β)) = -Ψ(β) - ∑_a β_a η_a(β)`. -/
theorem jaynes_entropodynamic_foliation_match
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (h𝒪_symm : ∀ a : ι, (𝒪 a)ᵀ = 𝒪 a)
    (δρ : Matrix n n ℝ)
    (hχ : densityMetricEntropo rho
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β))
      (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β)) ≠ 0) :
    ∃ A L_centralizer : Matrix n n ℝ,
      let L_iso := weylCenter rho.densityMatrix L_centralizer
      let c := Matrix.trace δρ
      let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
      let V_iso := kuboResponseOp rho L_iso
      let V_dil := kuboResponseOp rho (c • (1 : Matrix n n ℝ))
      let L_jaynes := jaynesRadialScore rho.densityMatrix 𝒪 β
      let K_jaynes := kuboResponseOp rho L_jaynes
      let γ_jaynes := jaynesRadialDilatation rho 𝒪 β V_iso
      let V_iso_perp := V_iso - γ_jaynes • K_jaynes
      Commute rho.densityMatrix L_iso ∧
      Matrix.trace (rho.densityMatrix * L_iso) = 0 ∧
      Commute rho.densityMatrix L_jaynes ∧
      Matrix.trace (rho.densityMatrix * L_jaynes) = 0 ∧
      δρ = V_orb + V_iso_perp + γ_jaynes • K_jaynes + V_dil ∧
      Matrix.trace V_iso = 0 ∧
      Matrix.trace V_iso_perp = 0 ∧
      ∑ a : ι, β a * jaynesExpectationVariation 𝒪 V_iso_perp a = 0 ∧
      densityMetricEntropo rho V_iso_perp K_jaynes = 0 ∧
      densityMetricEntropo rho V_orb K_jaynes = 0 ∧
      densityMetricEntropo rho V_dil K_jaynes = 0 ∧
      densityMetricEntropo rho V_iso V_iso =
        densityMetricEntropo rho V_iso_perp V_iso_perp +
          γ_jaynes ^ 2 * densityMetricEntropo rho K_jaynes K_jaynes ∧
      (γ_jaynes = 0 ↔ ∑ a : ι, β a * jaynesExpectationVariation 𝒪 V_iso a = 0) ∧
      (∀ a : ι, Commute rho.densityMatrix (𝒪 a) →
        jaynesExpectationVariation 𝒪 V_orb a = 0) ∧
      Matrix.trace (rho.densityMatrix *
        ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
          (1 : Matrix n n ℝ) -
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) =
        -InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β -
          ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
  obtain ⟨A, L_centralizer, hcomm_iso, hiso, hdecomp, _, _, _, _⟩ :=
    entropodynamic_three_way_decomposition rho δρ
  refine ⟨A, L_centralizer, ?_⟩
  intro L_iso c V_orb V_iso V_dil L_jaynes K_jaynes γ_jaynes V_iso_perp
  have hZ : InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := trace_densityMatrix_eq_one rho
    rw [hrho] at h1
    simp [InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  have hcomm_H : Commute rho.densityMatrix
      (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β) := by
    rw [hrho]
    exact commute_jaynesGibbsState_modularGenerator 𝒪 β
  have hcomm_jaynes : Commute rho.densityMatrix L_jaynes :=
    weylCenter_commute_of_commute hcomm_H
  have hiso_jaynes : Matrix.trace (rho.densityMatrix * L_jaynes) = 0 :=
    trace_mul_weylCenter_eq_zero rho.densityMatrix
      (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)
      (trace_densityMatrix_eq_one rho)
  have hsplit : δρ = V_orb + V_iso_perp + γ_jaynes • K_jaynes + V_dil := by
    have h1 : V_iso_perp + γ_jaynes • K_jaynes = V_iso := by
      dsimp [V_iso_perp]
      abel
    rw [add_assoc V_orb V_iso_perp (γ_jaynes • K_jaynes), h1]
    exact hdecomp
  have htr_Viso : Matrix.trace V_iso = 0 := by
    dsimp [V_iso]
    rw [kuboResponseOp_commuting_eq_mul rho hcomm_iso]
    exact hiso
  have htr_Kjaynes : Matrix.trace K_jaynes = 0 := by
    dsimp [K_jaynes]
    rw [kuboResponseOp_commuting_eq_mul rho hcomm_jaynes]
    exact hiso_jaynes
  have htr_perp : Matrix.trace V_iso_perp = 0 := by
    dsimp [V_iso_perp]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_Viso, htr_Kjaynes,
      mul_zero, sub_zero]
  have hLT : L_jaynesᵀ = L_jaynes := jaynesRadialScore_transpose rho 𝒪 β h𝒪_symm
  have htr_LK : Matrix.trace (L_jaynes * K_jaynes) =
      densityMetricEntropo rho K_jaynes K_jaynes := by
    rw [densityMetricEntropo_response rho K_jaynes L_jaynes,
      ← Matrix.trace_transpose (K_jaynesᵀ * L_jaynes),
      Matrix.transpose_mul, Matrix.transpose_transpose, hLT]
  have htr_L_perp : Matrix.trace (L_jaynes * V_iso_perp) = 0 := by
    dsimp [V_iso_perp]
    rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_LK]
    dsimp [γ_jaynes, jaynesRadialDilatation]
    rw [div_mul_cancel₀ _ hχ, sub_self]
  have hperp_hyper : ∑ a : ι, β a * jaynesExpectationVariation 𝒪 V_iso_perp a = 0 := by
    rw [← trace_jaynesRadialScore_mul_eq_first_law rho 𝒪 β V_iso_perp hrho htr_perp]
    exact htr_L_perp
  have hperp_orth : densityMetricEntropo rho V_iso_perp K_jaynes = 0 := by
    dsimp [K_jaynes]
    rw [densityMetricEntropo_response rho V_iso_perp L_jaynes,
      ← Matrix.trace_transpose (V_iso_perpᵀ * L_jaynes),
      Matrix.transpose_mul, Matrix.transpose_transpose, hLT]
    exact htr_L_perp
  have horb_orth : densityMetricEntropo rho V_orb K_jaynes = 0 :=
    densityMetricEntropo_commutator_commuting rho A L_jaynes hcomm_jaynes
  have hdil_orth : densityMetricEntropo rho V_dil K_jaynes = 0 := by
    dsimp [V_dil, K_jaynes]
    rw [densityMetricEntropo_kuboResponseOp_eq_kuboPair]
    have hlin : kuboPair rho.eigenvalues (c • (1 : Matrix n n ℝ)) L_jaynes =
        c * kuboPair rho.eigenvalues 1 L_jaynes := by
      unfold kuboPair hsPair
      simp [Finset.mul_sum, mul_assoc]
    rw [hlin, kuboPair_one_left, hiso_jaynes, mul_zero]
  have hpyth_iso :
      densityMetricEntropo rho V_iso V_iso =
        densityMetricEntropo rho V_iso_perp V_iso_perp +
          γ_jaynes ^ 2 * densityMetricEntropo rho K_jaynes K_jaynes := by
    have hViso_sum : V_iso = V_iso_perp + γ_jaynes • K_jaynes := by
      dsimp [V_iso_perp]
      abel
    have hperp_orth' : densityMetricEntropo rho K_jaynes V_iso_perp = 0 := by
      rw [densityMetricEntropo_symm]
      exact hperp_orth
    have hsmul_K :
        densityMetricEntropo rho (γ_jaynes • K_jaynes) (γ_jaynes • K_jaynes) =
          γ_jaynes ^ 2 * densityMetricEntropo rho K_jaynes K_jaynes := by
      rw [densityMetricEntropo_smul_left, densityMetricEntropo_smul_right]
      ring
    conv_lhs => rw [hViso_sum]
    rw [densityMetricEntropo_add_left, densityMetricEntropo_add_right,
      densityMetricEntropo_add_right, densityMetricEntropo_smul_right,
      densityMetricEntropo_smul_left, hperp_orth, hperp_orth', hsmul_K,
      mul_zero, add_zero, zero_add]
  have hγ_iff : γ_jaynes = 0 ↔ ∑ a : ι, β a * jaynesExpectationVariation 𝒪 V_iso a = 0 :=
    jaynesRadialDilatation_eq_zero_iff_isoEntropic rho 𝒪 β V_iso hrho htr_Viso hχ
  have horb_cons : ∀ a : ι, Commute rho.densityMatrix (𝒪 a) →
      jaynesExpectationVariation 𝒪 V_orb a = 0 :=
    fun a hcomm_a => orbit_preserves_jaynesExpectation rho 𝒪 A a hcomm_a
  have hleg :
      Matrix.trace (rho.densityMatrix *
        ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
          (1 : Matrix n n ℝ) -
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) =
        -InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β -
          ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hrho]
    exact InfoGeometry.Canonical.JaynesLegendreDuality.jaynes_equilibrium_legendre_identity
      𝒪 β hZ _ rfl
  exact ⟨hcomm_iso, hiso, hcomm_jaynes, hiso_jaynes, hsplit, htr_Viso, htr_perp,
    hperp_hyper, hperp_orth, horb_orth, hdil_orth, hpyth_iso, hγ_iff, horb_cons, hleg⟩

/-- Compatibility between `JaynesLegendreCorrespondence` (`expectation_injective` and
`fenchel_young_variational_uniqueness`) and the Jaynes Gibbs equilibrium Legendre
identity at `ρ(β)`. -/
theorem jaynes_legendre_correspondence_match
    (rho : FaithfulDensityState n) (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (J : InfoGeometry.Canonical.JaynesLegendreDuality.JaynesLegendreCorrespondence ι)
    (hrho : rho.densityMatrix =
      InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState 𝒪 β)
    (hΨ : J.Ψ β = InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β)
    (hη : J.η β = InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β) :
    Function.Injective J.η ∧
    J.dualEntropyAt β =
      Matrix.trace (rho.densityMatrix *
        ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
          (1 : Matrix n n ℝ) -
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) ∧
    (∀ β' : ι → ℝ,
      (-∑ a : ι, β' a * J.η β a) - J.Ψ β' ≤ J.dualEntropyAt β ∧
      ((-∑ a : ι, β' a * J.η β a) - J.Ψ β' = J.dualEntropyAt β ↔ β' = β)) := by
  have hZ : InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := trace_densityMatrix_eq_one rho
    rw [hrho] at h1
    simp [InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  have hleg :
      Matrix.trace (rho.densityMatrix *
        ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
          (1 : Matrix n n ℝ) -
          InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) =
        -InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β -
          ∑ a : ι, β a * InfoGeometry.Canonical.JaynesLegendreDuality.jaynesExpectation 𝒪 β a := by
    rw [hrho]
    exact InfoGeometry.Canonical.JaynesLegendreDuality.jaynes_equilibrium_legendre_identity
      𝒪 β hZ _ rfl
  have hdual :
      J.dualEntropyAt β =
        Matrix.trace (rho.densityMatrix *
          ((-InfoGeometry.Canonical.JaynesLegendreDuality.massieuPotential 𝒪 β) •
            (1 : Matrix n n ℝ) -
            InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) := by
    unfold InfoGeometry.Canonical.JaynesLegendreDuality.JaynesLegendreCorrespondence.dualEntropyAt
    rw [hΨ, hη, hleg]
  exact ⟨J.expectation_injective, hdual, J.fenchel_young_variational_uniqueness β⟩

end JaynesLegendreBridge

end InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
