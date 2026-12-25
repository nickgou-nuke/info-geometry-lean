/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Volume.ModularSurprisalKillingReadback
import InfoGeometry.OperatorAlgebra.OperatorKillingErlangenBridge
import InfoGeometry.Cocycle.MatrixDetExpTrace
import InfoGeometry.Superalgebra.DiracSchwingerZwanzigerDyonicQuantization
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
import InfoGeometry.Canonical.BKMCommutatorDikin
import InfoGeometry.Canonical.SouriauOnsagerBKMStrictPositivity
import InfoGeometry.Thermo.SouriauOnsagerBKMOperatorForms
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Audit of Modular Surprisal Killing Flows, KMS Cyclicity, DSZ Dyons, and Two-Sheet Capacitors

Audits and corrects two clusters of prose overclaims against the repository baseline:

1. **Area 1.1 — Surprisal `K = -ln ρ`, Killing Fields, and KMS Flow**:
   - Disproves the claim that `[K, K] = 0` (`lie_self`) makes `K` a Killing field or generator
     of a metric-preserving KMS flow via explicit `M₂(ℝ)` nilpotent shear counterexample
     `lie_self_counterexample_nonKilling`.
   - Disproves the claim that `IsOperatorialKillingField` for `ad_K` under the Euclidean trace
     pairing `B₁(X, Y) = Tr(Xᵀ Y)` forces `Kᵀ + K = 0` (`scalar_ad_killing_not_skew_counterexample`),
     and proves the exact iff characterization `mat2_killing_commutant_iff`:
     `IsOperatorialKillingField ω_ρ B₁ (ad_K) ↔ ⁅K, ρ⁆ = 0 ∧ ∃ c : ℝ, Kᵀ + K = c • 1`, with
     `Kᵀ + K = 0` recovered iff `Matrix.trace K = 0` is additionally imposed.
   - Proves the faithfulness / positivity obstruction `singular_density_not_faithful_and_no_log`:
     rank-1 `ρ₀ = !![1, 0; 0, 0]` is non-faithful and admits no `K` with `NormedSpace.exp (-K) = ρ₀`.
   - Proves the finite positive-state KMS imaginary-time cyclicity theorem
     `diag_faithful_kms_trace_identity` on `Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ`.

2. **Area 1.2 — DSZ Dyons on `ℂP¹` and Balanced Two-Sheet Capacitors**:
   - Exhibits `dsz_fractional_holonomy_obstruction` (`Ω_DSZ = 1/2` breaks `U(1)` single-valuedness
     `exp(2π i Ω) = 1`) alongside `dsz_integrality_iff_trivial_holonomy` and invariance under
     `DyonCharge.wittenShift`.
   - Exhibits `uncompensated_single_sheet_flux_obstruction` on `ℂP¹` (non-neutral monopole charges
     require compensating residue at `∞`) and proves `balanced_twin_sheet_residue_zero_and_sheet_antisym`,
     antipodal `stereoS2` inversion on `MajoranaSpinCoherentVietaBridge.stereoS2`, contour-integral
     vanishing for balanced twin sheets, sheet-swap antisymmetry, and Gibbs/KL nonnegativity.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Volume.SurprisalKillingAndTwoSheetDyonAudit

open scoped BigOperators Matrix Matrix.Norms.Operator
open Complex Matrix
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Superalgebra.DSZDyons
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy

/-! ### OpenGauss Matrix-Carrier Non-Commutativity Witnesses -/

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_mul_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit non-commutativity witness for `Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ`. -/
theorem mat_add_two_real_mul_noncommutative (m : ℕ) :
    ∃ A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ => M 0 0) h
  have hAB : (A * B) 0 0 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (1 : Fin (m + 2))]
    · simp [A, B]
    · intro k _ hk
      simp [A, B, hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ 1))
  have hBA : (B * A) 0 0 = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [A, B]
  rw [hAB, hBA] at h00
  norm_num at h00

/-! ### Section 1 (Area 1.1): Surprisal `K = -ln ρ`, Killing Fields, and KMS Flow -/

section SurprisalKillingAndKMS

attribute [local instance] LieRing.ofAssociativeRing

/-- Counterexample 1: `[K, K] = 0` (`lie_self`) holds for the nilpotent shear `N = !![0, 1; 0, 0]`,
yet `N` is nilpotent (`N * N = 0`), fails `Nᵀ * 1 + 1 * N = 0`, has non-central symmetric part
`Nᵀ + N`, and does not commute with `diag(1, -1)`. -/
theorem lie_self_counterexample_nonKilling :
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    ⁅N, N⁆ = 0 ∧
      N * N = 0 ∧
      Nᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) * N ≠ 0 ∧
      ⁅Nᵀ + N, H⁆ ≠ 0 ∧
      ⁅N, H⁆ ≠ 0 := by
  intro N H
  refine ⟨lie_self N, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [N, Matrix.transpose_apply] at h01
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    change ((Nᵀ + N) * H - H * (Nᵀ + N)) 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 at h01
    simp only [N, H, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.zero_apply] at h01
    norm_num at h01
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    change (N * H - H * N) 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 at h01
    norm_num [N, H, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Inner adjoint derivation `ad_K(X) = K * X - X * K` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def mat2Ad (K : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  toFun X := K * X - X * K
  map_add' X Y := by noncomm_ring
  map_smul' r X := by
    simp only [RingHom.id_apply, smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- State linear functional `ω_ρ(X) = Tr(ρ * X)` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def mat2TraceState (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X := Matrix.trace (ρ * X)
  map_add' X Y := by rw [mul_add, Matrix.trace_add]
  map_smul' r X := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

/-- Euclidean trace bilinear pairing `B₁(X, Y) = Tr(Xᵀ * Y)` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def mat2EuclidBilin : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => Matrix.trace (Xᵀ * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r Y => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul] }
  map_add' X₁ X₂ := by
    ext Y
    simp [Matrix.transpose_add, add_mul, Matrix.trace_add]
  map_smul' r X := by
    ext Y
    simp [Matrix.transpose_smul, Matrix.trace_smul, smul_eq_mul]

private lemma mat2Ad_isLeibniz (K : Matrix (Fin 2) (Fin 2) ℝ) :
    InfoGeometry.Algebra.NonAssocDerivation.IsLeibniz ℝ (Matrix (Fin 2) (Fin 2) ℝ)
      (mat2Ad K) := by
  intro X Y
  change K * (X * Y) - (X * Y) * K =
    (K * X - X * K) * Y + X * (K * Y - Y * K)
  noncomm_ring

private lemma mat2_trace_mul_transpose_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (M * Mᵀ) = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hsum : (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 = 0 := by
      calc (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2
          = Matrix.trace (M * Mᵀ) := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_two]
              ring
        _ = 0 := h
    have h00 : M 0 0 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
    have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
    have h10 : M 1 0 = 0 := by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 1)]
    have h11 : M 1 1 = 0 := by nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · intro h
    rw [h, Matrix.zero_mul, Matrix.trace_zero]

private lemma mat2_center_iff_scalar (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, S * Y - Y * S = 0) ↔
      ∃ c : ℝ, S = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro hcomm
    have hE00 := hcomm !![1, 0; 0, 0]
    have hE01 := hcomm !![0, 1; 0, 0]
    have h01_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hE00
    have h10_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hE00
    have hdiag_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hE01
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply]
      at h01_eq h10_eq hdiag_eq
    norm_num at h01_eq h10_eq hdiag_eq
    refine ⟨S 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using h01_eq
    · simpa using neg_eq_zero.mp (by linarith : -S 1 0 = 0)
    · simpa using (by linarith : S 1 1 = S 0 0)
  · rintro ⟨c, rfl⟩ Y
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma mat2TraceState_ad_eq (ρ K X : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2TraceState ρ (mat2Ad K X) = -Matrix.trace (⁅K, ρ⁆ * X) := by
  change Matrix.trace (ρ * (K * X - X * K)) = -Matrix.trace ((K * ρ - ρ * K) * X)
  have hcyc : Matrix.trace (ρ * (X * K)) = Matrix.trace ((K * ρ) * X) := by
    rw [← mul_assoc, Matrix.trace_mul_comm (ρ * X) K, mul_assoc]
  rw [mul_sub, Matrix.trace_sub, hcyc, sub_mul, Matrix.trace_sub]
  rw [← mul_assoc]
  ring

private lemma mat2EuclidBilin_ad_skew_eq (K X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2EuclidBilin (mat2Ad K X) Y + mat2EuclidBilin X (mat2Ad K Y) =
      Matrix.trace (Xᵀ * ((Kᵀ + K) * Y - Y * (Kᵀ + K))) := by
  change Matrix.trace ((K * X - X * K)ᵀ * Y) + Matrix.trace (Xᵀ * (K * Y - Y * K)) =
    Matrix.trace (Xᵀ * ((Kᵀ + K) * Y - Y * (Kᵀ + K)))
  have h1 : Matrix.trace ((Kᵀ * (Xᵀ * Y))) = Matrix.trace (Xᵀ * (Y * Kᵀ)) := by
    rw [Matrix.trace_mul_comm Kᵀ (Xᵀ * Y), mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, Matrix.trace_sub]
  rw [mul_sub, Matrix.trace_sub]
  rw [mul_assoc Xᵀ Kᵀ Y, mul_assoc Kᵀ Xᵀ Y, h1]
  simp only [add_mul, mul_add, mul_sub, Matrix.trace_sub, Matrix.trace_add]
  ring

/-- Exact characterization of `IsOperatorialKillingField` for the inner derivation `ad_K` on
`M₂(ℝ)` with state `ω_ρ(X) = Tr(ρ X)` and Euclidean trace metric `B₁(X, Y) = Tr(Xᵀ Y)`:
1. `ad_K` is an operatorial Killing field iff `[K, ρ] = 0` AND `Kᵀ + K` is central (`c • 1`).
2. `Kᵀ + K = 0` holds iff `ad_K` is Killing AND `Tr(K) = 0`. -/
theorem mat2_killing_commutant_iff (ρ K : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) ↔
      ⁅K, ρ⁆ = 0 ∧ ∃ c : ℝ, Kᵀ + K = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ((IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) ∧
        Matrix.trace K = 0) ↔
      ⁅K, ρ⁆ = 0 ∧ Kᵀ + K = 0) := by
  have h1 :
      IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) ↔
        ⁅K, ρ⁆ = 0 ∧ ∃ c : ℝ, Kᵀ + K = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    constructor
    · rintro ⟨_, hω, hB⟩
      refine ⟨?_, ?_⟩
      · have h0 := hω ⁅K, ρ⁆ᵀ
        rw [mat2TraceState_ad_eq] at h0
        have htr : Matrix.trace (⁅K, ρ⁆ * ⁅K, ρ⁆ᵀ) = 0 := neg_eq_zero.mp h0
        exact (mat2_trace_mul_transpose_eq_zero_iff ⁅K, ρ⁆).mp htr
      · rw [← mat2_center_iff_scalar]
        intro Y
        let M : Matrix (Fin 2) (Fin 2) ℝ := (Kᵀ + K) * Y - Y * (Kᵀ + K)
        have h0 := hB M Y
        rw [mat2EuclidBilin_ad_skew_eq] at h0
        have hcyc : Matrix.trace (M * Mᵀ) = 0 := by
          rw [Matrix.trace_mul_comm]
          exact h0
        exact (mat2_trace_mul_transpose_eq_zero_iff M).mp hcyc
    · rintro ⟨hcomm, hc⟩
      refine ⟨mat2Ad_isLeibniz K, ?_, ?_⟩
      · intro X
        rw [mat2TraceState_ad_eq, hcomm, Matrix.zero_mul, Matrix.trace_zero, neg_zero]
      · intro X Y
        rw [mat2EuclidBilin_ad_skew_eq]
        have hzero : (Kᵀ + K) * Y - Y * (Kᵀ + K) = 0 :=
          (mat2_center_iff_scalar (Kᵀ + K)).mpr hc Y
        rw [hzero, Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨hK, htr⟩
    rcases h1.mp hK with ⟨hcomm, ⟨c, hc⟩⟩
    refine ⟨hcomm, ?_⟩
    have htrS : Matrix.trace (Kᵀ + K) = 0 := by
      rw [Matrix.trace_add, Matrix.trace_transpose, htr, add_zero]
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htrS
    have hc0 : c = 0 := by
      simp only [smul_eq_mul, Nat.cast_ofNat] at htrS
      linarith
    rw [hc, hc0, zero_smul]
  · rintro ⟨hcomm, hskew⟩
    refine ⟨h1.mpr ⟨hcomm, ⟨0, by simpa using hskew⟩⟩, ?_⟩
    have htrS : Matrix.trace (Kᵀ + K) = 0 := by rw [hskew, Matrix.trace_zero]
    rw [Matrix.trace_add, Matrix.trace_transpose] at htrS
    linarith

/-- Cyclic trace bilinear pairing `τ(X, Y) = Tr(X * Y)` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def mat2CyclicTraceBilin :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r Y => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul] }
  map_add' X₁ X₂ := by
    ext Y
    simp [add_mul, Matrix.trace_add]
  map_smul' r X := by
    ext Y
    simp [Matrix.trace_smul, smul_eq_mul]

/-- Under the cyclic trace pairing `τ(X * Y) := Matrix.trace (X * Y)`, `mat2Ad K` is
skew-symmetric for EVERY `K : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_cyclic_trace_ad_killing (K X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2CyclicTraceBilin (mat2Ad K X) Y + mat2CyclicTraceBilin X (mat2Ad K Y) = 0 := by
  change Matrix.trace ((K * X - X * K) * Y) + Matrix.trace (X * (K * Y - Y * K)) = 0
  have hcyc : Matrix.trace (K * (X * Y)) = Matrix.trace ((X * Y) * K) :=
    Matrix.trace_mul_comm K (X * Y)
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  simp only [mul_assoc]
  rw [hcyc]
  simp only [mul_assoc]
  abel

/-- For symmetric `Kᵀ = K`, `mat2Ad K` is an operatorial Killing field for the Euclidean trace
metric `B₁(X, Y) = Tr(Xᵀ Y)` and state `ω_ρ` iff `K` is central (`K = c • 1`). -/
theorem mat2_symmetric_ad_killing_iff_central (ρ K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : Kᵀ = K) :
    IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) ↔
      ∃ c : ℝ, K = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [(mat2_killing_commutant_iff ρ K).1]
  constructor
  · rintro ⟨_, ⟨c, hc⟩⟩
    rw [hK, ← two_smul ℝ K] at hc
    refine ⟨c / 2, ?_⟩
    calc
      K = ((1 / 2 : ℝ) * 2) • K := by norm_num
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • K) := by rw [smul_smul]
      _ = (1 / 2 : ℝ) • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hc]
      _ = (c / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [smul_smul]
            congr 1
            rw [one_div, inv_mul_eq_div]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ⟨2 * c, ?_⟩⟩
    · show (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ρ -
          ρ * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    · simp only [Matrix.transpose_smul, Matrix.transpose_one]
      rw [← two_smul ℝ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)), smul_smul]

section BKMUnitaryAndHermitianKilling

open SouriauOnsagerBKM
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix

private lemma faithfulDensityOperator_commute_rpow {n : ℕ}
    (D : FaithfulDensityOperator n) (K : FiniteOperatorAlgebra n)
    (hcomm : Commute K D.rho) (s : ℝ) :
    Commute K (D.rpow s) := by
  have h1 : Commute D.rho K := hcomm.symm
  have h2 : Commute (star D.rho) K := by
    rw [D.strictlyPositive.isSelfAdjoint.star_eq]
    exact h1
  unfold FaithfulDensityOperator.rpow CFC.rpow
  rw [cfc_nnreal_eq_real (fun x : NNReal => x ^ s) D.rho D.strictlyPositive.nonneg]
  exact (Commute.cfc h1 h2 _).symm

private lemma commute_all_iff_real_scalar {n : ℕ}
    (K : FiniteOperatorAlgebra n) (hK : star K = K) :
    (∀ Y : FiniteOperatorAlgebra n, Commute K Y) ↔
      ∃ c : ℝ, K = c • (1 : FiniteOperatorAlgebra n) := by
  constructor
  · intro hcomm
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, ?_⟩
      rw [zero_smul]
      exact Subsingleton.elim K 0
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let i0 : Fin n := ⟨0, hpos⟩
      let M : Matrix (Fin n) (Fin n) ℂ := matrixOfOp K
      have hMcomm : ∀ N : Matrix (Fin n) (Fin n) ℂ, M * N = N * M := by
        intro N
        have hc := (hcomm (matrixOp N)).eq
        change K.comp (matrixOp N) = (matrixOp N).comp K at hc
        have hm := congrArg matrixOfOp hc
        simpa [M, matrixOfOp_comp, matrixOfOp_matrixOp] using hm
      have hdiag : ∀ i : Fin n, M i i = M i0 i0 := by
        intro i
        let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i0 1
        have hE := congrArg (fun A => A i i0) (hMcomm E)
        simpa [E, Matrix.mul_apply, Matrix.single] using hE
      have hoff : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
        intro i j hij
        let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single j j 1
        have hE := congrArg (fun A => A i j) (hMcomm E)
        simpa [E, Matrix.mul_apply, Matrix.single, hij.symm] using hE
      have hstarM : Mᴴ = M := by
        have hs := congrArg matrixOfOp hK
        change matrixOfOp (ContinuousLinearMap.adjoint K) = matrixOfOp K at hs
        simpa [M, matrixOfOp_adjoint] using hs
      have him : (M i0 i0).im = 0 := by
        have h0 := congrArg (fun A => A i0 i0) hstarM
        have him0 := congrArg Complex.im h0
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him0
        linarith
      refine ⟨(M i0 i0).re, ?_⟩
      apply matrixOfOp_injective
      rw [matrixOfOp_real_smul]
      have hm1 : matrixOfOp (1 : FiniteOperatorAlgebra n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
        unfold matrixOfOp
        change LinearMap.toMatrix (ketBasis (Fin n)) (ketBasis (Fin n)) LinearMap.id = 1
        exact LinearMap.toMatrix_id (ketBasis (Fin n))
      rw [hm1]
      ext i j
      by_cases hij : i = j
      · subst hij
        change M i i = (((M i0 i0).re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i i
        rw [hdiag i]
        simp [Complex.ext_iff, him]
      · change M i j = (((M i0 i0).re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j
        rw [hoff i j hij]
        simp [hij]
  · rintro ⟨c, rfl⟩ Y
    change (c • (1 : FiniteOperatorAlgebra n)).comp Y =
      Y.comp (c • (1 : FiniteOperatorAlgebra n))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    change c • ((1 : FiniteOperatorAlgebra n) * Y) =
      c • (Y * (1 : FiniteOperatorAlgebra n))
    rw [one_mul, mul_one]

private lemma star_unitary_commutator {n : ℕ}
    (K X : FiniteOperatorAlgebra n) (hK : star K = K) :
    star (Complex.I • (K * X - X * K)) = Complex.I • (K * star X - star X * K) := by
  rw [star_smul, Complex.star_def, Complex.conj_I, star_sub (K * X) (X * K),
    StarMul.star_mul K X, StarMul.star_mul X K, hK]
  have hneg : (-Complex.I) • (star X * K - K * star X) =
      -(Complex.I • (star X * K - K * star X)) :=
    neg_smul Complex.I (star X * K - K * star X)
  rw [hneg, ← smul_neg Complex.I (star X * K - K * star X), neg_sub]

private lemma star_hermitian_commutator {n : ℕ}
    (K X : FiniteOperatorAlgebra n) (hK : star K = K) :
    star (K * X - X * K) = -(K * star X - star X * K) := by
  rw [star_sub (K * X) (X * K), StarMul.star_mul K X, StarMul.star_mul X K, hK, neg_sub]

private lemma kuboMoriIntegrand_unitary_ad_skew {n : ℕ}
    (D : FaithfulDensityOperator n)
    (K : FiniteOperatorAlgebra n) (hK : star K = K) (hcomm : Commute K D.rho)
    (X Y : FiniteOperatorAlgebra n) (s : ℝ) :
    D.kuboMoriIntegrand (Complex.I • (K * X - X * K)) Y s +
      D.kuboMoriIntegrand X (Complex.I • (K * Y - Y * K)) s = 0 := by
  unfold FaithfulDensityOperator.kuboMoriIntegrand
  rw [star_unitary_commutator K X hK]
  have hcs := (faithfulDensityOperator_commute_rpow D K hcomm s).eq
  have hc1s := (faithfulDensityOperator_commute_rpow D K hcomm (1 - s)).eq
  set R₁ := D.rpow s
  set R₂ := D.rpow (1 - s)
  have h1 : R₁ * (Complex.I • (K * star X - star X * K)) * R₂ * Y =
      Complex.I • ((K * (R₁ * star X * R₂ * Y)) - (R₁ * star X * R₂) * K * Y) := by
    change ((R₁.comp (Complex.I • (K * star X - star X * K))).comp R₂).comp Y = _
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]
    congr 1
    change R₁ * (K * star X - star X * K) * R₂ * Y = _
    simp only [sub_mul, mul_sub, mul_assoc]
    rw [← mul_assoc R₁ K, ← hcs, ← mul_assoc K R₂ Y, hc1s]
    simp only [mul_assoc]
  have h2 : R₁ * star X * R₂ * (Complex.I • (K * Y - Y * K)) =
      Complex.I • ((R₁ * star X * R₂) * K * Y - (R₁ * star X * R₂ * Y) * K) := by
    change (R₁ * star X * R₂).comp (Complex.I • (K * Y - Y * K)) = _
    rw [ContinuousLinearMap.comp_smul]
    congr 1
    change R₁ * star X * R₂ * (K * Y - Y * K) = _
    simp only [mul_sub, mul_assoc]
  rw [h1, h2]
  change finiteOperatorTraceLinear n (Complex.I • _) +
      finiteOperatorTraceLinear n (Complex.I • _) = 0
  rw [map_smul, map_smul, ← smul_add, ← map_add]
  have hsum : (K * (R₁ * star X * R₂ * Y) - (R₁ * star X * R₂) * K * Y) +
      ((R₁ * star X * R₂) * K * Y - (R₁ * star X * R₂ * Y) * K) =
      K * (R₁ * star X * R₂ * Y) - (R₁ * star X * R₂ * Y) * K := by
    abel
  rw [hsum, finiteOperatorTraceLinear_apply,
    show finiteOperatorTrace (K * (R₁ * star X * R₂ * Y) - (R₁ * star X * R₂ * Y) * K) =
      finiteOperatorTraceLinear n (K * (R₁ * star X * R₂ * Y) - (R₁ * star X * R₂ * Y) * K)
      from rfl,
    map_sub, finiteOperatorTraceLinear_apply, finiteOperatorTraceLinear_apply,
    finiteOperatorTrace_mul_comm, sub_self, smul_zero]

private lemma kuboMoriIntegrand_hermitian_ad_symm {n : ℕ}
    (D : FaithfulDensityOperator n)
    (K : FiniteOperatorAlgebra n) (hK : star K = K) (hcomm : Commute K D.rho)
    (X Y : FiniteOperatorAlgebra n) (s : ℝ) :
    D.kuboMoriIntegrand (K * X - X * K) Y s =
      D.kuboMoriIntegrand X (K * Y - Y * K) s := by
  unfold FaithfulDensityOperator.kuboMoriIntegrand
  rw [star_hermitian_commutator K X hK]
  have hcs := (faithfulDensityOperator_commute_rpow D K hcomm s).eq
  have hc1s := (faithfulDensityOperator_commute_rpow D K hcomm (1 - s)).eq
  set R₁ := D.rpow s
  set R₂ := D.rpow (1 - s)
  have hLHS : R₁ * (-(K * star X - star X * K)) * R₂ * Y =
      (R₁ * star X * R₂) * K * Y - K * (R₁ * star X * R₂ * Y) := by
    rw [mul_neg R₁ (K * star X - star X * K), neg_mul _ R₂, neg_mul _ Y]
    simp only [sub_mul, mul_sub, mul_assoc]
    rw [neg_sub, ← mul_assoc K R₂ Y, hc1s, mul_assoc R₂ K Y, ← mul_assoc R₁ K, ← hcs]
    simp only [mul_assoc]
  have hRHS : R₁ * star X * R₂ * (K * Y - Y * K) =
      (R₁ * star X * R₂) * K * Y - (R₁ * star X * R₂ * Y) * K := by
    simp only [mul_sub, mul_assoc]
  rw [hLHS, hRHS]
  change finiteOperatorTraceLinear n _ = finiteOperatorTraceLinear n _
  rw [map_sub, map_sub, finiteOperatorTraceLinear_apply, finiteOperatorTraceLinear_apply,
    finiteOperatorTraceLinear_apply, finiteOperatorTrace_mul_comm K (R₁ * star X * R₂ * Y)]

/-- Exact unitary vs. Hermitian modular derivation Killing dichotomy in both the complex
Hilbert–Schmidt inner product and the BKM / Kubo–Mori Fisher metric `D.bkmRealBilinForm`:
for any faithful density operator `D : FaithfulDensityOperator n` and self-adjoint `K` (`star K = K`)
commuting with `D.rho`:
1. The unitary modular derivation `X ↦ i (K X - X K)` is skew-symmetric for the complex
   Hilbert–Schmidt pairing `Tr(Xᴴ Y)` and its real part;
2. The unitary modular derivation `X ↦ i (K X - X K)` is skew-symmetric for `D.bkmRealBilinForm`;
3. The un-rotated Hermitian derivation `ad_K(X) = K X - X K` satisfies
   `g_BKM(ad_K X, Y) + g_BKM(X, ad_K Y) = 2 * g_BKM(X, ad_K Y)`;
4. Consequently, un-rotated `ad_K` is `g_BKM`-Killing iff `K` commutes with every operator,
   equivalently iff `K = c • 1` is a real scalar multiple of the identity. -/
theorem unitary_modular_hs_and_bkm_killing {n : ℕ}
    (D : FaithfulDensityOperator n)
    (hpow : Continuous D.rpow)
    (K : FiniteOperatorAlgebra n)
    (hK : star K = K)
    (hcomm : Commute K D.rho) :
    (∀ X Y : FiniteOperatorAlgebra n,
      finiteOperatorTrace (star (Complex.I • (K * X - X * K)) * Y) +
        finiteOperatorTrace (star X * (Complex.I • (K * Y - Y * K))) = 0) ∧
    (∀ X Y : FiniteOperatorAlgebra n,
      (finiteOperatorTrace (star (Complex.I • (K * X - X * K)) * Y)).re +
        (finiteOperatorTrace (star X * (Complex.I • (K * Y - Y * K)))).re = 0) ∧
    (∀ X Y : FiniteOperatorAlgebra n,
      D.bkmRealBilinForm hpow (Complex.I • (K * X - X * K)) Y +
        D.bkmRealBilinForm hpow X (Complex.I • (K * Y - Y * K)) = 0) ∧
    (∀ X Y : FiniteOperatorAlgebra n,
      D.bkmRealBilinForm hpow (K * X - X * K) Y +
        D.bkmRealBilinForm hpow X (K * Y - Y * K) =
        2 * D.bkmRealBilinForm hpow X (K * Y - Y * K)) ∧
    ((∀ X Y : FiniteOperatorAlgebra n,
        D.bkmRealBilinForm hpow (K * X - X * K) Y +
          D.bkmRealBilinForm hpow X (K * Y - Y * K) = 0) ↔
      (∀ Y : FiniteOperatorAlgebra n, Commute K Y)) ∧
    ((∀ X Y : FiniteOperatorAlgebra n,
        D.bkmRealBilinForm hpow (K * X - X * K) Y +
          D.bkmRealBilinForm hpow X (K * Y - Y * K) = 0) ↔
      ∃ c : ℝ, K = c • (1 : FiniteOperatorAlgebra n)) := by
  have hhs :
      ∀ X Y : FiniteOperatorAlgebra n,
        finiteOperatorTrace (star (Complex.I • (K * X - X * K)) * Y) +
          finiteOperatorTrace (star X * (Complex.I • (K * Y - Y * K))) = 0 := by
    intro X Y
    rw [star_unitary_commutator K X hK]
    change finiteOperatorTraceLinear n ((Complex.I • (K * star X - star X * K)).comp Y) +
        finiteOperatorTraceLinear n ((star X).comp (Complex.I • (K * Y - Y * K))) = 0
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul, map_smul,
      ← smul_add, ← map_add]
    have hsum : (K * star X - star X * K) * Y + star X * (K * Y - Y * K) =
        K * (star X * Y) - (star X * Y) * K := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [show (K * star X - star X * K).comp Y + (star X).comp (K * Y - Y * K) =
        K * (star X * Y) - (star X * Y) * K from hsum]
    rw [finiteOperatorTraceLinear_apply,
      show finiteOperatorTrace (K * (star X * Y) - (star X * Y) * K) =
        finiteOperatorTraceLinear n (K * (star X * Y) - (star X * Y) * K) from rfl,
      map_sub, finiteOperatorTraceLinear_apply, finiteOperatorTraceLinear_apply,
      finiteOperatorTrace_mul_comm, sub_self, smul_zero]
  have hhs_re :
      ∀ X Y : FiniteOperatorAlgebra n,
        (finiteOperatorTrace (star (Complex.I • (K * X - X * K)) * Y)).re +
          (finiteOperatorTrace (star X * (Complex.I • (K * Y - Y * K)))).re = 0 := by
    intro X Y
    rw [← Complex.add_re, hhs X Y, Complex.zero_re]
  have hbkm_unitary :
      ∀ X Y : FiniteOperatorAlgebra n,
        D.bkmRealBilinForm hpow (Complex.I • (K * X - X * K)) Y +
          D.bkmRealBilinForm hpow X (Complex.I • (K * Y - Y * K)) = 0 := by
    intro X Y
    rw [FaithfulDensityOperator.bkmRealBilinForm_apply,
      FaithfulDensityOperator.bkmRealBilinForm_apply, ← Complex.add_re]
    have hint1 : IntervalIntegrable
        (D.kuboMoriIntegrand (Complex.I • (K * X - X * K)) Y) MeasureTheory.volume 0 1 :=
      (D.continuous_kuboMoriIntegrand_of_continuous_rpow _ _ hpow).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (D.kuboMoriIntegrand X (Complex.I • (K * Y - Y * K))) MeasureTheory.volume 0 1 :=
      (D.continuous_kuboMoriIntegrand_of_continuous_rpow _ _ hpow).intervalIntegrable 0 1
    have hpair :
        D.kuboMoriPairing (Complex.I • (K * X - X * K)) Y +
          D.kuboMoriPairing X (Complex.I • (K * Y - Y * K)) = 0 := by
      unfold FaithfulDensityOperator.kuboMoriPairing
      rw [← intervalIntegral.integral_add hint1 hint2]
      have hfun : (fun s =>
          D.kuboMoriIntegrand (Complex.I • (K * X - X * K)) Y s +
            D.kuboMoriIntegrand X (Complex.I • (K * Y - Y * K)) s) = fun _ => (0 : ℂ) := by
        ext s
        exact kuboMoriIntegrand_unitary_ad_skew D K hK hcomm X Y s
      rw [hfun, intervalIntegral.integral_zero]
    rw [hpair, Complex.zero_re]
  have hbkm_herm :
      ∀ X Y : FiniteOperatorAlgebra n,
        D.bkmRealBilinForm hpow (K * X - X * K) Y +
          D.bkmRealBilinForm hpow X (K * Y - Y * K) =
          2 * D.bkmRealBilinForm hpow X (K * Y - Y * K) := by
    intro X Y
    rw [FaithfulDensityOperator.bkmRealBilinForm_apply,
      FaithfulDensityOperator.bkmRealBilinForm_apply]
    have hpair :
        D.kuboMoriPairing (K * X - X * K) Y =
          D.kuboMoriPairing X (K * Y - Y * K) := by
      unfold FaithfulDensityOperator.kuboMoriPairing
      apply intervalIntegral.integral_congr
      intro s _
      exact kuboMoriIntegrand_hermitian_ad_symm D K hK hcomm X Y s
    rw [hpair]
    ring
  have hiff_comm :
      (∀ X Y : FiniteOperatorAlgebra n,
          D.bkmRealBilinForm hpow (K * X - X * K) Y +
            D.bkmRealBilinForm hpow X (K * Y - Y * K) = 0) ↔
        (∀ Y : FiniteOperatorAlgebra n, Commute K Y) := by
    constructor
    · intro hzero Y
      have h2 := hzero (K * Y - Y * K) Y
      rw [hbkm_herm] at h2
      have hdiag : D.bkmRealBilinForm hpow (K * Y - Y * K) (K * Y - Y * K) = 0 := by
        linarith
      have hsub : K * Y - Y * K = 0 := by
        by_contra hne
        have hpos := (D.bkmRealBilinForm_self_pos_iff hpow (K * Y - Y * K)).mpr hne
        linarith
      exact sub_eq_zero.mp hsub
    · intro hc X Y
      have hX : K * X - X * K = 0 := sub_eq_zero.mpr (hc X).eq
      have hY : K * Y - Y * K = 0 := sub_eq_zero.mpr (hc Y).eq
      rw [hX, hY]
      simp only [map_zero, LinearMap.zero_apply, add_zero]
  have hiff_scalar :
      (∀ X Y : FiniteOperatorAlgebra n,
          D.bkmRealBilinForm hpow (K * X - X * K) Y +
            D.bkmRealBilinForm hpow X (K * Y - Y * K) = 0) ↔
        ∃ c : ℝ, K = c • (1 : FiniteOperatorAlgebra n) :=
    hiff_comm.trans (commute_all_iff_real_scalar K hK)
  exact ⟨hhs, hhs_re, hbkm_unitary, hbkm_herm, hiff_comm, hiff_scalar⟩

end BKMUnitaryAndHermitianKilling

/-- Counterexample 2: scalar `K = 1 • 1` satisfies `ad_K = 0` and `IsOperatorialKillingField`
for every state `ρ`, yet `Kᵀ + K = 2 • 1 ≠ 0`. -/
theorem scalar_ad_killing_not_skew_counterexample (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    mat2Ad K = 0 ∧
      IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) ∧
      Kᵀ + K ≠ 0 := by
  intro K
  have hAd0 : mat2Ad K = 0 := by
    ext X i j
    simp [mat2Ad, K]
  have hKill : IsOperatorialKillingField (mat2TraceState ρ) mat2EuclidBilin (mat2Ad K) := by
    rw [(mat2_killing_commutant_iff ρ K).1]
    refine ⟨?_, ⟨2, ?_⟩⟩
    · change K * ρ - ρ * K = 0
      simp [K]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [K] <;> norm_num
  refine ⟨hAd0, hKill, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [K] at h00

/-- Counterexample 3 (positivity/faithfulness obstruction): the singular rank-1 density
`ρ₀ = !![1, 0; 0, 0]` has `det ρ₀ = 0`, fails faithfulness (`∃ A ≠ 0, Tr(ρ₀ Aᵀ A) = 0`),
and admits NO matrix `K` with `NormedSpace.exp (-K) = ρ₀`. -/
theorem singular_density_not_faithful_and_no_log :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    ρ₀.det = 0 ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ≠ 0 ∧ Matrix.trace (ρ₀ * (Aᵀ * A)) = 0) ∧
      ¬ ∃ K : Matrix (Fin 2) (Fin 2) ℝ, NormedSpace.exp (-K) = ρ₀ := by
  intro ρ₀
  refine ⟨?_, ?_, ?_⟩
  · simp [ρ₀, Matrix.det_fin_two]
  · refine ⟨!![0, 0; 0, 1], ?_, ?_⟩
    · intro h
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
      norm_num at h11
    · simp [ρ₀, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨K, hK⟩
    have hunit : IsUnit ρ₀ := hK ▸ NormedSpace.isUnit_exp (-K)
    have hdet_unit : IsUnit ρ₀.det := (Matrix.isUnit_iff_isUnit_det ρ₀).mp hunit
    have hdet_zero : ρ₀.det = 0 := by simp [ρ₀, Matrix.det_fin_two]
    rw [hdet_zero] at hdet_unit
    exact not_isUnit_zero hdet_unit

/-- Positive theorem: for any strictly positive diagonal state `ρ = diag(p)` (`∀ i, 0 < p i`)
on `Fin (m + 2)` with `K = diag(i ↦ -log (p i))` and `D(t) = diag(i ↦ exp (t * K i i))`,
we have `ρ = D (-1)` and exact finite-dimensional KMS trace cyclicity
`Tr(ρ A (D(t) B D(-t))) = Tr(ρ (D(t+1) B D(-(t+1))) A)`. -/
theorem diag_faithful_kms_trace_identity {m : ℕ} (p : Fin (m + 2) → ℝ) (hp : ∀ i, 0 < p i) :
    let K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal fun i => -Real.log (p i)
    let D : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      fun t => Matrix.diagonal fun i => Real.exp (t * K i i)
    let ρ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal p
    ρ = D (-1) ∧
      (∀ t s : ℝ, D t * D s = D (t + s)) ∧
      (∀ (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (t : ℝ),
        Matrix.trace (ρ * A * (D t * B * D (-t))) =
          Matrix.trace (ρ * (D (t + 1) * B * D (-(t + 1))) * A)) := by
  intro K D ρ
  have hρ : ρ = D (-1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [ρ, D, K, Matrix.diagonal_apply_eq, neg_one_mul, neg_neg]
      exact (Real.exp_log (hp i)).symm
    · simp [ρ, D, hij]
  have hmul : ∀ t s : ℝ, D t * D s = D (t + s) := by
    intro t s
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← Real.exp_add, add_mul]
  refine ⟨hρ, hmul, ?_⟩
  intro A B t
  rw [hρ]
  have hL : D (-1) * D (t + 1) = D t := by
    rw [hmul]
    congr 1
    ring
  have hR : D (-t) * D (-1) = D (-(t + 1)) := by
    rw [hmul]
    congr 1
    ring
  calc
    Matrix.trace (D (-1) * A * (D t * B * D (-t)))
        = Matrix.trace ((D (-1) * A) * (D t * B * D (-t))) := rfl
    _ = Matrix.trace ((D t * B * D (-t)) * (D (-1) * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (D t * B * (D (-t) * D (-1)) * A) := by simp only [mul_assoc]
    _ = Matrix.trace ((D (-1) * D (t + 1)) * B * D (-(t + 1)) * A) := by rw [hL, hR]
    _ = Matrix.trace (D (-1) * (D (t + 1) * B * D (-(t + 1))) * A) := by
          simp only [mul_assoc]

end SurprisalKillingAndKMS

/-! ### Section 2 (Area 1.2): DSZ Dyons on `ℂP¹` and Balanced Two-Sheet Capacitors -/

section DSZAndTwoSheetCapacitor

/-- Counterexample (fractional DSZ pairing): `D_e = (1, 0)` and `D_m = (0, 1/2)` have
`Ω_DSZ = 1/2`, violating single-valued `U(1)` transition holonomy `exp(2π i Ω) = 1`. -/
theorem dsz_fractional_holonomy_obstruction :
    let D_e : DyonCharge ℂ := DyonCharge.electron 1
    let D_m : DyonCharge ℂ := DyonCharge.monopole (1 / 2)
    DyonCharge.dszBracket D_e D_m = (1 / 2 : ℂ) ∧
      Complex.exp (2 * Real.pi * Complex.I * DyonCharge.dszBracket D_e D_m) = -1 ∧
      Complex.exp (2 * Real.pi * Complex.I * DyonCharge.dszBracket D_e D_m) ≠ 1 := by
  intro D_e D_m
  have hbr : DyonCharge.dszBracket D_e D_m = (1 / 2 : ℂ) := by
    rw [DyonCharge.dirac_1931_monopole_reduction, one_mul]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * DyonCharge.dszBracket D_e D_m) = -1 := by
    rw [hbr]
    have hmul : (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = Real.pi * Complex.I := by ring
    rw [hmul, Complex.exp_pi_mul_I]
  refine ⟨hbr, hexp, ?_⟩
  rw [hexp]
  norm_num

/-- Exact DSZ integrality quantization equivalence: single-valued `U(1)` holonomy around a
`ℂP¹` puncture holds iff `Ω_DSZ ∈ ℤ`, and is invariant under `DyonCharge.wittenShift`. -/
theorem dsz_integrality_iff_trivial_holonomy (Ω : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * Ω) = 1 ↔ ∃ n : ℤ, Ω = n := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : 2 * Real.pi * Complex.I * Ω = Ω * (2 * Real.pi * Complex.I) := by ring
  rw [hmul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_right_cancel₀ hpi hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/-- `U(1)` transition holonomy of `DyonCharge.dszBracket` is strictly invariant under
`DyonCharge.wittenShift`. -/
theorem dsz_witten_holonomy_invariant (theta_c : ℂ) (D₁ D₂ : DyonCharge ℂ) :
    Complex.exp (2 * Real.pi * Complex.I *
        DyonCharge.dszBracket (DyonCharge.wittenShift theta_c D₁)
          (DyonCharge.wittenShift theta_c D₂)) =
      Complex.exp (2 * Real.pi * Complex.I * DyonCharge.dszBracket D₁ D₂) := by
  rw [DyonCharge.witten_theta_shift_invariance]

/-- Spatial parity inversion on `MajoranaSpinCoherentVietaBridge.stereoS2`:
`z ↦ -(star z)⁻¹` negates all three spherical coordinates on `S²`. -/
theorem stereoS2_antipodal_inv (z : ℂ) (hz : z ≠ 0) :
    let nz := stereoS2 z
    stereoS2 (-(star z)⁻¹) = (-nz.1, -nz.2.1, -nz.2.2) := by
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_ne : Complex.normSq z ≠ 0 := hns_pos.ne'
  have h1_ne : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  have h_inv : Complex.normSq (-(star z)⁻¹) = (Complex.normSq z)⁻¹ := by
    rw [Complex.normSq_neg, Complex.normSq_inv, Complex.star_def, Complex.normSq_conj]
  have h_re : (-(star z)⁻¹).re = -z.re / Complex.normSq z := by
    rw [Complex.neg_re, Complex.inv_re, Complex.star_def, Complex.conj_re, Complex.normSq_conj]
    ring
  have h_im : (-(star z)⁻¹).im = -z.im / Complex.normSq z := by
    rw [Complex.neg_im, Complex.inv_im, Complex.star_def, Complex.conj_im, Complex.normSq_conj]
    ring
  unfold stereoS2
  dsimp only
  rw [h_re, h_im, h_inv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hns_ne, h1_ne]; ring
  · field_simp [hns_ne, h1_ne]; ring
  · field_simp [hns_ne, h1_ne]; ring

/-- Obstruction for an uncompensated single-sheet monopole cluster on `ℂP¹`: if `0 < r`,
the finite star residue sum `∑_{p} mult(p)` is strictly nonzero and requires compensating
residue `-r ≠ 0` at `∞`. -/
theorem uncompensated_single_sheet_flux_obstruction {r : ℕ} (hr : 0 < r) (stars : Fin r → ℂ) :
    (∑ p ∈ starFinset stars, (starMultiplicity stars p : ℂ)) ≠ 0 ∧
      (-(r : ℂ)) ≠ 0 := by
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hinf := residue_at_infinity_sum_zero stars
  have hsum : (∑ p ∈ starFinset stars, (starMultiplicity stars p : ℂ)) = (r : ℂ) :=
    (eq_neg_of_add_eq_zero_left hinf).trans (neg_neg _)
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact hr_ne
  · exact neg_ne_zero.mpr hr_ne

/-- Net two-sheet capacitor charge asymmetry `∑ qPlus - ∑ qMinus`. -/
def twoSheetCapCharge {n : ℕ} (qPlus qMinus : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, qPlus i - ∑ i : Fin n, qMinus i

/-- Two-sheet Kullback–Leibler / Gibbs relative entropy deficit `∑ p_i log(p_i / q_i)`. -/
def twoSheetKL {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i / q i)

/-- Two-sheet capacitor charge asymmetry flips sign under sheet exchange `qPlus ↔ qMinus`. -/
theorem twoSheetCapCharge_swap {n : ℕ} (qPlus qMinus : Fin n → ℝ) :
    twoSheetCapCharge qMinus qPlus = -twoSheetCapCharge qPlus qMinus := by
  unfold twoSheetCapCharge
  ring

/-- Nonnegativity of the two-sheet KL/Gibbs entropy deficit for strictly positive normalized
distributions (`∑ p = 1`, `∑ q = 1`). -/
theorem twoSheetKL_nonneg {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : ∑ i : Fin n, p i = 1) (hqsum : ∑ i : Fin n, q i = 1) :
    0 ≤ twoSheetKL p q := by
  unfold twoSheetKL
  have hterm : ∀ i : Fin n, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hinv : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← inv_div (p i) (q i), Real.log_inv]
    rw [hinv] at hlog
    have hpos : 0 < p i := hp i
    have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hpos.le
    have hpne : p i ≠ 0 := hpos.ne'
    calc
      p i - q i = p i * (1 - q i / p i) := by field_simp [hpne]
      _ ≤ p i * Real.log (p i / q i) := by simpa [neg_sub] using hmul
  have hsum : ∑ i : Fin n, (p i - q i) ≤ ∑ i : Fin n, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] at hsum
  exact hsum

/-- Balanced twin-sheet theorem on `ℂP¹`:
1. If `∑ qPlus + ∑ qMinus = 0`, net two-sheet charge vanishes and `twoSheetCapCharge = 2 * ∑ qPlus`,
   with exact sheet-swap antisymmetry `twoSheetCapCharge qMinus qPlus = -twoSheetCapCharge qPlus qMinus`.
2. Antipodal twin punctures `twinStars i = -(star (stars i))⁻¹` with opposite integer charges
   `(+m i, -m i)` satisfy `stereoS2` spatial inversion, zero net residue sum, and zero total
   weighted logarithmic contour integral around any circle enclosing both sheets. -/
theorem balanced_twin_sheet_residue_zero_and_sheet_antisym {n : ℕ}
    (stars : Fin n → ℂ) (hstars : ∀ i, stars i ≠ 0)
    (m : Fin n → ℤ) (qPlus qMinus : Fin n → ℝ)
    (hbal : ∑ i : Fin n, qPlus i + ∑ i : Fin n, qMinus i = 0)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hencl : ∀ i : Fin n,
      stars i ∈ Metric.ball c R ∧ -(star (stars i))⁻¹ ∈ Metric.ball c R) :
    let twinStars : Fin n → ℂ := fun i => -(star (stars i))⁻¹
    ∑ i : Fin n, (qPlus i + qMinus i) = 0 ∧
      twoSheetCapCharge qMinus qPlus = -twoSheetCapCharge qPlus qMinus ∧
      twoSheetCapCharge qPlus qMinus = 2 * ∑ i : Fin n, qPlus i ∧
      (∀ i : Fin n,
        stereoS2 (twinStars i) =
          (-(stereoS2 (stars i)).1, -(stereoS2 (stars i)).2.1, -(stereoS2 (stars i)).2.2)) ∧
      ((∑ i : Fin n, (m i : ℂ)) + ∑ i : Fin n, (-(m i : ℂ)) = 0) ∧
      (∮ z in C(c, R),
        ((∑ i : Fin n, (m i : ℂ) * (z - stars i)⁻¹) +
          ∑ i : Fin n, (-(m i : ℂ)) * (z - twinStars i)⁻¹)) = 0 := by
  intro twinStars
  have hflux : ∑ i : Fin n, (qPlus i + qMinus i) = 0 := by
    rw [Finset.sum_add_distrib]
    exact hbal
  have hcap : twoSheetCapCharge qPlus qMinus = 2 * ∑ i : Fin n, qPlus i := by
    unfold twoSheetCapCharge
    linarith [hbal]
  have h_res_sum : (∑ i : Fin n, (m i : ℂ)) + ∑ i : Fin n, (-(m i : ℂ)) = 0 := by
    rw [Finset.sum_neg_distrib, add_neg_cancel]
  have h_int_pole : ∀ rho : ℂ, rho ∈ Metric.ball c R →
      (∮ z in C(c, R), (z - rho)⁻¹) = 2 * Real.pi * Complex.I :=
    fun rho hmem => circleIntegral.integral_sub_inv_of_mem_ball hmem
  have h_int_ci_1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z : ℂ => (m i : ℂ) * (z - stars i)⁻¹) c R := by
    intro i _
    have hci : CircleIntegrable (fun z : ℂ => (z - stars i)⁻¹) c R := by
      rw [circleIntegrable_sub_inv_iff, abs_of_nonneg hR.le]
      exact Or.inr (ne_of_lt (by simpa [Metric.mem_ball, Complex.dist_eq] using (hencl i).1))
    exact hci.const_mul (m i : ℂ)
  have h_int_ci_2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z : ℂ => (-(m i : ℂ)) * (z - twinStars i)⁻¹) c R := by
    intro i _
    have hci : CircleIntegrable (fun z : ℂ => (z - twinStars i)⁻¹) c R := by
      rw [circleIntegrable_sub_inv_iff, abs_of_nonneg hR.le]
      dsimp only [twinStars]
      exact Or.inr (ne_of_lt (by simpa [Metric.mem_ball, Complex.dist_eq] using (hencl i).2))
    exact hci.const_mul (-(m i : ℂ))
  have h_int_sum1 :
      CircleIntegrable (fun z : ℂ => ∑ i : Fin n, (m i : ℂ) * (z - stars i)⁻¹) c R := by
    convert CircleIntegrable.sum Finset.univ h_int_ci_1 using 1
    ext z
    simp
  have h_int_sum2 :
      CircleIntegrable (fun z : ℂ => ∑ i : Fin n, (-(m i : ℂ)) * (z - twinStars i)⁻¹) c R := by
    convert CircleIntegrable.sum Finset.univ h_int_ci_2 using 1
    ext z
    simp
  have h_contour :
      (∮ z in C(c, R),
        ((∑ i : Fin n, (m i : ℂ) * (z - stars i)⁻¹) +
          ∑ i : Fin n, (-(m i : ℂ)) * (z - twinStars i)⁻¹)) = 0 := by
    rw [circleIntegral.integral_add h_int_sum1 h_int_sum2]
    have hs1 :
        (∮ z in C(c, R), ∑ i : Fin n, (m i : ℂ) * (z - stars i)⁻¹) =
          ∑ i : Fin n, (m i : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [circleIntegral.integral_fun_sum h_int_ci_1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [circleIntegral.integral_const_mul, h_int_pole (stars i) (hencl i).1]
    have hs2 :
        (∮ z in C(c, R), ∑ i : Fin n, (-(m i : ℂ)) * (z - twinStars i)⁻¹) =
          ∑ i : Fin n, (-(m i : ℂ)) * (2 * Real.pi * Complex.I) := by
      rw [circleIntegral.integral_fun_sum h_int_ci_2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [circleIntegral.integral_const_mul, h_int_pole (twinStars i) (hencl i).2]
    rw [hs1, hs2, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, h_res_sum, zero_mul]
  exact ⟨hflux, twoSheetCapCharge_swap qPlus qMinus, hcap,
    fun i => stereoS2_antipodal_inv (stars i) (hstars i), h_res_sum, h_contour⟩

end DSZAndTwoSheetCapacitor

end InfoGeometry.Volume.SurprisalKillingAndTwoSheetDyonAudit
