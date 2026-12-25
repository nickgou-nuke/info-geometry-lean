/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge
import InfoGeometry.Canonical.RealTomitaStandardSubspace
import InfoGeometry.Modular.RieffelVanDaeleBoundedTomita
import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
import InfoGeometry.Analysis.TomitaGraphPolarDecomposition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Adapter: Rieffel–van Daele `B = P + Q - 1`, Closed Tomita Operator, Polar & Cutting Bridges

This thin non-`module` adapter specializes the spectral functional-calculus construction in
`InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge` to the Rieffel–van Daele operator
`B = P_K + P_{iK} - 1` of any standard real Hilbert subspace `K ≤ H` (`IsStandardSubspace K`),
and bridges directly to `ClosedDenselyDefinedOp`, `ClosedDenselyDefinedAntilinearOp`,
`TomitaGraphPolar`, `RieffelVanDaeleLongoCuttingBridge`, and `RieffelVanDaeleLongoCuttingGraph`
without any spectral-gap assumption.

## Main Contents

1. **Rieffel–van Daele Operator `rvdBReal K`, Complex Lift `rvdB K`, and `rvdResolventC K`:**
   - Self-adjointness, contraction `‖rvdB K‖ ≤ 1`, spectrum in `[-1, 1]`, injectivity and
     dense range of `1 ± rvdB K`, and `0 ≤ rvdResolventC K ≤ 1`.
2. **Closed Densely Defined Modular Operator `rvdModularDelta K hK` (`ClosedDenselyDefinedOp`):**
   - Symmetry, strict positivity, resolvent identity, explicit `cfc` formulas for
     `resolventR` and `boundedOpB`, and agreement with
     `RieffelVanDaeleLongoCuttingBridge.modularRatio`.
3. **Unitary Modular Flow `rvdModularFlow K hK` (`Δ^{it}`):**
   - Group laws, unitarity, strong continuity, and domain invariance.
4. **Closed Tomita Operator `tomitaClosedOp K hK` (`ClosedDenselyDefinedAntilinearOp`):**
   - Closed graph `{ (x, y) | rvdT K y = (2 - rvdR K) x }`, involutivity, exact bridge identities:
     - `tomitaClosedOp_modularResolvent_eq`: `S.modularResolvent = (2⁻¹ : ℝ) • (1 + rvdB K)`,
     - `tomitaClosedOp_modularHalfBounded_eq`:
       `S.modularHalfBounded = (2⁻¹ : ℝ) • cfc √(1 - b²) (rvdB K)`,
     - `tomitaClosedOp_polar_eq`: `S ((1/2)(1 + B) x) = J (Δ^{1/2} (1 + Δ)⁻¹ x)`,
     - `cuttingGraph_tomita_bridge`: `J K = symplCompSubmodule K`, `J Δ^{it} J = Δ^{it}`,
       and bridge to `RieffelVanDaeleLongoCuttingBridge.cutting`, `polarizer`, and `CutPair`.
-/

noncomputable section

namespace InfoGeometry.Analysis.RieffelVanDaeleTomitaPolarAdapter

open scoped ComplexOrder InnerProductSpace
open InfoGeometry.Canonical.RealTomitaStandardSubspace
open InfoGeometry.Modular.RieffelVanDaeleBoundedTomita
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
open InfoGeometry.Analysis.TomitaGraphPolar
open InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge

universe u

section RieffelVanDaeleB

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real Rieffel–van Daele operator `B_ℝ = P_K + P_{iK} - 1 = rvdR K - 1 : H →L[ℝ] H`. -/
def rvdBReal (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] : H →L[ℝ] H :=
  rvdR (H := H) K - 1

theorem rvdBReal_eq_overlap (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdBReal K =
      InfoGeometry.Core.UniversalTwoIdempotentClifford.overlap
        (projK (H := H) K) (projIK (H := H) K) :=
  rfl

theorem rvdBReal_eq_antiBalance (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdBReal K = antiBalance (projK (H := H) K) (projIK (H := H) K) :=
  rfl

/-- Complex-linear lift `B = rvdRComplexCLM K - 1 : H →L[ℂ] H`. -/
def rvdB (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] : H →L[ℂ] H :=
  rvdRComplexCLM (H := H) K - 1

theorem rvdB_apply (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (x : H) :
    rvdB K x = rvdBReal K x :=
  rfl

theorem one_add_rvdB_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    (1 : H →L[ℂ] H) + rvdB K = rvdRComplexCLM (H := H) K := by
  unfold rvdB
  abel

theorem one_sub_rvdB_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    (1 : H →L[ℂ] H) - rvdB K = (2 : ℝ) • (1 : H →L[ℂ] H) - rvdRComplexCLM (H := H) K := by
  unfold rvdB
  rw [two_smul]
  abel

theorem rvdB_isSelfAdjoint [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    IsSelfAdjoint (rvdB K) := by
  have hR_symm : (rvdRComplexCLM (H := H) K).IsSymmetric := by
    intro x y
    apply Complex.ext
    · exact rvdR_inner_re_left_eq_right K x y
    · have hIm : ∀ u v : H, (⟪u, v⟫_ℂ).im = -(⟪u, (Complex.I : ℂ) • v⟫_ℂ).re := by
        intro u v
        rw [inner_smul_right, Complex.I_mul_re]
        ring
      rw [hIm, hIm]
      have hComm :
          (Complex.I : ℂ) • rvdR (H := H) K y = rvdR (H := H) K ((Complex.I : ℂ) • y) := by
        change (Complex.I : ℂ) • rvdRComplexCLM (H := H) K y =
          rvdRComplexCLM (H := H) K ((Complex.I : ℂ) • y)
        exact (map_smul (rvdRComplexCLM (H := H) K) Complex.I y).symm
      change -(⟪rvdR (H := H) K x, (Complex.I : ℂ) • y⟫_ℂ).re =
        -(⟪x, (Complex.I : ℂ) • rvdR (H := H) K y⟫_ℂ).re
      rw [hComm, rvdR_inner_re_left_eq_right]
  have hR_sa : IsSelfAdjoint (rvdRComplexCLM (H := H) K) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hR_symm
  unfold rvdB
  exact hR_sa.sub (IsSelfAdjoint.one _)

theorem rvdB_norm_le_one (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    ‖rvdB K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hEq : ‖rvdB K x‖ = ‖(1 - rvdR (H := H) K) x‖ := by
    have hNeg : rvdB K x = -((1 - rvdR (H := H) K) x) := by
      change rvdR (H := H) K x - x = -(x - rvdR (H := H) K x)
      abel
    rw [hNeg, norm_neg]
  have hSq : ‖rvdB K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hEq]
    have hPyth := one_sub_rvdR_norm_sq_add_rvdT_norm_sq K x
    have hPos : 0 ≤ ‖rvdT (H := H) K x‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

theorem spectrum_rvdB_subset_Icc [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    spectrum ℝ (rvdB K) ⊆ Set.Icc (-1) 1 :=
  spectrum_subset_Icc_of_isSelfAdjoint_norm_le_one (rvdB K) (rvdB_isSelfAdjoint K)
    (rvdB_norm_le_one K)

theorem one_add_rvdB_injective (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    Function.Injective ((1 : H →L[ℂ] H) + rvdB K) := by
  intro x y hxy
  apply rvdR_injective K hK
  have h1 := one_add_rvdB_eq K
  have hx : rvdR (H := H) K x = ((1 : H →L[ℂ] H) + rvdB K) x := by
    change rvdRComplexCLM (H := H) K x = _
    rw [h1]
  have hy : rvdR (H := H) K y = ((1 : H →L[ℂ] H) + rvdB K) y := by
    change rvdRComplexCLM (H := H) K y = _
    rw [h1]
  rw [hx, hy, hxy]

theorem one_sub_rvdB_injective (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    Function.Injective ((1 : H →L[ℂ] H) - rvdB K) := by
  intro x y hxy
  apply two_sub_rvdR_injective K hK
  have hx : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x =
      ((1 : H →L[ℂ] H) - rvdB K) x := by
    rw [one_sub_rvdB_eq]
    change (2 : ℝ) • x - rvdR (H := H) K x = (2 : ℝ) • x - rvdR (H := H) K x
    rfl
  have hy : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) y =
      ((1 : H →L[ℂ] H) - rvdB K) y := by
    rw [one_sub_rvdB_eq]
    change (2 : ℝ) • y - rvdR (H := H) K y = (2 : ℝ) • y - rvdR (H := H) K y
    rfl
  rw [hx, hy, hxy]

theorem denseRange_one_add_rvdB [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    DenseRange ((1 : H →L[ℂ] H) + rvdB K) :=
  denseRange_one_add_B (rvdB_isSelfAdjoint K) (one_add_rvdB_injective K hK)

theorem denseRange_one_sub_rvdB [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    DenseRange ((1 : H →L[ℂ] H) - rvdB K) :=
  denseRange_one_sub_B (rvdB_isSelfAdjoint K) (one_sub_rvdB_injective K hK)

/-- Complex bounded resolvent `rvdResolventC K = ½ (1 + rvdB K) = ½ rvdRComplexCLM K`. -/
def rvdResolventC (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] : H →L[ℂ] H :=
  (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K)

theorem rvdResolventC_eq_resolventFromB (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdResolventC K = resolventFromB (rvdB K) :=
  rfl

theorem rvdResolventC_eq_half_rvdR (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdResolventC K = (2⁻¹ : ℝ) • rvdRComplexCLM (H := H) K := by
  unfold rvdResolventC
  rw [one_add_rvdB_eq]

theorem rvdResolventC_nonneg [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    0 ≤ rvdResolventC K :=
  resolventFromB_nonneg (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)

theorem rvdResolventC_le_one [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdResolventC K ≤ 1 :=
  resolventFromB_le_one (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)

theorem spectrum_rvdResolventC_subset_Icc [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    spectrum ℝ (rvdResolventC K) ⊆ Set.Icc 0 1 :=
  spectrum_resolventFromB_subset_Icc (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)

theorem rvdResolventC_injective (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    Function.Injective (rvdResolventC K) :=
  resolventFromB_injective (one_add_rvdB_injective K hK)

theorem one_sub_rvdResolventC_injective (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    Function.Injective ((1 : H →L[ℂ] H) - rvdResolventC K) :=
  one_sub_resolventFromB_injective (one_sub_rvdB_injective K hK)

theorem denseRange_rvdResolventC_mul_one_sub [CompleteSpace H] (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    DenseRange (rvdResolventC K * ((1 : H →L[ℂ] H) - rvdResolventC K)) :=
  denseRange_coreA (rvdB_isSelfAdjoint K) (one_add_rvdB_injective K hK)
    (one_sub_rvdB_injective K hK)

end RieffelVanDaeleB

section ClosedDeltaPackaging

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Package `(modularDom B, modularFun B)` as a `ClosedDenselyDefinedOp H H`. -/
def modularOpFromB (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (_hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    ClosedDenselyDefinedOp H H where
  dom := modularDom B
  dense_dom := dense_modularDom hSA hInjPlus
  toFun := modularFun B hInjPlus
  isClosed_graph := isClosed_modularGraph B hInjPlus

theorem modularOpFromB_graphProj_lpInl (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hNorm : ‖B‖ ≤ 1) (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H) :
    (modularOpFromB B hSA hNorm hInjPlus).graphProj (lpInl H H x) =
      WithLp.toLp 2 (cfcResolventR B x, cfcBoundedOpB B x) := by
  let T := modularOpFromB B hSA hNorm hInjPlus
  change T.graph.starProjection (lpInl H H x) = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨cfcResolventR_mem_modularDom B hSA x, ?_⟩
    exact modularFun_cfcResolventR_eq_cfcBoundedOpB B hSA hInjPlus x
  · intro w hw
    rcases hw with ⟨hu, hEq⟩
    have hDiff :
        lpInl H H x - WithLp.toLp 2 (cfcResolventR B x, cfcBoundedOpB B x) =
          WithLp.toLp 2 (x - cfcResolventR B x, -(cfcBoundedOpB B x)) := by
      apply WithLp.ofLp_injective
      apply Prod.ext <;> simp [lpInl, sub_eq_add_neg]
    rw [hDiff]
    change ⟪x - cfcResolventR B x, (WithLp.ofLp w).1⟫_ℂ +
      ⟪-(cfcBoundedOpB B x), (WithLp.ofLp w).2⟫_ℂ = 0
    rw [← hEq]
    exact cfc_graphProj_orth B hSA hInjPlus x hu

theorem modularOpFromB_resolventR_eq (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hNorm : ‖B‖ ≤ 1) (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    (modularOpFromB B hSA hNorm hInjPlus).resolventR =
      cfc (fun r : ℝ => r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
  ext x
  change lpFst H H ((modularOpFromB B hSA hNorm hInjPlus).graphProj (lpInl H H x)) = _
  rw [modularOpFromB_graphProj_lpInl]
  rfl

theorem modularOpFromB_boundedOpB_eq (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hNorm : ‖B‖ ≤ 1) (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    (modularOpFromB B hSA hNorm hInjPlus).boundedOpB =
      cfc (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
  ext x
  change lpSnd H H ((modularOpFromB B hSA hNorm hInjPlus).graphProj (lpInl H H x)) = _
  rw [modularOpFromB_graphProj_lpInl]
  rfl

/-- Positive self-adjoint unbounded modular operator `Δ = (1 - B)(1 + B)⁻¹` of a standard
real subspace `K ≤ H`. -/
def rvdModularDelta (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    ClosedDenselyDefinedOp H H :=
  modularOpFromB (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK)

theorem rvdModularDelta_symmetric (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (u v : (rvdModularDelta K hK).dom) :
    ⟪(rvdModularDelta K hK).toFun u, (v : H)⟫_ℂ =
      ⟪(u : H), (rvdModularDelta K hK).toFun v⟫_ℂ :=
  modularFun_symmetric (rvdB K) (rvdB_isSelfAdjoint K) (one_add_rvdB_injective K hK) u v

theorem rvdModularDelta_nonneg (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (u : (rvdModularDelta K hK).dom) :
    0 ≤ (⟪(u : H), (rvdModularDelta K hK).toFun u⟫_ℂ).re :=
  modularFun_nonneg (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) u

theorem rvdModularDelta_strictPos (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    {u : (rvdModularDelta K hK).dom} (hu : u ≠ 0) :
    0 < (⟪(u : H), (rvdModularDelta K hK).toFun u⟫_ℂ).re :=
  modularFun_strictPos (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) hu

theorem rvdModularDelta_resolvent_identity (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) (hx : rvdResolventC K x ∈ (rvdModularDelta K hK).dom :=
      resolventFromB_mem_modularDom (rvdB K) x) :
    (rvdModularDelta K hK).toFun ⟨rvdResolventC K x, hx⟩ + rvdResolventC K x = x :=
  modularFun_resolvent_identity (rvdB K) (one_add_rvdB_injective K hK) x hx

theorem rvdModularDelta_resolventR_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (rvdModularDelta K hK).resolventR =
      cfc (fun r : ℝ => r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) (rvdResolventC K) :=
  modularOpFromB_resolventR_eq (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK)

theorem rvdModularDelta_boundedOpB_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (rvdModularDelta K hK).boundedOpB =
      cfc (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)) (rvdResolventC K) :=
  modularOpFromB_boundedOpB_eq (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK)

theorem modularOpFromB_eq_cuttingBridge_modularRatio (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (rInv : H →L[ℝ] H)
    (hR : ((1 : H →L[ℝ] H) +
      InfoGeometry.Core.UniversalTwoIdempotentClifford.overlap
        (projK (H := H) K) (projIK (H := H) K)) * rInv = 1)
    (u : H) :
    ∃ hu : u ∈ (rvdModularDelta K hK).dom,
      (rvdModularDelta K hK).toFun ⟨u, hu⟩ =
        InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge.modularRatio
          (projK (H := H) K) (projIK (H := H) K) rInv u := by
  have huEq : ((1 : H →L[ℂ] H) + rvdB K) (rInv u) = u := by
    have h1 := congrArg (fun F : H →L[ℝ] H => F u) hR
    change rInv u +
        InfoGeometry.Core.UniversalTwoIdempotentClifford.overlap
          (projK (H := H) K) (projIK (H := H) K) (rInv u) = u at h1
    rw [← rvdBReal_eq_overlap] at h1
    change rInv u + rvdB K (rInv u) = u at h1
    exact h1
  have hu : u ∈ (rvdModularDelta K hK).dom := ⟨rInv u, huEq⟩
  refine ⟨hu, ?_⟩
  have hSub :
      (⟨u, hu⟩ : modularDom (rvdB K)) =
        ⟨((1 : H →L[ℂ] H) + rvdB K) (rInv u), ⟨rInv u, rfl⟩⟩ :=
    Subtype.ext huEq.symm
  change modularFun (rvdB K) (one_add_rvdB_injective K hK) ⟨u, hu⟩ = _
  rw [hSub, modularFun_one_add_apply, one_sub_rvdB_eq]
  change ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (rInv u) =
    (1 - InfoGeometry.Core.UniversalTwoIdempotentClifford.overlap
      (projK (H := H) K) (projIK (H := H) K)) (rInv u)
  rw [← rvdBReal_eq_overlap]
  change (2 : ℝ) • (rInv u) - rvdR (H := H) K (rInv u) =
    rInv u - (rvdR (H := H) K (rInv u) - rInv u)
  rw [two_smul]
  abel

/-- Unitary modular flow `Δ^{it} : H →L[ℂ] H` specialized to `rvdB K`. -/
def rvdModularFlow (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) : H →L[ℂ] H :=
  modularFlow (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t

theorem rvdModularFlow_zero (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    rvdModularFlow K hK 0 = 1 :=
  modularFlow_zero (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK)

theorem rvdModularFlow_add (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (s t : ℝ) :
    rvdModularFlow K hK (s + t) = rvdModularFlow K hK s * rvdModularFlow K hK t :=
  modularFlow_add (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) s t

theorem rvdModularFlow_isometry (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) (x : H) :
    ‖rvdModularFlow K hK t x‖ = ‖x‖ :=
  modularFlow_isometry (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t x

theorem rvdModularFlow_adjoint (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) :
    ContinuousLinearMap.adjoint (rvdModularFlow K hK t) = rvdModularFlow K hK (-t) :=
  modularFlow_adjoint (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t

theorem rvdModularFlow_strongContinuous (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) :
    Continuous (fun t : ℝ => rvdModularFlow K hK t x) :=
  modularFlow_strongContinuous (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) x

theorem rvdModularFlow_comm_rvdB (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) :
    rvdModularFlow K hK t * rvdB K = rvdB K * rvdModularFlow K hK t :=
  modularFlow_comm_B (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t

theorem rvdModularFlow_preserves_dom (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) {x : H} (hx : x ∈ (rvdModularDelta K hK).dom) :
    rvdModularFlow K hK t x ∈ (rvdModularDelta K hK).dom :=
  modularFlow_preserves_dom (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
    (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t hx

end ClosedDeltaPackaging

section ClosedTomitaAndPolarBridge

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed domain `D(S) = { x | ∃ y, rvdT K y = (2 - rvdR K) x }` of the Tomita involution. -/
def tomitaClosedDom (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] : Submodule ℂ H where
  carrier := {x : H | ∃ y : H, rvdT (H := H) K y =
    ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, ?_⟩
    rw [map_add, map_add, hy₁, hy₂]
  smul_mem' := by
    intro c x hx
    rcases hx with ⟨y, hy⟩
    refine ⟨(star c) • y, ?_⟩
    have hT : rvdT (H := H) K ((star c) • y) = c • rvdT (H := H) K y := by
      change rvdTConjugateCLM (H := H) K ((star c) • y) = c • rvdT (H := H) K y
      rw [map_smulₛₗ, starRingEnd_apply, star_star]
      rfl
    have hR : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (c • x) =
        c • ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x := by
      have hC := map_smul ((2 : ℝ) • (1 : H →L[ℂ] H) - rvdRComplexCLM (H := H) K) c x
      exact hC
    rw [hT, hR, hy]

omit [CompleteSpace H] in
theorem mem_tomitaClosedDom_iff (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (x : H) :
    x ∈ tomitaClosedDom K ↔
      ∃ y : H, rvdT (H := H) K y = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x :=
  Iff.rfl

theorem dense_tomitaClosedDom (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    Dense (tomitaClosedDom K : Set H) := by
  refine hK.1.mono ?_
  intro x hx
  exact ⟨(TomitaOnStandard (H := H) K hK ⟨x, hx⟩ : H), rvdT_tomitaOnStandard K hK ⟨x, hx⟩⟩

/-- Closed, densely defined antilinear Tomita operator `S` of a standard real subspace `K ≤ H`. -/
def tomitaClosedOp (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    ClosedDenselyDefinedAntilinearOp H where
  dom := tomitaClosedDom K
  dense_dom := dense_tomitaClosedDom K hK
  toFun :=
    { toFun := fun u => Classical.choose u.2
      map_add' := fun u v => by
        apply rvdT_injective K hK
        have hu := Classical.choose_spec u.2
        have hv := Classical.choose_spec v.2
        have huv := Classical.choose_spec (u + v).2
        rw [map_add, hu, hv, huv]
        exact map_add ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) u.1 v.1
      map_smul' := fun c u => by
        apply rvdT_injective K hK
        have hu := Classical.choose_spec u.2
        have hcu := Classical.choose_spec (c • u).2
        have hT : rvdT (H := H) K ((starRingEnd ℂ c) • Classical.choose u.2) =
            c • rvdT (H := H) K (Classical.choose u.2) := by
          change rvdTConjugateCLM (H := H) K ((starRingEnd ℂ c) • Classical.choose u.2) = _
          rw [map_smulₛₗ, starRingEnd_self_apply]
          rfl
        have hR : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (c • u.1) =
            c • ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) u.1 :=
          map_smul ((2 : ℝ) • (1 : H →L[ℂ] H) - rvdRComplexCLM (H := H) K) c u.1
        rw [hcu, hT, hu, ← hR]
        rfl }
  isClosed_graph := by
    have hSet :
        {p : WithLp 2 (H × H) |
          ∃ hx : (WithLp.ofLp p).1 ∈ tomitaClosedDom K,
            Classical.choose hx = (WithLp.ofLp p).2} =
        {p : WithLp 2 (H × H) |
          rvdT (H := H) K (WithLp.ofLp p).2 =
            ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (WithLp.ofLp p).1} := by
      ext p
      change (∃ hx : (WithLp.ofLp p).1 ∈ tomitaClosedDom K,
          Classical.choose hx = (WithLp.ofLp p).2) ↔
        rvdT (H := H) K (WithLp.ofLp p).2 =
          ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (WithLp.ofLp p).1
      constructor
      · rintro ⟨hx, hEq⟩
        rw [← hEq]
        exact Classical.choose_spec hx
      · intro hEq
        refine ⟨⟨(WithLp.ofLp p).2, hEq⟩, ?_⟩
        apply rvdT_injective K hK
        exact (Classical.choose_spec (⟨(WithLp.ofLp p).2, hEq⟩ :
          (WithLp.ofLp p).1 ∈ tomitaClosedDom K)).trans hEq.symm
    change IsClosed {p : WithLp 2 (H × H) |
      ∃ hx : (WithLp.ofLp p).1 ∈ tomitaClosedDom K,
        Classical.choose hx = (WithLp.ofLp p).2}
    rw [hSet]
    have hFst : Continuous (fun p : WithLp 2 (H × H) => (WithLp.ofLp p).1) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous
    have hSnd : Continuous (fun p : WithLp 2 (H × H) => (WithLp.ofLp p).2) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous
    exact isClosed_eq ((rvdT (H := H) K).continuous.comp hSnd)
      (((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K).continuous.comp hFst)

theorem tomitaClosedOp_apply_iff (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    {x : H} (hx : x ∈ (tomitaClosedOp K hK).dom) (y : H) :
    (tomitaClosedOp K hK).toFun ⟨x, hx⟩ = y ↔
      rvdT (H := H) K y = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x := by
  constructor
  · intro hEq
    rw [← hEq]
    exact Classical.choose_spec hx
  · intro hEq
    apply rvdT_injective K hK
    exact (Classical.choose_spec hx).trans hEq.symm

theorem tomitaClosedOp_extends_tomitaOnStandard (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (z : ↥(K ⊔ ImaginarySubmodule (H := H) K)) :
    ∃ hz : (z : H) ∈ (tomitaClosedOp K hK).dom,
      (tomitaClosedOp K hK).toFun ⟨(z : H), hz⟩ = (TomitaOnStandard (H := H) K hK z : H) := by
  have hz : (z : H) ∈ (tomitaClosedOp K hK).dom :=
    ⟨(TomitaOnStandard (H := H) K hK z : H), rvdT_tomitaOnStandard K hK z⟩
  refine ⟨hz, ?_⟩
  exact (tomitaClosedOp_apply_iff K hK hz _).mpr (rvdT_tomitaOnStandard K hK z)

theorem tomitaClosedOp_isInvolutive (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (tomitaClosedOp K hK).IsInvolutive := by
  have hComm :
      ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) * rvdT (H := H) K =
        rvdT (H := H) K * rvdR (H := H) K := by
    rw [sub_mul, rvdR_comp_rvdT K, mul_sub, two_smul, add_mul, one_mul, mul_add, mul_one]
    abel
  have hSwap : ∀ (x y : H),
      rvdT (H := H) K y = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x →
        rvdT (H := H) K x = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) y := by
    intro x y hxy
    apply rvdR_injective K hK
    have hL : rvdR (H := H) K (rvdT (H := H) K x) =
        (rvdT (H := H) K * ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K)) x :=
      congrArg (fun F : H →L[ℝ] H => F x) (rvdR_comp_rvdT K)
    have hR : rvdR (H := H) K (((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) y) =
        (rvdT (H := H) K * rvdT (H := H) K) y := by
      have hMul : rvdR (H := H) K * ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) =
          rvdT (H := H) K * rvdT (H := H) K := (rvdT_sq_eq K).symm
      exact congrArg (fun F : H →L[ℝ] H => F y) hMul
    rw [hL, hR]
    change rvdT (H := H) K (((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) x) =
      rvdT (H := H) K (rvdT (H := H) K y)
    rw [hxy]
  refine ⟨fun u => ⟨u.1, hSwap u.1 ((tomitaClosedOp K hK).toFun u)
      (Classical.choose_spec u.2)⟩, fun u hx => ?_⟩
  exact (tomitaClosedOp_apply_iff K hK hx u.1).mpr
    (hSwap u.1 ((tomitaClosedOp K hK).toFun u) (Classical.choose_spec u.2))

theorem tomitaClosedOp_graphProj_lpInl (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) :
    (tomitaClosedOp K hK).toLinearConj.graphProj (lpInl H (ConjHilbert H) x) =
      WithLp.toLp 2 (rvdResolventC K x, ⟨(2⁻¹ : ℝ) • rvdT (H := H) K x⟩) := by
  let S := tomitaClosedOp K hK
  let p : WithLp 2 (H × ConjHilbert H) :=
    WithLp.toLp 2 (rvdResolventC K x, ⟨(2⁻¹ : ℝ) • rvdT (H := H) K x⟩)
  change S.toLinearConj.graph.starProjection (lpInl H (ConjHilbert H) x) = p
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · have hEq : rvdT (H := H) K ((2⁻¹ : ℝ) • rvdT (H := H) K x) =
        ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) (rvdResolventC K x) := by
      rw [map_smul]
      have hRx : rvdResolventC K x = (2⁻¹ : ℝ) • rvdR (H := H) K x := by
        rw [rvdResolventC_eq_half_rvdR]
        rfl
      rw [hRx, map_smul]
      congr 1
      have hSq := congrArg (fun F : H →L[ℝ] H => F x) (rvdT_sq_eq K)
      have hComm :
          ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) * rvdR (H := H) K =
            rvdR (H := H) K * ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) := by
        rw [sub_mul, mul_sub, two_smul, add_mul, mul_add, one_mul, mul_one]
      change (rvdT (H := H) K * rvdT (H := H) K) x = _
      rw [hSq]
      exact (congrArg (fun F : H →L[ℝ] H => F x) hComm).symm
    refine ⟨⟨(2⁻¹ : ℝ) • rvdT (H := H) K x, hEq⟩, ?_⟩
    apply ConjHilbert.ext
    exact (tomitaClosedOp_apply_iff K hK ⟨(2⁻¹ : ℝ) • rvdT (H := H) K x, hEq⟩ _).mpr hEq
  · intro w hw
    have hu := hw.1
    have hEq := hw.2
    let u := (WithLp.ofLp w).1
    let v := (WithLp.ofLp w).2.toConj
    have hvEq : S.toFun ⟨u, hu⟩ = v := congrArg ConjHilbert.toConj hEq
    have hTuv : rvdT (H := H) K v = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) u :=
      (tomitaClosedOp_apply_iff K hK hu v).mp hvEq
    have hTvu : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) v = rvdT (H := H) K u := by
      have hInv := tomitaClosedOp_isInvolutive K hK
      have hvDom : v ∈ S.dom := by
        rw [← hvEq]
        exact hInv.1 ⟨u, hu⟩
      have hSS : S.toFun ⟨v, hvDom⟩ = u := by
        have hSub : (⟨v, hvDom⟩ : S.dom) = ⟨S.toFun ⟨u, hu⟩, hInv.1 ⟨u, hu⟩⟩ :=
          Subtype.ext hvEq.symm
        rw [hSub, hInv.2 ⟨u, hu⟩]
      exact ((tomitaClosedOp_apply_iff K hK hvDom u).mp hSS).symm
    have hDiff :
        lpInl H (ConjHilbert H) x - p =
          WithLp.toLp 2 (x - rvdResolventC K x, ⟨-((2⁻¹ : ℝ) • rvdT (H := H) K x)⟩) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [lpInl, p, sub_eq_add_neg]
      · apply ConjHilbert.ext
        simp [lpInl, p]
    have hReZero : ∀ (u' v' : H),
        rvdT (H := H) K v' = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) u' →
        ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) v' = rvdT (H := H) K u' →
        (⟪x - rvdResolventC K x, u'⟫_ℂ + ⟪-((2⁻¹ : ℝ) • rvdT (H := H) K x), v'⟫_ℂ).re = 0 := by
      intro u' v' h1 _h2
      have hSum : rvdR (H := H) K u' + rvdT (H := H) K v' = (2 : ℝ) • u' := by
        rw [h1]
        change rvdR (H := H) K u' + ((2 : ℝ) • u' - rvdR (H := H) K u') = (2 : ℝ) • u'
        abel
      have hRx : rvdResolventC K x = (2⁻¹ : ℝ) • rvdR (H := H) K x := by
        rw [rvdResolventC_eq_half_rvdR]
        rfl
      have hHalfC : ∀ z : H, (2⁻¹ : ℝ) • z = ((2⁻¹ : ℝ) : ℂ) • z := fun z =>
        (algebraMap_smul ℂ (2⁻¹ : ℝ) z).symm
      rw [Complex.add_re, inner_sub_left, Complex.sub_re, hRx, hHalfC, inner_smul_left,
        inner_neg_left, hHalfC, inner_smul_left]
      simp only [Complex.conj_ofReal, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [rvdR_inner_re_left_eq_right K x u', rvdT_inner_re_left_eq_right K x v']
      have hComb :
          (⟪x, u'⟫_ℂ).re - (2⁻¹ : ℝ) * (⟪x, rvdR (H := H) K u'⟫_ℂ).re +
              -((2⁻¹ : ℝ) * (⟪x, rvdT (H := H) K v'⟫_ℂ).re) =
            (⟪x, u' - (2⁻¹ : ℝ) • (rvdR (H := H) K u' + rvdT (H := H) K v')⟫_ℂ).re := by
        rw [hHalfC, inner_sub_right, inner_smul_right, inner_add_right, Complex.sub_re]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        ring
      rw [hComb, hSum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, sub_self,
        inner_zero_right, Complex.zero_re]
    have hInnerRe : (⟪lpInl H (ConjHilbert H) x - p, w⟫_ℂ).re = 0 := by
      rw [hDiff]
      change (⟪x - rvdResolventC K x, u⟫_ℂ +
        ⟪v, -((2⁻¹ : ℝ) • rvdT (H := H) K x)⟫_ℂ).re = 0
      have hConj :
          (⟪v, -((2⁻¹ : ℝ) • rvdT (H := H) K x)⟫_ℂ).re =
            (⟪-((2⁻¹ : ℝ) • rvdT (H := H) K x), v⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [Complex.add_re, hConj, ← Complex.add_re]
      exact hReZero u v hTuv hTvu
    have hIw : Complex.I • w ∈ S.toLinearConj.graph := S.toLinearConj.graph.smul_mem Complex.I hw
    rcases hIw with ⟨huI, hEqI⟩
    have hInnerIm : (⟪lpInl H (ConjHilbert H) x - p, w⟫_ℂ).im = 0 := by
      have hImEq : (⟪lpInl H (ConjHilbert H) x - p, w⟫_ℂ).im =
          -(⟪lpInl H (ConjHilbert H) x - p, Complex.I • w⟫_ℂ).re := by
        rw [inner_smul_right, Complex.I_mul_re]
        ring
      rw [hImEq, hDiff]
      let uI := (WithLp.ofLp (Complex.I • w)).1
      let vI := (WithLp.ofLp (Complex.I • w)).2.toConj
      have hvIEq : S.toFun ⟨uI, huI⟩ = vI := congrArg ConjHilbert.toConj hEqI
      have hTIuv : rvdT (H := H) K vI = ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) uI :=
        (tomitaClosedOp_apply_iff K hK huI vI).mp hvIEq
      have hTIvu : ((2 : ℝ) • (1 : H →L[ℝ] H) - rvdR (H := H) K) vI = rvdT (H := H) K uI := by
        have hInv := tomitaClosedOp_isInvolutive K hK
        have hvDom : vI ∈ S.dom := by
          rw [← hvIEq]
          exact hInv.1 ⟨uI, huI⟩
        have hSS : S.toFun ⟨vI, hvDom⟩ = uI := by
          have hSub : (⟨vI, hvDom⟩ : S.dom) = ⟨S.toFun ⟨uI, huI⟩, hInv.1 ⟨uI, huI⟩⟩ :=
            Subtype.ext hvIEq.symm
          rw [hSub, hInv.2 ⟨uI, huI⟩]
        exact ((tomitaClosedOp_apply_iff K hK hvDom uI).mp hSS).symm
      change -(⟪x - rvdResolventC K x, uI⟫_ℂ +
        ⟪vI, -((2⁻¹ : ℝ) • rvdT (H := H) K x)⟫_ℂ).re = 0
      have hConj :
          (⟪vI, -((2⁻¹ : ℝ) • rvdT (H := H) K x)⟫_ℂ).re =
            (⟪-((2⁻¹ : ℝ) • rvdT (H := H) K x), vI⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [Complex.add_re, hConj, ← Complex.add_re, hReZero uI vI hTIuv hTIvu, neg_zero]
    exact Complex.ext hInnerRe hInnerIm

/-- **Bridge Identity 1:** `(tomitaClosedOp K hK).modularResolvent = (2⁻¹ : ℝ) • (1 + rvdB K)`. -/
theorem tomitaClosedOp_modularResolvent_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (tomitaClosedOp K hK).modularResolvent = (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K) := by
  ext x
  change lpFst H (ConjHilbert H)
      ((tomitaClosedOp K hK).toLinearConj.graphProj (lpInl H (ConjHilbert H) x)) =
    rvdResolventC K x
  rw [tomitaClosedOp_graphProj_lpInl K hK x]
  rfl

theorem tomitaClosedOp_boundedOpB_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) :
    ((tomitaClosedOp K hK).toLinearConj.boundedOpB x).toConj =
      (2⁻¹ : ℝ) • rvdT (H := H) K x := by
  have h := congrArg (fun p => (lpSnd H (ConjHilbert H) p).toConj)
    (tomitaClosedOp_graphProj_lpInl K hK x)
  exact h

/-- **Bridge Identity 2:**
`(tomitaClosedOp K hK).modularHalfBounded = (2⁻¹ : ℝ) • cfc (fun b => √(1 - b^2)) (rvdB K)`. -/
theorem tomitaClosedOp_modularHalfBounded_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (tomitaClosedOp K hK).modularHalfBounded =
      (2⁻¹ : ℝ) • cfc (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (rvdB K) := by
  unfold ClosedDenselyDefinedAntilinearOp.modularHalfBounded ClosedDenselyDefinedOp.modFactor
  change cfc (fun r : ℝ => Real.sqrt (r * (1 - r))) (tomitaClosedOp K hK).modularResolvent = _
  rw [tomitaClosedOp_modularResolvent_eq K hK]
  have hSAB : IsSelfAdjoint (rvdB K) := rvdB_isSelfAdjoint K
  have hSpecB := spectrum_rvdB_subset_Icc K
  have hResCfc :
      (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K) =
        cfc (fun b : ℝ => (1 + b) / 2) (rvdB K) := by
    have hC1 : ContinuousOn (fun b : ℝ => 1 + b) (spectrum ℝ (rvdB K)) :=
      (continuous_const.add continuous_id).continuousOn
    have hAdd : (1 : H →L[ℂ] H) + rvdB K = cfc (fun b : ℝ => 1 + b) (rvdB K) := by
      rw [cfc_add (a := rvdB K) (fun _ : ℝ => (1 : ℝ)) (fun b : ℝ => b)
          continuousOn_const continuous_id.continuousOn,
        cfc_const_one ℝ (rvdB K), cfc_id' ℝ (rvdB K)]
    rw [hAdd, ← cfc_smul (2⁻¹ : ℝ) (fun b : ℝ => 1 + b) (rvdB K) hC1]
    refine cfc_congr fun b _ => ?_
    ring
  rw [hResCfc]
  have hCompCont :
      ContinuousOn (fun r : ℝ => Real.sqrt (r * (1 - r)))
        ((fun b : ℝ => (1 + b) / 2) '' spectrum ℝ (rvdB K)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).sqrt.continuousOn
  rw [← cfc_comp' (fun r : ℝ => Real.sqrt (r * (1 - r))) (fun b : ℝ => (1 + b) / 2)
    (rvdB K) hCompCont]
  have hCSqrt :
      ContinuousOn (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (spectrum ℝ (rvdB K)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
  rw [← cfc_smul (2⁻¹ : ℝ) (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (rvdB K) hCSqrt]
  refine cfc_congr fun b hb => ?_
  have hbIcc := hSpecB hb
  have hNonneg : 0 ≤ 1 - b ^ 2 := by nlinarith [hbIcc.1, hbIcc.2]
  have hAlg : ((1 + b) / 2) * (1 - (1 + b) / 2) = (2⁻¹ : ℝ) ^ 2 * (1 - b ^ 2) := by ring
  rw [hAlg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rfl

/-- **Bridge Identity 3 (Polar Factorization from `B = P + Q - 1`):**
`S ((1/2)(1 + B) x) = J ((1/2) √(1 - B²) x)` bridging `TomitaGraphPolar` to `rvdB K`. -/
theorem tomitaClosedOp_polar_eq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H)
    (hx : ((2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K)) x ∈ (tomitaClosedOp K hK).dom :=
      (tomitaClosedOp_modularResolvent_eq K hK ▸
        (tomitaClosedOp K hK).modularResolvent_mem_dom x)) :
    (tomitaClosedOp K hK).toFun ⟨((2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K)) x, hx⟩ =
      (tomitaClosedOp K hK).modularConjugation
        (((2⁻¹ : ℝ) • cfc (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (rvdB K)) x) := by
  have hRes := tomitaClosedOp_modularResolvent_eq K hK
  have hHalf := tomitaClosedOp_modularHalfBounded_eq K hK
  have hPol := (tomitaClosedOp K hK).toFun_modularResolvent_eq_conjugation_half x
  have hSub :
      (⟨((2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + rvdB K)) x, hx⟩ : (tomitaClosedOp K hK).dom) =
        ⟨(tomitaClosedOp K hK).modularResolvent x,
          (tomitaClosedOp K hK).modularResolvent_mem_dom x⟩ := by
    ext
    exact (congrArg (fun F : H →L[ℂ] H => F x) hRes).symm
  rw [hSub, hPol, hHalf]

theorem modularConjugation_comp_projK (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) :
    letI : CompleteSpace (symplCompSubmodule (H := H) K) :=
      completeSpace_symplCompSubmodule (H := H) K
    (tomitaClosedOp K hK).modularConjugation (projK (H := H) K x) =
      projK (H := H) (symplCompSubmodule (H := H) K)
        ((tomitaClosedOp K hK).modularConjugation x) := by
  let : CompleteSpace (symplCompSubmodule (H := H) K) :=
    completeSpace_symplCompSubmodule (H := H) K
  let S := tomitaClosedOp K hK
  let J := S.modularConjugation
  have hInv := tomitaClosedOp_isInvolutive K hK
  have hJM : ∀ y : H, J (S.modularHalfBounded y) = (2⁻¹ : ℝ) • rvdT (H := H) K y := by
    intro y
    have hPol := congrArg (fun F => (F y).toConj) S.toLinearConj.polar_factorization
    change J (S.modularHalfBounded y) = (S.toLinearConj.boundedOpB y).toConj at hPol
    rw [hPol, tomitaClosedOp_boundedOpB_eq K hK y]
  have hMJ : ∀ y : H, S.modularHalfBounded y = (2⁻¹ : ℝ) • rvdT (H := H) K (J y) := by
    intro y
    calc
      S.modularHalfBounded y = S.modularHalfBounded (J (J y)) := by
            rw [S.modularConjugation_involutive hInv y]
      _ = J (S.modularHalfBounded (J y)) :=
            S.modularHalfBounded_modularConjugation hInv (J y)
      _ = (2⁻¹ : ℝ) • rvdT (H := H) K (J y) := hJM (J y)
  have hResR : ∀ y : H, S.modularResolvent y = (2⁻¹ : ℝ) • rvdR (H := H) K y := by
    intro y
    rw [tomitaClosedOp_modularResolvent_eq K hK]
    exact congrArg (fun F : H →L[ℂ] H => F y) (rvdResolventC_eq_half_rvdR K)
  have hProjDecomp : projK (H := H) K x = S.modularResolvent x + J (S.modularHalfBounded x) := by
    rw [hResR x, hJM x]
    change projK (H := H) K x =
      (2⁻¹ : ℝ) • (projK (H := H) K x + projIK (H := H) K x) +
        (2⁻¹ : ℝ) • (projK (H := H) K x - projIK (H := H) K x)
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num),
      one_smul]
  rw [hProjDecomp, map_add, S.modularConjugation_modularResolvent hInv x,
    S.modularConjugation_involutive hInv, sub_apply, one_apply_eq_self, hMJ x, hResR (J x)]
  change (J x - (2⁻¹ : ℝ) • (projK (H := H) K (J x) + projIK (H := H) K (J x))) +
      (2⁻¹ : ℝ) • (projK (H := H) K (J x) - projIK (H := H) K (J x)) =
    projK (H := H) (symplCompSubmodule (H := H) K) (J x)
  rw [projK_symplComp K]
  change (J x - (2⁻¹ : ℝ) • (projK (H := H) K (J x) + projIK (H := H) K (J x))) +
      (2⁻¹ : ℝ) • (projK (H := H) K (J x) - projIK (H := H) K (J x)) =
    J x - projIK (H := H) K (J x)
  have hMid :
      (J x - ((2⁻¹ : ℝ) • projK (H := H) K (J x) + (2⁻¹ : ℝ) • projIK (H := H) K (J x))) +
          ((2⁻¹ : ℝ) • projK (H := H) K (J x) - (2⁻¹ : ℝ) • projIK (H := H) K (J x)) =
        J x - ((2⁻¹ : ℝ) • projIK (H := H) K (J x) + (2⁻¹ : ℝ) • projIK (H := H) K (J x)) := by
    abel
  have h2IK :
      (2⁻¹ : ℝ) • projIK (H := H) K (J x) + (2⁻¹ : ℝ) • projIK (H := H) K (J x) =
        projIK (H := H) K (J x) := by
    rw [← add_smul]
    norm_num
  rw [smul_add, smul_sub, hMid, h2IK]

/-- **Modular Conjugation Duality:** `J x ∈ K' ↔ x ∈ K`, where `K' = symplCompSubmodule K`. -/
theorem modularConjugation_mem_symplComp_iff (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (x : H) :
    (tomitaClosedOp K hK).modularConjugation x ∈ symplCompSubmodule (H := H) K ↔ x ∈ K := by
  let : CompleteSpace (symplCompSubmodule (H := H) K) :=
    completeSpace_symplCompSubmodule (H := H) K
  let S := tomitaClosedOp K hK
  let J := S.modularConjugation
  have hInv := tomitaClosedOp_isInvolutive K hK
  rw [← projK_eq_self_iff (symplCompSubmodule (H := H) K) (J x),
    ← modularConjugation_comp_projK K hK x,
    ← projK_eq_self_iff K x]
  constructor
  · intro h
    have h2 := congrArg J h
    rw [S.modularConjugation_involutive hInv, S.modularConjugation_involutive hInv] at h2
    exact h2
  · intro h
    exact congrArg J h

/-- Real-linear view of the modular conjugation `J : H →ₗ[ℝ] H`. -/
def tomitaConjugationRealLM (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    H →ₗ[ℝ] H where
  toFun x := (tomitaClosedOp K hK).modularConjugation x
  map_add' x y := map_add _ x y
  map_smul' r x := by
    have hR : (r : ℝ) • x = ((r : ℝ) : ℂ) • x := (algebraMap_smul ℂ r x).symm
    change (tomitaClosedOp K hK).modularConjugation (r • x) =
      r • (tomitaClosedOp K hK).modularConjugation x
    rw [hR, map_smulₛₗ, Complex.conj_ofReal]
    exact algebraMap_smul ℂ r _

/-- **Exact Subspace Image Law:** `J K = symplCompSubmodule K`. -/
theorem modularConjugation_map_K_eq_symplComp (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    K.map (tomitaConjugationRealLM K hK) = symplCompSubmodule (H := H) K := by
  let S := tomitaClosedOp K hK
  let J := S.modularConjugation
  have hInv := tomitaClosedOp_isInvolutive K hK
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (modularConjugation_mem_symplComp_iff K hK x).mpr hx
  · intro hy
    refine ⟨J y, ?_, S.modularConjugation_involutive hInv y⟩
    have hMem : J (J y) ∈ symplCompSubmodule (H := H) K := by
      rw [S.modularConjugation_involutive hInv y]
      exact hy
    exact (modularConjugation_mem_symplComp_iff K hK (J y)).mp hMem

private noncomputable def tomitaConjOp (S : ClosedDenselyDefinedAntilinearOp H)
    (X : H →L[ℂ] H) : H →L[ℂ] H where
  toLinearMap :=
    { toFun := fun x => S.modularConjugation (X (S.modularConjugation x))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ S.modularConjugation c x, map_smul X,
          map_smulₛₗ S.modularConjugation ((starRingEnd ℂ) c)]
        simp }
  cont := S.modularConjugation.continuous.comp (X.continuous.comp S.modularConjugation.continuous)

private noncomputable def tomitaConjHom (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    (H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun := tomitaConjOp S
  map_one' := by
    ext x
    exact S.modularConjugation_involutive hInv x
  map_mul' X Y := by
    ext x
    change S.modularConjugation (X (Y (S.modularConjugation x))) =
      S.modularConjugation
        (X (S.modularConjugation (S.modularConjugation (Y (S.modularConjugation x)))))
    rw [S.modularConjugation_involutive hInv]
  map_zero' := by
    ext x
    simp [tomitaConjOp]
  map_add' X Y := by
    ext x
    simp [tomitaConjOp, map_add]
  commutes' r := by
    ext x
    change S.modularConjugation ((r : ℂ) • S.modularConjugation x) = (r : ℂ) • x
    rw [map_smulₛₗ S.modularConjugation (r : ℂ), Complex.conj_ofReal,
      S.modularConjugation_involutive hInv]
  map_star' X := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    change ⟪y, S.modularConjugation ((star X) (S.modularConjugation x))⟫_ℂ =
      ⟪y, (star (tomitaConjOp S X)) x⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint (tomitaConjOp S X),
      ContinuousLinearMap.adjoint_inner_right]
    have h1 :
        ⟪y, S.modularConjugation ((star X) (S.modularConjugation x))⟫_ℂ =
          ⟪(star X) (S.modularConjugation x), S.modularConjugation y⟫_ℂ := by
      nth_rw 1 [← S.modularConjugation_involutive hInv y]
      exact S.modularConjugation_antiunitary_all hInv (S.modularConjugation y)
        ((star X) (S.modularConjugation x))
    rw [h1, ContinuousLinearMap.star_eq_adjoint X, ContinuousLinearMap.adjoint_inner_left]
    change ⟪S.modularConjugation x, X (S.modularConjugation y)⟫_ℂ =
      ⟪S.modularConjugation (X (S.modularConjugation y)), x⟫_ℂ
    nth_rw 2 [← S.modularConjugation_involutive hInv x]
    exact (S.modularConjugation_antiunitary_all hInv (X (S.modularConjugation y))
      (S.modularConjugation x)).symm

private theorem continuous_tomitaConjHom (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    Continuous (tomitaConjHom S hInv) := by
  have hBound : ∀ X : H →L[ℂ] H, ‖tomitaConjHom S hInv X‖ ≤ ‖X‖ := by
    intro X
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x => ?_
    have hNormJ : ∀ z : H, ‖S.modularConjugation z‖ = ‖z‖ := by
      intro z
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), S.modularConjugation_antiunitary_all hInv z z]
    calc
      ‖S.modularConjugation (X (S.modularConjugation x))‖
          = ‖X (S.modularConjugation x)‖ := hNormJ _
      _ ≤ ‖X‖ * ‖S.modularConjugation x‖ := X.le_opNorm _
      _ = ‖X‖ * ‖x‖ := by rw [hNormJ x]
  exact AddMonoidHomClass.continuous_of_bound (tomitaConjHom S hInv) 1
    fun X => by simpa using hBound X

/-- **Gap-Free Modular Conjugation–Flow Commutation:**
`J Δ^{it} = Δ^{it} J` (`J Δ^{it} J = Δ^{it}`), without any spectral-gap assumption
on `R = (1 + Δ)⁻¹`. -/
theorem modularConjugation_comm_modularFlow (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K)
    (t : ℝ) (x : H) :
    (tomitaClosedOp K hK).modularConjugation (rvdModularFlow K hK t x) =
      rvdModularFlow K hK t ((tomitaClosedOp K hK).modularConjugation x) := by
  let S := tomitaClosedOp K hK
  let J := S.modularConjugation
  let R := rvdResolventC K
  let A := coreA (rvdB K)
  have hInv := tomitaClosedOp_isInvolutive K hK
  have hSAR : IsSelfAdjoint R := resolventFromB_isSelfAdjoint (rvdB_isSelfAdjoint K)
  have hSpec := spectrum_rvdResolventC_subset_Icc K
  have hJRes : ∀ z : H, J (R z) = (1 - R) (J z) := by
    intro z
    have hM := S.modularConjugation_modularResolvent hInv z
    rw [tomitaClosedOp_modularResolvent_eq K hK] at hM
    exact hM
  have hJOneSubRes : ∀ z : H, J ((1 - R) z) = R (J z) := by
    intro z
    have hM := S.modularResolvent_comp_modularConjugation hInv z
    rw [tomitaClosedOp_modularResolvent_eq K hK] at hM
    exact hM.symm
  have hJA : ∀ z : H, J (A z) = A (J z) := by
    intro z
    change J (R ((1 - R) z)) = R ((1 - R) (J z))
    rw [hJRes, hJOneSubRes]
    change ((1 - R) * R) (J z) = (R * (1 - R)) (J z)
    rw [sub_mul, mul_sub, one_mul, mul_one]
  have hConjR : tomitaConjHom S hInv R = 1 - R := by
    ext z
    change J (R (J z)) = (1 - R) z
    rw [hJRes, S.modularConjugation_involutive hInv]
  have hIdOneSub : (1 - R) = cfc (fun r : ℝ => 1 - r) R := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) R continuousOn_const
      continuous_id.continuousOn, cfc_const_one ℝ R, cfc_id' ℝ R]
  have hImg : (fun r : ℝ => 1 - r) '' spectrum ℝ R ⊆ Set.Icc 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨sub_nonneg.mpr (hSpec hr).2, by linarith [(hSpec hr).1]⟩
  have hCCos : ContinuousOn (φCos t) (spectrum ℝ R) := (continuousOn_φCos t).mono hSpec
  have hCSin : ContinuousOn (φSin t) (spectrum ℝ R) := (continuousOn_φSin t).mono hSpec
  have hPhiCont := continuous_tomitaConjHom S hInv
  have hSAR1 : IsSelfAdjoint (tomitaConjHom S hInv R) := by
    rw [IsSelfAdjoint, ← map_star, hSAR.star_eq]
  have hConjCos :
      tomitaConjHom S hInv (cfc (φCos t) R) = cfc (φCos t) R := by
    rw [(tomitaConjHom S hInv).map_cfc (φCos t) R hCCos hPhiCont hSAR hSAR1, hConjR, hIdOneSub,
      ← cfc_comp' (φCos t) (fun r : ℝ => 1 - r) R ((continuousOn_φCos t).mono hImg)]
    exact cfc_congr fun r _ => φCos_one_sub t r
  have hConjSin :
      tomitaConjHom S hInv (cfc (φSin t) R) = -cfc (φSin t) R := by
    rw [(tomitaConjHom S hInv).map_cfc (φSin t) R hCSin hPhiCont hSAR hSAR1, hConjR, hIdOneSub,
      ← cfc_comp' (φSin t) (fun r : ℝ => 1 - r) R ((continuousOn_φSin t).mono hImg)]
    have hNeg := cfc_congr (a := R) (f := fun r => φSin t (1 - r)) (g := fun r => -φSin t r)
      fun r _ => φSin_one_sub t r
    rw [hNeg, cfc_neg _ R]
  have hJCore : ∀ y : H, J (coreFlow (rvdB K) t y) = coreFlow (rvdB K) t (J y) := by
    intro y
    have hCosY : J (cfc (φCos t) R y) = cfc (φCos t) R (J y) := by
      have h := congrArg (fun F : H →L[ℂ] H => F (J y)) hConjCos
      change J (cfc (φCos t) R (J (J y))) = _ at h
      rwa [S.modularConjugation_involutive hInv y] at h
    have hSinY : J (cfc (φSin t) R y) = -cfc (φSin t) R (J y) := by
      have h := congrArg (fun F : H →L[ℂ] H => F (J y)) hConjSin
      change J (cfc (φSin t) R (J (J y))) = _ at h
      rwa [S.modularConjugation_involutive hInv y] at h
    change J (cfc (φCos t) R y + Complex.I • cfc (φSin t) R y) =
      cfc (φCos t) R (J y) + Complex.I • cfc (φSin t) R (J y)
    rw [map_add, map_smulₛₗ J Complex.I, Complex.conj_I, hCosY, hSinY, neg_smul, smul_neg,
      neg_neg]
  have hOnRange : ∀ y : H,
      J (rvdModularFlow K hK t (A y)) = rvdModularFlow K hK t (J (A y)) := by
    intro y
    change J (rvdModularFlow K hK t (coreA (rvdB K) y)) =
      rvdModularFlow K hK t (J (coreA (rvdB K) y))
    unfold rvdModularFlow
    rw [modularFlow_apply_coreA, hJCore y, hJA y]
    exact (modularFlow_apply_coreA (rvdB K) (rvdB_isSelfAdjoint K) (rvdB_norm_le_one K)
      (one_add_rvdB_injective K hK) (one_sub_rvdB_injective K hK) t (J y)).symm
  have hDense := denseRange_coreA (rvdB_isSelfAdjoint K) (one_add_rvdB_injective K hK)
    (one_sub_rvdB_injective K hK)
  refine hDense.induction ?_ (isClosed_eq
    (J.continuous.comp (rvdModularFlow K hK t).continuous)
    ((rvdModularFlow K hK t).continuous.comp J.continuous)) x
  rintro _ ⟨y, rfl⟩
  exact hOnRange y

omit [CompleteSpace H] in
theorem rotated_IMapLIE_eq_imaginarySubmodule (K : Submodule ℝ H) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge.rotated K (IMapLIE H) =
      ImaginarySubmodule (H := H) K := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rfl

/-- **Cutting–Tomita Bridge:**
Connects `RieffelVanDaeleLongoCuttingBridge.cutting`, `polarizer`, and
`RieffelVanDaeleLongoCuttingGraph.CutPair` on `K` and `symplCompSubmodule K` with
`rvdB`, `tomitaClosedOp`, `J K = symplCompSubmodule K`, and `J Δ^{it} J = Δ^{it}`:
1. On `z ∈ K ⊔ iK`, `cutting K (iK)` selects `y` solving `CutPair P_K P_{iK} z y` and
   `tomitaClosedOp K hK` acts as `2 y - z`.
2. For every `x : H`, `(rvdBReal K x, projK K x)` solves `CutPair P_K P_{K'}`, and when the
   factor condition `K ⊓ K' = ⊥` holds, `cutting K K'` selects `projK K x` at `rvdBReal K x`
   and `rvdBReal K` is injective with dense range.
3. On `x ∈ K`, `IMap H (polarizer K (IMapLIE H) x) = rvdB K x`.
4. `J K = symplCompSubmodule K` and `J Δ^{it} J = Δ^{it}`. -/
theorem cuttingGraph_tomita_bridge (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] (hK : IsStandardSubspace (H := H) K) :
    (∀ z : ↥(K ⊔ ImaginarySubmodule (H := H) K),
      ∃ hzDom : (z : H) ∈ (tomitaClosedOp K hK).dom,
      ∃ hzCut : (z : H) ∈ (cutting K (ImaginarySubmodule (H := H) K) hK.2).domain,
        let y := cutting K (ImaginarySubmodule (H := H) K) hK.2 ⟨(z : H), hzCut⟩
        CutPair (projK (H := H) K).toLinearMap (projIK (H := H) K).toLinearMap (z : H) y ∧
          (tomitaClosedOp K hK).toFun ⟨(z : H), hzDom⟩ = (2 : ℝ) • y - (z : H)) ∧
    (∀ x : H,
      letI : CompleteSpace (symplCompSubmodule (H := H) K) :=
        completeSpace_symplCompSubmodule (H := H) K
      CutPair (projK (H := H) K).toLinearMap
        (projK (H := H) (symplCompSubmodule (H := H) K)).toLinearMap
        (rvdBReal K x) (projK (H := H) K x)) ∧
    (letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
      ∀ x ∈ K, IMap H (polarizer K (IMapLIE H) x) = rvdB K x) ∧
    (K.map (tomitaConjugationRealLM K hK) = symplCompSubmodule (H := H) K) ∧
    (∀ (t : ℝ) (x : H),
      (tomitaClosedOp K hK).modularConjugation (rvdModularFlow K hK t x) =
        rvdModularFlow K hK t ((tomitaClosedOp K hK).modularConjugation x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hzCut : (z : H) ∈ (cutting K (ImaginarySubmodule (H := H) K) hK.2).domain := by
      rw [cutting_domain_eq hK.2]
      exact z.2
    have hSpec := cutting_spec hK.2 ⟨(z : H), hzCut⟩
    let y := cutting K (ImaginarySubmodule (H := H) K) hK.2 ⟨(z : H), hzCut⟩
    have hPair : CutPair (projK (H := H) K).toLinearMap (projIK (H := H) K).toLinearMap
        (z : H) y := by
      refine ⟨(projK_eq_self_iff K y).mpr hSpec.1, (projIK_eq_self_iff K ((z : H) - y)).mpr hSpec.2⟩
    have hExt := tomitaClosedOp_extends_tomitaOnStandard K hK z
    rcases hExt with ⟨hzDom, hFun⟩
    refine ⟨hzDom, hzCut, hPair, ?_⟩
    rw [hFun]
    let p := (decompositionEquiv (H := H) K hK).symm z
    have hzDecomp : (z : H) = (p.1 : H) + (p.2 : H) := by
      have hp := (decompositionEquiv (H := H) K hK).apply_symm_apply z
      exact (congrArg (fun t : ↥(K ⊔ ImaginarySubmodule (H := H) K) => (t : H)) hp).symm
    have hS : (TomitaOnStandard (H := H) K hK z : H) = (p.1 : H) - (p.2 : H) := by
      change ((decompositionEquiv (H := H) K hK) (tomitaProd (H := H) K p) : H) = _
      simp [decompositionEquiv, addToSupMap, tomitaProd, sub_eq_add_neg]
    have hyEq : cutting K (ImaginarySubmodule (H := H) K) hK.2 ⟨(z : H), hzCut⟩ = (p.1 : H) := by
      apply cutting_eq_of_split hK.2 ⟨(z : H), hzCut⟩ (p.1 : H) p.1.2
      rw [hzDecomp, add_sub_cancel_left]
      exact p.2.2
    change (TomitaOnStandard (H := H) K hK z : H) =
      (2 : ℝ) • cutting K (ImaginarySubmodule (H := H) K) hK.2 ⟨(z : H), hzCut⟩ - (z : H)
    rw [hS, hyEq, hzDecomp, two_smul]
    abel
  · intro x
    let : CompleteSpace (symplCompSubmodule (H := H) K) :=
      completeSpace_symplCompSubmodule (H := H) K
    refine ⟨?_, ?_⟩
    · change projK (H := H) K (projK (H := H) K x) = projK (H := H) K x
      exact (projK_eq_self_iff K _).mpr (projK_apply_mem K x)
    · change projK (H := H) (symplCompSubmodule (H := H) K)
          (rvdBReal K x - projK (H := H) K x) = rvdBReal K x - projK (H := H) K x
      rw [projK_symplComp K]
      have hSub : rvdBReal K x - projK (H := H) K x = -((1 - projIK (H := H) K) x) := by
        change (projK (H := H) K x + projIK (H := H) K x - x) - projK (H := H) K x =
          -(x - projIK (H := H) K x)
        abel
      rw [hSub, map_neg]
      congr 1
      have hIdem : (1 - projIK (H := H) K) * (1 - projIK (H := H) K) = 1 - projIK (H := H) K := by
        rw [sub_mul, one_mul, mul_sub, mul_one, projIK_mul_self]
        abel
      exact congrArg (fun F : H →L[ℝ] H => F x) hIdem
  · intro x hx
    let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    let : K.HasOrthogonalProjection := inferInstance
    change IMap H (-K.starProjection (IMapLIE H x)) = rvdB K x
    rw [map_neg, IMapLIE_apply]
    have hRot : K.starProjection (IMap H x) =
        IMap H ((rotated K (IMapLIE H)).starProjection x) :=
      phase_projection_rotated K (IMapLIE H) (fun y => by
        change (Complex.I : ℂ) • ((Complex.I : ℂ) • y) = -y
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]) x
    have hII : ∀ v : H, IMap H (IMap H v) = -v := fun v => by
      change (Complex.I : ℂ) • ((Complex.I : ℂ) • v) = -v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hRot, hII, neg_neg]
    have hPK : projK (H := H) K x = x := (projK_eq_self_iff K x).mpr hx
    have hPIK : (rotated K (IMapLIE H)).starProjection x = projIK (H := H) K x := rfl
    rw [hPIK, rvdB_apply]
    change projIK (H := H) K x = projK (H := H) K x + projIK (H := H) K x - x
    rw [hPK]
    abel
  · exact modularConjugation_map_K_eq_symplComp K hK
  · exact modularConjugation_comm_modularFlow K hK

/-- Factor-condition specialization of `cuttingGraph_tomita_bridge`: when `K ⊓ K' = ⊥`,
`rvdBReal K` is injective with dense range and `cutting K K'` selects `projK K x` at
`rvdBReal K x`. -/
theorem cutting_factor_rvdBReal_eq_projK (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hFac : K ⊓ symplCompSubmodule (H := H) K = ⊥) :
    Function.Injective (rvdBReal K) ∧
      DenseRange (rvdBReal K) ∧
      ∀ x : H, ∃ hx : rvdBReal K x ∈ (cutting K (symplCompSubmodule (H := H) K) hFac).domain,
        cutting K (symplCompSubmodule (H := H) K) hFac ⟨rvdBReal K x, hx⟩ =
          projK (H := H) K x := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hI : ∀ y : H, IMapLIE H (IMapLIE H y) = -y := fun y => by
    change (Complex.I : ℂ) • ((Complex.I : ℂ) • y) = -y
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hRot : (rotated K (IMapLIE H))ᗮ = symplCompSubmodule (H := H) K := rfl
  have hFac' : K ⊓ (rotated K (IMapLIE H))ᗮ = ⊥ := hFac
  have hOv : InfoGeometry.Core.UniversalTwoIdempotentClifford.overlap
      K.starProjection (rotated K (IMapLIE H)).starProjection = rvdBReal K := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hOv]
    exact overlap_injective_of_factor K (IMapLIE H) hI hFac'
  · rw [← hOv]
    exact overlap_denseRange_of_factor K (IMapLIE H) hI hFac'
  · intro x
    have hx := overlap_mem_cutting_domain K (rotated K (IMapLIE H)) hFac' x
    have ha := cutting_apply_overlap K (rotated K (IMapLIE H)) hFac' x
    exact ⟨hx, ha⟩

end ClosedTomitaAndPolarBridge

end InfoGeometry.Analysis.RieffelVanDaeleTomitaPolarAdapter
