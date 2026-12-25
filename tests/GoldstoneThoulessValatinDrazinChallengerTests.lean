/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Gate 2 Challenger & Boundary Regression Tests: Goldstone–Thouless–Valatin–Drazin

Adversarial, boundary, and sharpness probes for:
1. Non-trivial `5 × 5` mixed operator (`2 × 2` non-diagonal invertible core with `det ≠ 0`
   + index-2 Goldstone Jordan block + index-1 zero mode) exercising `Index2Drazin.unique`,
   `isCompl_range_M_sq_ker_M_sq`, `coreLinearEquiv` inverse round-trip,
   `radRestriction_sq_eq_zero`, and `MD_eq_zero_on_ker_M_sq` on mixed core+radical vectors.
2. Sharpness boundary of the projector obstruction:
   - asymmetric/oblique rank-2 matrix (`M² ≠ 0`, `Mᵀ ≠ M`) with `ker M ∩ range M ≠ ⊥`
     against an oblique projector onto `range M` via `projector_range_not_commute_of_ker_inter_range_ne_bot`,
     plus `orthogonal_projector_range_not_commute_of_ker_inter_range_ne_bot` on `EuclideanSpace ℝ (Fin 3)`;
   - normal / index-1 converse (`ker M ∩ range M = ⊥`) on both `diag(1, 0)` and a non-diagonal
     symmetric rank-1 matrix where `M` DOES commute with its Moore–Penrose / Drazin range projector.
3. Non-diagonal complex Block-RPA witness (`Aᴴ = A`, `A ≠ Aᵀ`, `Bᵀ = B`, `Bᴴ ≠ B`) verifying
   `rpaMetric_mul_rpaMatrix_hermitian`, `rpaMatrix_krein_selfAdjoint`,
   `i_smul_rpaMatrix_krein_skew`, `rpaMatrix_infinitesimal_symplectic`, AND the explicit sign
   obstruction `rpaMetric * rpaMatrix A B + (rpaMatrix A B)ᴴ * rpaMetric ≠ 0`.
4. `ParabolicSouriauFlow`, `DikinEllipsoidFlatness`, and `PartitionBridge` boundary probes:
   - `parabolicFlow (-t) ∘ parabolicFlow t = id`, non-commutation with `J`, and simultaneous
     parabolic flow + core/gauge contamination invariance;
   - `dikinEllipsoid` unboundedness along `q ∈ ker M` contrasting with boundedness in a pure
     core direction (`stab x x > r² → x ∉ dikinEllipsoid`);
   - `CoreRadicalPartition.ofIndex2Drazin`, `symplectic_orthogonality_bridge`, and
     `moorePenrose_partition_failure (7 / 3)`.
5. OpenGauss Trap T16 explicit matrix non-commutativity witnesses across all matrix carriers.
-/

set_option autoImplicit false

namespace GoldstoneThoulessValatinDrazinChallengerTests

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge

-- ============================================================================
-- Section 1: Non-Trivial 5×5 Mixed Core + Goldstone + Index-1 Zero Mode
-- ============================================================================

section Fin5MixedFittingBoundary

/-- `5 × 5` non-diagonalizable operator combining:
    - a non-diagonal `2 × 2` core block `[[1, 2], [-1, 3]]` (`det = 5 ≠ 0`),
    - an index-2 Goldstone Jordan block `[[0, 3], [0, 0]]`,
    - an index-1 zero mode `[0]`. -/
private def mat5Mixed : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 1, 2, 0, 0, 0;
     -1, 3, 0, 0, 0;
      0, 0, 0, 3, 0;
      0, 0, 0, 0, 0;
      0, 0, 0, 0, 0]

private noncomputable def mat5MixedD : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3 / 5, -2 / 5, 0, 0, 0;
     1 / 5,  1 / 5, 0, 0, 0;
         0,      0, 0, 0, 0;
         0,      0, 0, 0, 0;
         0,      0, 0, 0, 0]

theorem challenger_fin5_core_det_nonzero :
    (!![(1 : ℝ), 2; -1, 3]).det ≠ 0 := by
  simp [Matrix.det_fin_two]
  norm_num

private lemma mat5Mixed_drazin :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse
      (mulVecLinear mat5Mixed) (mulVecLinear mat5MixedD) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · change (mulVecLinear mat5Mixed).comp (mulVecLinear mat5MixedD) =
      (mulVecLinear mat5MixedD).comp (mulVecLinear mat5Mixed)
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat5Mixed, mat5MixedD, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  · change (mulVecLinear mat5MixedD).comp
      ((mulVecLinear mat5Mixed).comp (mulVecLinear mat5MixedD)) =
      mulVecLinear mat5MixedD
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat5Mixed, mat5MixedD, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  · have hpow : mat5Mixed ^ 3 * mat5MixedD = mat5Mixed ^ 2 := by
      rw [pow_succ, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat5Mixed, mat5MixedD, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
    have hA2 : (mulVecLinear mat5Mixed) ^ 2 = mulVecLinear (mat5Mixed ^ 2) := by
      rw [pow_two, pow_two]
      exact mulVecLinear_mul _ _
    have hA3 : (mulVecLinear mat5Mixed) ^ 3 = mulVecLinear (mat5Mixed ^ 3) := by
      rw [pow_succ, hA2]
      exact mulVecLinear_mul _ _
    calc (mulVecLinear mat5Mixed) ^ (2 + 1) * mulVecLinear mat5MixedD
        = (mulVecLinear (mat5Mixed ^ 3)).comp (mulVecLinear mat5MixedD) := by
            rw [show 2 + 1 = 3 by norm_num, hA3]; rfl
      _ = mulVecLinear (mat5Mixed ^ 3 * mat5MixedD) := mulVecLinear_mul _ _
      _ = mulVecLinear (mat5Mixed ^ 2) := congrArg mulVecLinear hpow
      _ = (mulVecLinear mat5Mixed) ^ 2 := hA2.symm

/-- Constructive `5 × 5` mixed `Index2Drazin` witness. -/
noncomputable def witnessFin5Mixed : Index2Drazin ℝ (Fin 5 → ℝ) :=
  Index2Drazin.ofIsDrazinInverse mat5Mixed_drazin

theorem challenger_fin5_mixed_fitting_boundary :
    let D := witnessFin5Mixed
    let vCore : Fin 5 → ℝ := ![1, -2, 0, 0, 0]
    let qGold : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
    let uGold : Fin 5 → ℝ := ![0, 0, 0, 1, 0]
    let zIdx1 : Fin 5 → ℝ := ![0, 0, 0, 0, 1]
    let rMix : Fin 5 → ℝ := ![0, 0, 2, 5, 7]
    let vMix : Fin 5 → ℝ := ![1, -2, 2, 5, 7]
    (∀ D' : Index2Drazin ℝ (Fin 5 → ℝ), D'.M = D.M →
      D'.MD = D.MD ∧ D'.Pcore = D.Pcore ∧ D'.Qrad = D.Qrad) ∧
    IsCompl (LinearMap.range (D.M.comp D.M)) (LinearMap.ker (D.M.comp D.M)) ∧
    (∃ hvCore : vCore ∈ LinearMap.range (D.M.comp D.M),
      D.coreLinearEquiv (D.coreLinearEquiv.symm ⟨vCore, hvCore⟩) = ⟨vCore, hvCore⟩ ∧
      D.coreLinearEquiv.symm (D.coreLinearEquiv ⟨vCore, hvCore⟩) = ⟨vCore, hvCore⟩ ∧
      (D.coreLinearEquiv.symm ⟨vCore, hvCore⟩ : Fin 5 → ℝ) = ![7 / 5, -1 / 5, 0, 0, 0]) ∧
    D.radRestriction.comp D.radRestriction = 0 ∧
    D.M uGold = (3 : ℝ) • qGold ∧
    D.M uGold ≠ 0 ∧
    D.M (D.M uGold) = 0 ∧
    D.M zIdx1 = 0 ∧
    D.MD rMix = 0 ∧
    (D.Pcore vMix = vCore ∧ D.Qrad vMix = rMix ∧
      D.MD (D.Qrad vMix) = 0 ∧ D.MD vMix = D.MD vCore) := by
  intro D vCore qGold uGold zIdx1 rMix vMix
  have hvCore_P : D.Pcore vCore = vCore := by
    change mat5Mixed.mulVec (mat5MixedD.mulVec vCore) = vCore
    ext i
    fin_cases i <;>
      simp [mat5Mixed, mat5MixedD, Matrix.mulVec, dotProduct, Fin.sum_univ_five, vCore] <;>
      norm_num
  have hvCore_mem : vCore ∈ LinearMap.range (D.M.comp D.M) := by
    rw [D.range_M_sq_eq_range_Pcore]
    exact ⟨vCore, hvCore_P⟩
  have hSymm_val : (D.coreLinearEquiv.symm ⟨vCore, hvCore_mem⟩ : Fin 5 → ℝ) =
      ![7 / 5, -1 / 5, 0, 0, 0] := by
    change mat5MixedD.mulVec vCore = ![7 / 5, -1 / 5, 0, 0, 0]
    ext i
    fin_cases i <;>
      simp [mat5MixedD, Matrix.mulVec, dotProduct, Fin.sum_univ_five, vCore] <;>
      norm_num
  have hMu : D.M uGold = (3 : ℝ) • qGold := by
    change mat5Mixed.mulVec uGold = (3 : ℝ) • qGold
    ext i
    fin_cases i <;>
      simp [mat5Mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_five, uGold, qGold]
  have hMu_ne : D.M uGold ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    rw [hMu] at h2
    simp [qGold] at h2
  have hM2u : D.M (D.M uGold) = 0 := by
    change mat5Mixed.mulVec (mat5Mixed.mulVec uGold) = 0
    ext i
    fin_cases i <;>
      simp [mat5Mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_five, uGold]
  have hMz : D.M zIdx1 = 0 := by
    change mat5Mixed.mulVec zIdx1 = 0
    ext i
    fin_cases i <;>
      simp [mat5Mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_five, zIdx1]
  have hrMix_ker : rMix ∈ LinearMap.ker (D.M.comp D.M) := by
    change mat5Mixed.mulVec (mat5Mixed.mulVec rMix) = 0
    ext i
    fin_cases i <;>
      simp [mat5Mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_five, rMix]
  have hMD_rMix : D.MD rMix = 0 := D.MD_eq_zero_on_ker_M_sq rMix hrMix_ker
  have hvMix_eq : vMix = vCore + rMix := by
    ext i
    fin_cases i <;> simp [vMix, vCore, rMix]
  have hPvMix : D.Pcore vMix = vCore := by
    have hPrMix : D.Pcore rMix = 0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hrMix_ker
    rw [hvMix_eq, map_add, hvCore_P, hPrMix, add_zero]
  have hQvMix : D.Qrad vMix = rMix := by
    have hQvCore : D.Qrad vCore = 0 := by
      change vCore - D.Pcore vCore = 0
      rw [hvCore_P, sub_self]
    have hQrMix : D.Qrad rMix = rMix := D.Qrad_apply_eq_self_of_M_sq_eq_zero hrMix_ker
    rw [hvMix_eq, map_add, hQvCore, hQrMix, zero_add]
  have hMD_QvMix : D.MD (D.Qrad vMix) = 0 := by
    rw [hQvMix]
    exact hMD_rMix
  have hMD_vMix : D.MD vMix = D.MD vCore := by
    rw [hvMix_eq, map_add, hMD_rMix, add_zero]
  refine ⟨fun D' hM => ⟨Index2Drazin.unique hM, Index2Drazin.Pcore_eq_of_M_eq hM,
      Index2Drazin.Qrad_eq_of_M_eq hM⟩,
    D.isCompl_range_M_sq_ker_M_sq,
    ⟨hvCore_mem, D.coreLinearEquiv.apply_symm_apply _,
      D.coreLinearEquiv.symm_apply_apply _, hSymm_val⟩,
    D.radRestriction_sq_eq_zero, hMu, hMu_ne, hM2u, hMz, hMD_rMix,
    ⟨hPvMix, hQvMix, hMD_QvMix, hMD_vMix⟩⟩

end Fin5MixedFittingBoundary

-- ============================================================================
-- Section 2: Projector Obstruction Boundary (Oblique vs Normal/Index-1)
-- ============================================================================

section ProjectorObstructionBoundary

/-- Asymmetric rank-2 matrix (`M² ≠ 0`, `Mᵀ ≠ M`) with oblique overlap
    `q = ![1, 1, 0] ∈ ker M ∩ range M`. -/
private def mat3Oblique : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -2, 3;
     0,  0, 1;
     0,  0, 0]

/-- Oblique non-symmetric idempotent projector onto `range mat3Oblique = {y | y 2 = 0}`. -/
private def proj3Oblique : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0,  5;
     0, 1, -3;
     0, 0,  0]

private lemma mat3Oblique_ker_inter_range_ne_bot :
    LinearMap.ker (mulVecLinear mat3Oblique) ⊓
      LinearMap.range (mulVecLinear mat3Oblique) ≠ ⊥ := by
  intro hbot
  let q : Fin 3 → ℝ := ![1, 1, 0]
  let u : Fin 3 → ℝ := ![0, 1, 1]
  have hq_ker : q ∈ LinearMap.ker (mulVecLinear mat3Oblique) := by
    change mat3Oblique.mulVec q = 0
    ext i
    fin_cases i <;> simp [mat3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q]
  have hq_range : q ∈ LinearMap.range (mulVecLinear mat3Oblique) := by
    refine ⟨u, ?_⟩
    change mat3Oblique.mulVec u = q
    ext i
    (fin_cases i <;> simp [mat3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q, u]);
      norm_num
  have hmem : q ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := by
    rw [← hbot]
    exact ⟨hq_ker, hq_range⟩
  rw [Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  simp [q] at h0

theorem challenger_oblique_asymmetric_projector_obstruction :
    mat3Obliqueᵀ ≠ mat3Oblique ∧
    mat3Oblique * mat3Oblique ≠ 0 ∧
    (mulVecLinear proj3Oblique).comp (mulVecLinear proj3Oblique) = mulVecLinear proj3Oblique ∧
    LinearMap.range (mulVecLinear proj3Oblique) = LinearMap.range (mulVecLinear mat3Oblique) ∧
    (mulVecLinear mat3Oblique).comp (mulVecLinear proj3Oblique) ≠
      (mulVecLinear proj3Oblique).comp (mulVecLinear mat3Oblique) ∧
    mat3Oblique * proj3Oblique ≠ proj3Oblique * mat3Oblique := by
  have hAsym : mat3Obliqueᵀ ≠ mat3Oblique := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    simp [mat3Oblique] at h01
  have hNotSq0 : mat3Oblique * mat3Oblique ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    simp [mat3Oblique, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hIdem :
      (mulVecLinear proj3Oblique).comp (mulVecLinear proj3Oblique) =
        mulVecLinear proj3Oblique := by
    rw [mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj3Oblique, Matrix.mul_apply, Fin.sum_univ_three]
  have hRange :
      LinearMap.range (mulVecLinear proj3Oblique) =
        LinearMap.range (mulVecLinear mat3Oblique) := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      refine ⟨![(proj3Oblique.mulVec v 0 - 3 * proj3Oblique.mulVec v 1) / 2, 0,
        proj3Oblique.mulVec v 1], ?_⟩
      change mat3Oblique.mulVec _ = proj3Oblique.mulVec v
      ext i
      (fin_cases i <;>
        simp [mat3Oblique, proj3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three]);
        ring
    · rintro y ⟨v, rfl⟩
      refine ⟨mat3Oblique.mulVec v, ?_⟩
      change proj3Oblique.mulVec (mat3Oblique.mulVec v) = mat3Oblique.mulVec v
      ext i
      fin_cases i <;>
        simp [mat3Oblique, proj3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hNoCommLin :=
    projector_range_not_commute_of_ker_inter_range_ne_bot
      (mulVecLinear mat3Oblique) (mulVecLinear proj3Oblique)
      hIdem hRange mat3Oblique_ker_inter_range_ne_bot
  have hNoCommMat : mat3Oblique * proj3Oblique ≠ proj3Oblique * mat3Oblique := by
    intro h
    apply hNoCommLin
    rw [mulVecLinear_mul, mulVecLinear_mul, h]
  exact ⟨hAsym, hNotSq0, hIdem, hRange, hNoCommLin, hNoCommMat⟩

/-- Orthogonal projector obstruction on `EuclideanSpace ℝ (Fin 3)` for `mat3Oblique`. -/
theorem challenger_euclidean_starProjection_obstruction :
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
    let M : Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (e.symm.toLinearMap.comp (mulVecLinear mat3Oblique)).comp e.toLinearMap
    M.comp (LinearMap.range M).starProjection.toLinearMap ≠
      (LinearMap.range M).starProjection.toLinearMap.comp M := by
  intro e M
  apply orthogonal_projector_range_not_commute_of_ker_inter_range_ne_bot M
  intro hbot
  let q : EuclideanSpace ℝ (Fin 3) := e.symm ![1, 1, 0]
  let u : EuclideanSpace ℝ (Fin 3) := e.symm ![0, 1, 1]
  have hq_ker : q ∈ LinearMap.ker M := by
    change e.symm (mat3Oblique.mulVec (e (e.symm ![1, 1, 0]))) = 0
    rw [e.apply_symm_apply]
    have h0 : mat3Oblique.mulVec ![1, 1, 0] = 0 := by
      ext i
      fin_cases i <;> simp [mat3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h0, map_zero]
  have hq_range : q ∈ LinearMap.range M := by
    refine ⟨u, ?_⟩
    change e.symm (mat3Oblique.mulVec (e (e.symm ![0, 1, 1]))) = e.symm ![1, 1, 0]
    rw [e.apply_symm_apply]
    congr 1
    ext i
    (fin_cases i <;> simp [mat3Oblique, Matrix.mulVec, dotProduct, Fin.sum_univ_three]); norm_num
  have hmem : q ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hbot]
    exact ⟨hq_ker, hq_range⟩
  rw [Submodule.mem_bot] at hmem
  have hq0 : (![1, 1, 0] : Fin 3 → ℝ) = 0 := by
    simpa [q] using congrArg e hmem
  have h0 := congrFun hq0 0
  simp at h0

/-- Sharpness / converse boundary: on normal index-1 rank-deficient matrices with
    `ker M ∩ range M = ⊥` (both `diag(1, 0)` and a non-diagonal symmetric rank-1 matrix),
    `M` DOES commute with its Moore–Penrose / Drazin range projector `M * X`. -/
theorem challenger_normal_index1_converse_boundary :
    let MDiag : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let MSym : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let XSym : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 1 / 4; 1 / 4, 1 / 4]
    let PDiag := MDiag * MDiag
    let PSym := MSym * XSym
    (InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse MDiag MDiag ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse MDiag MDiag 1 ∧
      LinearMap.ker (mulVecLinear MDiag) ⊓ LinearMap.range (mulVecLinear MDiag) = ⊥ ∧
      PDiag * PDiag = PDiag ∧
      LinearMap.range (mulVecLinear PDiag) = LinearMap.range (mulVecLinear MDiag) ∧
      MDiag * PDiag = PDiag * MDiag) ∧
    (InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse MSym XSym ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse MSym XSym 1 ∧
      LinearMap.ker (mulVecLinear MSym) ⊓ LinearMap.range (mulVecLinear MSym) = ⊥ ∧
      PSym * PSym = PSym ∧
      LinearMap.range (mulVecLinear PSym) = LinearMap.range (mulVecLinear MSym) ∧
      MSym * PSym = PSym * MSym) := by
  intro MDiag MSym XSym PDiag PSym
  have hDiagMP : InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse MDiag MDiag := by
    refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [MDiag, Matrix.mul_apply, Fin.sum_univ_two]
  have hDiagDrazin : InfoGeometry.Canonical.Drazin.IsDrazinInverse MDiag MDiag 1 := by
    refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk rfl ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [MDiag, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [pow_two, pow_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MDiag, Matrix.mul_apply, Fin.sum_univ_two]
  have hDiagBot :
      LinearMap.ker (mulVecLinear MDiag) ⊓ LinearMap.range (mulVecLinear MDiag) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx_ker, u, hu⟩
    change MDiag.mulVec x = 0 at hx_ker
    change MDiag.mulVec u = x at hu
    have hx0 := congrFun hx_ker 0
    have hx1 := congrFun hu 1
    simp [MDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx0 hx1
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    · exact hx0
    · exact hx1.symm
  have hDiagIdem : PDiag * PDiag = PDiag := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PDiag, MDiag, Matrix.mul_apply, Fin.sum_univ_two]
  have hDiagRange :
      LinearMap.range (mulVecLinear PDiag) = LinearMap.range (mulVecLinear MDiag) := by
    have hPM : PDiag = MDiag := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PDiag, MDiag]
    rw [hPM]
  have hDiagComm : MDiag * PDiag = PDiag * MDiag := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PDiag, MDiag, Matrix.mul_apply, Fin.sum_univ_two]
  have hSymMP : InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse MSym XSym := by
    refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSymDrazin : InfoGeometry.Canonical.Drazin.IsDrazinInverse MSym XSym 1 := by
    refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [pow_two, pow_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSymBot :
      LinearMap.ker (mulVecLinear MSym) ⊓ LinearMap.range (mulVecLinear MSym) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx_ker, u, hu⟩
    change MSym.mulVec x = 0 at hx_ker
    change MSym.mulVec u = x at hu
    have hsum : x 0 + x 1 = 0 := by
      have h0 := congrFun hx_ker 0
      simpa [MSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have heq : x 0 = x 1 := by
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      simp [MSym, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      exact h0.symm.trans h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  have hSymIdem : PSym * PSym = PSym := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PSym, MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSymRange :
      LinearMap.range (mulVecLinear PSym) = LinearMap.range (mulVecLinear MSym) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨XSym.mulVec v, ?_⟩
      exact dotProduct_mulVec_mulVec MSym XSym v
    · rintro _ ⟨v, rfl⟩
      refine ⟨MSym.mulVec v, ?_⟩
      change (MSym * XSym).mulVec (MSym.mulVec v) = MSym.mulVec v
      rw [dotProduct_mulVec_mulVec, hSymMP.1]
  have hSymComm : MSym * PSym = PSym * MSym := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PSym, MSym, XSym, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨⟨hDiagMP, hDiagDrazin, hDiagBot, hDiagIdem, hDiagRange, hDiagComm⟩,
    ⟨hSymMP, hSymDrazin, hSymBot, hSymIdem, hSymRange, hSymComm⟩⟩

end ProjectorObstructionBoundary

-- ============================================================================
-- Section 3: Complex Non-Hermitian-Diagonal Block-RPA Witness & Sign Probe
-- ============================================================================

section BlockRPAComplexChallenger

private def rpaChallengerA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), Complex.I;
     -Complex.I, (2 : ℂ)]

private def rpaChallengerB : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), Complex.I;
     Complex.I, (0 : ℂ)]

private lemma rpaChallengerA_herm : rpaChallengerAᴴ = rpaChallengerA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpaChallengerA]

private lemma rpaChallengerB_symm : rpaChallengerBᵀ = rpaChallengerB := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpaChallengerB]

theorem challenger_blockRPA_complex_offdiag_and_sign_obstruction :
    rpaChallengerAᴴ = rpaChallengerA ∧
    rpaChallengerA ≠ rpaChallengerAᵀ ∧
    rpaChallengerBᵀ = rpaChallengerB ∧
    rpaChallengerBᴴ ≠ rpaChallengerB ∧
    (rpaMetric (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB)ᴴ =
      rpaMetric (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB ∧
    rpaMetric (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB -
      (rpaMatrix rpaChallengerA rpaChallengerB)ᴴ * rpaMetric (Fin 2) = 0 ∧
    rpaMetric (Fin 2) * (Complex.I • rpaMatrix rpaChallengerA rpaChallengerB) +
      (Complex.I • rpaMatrix rpaChallengerA rpaChallengerB)ᴴ * rpaMetric (Fin 2) = 0 ∧
    rpaSympForm (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB +
      (rpaMatrix rpaChallengerA rpaChallengerB)ᵀ * rpaSympForm (Fin 2) = 0 ∧
    rpaMetric (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB +
      (rpaMatrix rpaChallengerA rpaChallengerB)ᴴ * rpaMetric (Fin 2) ≠ 0 := by
  have hAneT : rpaChallengerA ≠ rpaChallengerAᵀ := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [rpaChallengerA, Complex.ext_iff] at h01
    norm_num at h01
  have hBneH : rpaChallengerBᴴ ≠ rpaChallengerB := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [rpaChallengerB, Complex.ext_iff] at h01
    norm_num at h01
  have hPlusNe0 :
      rpaMetric (Fin 2) * rpaMatrix rpaChallengerA rpaChallengerB +
        (rpaMatrix rpaChallengerA rpaChallengerB)ᴴ * rpaMetric (Fin 2) ≠ 0 := by
    intro h
    have h00 := congrArg
      (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => M (Sum.inl 0) (Sum.inl 0)) h
    simp [rpaMetric, rpaMatrix, rpaChallengerA, rpaChallengerB,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h00
  exact ⟨rpaChallengerA_herm, hAneT, rpaChallengerB_symm, hBneH,
    rpaMetric_mul_rpaMatrix_hermitian rpaChallengerA rpaChallengerB
      rpaChallengerA_herm rpaChallengerB_symm,
    rpaMatrix_krein_selfAdjoint rpaChallengerA rpaChallengerB
      rpaChallengerA_herm rpaChallengerB_symm,
    i_smul_rpaMatrix_krein_skew rpaChallengerA rpaChallengerB
      rpaChallengerA_herm rpaChallengerB_symm,
    rpaMatrix_infinitesimal_symplectic rpaChallengerA rpaChallengerB
      rpaChallengerA_herm rpaChallengerB_symm,
    hPlusNe0⟩

end BlockRPAComplexChallenger

-- ============================================================================
-- Section 4: ParabolicSouriauFlow, DikinEllipsoidFlatness, and PartitionBridge
-- ============================================================================

section ParabolicDikinPartitionChallenger

private noncomputable def mat6ChallengerM : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 0, 1, 0,     0, 0, 0;
     -1, 0, 0,     0, 0, 0;
      0, 0, 0, 7 / 3, 0, 0;
      0, 0, 0,     0, 0, 0;
      0, 0, 0,     0, 0, 0;
      0, 0, 0,     0, 0, 0]

private def mat6ChallengerMD : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, 0, 0, 0, 0;
     1,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0]

private def mat6ChallengerJ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 0, 1,  0, 0,  0, 0;
     -1, 0,  0, 0,  0, 0;
      0, 0,  0, 1,  0, 0;
      0, 0, -1, 0,  0, 0;
      0, 0,  0, 0,  0, 1;
      0, 0,  0, 0, -1, 0]

private lemma mat6Challenger_J_sq : mat6ChallengerJ * (-mat6ChallengerJ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6ChallengerJ, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Challenger_comm :
    mat6ChallengerM * mat6ChallengerMD = mat6ChallengerMD * mat6ChallengerM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6ChallengerM, mat6ChallengerMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Challenger_refl :
    mat6ChallengerMD * mat6ChallengerM * mat6ChallengerMD = mat6ChallengerMD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6ChallengerM, mat6ChallengerMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Challenger_idx2 :
    mat6ChallengerM * mat6ChallengerM * (1 - mat6ChallengerM * mat6ChallengerMD) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6ChallengerM, mat6ChallengerMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Challenger_J_trans : mat6ChallengerJᵀ = -mat6ChallengerJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat6ChallengerJ]

private lemma mat6Challenger_ham :
    mat6ChallengerJ * mat6ChallengerM + mat6ChallengerMᵀ * mat6ChallengerJ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6ChallengerM, mat6ChallengerJ, Matrix.mul_apply, Fin.sum_univ_six]

/-- Concrete `Fin 6` symplectic witness with positive-definite `2 × 2` core Hessian
    and Goldstone inverse inertia `μ = 7 / 3`. -/
noncomputable def witnessFin6Challenger : SymplecticIndex2Drazin ℝ (Fin 6 → ℝ) :=
  matrixSymplecticIndex2Drazin two_ne_zero mat6ChallengerM mat6ChallengerMD mat6ChallengerJ
    mat6Challenger_comm mat6Challenger_refl mat6Challenger_idx2 mat6Challenger_J_trans
    mat6Challenger_ham
    (by
      intro x hx
      have hJTx : mat6ChallengerJᵀ.mulVec x = 0 := by
        ext i
        have h0 := hx (Pi.single i 1)
        rw [dotProduct_mulVec_eq_transpose] at h0
        simpa [dotProduct, Pi.single_apply] using h0
      have hJx : mat6ChallengerJ.mulVec x = 0 := by
        rw [mat6Challenger_J_trans, Matrix.neg_mulVec, neg_eq_zero] at hJTx
        exact hJTx
      calc x = (1 : Matrix (Fin 6) (Fin 6) ℝ).mulVec x := (Matrix.one_mulVec x).symm
        _ = ((-mat6ChallengerJ) * mat6ChallengerJ).mulVec x := by
              rw [show (-mat6ChallengerJ) * mat6ChallengerJ = 1 by
                rw [neg_mul, ← mul_neg]; exact mat6Challenger_J_sq]
        _ = (-mat6ChallengerJ).mulVec (mat6ChallengerJ.mulVec x) :=
              (dotProduct_mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hJx, Matrix.mulVec_zero])

private def chal_q : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
private def chal_p : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]

private lemma chal_hq : witnessFin6Challenger.M chal_q = 0 := by
  change mat6ChallengerM.mulVec chal_q = 0
  ext i
  fin_cases i <;>
    simp [mat6ChallengerM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_q]

private lemma chal_hp : witnessFin6Challenger.M chal_p = (7 / 3 : ℝ) • chal_q := by
  change mat6ChallengerM.mulVec chal_p = (7 / 3 : ℝ) • chal_q
  ext i
  fin_cases i <;>
    simp [mat6ChallengerM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_p, chal_q]

private lemma chal_hω : witnessFin6Challenger.ω chal_q chal_p = 1 := by
  change dotProduct chal_q (mat6ChallengerJ.mulVec chal_p) = 1
  simp [mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_q, chal_p]

theorem challenger_parabolicFlow_noncomm_and_simultaneous_contamination :
    let S := witnessFin6Challenger
    (∀ t : ℝ,
      (S.parabolicFlow (-t)).comp (S.parabolicFlow t) = LinearMap.id ∧
      (S.parabolicFlow t).comp (S.parabolicFlow (-t)) = LinearMap.id) ∧
    ((mulVecLinear mat6ChallengerJ).comp (S.parabolicFlow 5) ≠
      (S.parabolicFlow 5).comp (mulVecLinear mat6ChallengerJ)) ∧
    (∀ (t a : ℝ) (v : Fin 6 → ℝ),
      let pTilde := chal_p + a • chal_q + S.Pcore v
      S.ω (S.Nrad (S.parabolicFlow t pTilde)) (S.parabolicFlow t pTilde) = 7 / 3) := by
  intro S
  refine ⟨fun t => ⟨?_, S.parabolicFlow_comp_neg t⟩, ?_, ?_⟩
  · rw [S.parabolicFlow_add, neg_add_cancel, S.parabolicFlow_zero]
  · intro hcomm
    have hval := congrArg (fun f : Module.End ℝ (Fin 6 → ℝ) => (f chal_p) 3) hcomm
    have hN : S.Nrad chal_p = (7 / 3 : ℝ) • chal_q :=
      (S.goldstone_partner_extraction chal_q chal_p (7 / 3)
        chal_hq chal_hp chal_hω).2.2.2.2.1
    have hN_J : S.Nrad (mat6ChallengerJ.mulVec chal_p) = 0 := by
      have hJp : mat6ChallengerJ.mulVec chal_p = chal_q := by
        ext i
        fin_cases i <;>
          simp [mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_p, chal_q]
      rw [hJp]
      have hQq : S.Qrad chal_q = chal_q :=
        (S.goldstone_partner_extraction chal_q chal_p (7 / 3)
          chal_hq chal_hp chal_hω).1
      change S.M (S.Qrad chal_q) = 0
      rw [hQq, chal_hq]
    simp only [LinearMap.comp_apply, S.parabolicFlow_apply, hN] at hval
    change mat6ChallengerJ.mulVec (chal_p + (5 : ℝ) • ((7 / 3 : ℝ) • chal_q)) 3 =
      (mat6ChallengerJ.mulVec chal_p + (5 : ℝ) • S.Nrad (mat6ChallengerJ.mulVec chal_p)) 3 at hval
    rw [hN_J, smul_zero, add_zero] at hval
    have hL : mat6ChallengerJ.mulVec (chal_p + (5 : ℝ) • ((7 / 3 : ℝ) • chal_q)) 3 = -(35 / 3) := by
      simp [mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_p, chal_q]
      ring
    have hR : mat6ChallengerJ.mulVec chal_p 3 = 0 := by
      simp [mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, chal_p]
    rw [hL, hR] at hval
    norm_num at hval
  · intro t a v pTilde
    rw [S.parabolicFlow_preserves_inertia]
    exact (S.invInertia_contaminated chal_q chal_p (7 / 3) a v chal_hq chal_hp chal_hω).2

theorem challenger_dikinEllipsoid_unbounded_vs_core_bounded :
    let S := witnessFin6Challenger
    let xIn : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let xCore : Fin 6 → ℝ := ![3, 0, 0, 0, 0, 0]
    S.M chal_q = 0 ∧
    xIn ∈ SymplecticIndex2Drazin.dikinEllipsoid S 0 2 ∧
    (∀ c : ℝ, xIn + c • chal_q ∈ SymplecticIndex2Drazin.dikinEllipsoid S 0 2) ∧
    (xCore ∈ LinearMap.range S.Pcore ∧
      S.stab xCore xCore = 9 ∧
      (2 : ℝ) ^ 2 < S.stab xCore xCore ∧
      ∀ c : ℝ, xCore + c • chal_q ∉ SymplecticIndex2Drazin.dikinEllipsoid S 0 2) := by
  intro S xIn xCore
  have hxIn_stab : S.stab (xIn - 0) (xIn - 0) = 1 := by
    rw [sub_zero]
    change dotProduct (mat6ChallengerM.mulVec xIn) (mat6ChallengerJ.mulVec xIn) = 1
    simp [mat6ChallengerM, mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, xIn]
  have hxIn_mem : xIn ∈ SymplecticIndex2Drazin.dikinEllipsoid S 0 2 := by
    change S.stab (xIn - 0) (xIn - 0) ≤ (2 : ℝ) ^ 2
    rw [hxIn_stab]
    norm_num
  have hxCore_P : S.Pcore xCore = xCore := by
    change mat6ChallengerM.mulVec (mat6ChallengerMD.mulVec xCore) = xCore
    ext i
    fin_cases i <;>
      simp [mat6ChallengerM, mat6ChallengerMD, Matrix.mulVec, dotProduct, Fin.sum_univ_six, xCore]
  have hxCore_stab : S.stab xCore xCore = 9 := by
    change dotProduct (mat6ChallengerM.mulVec xCore) (mat6ChallengerJ.mulVec xCore) = 9
    simp [mat6ChallengerM, mat6ChallengerJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, xCore]
    norm_num
  have hxCore_gt : (2 : ℝ) ^ 2 < S.stab xCore xCore := by
    rw [hxCore_stab]
    norm_num
  refine ⟨chal_hq, hxIn_mem, ?_, ⟨xCore, hxCore_P⟩, hxCore_stab, hxCore_gt, ?_⟩
  · intro c
    exact (S.dikin_flat_along_radical 0 xIn chal_q c 2 chal_hq).2 hxIn_mem
  · intro c hmem
    change S.stab ((xCore + c • chal_q) - 0) ((xCore + c • chal_q) - 0) ≤ (2 : ℝ) ^ 2 at hmem
    rw [sub_zero, S.stab_add_ker xCore chal_q c chal_hq] at hmem
    linarith

theorem challenger_partitionBridge_arbitrary_mu :
    let S := witnessFin6Challenger
    let P := CoreRadicalPartition.ofIndex2Drazin S.toIndex2Drazin
    let J := jordan2 (7 / 3 : ℝ)
    let P_mp := jordan2 (7 / 3 : ℝ) * jordan2MP (7 / 3 : ℝ)
    (P.P_core.comp P.P_core = P.P_core ∧ P.Q_rad.comp P.Q_rad = P.Q_rad ∧
      P.P_core + P.Q_rad = LinearMap.id ∧
      P.P_core.comp P.M = P.M.comp P.P_core) ∧
    IsSymplecticallyOrthogonal S.ω P ∧
    (P_mp * P_mp = P_mp ∧ P_mpᴴ = P_mp ∧ J * P_mp ≠ P_mp * J) := by
  intro S P J P_mp
  exact ⟨⟨P.P_core_idem, P.Q_rad_idem, P.sum_id, P.comm_M.1⟩,
    symplectic_orthogonality_bridge S,
    moorePenrose_partition_failure (7 / 3) (by norm_num)⟩

end ParabolicDikinPartitionChallenger

-- ============================================================================
-- Section 5: Trap T16 Matrix Non-Commutativity Witnesses
-- ============================================================================

section T16MatrixWitnesses

theorem t16_fin2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨j2Mat, j2MPMat, jordan2_real_noncomm⟩

theorem t16_fin3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨mat3Oblique, proj3Oblique, ?_⟩
  exact challenger_oblique_asymmetric_projector_obstruction.2.2.2.2.2

theorem t16_fin5_real_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨mat5Mixed, !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0; 0, 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 0) h
  simp [mat5Mixed, Matrix.mul_apply, Fin.sum_univ_five] at h00

theorem t16_fin6_real_noncomm :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  refine ⟨mat6ChallengerM, mat6ChallengerJ, ?_⟩
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 2 2) h
  simp [mat6ChallengerM, mat6ChallengerJ, Matrix.mul_apply, Fin.sum_univ_six] at h22

theorem t16_fin2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨rpaChallengerA, rpaChallengerB, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [rpaChallengerA, rpaChallengerB, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

theorem t16_fin2sum_complex_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A :=
  ⟨rpaMetric (Fin 2), rpaSympForm (Fin 2), rpaMetric_rpaSympForm_noncomm⟩

#print axioms challenger_fin5_mixed_fitting_boundary
#print axioms challenger_oblique_asymmetric_projector_obstruction
#print axioms challenger_euclidean_starProjection_obstruction
#print axioms challenger_normal_index1_converse_boundary
#print axioms challenger_blockRPA_complex_offdiag_and_sign_obstruction
#print axioms challenger_parabolicFlow_noncomm_and_simultaneous_contamination
#print axioms challenger_dikinEllipsoid_unbounded_vs_core_bounded
#print axioms challenger_partitionBridge_arbitrary_mu

end T16MatrixWitnesses

end GoldstoneThoulessValatinDrazinChallengerTests
