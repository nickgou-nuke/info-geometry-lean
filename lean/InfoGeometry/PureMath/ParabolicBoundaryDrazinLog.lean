/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TripotentCliffordKrein
import InfoGeometry.Core.HomogeneousSpaces
import InfoGeometry.Canonical.Drazin
import InfoGeometry.PureMath.SingularSymplecticDrazin
import InfoGeometry.PureMath.DrazinCoreCartanBridge
import InfoGeometry.Cocycle.MatrixDetExpTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Boundary: Parabolic `G/P` with 5-Grading and Index-2 Drazin Radical Splitting & Regular Core Logarithm

Pure-mathematics formalization of the singular boundary (`det X → 0`) for the Kleinian Erlangen
program, reusing `TripotentFrame`, `adProjP2`, `adProjP1`, `adProj0`, `adProjM1`, `adProjM2`,
`kreinAdjoint` (`TripotentCliffordKrein`), `IsHomogeneousSpace` (`Core.HomogeneousSpaces`),
`IsDrazinInverse` (`Canonical.Drazin`), and `Index2Drazin` / `mat4WitnessM`
(`SingularSymplecticDrazin` / `DrazinCoreCartanBridge`):

1. **5-Graded Parabolic Subalgebra & `G/P` Homogeneous Space**:
   - Bridges the spectral projectors `adProjP2 F.J`, `adProjP1 F.J`, `adProj0 F.J`, `adProjM1 F.J`,
     `adProjM2 F.J` to `F.grade*` and `gradeSubmodule F k` (`k ∈ {-2,-1,0,1,2}`).
   - Constructs the parabolic subalgebra `parabolicSubalgebra F` (`p_+(F) = g_0 ⊕ g_{+1} ⊕ g_{+2}`),
     opposite parabolic `oppositeParabolicSubalgebra F`, and nilradical `parabolicNilradical F`
     (`n_+(F) = g_{+1} ⊕ g_{+2}`) with `g_{+2}^2 = 0`, `n_+(F)^3 = 0`, two-sided ideal closure,
     and `kreinAdjoint` compatibility (both `p_+ → p_-` for `γ`-fixed frames and `p_+ → p_+`
     for `γ`-swapped split frames).
   - Defines the parabolic subgroup `parabolicSubgroup F : Subgroup Aˣ` with explicit inverse
     closure (`g ∈ p_+ ∧ g⁻¹ ∈ p_+`), embeds Levi stabilizers and unipotent radical elements into
     `P(F)`, and proves `IsHomogeneousSpace Aˣ (Aˣ ⧸ parabolicSubgroup F)`.
2. **Index-2 Drazin Splitting & Resolvent Laurent Identity**:
   - Packages `P_core = X * XD`, `Q_rad = 1 - P_core`, `X_core = X * P_core`, `N_rad = X * Q_rad`
     from `IsDrazinInverse X XD 2`, proving idempotence, mutual orthogonality, and `N_rad^2 = 0`
     (bridged to `Index2Drazin.Nrad_sq_eq_zero`).
   - Proves the exact two-sided regularized resolvent Laurent identity for `X + s • 1` (`s ≠ 0`),
     isolating the simple `s⁻¹ • Q_rad` and nilpotent-2 `-s⁻² • N_rad` poles, together with
     explicit core-resolvent constructions for both positive-core `s > 0` and small `|s|`.
3. **Regular Core Logarithm, Pole Asymptotic & Block Determinant Boundary**:
   - Defines `logCore X XD := P_core * CFC.log (X_core + Q_rad) * P_core` using `CFC.log` (covering
     arbitrary positive core spectra), proving zero radical leakage (`Q_rad * logCore = 0 = logCore * Q_rad`)
     and `exp (logCore X XD) * P_core = X_core`.
   - Proves the exact regularized logarithm identity `exp (logReg X XD ε) = X + ε • 1` for `ε > 0`,
     separating regular core `logCoreReg X XD ε → logCore X XD` from the logarithmic pole
     `Real.log ε • Q_rad` and nilpotent pole `ε⁻¹ • N_rad` (with exact radical series termination
     via `N_rad^2 = 0`).
   - Proves the block determinant boundary pole `det (fromBlocks C 0 0 N + ε • 1) = det (C + ε • 1) * ε^m → 0`
     and `-log det → +∞` as `ε → 0⁺`, instantiated on the concrete `4 × 4` witness `mat4WitnessM`.
-/

set_option autoImplicit false

noncomputable section

open Filter Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.Core
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PureMath.DrazinCoreCartanBridge

namespace InfoGeometry.PureMath.ParabolicBoundaryDrazinLog

-- ============================================================================
-- Section 1: 5-Graded Parabolic Subalgebra & G/P Homogeneous Space
-- ============================================================================

section ParabolicFiveGrading

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Identification of the tripotent frame extracted from `F.J` with `F` itself. -/
theorem tripotent_frame_of_frame_j_eq_self (F : TripotentFrame A) :
    tripotentFrameOfTripotent F.tripotent_cube = F := by
  have hJsq : F.J * F.J = F.Pp + F.Pm := by
    unfold TripotentFrame.J
    calc (F.Pp - F.Pm) * (F.Pp - F.Pm)
        = F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp + F.Pm * F.Pm := by noncomm_ring
      _ = F.Pp + F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring
  have hPp : peircePlus F.J = F.Pp := by
    unfold peircePlus
    rw [hJsq]
    have hsum : (F.Pp + F.Pm) + F.J = (2 : ℝ) • F.Pp := by
      unfold TripotentFrame.J
      rw [two_smul]
      noncomm_ring
    rw [hsum, smul_smul]
    norm_num
  have hPm : peirceMinus F.J = F.Pm := by
    unfold peirceMinus
    rw [hJsq]
    have hdiff : (F.Pp + F.Pm) - F.J = (2 : ℝ) • F.Pm := by
      unfold TripotentFrame.J
      rw [two_smul]
      noncomm_ring
    rw [hdiff, smul_smul]
    norm_num
  cases F
  simp only [tripotentFrameOfTripotent, hPp, hPm]

/-- Spectral projectors `adProj* F.J` coincide with the Peirce 5-grading of `F`. -/
theorem ad_proj_frame_eq_grades (F : TripotentFrame A) (X : A) :
    adProjP2 F.J X = F.gradeP2 X ∧
    adProjP1 F.J X = F.gradeP1 X ∧
    adProj0 F.J X = F.grade0 X ∧
    adProjM1 F.J X = F.gradeM1 X ∧
    adProjM2 F.J X = F.gradeM2 X := by
  have hself := tripotent_frame_of_frame_j_eq_self F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hself] using ad_proj_p2_eq_grade_p2 F.tripotent_cube X
  · simpa [hself] using ad_proj_p1_eq_grade_p1 F.tripotent_cube X
  · simpa [hself] using ad_proj_zero_eq_grade_zero F.tripotent_cube X
  · simpa [hself] using ad_proj_m1_eq_grade_m1 F.tripotent_cube X
  · simpa [hself] using ad_proj_m2_eq_grade_m2 F.tripotent_cube X

/-- Eigenspace membership in `gradeSubmodule F k` characterized by `adProj* F.J`. -/
theorem mem_grade_submodule_iff_ad_proj (F : TripotentFrame A) (X : A) :
    (X ∈ gradeSubmodule F 2 ↔ adProjP2 F.J X = X) ∧
    (X ∈ gradeSubmodule F 1 ↔ adProjP1 F.J X = X) ∧
    (X ∈ gradeSubmodule F 0 ↔ adProj0 F.J X = X) ∧
    (X ∈ gradeSubmodule F (-1) ↔ adProjM1 F.J X = X) ∧
    (X ∈ gradeSubmodule F (-2) ↔ adProjM2 F.J X = X) := by
  have hg := ad_proj_frame_eq_grades F X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_gradeSubmodule_iff_gradeProj, hg.1]; rfl
  · rw [mem_gradeSubmodule_iff_gradeProj, hg.2.1]; simp [gradeProj]
  · rw [mem_gradeSubmodule_iff_gradeProj, hg.2.2.1]; simp [gradeProj]
  · rw [mem_gradeSubmodule_iff_gradeProj, hg.2.2.2.1]; simp [gradeProj]
  · rw [mem_gradeSubmodule_iff_gradeProj, hg.2.2.2.2]; simp [gradeProj]

private lemma ad_proj_0_add (T X Y : A) : adProj0 T (X + Y) = adProj0 T X + adProj0 T Y := by
  unfold adProj0 adDrazin4 ad
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub]
  abel

private lemma ad_proj_0_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    adProj0 F.J (c • X) = c • adProj0 F.J X := by
  rw [(ad_proj_frame_eq_grades F (c • X)).2.2.1, (ad_proj_frame_eq_grades F X).2.2.1]
  unfold TripotentFrame.grade0
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma ad_proj_m1_add (T X Y : A) :
    adProjM1 T (X + Y) = adProjM1 T X + adProjM1 T Y := by
  unfold adProjM1 adPow adOp ad
  simp only [map_add, add_mul, mul_add, smul_add, smul_sub]
  abel

private lemma ad_proj_m1_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    adProjM1 F.J (c • X) = c • adProjM1 F.J X := by
  rw [(ad_proj_frame_eq_grades F (c • X)).2.2.2.1, (ad_proj_frame_eq_grades F X).2.2.2.1]
  unfold TripotentFrame.gradeM1
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma ad_proj_m2_add (T X Y : A) :
    adProjM2 T (X + Y) = adProjM2 T X + adProjM2 T Y := by
  unfold adProjM2 adPow adOp ad
  simp only [map_add, add_mul, mul_add, smul_add, smul_sub]
  abel

private lemma ad_proj_m2_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    adProjM2 F.J (c • X) = c • adProjM2 F.J X := by
  rw [(ad_proj_frame_eq_grades F (c • X)).2.2.2.2, (ad_proj_frame_eq_grades F X).2.2.2.2]
  unfold TripotentFrame.gradeM2
  simp only [mul_smul_comm, smul_mul_assoc]

private lemma ad_proj_p1_add (T X Y : A) :
    adProjP1 T (X + Y) = adProjP1 T X + adProjP1 T Y := by
  unfold adProjP1 adPow adOp ad
  simp only [map_add, add_mul, mul_add, smul_add, smul_sub]
  abel

private lemma ad_proj_p2_add (T X Y : A) :
    adProjP2 T (X + Y) = adProjP2 T X + adProjP2 T Y := by
  unfold adProjP2 adPow adOp ad
  simp only [map_add, add_mul, mul_add, smul_add, smul_sub]
  abel

omit [Algebra ℝ A] in
private lemma frame_expand_mul (F : TripotentFrame A) (L x y R : A) :
    L * (x * y) * R =
      (L * x * F.Pp) * (F.Pp * y * R) +
      (L * x * F.P0) * (F.P0 * y * R) +
      (L * x * F.Pm) * (F.Pm * y * R) := by
  have hres : F.Pp + F.P0 + F.Pm = 1 := by
    unfold TripotentFrame.P0; abel
  symm
  calc (L * x * F.Pp) * (F.Pp * y * R) +
        (L * x * F.P0) * (F.P0 * y * R) +
        (L * x * F.Pm) * (F.Pm * y * R)
      = L * x * (F.Pp * F.Pp + F.P0 * F.P0 + F.Pm * F.Pm) * y * R := by noncomm_ring
    _ = L * x * (F.Pp + F.P0 + F.Pm) * y * R := by rw [F.hpp, F.P0_idem, F.hmm]
    _ = L * x * 1 * y * R := by rw [hres]
    _ = L * (x * y) * R := by noncomm_ring

private lemma grade0_eq_zero_iff_blocks (F : TripotentFrame A) (X : A) :
    adProj0 F.J X = 0 ↔
      (F.Pp * X * F.Pp = 0 ∧ F.P0 * X * F.P0 = 0 ∧ F.Pm * X * F.Pm = 0) := by
  rw [(ad_proj_frame_eq_grades F X).2.2.1]
  constructor
  · intro h0
    have hPp : F.Pp * X * F.Pp = 0 := by
      calc F.Pp * X * F.Pp
          = (F.Pp * F.Pp) * X * (F.Pp * F.Pp) := by rw [F.hpp]
        _ = F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp := by
            have z1 : F.Pp * F.P0 = 0 := F.Pp_P0
            have z2 : F.Pp * F.Pm = 0 := F.hpm
            calc (F.Pp * F.Pp) * X * (F.Pp * F.Pp)
                = F.Pp * (F.Pp * X * F.Pp) * F.Pp +
                    (F.Pp * F.P0) * X * (F.P0 * F.Pp) +
                    (F.Pp * F.Pm) * X * (F.Pm * F.Pp) := by rw [z1, z2]; noncomm_ring
              _ = F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp := by
                  noncomm_ring
        _ = F.Pp * 0 * F.Pp := by rw [← h0]; rfl
        _ = 0 := by noncomm_ring
    have hP0 : F.P0 * X * F.P0 = 0 := by
      calc F.P0 * X * F.P0
          = (F.P0 * F.P0) * X * (F.P0 * F.P0) := by rw [F.P0_idem]
        _ = F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0 := by
            have z1 : F.P0 * F.Pp = 0 := F.P0_Pp
            have z2 : F.P0 * F.Pm = 0 := F.P0_Pm
            calc (F.P0 * F.P0) * X * (F.P0 * F.P0)
                = (F.P0 * F.Pp) * X * (F.Pp * F.P0) +
                    F.P0 * (F.P0 * X * F.P0) * F.P0 +
                    (F.P0 * F.Pm) * X * (F.Pm * F.P0) := by rw [z1, z2]; noncomm_ring
              _ = F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0 := by
                  noncomm_ring
        _ = F.P0 * 0 * F.P0 := by rw [← h0]; rfl
        _ = 0 := by noncomm_ring
    have hPm : F.Pm * X * F.Pm = 0 := by
      calc F.Pm * X * F.Pm
          = (F.Pm * F.Pm) * X * (F.Pm * F.Pm) := by rw [F.hmm]
        _ = F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm := by
            have z1 : F.Pm * F.Pp = 0 := F.hmp
            have z2 : F.Pm * F.P0 = 0 := F.Pm_P0
            calc (F.Pm * F.Pm) * X * (F.Pm * F.Pm)
                = (F.Pm * F.Pp) * X * (F.Pp * F.Pm) +
                    (F.Pm * F.P0) * X * (F.P0 * F.Pm) +
                    F.Pm * (F.Pm * X * F.Pm) * F.Pm := by rw [z1, z2]; noncomm_ring
              _ = F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm := by
                  noncomm_ring
        _ = F.Pm * 0 * F.Pm := by rw [← h0]; rfl
        _ = 0 := by noncomm_ring
    exact ⟨hPp, hP0, hPm⟩
  · rintro ⟨h1, h2, h3⟩
    dsimp [TripotentFrame.grade0]
    rw [h1, h2, h3, add_zero, add_zero]

private lemma grade_sum_upper_block_iff (F : TripotentFrame A) (X : A) :
    (adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0) ↔
      (F.P0 * X * F.Pp = 0 ∧ F.Pm * X * F.P0 = 0 ∧ F.Pm * X * F.Pp = 0) := by
  have hg := ad_proj_frame_eq_grades F X
  rw [hg.2.2.2.1, hg.2.2.2.2]
  constructor
  · rintro ⟨hm1, hm2⟩
    have hP0Pp : F.P0 * X * F.Pp = 0 := by
      calc F.P0 * X * F.Pp
          = (F.P0 * F.P0) * X * (F.Pp * F.Pp) := by rw [F.P0_idem, F.hpp]
        _ = F.P0 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pp := by
            have hz1 : F.P0 * F.Pm = 0 := F.P0_Pm
            have hz2 : F.P0 * F.Pp = 0 := F.P0_Pp
            calc (F.P0 * F.P0) * X * (F.Pp * F.Pp)
                = F.P0 * (F.P0 * X * F.Pp) * F.Pp +
                    (F.P0 * F.Pm) * X * (F.P0 * F.Pp) := by rw [hz1, hz2]; noncomm_ring
              _ = F.P0 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pp := by noncomm_ring
        _ = F.P0 * 0 * F.Pp := by rw [← hm1]; rfl
        _ = 0 := by noncomm_ring
    have hPmP0 : F.Pm * X * F.P0 = 0 := by
      calc F.Pm * X * F.P0
          = (F.Pm * F.Pm) * X * (F.P0 * F.P0) := by rw [F.hmm, F.P0_idem]
        _ = F.Pm * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.P0 := by
            have hz1 : F.Pm * F.P0 = 0 := F.Pm_P0
            have hz2 : F.Pp * F.P0 = 0 := F.Pp_P0
            calc (F.Pm * F.Pm) * X * (F.P0 * F.P0)
                = (F.Pm * F.P0) * X * (F.Pp * F.P0) +
                    F.Pm * (F.Pm * X * F.P0) * F.P0 := by rw [hz1, hz2]; noncomm_ring
              _ = F.Pm * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.P0 := by noncomm_ring
        _ = F.Pm * 0 * F.P0 := by rw [← hm1]; rfl
        _ = 0 := by noncomm_ring
    exact ⟨hP0Pp, hPmP0, hm2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    dsimp [TripotentFrame.gradeM1]
    rw [h1, h2, add_zero]

private lemma grade_sum_lower_block_iff (F : TripotentFrame A) (X : A) :
    (adProjP1 F.J X = 0 ∧ adProjP2 F.J X = 0) ↔
      (F.Pp * X * F.P0 = 0 ∧ F.P0 * X * F.Pm = 0 ∧ F.Pp * X * F.Pm = 0) := by
  have hg := ad_proj_frame_eq_grades F X
  rw [hg.2.1, hg.1]
  constructor
  · rintro ⟨hp1, hp2⟩
    have hPpP0 : F.Pp * X * F.P0 = 0 := by
      calc F.Pp * X * F.P0
          = (F.Pp * F.Pp) * X * (F.P0 * F.P0) := by rw [F.hpp, F.P0_idem]
        _ = F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0 := by
            have hz1 : F.Pp * F.P0 = 0 := F.Pp_P0
            have hz2 : F.Pm * F.P0 = 0 := F.Pm_P0
            calc (F.Pp * F.Pp) * X * (F.P0 * F.P0)
                = F.Pp * (F.Pp * X * F.P0) * F.P0 +
                    (F.Pp * F.P0) * X * (F.Pm * F.P0) := by rw [hz1, hz2]; noncomm_ring
              _ = F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0 := by noncomm_ring
        _ = F.Pp * 0 * F.P0 := by rw [← hp1]; rfl
        _ = 0 := by noncomm_ring
    have hP0Pm : F.P0 * X * F.Pm = 0 := by
      calc F.P0 * X * F.Pm
          = (F.P0 * F.P0) * X * (F.Pm * F.Pm) := by rw [F.P0_idem, F.hmm]
        _ = F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm := by
            have hz1 : F.P0 * F.Pp = 0 := F.P0_Pp
            have hz2 : F.P0 * F.Pm = 0 := F.P0_Pm
            calc (F.P0 * F.P0) * X * (F.Pm * F.Pm)
                = (F.P0 * F.Pp) * X * (F.P0 * F.Pm) +
                    F.P0 * (F.P0 * X * F.Pm) * F.Pm := by rw [hz1, hz2]; noncomm_ring
              _ = F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm := by noncomm_ring
        _ = F.P0 * 0 * F.Pm := by rw [← hp1]; rfl
        _ = 0 := by noncomm_ring
    exact ⟨hPpP0, hP0Pm, hp2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    dsimp [TripotentFrame.gradeP1]
    rw [h1, h2, add_zero]

/-- Positive nilradical `n_+(F) = g_{+1} ⊕ g_{+2}` defined via `adProj* F.J`. -/
def parabolicNilradical (F : TripotentFrame A) : Submodule ℝ A where
  carrier := { X : A | adProj0 F.J X = 0 ∧ adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0 }
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [ad_proj_0_add, hx.1, hy.1, add_zero]
    · rw [ad_proj_m1_add, hx.2.1, hy.2.1, add_zero]
    · rw [ad_proj_m2_add, hx.2.2, hy.2.2, add_zero]
  zero_mem' := by
    have hg := ad_proj_frame_eq_grades F 0
    simp [TripotentFrame.grade0, TripotentFrame.gradeM1, TripotentFrame.gradeM2] at hg
    exact ⟨hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [ad_proj_0_smul, hx.1, smul_zero]
    · rw [ad_proj_m1_smul, hx.2.1, smul_zero]
    · rw [ad_proj_m2_smul, hx.2.2, smul_zero]

/-- Characterization of `n_+(F)` as `X = Π_{+1}(X) + Π_{+2}(X)`. -/
theorem mem_parabolic_nilradical_iff (F : TripotentFrame A) (X : A) :
    X ∈ parabolicNilradical F ↔ X = adProjP1 F.J X + adProjP2 F.J X := by
  have hsum := ad_proj_sum_eq_self F.tripotent_cube X
  have hidem := ad_proj_idemp_and_orthogonal F.tripotent_cube X
  constructor
  · rintro ⟨h0, hm1, hm2⟩
    have h := hsum.symm
    rw [h0, hm1, hm2] at h
    simpa [add_comm, add_left_comm, add_assoc] using h
  · intro hX
    have h0 : adProj0 F.J (adProjP1 F.J X + adProjP2 F.J X) = 0 := by
      rw [ad_proj_0_add, hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero]
    have hm1 : adProjM1 F.J (adProjP1 F.J X + adProjP2 F.J X) = 0 := by
      rw [ad_proj_m1_add, hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero]
    have hm2 : adProjM2 F.J (adProjP1 F.J X + adProjP2 F.J X) = 0 := by
      rw [ad_proj_m2_add, hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [hX]; exact h0
    · conv_lhs => rw [hX]; exact hm1
    · conv_lhs => rw [hX]; exact hm2

/-- Degree-`+2` square-zero law `g_{+2}^2 = 0`. -/
theorem grade_p2_mul_eq_zero (F : TripotentFrame A) (X Y : A) :
    adProjP2 F.J X * adProjP2 F.J Y = 0 := by
  rw [(ad_proj_frame_eq_grades F X).1, (ad_proj_frame_eq_grades F Y).1]
  exact (F.five_grade_multiplication_laws X Y).2.2.2

/-- Product of two nilradical elements lands in `g_{+2}` (`n_+ * n_+ ⊆ g_{+2}`). -/
theorem parabolic_nilradical_mul_mem_p2 (F : TripotentFrame A) {X Y : A}
    (hX : X ∈ parabolicNilradical F) (hY : Y ∈ parabolicNilradical F) :
    X * Y ∈ gradeSubmodule F 2 ∧ adProjP2 F.J (X * Y) = X * Y := by
  rw [mem_parabolic_nilradical_iff] at hX hY
  have hgX := ad_proj_frame_eq_grades F X
  have hgY := ad_proj_frame_eq_grades F Y
  have hXY : X * Y = F.gradeP2 (X * F.P0 * Y) := by
    calc X * Y = (adProjP1 F.J X + adProjP2 F.J X) * (adProjP1 F.J Y + adProjP2 F.J Y) := by
            conv_lhs => rw [hX, hY]
      _ = (F.gradeP1 X + F.gradeP2 X) * (F.gradeP1 Y + F.gradeP2 Y) := by
            rw [hgX.2.1, hgX.1, hgY.2.1, hgY.1]
      _ = F.gradeP1 X * F.gradeP1 Y + F.gradeP1 X * F.gradeP2 Y +
            F.gradeP2 X * F.gradeP1 Y + F.gradeP2 X * F.gradeP2 Y := by noncomm_ring
      _ = F.gradeP2 (X * F.P0 * Y) := by
            rw [(F.five_grade_multiplication_laws X Y).1, F.gradeP1_mul_gradeP2 X Y,
              (F.five_grade_multiplication_laws X Y).2.2.1,
              (F.five_grade_multiplication_laws X Y).2.2.2]
            abel
  have hp2 : adProjP2 F.J (X * Y) = X * Y := by
    rw [hXY, (ad_proj_frame_eq_grades F _).1]
    unfold TripotentFrame.gradeP2
    calc F.Pp * (F.Pp * (X * F.P0 * Y) * F.Pm) * F.Pm
        = (F.Pp * F.Pp) * (X * F.P0 * Y) * (F.Pm * F.Pm) := by noncomm_ring
      _ = F.Pp * (X * F.P0 * Y) * F.Pm := by rw [F.hpp, F.hmm]
  exact ⟨((mem_grade_submodule_iff_ad_proj F (X * Y)).1).mpr hp2, hp2⟩

/-- Nilpotency index `3` of the nilradical: `n_+(F)^3 = 0`. -/
theorem parabolic_nilradical_cube_eq_zero (F : TripotentFrame A) {X Y Z : A}
    (hX : X ∈ parabolicNilradical F) (hY : Y ∈ parabolicNilradical F)
    (hZ : Z ∈ parabolicNilradical F) :
    X * Y * Z = 0 := by
  have hXY := (parabolic_nilradical_mul_mem_p2 F hX hY).2
  rw [mem_parabolic_nilradical_iff] at hZ
  calc X * Y * Z
      = adProjP2 F.J (X * Y) * (adProjP1 F.J Z + adProjP2 F.J Z) := by
          conv_lhs => rw [← hXY, hZ]
    _ = adProjP2 F.J (X * Y) * adProjP1 F.J Z + adProjP2 F.J (X * Y) * adProjP2 F.J Z := by
          rw [mul_add]
    _ = 0 := by
          rw [(ad_proj_frame_eq_grades F (X * Y)).1, (ad_proj_frame_eq_grades F Z).2.1,
            (F.five_grade_multiplication_laws (X * Y) Z).2.2.1,
            ← (ad_proj_frame_eq_grades F (X * Y)).1, grade_p2_mul_eq_zero F (X * Y) Z, add_zero]

/-- In particular, every element `X ∈ n_+(F)` satisfies `X ^ 3 = 0`. -/
theorem parabolic_nilradical_pow_three_eq_zero (F : TripotentFrame A) {X : A}
    (hX : X ∈ parabolicNilradical F) :
    X ^ 3 = 0 := by
  simpa [pow_succ, pow_zero, one_mul, mul_assoc] using
    parabolic_nilradical_cube_eq_zero F hX hX hX

/-- Parabolic subalgebra `p_+(F) = g_0 ⊕ g_{+1} ⊕ g_{+2}` as an actual `Subalgebra ℝ A`. -/
def parabolicSubalgebra (F : TripotentFrame A) : Subalgebra ℝ A where
  carrier := { X : A | adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0 }
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, grade_sum_upper_block_iff] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [frame_expand_mul F F.P0 x y F.Pp, hx.1, hy.1, hy.2.2]; noncomm_ring
    · rw [frame_expand_mul F F.Pm x y F.P0, hx.2.2, hx.2.1, hy.2.1]; noncomm_ring
    · rw [frame_expand_mul F F.Pm x y F.Pp, hx.2.2, hx.2.1, hy.1, hy.2.2]; noncomm_ring
  one_mem' := by
    rw [Set.mem_ofPred_eq, grade_sum_upper_block_iff]
    exact ⟨by simpa using F.P0_Pp, by simpa using F.Pm_P0, by simpa using F.hmp⟩
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    exact ⟨by rw [ad_proj_m1_add, hx.1, hy.1, add_zero],
           by rw [ad_proj_m2_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have hg := ad_proj_frame_eq_grades F 0
    simp [TripotentFrame.gradeM1, TripotentFrame.gradeM2] at hg
    exact ⟨hg.2.2.2.1, hg.2.2.2.2⟩
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, grade_sum_upper_block_iff, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, F.P0_Pp, F.Pm_P0, F.hmp, smul_zero,
      and_self]

/-- Opposite parabolic subalgebra `p_-(F) = g_0 ⊕ g_{-1} ⊕ g_{-2}` as an actual `Subalgebra ℝ A`. -/
def oppositeParabolicSubalgebra (F : TripotentFrame A) : Subalgebra ℝ A where
  carrier := { X : A | adProjP1 F.J X = 0 ∧ adProjP2 F.J X = 0 }
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, grade_sum_lower_block_iff] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [frame_expand_mul F F.Pp x y F.P0, hx.1, hx.2.2, hy.1]; noncomm_ring
    · rw [frame_expand_mul F F.P0 x y F.Pm, hx.2.1, hy.2.2, hy.2.1]; noncomm_ring
    · rw [frame_expand_mul F F.Pp x y F.Pm, hx.1, hx.2.2, hy.2.2, hy.2.1]; noncomm_ring
  one_mem' := by
    rw [Set.mem_ofPred_eq, grade_sum_lower_block_iff]
    exact ⟨by simpa using F.Pp_P0, by simpa using F.P0_Pm, by simpa using F.hpm⟩
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    exact ⟨by rw [ad_proj_p1_add, hx.1, hy.1, add_zero],
           by rw [ad_proj_p2_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have hg := ad_proj_frame_eq_grades F 0
    simp [TripotentFrame.gradeP1, TripotentFrame.gradeP2] at hg
    exact ⟨hg.2.1, hg.1⟩
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, grade_sum_lower_block_iff, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, F.Pp_P0, F.P0_Pm, F.hpm, smul_zero,
      and_self]

/-- Characterization and unique 3-grade splitting of `p_+(F) = g_0 ⊕ g_{+1} ⊕ g_{+2}`. -/
theorem parabolic_subalgebra_splitting (F : TripotentFrame A) (X : A) :
    (X ∈ parabolicSubalgebra F ↔
      X = adProj0 F.J X + adProjP1 F.J X + adProjP2 F.J X) ∧
    (∀ a₀ a₁ a₂ : A,
      a₀ ∈ gradeSubmodule F 0 → a₁ ∈ gradeSubmodule F 1 → a₂ ∈ gradeSubmodule F 2 →
      X = a₀ + a₁ + a₂ →
      a₀ = adProj0 F.J X ∧ a₁ = adProjP1 F.J X ∧ a₂ = adProjP2 F.J X) := by
  have hsum := ad_proj_sum_eq_self F.tripotent_cube X
  have hidem := ad_proj_idemp_and_orthogonal F.tripotent_cube X
  constructor
  · constructor
    · intro hX
      change adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0 at hX
      have h := hsum.symm
      rw [hX.1, hX.2] at h
      simpa [add_comm, add_left_comm, add_assoc] using h
    · intro hX
      change adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0
      have hm1 : adProjM1 F.J (adProj0 F.J X + adProjP1 F.J X + adProjP2 F.J X) = 0 := by
        rw [ad_proj_m1_add, ad_proj_m1_add,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero, add_zero]
      have hm2 : adProjM2 F.J (adProj0 F.J X + adProjP1 F.J X + adProjP2 F.J X) = 0 := by
        rw [ad_proj_m2_add, ad_proj_m2_add,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero, add_zero]
      exact ⟨by conv_lhs => rw [hX]; exact hm1, by conv_lhs => rw [hX]; exact hm2⟩
  · intro a₀ a₁ a₂ ha₀ ha₁ ha₂ hX
    have h0 := (mem_grade_submodule_iff_ad_proj F a₀).2.2.1.mp ha₀
    have h1 := (mem_grade_submodule_iff_ad_proj F a₁).2.1.mp ha₁
    have h2 := (mem_grade_submodule_iff_ad_proj F a₂).1.mp ha₂
    have ha₀_id := ad_proj_idemp_and_orthogonal F.tripotent_cube a₀
    have ha₁_id := ad_proj_idemp_and_orthogonal F.tripotent_cube a₁
    have ha₂_id := ad_proj_idemp_and_orthogonal F.tripotent_cube a₂
    refine ⟨?_, ?_, ?_⟩
    · calc a₀ = adProj0 F.J a₀ + adProj0 F.J a₁ + adProj0 F.J a₂ := by
              rw [h0, ← h1, ← h2, ha₁_id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                ha₂_id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, add_zero, add_zero]
        _ = adProj0 F.J (a₀ + a₁ + a₂) := by rw [ad_proj_0_add, ad_proj_0_add]
        _ = adProj0 F.J X := by rw [← hX]
    · calc a₁ = adProjP1 F.J a₀ + adProjP1 F.J a₁ + adProjP1 F.J a₂ := by
              rw [h1, ← h0, ← h2, ha₀_id.2.2.2.2.2.2.2.2.2.2.1,
                ha₂_id.2.2.2.2.2.2.2.2.2.1, zero_add, add_zero]
        _ = adProjP1 F.J (a₀ + a₁ + a₂) := by rw [ad_proj_p1_add, ad_proj_p1_add]
        _ = adProjP1 F.J X := by rw [← hX]
    · calc a₂ = adProjP2 F.J a₀ + adProjP2 F.J a₁ + adProjP2 F.J a₂ := by
              rw [h2, ← h0, ← h1, ha₀_id.2.2.2.2.2.2.1,
                ha₁_id.2.2.2.2.2.1, zero_add, zero_add]
        _ = adProjP2 F.J (a₀ + a₁ + a₂) := by rw [ad_proj_p2_add, ad_proj_p2_add]
        _ = adProjP2 F.J X := by rw [← hX]

/-- `n_+(F)` sits inside `p_+(F)` as a two-sided associative ideal and Lie ideal. -/
theorem parabolic_nilradical_ideal_laws (F : TripotentFrame A) :
    (∀ N ∈ parabolicNilradical F, N ∈ parabolicSubalgebra F) ∧
    (∀ P ∈ parabolicSubalgebra F, ∀ N ∈ parabolicNilradical F,
      P * N ∈ parabolicNilradical F ∧ N * P ∈ parabolicNilradical F ∧
      (P * N - N * P) ∈ parabolicNilradical F) := by
  refine ⟨fun N hN => ⟨hN.2.1, hN.2.2⟩, fun P hP N hN => ?_⟩
  have hP' : adProjM1 F.J P = 0 ∧ adProjM2 F.J P = 0 := hP
  have hN' : N ∈ parabolicNilradical F := hN
  have hNP_sub : P * N ∈ parabolicSubalgebra F :=
    (parabolicSubalgebra F).mul_mem hP ⟨hN'.2.1, hN'.2.2⟩
  have hPN_sub : N * P ∈ parabolicSubalgebra F :=
    (parabolicSubalgebra F).mul_mem ⟨hN'.2.1, hN'.2.2⟩ hP
  rw [grade_sum_upper_block_iff] at hP'
  have hN_diag : F.Pp * N * F.Pp = 0 ∧ F.P0 * N * F.P0 = 0 ∧ F.Pm * N * F.Pm = 0 :=
    (grade0_eq_zero_iff_blocks F N).mp hN'.1
  have hN_up : F.P0 * N * F.Pp = 0 ∧ F.Pm * N * F.P0 = 0 ∧ F.Pm * N * F.Pp = 0 :=
    (grade_sum_upper_block_iff F N).mp ⟨hN'.2.1, hN'.2.2⟩
  have hPN0 : adProj0 F.J (P * N) = 0 := by
    rw [grade0_eq_zero_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · rw [frame_expand_mul F F.Pp P N F.Pp, hN_diag.1, hN_up.1, hN_up.2.2]; noncomm_ring
    · rw [frame_expand_mul F F.P0 P N F.P0, hP'.1, hN_diag.2.1, hN_up.2.1]; noncomm_ring
    · rw [frame_expand_mul F F.Pm P N F.Pm, hP'.2.2, hP'.2.1, hN_diag.2.2]; noncomm_ring
  have hNP0 : adProj0 F.J (N * P) = 0 := by
    rw [grade0_eq_zero_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · rw [frame_expand_mul F F.Pp N P F.Pp, hN_diag.1, hP'.1, hP'.2.2]; noncomm_ring
    · rw [frame_expand_mul F F.P0 N P F.P0, hN_up.1, hN_diag.2.1, hP'.2.1]; noncomm_ring
    · rw [frame_expand_mul F F.Pm N P F.Pm, hN_up.2.2, hN_up.2.1, hN_diag.2.2]; noncomm_ring
  have hPN_mem : P * N ∈ parabolicNilradical F := ⟨hPN0, hNP_sub.1, hNP_sub.2⟩
  have hNP_mem : N * P ∈ parabolicNilradical F := ⟨hNP0, hPN_sub.1, hPN_sub.2⟩
  exact ⟨hPN_mem, hNP_mem, (parabolicNilradical F).sub_mem hPN_mem hNP_mem⟩

/-- The intersection `p_+(F) ∩ p_-(F)` equals the grade-0 Levi subalgebra `g_0`. -/
theorem parabolic_inter_opposite_eq_grade0 (F : TripotentFrame A) (X : A) :
    (X ∈ parabolicSubalgebra F ∧ X ∈ oppositeParabolicSubalgebra F) ↔ X ∈ gradeSubmodule F 0 := by
  have hsum := ad_proj_sum_eq_self F.tripotent_cube X
  have hidem := ad_proj_idemp_and_orthogonal F.tripotent_cube X
  constructor
  · rintro ⟨hp, hm⟩
    have hp' : adProjM1 F.J X = 0 ∧ adProjM2 F.J X = 0 := hp
    have hm' : adProjP1 F.J X = 0 ∧ adProjP2 F.J X = 0 := hm
    rw [hp'.1, hp'.2, hm'.1, hm'.2] at hsum
    have h0 : adProj0 F.J X = X := by simpa using hsum
    exact (mem_grade_submodule_iff_ad_proj F X).2.2.1.mpr h0
  · intro h0
    have hx0 := (mem_grade_submodule_iff_ad_proj F X).2.2.1.mp h0
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hx0]; exact hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [← hx0]; exact hidem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [← hx0]; exact hidem.2.2.2.2.2.2.2.2.2.2.1
    · rw [← hx0]; exact hidem.2.2.2.2.2.2.1

private lemma krein_adjoint_sub {A : Type*} [Ring A] [StarRing A] (γ X Y : A) :
    kreinAdjoint γ (X - Y) = kreinAdjoint γ X - kreinAdjoint γ Y := by
  unfold kreinAdjoint
  rw [star_sub]
  noncomm_ring

private lemma krein_adjoint_zero {A : Type*} [Ring A] [StarRing A] (γ : A) :
    kreinAdjoint γ 0 = 0 := by
  unfold kreinAdjoint
  rw [star_zero, mul_zero, zero_mul]

/-- Krein anti-homomorphism sends `p_+(F)` to `p_-(F)` when `kreinAdjoint γ` fixes `F.Pp, F.Pm`. -/
theorem krein_adjoint_maps_parabolic_to_opposite [StarRing A] (F : TripotentFrame A) {γ : A}
    (hsq : γ * γ = 1) (hPp : kreinAdjoint γ F.Pp = F.Pp) (hPm : kreinAdjoint γ F.Pm = F.Pm)
    {X : A} (hX : X ∈ parabolicSubalgebra F) :
    kreinAdjoint γ X ∈ oppositeParabolicSubalgebra F := by
  have h1 : kreinAdjoint γ 1 = 1 := krein_adjoint_one γ hsq
  have hP0 : kreinAdjoint γ F.P0 = F.P0 := by
    unfold TripotentFrame.P0
    rw [krein_adjoint_sub, krein_adjoint_sub, h1, hPp, hPm]
  have hX' : F.P0 * X * F.Pp = 0 ∧ F.Pm * X * F.P0 = 0 ∧ F.Pm * X * F.Pp = 0 :=
    (grade_sum_upper_block_iff F X).mp hX
  change adProjP1 F.J (kreinAdjoint γ X) = 0 ∧ adProjP2 F.J (kreinAdjoint γ X) = 0
  rw [grade_sum_lower_block_iff]
  refine ⟨?_, ?_, ?_⟩
  · calc F.Pp * kreinAdjoint γ X * F.P0
        = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.P0 := by rw [hPp, hP0]
      _ = kreinAdjoint γ (F.P0 * X * F.Pp) := by
          rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
      _ = 0 := by rw [hX'.1, krein_adjoint_zero]
  · calc F.P0 * kreinAdjoint γ X * F.Pm
        = kreinAdjoint γ F.P0 * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hP0, hPm]
      _ = kreinAdjoint γ (F.Pm * X * F.P0) := by
          rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
      _ = 0 := by rw [hX'.2.1, krein_adjoint_zero]
  · calc F.Pp * kreinAdjoint γ X * F.Pm
        = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hPp, hPm]
      _ = kreinAdjoint γ (F.Pm * X * F.Pp) := by
          rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
      _ = 0 := by rw [hX'.2.2, krein_adjoint_zero]

/-- Krein anti-homomorphism preserves `p_+(F)` and `n_+(F)` when `kreinAdjoint γ` swaps `F.Pp ↔ F.Pm`. -/
theorem krein_adjoint_preserves_parabolic [StarRing A] (F : TripotentFrame A) {γ : A}
    (hsq : γ * γ = 1) (hPp : kreinAdjoint γ F.Pp = F.Pm) (hPm : kreinAdjoint γ F.Pm = F.Pp)
    (X : A) :
    (X ∈ parabolicSubalgebra F → kreinAdjoint γ X ∈ parabolicSubalgebra F) ∧
    (X ∈ parabolicNilradical F → kreinAdjoint γ X ∈ parabolicNilradical F) := by
  have h1 : kreinAdjoint γ 1 = 1 := krein_adjoint_one γ hsq
  have hP0 : kreinAdjoint γ F.P0 = F.P0 := by
    unfold TripotentFrame.P0
    rw [krein_adjoint_sub, krein_adjoint_sub, h1, hPp, hPm]
    abel
  refine ⟨fun hX => ?_, fun hN => ?_⟩
  · have hX' : F.P0 * X * F.Pp = 0 ∧ F.Pm * X * F.P0 = 0 ∧ F.Pm * X * F.Pp = 0 :=
      (grade_sum_upper_block_iff F X).mp hX
    change adProjM1 F.J (kreinAdjoint γ X) = 0 ∧ adProjM2 F.J (kreinAdjoint γ X) = 0
    rw [grade_sum_upper_block_iff]
    refine ⟨?_, ?_, ?_⟩
    · calc F.P0 * kreinAdjoint γ X * F.Pp
          = kreinAdjoint γ F.P0 * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hP0, hPm]
        _ = kreinAdjoint γ (F.Pm * X * F.P0) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hX'.2.1, krein_adjoint_zero]
    · calc F.Pm * kreinAdjoint γ X * F.P0
          = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.P0 := by rw [hPp, hP0]
        _ = kreinAdjoint γ (F.P0 * X * F.Pp) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hX'.1, krein_adjoint_zero]
    · calc F.Pm * kreinAdjoint γ X * F.Pp
          = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hPp, hPm]
        _ = kreinAdjoint γ (F.Pm * X * F.Pp) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hX'.2.2, krein_adjoint_zero]
  · have hN_diag : F.Pp * X * F.Pp = 0 ∧ F.P0 * X * F.P0 = 0 ∧ F.Pm * X * F.Pm = 0 :=
      (grade0_eq_zero_iff_blocks F X).mp hN.1
    have hN_up : F.P0 * X * F.Pp = 0 ∧ F.Pm * X * F.P0 = 0 ∧ F.Pm * X * F.Pp = 0 :=
      (grade_sum_upper_block_iff F X).mp ⟨hN.2.1, hN.2.2⟩
    have hK_up : F.P0 * kreinAdjoint γ X * F.Pp = 0 ∧
        F.Pm * kreinAdjoint γ X * F.P0 = 0 ∧ F.Pm * kreinAdjoint γ X * F.Pp = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · calc F.P0 * kreinAdjoint γ X * F.Pp
            = kreinAdjoint γ F.P0 * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hP0, hPm]
          _ = kreinAdjoint γ (F.Pm * X * F.P0) := by
              rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
          _ = 0 := by rw [hN_up.2.1, krein_adjoint_zero]
      · calc F.Pm * kreinAdjoint γ X * F.P0
            = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.P0 := by rw [hPp, hP0]
          _ = kreinAdjoint γ (F.P0 * X * F.Pp) := by
              rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
          _ = 0 := by rw [hN_up.1, krein_adjoint_zero]
      · calc F.Pm * kreinAdjoint γ X * F.Pp
            = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hPp, hPm]
          _ = kreinAdjoint γ (F.Pm * X * F.Pp) := by
              rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
          _ = 0 := by rw [hN_up.2.2, krein_adjoint_zero]
    have hm := (grade_sum_upper_block_iff F (kreinAdjoint γ X)).mpr hK_up
    refine ⟨?_, hm.1, hm.2⟩
    rw [grade0_eq_zero_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · calc F.Pp * kreinAdjoint γ X * F.Pp
          = kreinAdjoint γ F.Pm * kreinAdjoint γ X * kreinAdjoint γ F.Pm := by rw [hPm]
        _ = kreinAdjoint γ (F.Pm * X * F.Pm) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hN_diag.2.2, krein_adjoint_zero]
    · calc F.P0 * kreinAdjoint γ X * F.P0
          = kreinAdjoint γ F.P0 * kreinAdjoint γ X * kreinAdjoint γ F.P0 := by rw [hP0]
        _ = kreinAdjoint γ (F.P0 * X * F.P0) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hN_diag.2.1, krein_adjoint_zero]
    · calc F.Pm * kreinAdjoint γ X * F.Pm
          = kreinAdjoint γ F.Pp * kreinAdjoint γ X * kreinAdjoint γ F.Pp := by rw [hPp]
        _ = kreinAdjoint γ (F.Pp * X * F.Pp) := by
            rw [krein_adjoint_mul hsq, krein_adjoint_mul hsq, mul_assoc]
        _ = 0 := by rw [hN_diag.1, krein_adjoint_zero]

/-- Parabolic subgroup `P(F) ≤ Aˣ` with explicit inverse closure (`g ∈ p_+ ∧ g⁻¹ ∈ p_+`). -/
def parabolicSubgroup (F : TripotentFrame A) : Subgroup Aˣ where
  carrier := { g : Aˣ | (g : A) ∈ parabolicSubalgebra F ∧ (↑(g⁻¹) : A) ∈ parabolicSubalgebra F }
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, _root_.mul_inv_rev] at hg hh ⊢
    exact ⟨(parabolicSubalgebra F).mul_mem hg.1 hh.1,
           (parabolicSubalgebra F).mul_mem hh.2 hg.2⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, inv_one]
    exact ⟨(parabolicSubalgebra F).one_mem, (parabolicSubalgebra F).one_mem⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, inv_inv] at hg ⊢
    exact ⟨hg.2, hg.1⟩

/-- Membership criterion for the parabolic subgroup `parabolicSubgroup F`. -/
theorem mem_parabolic_subgroup_iff (F : TripotentFrame A) (g : Aˣ) :
    g ∈ parabolicSubgroup F ↔
      (g : A) ∈ parabolicSubalgebra F ∧ (↑(g⁻¹) : A) ∈ parabolicSubalgebra F :=
  Iff.rfl

/-- Any unipotent element `1 + N` with `N ∈ n_+(F)` is a unit in `parabolicSubgroup F`
with polynomial inverse `1 - N + N * N`. -/
def unipotentRadicalUnit (F : TripotentFrame A) {N : A} (hN : N ∈ parabolicNilradical F) : Aˣ where
  val := 1 + N
  inv := 1 - N + N * N
  val_inv := by
    have hN3 : N * N * N = 0 := parabolic_nilradical_cube_eq_zero F hN hN hN
    calc (1 + N) * (1 - N + N * N) = 1 + N * N * N := by noncomm_ring
      _ = 1 := by rw [hN3, add_zero]
  inv_val := by
    have hN3 : N * N * N = 0 := parabolic_nilradical_cube_eq_zero F hN hN hN
    calc (1 - N + N * N) * (1 + N) = 1 + N * N * N := by noncomm_ring
      _ = 1 := by rw [hN3, add_zero]

theorem unipotent_radical_unit_mem_parabolic_subgroup (F : TripotentFrame A) {N : A}
    (hN : N ∈ parabolicNilradical F) :
    unipotentRadicalUnit F hN ∈ parabolicSubgroup F := by
  have hNp : N ∈ parabolicSubalgebra F := (parabolic_nilradical_ideal_laws F).1 N hN
  have h1p : (1 : A) ∈ parabolicSubalgebra F := (parabolicSubalgebra F).one_mem
  have hN2p : N * N ∈ parabolicSubalgebra F := (parabolicSubalgebra F).mul_mem hNp hNp
  exact ⟨(parabolicSubalgebra F).add_mem h1p hNp,
         (parabolicSubalgebra F).add_mem ((parabolicSubalgebra F).sub_mem h1p hNp) hN2p⟩

/-- Any unit commuting with `F.Pp` and `F.Pm` (Levi stabilizer of `F`) lies in `P(F)`. -/
theorem levi_commuting_unit_mem_parabolic_subgroup (F : TripotentFrame A) (g : Aˣ)
    (hPp : (g : A) * F.Pp = F.Pp * (g : A)) (hPm : (g : A) * F.Pm = F.Pm * (g : A)) :
    g ∈ parabolicSubgroup F := by
  have hP0 : (g : A) * F.P0 = F.P0 * (g : A) := by
    unfold TripotentFrame.P0
    calc (g : A) * (1 - F.Pp - F.Pm) = (g : A) - (g : A) * F.Pp - (g : A) * F.Pm := by noncomm_ring
      _ = (g : A) - F.Pp * (g : A) - F.Pm * (g : A) := by rw [hPp, hPm]
      _ = (1 - F.Pp - F.Pm) * (g : A) := by noncomm_ring
  have hinv_Pp : (↑(g⁻¹) : A) * F.Pp = F.Pp * (↑(g⁻¹) : A) := by
    calc (↑(g⁻¹) : A) * F.Pp
        = (↑(g⁻¹) : A) * (F.Pp * ((g : A) * (↑(g⁻¹) : A))) := by simp
      _ = (↑(g⁻¹) : A) * ((F.Pp * (g : A)) * (↑(g⁻¹) : A)) := by noncomm_ring
      _ = ((↑(g⁻¹) : A) * (g : A)) * F.Pp * (↑(g⁻¹) : A) := by rw [← hPp]; noncomm_ring
      _ = F.Pp * (↑(g⁻¹) : A) := by simp
  have hinv_Pm : (↑(g⁻¹) : A) * F.Pm = F.Pm * (↑(g⁻¹) : A) := by
    calc (↑(g⁻¹) : A) * F.Pm
        = (↑(g⁻¹) : A) * (F.Pm * ((g : A) * (↑(g⁻¹) : A))) := by simp
      _ = (↑(g⁻¹) : A) * ((F.Pm * (g : A)) * (↑(g⁻¹) : A)) := by noncomm_ring
      _ = ((↑(g⁻¹) : A) * (g : A)) * F.Pm * (↑(g⁻¹) : A) := by rw [← hPm]; noncomm_ring
      _ = F.Pm * (↑(g⁻¹) : A) := by simp
  have hinv_P0 : (↑(g⁻¹) : A) * F.P0 = F.P0 * (↑(g⁻¹) : A) := by
    unfold TripotentFrame.P0
    calc (↑(g⁻¹) : A) * (1 - F.Pp - F.Pm)
        = (↑(g⁻¹) : A) - (↑(g⁻¹) : A) * F.Pp - (↑(g⁻¹) : A) * F.Pm := by noncomm_ring
      _ = (↑(g⁻¹) : A) - F.Pp * (↑(g⁻¹) : A) - F.Pm * (↑(g⁻¹) : A) := by rw [hinv_Pp, hinv_Pm]
      _ = (1 - F.Pp - F.Pm) * (↑(g⁻¹) : A) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · change adProjM1 F.J (g : A) = 0 ∧ adProjM2 F.J (g : A) = 0
    rw [grade_sum_upper_block_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hP0, mul_assoc, F.P0_Pp, mul_zero]
    · rw [← hPm, mul_assoc, F.Pm_P0, mul_zero]
    · rw [← hPm, mul_assoc, F.hmp, mul_zero]
  · change adProjM1 F.J (↑(g⁻¹) : A) = 0 ∧ adProjM2 F.J (↑(g⁻¹) : A) = 0
    rw [grade_sum_upper_block_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hinv_P0, mul_assoc, F.P0_Pp, mul_zero]
    · rw [← hinv_Pm, mul_assoc, F.Pm_P0, mul_zero]
    · rw [← hinv_Pm, mul_assoc, F.hmp, mul_zero]

/-- **Parabolic Homogeneous Space Theorem (`G / P(F)`)**:
The unit group `Aˣ` acts transitively on the parabolic flag quotient `Aˣ ⧸ parabolicSubgroup F`,
with basepoint isotropy equal to `parabolicSubgroup F`. -/
theorem parabolic_quotient_is_homogeneous_space (F : TripotentFrame A) :
    IsHomogeneousSpace Aˣ (Aˣ ⧸ parabolicSubgroup F) ∧
    MulAction.stabilizer Aˣ (quotientBasepoint (parabolicSubgroup F)) = parabolicSubgroup F :=
  ⟨quotient_isHomogeneousSpace (parabolicSubgroup F),
   stabilizer_quotientBasepoint_eq (parabolicSubgroup F)⟩

/-- Concrete `3 × 3` matrix parabolic witness building on `tripotentFrame_matrix3_witness`,
showing non-commutativity inside `parabolicSubalgebra` and `parabolicSubgroup`. -/
theorem mat3_parabolic_noncomm_witness :
    let F : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) :=
      { Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
        Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
        hpp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
        hmm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
        hpm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
        hmp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] }
    let N₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let N₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    N₁ ∈ parabolicNilradical F ∧
    N₂ ∈ parabolicNilradical F ∧
    (∃ hN₁ : N₁ ∈ parabolicNilradical F, ∃ hN₂ : N₂ ∈ parabolicNilradical F,
      unipotentRadicalUnit F hN₁ * unipotentRadicalUnit F hN₂ ≠
        unipotentRadicalUnit F hN₂ * unipotentRadicalUnit F hN₁) ∧
    N₁ * N₂ ≠ N₂ * N₁ := by
  intro F N₁ N₂
  have hN₁ : N₁ ∈ parabolicNilradical F := by
    rw [mem_parabolic_nilradical_iff, (ad_proj_frame_eq_grades F N₁).2.1,
      (ad_proj_frame_eq_grades F N₁).1]
    dsimp [TripotentFrame.gradeP1, TripotentFrame.gradeP2, TripotentFrame.P0, F, N₁]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hN₂ : N₂ ∈ parabolicNilradical F := by
    rw [mem_parabolic_nilradical_iff, (ad_proj_frame_eq_grades F N₂).2.1,
      (ad_proj_frame_eq_grades F N₂).1]
    dsimp [TripotentFrame.gradeP1, TripotentFrame.gradeP2, TripotentFrame.P0, F, N₂]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hne : N₁ * N₂ ≠ N₂ * N₁ := by
    intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    norm_num [N₁, N₂, Matrix.mul_apply, Fin.sum_univ_three] at h02
  refine ⟨hN₁, hN₂, ⟨hN₁, hN₂, ?_⟩, hne⟩
  intro h
  have h02 := congrArg (fun u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ => (u : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
  norm_num [unipotentRadicalUnit, N₁, N₂, Matrix.mul_apply, Fin.sum_univ_three] at h02

end ParabolicFiveGrading

-- ============================================================================
-- Section 2: Index-2 Drazin Splitting & Resolvent Laurent Identity
-- ============================================================================

section DrazinIndex2ResolventLaurent

section AlgebraicSplitting

variable {A : Type*} [Ring A]

/-- Core projector `P_core = X * X^D` reusing `IsDrazinInverse.projection`. -/
def drazinCoreProj (X XD : A) : A :=
  IsDrazinInverse.projection X XD

/-- Radical projector `Q_rad = 1 - P_core` reusing `IsDrazinInverse.complementaryProjection`. -/
def drazinRadProj (X XD : A) : A :=
  IsDrazinInverse.complementaryProjection X XD

/-- Core part `X_core = X * P_core` reusing `IsDrazinInverse.fittingRegularPart`. -/
def drazinCorePart (X XD : A) : A :=
  IsDrazinInverse.fittingRegularPart X XD

/-- Nilpotent radical part `N_rad = X * Q_rad` reusing `IsDrazinInverse.fittingNilpotentPart`. -/
def drazinRadNilp (X XD : A) : A :=
  IsDrazinInverse.fittingNilpotentPart X XD

/-- Complete algebraic splitting laws for an index-2 Drazin pair `IsDrazinInverse X XD 2`,
including exact `N_rad * N_rad = 0`. -/
theorem index2_drazin_splitting_laws {X XD : A} (hD : IsDrazinInverse X XD 2) :
    let P_core := drazinCoreProj X XD
    let Q_rad := drazinRadProj X XD
    let X_core := drazinCorePart X XD
    let N_rad := drazinRadNilp X XD
    P_core * P_core = P_core ∧
    Q_rad * Q_rad = Q_rad ∧
    P_core * Q_rad = 0 ∧
    Q_rad * P_core = 0 ∧
    P_core + Q_rad = 1 ∧
    X = X_core + N_rad ∧
    P_core * X_core = X_core ∧
    X_core * P_core = X_core ∧
    Q_rad * X_core = 0 ∧
    X_core * Q_rad = 0 ∧
    Q_rad * N_rad = N_rad ∧
    N_rad * Q_rad = N_rad ∧
    P_core * N_rad = 0 ∧
    N_rad * P_core = 0 ∧
    N_rad * N_rad = 0 ∧
    X_core * XD = P_core ∧
    XD * X_core = P_core := by
  intro P_core Q_rad X_core N_rad
  have hP2 : P_core * P_core = P_core := IsDrazinInverse.projection_is_idempotent hD
  have hQ2 : Q_rad * Q_rad = Q_rad := IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hPQ : P_core * Q_rad = 0 := IsDrazinInverse.projection_mul_complementaryProjection hD
  have hQP : Q_rad * P_core = 0 := IsDrazinInverse.complementaryProjection_mul_projection hD
  have hsumP : P_core + Q_rad = 1 := IsDrazinInverse.projection_add_complementaryProjection
  have hsumX : X = X_core + N_rad :=
    IsDrazinInverse.fittingRegularPart_add_fittingNilpotentPart_eq_self.symm
  have hPX : P_core * X = X * P_core := IsDrazinInverse.projection_comm_self hD
  have hQX : Q_rad * X = X * Q_rad := IsDrazinInverse.complementaryProjection_comm_self hD
  have hPXc : P_core * X_core = X_core := by
    calc P_core * X_core = P_core * (X * P_core) := rfl
      _ = (P_core * X) * P_core := by rw [← mul_assoc]
      _ = (X * P_core) * P_core := by rw [hPX]
      _ = X * (P_core * P_core) := by rw [mul_assoc]
      _ = X_core := by rw [hP2]; rfl
  have hXcP : X_core * P_core = X_core := by
    calc X_core * P_core = (X * P_core) * P_core := rfl
      _ = X * (P_core * P_core) := by rw [mul_assoc]
      _ = X_core := by rw [hP2]; rfl
  have hQXc : Q_rad * X_core = 0 := by
    calc Q_rad * X_core = Q_rad * (X * P_core) := rfl
      _ = (Q_rad * X) * P_core := by rw [← mul_assoc]
      _ = (X * Q_rad) * P_core := by rw [hQX]
      _ = X * (Q_rad * P_core) := by rw [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]
  have hXcQ : X_core * Q_rad = 0 := by
    calc X_core * Q_rad = (X * P_core) * Q_rad := rfl
      _ = X * (P_core * Q_rad) := by rw [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  have hQNr : Q_rad * N_rad = N_rad := by
    calc Q_rad * N_rad = Q_rad * (X * Q_rad) := rfl
      _ = (Q_rad * X) * Q_rad := by rw [← mul_assoc]
      _ = (X * Q_rad) * Q_rad := by rw [hQX]
      _ = X * (Q_rad * Q_rad) := by rw [mul_assoc]
      _ = N_rad := by rw [hQ2]; rfl
  have hNrQ : N_rad * Q_rad = N_rad := by
    calc N_rad * Q_rad = (X * Q_rad) * Q_rad := rfl
      _ = X * (Q_rad * Q_rad) := by rw [mul_assoc]
      _ = N_rad := by rw [hQ2]; rfl
  have hPNr : P_core * N_rad = 0 := by
    calc P_core * N_rad = P_core * (X * Q_rad) := rfl
      _ = (P_core * X) * Q_rad := by rw [← mul_assoc]
      _ = (X * P_core) * Q_rad := by rw [hPX]
      _ = X * (P_core * Q_rad) := by rw [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  have hNrP : N_rad * P_core = 0 := by
    calc N_rad * P_core = (X * Q_rad) * P_core := rfl
      _ = X * (Q_rad * P_core) := by rw [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]
  have hX2Q : X ^ 2 * Q_rad = 0 := IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  have hNr2 : N_rad * N_rad = 0 := by
    calc N_rad * N_rad = (X * Q_rad) * (X * Q_rad) := rfl
      _ = X * (Q_rad * X) * Q_rad := by noncomm_ring
      _ = X * (X * Q_rad) * Q_rad := by rw [hQX]
      _ = X ^ 2 * (Q_rad * Q_rad) := by rw [pow_two]; noncomm_ring
      _ = X ^ 2 * Q_rad := by rw [hQ2]
      _ = 0 := hX2Q
  have hXcXD : X_core * XD = P_core := by
    calc X_core * XD = X * (X * XD) * XD := rfl
      _ = X * (XD * X * XD) := by rw [← hD.comm]; noncomm_ring
      _ = P_core := by rw [hD.idempotent]; rfl
  have hXDXc : XD * X_core = P_core := by
    calc XD * X_core = XD * (X * (X * XD)) := rfl
      _ = (XD * X * XD) * X := by rw [hD.comm]; noncomm_ring
      _ = XD * X := by rw [hD.idempotent]
      _ = P_core := hD.comm.symm
  exact ⟨hP2, hQ2, hPQ, hQP, hsumP, hsumX, hPXc, hXcP, hQXc, hXcQ, hQNr, hNrQ, hPNr, hNrP,
    hNr2, hXcXD, hXDXc⟩

/-- Bridge from `IsDrazinInverse` on `Matrix n n R` to `Index2Drazin.Nrad_sq_eq_zero`. -/
theorem index2_drazin_matrix_nrad_sq_zero {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] {X XD : Matrix n n R} (hD : IsDrazinInverse X XD 2) :
    let hD_lin : IsDrazinInverse (Matrix.mulVecLin X) (Matrix.mulVecLin XD) 2 :=
      IsDrazinInverse.mk
        (by
          change Matrix.mulVecLin X * Matrix.mulVecLin XD =
              Matrix.mulVecLin XD * Matrix.mulVecLin X
          simp only [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hD.comm])
        (by
          change (Matrix.mulVecLin XD * Matrix.mulVecLin X) * Matrix.mulVecLin XD =
              Matrix.mulVecLin XD
          simp only [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hD.idempotent])
        (by
          have hpow : (Matrix.mulVecLin X) ^ 3 = Matrix.mulVecLin (X ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
          have hpow2 : (Matrix.mulVecLin X) ^ 2 = Matrix.mulVecLin (X ^ 2) := by
            simp only [pow_two, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
          rw [show (2 + 1 : ℕ) = 3 by rfl, hpow, hpow2]
          change (Matrix.mulVecLin (X ^ 3)).comp (Matrix.mulVecLin XD) = Matrix.mulVecLin (X ^ 2)
          rw [← Matrix.mulVecLin_mul, hD.power])
    let D : Index2Drazin R (n → R) := Index2Drazin.ofIsDrazinInverse hD_lin
    D.Nrad.comp D.Nrad = 0 ∧
      Matrix.mulVecLin (drazinRadNilp X XD) = D.Nrad := by
  intro hD_lin D
  refine ⟨D.Nrad_sq_eq_zero, ?_⟩
  exact LinearMap.ext fun v => by
    simp only [D, Index2Drazin.ofIsDrazinInverse, Index2Drazin.Nrad, Index2Drazin.Qrad,
      Index2Drazin.Pcore, drazinRadNilp, IsDrazinInverse.fittingNilpotentPart,
      IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]

end AlgebraicSplitting

section ResolventLaurent

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- **Exact Two-Sided Regularized Resolvent Laurent Identity**:
For any `IsDrazinInverse X XD 2`, `s ≠ 0`, and core resolvent `R_core` satisfying
`P_core * R_core = R_core = R_core * P_core` and `(X_core + s • P_core) * R_core = P_core = R_core * (X_core + s • P_core)`:
`(X + s • 1) * (R_core + s⁻¹ • Q_rad - (s^2)⁻¹ • N_rad) = 1` on both sides. -/
theorem drazin_index2_resolvent_laurent_identity {X XD R_core : A}
    (hD : IsDrazinInverse X XD 2) {s : ℝ} (hs : s ≠ 0)
    (hPL : drazinCoreProj X XD * R_core = R_core)
    (hPR : R_core * drazinCoreProj X XD = R_core)
    (hinvR : (drazinCorePart X XD + s • drazinCoreProj X XD) * R_core = drazinCoreProj X XD)
    (hinvL : R_core * (drazinCorePart X XD + s • drazinCoreProj X XD) = drazinCoreProj X XD) :
    let Q_rad := drazinRadProj X XD
    let N_rad := drazinRadNilp X XD
    let R_reg := R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad
    (X + s • (1 : A)) * R_reg = 1 ∧
      R_reg * (X + s • (1 : A)) = 1 ∧
      IsUnit (X + s • (1 : A)) := by
  intro Q_rad N_rad R_reg
  let P_core := drazinCoreProj X XD
  have hS := index2_drazin_splitting_laws hD
  have hQ2 := hS.2.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hsumP := hS.2.2.2.2.1
  have hsumX := hS.2.2.2.2.2.1
  have hPXc := hS.2.2.2.2.2.2.1
  have hXcP := hS.2.2.2.2.2.2.2.1
  have hQXc := hS.2.2.2.2.2.2.2.2.1
  have hXcQ := hS.2.2.2.2.2.2.2.2.2.1
  have hQNr := hS.2.2.2.2.2.2.2.2.2.2.1
  have hNrQ := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hPNr := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNrP := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNr2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQRc : Q_rad * R_core = 0 := by
    calc Q_rad * R_core = Q_rad * (P_core * R_core) := by rw [hPL]
      _ = (Q_rad * P_core) * R_core := by rw [mul_assoc]
      _ = 0 := by rw [hQP, zero_mul]
  have hRcQ : R_core * Q_rad = 0 := by
    calc R_core * Q_rad = (R_core * P_core) * Q_rad := by rw [hPR]
      _ = R_core * (P_core * Q_rad) := by rw [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  have hNrRc : N_rad * R_core = 0 := by
    calc N_rad * R_core = N_rad * (P_core * R_core) := by rw [hPL]
      _ = (N_rad * P_core) * R_core := by rw [mul_assoc]
      _ = 0 := by rw [hNrP, zero_mul]
  have hRcNr : R_core * N_rad = 0 := by
    calc R_core * N_rad = (R_core * P_core) * N_rad := by rw [hPR]
      _ = R_core * (P_core * N_rad) := by rw [mul_assoc]
      _ = 0 := by rw [hPNr, mul_zero]
  have hXcNr : drazinCorePart X XD * N_rad = 0 := by
    calc drazinCorePart X XD * N_rad = (drazinCorePart X XD * P_core) * N_rad := by rw [hXcP]
      _ = drazinCorePart X XD * (P_core * N_rad) := by rw [mul_assoc]
      _ = 0 := by rw [hPNr, mul_zero]
  have hNrXc : N_rad * drazinCorePart X XD = 0 := by
    calc N_rad * drazinCorePart X XD = N_rad * (P_core * drazinCorePart X XD) := by rw [hPXc]
      _ = (N_rad * P_core) * drazinCorePart X XD := by rw [mul_assoc]
      _ = 0 := by rw [hNrP, zero_mul]
  have hsplit : X + s • (1 : A) =
      (drazinCorePart X XD + s • P_core) + (s • Q_rad + N_rad) := by
    calc X + s • (1 : A)
        = (drazinCorePart X XD + N_rad) + s • (P_core + Q_rad) := by
            conv_lhs => rw [hsumX, ← hsumP]
      _ = (drazinCorePart X XD + s • P_core) + (s • Q_rad + N_rad) := by
            rw [smul_add]; abel
  have hC_rad_R : (drazinCorePart X XD + s • P_core) * (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) = 0 := by
    simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hXcQ, hPQ, hXcNr, hPNr]
    simp only [smul_zero, add_zero, sub_zero]
  have hC_rad_L : (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) * (drazinCorePart X XD + s • P_core) = 0 := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc]
    rw [hQXc, hQP, hNrXc, hNrP]
    simp only [smul_zero, add_zero, sub_zero]
  have hR_rad_R : (s • Q_rad + N_rad) * R_core = 0 := by
    rw [add_mul, smul_mul_assoc, hQRc, smul_zero, zero_add, hNrRc]
  have hR_rad_L : R_core * (s • Q_rad + N_rad) = 0 := by
    rw [mul_add, mul_smul_comm, hRcQ, smul_zero, zero_add, hRcNr]
  have hRad_R : (s • Q_rad + N_rad) * (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) = Q_rad := by
    simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hQ2, hNrQ, hQNr, hNr2]
    simp only [add_zero, smul_smul, smul_add]
    rw [inv_mul_cancel₀ hs, one_smul, show (s ^ 2)⁻¹ * s = s⁻¹ by field_simp [hs],
      add_sub_cancel_right]
  have hRad_L : (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) * (s • Q_rad + N_rad) = Q_rad := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc]
    rw [hQ2, hQNr, hNrQ, hNr2]
    simp only [smul_zero, sub_zero, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hs, one_smul, show s * (s ^ 2)⁻¹ = s⁻¹ by field_simp [hs], sub_add_cancel]
  have hR : (X + s • (1 : A)) * R_reg = 1 := by
    dsimp [R_reg]
    rw [hsplit, show R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad =
      R_core + (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) by abel]
    calc ((drazinCorePart X XD + s • P_core) + (s • Q_rad + N_rad)) *
          (R_core + (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad))
        = (drazinCorePart X XD + s • P_core) * R_core +
            (drazinCorePart X XD + s • P_core) * (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) +
            (s • Q_rad + N_rad) * R_core +
            (s • Q_rad + N_rad) * (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) := by
            simp only [add_mul, mul_add]; abel
      _ = P_core + 0 + 0 + Q_rad := by rw [hinvR, hC_rad_R, hR_rad_R, hRad_R]
      _ = 1 := by rw [add_zero, add_zero, hsumP]
  have hL : R_reg * (X + s • (1 : A)) = 1 := by
    dsimp [R_reg]
    rw [hsplit, show R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad =
      R_core + (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) by abel]
    calc (R_core + (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad)) *
          ((drazinCorePart X XD + s • P_core) + (s • Q_rad + N_rad))
        = R_core * (drazinCorePart X XD + s • P_core) +
            R_core * (s • Q_rad + N_rad) +
            (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) * (drazinCorePart X XD + s • P_core) +
            (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) * (s • Q_rad + N_rad) := by
            simp only [add_mul, mul_add]; abel
      _ = P_core + 0 + 0 + Q_rad := by rw [hinvL, hR_rad_L, hC_rad_L, hRad_L]
      _ = 1 := by rw [add_zero, add_zero, hsumP]
  exact ⟨hR, hL, ⟨⟨X + s • (1 : A), R_reg, hR, hL⟩, rfl⟩⟩

/-- **Laurent Pole Isolation Theorem**:
Separates the regular core resolvent `R_core`, the simple pole `s⁻¹ • Q_rad`, and the
nilpotent-2 double pole `-(s^2)⁻¹ • N_rad` of `Ring.inverse (X + s • 1)`. -/
theorem drazin_index2_resolvent_pole_isolation {X XD R_core : A}
    (hD : IsDrazinInverse X XD 2) {s : ℝ} (hs : s ≠ 0)
    (hPL : drazinCoreProj X XD * R_core = R_core)
    (hPR : R_core * drazinCoreProj X XD = R_core)
    (hinvR : (drazinCorePart X XD + s • drazinCoreProj X XD) * R_core = drazinCoreProj X XD)
    (hinvL : R_core * (drazinCorePart X XD + s • drazinCoreProj X XD) = drazinCoreProj X XD) :
    let P_core := drazinCoreProj X XD
    let Q_rad := drazinRadProj X XD
    let N_rad := drazinRadNilp X XD
    Ring.inverse (X + s • (1 : A)) = R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad ∧
    P_core * Ring.inverse (X + s • (1 : A)) = R_core ∧
    Q_rad * Ring.inverse (X + s • (1 : A)) = s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad ∧
    N_rad * Ring.inverse (X + s • (1 : A)) = s⁻¹ • N_rad ∧
    (s ^ 2) • (Q_rad * Ring.inverse (X + s • (1 : A)) - s⁻¹ • Q_rad) = -N_rad := by
  intro P_core Q_rad N_rad
  obtain ⟨hR, hL, _⟩ := drazin_index2_resolvent_laurent_identity hD hs hPL hPR hinvR hinvL
  let u : Aˣ := ⟨X + s • (1 : A), R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad, hR, hL⟩
  have hinv_eq : Ring.inverse (X + s • (1 : A)) = R_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad := by
    change Ring.inverse (u : A) = (u⁻¹ : Aˣ)
    rw [Ring.inverse_unit]
  have hS := index2_drazin_splitting_laws hD
  have hQ2 := hS.2.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hQNr := hS.2.2.2.2.2.2.2.2.2.2.1
  have hNrQ := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hPNr := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNrP := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNr2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQRc : Q_rad * R_core = 0 := by
    calc Q_rad * R_core = Q_rad * (P_core * R_core) := by rw [hPL]
      _ = (Q_rad * P_core) * R_core := by rw [mul_assoc]
      _ = 0 := by rw [hQP, zero_mul]
  have hNrRc : N_rad * R_core = 0 := by
    calc N_rad * R_core = N_rad * (P_core * R_core) := by rw [hPL]
      _ = (N_rad * P_core) * R_core := by rw [mul_assoc]
      _ = 0 := by rw [hNrP, zero_mul]
  refine ⟨hinv_eq, ?_, ?_, ?_, ?_⟩
  · rw [hinv_eq, mul_sub, mul_add, hPL, mul_smul_comm, hPQ, smul_zero, add_zero,
      mul_smul_comm, hPNr, smul_zero, sub_zero]
  · rw [hinv_eq, mul_sub, mul_add, hQRc, zero_add, mul_smul_comm, hQ2, mul_smul_comm, hQNr]
  · rw [hinv_eq, mul_sub, mul_add, hNrRc, zero_add, mul_smul_comm, hNrQ, mul_smul_comm, hNr2,
      smul_zero, sub_zero]
  · rw [hinv_eq, mul_sub, mul_add, hQRc, zero_add, mul_smul_comm, hQ2, mul_smul_comm, hQNr]
    have hsub : (s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) - s⁻¹ • Q_rad = -((s ^ 2)⁻¹ • N_rad) := by abel
    rw [hsub, smul_neg, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_smul]

/-- Explicit core-resolvent construction from invertibility of `X_core + s • P_core + Q_rad`
(used directly for all `s > 0` when the core is positive). -/
theorem core_resolvent_of_is_unit_add_qrad {X XD : A} (hD : IsDrazinInverse X XD 2) {s : ℝ}
    (hu : IsUnit (drazinCorePart X XD + s • drazinCoreProj X XD + drazinRadProj X XD)) :
    let P_core := drazinCoreProj X XD
    let Q_rad := drazinRadProj X XD
    let X_core := drazinCorePart X XD
    let R_core := Ring.inverse (X_core + s • P_core + Q_rad) * P_core
    P_core * R_core = R_core ∧
    R_core * P_core = R_core ∧
    (X_core + s • P_core) * R_core = P_core ∧
    R_core * (X_core + s • P_core) = P_core := by
  intro P_core Q_rad X_core R_core
  have hS := index2_drazin_splitting_laws hD
  have hP2 := hS.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hPXc := hS.2.2.2.2.2.2.1
  have hXcP := hS.2.2.2.2.2.2.2.1
  rcases hu with ⟨u, hu_eq⟩
  have hcomm_u : (u : A) * P_core = P_core * (u : A) := by
    rw [hu_eq]
    calc (X_core + s • P_core + Q_rad) * P_core
        = X_core * P_core + s • (P_core * P_core) + Q_rad * P_core := by
            simp only [add_mul, smul_mul_assoc]
      _ = P_core * X_core + s • (P_core * P_core) + P_core * Q_rad := by
            rw [hXcP, hPXc, hQP, hPQ]
      _ = P_core * (X_core + s • P_core + Q_rad) := by
            simp only [mul_add, mul_smul_comm]
  have hcomm_inv : (↑(u⁻¹) : A) * P_core = P_core * (↑(u⁻¹) : A) := by
    calc (↑(u⁻¹) : A) * P_core
        = (↑(u⁻¹) : A) * (P_core * ((u : A) * (↑(u⁻¹) : A))) := by simp
      _ = (↑(u⁻¹) : A) * ((P_core * (u : A)) * (↑(u⁻¹) : A)) := by noncomm_ring
      _ = ((↑(u⁻¹) : A) * (u : A)) * P_core * (↑(u⁻¹) : A) := by rw [← hcomm_u]; noncomm_ring
      _ = P_core * (↑(u⁻¹) : A) := by simp
  have hinv_eq : Ring.inverse (X_core + s • P_core + Q_rad) = (↑(u⁻¹) : A) := by
    rw [← hu_eq, Ring.inverse_unit]
  have hRc_eq : R_core = (↑(u⁻¹) : A) * P_core := by dsimp [R_core]; rw [hinv_eq]
  have hPL : P_core * R_core = R_core := by
    rw [hRc_eq, ← mul_assoc, ← hcomm_inv, mul_assoc, hP2]
  have hPR : R_core * P_core = R_core := by
    rw [hRc_eq, mul_assoc, hP2]
  have hR : (X_core + s • P_core) * R_core = P_core := by
    calc (X_core + s • P_core) * R_core
        = (X_core + s • P_core + Q_rad) * (P_core * (↑(u⁻¹) : A)) := by
            rw [hRc_eq, hcomm_inv]
            calc (X_core + s • P_core) * (P_core * (↑(u⁻¹) : A))
                = (X_core + s • P_core) * (P_core * (↑(u⁻¹) : A)) +
                    (Q_rad * P_core) * (↑(u⁻¹) : A) := by rw [hQP, zero_mul, add_zero]
              _ = (X_core + s • P_core + Q_rad) * (P_core * (↑(u⁻¹) : A)) := by noncomm_ring
      _ = ((u : A) * (↑(u⁻¹) : A)) * P_core := by
            rw [← hu_eq, ← hcomm_inv, mul_assoc]
      _ = P_core := by simp
  have hL : R_core * (X_core + s • P_core) = P_core := by
    calc R_core * (X_core + s • P_core)
        = (↑(u⁻¹) : A) * (P_core * (X_core + s • P_core)) := by rw [hRc_eq, mul_assoc]
      _ = (↑(u⁻¹) : A) * (P_core * (X_core + s • P_core + Q_rad)) := by
            congr 1
            symm
            rw [mul_add, hPQ, add_zero]
      _ = (↑(u⁻¹) : A) * ((u : A) * P_core) := by rw [← hu_eq, ← hcomm_u]
      _ = ((↑(u⁻¹) : A) * (u : A)) * P_core := by rw [mul_assoc]
      _ = P_core := by simp
  exact ⟨hPL, hPR, hR, hL⟩

/-- Analytic small-`s` core resolvent `R_core(s) = X^D * (1 + s X^D)⁻¹` in any Banach algebra
when `‖s • X^D‖ < 1`. -/
theorem core_resolvent_of_norm_smul_lt_one {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {X XD : B} (hD : IsDrazinInverse X XD 2) {s : ℝ} (hs : ‖s • XD‖ < 1) :
    let P_core := drazinCoreProj X XD
    let X_core := drazinCorePart X XD
    let R_core := XD * Ring.inverse (1 + s • XD)
    P_core * R_core = R_core ∧
    R_core * P_core = R_core ∧
    (X_core + s • P_core) * R_core = P_core ∧
    R_core * (X_core + s • P_core) = P_core := by
  intro P_core X_core R_core
  have hS := index2_drazin_splitting_laws hD
  have hXcXD := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXDXc := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs_neg : ‖-(s • XD)‖ < 1 := by rw [norm_neg]; exact hs
  let u : Bˣ := Units.oneSub (-(s • XD)) hs_neg
  have hu_eq : (u : B) = 1 + s • XD := by
    change (Units.oneSub (-(s • XD)) hs_neg : B) = 1 + s • XD
    rw [Units.val_oneSub, sub_neg_eq_add]
  have hinv_eq : Ring.inverse (1 + s • XD) = (↑(u⁻¹) : B) := by
    rw [← hu_eq, Ring.inverse_unit]
  have hPXD : P_core * XD = XD := by
    calc P_core * XD = (X * XD) * XD := rfl
      _ = (XD * X) * XD := by rw [hD.comm]
      _ = XD := hD.idempotent
  have hXDP : XD * P_core = XD := by
    calc XD * P_core = XD * (X * XD) := rfl
      _ = XD * X * XD := by rw [mul_assoc]
      _ = XD := hD.idempotent
  have hcomm_u : (u : B) * P_core = P_core * (u : B) := by
    rw [hu_eq]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPXD, hXDP]
  have hcomm_inv : (↑(u⁻¹) : B) * P_core = P_core * (↑(u⁻¹) : B) := by
    calc (↑(u⁻¹) : B) * P_core
        = (↑(u⁻¹) : B) * (P_core * ((u : B) * (↑(u⁻¹) : B))) := by simp
      _ = (↑(u⁻¹) : B) * ((P_core * (u : B)) * (↑(u⁻¹) : B)) := by noncomm_ring
      _ = ((↑(u⁻¹) : B) * (u : B)) * P_core * (↑(u⁻¹) : B) := by rw [← hcomm_u]; noncomm_ring
      _ = P_core * (↑(u⁻¹) : B) := by simp
  have hPL : P_core * R_core = R_core := by
    dsimp [R_core]
    rw [← mul_assoc, hPXD]
  have hPR : R_core * P_core = R_core := by
    dsimp [R_core]
    rw [hinv_eq, mul_assoc, hcomm_inv, ← mul_assoc, hXDP]
  have hR : (X_core + s • P_core) * R_core = P_core := by
    dsimp [R_core]
    rw [hinv_eq]
    calc (X_core + s • P_core) * (XD * (↑(u⁻¹) : B))
        = ((X_core * XD) + s • (P_core * XD)) * (↑(u⁻¹) : B) := by
            simp only [add_mul, smul_mul_assoc, mul_assoc]
      _ = (P_core + s • XD) * (↑(u⁻¹) : B) := by rw [hXcXD, hPXD]
      _ = (P_core * (1 + s • XD)) * (↑(u⁻¹) : B) := by
            rw [mul_add, mul_one, mul_smul_comm, hPXD]
      _ = P_core * ((u : B) * (↑(u⁻¹) : B)) := by rw [← hu_eq, mul_assoc]
      _ = P_core := by simp
  have hL : R_core * (X_core + s • P_core) = P_core := by
    dsimp [R_core]
    rw [hinv_eq]
    have hcomm_XD : (↑(u⁻¹) : B) * XD = XD * (↑(u⁻¹) : B) := by
      have hcu : (u : B) * XD = XD * (u : B) := by
        rw [hu_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      calc (↑(u⁻¹) : B) * XD
          = (↑(u⁻¹) : B) * (XD * ((u : B) * (↑(u⁻¹) : B))) := by simp
        _ = (↑(u⁻¹) : B) * ((XD * (u : B)) * (↑(u⁻¹) : B)) := by noncomm_ring
        _ = ((↑(u⁻¹) : B) * (u : B)) * XD * (↑(u⁻¹) : B) := by rw [← hcu]; noncomm_ring
        _ = XD * (↑(u⁻¹) : B) := by simp
    calc XD * (↑(u⁻¹) : B) * (X_core + s • P_core)
        = (↑(u⁻¹) : B) * (XD * X_core + s • (XD * P_core)) := by
            rw [← hcomm_XD, mul_assoc, mul_add, mul_smul_comm]
      _ = (↑(u⁻¹) : B) * (P_core + s • XD) := by rw [hXDXc, hXDP]
      _ = (↑(u⁻¹) : B) * ((1 + s • XD) * P_core) := by
            rw [add_mul, one_mul, smul_mul_assoc, hXDP]
      _ = ((↑(u⁻¹) : B) * (u : B)) * P_core := by rw [← hu_eq, mul_assoc]
      _ = P_core := by simp
  exact ⟨hPL, hPR, hR, hL⟩

end ResolventLaurent

end DrazinIndex2ResolventLaurent

-- ============================================================================
-- Section 3: Regular Core Logarithm, Pole Asymptotic & Block Determinant Boundary
-- ============================================================================

section RegularCoreLogAndPole

section AbstractCStarLogCore

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [PartialOrder A] [StarOrderedRing A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [CompleteSpace A]

/-- Regular core logarithm `Log_core(X) = P_core * CFC.log (X_core + Q_rad) * P_core`.
Uses Mathlib's `CFC.log` (valid on all positive core spectra, not only `‖X - 1‖ < 1`). -/
def logCore (X XD : A) : A :=
  drazinCoreProj X XD * CFC.log (drazinCorePart X XD + drazinRadProj X XD) * drazinCoreProj X XD

/-- Core part of the regularized logarithm at shift `ε > 0`:
`Log_core_reg(X, ε) = P_core * CFC.log (X_core + ε • P_core + Q_rad) * P_core`. -/
def logCoreReg (X XD : A) (ε : ℝ) : A :=
  drazinCoreProj X XD *
    CFC.log (drazinCorePart X XD + ε • drazinCoreProj X XD + drazinRadProj X XD) *
    drazinCoreProj X XD

/-- Full regularized logarithm separating regular core from the logarithmic pole `ln(ε) Q_rad`
and nilpotent-2 pole `ε⁻¹ N_rad`:
`Log_reg(X, ε) = Log_core_reg(X, ε) + Real.log ε • Q_rad + ε⁻¹ • N_rad`. -/
def logReg (X XD : A) (ε : ℝ) : A :=
  logCoreReg X XD ε + Real.log ε • drazinRadProj X XD + ε⁻¹ • drazinRadNilp X XD

omit [StarRing A] [StarOrderedRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [CompleteSpace A] in
private lemma is_unit_one_add_of_nonneg {b : A} (hb : 0 ≤ b) : IsUnit (1 + b) := by
  have hspec : (-1 : ℝ) ∉ spectrum ℝ b := by
    intro hmem
    have hnn := spectrum_nonneg_of_nonneg hb hmem
    linarith
  simpa [map_neg, map_one, neg_sub, sub_neg_eq_add, add_comm] using
    (spectrum.notMem_iff.mp hspec).neg

private lemma qrad_mul_cfc_log_eq_zero_of_core_pos {C Q : A}
    (hQ2 : Q * Q = Q) (hQsa : IsSelfAdjoint Q)
    (hCQ : C * Q = 0) (hQC : Q * C = 0)
    (hpos : IsStrictlyPositive (C + Q)) :
    Q * CFC.log (C + Q) = 0 ∧ CFC.log (C + Q) * Q = 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hcomm_A : Commute (C + Q) Q := by
    change (C + Q) * Q = Q * (C + Q)
    rw [add_mul, mul_add, hCQ, hQC]
  have hcomm_log : Commute Q (CFC.log (C + Q)) :=
    (hcomm_A.cfc_real Real.log).symm
  let L : A := CFC.log (C + Q)
  let Z : A := Q * L
  have hLsa : IsSelfAdjoint L := IsSelfAdjoint.log
  have hZsa : IsSelfAdjoint Z := by
    change star (Q * L) = Q * L
    rw [star_mul, hLsa.star_eq, hQsa.star_eq, hcomm_log.eq]
  have hexp_L : NormedSpace.exp L = C + Q := CFC.exp_log (C + Q) hpos
  have hZ_pow : ∀ k : ℕ, Z ^ (k + 1) = Q * L ^ (k + 1) := by
    intro k
    have hcomm_pow : Commute Q L := hcomm_log
    rw [show Z = Q * L from rfl, hcomm_pow.mul_pow (k + 1)]
    have hQp : Q ^ (k + 1) = Q := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hQ2]
    rw [hQp]
  have hexp_Z_sum : NormedSpace.exp Z = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • Z ^ k := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
  have hexp_L_sum : NormedSpace.exp L = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • L ^ k := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
  have hsum_Z : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • Z ^ k :=
    NormedSpace.expSeries_summable' Z
  have hsum_L : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • L ^ k :=
    NormedSpace.expSeries_summable' L
  let mulQ : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A Q
  let mul1mQ : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A (1 - Q)
  have h1mQ_Z : (1 - Q) * Z = 0 := by
    dsimp [Z]
    calc (1 - Q) * (Q * L) = (Q - Q * Q) * L := by noncomm_ring
      _ = 0 := by rw [hQ2, sub_self, zero_mul]
  have hQ_expZ : Q * NormedSpace.exp Z = Q * NormedSpace.exp L := by
    change mulQ (NormedSpace.exp Z) = mulQ (NormedSpace.exp L)
    rw [hexp_Z_sum, hexp_L_sum, mulQ.map_tsum hsum_Z, mulQ.map_tsum hsum_L]
    refine tsum_congr fun k => ?_
    cases k with
    | zero => simp [mulQ]
    | succ k =>
        simp only [mulQ, ContinuousLinearMap.mul_apply', mul_smul_comm]
        congr 1
        rw [hZ_pow k, ← mul_assoc, hQ2]
  have h1mQ_expZ : (1 - Q) * NormedSpace.exp Z = 1 - Q := by
    change mul1mQ (NormedSpace.exp Z) = 1 - Q
    rw [hexp_Z_sum, mul1mQ.map_tsum hsum_Z]
    rw [tsum_eq_single 0]
    · simp [mul1mQ]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k =>
          simp only [mul1mQ, ContinuousLinearMap.mul_apply', mul_smul_comm]
          rw [pow_succ', ← mul_assoc, h1mQ_Z, zero_mul, smul_zero]
  have hexp_Z_eq_one : NormedSpace.exp Z = 1 := by
    calc NormedSpace.exp Z
        = (1 - Q) * NormedSpace.exp Z + Q * NormedSpace.exp Z := by noncomm_ring
      _ = (1 - Q) + Q * (C + Q) := by rw [h1mQ_expZ, hQ_expZ, hexp_L]
      _ = (1 - Q) + (Q * C + Q * Q) := by rw [mul_add]
      _ = (1 - Q) + Q := by rw [hQC, hQ2, zero_add]
      _ = 1 := by abel
  have hZ_eq_zero : Z = 0 := by
    calc Z = CFC.log (NormedSpace.exp Z) := (CFC.log_exp Z hZsa).symm
      _ = CFC.log (1 : A) := by rw [hexp_Z_eq_one]
      _ = 0 := CFC.log_one
  exact ⟨hZ_eq_zero, hcomm_log.eq.symm.trans hZ_eq_zero⟩

/-- **Regular Core Logarithm & Zero Radical Leakage Theorem**:
For `IsDrazinInverse X XD 2` with self-adjoint `P_core` and strictly positive `X_core + Q_rad`
(arbitrary positive spectrum on `im(P_core)`):
1. `Q_rad * CFC.log (X_core + Q_rad) = 0` and `CFC.log (X_core + Q_rad) * Q_rad = 0`;
2. `logCore X XD = CFC.log (X_core + Q_rad)` and `IsSelfAdjoint (logCore X XD)`;
3. Zero radical leakage: `Q_rad * logCore X XD = 0` and `logCore X XD * Q_rad = 0`;
4. Core projection stability: `P_core * logCore X XD = logCore X XD` and `logCore X XD * P_core = logCore X XD`;
5. Exact exponential recovery: `exp (logCore X XD) = X_core + Q_rad` and
   `exp (logCore X XD) * P_core = X_core ∧ P_core * exp (logCore X XD) = X_core`. -/
theorem log_core_zero_leakage_and_exp_recovery {X XD : A}
    (hD : IsDrazinInverse X XD 2)
    (hP_sa : IsSelfAdjoint (drazinCoreProj X XD))
    (hpos : IsStrictlyPositive (drazinCorePart X XD + drazinRadProj X XD)) :
    let P_core := drazinCoreProj X XD
    let Q_rad := drazinRadProj X XD
    let X_core := drazinCorePart X XD
    Q_rad * CFC.log (X_core + Q_rad) = 0 ∧
    CFC.log (X_core + Q_rad) * Q_rad = 0 ∧
    logCore X XD = CFC.log (X_core + Q_rad) ∧
    IsSelfAdjoint (logCore X XD) ∧
    Q_rad * logCore X XD = 0 ∧
    logCore X XD * Q_rad = 0 ∧
    P_core * logCore X XD = logCore X XD ∧
    logCore X XD * P_core = logCore X XD ∧
    NormedSpace.exp (logCore X XD) = X_core + Q_rad ∧
    NormedSpace.exp (logCore X XD) * P_core = X_core ∧
    P_core * NormedSpace.exp (logCore X XD) = X_core := by
  intro P_core Q_rad X_core
  have hS := index2_drazin_splitting_laws hD
  have hQ2 := hS.2.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hsumP := hS.2.2.2.2.1
  have hPXc := hS.2.2.2.2.2.2.1
  have hXcP := hS.2.2.2.2.2.2.2.1
  have hQXc := hS.2.2.2.2.2.2.2.2.1
  have hXcQ := hS.2.2.2.2.2.2.2.2.2.1
  have hQ_sa : IsSelfAdjoint Q_rad := (IsSelfAdjoint.one (R := A)).sub hP_sa
  obtain ⟨hQL, hLQ⟩ := qrad_mul_cfc_log_eq_zero_of_core_pos hQ2 hQ_sa hXcQ hQXc hpos
  have hP_eq : P_core = 1 - Q_rad := by
    calc P_core = (P_core + Q_rad) - Q_rad := by abel
      _ = 1 - Q_rad := by rw [hsumP]
  have hlog_eq : logCore X XD = CFC.log (X_core + Q_rad) := by
    change P_core * CFC.log (X_core + Q_rad) * P_core = CFC.log (X_core + Q_rad)
    rw [hP_eq, sub_mul, one_mul, hQL, sub_zero, mul_sub, mul_one, hLQ, sub_zero]
  have hsa_log : IsSelfAdjoint (logCore X XD) := by
    rw [hlog_eq]; exact IsSelfAdjoint.log
  have hPL : P_core * logCore X XD = logCore X XD := by
    rw [hlog_eq, hP_eq, sub_mul, one_mul, hQL, sub_zero]
  have hLP : logCore X XD * P_core = logCore X XD := by
    rw [hlog_eq, hP_eq, mul_sub, mul_one, hLQ, sub_zero]
  have hexp : NormedSpace.exp (logCore X XD) = X_core + Q_rad := by
    rw [hlog_eq]; exact CFC.exp_log (X_core + Q_rad) hpos
  have hexp_P : NormedSpace.exp (logCore X XD) * P_core = X_core := by
    rw [hexp, add_mul, hXcP, hQP, add_zero]
  have hP_exp : P_core * NormedSpace.exp (logCore X XD) = X_core := by
    rw [hexp, mul_add, hPXc, hPQ, add_zero]
  exact ⟨hQL, hLQ, hlog_eq, hsa_log, by rw [hlog_eq]; exact hQL, by rw [hlog_eq]; exact hLQ,
    hPL, hLP, hexp, hexp_P, hP_exp⟩

omit [CompleteSpace A] in
/-- Strict positivity of `X_core + ε • P_core + Q_rad` for every `ε > 0` whenever
`X_core + Q_rad` is strictly positive and `P_core` is self-adjoint. -/
theorem is_strictly_positive_core_add_smul [StarModule ℝ A] {X XD : A}
    (hD : IsDrazinInverse X XD 2)
    (hP_sa : IsSelfAdjoint (drazinCoreProj X XD))
    (hpos : IsStrictlyPositive (drazinCorePart X XD + drazinRadProj X XD))
    {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive (drazinCorePart X XD + ε • drazinCoreProj X XD + drazinRadProj X XD) := by
  let P_core := drazinCoreProj X XD
  let Q_rad := drazinRadProj X XD
  let X_core := drazinCorePart X XD
  have hS := index2_drazin_splitting_laws hD
  have hP2 := hS.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hPXc := hS.2.2.2.2.2.2.1
  have hXcP := hS.2.2.2.2.2.2.2.1
  have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hεP_nn : 0 ≤ ε • P_core := by
    have hmul : ε • P_core = star (Real.sqrt ε • P_core) * (Real.sqrt ε • P_core) := by
      rw [star_smul, star_trivial, hP_sa.star_eq, smul_mul_smul_comm, hsq_ε, hP2]
    rw [hmul]
    exact star_mul_self_nonneg _
  have hsum_nn : 0 ≤ X_core + ε • P_core + Q_rad := by
    rw [show X_core + ε • P_core + Q_rad = (X_core + Q_rad) + ε • P_core by abel]
    exact add_nonneg hpos.nonneg hεP_nn
  rcases hpos.isUnit with ⟨u, hu⟩
  have hcomm_P : Commute (X_core + Q_rad) P_core := by
    change (X_core + Q_rad) * P_core = P_core * (X_core + Q_rad)
    rw [add_mul, mul_add, hXcP, hQP, hPXc, hPQ]
  have hcomm_uinv : Commute (↑(u⁻¹) : A) P_core := by
    have hcomm_u : (u : A) * P_core = P_core * (u : A) := hu ▸ hcomm_P
    change (↑(u⁻¹) : A) * P_core = P_core * (↑(u⁻¹) : A)
    calc (↑(u⁻¹) : A) * P_core
        = (↑(u⁻¹) : A) * (P_core * ((u : A) * (↑(u⁻¹) : A))) := by simp
      _ = (↑(u⁻¹) : A) * ((P_core * (u : A)) * (↑(u⁻¹) : A)) := by noncomm_ring
      _ = ((↑(u⁻¹) : A) * (u : A)) * P_core * (↑(u⁻¹) : A) := by rw [← hcomm_u]; noncomm_ring
      _ = P_core * (↑(u⁻¹) : A) := by simp
  have hinv_rpow : (u : A) ^ (-1 : ℝ) = (↑(u⁻¹) : A) :=
    CFC.rpow_neg_one_eq_inv u (hu ▸ hpos.nonneg)
  have huinv_nn : 0 ≤ (↑(u⁻¹) : A) :=
    hinv_rpow ▸ CFC.rpow_nonneg
  let S : A := Real.sqrt ε • (CFC.sqrt (↑(u⁻¹) : A) * P_core)
  have hS_prod : star S * S = ε • ((↑(u⁻¹) : A) * P_core) := by
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (↑(u⁻¹) : A)) :=
      (CFC.sqrt_nonneg (↑(u⁻¹) : A)).isSelfAdjoint
    calc star S * S
        = (Real.sqrt ε • (star P_core * star (CFC.sqrt (↑(u⁻¹) : A)))) *
            (Real.sqrt ε • (CFC.sqrt (↑(u⁻¹) : A) * P_core)) := by
            simp [S, star_smul, star_mul]
      _ = ε • (P_core * (CFC.sqrt (↑(u⁻¹) : A) * CFC.sqrt (↑(u⁻¹) : A)) * P_core) := by
            rw [smul_mul_smul_comm, hsq_ε, hP_sa.star_eq, hsqrt_sa.star_eq]
            congr 1; noncomm_ring
      _ = ε • (P_core * (↑(u⁻¹) : A) * P_core) := by rw [CFC.sqrt_mul_sqrt_self (↑(u⁻¹) : A) huinv_nn]
      _ = ε • ((↑(u⁻¹) : A) * (P_core * P_core)) := by rw [← hcomm_uinv.eq, mul_assoc]
      _ = ε • ((↑(u⁻¹) : A) * P_core) := by rw [hP2]
  have hprod_nn : 0 ≤ ε • ((↑(u⁻¹) : A) * P_core) := by
    rw [← hS_prod]
    exact star_mul_self_nonneg S
  have h1_unit : IsUnit (1 + ε • ((↑(u⁻¹) : A) * P_core)) :=
    is_unit_one_add_of_nonneg hprod_nn
  have hfac : X_core + ε • P_core + Q_rad = (u : A) * (1 + ε • ((↑(u⁻¹) : A) * P_core)) := by
    symm
    calc (u : A) * (1 + ε • ((↑(u⁻¹) : A) * P_core))
        = (u : A) + ε • (((u : A) * (↑(u⁻¹) : A)) * P_core) := by
            rw [mul_add, mul_one, mul_smul_comm, mul_assoc]
      _ = (X_core + Q_rad) + ε • P_core := by rw [Units.mul_inv, one_mul, hu]
      _ = X_core + ε • P_core + Q_rad := by abel
  have hunit : IsUnit (X_core + ε • P_core + Q_rad) := by
    rw [hfac]
    exact u.isUnit.mul h1_unit
  exact hunit.isStrictlyPositive hsum_nn

/-- **Exact Regularized Logarithm Identity (`exp (logReg X XD ε) = X + ε • 1`)**:
For every `ε > 0`, `NormedSpace.exp (logReg X XD ε) = X + ε • 1`, separating the regular
core `logCoreReg X XD ε` (with zero radical leakage) from the logarithmic pole
`Real.log ε • Q_rad` and nilpotent pole `ε⁻¹ • N_rad`. -/
theorem log_reg_exp_eq_add_smul [StarModule ℝ A] {X XD : A}
    (hD : IsDrazinInverse X XD 2)
    (hP_sa : IsSelfAdjoint (drazinCoreProj X XD))
    (hpos : IsStrictlyPositive (drazinCorePart X XD + drazinRadProj X XD))
    {ε : ℝ} (hε : 0 < ε) :
    let P_core := drazinCoreProj X XD
    let Q_rad := drazinRadProj X XD
    let N_rad := drazinRadNilp X XD
    let X_core := drazinCorePart X XD
    logCoreReg X XD ε = CFC.log (X_core + ε • P_core + Q_rad) ∧
    Q_rad * logCoreReg X XD ε = 0 ∧
    logCoreReg X XD ε * Q_rad = 0 ∧
    NormedSpace.exp (Real.log ε • Q_rad + ε⁻¹ • N_rad) = P_core + ε • Q_rad + N_rad ∧
    NormedSpace.exp (logReg X XD ε) = X + ε • (1 : A) := by
  intro P_core Q_rad N_rad X_core
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hS := index2_drazin_splitting_laws hD
  have hP2 := hS.1
  have hQ2 := hS.2.1
  have hPQ := hS.2.2.1
  have hQP := hS.2.2.2.1
  have hsumP := hS.2.2.2.2.1
  have hsumX := hS.2.2.2.2.2.1
  have hPXc := hS.2.2.2.2.2.2.1
  have hXcP := hS.2.2.2.2.2.2.2.1
  have hQXc := hS.2.2.2.2.2.2.2.2.1
  have hXcQ := hS.2.2.2.2.2.2.2.2.2.1
  have hQNr := hS.2.2.2.2.2.2.2.2.2.2.1
  have hNrQ := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hPNr := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNrP := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNr2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ_sa : IsSelfAdjoint Q_rad := (IsSelfAdjoint.one (R := A)).sub hP_sa
  have hpos_ε := is_strictly_positive_core_add_smul hD hP_sa hpos hε
  have hCεQ : (X_core + ε • P_core) * Q_rad = 0 := by
    rw [add_mul, hXcQ, smul_mul_assoc, hPQ, smul_zero, add_zero]
  have hQCε : Q_rad * (X_core + ε • P_core) = 0 := by
    rw [mul_add, hQXc, mul_smul_comm, hQP, smul_zero, add_zero]
  obtain ⟨hQL, hLQ⟩ := qrad_mul_cfc_log_eq_zero_of_core_pos hQ2 hQ_sa hCεQ hQCε
    (by simpa [add_assoc] using hpos_ε)
  have hP_eq : P_core = 1 - Q_rad := by
    calc P_core = (P_core + Q_rad) - Q_rad := by abel
      _ = 1 - Q_rad := by rw [hsumP]
  have hcore_eq : logCoreReg X XD ε = CFC.log (X_core + ε • P_core + Q_rad) := by
    change P_core * CFC.log (X_core + ε • P_core + Q_rad) * P_core =
      CFC.log (X_core + ε • P_core + Q_rad)
    nth_rw 1 [hP_eq]
    nth_rw 2 [hP_eq]
    rw [sub_mul, one_mul, hQL, sub_zero, mul_sub, mul_one, hLQ, sub_zero]
  have hexp_core : NormedSpace.exp (logCoreReg X XD ε) = X_core + ε • P_core + Q_rad := by
    rw [hcore_eq]
    exact CFC.exp_log (X_core + ε • P_core + Q_rad) hpos_ε
  have hexp_Q : NormedSpace.exp (Real.log ε • Q_rad) = P_core + ε • Q_rad := by
    have hexp_sum : NormedSpace.exp (Real.log ε • Q_rad) =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (Real.log ε • Q_rad) ^ k := by
      rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
    have hexp_R : Real.exp (Real.log ε) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (Real.log ε) ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝔸 := ℝ) (𝕂 := ℝ)]
      simp [smul_eq_mul]
    have hsum_R : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (Real.log ε) ^ k := by
      simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (Real.log ε))
    have hsum_A : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (Real.log ε • Q_rad) ^ k :=
      NormedSpace.expSeries_summable' _
    have hQp : ∀ k : ℕ, (Real.log ε • Q_rad) ^ (k + 1) = (Real.log ε) ^ (k + 1) • Q_rad := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, ih, smul_mul_smul_comm, hQ2, ← pow_succ]
    rw [hexp_sum, hsum_A.tsum_eq_zero_add]
    have htail : (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (Real.log ε • Q_rad) ^ (k + 1)) =
        (Real.exp (Real.log ε) - 1) • Q_rad := by
      have hR_tail : Real.exp (Real.log ε) - 1 =
          ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (Real.log ε) ^ (k + 1) := by
        rw [hexp_R, hsum_R.tsum_eq_zero_add]
        simp
      have hsum_R_tail : Summable fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ * (Real.log ε) ^ (k + 1) :=
        (summable_nat_add_iff 1).mpr hsum_R
      have hmap : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ * (Real.log ε) ^ (k + 1)) • Q_rad) =
          (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (Real.log ε) ^ (k + 1)) • Q_rad :=
        (((ContinuousLinearMap.id ℝ ℝ).smulRight Q_rad).map_tsum hsum_R_tail).symm
      calc (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (Real.log ε • Q_rad) ^ (k + 1))
          = ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ * (Real.log ε) ^ (k + 1)) • Q_rad := by
              refine tsum_congr fun k => ?_
              rw [hQp k, smul_smul]
        _ = (Real.exp (Real.log ε) - 1) • Q_rad := by rw [hmap, ← hR_tail]
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, htail, Real.exp_log hε,
      sub_smul, one_smul]
    calc (1 : A) + (ε • Q_rad - Q_rad) = (1 - Q_rad) + ε • Q_rad := by abel
      _ = P_core + ε • Q_rad := by rw [← hP_eq]
  have hexp_N : NormedSpace.exp (ε⁻¹ • N_rad) = 1 + ε⁻¹ • N_rad := by
    have hexp_sum : NormedSpace.exp (ε⁻¹ • N_rad) =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (ε⁻¹ • N_rad) ^ k := by
      rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
    have hsum_N : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (ε⁻¹ • N_rad) ^ k :=
      NormedSpace.expSeries_summable' _
    have hN2_smul : (ε⁻¹ • N_rad) ^ 2 = 0 := by
      rw [pow_two, smul_mul_smul_comm, hNr2, smul_zero]
    have htail : ∀ k : ℕ, (ε⁻¹ • N_rad) ^ (k + 2) = 0 := by
      intro k
      rw [pow_add, hN2_smul, mul_zero]
    rw [hexp_sum, ← hsum_N.sum_add_tsum_nat_add 2]
    have hzero : (∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ • (ε⁻¹ • N_rad) ^ (k + 2)) = 0 := by
      simp [htail]
    rw [hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hcomm_QN : Commute (Real.log ε • Q_rad) (ε⁻¹ • N_rad) := by
    change (Real.log ε • Q_rad) * (ε⁻¹ • N_rad) = (ε⁻¹ • N_rad) * (Real.log ε • Q_rad)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Real.log ε) ε⁻¹, hQNr, hNrQ]
  have hexp_rad : NormedSpace.exp (Real.log ε • Q_rad + ε⁻¹ • N_rad) = P_core + ε • Q_rad + N_rad := by
    rw [NormedSpace.exp_add_of_commute hcomm_QN, hexp_Q, hexp_N]
    calc (P_core + ε • Q_rad) * (1 + ε⁻¹ • N_rad)
        = (P_core + ε • Q_rad) + ε⁻¹ • ((P_core + ε • Q_rad) * N_rad) := by
            rw [mul_add, mul_one, mul_smul_comm]
      _ = P_core + ε • Q_rad + (ε⁻¹ • (P_core * N_rad) + (ε⁻¹ * ε) • (Q_rad * N_rad)) := by
            rw [add_mul, smul_add, smul_mul_assoc, smul_smul, add_assoc]
      _ = P_core + ε • Q_rad + N_rad := by
            rw [hPNr, smul_zero, zero_add, inv_mul_cancel₀ hε.ne', one_smul, hQNr]
  have hcomm_core_rad : Commute (logCoreReg X XD ε) (Real.log ε • Q_rad + ε⁻¹ • N_rad) := by
    have h1 : logCoreReg X XD ε * (Real.log ε • Q_rad + ε⁻¹ • N_rad) = 0 := by
      have hLNr : logCoreReg X XD ε * N_rad = 0 := by
        calc logCoreReg X XD ε * N_rad = logCoreReg X XD ε * (Q_rad * N_rad) := by rw [hQNr]
          _ = (logCoreReg X XD ε * Q_rad) * N_rad := by rw [mul_assoc]
          _ = 0 := by rw [hcore_eq, hLQ, zero_mul]
      rw [mul_add, mul_smul_comm, hcore_eq, hLQ, smul_zero, zero_add, mul_smul_comm,
        ← hcore_eq, hLNr, smul_zero]
    have h2 : (Real.log ε • Q_rad + ε⁻¹ • N_rad) * logCoreReg X XD ε = 0 := by
      have hNrL : N_rad * logCoreReg X XD ε = 0 := by
        calc N_rad * logCoreReg X XD ε = (N_rad * Q_rad) * logCoreReg X XD ε := by rw [hNrQ]
          _ = N_rad * (Q_rad * logCoreReg X XD ε) := by rw [mul_assoc]
          _ = 0 := by rw [hcore_eq, hQL, mul_zero]
      rw [add_mul, smul_mul_assoc, hcore_eq, hQL, smul_zero, zero_add, smul_mul_assoc,
        ← hcore_eq, hNrL, smul_zero]
    exact h1.trans h2.symm
  have hexp_full : NormedSpace.exp (logReg X XD ε) = X + ε • (1 : A) := by
    unfold logReg
    have hXcNr : X_core * N_rad = 0 := by
      calc X_core * N_rad = (X_core * P_core) * N_rad := by rw [hXcP]
        _ = X_core * (P_core * N_rad) := by rw [mul_assoc]
        _ = 0 := by rw [hPNr, mul_zero]
    rw [add_assoc, NormedSpace.exp_add_of_commute hcomm_core_rad, hexp_core, hexp_rad]
    calc (X_core + ε • P_core + Q_rad) * (P_core + ε • Q_rad + N_rad)
        = (X_core * P_core + ε • (P_core * P_core) + Q_rad * P_core) +
            ε • (X_core * Q_rad + ε • (P_core * Q_rad) + Q_rad * Q_rad) +
            (X_core * N_rad + ε • (P_core * N_rad) + Q_rad * N_rad) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = (X_core + ε • P_core) + ε • Q_rad + N_rad := by
            rw [hXcP, hP2, hQP, hXcQ, hPQ, hQ2, hXcNr, hPNr, hQNr]
            simp only [smul_zero, add_zero, zero_add]
            rfl
      _ = (X_core + N_rad) + ε • (P_core + Q_rad) := by rw [smul_add]; abel
      _ = X + ε • (1 : A) := by rw [← hsumX, hsumP]
  refine ⟨hcore_eq, ?_, ?_, hexp_rad, hexp_full⟩
  · rw [hcore_eq]; exact hQL
  · rw [hcore_eq]; exact hLQ

end AbstractCStarLogCore

/-- **Exact Radical-Block Logarithm Series Termination & Boundary Pole Asymptotic (`ε → 0⁺`)**:
1. On the unipotent radical perturbation `1 + ε⁻¹ • N_rad`, the Mercator power series of
   `NormedSpace.log (1 + ε⁻¹ • N_rad)` terminates at degree 1 for all `ε ≠ 0`:
   `NormedSpace.log (1 + ε⁻¹ • N_rad) = ε⁻¹ • N_rad`.
2. Regular core convergence: `logCoreReg X XD ε → logCore X XD` as `ε → 0⁺`.
3. Pole isolation: when `Q_rad ≠ 0`, `‖Real.log ε • Q_rad‖ → +∞` as `ε → 0⁺`;
   when `N_rad ≠ 0`, `‖ε⁻¹ • N_rad‖ → +∞` and `‖logReg X XD ε - logCoreReg X XD ε‖ → +∞` as `ε → 0⁺`. -/
theorem log_reg_pole_asymptotic {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [StarModule ℝ A] [PartialOrder A] [StarOrderedRing A]
    [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [ContinuousStar A]
    [NonnegSpectrumClass ℝ A] [CompleteSpace A] [NormOneClass A]
    {X XD : A} (hD : IsDrazinInverse X XD 2)
    (hP_sa : IsSelfAdjoint (drazinCoreProj X XD))
    (hpos : IsStrictlyPositive (drazinCorePart X XD + drazinRadProj X XD)) :
    let Q_rad := drazinRadProj X XD
    let N_rad := drazinRadNilp X XD
    (∀ ε : ℝ, NormedSpace.log (1 + ε⁻¹ • N_rad) = ε⁻¹ • N_rad) ∧
    Tendsto (logCoreReg X XD) (𝓝[>] 0) (nhds (logCore X XD)) ∧
    (Q_rad ≠ 0 → Tendsto (fun ε : ℝ => ‖Real.log ε • Q_rad‖) (𝓝[>] 0) atTop) ∧
    (N_rad ≠ 0 → Tendsto (fun ε : ℝ => ‖ε⁻¹ • N_rad‖) (𝓝[>] 0) atTop) ∧
    (N_rad ≠ 0 → Tendsto (fun ε : ℝ => ‖logReg X XD ε - logCoreReg X XD ε‖) (𝓝[>] 0) atTop) := by
  intro Q_rad N_rad
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hS := index2_drazin_splitting_laws hD
  have hNr2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- 1. Exact Mercator series termination for `NormedSpace.log (1 + ε⁻¹ • N_rad) = ε⁻¹ • N_rad`
  have hlog_unip : ∀ ε : ℝ, NormedSpace.log (1 + ε⁻¹ • N_rad) = ε⁻¹ • N_rad := by
    intro ε
    rw [NormedSpace.log_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [add_sub_cancel_left]
    have hN2_smul : (ε⁻¹ • N_rad) ^ 2 = 0 := by
      rw [pow_two, smul_mul_smul_comm, hNr2, smul_zero]
    have htail : ∀ k : ℕ, (ε⁻¹ • N_rad) ^ (k + 2) = 0 := by
      intro k; rw [pow_add, hN2_smul, mul_zero]
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · rw [htail k, smul_zero]
  -- 2. Regular core convergence `logCoreReg X XD ε → logCore X XD` as `ε → 0⁺`
  have hcore_tendsto : Tendsto (logCoreReg X XD) (𝓝[>] 0) (nhds (logCore X XD)) := by
    have hlin : Tendsto (fun ε : ℝ => drazinCorePart X XD + ε • drazinCoreProj X XD + Q_rad)
        (𝓝[>] 0) (nhds (drazinCorePart X XD + Q_rad)) := by
      have h0 : Tendsto (fun ε : ℝ => drazinCorePart X XD + ε • drazinCoreProj X XD + Q_rad)
          (𝓝 0) (nhds (drazinCorePart X XD + (0 : ℝ) • drazinCoreProj X XD + Q_rad)) :=
        (tendsto_const_nhds.add (tendsto_id.smul_const _)).add tendsto_const_nhds
      simp only [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hev_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        drazinCorePart X XD + ε • drazinCoreProj X XD + Q_rad ∈
          { a : A | IsSelfAdjoint a ∧ IsUnit a } := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos_ε := is_strictly_positive_core_add_smul hD hP_sa hpos hε
      exact ⟨hpos_ε.isSelfAdjoint, hpos_ε.isUnit⟩
    have hcont_log : ContinuousWithinAt CFC.log { a : A | IsSelfAdjoint a ∧ IsUnit a }
        (drazinCorePart X XD + Q_rad) :=
      CFC.continuousOn_log _ ⟨hpos.isSelfAdjoint, hpos.isUnit⟩
    have hcfc_tendsto :
        Tendsto (fun ε : ℝ => CFC.log (drazinCorePart X XD + ε • drazinCoreProj X XD + Q_rad))
          (𝓝[>] 0) (nhds (CFC.log (drazinCorePart X XD + Q_rad))) :=
      hcont_log.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlin, hev_mem⟩)
    exact ((tendsto_const_nhds (x := drazinCoreProj X XD)).mul hcfc_tendsto).mul tendsto_const_nhds
  -- 3. `‖Real.log ε • Q_rad‖ → +∞` as `ε → 0⁺`
  have hQ_tendsto : Q_rad ≠ 0 → Tendsto (fun ε : ℝ => ‖Real.log ε • Q_rad‖) (𝓝[>] 0) atTop := by
    intro hQne
    have hQnorm : 0 < ‖Q_rad‖ := norm_pos_iff.mpr hQne
    have hlog_neg : Tendsto (fun ε : ℝ => |Real.log ε|) (𝓝[>] 0) atTop :=
      (tendsto_abs_atBot_atTop).comp Real.tendsto_log_nhdsGT_zero
    have hmul : Tendsto (fun ε : ℝ => |Real.log ε| * ‖Q_rad‖) (𝓝[>] 0) atTop :=
      hlog_neg.atTop_mul_const hQnorm
    simpa only [norm_smul, Real.norm_eq_abs] using hmul
  -- 4. `‖ε⁻¹ • N_rad‖ → +∞` as `ε → 0⁺`
  have hN_tendsto : N_rad ≠ 0 → Tendsto (fun ε : ℝ => ‖ε⁻¹ • N_rad‖) (𝓝[>] 0) atTop := by
    intro hNne
    have hNnorm : 0 < ‖N_rad‖ := norm_pos_iff.mpr hNne
    have hinv_top : Tendsto (fun ε : ℝ => |ε⁻¹|) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : (0 : ℝ) < ε := hε
      rw [abs_of_pos (inv_pos.mpr hε_pos)]
    simpa only [norm_smul, Real.norm_eq_abs] using hinv_top.atTop_mul_const hNnorm
  -- 5. Full pole dominance `‖logReg X XD ε - logCoreReg X XD ε‖ → +∞`
  have hdiff_tendsto : N_rad ≠ 0 →
      Tendsto (fun ε : ℝ => ‖logReg X XD ε - logCoreReg X XD ε‖) (𝓝[>] 0) atTop := by
    intro hNne
    have hNnorm : 0 < ‖N_rad‖ := norm_pos_iff.mpr hNne
    have hdiff_eq : ∀ ε : ℝ,
        logReg X XD ε - logCoreReg X XD ε = Real.log ε • Q_rad + ε⁻¹ • N_rad := by
      intro ε; unfold logReg; abel
    simp_rw [hdiff_eq]
    have hmul_log : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (nhds (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hmul_abs : Tendsto (fun ε : ℝ => ε * |Real.log ε| * ‖Q_rad‖) (𝓝[>] 0) (nhds 0) := by
      have h1 : Tendsto (fun ε : ℝ => |ε * Real.log ε| * ‖Q_rad‖) (𝓝[>] 0) (nhds (|0| * ‖Q_rad‖)) :=
        (hmul_log.abs).mul_const ‖Q_rad‖
      rw [abs_zero, zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : (0 : ℝ) < ε := hε
      rw [abs_mul, abs_of_pos hε_pos]
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * |Real.log ε| * ‖Q_rad‖ ≤ ‖N_rad‖ / 2 :=
      hmul_abs (Iic_mem_nhds (by linarith [hNnorm]))
    have hlb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (‖N_rad‖ / 2) * ε⁻¹ ≤ ‖Real.log ε • Q_rad + ε⁻¹ • N_rad‖ := by
      filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hle
      have hε_pos : (0 : ℝ) < ε := hε
      have h1 : |Real.log ε| * ‖Q_rad‖ ≤ (‖N_rad‖ / 2) * ε⁻¹ := by
        calc |Real.log ε| * ‖Q_rad‖
            = (ε * |Real.log ε| * ‖Q_rad‖) * ε⁻¹ := by field_simp [hε_pos.ne']
          _ ≤ (‖N_rad‖ / 2) * ε⁻¹ := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hε_pos).le
      have hrev : ‖ε⁻¹ • N_rad‖ - ‖Real.log ε • Q_rad‖ ≤ ‖Real.log ε • Q_rad + ε⁻¹ • N_rad‖ := by
        have htri := norm_add_le (Real.log ε • Q_rad + ε⁻¹ • N_rad) (-(Real.log ε • Q_rad))
        have heq : (Real.log ε • Q_rad + ε⁻¹ • N_rad) + -(Real.log ε • Q_rad) = ε⁻¹ • N_rad := by abel
        rw [heq, norm_neg] at htri
        linarith
      have hnorm_N : ‖ε⁻¹ • N_rad‖ = ‖N_rad‖ * ε⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos), mul_comm]
      have hnorm_Q : ‖Real.log ε • Q_rad‖ = |Real.log ε| * ‖Q_rad‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      linarith
    have hhalf_tendsto : Tendsto (fun ε : ℝ => (‖N_rad‖ / 2) * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    exact tendsto_atTop_mono' (𝓝[>] 0) hlb hhalf_tendsto
  exact ⟨hlog_unip, hcore_tendsto, hQ_tendsto, hN_tendsto, hdiff_tendsto⟩

section BlockDeterminantBoundary

/-- Trace of any square-zero matrix over `ℝ` is zero, and `det (N + ε • 1) = ε ^ m` for `ε ≠ 0`. -/
theorem det_nilpotent_sq_zero_add_smul {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ)
    (hN2 : N * N = 0) {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.trace N = 0 ∧ Matrix.det (N + ε • (1 : Matrix (Fin m) (Fin m) ℝ)) = ε ^ m := by
  have hnil : IsNilpotent N := ⟨2, by rw [pow_two, hN2]⟩
  have htr : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  let A : Matrix (Fin m) (Fin m) ℝ := ε⁻¹ • N
  have hA2 : A * A = 0 := by
    dsimp [A]
    rw [smul_mul_smul_comm, hN2, smul_zero]
  have htrA : Matrix.trace A = 0 := by
    dsimp [A]
    rw [Matrix.trace_smul, smul_eq_mul, htr, mul_zero]
  have hexpA : NormedSpace.exp A = 1 + A := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℝ) := .restrictScalars ℚ ℝ _
    have hsum : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k := by
      rw [NormedSpace.exp_eq_tsum (𝔸 := Matrix (Fin m) (Fin m) ℝ) (𝕂 := ℝ)]
    have hS : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k :=
      NormedSpace.expSeries_summable' A
    have htail : ∀ k : ℕ, A ^ (k + 2) = 0 := by
      intro k; rw [pow_add, pow_two, hA2, mul_zero]
    rw [hsum, ← hS.sum_add_tsum_nat_add 2]
    have hz : (∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ • A ^ (k + 2)) = 0 := by simp [htail]
    rw [hz, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hdet1A : Matrix.det (1 + A) = 1 := by
    calc Matrix.det (1 + A) = Matrix.det (NormedSpace.exp A) := by rw [hexpA]
      _ = NormedSpace.exp (Matrix.trace A) :=
          InfoGeometry.Cocycle.MatrixDetExpTrace.det_exp_eq_exp_trace_real A
      _ = Real.exp (Matrix.trace A) :=
          congrArg (fun f : ℝ → ℝ => f (Matrix.trace A)) Real.exp_eq_exp_ℝ.symm
      _ = Real.exp 0 := by rw [htrA]
      _ = 1 := Real.exp_zero
  have hsplit : N + ε • (1 : Matrix (Fin m) (Fin m) ℝ) = ε • (1 + A) := by
    dsimp [A]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul, add_comm]
  have hdet : Matrix.det (N + ε • (1 : Matrix (Fin m) (Fin m) ℝ)) = ε ^ m := by
    rw [hsplit, Matrix.det_smul, Fintype.card_fin, hdet1A, mul_one]
  exact ⟨htr, hdet⟩

/-- **Block Determinant Boundary Pole Theorem (`det X → 0`, `-log det → +∞`)**:
For any core matrix `C : Matrix (Fin k) (Fin k) ℝ` and square-zero radical block
`N : Matrix (Fin m) (Fin m) ℝ` (`N * N = 0`, `1 ≤ m`):
1. `det (fromBlocks C 0 0 N + ε • 1) = det (C + ε • 1) * ε ^ m` for all `ε ≠ 0`;
2. `det (fromBlocks C 0 0 N + ε • 1) → 0` as `ε → 0⁺`;
3. When `C.PosDef`, for all `ε > 0`, `(C + ε • 1).PosDef`,
   `-Real.log (det (fromBlocks C 0 0 N + ε • 1)) = -Real.log (det (C + ε • 1)) - (m : ℝ) * Real.log ε`,
   and `-Real.log (det (fromBlocks C 0 0 N + ε • 1)) → +∞` as `ε → 0⁺`. -/
theorem block_determinant_boundary_pole {k m : ℕ} (hm : 1 ≤ m)
    (C : Matrix (Fin k) (Fin k) ℝ) (N : Matrix (Fin m) (Fin m) ℝ) (hN2 : N * N = 0) :
    (∀ ε : ℝ, ε ≠ 0 →
      Matrix.det (Matrix.fromBlocks C 0 0 N + ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)) =
        Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) * ε ^ m) ∧
    Tendsto (fun ε : ℝ =>
        Matrix.det (Matrix.fromBlocks C 0 0 N + ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)))
      (𝓝[>] 0) (nhds 0) ∧
    (C.PosDef →
      (∀ ε : ℝ, 0 < ε →
        -Real.log (Matrix.det (Matrix.fromBlocks C 0 0 N +
            ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ))) =
          -Real.log (Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ))) -
            (m : ℝ) * Real.log ε) ∧
      Tendsto (fun ε : ℝ =>
          -Real.log (Matrix.det (Matrix.fromBlocks C 0 0 N +
            ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ))))
        (𝓝[>] 0) atTop) := by
  have h1_block :
      (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) =
        Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) :=
    Matrix.fromBlocks_one.symm
  have hdet_eq : ∀ ε : ℝ, ε ≠ 0 →
      Matrix.det (Matrix.fromBlocks C 0 0 N + ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)) =
        Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) * ε ^ m := by
    intro ε hε
    rw [h1_block, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [smul_zero, add_zero]
    rw [Matrix.det_fromBlocks_zero₂₁, (det_nilpotent_sq_zero_add_smul N hN2 hε).2]
  have hcont_C : Continuous (fun ε : ℝ => Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ))) :=
    Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have hpow_tendsto : Tendsto (fun ε : ℝ => ε ^ m) (𝓝[>] 0) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε ^ m) (𝓝 0) (nhds ((0 : ℝ) ^ m)) :=
      (continuous_pow m).continuousAt.tendsto
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hm)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hdet_tendsto : Tendsto (fun ε : ℝ =>
      Matrix.det (Matrix.fromBlocks C 0 0 N + ε • (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)))
      (𝓝[>] 0) (nhds 0) := by
    have hprod : Tendsto (fun ε : ℝ =>
        Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) * ε ^ m)
        (𝓝[>] 0) (nhds (Matrix.det C * 0)) := by
      have hC0 : Tendsto (fun ε : ℝ => Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)))
          (𝓝[>] 0) (nhds (Matrix.det (C + (0 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)))) :=
        hcont_C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simp only [zero_smul, add_zero] at hC0
      exact hC0.mul hpow_tendsto
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hdet_eq ε hε.ne').symm
  refine ⟨hdet_eq, hdet_tendsto, fun hC => ⟨?_, ?_⟩⟩
  · intro ε hε
    have hCε_posdef : (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
      hC.add_posSemidef (Matrix.PosSemidef.one.smul hε.le)
    have hdetC_pos : 0 < Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
      hCε_posdef.det_pos
    rw [hdet_eq ε hε.ne', Real.log_mul hdetC_pos.ne' (pow_ne_zero m hε.ne'), Real.log_pow]
    ring
  · have hC_pos : 0 < Matrix.det C := hC.det_pos
    have hneg_logC : Tendsto
        (fun ε : ℝ => -Real.log (Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ))))
        (𝓝[>] 0) (nhds (-Real.log (Matrix.det C))) := by
      have h0 : Tendsto
          (fun ε : ℝ => -Real.log (Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ))))
          (𝓝 0) (nhds (-Real.log (Matrix.det (C + (0 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))))) := by
        refine (Real.continuousAt_log ?_).neg.tendsto.comp hcont_C.continuousAt.tendsto
        simpa using hC_pos.ne'
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpole : Tendsto (fun ε : ℝ => -((m : ℝ) * Real.log ε)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun ε : ℝ => (m : ℝ) * (-Real.log ε)) (𝓝[>] 0) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop hm_pos
      simpa [mul_neg] using h1
    have hsum : Tendsto (fun ε : ℝ =>
        -Real.log (Matrix.det (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ))) - (m : ℝ) * Real.log ε)
        (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using Filter.Tendsto.add_atTop hneg_logC hpole
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hCε_posdef : (C + ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
      hC.add_posSemidef (Matrix.PosSemidef.one.smul hε.le)
    rw [hdet_eq ε hε.ne', Real.log_mul hCε_posdef.det_pos.ne' (pow_ne_zero m hε.ne'), Real.log_pow]
    ring

end BlockDeterminantBoundary

section Mat4ConcreteWitness

private lemma mat4_core_proj_eq :
    drazinCoreProj mat4WitnessM mat4WitnessMD = mat4WitnessMD ∧
    drazinCorePart mat4WitnessM mat4WitnessMD = drazinCoreProj mat4WitnessM mat4WitnessMD ∧
    IsSelfAdjoint (drazinCoreProj mat4WitnessM mat4WitnessMD) := by
  have hP_eq : drazinCoreProj mat4WitnessM mat4WitnessMD = mat4WitnessMD := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [drazinCoreProj, IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD]
  have hXc_eq : drazinCorePart mat4WitnessM mat4WitnessMD =
      drazinCoreProj mat4WitnessM mat4WitnessMD := by
    rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [drazinCorePart, IsDrazinInverse.fittingRegularPart, IsDrazinInverse.projection,
        mat4WitnessM, mat4WitnessMD]
  have hP_sa : IsSelfAdjoint (drazinCoreProj mat4WitnessM mat4WitnessMD) := by
    rw [hP_eq]
    change star mat4WitnessMD = mat4WitnessMD
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, mat4WitnessMD]
  exact ⟨hP_eq, hXc_eq, hP_sa⟩

private lemma mat4_det_add_smul (ε : ℝ) :
    Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = (1 + ε) ^ 2 * ε ^ 2 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hN2_2 : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hreindex :
      Matrix.reindex e.symm e.symm (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        Matrix.fromBlocks C 0 0 N + ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e, C, N, mat4WitnessM, finSumFinEquiv, Matrix.fromBlocks]
  have hdet_reidx :
      Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        Matrix.det (Matrix.fromBlocks C 0 0 N +
          ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) := by
    rw [← hreindex, Matrix.det_reindex_self]
  rw [hdet_reidx]
  have h1_blk :
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.fromBlocks_one.symm
  rw [h1_blk, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp only [smul_zero, add_zero]
  rw [Matrix.det_fromBlocks_zero₂₁]
  have hdetC : Matrix.det (C + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 + ε) ^ 2 := by
    have hC_eq : C + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [C]; rw [add_smul, one_smul]
    rw [hC_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdetN : Matrix.det (N + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = ε ^ 2 := by
    by_cases hε : ε = 0
    · subst hε; simp [N, Matrix.det_fin_two]
    · exact (det_nilpotent_sq_zero_add_smul N hN2_2 hε).2
  rw [hdetC, hdetN]

private lemma mat4_exp_log_core_smul {ε : ℝ} (hε : 0 < ε) :
    let P_core := drazinCoreProj mat4WitnessM mat4WitnessMD
    let Q_rad := drazinRadProj mat4WitnessM mat4WitnessMD
    let X_core := drazinCorePart mat4WitnessM mat4WitnessMD
    NormedSpace.exp (Real.log (1 + ε) • P_core) = X_core + ε • P_core + Q_rad := by
  intro P_core Q_rad X_core
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℝ) := .restrictScalars ℚ ℝ _
  have hS := index2_drazin_splitting_laws mat4_witness_is_drazin
  have hP2 := hS.1
  have hsumP := hS.2.2.2.2.1
  have hXc_eq : X_core = P_core := mat4_core_proj_eq.2.1
  have hsum : NormedSpace.exp (Real.log (1 + ε) • P_core) =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (Real.log (1 + ε) • P_core) ^ k := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := Matrix (Fin 4) (Fin 4) ℝ) (𝕂 := ℝ)]
  have hexp_R : Real.exp (Real.log (1 + ε)) =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (Real.log (1 + ε)) ^ k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝔸 := ℝ) (𝕂 := ℝ)]
    simp [smul_eq_mul]
  have hsum_R : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (Real.log (1 + ε)) ^ k := by
    simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (Real.log (1 + ε)))
  have hsum_A : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (Real.log (1 + ε) • P_core) ^ k :=
    NormedSpace.expSeries_summable' _
  have hPp : ∀ k : ℕ, (Real.log (1 + ε) • P_core) ^ (k + 1) =
      (Real.log (1 + ε)) ^ (k + 1) • P_core := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, hP2, ← pow_succ]
  rw [hsum, hsum_A.tsum_eq_zero_add]
  have htail : (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (Real.log (1 + ε) • P_core) ^ (k + 1)) =
      (Real.exp (Real.log (1 + ε)) - 1) • P_core := by
    have hR_tail : Real.exp (Real.log (1 + ε)) - 1 =
        ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (Real.log (1 + ε)) ^ (k + 1) := by
      rw [hexp_R, hsum_R.tsum_eq_zero_add]; simp
    have hsum_R_tail : Summable fun k : ℕ =>
        ((k + 1).factorial : ℝ)⁻¹ * (Real.log (1 + ε)) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hsum_R
    have hmap : (∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ * (Real.log (1 + ε)) ^ (k + 1)) • P_core) =
        (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * (Real.log (1 + ε)) ^ (k + 1)) • P_core :=
      (((ContinuousLinearMap.id ℝ ℝ).smulRight P_core).map_tsum hsum_R_tail).symm
    calc (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (Real.log (1 + ε) • P_core) ^ (k + 1))
        = ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ * (Real.log (1 + ε)) ^ (k + 1)) • P_core := by
            refine tsum_congr fun k => ?_; rw [hPp k, smul_smul]
      _ = (Real.exp (Real.log (1 + ε)) - 1) • P_core := by rw [hmap, ← hR_tail]
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, htail,
    Real.exp_log (by linarith [hε]), show (1 + ε - 1 : ℝ) = ε by ring]
  calc (1 : Matrix (Fin 4) (Fin 4) ℝ) + ε • P_core
      = (P_core + Q_rad) + ε • P_core := by rw [hsumP]
    _ = X_core + ε • P_core + Q_rad := by rw [hXc_eq]; abel

/-- Explicit `4 × 4` boundary witness building on `mat4WitnessM`, `mat4WitnessMD`, and
`mat4_witness_is_drazin` (`DrazinCoreCartanBridge`):
1. `P_core`, `Q_rad`, `X_core`, `N_rad` (`N_rad^2 = 0`);
2. `X_core + Q_rad = 1`, `logCore mat4WitnessM mat4WitnessMD = 0`;
3. Exact Laurent resolvent `(mat4WitnessM + s • 1)⁻¹ = (1 + s)⁻¹ • P_core + s⁻¹ • Q_rad - (s^2)⁻¹ • N_rad`;
4. Exact regularized logarithm `exp (logReg mat4WitnessM mat4WitnessMD ε) = mat4WitnessM + ε • 1`
   with `logReg = Real.log (1 + ε) • P_core + Real.log ε • Q_rad + ε⁻¹ • N_rad`;
5. Determinant pole `det (mat4WitnessM + ε • 1) = (1 + ε)^2 * ε^2 → 0` and `-log det → +∞` as `ε → 0⁺`. -/
theorem mat4_witness_boundary_drazin_log_pole :
    let P_core := drazinCoreProj mat4WitnessM mat4WitnessMD
    let Q_rad := drazinRadProj mat4WitnessM mat4WitnessMD
    let X_core := drazinCorePart mat4WitnessM mat4WitnessMD
    let N_rad := drazinRadNilp mat4WitnessM mat4WitnessMD
    N_rad * N_rad = 0 ∧
    X_core + Q_rad = 1 ∧
    logCore mat4WitnessM mat4WitnessMD = 0 ∧
    (∀ s : ℝ, s ≠ 0 → s ≠ -1 →
      Ring.inverse (mat4WitnessM + s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        (1 + s)⁻¹ • P_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad) ∧
    (∀ ε : ℝ, 0 < ε →
      logReg mat4WitnessM mat4WitnessMD ε =
        Real.log (1 + ε) • P_core + Real.log ε • Q_rad + ε⁻¹ • N_rad ∧
      NormedSpace.exp (logReg mat4WitnessM mat4WitnessMD ε) =
        mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = (1 + ε) ^ 2 * ε ^ 2) ∧
    Tendsto (fun ε : ℝ => Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
      (𝓝[>] 0) (nhds 0) ∧
    Tendsto (fun ε : ℝ => -Real.log (Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ))))
      (𝓝[>] 0) atTop := by
  intro P_core Q_rad X_core N_rad
  have hD := mat4_witness_is_drazin
  have hS := index2_drazin_splitting_laws hD
  have hN2 : N_rad * N_rad = 0 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXc_eq : X_core = P_core := mat4_core_proj_eq.2.1
  have hP_sa : IsSelfAdjoint P_core := mat4_core_proj_eq.2.2
  have hXcQ_one : X_core + Q_rad = 1 := by
    rw [hXc_eq]
    exact hS.2.2.2.2.1
  have hlogCore : logCore mat4WitnessM mat4WitnessMD = 0 := by
    dsimp [logCore]
    change P_core * CFC.log (X_core + Q_rad) * P_core = 0
    rw [hXcQ_one, CFC.log_one, mul_zero, zero_mul]
  have hpos : IsStrictlyPositive (X_core + Q_rad) := by
    rw [hXcQ_one]; exact isStrictlyPositive_one
  have hlaurent : ∀ s : ℝ, s ≠ 0 → s ≠ -1 →
      Ring.inverse (mat4WitnessM + s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        (1 + s)⁻¹ • P_core + s⁻¹ • Q_rad - (s ^ 2)⁻¹ • N_rad := by
    intro s hs hs1
    have h1s : 1 + s ≠ 0 := fun h => hs1 (by linarith)
    let R_core : Matrix (Fin 4) (Fin 4) ℝ := (1 + s)⁻¹ • P_core
    have hPL : P_core * R_core = R_core := by
      dsimp [R_core]; rw [mul_smul_comm, hS.1]
    have hPR : R_core * P_core = R_core := by
      dsimp [R_core]; rw [smul_mul_assoc, hS.1]
    have hinvR : (X_core + s • P_core) * R_core = P_core := by
      dsimp [R_core]
      rw [hXc_eq]
      calc (P_core + s • P_core) * ((1 + s)⁻¹ • P_core)
          = ((1 + s) • P_core) * ((1 + s)⁻¹ • P_core) := by rw [add_smul, one_smul]
        _ = ((1 + s) * (1 + s)⁻¹) • (P_core * P_core) := by rw [smul_mul_smul_comm]
        _ = P_core := by rw [mul_inv_cancel₀ h1s, one_smul, hS.1]
    have hinvL : R_core * (X_core + s • P_core) = P_core := by
      dsimp [R_core]
      rw [hXc_eq]
      calc ((1 + s)⁻¹ • P_core) * (P_core + s • P_core)
          = ((1 + s)⁻¹ • P_core) * ((1 + s) • P_core) := by rw [add_smul, one_smul]
        _ = ((1 + s)⁻¹ * (1 + s)) • (P_core * P_core) := by rw [smul_mul_smul_comm]
        _ = P_core := by rw [inv_mul_cancel₀ h1s, one_smul, hS.1]
    exact (drazin_index2_resolvent_pole_isolation hD hs hPL hPR hinvR hinvL).1
  have hlogReg_ε : ∀ ε : ℝ, 0 < ε →
      logReg mat4WitnessM mat4WitnessMD ε =
        Real.log (1 + ε) • P_core + Real.log ε • Q_rad + ε⁻¹ • N_rad ∧
      NormedSpace.exp (logReg mat4WitnessM mat4WitnessMD ε) =
        mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = (1 + ε) ^ 2 * ε ^ 2 := by
    intro ε hε
    have hexp_all := log_reg_exp_eq_add_smul hD hP_sa hpos hε
    have hsa_logP : IsSelfAdjoint (Real.log (1 + ε) • P_core) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, hP_sa.star_eq]
    have hlogCore_ε : logCoreReg mat4WitnessM mat4WitnessMD ε = Real.log (1 + ε) • P_core := by
      rw [hexp_all.1, ← mat4_exp_log_core_smul hε, CFC.log_exp _ hsa_logP]
    refine ⟨?_, hexp_all.2.2.2.2, mat4_det_add_smul ε⟩
    unfold logReg
    rw [hlogCore_ε]
  have hdet_tendsto :
      Tendsto (fun ε : ℝ => Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
        (𝓝[>] 0) (nhds 0) := by
    simp_rw [mat4_det_add_smul]
    have h0 : Tendsto (fun ε : ℝ => (1 + ε) ^ 2 * ε ^ 2) (𝓝 0) (nhds ((1 + 0) ^ 2 * 0 ^ 2)) :=
      ((continuous_const.add continuous_id).pow 2).mul (continuous_pow 2) |>.continuousAt.tendsto
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hneg_log_tendsto :
      Tendsto (fun ε : ℝ => -Real.log (Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ))))
        (𝓝[>] 0) atTop := by
    simp_rw [mat4_det_add_smul]
    have h1 : Tendsto (fun ε : ℝ => -2 * Real.log (1 + ε)) (𝓝[>] 0) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => -2 * Real.log (1 + ε)) (𝓝 0) (nhds (-2 * Real.log (1 + 0))) := by
        have hcont : ContinuousAt (fun ε : ℝ => -2 * Real.log (1 + ε)) 0 :=
          ((Real.continuousAt_log (by norm_num)).comp
            (continuousAt_const.add continuousAt_id)).const_mul (-2)
        exact hcont.tendsto
      rw [add_zero, Real.log_one, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => -(2 : ℝ) * Real.log ε) (𝓝[>] 0) atTop := by
      have hp : Tendsto (fun ε : ℝ => (2 : ℝ) * (-Real.log ε)) (𝓝[>] 0) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop (by norm_num)
      simpa [neg_mul] using hp
    have hsum : Tendsto (fun ε : ℝ => -2 * Real.log (1 + ε) + -(2 : ℝ) * Real.log ε)
        (𝓝[>] 0) atTop := Filter.Tendsto.add_atTop h1 h2
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : (0 : ℝ) < ε := hε
    rw [Real.log_mul (pow_ne_zero 2 (by linarith)) (pow_ne_zero 2 hε_pos.ne'),
      Real.log_pow, Real.log_pow]
    ring
  exact ⟨hN2, hXcQ_one, hlogCore, hlaurent, hlogReg_ε, hdet_tendsto, hneg_log_tendsto⟩

end Mat4ConcreteWitness

end RegularCoreLogAndPole

-- ============================================================================
-- Section 4: Trap T16 Non-Commutativity Witnesses for Matrix Carriers
-- ============================================================================

section NoncommutativityWitnesses

/-- Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  matrix4_real_noncommutative

/-- Trap T16 non-commutativity witness for general `Matrix (Fin m) (Fin m) ℝ` (`2 ≤ m`). -/
theorem mat_m_real_noncomm_witness {m : ℕ} (hm : 2 ≤ m) :
    ∃ A B : Matrix (Fin m) (Fin m) ℝ, A * B ≠ B * A :=
  matrix_n_real_noncommutative hm

/-- Trap T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`. -/
theorem mat_block22_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0, Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

end InfoGeometry.PureMath.ParabolicBoundaryDrazinLog

end noncomputable section
