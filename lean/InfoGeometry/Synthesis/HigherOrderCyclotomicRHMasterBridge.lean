/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.HigherOrderCyclotomics
import InfoGeometry.Synthesis.CyclotomicDrazinLeeYangUnification
import InfoGeometry.Nuclear.ConfocalDrazinJumpBridge
import InfoGeometry.Physics.PrimeLeeYangRHAndLogCFT
import InfoGeometry.Physics.PrimeLeeYangRHAndAsanoBridge

/-!
# Higher-Order Cyclotomics, Drazin Jump, Bost–Connes, and RH / LogCFT Master Bridge

Connects the five verified pillars into one kernel-checked cross-domain bridge:
1. **Bost–Connes cyclotomic phases** (`e^{2πir}`) across all three Cayley–RH charts
   (`circleToStrip`, `cayleyToHalfPlane`, and `cayleyToLine`).
2. **Finite Hadamard-product Lee–Yang unit-circle pinning** from `RiemannHypothesis`.
3. **Single canonical index-2 Jordan block** uniting Lehmer coalescence, LogCFT KMS flow,
   the index-2 Drazin radical where `Φ₁₂ = 1`, and the Nix–Swiatecki nuclear scission jump.
4. **General $n$-potent Drazin uniqueness** uniting `HigherOrderCyclotomics.nPotent_peirce_split`
   with `EllipsoidKleinDrazinJump.IsDrazinAt.unique`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.HigherOrderCyclotomicRHMasterBridge

open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.Algebra.CyclotomicTripotent
open InfoGeometry.PureMath.FourthAndFifthRootDrazin
open InfoGeometry.PureMath.HigherOrderCyclotomics
open InfoGeometry.Synthesis.CyclotomicDrazinLeeYangUnification
open InfoGeometry.Nuclear.EllipsoidKleinDrazinJump
open InfoGeometry.Nuclear.ConfocalDrazinJumpBridge

/-! ## 1. Bost–Connes Cyclotomic Phases Across All Cayley–RH Charts -/

section BostConnesAllCayleyCharts

theorem bostConnes_phase_circleToStrip_criticalLine (r : ℚ)
    (hneg : cyclotomicPhase r ≠ -1) :
    (PrimeLeeYangRHAndLogCFT.circleToStrip (cyclotomicPhase r)).re = 1 / 2 :=
  (PrimeLeeYangRHAndLogCFT.circleToStrip_trichotomy hneg).1.mp
    (cyclotomic_phase_unitary r)

theorem bostConnes_phase_cayleyToHalfPlane_criticalLine (r : ℚ)
    (hneg : cyclotomicPhase r + 1 ≠ 0) :
    (PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane (cyclotomicPhase r)).re = 1 / 2 ∧
      PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane (cyclotomicPhase r) =
        PrimeLeeYangAsanoLogCFT.cayleyToLine (cyclotomicPhase r) := by
  refine ⟨(PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane_norm_eq_iff hneg).mp
            (cyclotomic_phase_unitary r), rfl⟩

end BostConnesAllCayleyCharts

/-! ## 2. Finite Hadamard-Product Lee–Yang Unit-Circle Pinning from `RiemannHypothesis` -/

section HadamardFiniteProductLeeYang

theorem hadamard_finset_product_zeros_on_circle (hRH : RiemannHypothesis)
    (S : Finset ℂ)
    (hS : ∀ s₀ ∈ S, riemannZeta s₀ = 0 ∧
      (¬∃ n : ℕ, s₀ = -2 * ((n : ℂ) + 1)) ∧ s₀ ≠ 1)
    {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hprod : ∏ s₀ ∈ S,
      (PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane z - s₀) *
      (PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane z - star s₀) = 0) :
    ‖z‖ = 1 := by
  obtain ⟨s₀, hs₀, hfac⟩ := Finset.prod_eq_zero_iff.mp hprod
  obtain ⟨hzeta, hnotriv, hne1⟩ := hS s₀ hs₀
  exact PrimeLeeYangRHAndAsanoBridge.hadamard_factor_cayley_zeros_on_circle
    hRH hzeta hnotriv hne1 hz1 hfac

end HadamardFiniteProductLeeYang

/-! ## 3. Unified Index-2 Jordan Cell Across Lehmer, LogCFT, Drazin, `Φ₁₂`, and Scission -/

section UnifiedJordanDrazinScission

theorem lehmer_logCFT_drazin_scission_jordan_identity :
    PrimeLeeYangRHAndLogCFT.logJordanN = PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2 ∧
      PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2 =
        PrimeLeeYangAsanoLogCFT.logJordanNilpotent ∧
      PrimeLeeYangAsanoLogCFT.logJordanNilpotent =
        InfoGeometry.Nuclear.EllipsoidKleinDrazinJump.jordanNilpotent2 ℂ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [PrimeLeeYangRHAndLogCFT.logJordanN,
            PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2,
            PrimeLeeYangAsanoLogCFT.logJordanNilpotent,
            InfoGeometry.Nuclear.EllipsoidKleinDrazinJump.jordanNilpotent2])

theorem lehmer_logJordanN_exactDrazinIndex_two_and_phi12 (r : ℝ) :
    HasExactDrazinIndex PrimeLeeYangRHAndLogCFT.logJordanN 2 ∧
      IsDrazinFourthRoot PrimeLeeYangRHAndLogCFT.logJordanN 2 ∧
      phi12_op (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r *
        PrimeLeeYangRHAndLogCFT.logJordanN) = 1 := by
  have heq : PrimeLeeYangRHAndLogCFT.logJordanN =
      PrimeLeeYangAsanoLogCFT.logJordanNilpotent :=
    lehmer_logCFT_drazin_scission_jordan_identity.1.trans
      lehmer_logCFT_drazin_scission_jordan_identity.2.1
  have heqE : PrimeLeeYangRHAndLogCFT.logJordanN =
      InfoGeometry.Nuclear.EllipsoidKleinDrazinJump.jordanNilpotent2 ℂ :=
    heq.trans lehmer_logCFT_drazin_scission_jordan_identity.2.2
  have hdet : PrimeLeeYangRHAndLogCFT.logJordanN.det = 0 := by
    rw [heqE, InfoGeometry.Nuclear.EllipsoidKleinDrazinJump.jordanNilpotent2,
      Matrix.det_fin_two]
    simp
  have htr : PrimeLeeYangRHAndLogCFT.logJordanN.trace = 0 := by
    rw [heqE, InfoGeometry.Nuclear.EllipsoidKleinDrazinJump.jordanNilpotent2,
      Matrix.trace_fin_two]
    simp
  have hne : PrimeLeeYangRHAndLogCFT.logJordanN ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h0
    simp [PrimeLeeYangRHAndLogCFT.logJordanN] at h01
  refine ⟨hasExactDrazinIndex_two_of_splitScissionCone hdet htr hne, ?_, ?_⟩
  · simpa [heq] using logJordanNilpotent_isDrazinFourthRoot_two
  · simpa [heq] using logJordanNilpotent_phi12_trivial r

section MasterFlowAndScission

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem lehmer_unipotent_flow_and_scission_jump_master
    (r : ℝ) (t₀ : ℝ) (τ : ℂ) :
    let s₀ : ℂ := 1 / 2 + Complex.I * t₀
    NormedSpace.exp (τ • PrimeLeeYangRHAndLogCFT.lehmerTransfer t₀ t₀) =
        Complex.exp (τ * s₀) • (1 + τ • PrimeLeeYangRHAndLogCFT.logJordanN) ∧
      HasExactDrazinIndex PrimeLeeYangRHAndLogCFT.logJordanN 2 ∧
      phi12_op (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r *
        PrimeLeeYangRHAndLogCFT.logJordanN) = 1 ∧
      HasExactDrazinIndex
        (splitScissionSolder 1
          (neckWhiteningMatrix
            InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker.sampleNixSwiateckiSeam)
          (neckPerm ![Real.sqrt 5, 0, 1])) 1 ∧
      HasExactDrazinIndex
        (splitScissionSolder 0
          (neckWhiteningMatrix
            InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker.sampleNixSwiateckiSeam)
          (neckPerm ![1, 0, 1])) 2 := by
  have hD := lehmer_logJordanN_exactDrazinIndex_two_and_phi12 r
  have hS := sampleNixSwiateckiSeam_open_vs_pinched_jump
  exact ⟨PrimeLeeYangRHAndLogCFT.lehmerCoalescence_unipotent_flow t₀ τ,
         hD.1, hD.2.2, hS.1, hS.2⟩

end MasterFlowAndScission

end UnifiedJordanDrazinScission

/-! ## 4. General $n$-Potent Drazin Uniqueness Bridge -/

section NPotentDrazinUniquenessBridge

theorem nPotent_isDrazinAt_one {A : Type*} [Ring A] {n : ℕ} (hn : 2 ≤ n)
    {x : A} (hx : x ^ n = x) :
    IsDrazinAt x (x ^ (2 * n - 3)) 1 := by
  have h := (nPotent_peirce_split hn hx).2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem nPotent_drazin_unique {A : Type*} [Ring A] {n : ℕ} (hn : 2 ≤ n)
    {x Xd : A} {k : ℕ} (hx : x ^ n = x) (hd : IsDrazinAt x Xd k) :
    Xd = x ^ (2 * n - 3) :=
  hd.unique (nPotent_isDrazinAt_one hn hx)

end NPotentDrazinUniquenessBridge

end InfoGeometry.Synthesis.HigherOrderCyclotomicRHMasterBridge
