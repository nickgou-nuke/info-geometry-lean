/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.CyclotomicOperatorProjectors
import InfoGeometry.Algebra.CyclotomicTripotentPeirceLiftingCapstone
import InfoGeometry.Algebra.BostConnesGalois
import InfoGeometry.PureMath.FourthAndFifthRootDrazin
import InfoGeometry.Physics.PrimeLeeYangAsanoLogCFT

/-!
# Unified Cyclotomic, Drazin, Bost–Connes, and Lee–Yang / LogCFT Synthesis

Connects five verified owner modules without duplicate definitions or proxy records:
1. `CyclotomicOperatorProjectors` ($n$-potent projectors `x ^ (n - 1)` and `1 - x ^ (n - 1)`).
2. `FourthAndFifthRootDrazin` (general index-$k$ Drazin fourth-root Peirce-3 splitting).
3. `CyclotomicTripotentPeirceLiftingCapstone` ($\Phi_{12}(rT)$ Mexican-hat lifting on tripotents).
4. `BostConnesGalois` (cyclotomic rational phases and Galois–semigroup equivariance).
5. `PrimeLeeYangAsanoLogCFT` (Cayley critical-line map, LogCFT Jordan cell, and KMS flow).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.CyclotomicDrazinLeeYangUnification

open InfoGeometry.Algebra.CyclotomicOperatorProjectors
open InfoGeometry.Algebra.CyclotomicTripotent
open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.PureMath.FourthAndFifthRootDrazin
open PrimeLeeYangAsanoLogCFT

/-! ### 1. $n$-Potent and Drazin–Peirce Alignment -/

section NPotentDrazinPeirceAlignment

theorem fifthPower_isNPotent_five {A : Type*} [Monoid A] {T : A}
    (hT : IsFifthPowerIdempotent T) :
    IsNPotent T 5 :=
  hT

section RealAlgebraAlignment

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem fifthPower_npotentNonzeroProjector_eq_drazinCore {T : A}
    (hT : IsFifthPowerIdempotent T) :
    npotentNonzeroProjector T 5 = drazinCoreProj T 1 ∧
      npotentNonzeroProjector T 5 = drazinProjPlus ℝ T 1 + drazinProjMinus ℝ T 1 := by
  have h1 : npotentNonzeroProjector T 5 = drazinCoreProj T 1 := by
    simp [npotentNonzeroProjector, drazinCoreProj]
  have hd : IsDrazinFourthRoot T 1 := by
    simpa [IsDrazinFourthRoot, IsFifthPowerIdempotent] using hT
  have hpeirce := drazin_fourth_root_peirce_three ℝ hd
  have hsum : drazinProjPlus ℝ T 1 + drazinProjMinus ℝ T 1 = drazinCoreProj T 1 := by
    have hu := hpeirce.sum_eq_one
    dsimp [drazinProjZero, drazinCoreProj] at hu ⊢
    exact eq_of_sub_eq_zero (by
      calc (drazinProjPlus ℝ T 1 + drazinProjMinus ℝ T 1) - T ^ (4 * 1)
          = (drazinProjPlus ℝ T 1 + drazinProjMinus ℝ T 1 + (1 - T ^ (4 * 1))) - 1 := by
            noncomm_ring
        _ = 1 - 1 := by rw [hu]
        _ = 0 := sub_self 1)
  exact ⟨h1, h1.trans hsum.symm⟩

theorem fifthPower_npotentZeroProjector_eq_drazinZero {T : A} :
    npotentZeroProjector T 5 = drazinProjZero T 1 := by
  simp [npotentZeroProjector, drazinProjZero]

theorem tripotent_active_peirce_eq_drazinProjPlus {T : A} {k : ℕ}
    (h : IsDrazinFourthRoot T k) (hk : 1 ≤ k) :
    let Pplus := drazinProjPlus ℝ T k
    let Tplus := T * Pplus
    P_plus Tplus + P_minus Tplus = Pplus := by
  intro Pplus Tplus
  have hmain := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ h hk
  dsimp only [Pplus, Tplus] at hmain ⊢
  rw [peirce_spectral_T_sq]
  exact hmain.2.2.2.2.2.2.2.1

end RealAlgebraAlignment

end NPotentDrazinPeirceAlignment

/-! ### 2. $\Phi_{12}$ Lifting Across the Drazin Peirce-3 Decomposition -/

section Phi12DrazinPeirceTrichotomy

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {A : Type*} [Ring A] [Algebra ℝ A]

private theorem scale_pow_eq (r : ℝ) (x : A) (n : ℕ) :
    (algebraMap ℝ A r * x) ^ n = algebraMap ℝ A (r ^ n) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, map_mul]
    calc (algebraMap ℝ A (r ^ n) * x ^ n) * (algebraMap ℝ A r * x)
        = algebraMap ℝ A (r ^ n) * (x ^ n * algebraMap ℝ A r) * x := by noncomm_ring
      _ = algebraMap ℝ A (r ^ n) * (algebraMap ℝ A r * x ^ n) * x := by
          rw [← Algebra.commutes r (x ^ n)]
      _ = (algebraMap ℝ A (r ^ n) * algebraMap ℝ A r) * (x ^ n * x) := by noncomm_ring

theorem phi12_on_drazin_tripotent_sector {T : A} {k : ℕ}
    (h : IsDrazinFourthRoot T k) (hk : 1 ≤ k) (r : ℝ) :
    let Pplus := drazinProjPlus ℝ T k
    let Tplus := T * Pplus
    phi12_op (algebraMap ℝ A r * Tplus) * Pplus =
      algebraMap ℝ A ((r ^ 2 - (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) * Pplus := by
  intro Pplus Tplus
  have hmain := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ h hk
  dsimp only [Pplus, Tplus] at hmain ⊢
  have hsq : (T * drazinProjPlus ℝ T k) ^ 2 = drazinProjPlus ℝ T k := hmain.2.2.2.2.2.2.2.1
  have htri : (T * drazinProjPlus ℝ T k) ^ 3 = T * drazinProjPlus ℝ T k :=
    hmain.2.2.2.2.2.2.2.2.1
  have hhat := phi12_scaled_tripotent_mexican_hat r (T * drazinProjPlus ℝ T k) htri
  rwa [peirce_spectral_T_sq, hsq] at hhat

theorem phi12_on_drazin_antitripotent_sector {T : A} {k : ℕ}
    (h : IsDrazinFourthRoot T k) (hk : 1 ≤ k) (r : ℝ) :
    let Pminus := drazinProjMinus ℝ T k
    let Tminus := T * Pminus
    phi12_op (algebraMap ℝ A r * Tminus) * Pminus =
      algebraMap ℝ A ((r ^ 2 + (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) * Pminus := by
  intro Pminus Tminus
  have hmain := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ h hk
  have hpeirce := drazin_fourth_root_peirce_three ℝ h
  dsimp only [Pminus, Tminus] at hmain ⊢
  have hsq : (T * drazinProjMinus ℝ T k) ^ 2 = -drazinProjMinus ℝ T k :=
    hmain.2.2.2.2.2.2.2.2.2.1
  have hPidem : drazinProjMinus ℝ T k * drazinProjMinus ℝ T k = drazinProjMinus ℝ T k :=
    hpeirce.idem_minus
  have hpow4 : (T * drazinProjMinus ℝ T k) ^ 4 = drazinProjMinus ℝ T k := by
    calc (T * drazinProjMinus ℝ T k) ^ 4
        = (T * drazinProjMinus ℝ T k) ^ 2 * (T * drazinProjMinus ℝ T k) ^ 2 := by noncomm_ring
      _ = (-drazinProjMinus ℝ T k) * (-drazinProjMinus ℝ T k) := by rw [hsq]
      _ = drazinProjMinus ℝ T k * drazinProjMinus ℝ T k := by noncomm_ring
      _ = drazinProjMinus ℝ T k := hPidem
  dsimp only [phi12_op]
  rw [scale_pow_eq r _ 4, scale_pow_eq r _ 2, hpow4, hsq]
  calc (algebraMap ℝ A (r ^ 4) * drazinProjMinus ℝ T k -
          algebraMap ℝ A (r ^ 2) * (-drazinProjMinus ℝ T k) + 1) * drazinProjMinus ℝ T k
      = algebraMap ℝ A (r ^ 4) * (drazinProjMinus ℝ T k * drazinProjMinus ℝ T k) +
        algebraMap ℝ A (r ^ 2) * (drazinProjMinus ℝ T k * drazinProjMinus ℝ T k) +
        drazinProjMinus ℝ T k := by noncomm_ring
    _ = algebraMap ℝ A (r ^ 4) * drazinProjMinus ℝ T k +
        algebraMap ℝ A (r ^ 2) * drazinProjMinus ℝ T k +
        drazinProjMinus ℝ T k := by rw [hPidem]
    _ = algebraMap ℝ A (r ^ 4 + r ^ 2 + 1) * drazinProjMinus ℝ T k := by
        simp only [map_add, map_one]; noncomm_ring
    _ = algebraMap ℝ A ((r ^ 2 + (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) * drazinProjMinus ℝ T k := by
        rw [show r ^ 4 + r ^ 2 + 1 = (r ^ 2 + (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ) by ring]

theorem phi12_on_index2_drazin_radical {T : A} (h : IsDrazinFourthRoot T 2) (r : ℝ) :
    let Pzero := drazinProjZero T 2
    let N := T * Pzero
    phi12_op (algebraMap ℝ A r * N) = 1 ∧
      phi12_op (algebraMap ℝ A r * N) * Pzero = Pzero := by
  intro Pzero N
  have hmain := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ h (by decide)
  dsimp only [Pzero, N] at hmain ⊢
  have hN2 : (T * drazinProjZero T 2) ^ 2 = 0 := hmain.2.2.2.2.2.2.2.2.2.2.2.1
  have hN4 : (T * drazinProjZero T 2) ^ 4 = 0 := by
    calc (T * drazinProjZero T 2) ^ 4
        = (T * drazinProjZero T 2) ^ 2 * (T * drazinProjZero T 2) ^ 2 := by noncomm_ring
      _ = 0 * 0 := by rw [hN2]
      _ = 0 := mul_zero 0
  have h1 : phi12_op (algebraMap ℝ A r * (T * drazinProjZero T 2)) = 1 := by
    dsimp only [phi12_op]
    rw [scale_pow_eq r _ 4, scale_pow_eq r _ 2, hN4, hN2]
    simp
  exact ⟨h1, by rw [h1, one_mul]⟩

theorem phi12_scaled_index2_drazin_full_split {T : A} (h : IsDrazinFourthRoot T 2) (r : ℝ) :
    phi12_op (algebraMap ℝ A r * T) =
      algebraMap ℝ A ((r ^ 2 - (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) * drazinProjPlus ℝ T 2 +
      algebraMap ℝ A ((r ^ 2 + (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) * drazinProjMinus ℝ T 2 +
      drazinProjZero T 2 := by
  set Pplus := drazinProjPlus ℝ T 2
  set Pminus := drazinProjMinus ℝ T 2
  set Pzero := drazinProjZero T 2
  set Tplus := T * Pplus
  set Tminus := T * Pminus
  set N := T * Pzero
  have hpeirce := drazin_fourth_root_peirce_three ℝ h
  have hmain := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ h (by decide)
  obtain ⟨hT_eq, hpm, hmp, hpz, hzp, hmz, hzm, hTp2, _, hTm2, _, hN2, _, _⟩ := hmain
  have hT2 : T ^ 2 = Pplus - Pminus := by
    calc T ^ 2
        = (Tplus + Tminus + N) * (Tplus + Tminus + N) := by rw [sq, hT_eq]
      _ = Tplus ^ 2 + Tminus ^ 2 + N ^ 2 +
            (Tplus * Tminus + Tminus * Tplus + Tplus * N + N * Tplus +
              Tminus * N + N * Tminus) := by noncomm_ring
      _ = Pplus + (-Pminus) + 0 + (0 + 0 + 0 + 0 + 0 + 0) := by
            rw [hTp2, hTm2, hN2, hpm, hmp, hpz, hzp, hmz, hzm]
      _ = Pplus - Pminus := by noncomm_ring
  have hT4 : T ^ 4 = Pplus + Pminus := by
    have hPp : Pplus * Pplus = Pplus := hpeirce.idem_plus
    have hPm : Pminus * Pminus = Pminus := hpeirce.idem_minus
    have hPom : Pplus * Pminus = 0 := hpeirce.ortho_pm
    have hPmo : Pminus * Pplus = 0 := hpeirce.ortho_mp
    calc T ^ 4
        = T ^ 2 * T ^ 2 := by noncomm_ring
      _ = (Pplus - Pminus) * (Pplus - Pminus) := by rw [hT2]
      _ = Pplus * Pplus - Pplus * Pminus - Pminus * Pplus + Pminus * Pminus := by noncomm_ring
      _ = Pplus + Pminus := by rw [hPp, hPm, hPom, hPmo]; noncomm_ring
  have hsum1 : Pplus + Pminus + Pzero = 1 := hpeirce.sum_eq_one
  dsimp only [phi12_op]
  rw [scale_pow_eq r T 4, scale_pow_eq r T 2, hT4, hT2, ← hsum1]
  have hc1 : r ^ 4 - r ^ 2 + 1 = (r ^ 2 - (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ) := by ring
  have hc2 : r ^ 4 + r ^ 2 + 1 = (r ^ 2 + (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ) := by ring
  rw [← hc1, ← hc2]
  simp only [map_add, map_sub, map_one]
  noncomm_ring

end Phi12DrazinPeirceTrichotomy

/-! ### 3. Bost–Connes Cyclotomic Phases and Cayley Critical Line -/

section BostConnesCayleyCriticalLineBridge

theorem bostConnes_phase_cayley_criticalLine (r : ℚ) :
    (cayleyToLine (cyclotomicPhase r)).re = 1 / 2 := by
  rw [cayleyToLine_re]
  have hunit : ‖cyclotomicPhase r‖ = 1 := cyclotomic_phase_unitary r
  have hns : Complex.normSq (cyclotomicPhase r) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hunit, one_pow]
  rw [hns, sub_self, zero_div, add_zero]

theorem bostConnes_galois_semigroup_phase_equivariant (g : ℤ) (n : ℕ) (r : ℚ) :
    cyclotomicPhase (galoisAction g (semigroupEndo n r)) =
        cyclotomicPhase (semigroupEndo n (galoisAction g r)) ∧
      (cayleyToLine (cyclotomicPhase (galoisAction g (semigroupEndo n r)))).re = 1 / 2 := by
  refine ⟨congrArg cyclotomicPhase (galois_semigroup_equivariance g n r), ?_⟩
  exact bostConnes_phase_cayley_criticalLine (galoisAction g (semigroupEndo n r))

end BostConnesCayleyCriticalLineBridge

/-! ### 4. LogCFT Jordan Cell Inside the Index-2 Drazin Radical -/

section LogCFTJordanRadicalDrazinBridge

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

theorem logJordanNilpotent_isDrazinFourthRoot_two :
    IsDrazinFourthRoot logJordanNilpotent 2 := by
  unfold IsDrazinFourthRoot
  have h2 : logJordanNilpotent ^ 2 = 0 := by
    rw [sq]; exact logJordanNilpotent_sq
  have h6 : logJordanNilpotent ^ (2 + 4) = 0 := by
    rw [pow_add, h2, zero_mul]
  rw [h6, h2]

theorem logJordanNilpotent_drazin_projectors :
    drazinProjPlus ℝ logJordanNilpotent 2 = 0 ∧
      drazinProjMinus ℝ logJordanNilpotent 2 = 0 ∧
      drazinProjZero logJordanNilpotent 2 = 1 := by
  have h2 : logJordanNilpotent ^ 2 = 0 := by
    rw [sq]; exact logJordanNilpotent_sq
  have h8 : logJordanNilpotent ^ (4 * 2) = 0 := by
    rw [show 4 * 2 = 2 + 6 by decide, pow_add, h2, zero_mul]
  have h10 : logJordanNilpotent ^ (4 * 2 + 2) = 0 := by
    rw [show 4 * 2 + 2 = 2 + 8 by decide, pow_add, h2, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp [drazinProjPlus, coreProjPlus, h8, h10]
  · simp [drazinProjMinus, coreProjMinus, h8, h10]
  · simp [drazinProjZero, h8]

theorem logJordanNilpotent_phi12_trivial (r : ℝ) :
    phi12_op (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r * logJordanNilpotent) = 1 := by
  have hrad := phi12_on_index2_drazin_radical logJordanNilpotent_isDrazinFourthRoot_two r
  have hzero : drazinProjZero logJordanNilpotent 2 = 1 :=
    logJordanNilpotent_drazin_projectors.2.2
  have hN : logJordanNilpotent * drazinProjZero logJordanNilpotent 2 = logJordanNilpotent := by
    rw [hzero, mul_one]
  simpa [hN] using hrad.1

section LogCFTExpUnification

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem logJordanNilpotent_kms_and_drazin_unification
    (r : ℝ) (Δ t : ℂ) (τ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsDrazinFourthRoot logJordanNilpotent 2 ∧
      drazinProjZero logJordanNilpotent 2 = 1 ∧
      phi12_op (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r * logJordanNilpotent) = 1 ∧
      jordanFlow Δ t =
        NormedSpace.exp (t • (Δ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + logJordanNilpotent)) ∧
      sampleKMSFlowDatum.readout (sampleKMSFlowDatum.flow τ A) =
        sampleKMSFlowDatum.readout A :=
  ⟨logJordanNilpotent_isDrazinFourthRoot_two,
   logJordanNilpotent_drazin_projectors.2.2,
   logJordanNilpotent_phi12_trivial r,
   jordanFlow_eq_exp Δ t,
   sampleKMSFlowDatum.readout_flow_invariant τ A⟩

end LogCFTExpUnification

end LogCFTJordanRadicalDrazinBridge

end InfoGeometry.Synthesis.CyclotomicDrazinLeeYangUnification
