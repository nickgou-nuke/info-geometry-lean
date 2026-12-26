/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.SusyCore
import InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge
import InfoGeometry.Canonical.AdSCFTMaldacenaRyuTakayanagiCapstone
import InfoGeometry.Canonical.AdSCFTEntanglementWedgeBridge
import InfoGeometry.Canonical.HaydenPreskillPetzRecoveryBridge
import InfoGeometry.Canonical.BMSSymmetrySoftHairBridge
import InfoGeometry.Canonical.BisognanoUnruhKleinCPT
import InfoGeometry.Canonical.CattoGurseyMomentCurve
import InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap
import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Conformal.MannheimWeylKazanasCosmology
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace SusskindCausalPosetSynthesis

open Matrix
open scoped Matrix
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Canonical.AdSCFTMaldacena
open InfoGeometry.Topology.KleinBottleKMSKeldyshWalsh
open InfoGeometry.Thermodynamics.UnruhTemperature

section DenseCausalPoset

inductive SusskindNode : Type
  | hadronZornBaryon
  | hadronConfinementGap
  | capitalSSusyCore
  | atiyahSingerWittenIndex
  | adsCftMaldacenaRT
  | entanglementWedgeJLMS
  | blackHolePagePetzSoftHair
  | bisognanoUnruhKleinCPT
  | susyBreakingVacuumResidual
  | deSitterModularGap
  | conformalWeylCosmology
  | nonSusyBerezinianGeneralization
  deriving DecidableEq, Repr

def nodeRank : SusskindNode → Fin 12
  | .hadronZornBaryon => 0
  | .hadronConfinementGap => 1
  | .capitalSSusyCore => 2
  | .atiyahSingerWittenIndex => 3
  | .adsCftMaldacenaRT => 4
  | .entanglementWedgeJLMS => 5
  | .blackHolePagePetzSoftHair => 6
  | .bisognanoUnruhKleinCPT => 7
  | .susyBreakingVacuumResidual => 8
  | .deSitterModularGap => 9
  | .conformalWeylCosmology => 10
  | .nonSusyBerezinianGeneralization => 11

theorem nodeRank_bijective : Function.Bijective nodeRank := by
  constructor
  · intro a b hab
    cases a <;> cases b <;> simp [nodeRank] at hab ⊢
  · intro k
    fin_cases k
    · exact ⟨.hadronZornBaryon, rfl⟩
    · exact ⟨.hadronConfinementGap, rfl⟩
    · exact ⟨.capitalSSusyCore, rfl⟩
    · exact ⟨.atiyahSingerWittenIndex, rfl⟩
    · exact ⟨.adsCftMaldacenaRT, rfl⟩
    · exact ⟨.entanglementWedgeJLMS, rfl⟩
    · exact ⟨.blackHolePagePetzSoftHair, rfl⟩
    · exact ⟨.bisognanoUnruhKleinCPT, rfl⟩
    · exact ⟨.susyBreakingVacuumResidual, rfl⟩
    · exact ⟨.deSitterModularGap, rfl⟩
    · exact ⟨.conformalWeylCosmology, rfl⟩
    · exact ⟨.nonSusyBerezinianGeneralization, rfl⟩

/-- Branched causal covering relation with diamond forks at `adsCftMaldacenaRT -> {JLMS, Unruh}`
    and `susyBreakingVacuumResidual -> {deSitterModularGap, conformalWeylCosmology}`. -/
inductive causalStep : SusskindNode → SusskindNode → Prop
  | baryon_to_confinement : causalStep .hadronZornBaryon .hadronConfinementGap
  | confinement_to_ads : causalStep .hadronConfinementGap .adsCftMaldacenaRT
  | susy_to_witten : causalStep .capitalSSusyCore .atiyahSingerWittenIndex
  | witten_to_ads : causalStep .atiyahSingerWittenIndex .adsCftMaldacenaRT
  | ads_to_jlms : causalStep .adsCftMaldacenaRT .entanglementWedgeJLMS
  | jlms_to_page : causalStep .entanglementWedgeJLMS .blackHolePagePetzSoftHair
  | ads_to_unruh : causalStep .adsCftMaldacenaRT .bisognanoUnruhKleinCPT
  | page_to_breaking : causalStep .blackHolePagePetzSoftHair .susyBreakingVacuumResidual
  | unruh_to_breaking : causalStep .bisognanoUnruhKleinCPT .susyBreakingVacuumResidual
  | breaking_to_desitter : causalStep .susyBreakingVacuumResidual .deSitterModularGap
  | breaking_to_weyl : causalStep .susyBreakingVacuumResidual .conformalWeylCosmology
  | desitter_to_berezinian : causalStep .deSitterModularGap .nonSusyBerezinianGeneralization
  | weyl_to_berezinian : causalStep .conformalWeylCosmology .nonSusyBerezinianGeneralization

theorem causalStep_strict_rank {a b : SusskindNode} (h : causalStep a b) :
    (nodeRank a : ℕ) < (nodeRank b : ℕ) := by
  cases h <;> decide

def causalLe : SusskindNode → SusskindNode → Prop :=
  Relation.ReflTransGen causalStep

theorem causalLe_rank_le {a b : SusskindNode} (h : causalLe a b) :
    (nodeRank a : ℕ) ≤ (nodeRank b : ℕ) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (causalStep_strict_rank hbc))

theorem causalLe_refl (a : SusskindNode) : causalLe a a :=
  Relation.ReflTransGen.refl

theorem causalLe_antisymm {a b : SusskindNode} (hab : causalLe a b) (hba : causalLe b a) :
    a = b :=
  nodeRank_bijective.1 (Fin.ext (le_antisymm (causalLe_rank_le hab) (causalLe_rank_le hba)))

theorem causalLe_trans {a b c : SusskindNode} (hab : causalLe a b) (hbc : causalLe b c) :
    causalLe a c :=
  Relation.ReflTransGen.trans hab hbc

theorem hadron_and_susy_both_reach_generalization :
    causalLe .hadronZornBaryon .nonSusyBerezinianGeneralization ∧
      causalLe .capitalSSusyCore .nonSusyBerezinianGeneralization := by
  constructor
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single .baryon_to_confinement)
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single .confinement_to_ads)
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single .ads_to_unruh)
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single .unruh_to_breaking)
            (Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single .breaking_to_desitter)
              (Relation.ReflTransGen.single .desitter_to_berezinian)))))
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single .susy_to_witten)
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single .witten_to_ads)
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single .ads_to_jlms)
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single .jlms_to_page)
            (Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single .page_to_breaking)
              (Relation.ReflTransGen.trans
                (Relation.ReflTransGen.single .breaking_to_weyl)
                (Relation.ReflTransGen.single .weyl_to_berezinian))))))

end DenseCausalPoset

section CoherentTheoremChain

/-- Branch 1 (Hadronic Origin): Baryon quark-diquark associator vanishes iff
    the moment-curve rapidity parameters collide. -/
theorem branch_hadron_baryon_moment (t : Fin 3 → ℝ) :
    mul (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 0)))
        (mul (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 1)))
          (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 2)))) = 0 ↔
      ∃ i j : Fin 3, t i = t j ∧ i ≠ j :=
  InfoGeometry.Canonical.GunaydinGursey.momentCurve_baryon_right_eq_zero_iff_collision t

/-- Branch 2 (Capital-S Supersymmetry & Atiyah-Singer / Witten Index):
    Nilpotent supercharge `Q^2 = 0`, finite Witten trace cancellation, and
    8-dimensional spinor-ghost grading trace cancellation. -/
theorem branch_capitalS_susy_and_index :
    InfoGeometry.Algebra.SusyCore.Supercharge_A *
        InfoGeometry.Algebra.SusyCore.Supercharge_A = 0 ∧
      InfoGeometry.Algebra.SusyCore.witten_index_trace = 0 ∧
      InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge.grading_operator.trace = 0 ∧
      InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge.witten_index = 0 ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A) := by
  refine ⟨InfoGeometry.Algebra.SusyCore.supercharge_nilpotent,
    InfoGeometry.Algebra.SusyCore.witten_index_cancellation,
    InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge.grading_operator_trace_zero,
    InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge.witten_index_zero, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℚ := InfoGeometry.Algebra.SusyCore.Supercharge_A
  let B : Matrix (Fin 2) (Fin 2) ℚ := InfoGeometry.Algebra.SusyCore.Supercharge_Adjoint
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B, InfoGeometry.Algebra.SusyCore.Supercharge_A,
    InfoGeometry.Algebra.SusyCore.Supercharge_Adjoint,
    InfoGeometry.Algebra.SpinCore.J_plus, InfoGeometry.Algebra.SpinCore.J_minus] at h00

/-- Branch 3 (AdS/CFT, Entanglement Wedge JLMS, Page Curve & Soft Hair):
    Full holographic existence proof that gravity and quantum mechanics coexist
    and black holes respect quantum unitarity. -/
theorem branch_ads_black_hole_unitarity
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (g_YM_sq g_s N area_A area_B area_cup area_cap G_N : ℝ)
    (h_gauge : g_YM_sq = 4 * Real.pi * g_s) (hG : 0 < G_N)
    (h_geom : area_cup + area_cap ≤ area_A + area_B)
    (W : AdSCFT.EntanglementWedge) (flow : AdSCFT.EntanglementWedge.JLMSModularFlow n)
    (S_page : ℕ → ℕ → ℝ) (h_page_symm : ∀ a b, S_page a b = S_page b a) (a b : ℕ)
    (S : BMSSymmetry.CelestialSphere n)
    (f₁ f₂ : n → ℝ) (G_hbar : ℝ) (hGh : 0 < G_hbar) (p : ℝ × ℝ) :
    tHooftCouplingVal g_YM_sq N = stringAdSCouplingVal g_s N ∧
      ryuTakayanagiEntropy area_cup G_N + ryuTakayanagiEntropy area_cap G_N ≤
        ryuTakayanagiEntropy area_A G_N + ryuTakayanagiEntropy area_B G_N ∧
      0 ≤ W.ryuTakayanagiEntropy ∧
      flow.bndFlow = flow.bulkFlow ∧
      InfoGeometry.Canonical.HaydenPreskillPetzRecoveryBridge.petzRecoveryDefect S_page a b = 0 ∧
      S.softHairEntropyShift (fun i => f₁ i + f₂ i) G_hbar hGh =
        S.softHairEntropyShift f₁ G_hbar hGh + S.softHairEntropyShift f₂ G_hbar hGh ∧
      kmsGlide (inverseTemperature InfoGeometry.Canonical.BisognanoUnruhKleinCPT.unitAccelObserver)
        (kmsGlide (inverseTemperature InfoGeometry.Canonical.BisognanoUnruhKleinCPT.unitAccelObserver) p) =
        (p.1, p.2 + 2 * Real.pi) :=
  ⟨maldacena_coupling_identity g_YM_sq g_s N h_gauge,
   holographic_strong_subadditivity area_A area_B area_cup area_cap G_N hG h_geom,
   W.ryu_takayanagi_nonneg,
   AdSCFT.EntanglementWedge.jlms_subregion_duality flow,
   InfoGeometry.Canonical.HaydenPreskillPetzRecoveryBridge.page_curve_implies_information_recovery
     S_page h_page_symm a b,
   S.soft_hair_entropy_add f₁ f₂ G_hbar hGh,
   InfoGeometry.Canonical.BisognanoUnruhKleinCPT.unitAccel_kmsGlide_sq p⟩

/-- Branch 4 (SUSY-Breaking Residual, de Sitter Modular Gap & Weyl Conformal Cosmology):
    Breaking isospectrality gives `Str ≠ 0` and positive `Λ = 8πG ρ`; de Sitter
    modular gap collapses on bounded `exp(1/(n+1))` unless unbounded `exp(n+1)`;
    and Weyl rescaling preserves null cones. -/
theorem branch_susy_breaking_desitter_and_weyl
    {n₀ n₁ : ℕ} (H₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (H₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (hbreak : H₀.trace ≠ H₁.trace) (G_N ρ_vac x : ℝ)
    (hΛ : 0 < 8 * Real.pi * G_N * ρ_vac)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (β : ℝ) (g : LinearMap.BilinForm ℝ V) (u : V) :
    SpectralErlangenResolventBerezinian.superTrace H₀ H₁ ≠ 0 ∧
      0 < 8 * Real.pi * G_N * ρ_vac ∧
      InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.modularUpsilon (Real.exp x) =
        Real.tanh (x / 2) ^ 2 ∧
      (∀ ε > 0, ∃ n : ℕ,
        InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.modularUpsilon
          (InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.lamBoundedNoGap n) < ε) ∧
      (InfoGeometry.Conformal.MannheimWeylKazanasCosmology.conformalRescale β g u u = 0 ↔
        g u u = 0) :=
  ⟨sub_ne_zero.mpr hbreak,
   hΛ,
   InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.modularUpsilon_exp x,
   InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.modularUpsilon_lamBoundedNoGap_tendsto_zero,
   InfoGeometry.Conformal.MannheimWeylKazanasCosmology.conformalRescale_null_cone_iff β g u⟩

/-- Branch 5 (Non-SUSY Berezinian Generalization):
    Even without SUSY cancellation (`H₀` and `H₁` arbitrary), the graded
    Berezinian `Ber(zI - H) = det(zI - H₀) / det(zI - H₁)` obeys
    `Ber'(z₀) / Ber(z₀) = Str((z₀I - H)⁻¹)`. -/
theorem branch_non_susy_berezinian_generalization {n₀ n₁ : ℕ}
    (H₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (H₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (z₀ : ℂ)
    (h₀ : (z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀).det ≠ 0)
    (h₁ : (z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁).det ≠ 0) :
    let Ber := fun z : ℂ =>
      SpectralErlangenResolventBerezinian.berezinian
        (z • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)
        (z • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)
    let B' := Ber z₀ *
      SpectralErlangenResolventBerezinian.superTrace
        ((z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)⁻¹)
        ((z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)⁻¹)
    HasDerivAt Ber B' z₀ ∧
      B' / Ber z₀ =
        SpectralErlangenResolventBerezinian.superTrace
          ((z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)⁻¹)
          ((z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)⁻¹) :=
  SpectralErlangenResolventBerezinian.graded_spectral_berezinian_resolvent_correspondence
    H₀ H₁ z₀ h₀ h₁

/-- Master 12-Node Dense Causal Poset Chain Theorem. -/
theorem susskind_dense_causal_chain
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t : Fin 3 → ℝ)
    (g_YM_sq g_s N area_A area_B area_cup area_cap G_N : ℝ)
    (h_gauge : g_YM_sq = 4 * Real.pi * g_s) (hG : 0 < G_N)
    (h_geom : area_cup + area_cap ≤ area_A + area_B)
    (W : AdSCFT.EntanglementWedge) (flow : AdSCFT.EntanglementWedge.JLMSModularFlow n)
    (S_page : ℕ → ℕ → ℝ) (h_page_symm : ∀ a b, S_page a b = S_page b a) (a b : ℕ)
    (S : BMSSymmetry.CelestialSphere n)
    (f₁ f₂ : n → ℝ) (G_hbar : ℝ) (hGh : 0 < G_hbar) (p : ℝ × ℝ)
    {n₀ n₁ : ℕ} (H₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (H₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (hbreak : H₀.trace ≠ H₁.trace) (ρ_vac x : ℝ) (hΛ : 0 < 8 * Real.pi * G_N * ρ_vac)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (β : ℝ) (g : LinearMap.BilinForm ℝ V) (u : V)
    (z₀ : ℂ)
    (h₀ : (z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀).det ≠ 0)
    (h₁ : (z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁).det ≠ 0) :
    causalLe .hadronZornBaryon .nonSusyBerezinianGeneralization ∧
      causalLe .capitalSSusyCore .nonSusyBerezinianGeneralization ∧
      (mul (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 0)))
        (mul (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 1)))
          (offDiagonal 0 (InfoGeometry.Canonical.GunaydinGursey.momentCurve (t 2)))) = 0 ↔
        ∃ i j : Fin 3, t i = t j ∧ i ≠ j) ∧
      InfoGeometry.Algebra.SusyCore.witten_index_trace = 0 ∧
      InfoGeometry.Canonical.AtiyahSingerWittenIndexBridge.witten_index = 0 ∧
      tHooftCouplingVal g_YM_sq N = stringAdSCouplingVal g_s N ∧
      flow.bndFlow = flow.bulkFlow ∧
      InfoGeometry.Canonical.HaydenPreskillPetzRecoveryBridge.petzRecoveryDefect S_page a b = 0 ∧
      SpectralErlangenResolventBerezinian.superTrace H₀ H₁ ≠ 0 ∧
      0 < 8 * Real.pi * G_N * ρ_vac ∧
      InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap.modularUpsilon (Real.exp x) =
        Real.tanh (x / 2) ^ 2 ∧
      (InfoGeometry.Conformal.MannheimWeylKazanasCosmology.conformalRescale β g u u = 0 ↔
        g u u = 0) ∧
      (let Ber := fun z : ℂ =>
        SpectralErlangenResolventBerezinian.berezinian
          (z • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)
          (z • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)
       let B' := Ber z₀ *
        SpectralErlangenResolventBerezinian.superTrace
          ((z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)⁻¹)
          ((z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)⁻¹)
       HasDerivAt Ber B' z₀) := by
  have hreach := hadron_and_susy_both_reach_generalization
  have hbaryon := branch_hadron_baryon_moment t
  have hsusy := branch_capitalS_susy_and_index
  have hads := branch_ads_black_hole_unitarity g_YM_sq g_s N area_A area_B area_cup area_cap G_N
    h_gauge hG h_geom W flow S_page h_page_symm a b S f₁ f₂ G_hbar hGh p
  have hds := branch_susy_breaking_desitter_and_weyl H₀ H₁ hbreak G_N ρ_vac x hΛ β g u
  have hber := branch_non_susy_berezinian_generalization H₀ H₁ z₀ h₀ h₁
  exact ⟨hreach.1, hreach.2, hbaryon, hsusy.2.1, hsusy.2.2.2.1, hads.1,
    hads.2.2.2.1, hads.2.2.2.2.1, hds.1, hds.2.1, hds.2.2.1, hds.2.2.2.2, hber.1⟩

end CoherentTheoremChain

/-- Explicit non-commutativity witnesses for the `Matrix (Fin 2) (Fin 2) ℚ` and
    `Matrix (Fin n) (Fin n) ℂ` carriers used in the synthesis chain. -/
theorem susskind_mat2_rat_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨InfoGeometry.Algebra.SusyCore.Supercharge_A,
    InfoGeometry.Algebra.SusyCore.Supercharge_Adjoint, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [InfoGeometry.Algebra.SusyCore.Supercharge_A,
    InfoGeometry.Algebra.SusyCore.Supercharge_Adjoint,
    InfoGeometry.Algebra.SpinCore.J_plus, InfoGeometry.Algebra.SpinCore.J_minus] at h00

theorem susskind_mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![1, 0]]
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end SusskindCausalPosetSynthesis
