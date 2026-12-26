/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Physics.PolarizedChiralCurvatureGram
import InfoGeometry.Physics.OperatorWeightedWeilPositivity
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
import InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge
import InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Canonical.FiveGeneralizationsSynthesis
import InfoGeometry.Canonical.ModularDrazinApplicationsBridge
import InfoGeometry.Canonical.GrandCanonicalSouriauMetric
import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex

/-!
# Polarized Chiral Curvature–Weil Cross-Module Bridge

Direct cross-module bridges connecting the polarized chiral-Hodge-Drazin-Peirce
curvature, operator-weighted Weil positivity, Klein–Pin equivariant descent,
and 5D Jordan-Dirac witness modules (`InfoGeometry.Physics.*`) to the ten
target modules across `Canonical/`, `Analysis/`, `Spectral/`, and `Physics/`.

Four bridge clusters:
1. `BismutQuillenExprelFamilyIndex` & `SouriauDrazinExprelBismutBridge`
   (`toBismutTriple`, Peirce curvature sign alignment, McKean–Singer `matExprel`
   / `nilpotentTodd` / `nilpotentBernoulli` / Hatano–Nelson, Kato–Drazin & BKM Cramér–Rao).
2. `ModularDrazinApplicationsBridge` & `GrandCanonicalSouriauMetric`
   (BKM kernel ↔ `gram` / `kubo_pair_drazin`, Prime-Cavity Grand-Canonical
   susceptibility ↔ `kubo_diagonal_pair` / `gramForm` / `gram_strict`).
3. `LivsicWignerSmithGramBridge`, `RelativeBirmanKreinSchurBerezinian`, &
   `SpectralErlangenResolventBerezinian` (Wigner–Smith passivity vs twisted Weil
   positivity, relative Berezinian / Schur complement / `partner_berezinian` /
   `local_index_resolvent`, and `real_orthogonal_spectral_flow_unitary` covariance).
4. `FiveGeneralizationsSynthesis`, `SpectralBirmanKreinLivsicErlangenBridge`, &
   `UnifiedSevenModuleTheoryBridge` (Pin anomaly ↔ `PolarizedPinFamily`, finite
   Weil Gram ↔ conditional critical line, and `polarized_chiral_weil_seven_module_synthesis`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge

open Matrix
open scoped BigOperators Matrix ComplexOrder

open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent

/-! ## Section 0: Noncommutative Matrix Witnesses (Trap T16) -/

section NoncommWitnesses

/-- Concrete non-commutativity witness in `M₂(ℝ)` (Trap T16). -/
theorem bridge_noncomm_fin2_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨_, _, UnifiedSevenModuleTheoryBridge.unified_noncomm_witness_real⟩

/-- Concrete non-commutativity witness in `M₂(ℂ)` (Trap T16). -/
theorem bridge_noncomm_fin2_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨_, _, UnifiedSevenModuleTheoryBridge.unified_noncomm_witness_complex⟩

/-- Concrete non-commutativity witness in `M₄(ℝ)` (Trap T16). -/
theorem bridge_noncomm_fin4_real :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 2 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h02

end NoncommWitnesses

/-! ## Cluster 1: `BismutQuillenExprelFamilyIndex` & `SouriauDrazinExprelBismutBridge` -/

section Cluster1_BismutSouriauDrazin

/-- Canonical embedding of a `ChiralHodgeDrazinTriple ι` into
`BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℝ`, setting
`D_D := T.D_D.inverse` and `k := T.k + 1` (ensuring nilpotency `N^(T.k+1) = 0`
at arbitrary Drazin index including index `0`). -/
def toBismutTriple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDrazinTriple ι) :
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℝ where
  d := T.d
  δ := T.δ
  Γ := T.Γ
  D_D := T.D_D.inverse
  k := T.k + 1
  d_sq := T.d_sq
  delta_sq := T.δ_sq
  Γ_sq := T.Γ_sq
  Γ_anti_d := by simpa only [neg_mul] using T.Γ_d
  Γ_anti_delta := by simpa only [neg_mul] using T.Γ_δ
  Γ_anti_D_D := by
    have hcommP : T.Γ * T.P = T.P * T.Γ := T.Γ_comm_P.eq
    calc
      T.Γ * T.D_D.inverse
          = T.Γ * (T.D_D.stable * T.D_D.inverse) := by rw [T.D_D.inverse_support_left]
      _ = (T.Γ * T.P) * T.D_D.inverse := by
            unfold ChiralHodgeDrazinTriple.P
            rw [← mul_assoc]
      _ = (T.P * T.Γ) * T.D_D.inverse := by rw [hcommP]
      _ = T.D_D.inverse * (T.D * T.Γ) * T.D_D.inverse := by
            unfold ChiralHodgeDrazinTriple.P DrazinPeirceSpectralResolvent.DrazinWitness.stable
            rw [T.D_D.commute]
            change T.D_D.inverse * T.D * T.Γ * T.D_D.inverse = T.D_D.inverse * (T.D * T.Γ) * T.D_D.inverse
            noncomm_ring
      _ = T.D_D.inverse * (-(T.Γ * T.D)) * T.D_D.inverse := by
            rw [T.Γ_anticomm_D, neg_neg]
      _ = -(T.D_D.inverse * (T.Γ * T.P)) := by
            unfold ChiralHodgeDrazinTriple.P DrazinPeirceSpectralResolvent.DrazinWitness.stable
            noncomm_ring
      _ = -(T.D_D.inverse * (T.P * T.Γ)) := by rw [hcommP]
      _ = -(T.D_D.inverse * T.D_D.stable) * T.Γ := by
            unfold ChiralHodgeDrazinTriple.P
            noncomm_ring
      _ = -T.D_D.inverse * T.Γ := by
            rw [T.D_D.inverse_support_right, Matrix.neg_mul]
  comm_D_D := T.D_D.commute
  reflexive_D_D := T.D_D.reflexive
  nilpotent_radical := by
    change T.N ^ (T.k + 1) = 0
    have hQD : T.N = T.Q * T.D := by
      unfold ChiralHodgeDrazinTriple.N
      exact T.D_D.radical_commutes.eq
    rw [pow_succ]
    nth_rw 2 [hQD]
    rw [← mul_assoc, T.radical_power_support]
    unfold ChiralHodgeDrazinTriple.k ChiralHodgeDrazinTriple.Q
    rw [T.D_D.power_radical_zero, zero_mul]

/-- The embedded `toBismutTriple T` preserves the Dirac, Hodge-Laplacian, active/harmonic
projector, nilpotent radical, and chirality fields definitionally. -/
theorem toBismutTriple_projections {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDrazinTriple ι) :
    (toBismutTriple T).D = T.D ∧
      (toBismutTriple T).Δ = T.hodgeLaplacian ∧
      (toBismutTriple T).P = T.P ∧
      (toBismutTriple T).Q = T.Q ∧
      (toBismutTriple T).N = T.N ∧
      (toBismutTriple T).Γ = T.Γ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Peirce curvature sign alignment between `ChiralHodgeDrazinTriple.peirceCurvature`
and `BismutQuillenExprelFamilyIndex.bismutPeirceCurvature`. -/
theorem peirceCurvature_eq_neg_bismutPeirceCurvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDrazinTriple ι) (A B : Matrix ι ι ℝ) :
    T.peirceCurvature A B =
      -InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T.Q A B := by
  rw [T.peirceCurvature_eq]
  unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature
  have h1Q : (1 : Matrix ι ι ℝ) - T.Q = T.P := by
    unfold ChiralHodgeDrazinTriple.Q ChiralHodgeDrazinTriple.P
      DrazinPeirceSpectralResolvent.DrazinWitness.radical
    abel
  rw [h1Q]
  noncomm_ring

/-- Chiral feature and curvature Gram alignment with `bismutPeirceCurvature`. -/
theorem chiralFeature_and_curvatureGram_bismut {ι I : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : ChiralHodgeDrazinTriple ι) (A B : Matrix ι ι ℝ) (j : I → ℕ) :
    (∀ i, chiralFeature T A B (j i) =
      -(T.Γ * InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T.Q A B *
        T.N ^ (j i) * T.Q)) ∧
    curvatureGram p T A B j =
      gram p (fun i =>
        T.Γ * InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T.Q A B *
          T.N ^ (j i) * T.Q) := by
  have hfeat : ∀ k : ℕ, chiralFeature T A B k =
      -(T.Γ * InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T.Q A B *
        T.N ^ k * T.Q) := by
    intro k
    unfold chiralFeature
    rw [peirceCurvature_eq_neg_bismutPeirceCurvature]
    noncomm_ring
  refine ⟨fun i => hfeat (j i), ?_⟩
  unfold curvatureGram
  have hfun : (fun i => chiralFeature T A B (j i)) =
      fun i => -(T.Γ *
        InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T.Q A B *
          T.N ^ (j i) * T.Q) := funext fun i => hfeat (j i)
  rw [hfun, gram_feature_neg]

/-- McKean–Singer heat supertrace, `matExprel`, `nilpotentTodd`, `nilpotentBernoulli`,
and Hatano–Nelson alignment for `toBismutTriple T`. -/
theorem chiralTriple_mckean_singer_exprel_magnus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDrazinTriple ι) (hk : 1 ≤ T.k) (t : ℝ) (kHN : ℕ) (tHN : ℂ) :
    let BT := toBismutTriple T
    let Nt := (-t) • BT.N_Δ
    (1 - NormedSpace.exp ((-t) • BT.Δ) =
        BT.D * BT.mckeanSingerHomotopy t + BT.mckeanSingerHomotopy t * BT.D) ∧
      Matrix.trace (BT.Γ * NormedSpace.exp ((-t) • BT.Δ)) = Matrix.trace (BT.Γ * BT.Q) ∧
      Matrix.trace (BT.Γ * BT.Q) = Matrix.trace BT.Γ ∧
      InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel ((-t) • T.N) =
        InfoGeometry.Modular.nilpotentExprel ((-t) • T.N) BT.k ∧
      (InfoGeometry.Modular.nilpotentBernoulli Nt BT.k * InfoGeometry.Modular.nilpotentExprel Nt BT.k = 1 ∧
        InfoGeometry.Modular.nilpotentTodd Nt BT.k - InfoGeometry.Modular.nilpotentBernoulli Nt BT.k = Nt ∧
        Matrix.trace (BT.Γ * (InfoGeometry.Modular.nilpotentTodd Nt BT.k * BT.Q)) =
          Matrix.trace (BT.Γ * BT.Q) ∧
        Matrix.trace (BT.Γ * (InfoGeometry.Modular.nilpotentBernoulli Nt BT.k * BT.Q)) =
          Matrix.trace (BT.Γ * BT.Q)) ∧
      (Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * kHN)).Γ *
            NormedSpace.exp ((-tHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * kHN)).Δ)) = 0 ∧
        Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * kHN + 1)).Γ *
            NormedSpace.exp ((-tHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * kHN + 1)).Δ)) = 1) := by
  intro BT Nt
  have hkBT : 2 ≤ BT.k := Nat.succ_le_succ hk
  have hnilN : ((-t) • T.N) ^ BT.k = 0 := by
    rw [smul_pow]
    have hBTnil : T.N ^ BT.k = 0 := BT.nilpotent_N
    rw [hBTnil, smul_zero]
  have hms := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mckean_singer_heat_supertrace_eq BT t
  have hexpN := (SouriauDrazinExprelBismutBridge.matExprel_eq_nilpotentExprel
    (Nat.le_trans hk (Nat.le_succ T.k)) hnilN).1
  have hmag := SouriauDrazinExprelBismutBridge.chiral_triple_nilpotent_magnus_supertrace BT hkBT t
  exact ⟨InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mckean_singer_exprel_chain_homotopy BT t,
    hms.1, hms.2, hexpN,
    ⟨hmag.2.1, hmag.2.2.2.1, hmag.2.2.2.2.1, hmag.2.2.2.2.2.1⟩,
    ⟨SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_even kHN tHN,
     SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_odd kHN tHN⟩⟩

/-- Kato–Drazin harmonic variation, Bismut–Peirce family index decomposition,
and BKM Cramér–Rao positivity for an unbiased chiral curvature feature. -/
theorem chiralFeature_kato_drazin_bkm_cramer_rao {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDrazinTriple ι) (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (A B A_obs : Matrix ι ι ℝ) (j : ℕ)
    (hunbiased : ∑ ij : ι × ι, chiralFeature T A B j ij.1 ij.2 * A_obs ij.1 ij.2 = 1)
    (dQ_X dQ_Y dD_X dD_Y : Matrix ι ι ℝ)
    (hdQX : dQ_X = dQ_X * T.Q + T.Q * dQ_X)
    (hdQY : dQ_Y = dQ_Y * T.Q + T.Q * dQ_Y)
    (hvarLX : dD_X * T.Q + T.D * dQ_X = 0)
    (hvarRX : dQ_X * T.D + T.Q * dD_X = 0)
    (hvarLY : dD_Y * T.Q + T.D * dQ_Y = 0)
    (hvarRY : dQ_Y * T.D + T.Q * dD_Y = 0)
    (hΓdDX : T.Γ * dD_X = -dD_X * T.Γ)
    (hΓdDY : T.Γ * dD_Y = -dD_Y * T.Γ) :
    let BT := toBismutTriple T
    let X := chiralFeature T A B j
    (X ≠ 0 ∧
      0 < FiniteTomitaKuboMori.kuboPair p X X ∧
      FiniteTomitaKuboMori.kuboPair p X X =
        ∑ m : ι × ι, ModularDrazinApplicationsBridge.bkmKernel p p m * (X m.1 m.2) ^ 2 ∧
      1 ≤ FiniteTomitaKuboMori.kuboPair p X X *
        (∑ m : ι × ι, (ModularDrazinApplicationsBridge.bkmKernel p p m)⁻¹ * (A_obs m.1 m.2) ^ 2)) ∧
    (dQ_X = -BT.D_D * dD_X * BT.Q - BT.Q * dD_X * BT.D_D ∧
      dQ_Y = -BT.D_D * dD_Y * BT.Q - BT.Q * dD_Y * BT.D_D ∧
      Matrix.trace (BT.Γ *
        InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature BT.Q dQ_X dQ_Y) =
        Matrix.trace
            (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ BT.Q *
              (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ dQ_X *
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ dQ_Y -
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ dQ_Y *
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ dQ_X) *
              InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.plusSector BT.Γ BT.Q) -
          Matrix.trace
            (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ BT.Q *
              (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ dQ_X *
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ dQ_Y -
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ dQ_Y *
                InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ dQ_X) *
              InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.minusSector BT.Γ BT.Q)) := by
  have hcr := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_kubo_pair_positive
    hp (chiralFeature T A B j) A_obs hunbiased
  have hkf := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_bismut_peirce_family_index_curvature
    (toBismutTriple T) dQ_X dQ_Y dD_X dD_Y hdQX hdQY hvarLX hvarRX hvarLY hvarRY hΓdDX hΓdDY
  exact ⟨hcr, hkf⟩

end Cluster1_BismutSouriauDrazin

/-! ## Cluster 2: `ModularDrazinApplicationsBridge` & `GrandCanonicalSouriauMetric` -/

section Cluster2_ModularGrandCanonical

/-- Align `PolarizedChiralCurvatureGram.gramForm`, `kubo_pair_drazin`, and
`ModularDrazinApplicationsBridge.bkmKernel` + `bkm_cramer_rao_bound` on `synthesis F v`. -/
theorem synthesis_bkmKernel_cramer_rao {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) (A_obs : Matrix ι ι ℝ)
    (hunbiased : ∑ ij : ι × ι, synthesis F v ij.1 ij.2 * A_obs ij.1 ij.2 = 1) :
    (∀ i j, gram p F i j =
      ∑ m : FaithfulModularDrazin.Mode ι, FiniteTomitaKuboMori.flatten (F i) m *
        ((FaithfulModularDrazin.rightWeight p * ((FaithfulModularDrazin.generatorDrazin p).inverse *
          (FaithfulModularDrazin.delta p - 1) + (FaithfulModularDrazin.generatorDrazin p).radical)) *ᵥ
            FiniteTomitaKuboMori.flatten (F j)) m) ∧
    (0 < gramForm p F v v ∧
      gramForm p F v v =
        ∑ m : ι × ι,
          ModularDrazinApplicationsBridge.bkmKernel p p m * (synthesis F v m.1 m.2) ^ 2 ∧
      1 ≤ gramForm p F v v *
        (∑ m : ι × ι,
          (ModularDrazinApplicationsBridge.bkmKernel p p m)⁻¹ * (A_obs m.1 m.2) ^ 2)) := by
  have hcr := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_kubo_pair_positive
    hp (synthesis F v) A_obs hunbiased
  refine ⟨fun i j => kubo_pair_drazin p (F i) (F j), hcr.2⟩

/-- Lift `PrimeCavityEnsembleLegendre.CavityEnsemble` prime modes to diagonal
observables weighted by prime thermal susceptibility `primeCavityGeneratorDensity`,
identifying `GrandCanonicalSouriauMetric.directionalHessian` with `kubo_diagonal_pair`
and `gramForm` (and connecting `directional_hessian_nonneg`/`pos_of_active` with
`gram_nonnegative`/`gram_strict`). -/
theorem grandCanonical_hessian_eq_kubo_diagonal_and_gram
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β ν : ℝ}
    (hadm : GrandCanonicalSouriauMetric.admissible P β ν)
    (a b : ℝ) :
    let primes := P.primes
    let ρ : primes → ℝ := fun p =>
      PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p.1
        (GrandCanonicalSouriauMetric.effective p.1 β ν)
    let S_obs : Matrix primes primes ℝ :=
      Matrix.diagonal fun p => GrandCanonicalSouriauMetric.slope p.1 a b
    let F_ray : Fin 1 → Matrix primes primes ℝ := fun _ => S_obs
    (∀ p : primes, 0 < ρ p) ∧
    FiniteTomitaKuboMori.kuboPair ρ S_obs S_obs =
      GrandCanonicalSouriauMetric.directionalHessian P β ν a b ∧
    gramForm ρ F_ray (fun _ => 1) (fun _ => 1) =
      GrandCanonicalSouriauMetric.directionalHessian P β ν a b ∧
    GrandCanonicalSouriauMetric.directionalHessian P β ν a b =
      ∑ p ∈ P.primes,
        ((InfoGeometry.Modular.dexpInv
            (GrandCanonicalSouriauMetric.effective p β ν * Real.log p) *
          InfoGeometry.Modular.todd
            (GrandCanonicalSouriauMetric.effective p β ν * Real.log p)) /
          (GrandCanonicalSouriauMetric.effective p β ν) ^ 2) *
        (GrandCanonicalSouriauMetric.slope p a b) ^ 2 ∧
    (0 ≤ gramForm ρ F_ray (fun _ => 1) (fun _ => 1) ∧
      0 ≤ GrandCanonicalSouriauMetric.directionalHessian P β ν a b) ∧
    (∀ p ∈ P.primes, GrandCanonicalSouriauMetric.slope p a b ≠ 0 →
      0 < gramForm ρ F_ray (fun _ => 1) (fun _ => 1) ∧
        0 < GrandCanonicalSouriauMetric.directionalHessian P β ν a b) := by
  intro primes ρ S_obs F_ray
  have hρ : ∀ p : primes, 0 < ρ p := fun p =>
    (PrimeDrumScatteringAndConvexGenerator.primeCavityFirstDeriv_hasDerivAt
      (P.prime_gt_one p.2) (hadm p.1 p.2)).2
  have hkubo : FiniteTomitaKuboMori.kuboPair ρ S_obs S_obs =
      GrandCanonicalSouriauMetric.directionalHessian P β ν a b := by
    rw [FiniteTomitaKuboMori.kubo_diagonal_pair]
    unfold GrandCanonicalSouriauMetric.directionalHessian
    have hsum :
        (∑ p : primes,
          ρ p * GrandCanonicalSouriauMetric.slope p.1 a b *
            GrandCanonicalSouriauMetric.slope p.1 a b) =
        ∑ p ∈ P.primes,
          PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p
            (GrandCanonicalSouriauMetric.effective p β ν) *
            (GrandCanonicalSouriauMetric.slope p a b) ^ 2 := by
      rw [← Finset.sum_coe_sort P.primes (fun p =>
        PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p
            (GrandCanonicalSouriauMetric.effective p β ν) *
          (GrandCanonicalSouriauMetric.slope p a b) ^ 2)]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [ρ]
      rw [mul_assoc, sq]
    exact hsum
  have hgram_eq : gramForm ρ F_ray (fun _ => 1) (fun _ => 1) =
      FiniteTomitaKuboMori.kuboPair ρ S_obs S_obs := by
    unfold gramForm synthesis
    simp [F_ray]
  have hgram_hess : gramForm ρ F_ray (fun _ => 1) (fun _ => 1) =
      GrandCanonicalSouriauMetric.directionalHessian P β ν a b :=
    hgram_eq.trans hkubo
  have hbt := SouriauDrazinExprelBismutBridge.grandCanonical_directionalHessian_bernoulli_todd
    P hadm a b
  have hnn_gram : 0 ≤ gramForm ρ F_ray (fun _ => 1) (fun _ => 1) :=
    gram_nonnegative ρ hρ F_ray (fun _ => 1)
  have hnn_hess : 0 ≤ GrandCanonicalSouriauMetric.directionalHessian P β ν a b :=
    GrandCanonicalSouriauMetric.directional_hessian_nonneg P hadm a b
  have hstrict : ∀ p ∈ P.primes, GrandCanonicalSouriauMetric.slope p a b ≠ 0 →
      0 < gramForm ρ F_ray (fun _ => 1) (fun _ => 1) ∧
        0 < GrandCanonicalSouriauMetric.directionalHessian P β ν a b := by
    intro p hp hsp
    have hinj : Function.Injective (synthesis F_ray) := by
      intro v₁ v₂ hv
      have hp_diag := congrFun (congrFun hv ⟨p, hp⟩) ⟨p, hp⟩
      simp only [synthesis, Fintype.sum_unique, Fin.default_eq_zero, F_ray, S_obs,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq] at hp_diag
      have hv0 : v₁ 0 = v₂ 0 := mul_right_cancel₀ hsp hp_diag
      funext i
      fin_cases i
      exact hv0
    have hv1 : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      exact one_ne_zero h00
    exact ⟨gram_strict ρ hρ F_ray hinj _ hv1,
      GrandCanonicalSouriauMetric.directional_hessian_pos_of_active P hadm a b hp hsp⟩
  exact ⟨hρ, hkubo, hgram_hess, hbt, ⟨hnn_gram, hnn_hess⟩, hstrict⟩

end Cluster2_ModularGrandCanonical

/-! ## Cluster 3: `LivsicWignerSmithGramBridge`, `RelativeBirmanKreinSchurBerezinian`, & `SpectralErlangenResolventBerezinian` -/

section Cluster3_LivsicBerezinianErlangen

/-- Pair Wigner–Smith Gram positivity (`LivsicWignerSmithGramBridge`) with
`PolarizedChiralCurvatureGram.gram_nonnegative` vs involution-twisted
`OperatorWeightedWeilPositivity.operator_weil_positivity_iff_features`
and `reflected_pair_negative`. -/
theorem wignerSmith_vs_operatorWeil_positivity
    {nP nQ ι I : Type*}
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ)
    (hR_right : LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * Rplus = 1)
    (vC : nP → ℂ)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (vR : I → ℝ)
    (σ : I → I) (hσ : Function.Involutive σ) :
    (LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε =
        ((2 * ε : ℝ) : ℂ) • ((Rplus * W)ᴴ * (Rplus * W)) ∧
      0 ≤ (∑ a : nP, star (vC a) *
        ((LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε).mulVec vC) a).re ∧
      0 ≤ gramForm p F vR vR) ∧
    ((∀ w, 0 ≤ operatorWeil p F σ w) ↔ ∀ i, F (σ i) = F i) ∧
    (∀ i, F i ≠ F (σ i) → operatorWeil p F σ (basisVector i - basisVector (σ i)) < 0) :=
  ⟨⟨LivsicWignerSmithGramBridge.wignerSmithMatrix_eq_gram hHQ W ε E hR_right,
    (LivsicWignerSmithGramBridge.wignerSmithMatrix_quadratic_nonneg hHQ W hε E hR_right vC).1,
    gram_nonnegative p hp F vR⟩,
   operator_weil_positivity_iff_features p hp F σ hσ,
   fun i hne => reflected_pair_negative p hp F σ hσ i hne⟩

/-- Bridge `RelativeBirmanKrein.coupledPeirceH`, `relativeBerezinian`, `peirce_moment_laws`,
and `SpectralErlangenResolventBerezinian.berezinian` / `graded_spectral_berezinian_resolvent_correspondence`
with `ChiralHodgeDrazinBerezinianLocalIndex.partner_berezinian` / `local_index_resolvent`,
`ChiralHodgeDrazinTriple.peirceCurvature`, and `PolarizedPinFamily.strictFactor` / `bundleCore`. -/
theorem relativeBerezinian_chiral_local_index_peirce
    {p q : ℕ} {X J : Type*} [MulAction KleinPresentedGroup.KleinGroup X] [TopologicalSpace X]
    (T : ChiralHodgeDrazinTriple (Fin p ⊕ Fin q))
    (B : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin q) (Fin p) ℝ)
    (hΓ : T.Γ = ChiralHodgeIndexTrace.grading)
    (hD : T.D = Matrix.fromBlocks 0 B C 0)
    (z : ℝ) (hz : z ≠ 0)
    (CE : GradedSpectralResolvent.InverseCertificate (GradedSpectralResolvent.pencil (B * C) z))
    (CO : GradedSpectralResolvent.InverseCertificate (GradedSpectralResolvent.pencil (C * B) z))
    (zC : ℂ) (hzC : zC ≠ 0)
    (hzP : (zC • (1 : Matrix (Fin p) (Fin p) ℂ) - (B * C).map Complex.ofReal).det ≠ 0)
    (hzQ : (zC • (1 : Matrix (Fin q) (Fin q) ℂ) - (C * B).map Complex.ofReal).det ≠ 0)
    (T_Q : ChiralHodgeDrazinTriple (Fin p ⊕ Fin q))
    (hQ_block : T_Q.Q = Matrix.fromBlocks 0 0 0 1)
    (B₁ B₂ : Matrix (Fin p) (Fin q) ℝ) (C₁ C₂ : Matrix (Fin q) (Fin p) ℝ)
    (Fpin : PolarizedPinFamily X (Fin p) (Fin q))
    (atlas : KleinBerezinianVectorBundleCore.Atlas X J)
    (hc : indexParity (α := Fin p) (β := Fin q) *
      KleinPinMultiplierComparison.defect Fpin.E.multiplier = 0)
    (hcont : ∀ i j, ContinuousOn (atlas.transition (Fpin.strictFactor hc) i j)
      (atlas.baseSet i ∩ atlas.baseSet j)) :
    let H₀ := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH (B * C) (C * B)
    let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix (Fin p) (Fin p) ℝ) B₁ C₁ 0
    let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix (Fin p) (Fin p) ℝ) B₂ C₂ 0
    let Hdec := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
      (0 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin q) ℝ)
    let BerC := fun w : ℂ =>
      SpectralErlangenResolventBerezinian.berezinian
        (w • (1 : Matrix (Fin p) (Fin p) ℂ) - (B * C).map Complex.ofReal)
        (w • (1 : Matrix (Fin q) (Fin q) ℂ) - (C * B).map Complex.ofReal)
    T.hodgeLaplacian = H₀ ∧
    GradedSpectralResolvent.spectralBerezinian (B * C) (C * B) z = z ^ p / z ^ q ∧
    BerC zC = zC ^ p / zC ^ q ∧
    GradedSpectralResolvent.supertrace CE.inverse CO.inverse = z⁻¹ * (T.Γ * T.Q).trace ∧
    HasDerivAt BerC
      (BerC zC * SpectralErlangenResolventBerezinian.superTrace
        ((zC • (1 : Matrix (Fin p) (Fin p) ℂ) - (B * C).map Complex.ofReal)⁻¹)
        ((zC • (1 : Matrix (Fin q) (Fin q) ℂ) - (C * B).map Complex.ofReal)⁻¹)) zC ∧
    (InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
        (0 : Matrix (Fin p) (Fin p) ℝ) B C 0
        (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 (0 : Matrix (Fin q) (Fin q) ℝ) z =
      (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - T.D).det /
        (z ^ p * z ^ q)) ∧
    (T_Q.peirceCurvature H₁ H₂ = Matrix.fromBlocks 0 0 0 (C₂ * B₁ - C₁ * B₂) ∧
      Matrix.trace (H₁ - Hdec) = 0 ∧
      Matrix.trace (H₁ * H₁ - Hdec * Hdec) = 2 * Matrix.trace (B₁ * C₁)) ∧
    (∀ (g h : KleinPresentedGroup.KleinGroup) (x : X),
      (Fpin.strictFactor hc).factor g (h • x) * (Fpin.strictFactor hc).factor h x =
        (Fpin.strictFactor hc).factor (g * h) x) ∧
    (∀ i, (Fpin.bundleCore atlas hc hcont).baseSet i = atlas.baseSet i) := by
  intro H₀ H₁ H₂ Hdec BerC
  have hloc := chiral_hodge_drazin_berezinian_local_index_correspondence
    T B C hΓ hD 0 0 z hz CE CO
  have hBC_map : (B * C).map Complex.ofReal = B.map Complex.ofReal * C.map Complex.ofReal := by
    ext i k
    simp [Matrix.mul_apply]
  have hCB_map : (C * B).map Complex.ofReal = C.map Complex.ofReal * B.map Complex.ofReal := by
    ext i k
    simp [Matrix.mul_apply]
  have hBerC_val : BerC zC = zC ^ p / zC ^ q := by
    dsimp only [BerC]
    unfold SpectralErlangenResolventBerezinian.berezinian
    have hdetP : (zC • (1 : Matrix (Fin p) (Fin p) ℂ) - (B * C).map Complex.ofReal).det =
        zC ^ p * (1 - zC⁻¹ • ((B.map Complex.ofReal) * (C.map Complex.ofReal))).det := by
      have hsub : zC • (1 : Matrix (Fin p) (Fin p) ℂ) - (B * C).map Complex.ofReal =
          zC • (1 - zC⁻¹ • ((B * C).map Complex.ofReal)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hzC, one_smul]
      rw [hsub, Matrix.det_smul, Fintype.card_fin, hBC_map]
    have hdetQ : (zC • (1 : Matrix (Fin q) (Fin q) ℂ) - (C * B).map Complex.ofReal).det =
        zC ^ q * (1 - zC⁻¹ • ((C.map Complex.ofReal) * (B.map Complex.ofReal))).det := by
      have hsub : zC • (1 : Matrix (Fin q) (Fin q) ℂ) - (C * B).map Complex.ofReal =
          zC • (1 - zC⁻¹ • ((C * B).map Complex.ofReal)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hzC, one_smul]
      rw [hsub, Matrix.det_smul, Fintype.card_fin, hCB_map]
    have hwa :
        (1 - zC⁻¹ • ((B.map Complex.ofReal) * (C.map Complex.ofReal))).det =
          (1 - zC⁻¹ • ((C.map Complex.ofReal) * (B.map Complex.ofReal))).det := by
      simpa only [Matrix.smul_mul, Matrix.mul_smul] using
        Matrix.det_one_sub_mul_comm (zC⁻¹ • B.map Complex.ofReal) (C.map Complex.ofReal)
    rw [hdetP, hdetQ, hwa]
    have h1Q_ne : (1 - zC⁻¹ • ((C.map Complex.ofReal) * (B.map Complex.ofReal))).det ≠ 0 := by
      rw [hdetQ] at hzQ
      exact (mul_ne_zero_iff.mp hzQ).2
    field_simp [hzC, h1Q_ne]
  have hderivC := SpectralErlangenResolventBerezinian.graded_spectral_berezinian_resolvent_correspondence
    ((B * C).map Complex.ofReal) ((C * B).map Complex.ofReal) zC hzP hzQ
  have hrel_ber :
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
          (0 : Matrix (Fin p) (Fin p) ℝ) B C 0
          (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 (0 : Matrix (Fin q) (Fin q) ℝ) z =
        (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - T.D).det /
          (z ^ p * z ^ q) := by
    unfold InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
      InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
    have hz0 : z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) -
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 (0 : Matrix (Fin q) (Fin q) ℝ) =
        Matrix.fromBlocks (z • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0
          (z • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    have hdet0 : (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) -
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (0 : Matrix (Fin q) (Fin q) ℝ)).det = z ^ p * z ^ q := by
      rw [hz0, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul,
        Matrix.det_one, Matrix.det_one, mul_one, mul_one, Fintype.card_fin, Fintype.card_fin]
    rw [hdet0, div_self (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hz)), div_one, hD]
  have hpeirce_curv :
      T_Q.peirceCurvature H₁ H₂ = Matrix.fromBlocks 0 0 0 (C₂ * B₁ - C₁ * B₂) := by
    rw [peirceCurvature_eq_neg_bismutPeirceCurvature]
    have hbm := SouriauDrazinExprelBismutBridge.bismutPeirceCurvature_block_and_moment_laws
      B₁ B₂ C₁ C₂
    rw [hQ_block]
    change -InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature
      (Matrix.fromBlocks 0 0 0 1) H₁ H₂ = _
    rw [hbm.1]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  have hm := InfoGeometry.Spectral.RelativeBirmanKrein.peirce_moment_laws
    (0 : Matrix (Fin p) (Fin p) ℝ) B₁ C₁ 0
  refine ⟨hloc.1, ?_, hBerC_val, hloc.2.2.1, hderivC.1, hrel_ber,
    ⟨hpeirce_curv, hm.2.1, hm.2.2⟩, (Fpin.strictFactor hc).product, fun _ => rfl⟩
  simpa only [Fintype.card_fin] using hloc.2.1

/-- Real orthogonal spectral flow `U(t) = exp(t J H)` from
`SpectralErlangenResolventBerezinian.real_orthogonal_spectral_flow_unitary`
induces `feature_transport` on `chiralFeature` and preserves `curvatureGram`
at every uniform faithful density `p = fun _ => c`. -/
theorem clifford_orthogonal_flow_curvatureGram_invariant
    {n : ℕ} {I : Type*} [Fintype I]
    (D : SpectralErlangenResolventBerezinian.CliffordModularData n) (t : ℝ)
    (T S : ChiralHodgeDrazinTriple (Fin n))
    (A B : Matrix (Fin n) (Fin n) ℝ) (j : I → ℕ)
    {c : ℝ} (hc : 0 < c) :
    let Umat := NormedSpace.exp (t • (D.J * D.H))
    have hU_left : Umatᵀ * Umat = 1 :=
      SpectralErlangenResolventBerezinian.real_orthogonal_spectral_flow_unitary D t
    have hdet : IsUnit Umat.det :=
      isUnit_iff_exists_inv.mpr
        ⟨Umatᵀ.det, by rw [mul_comm, ← Matrix.det_mul, hU_left, Matrix.det_one]⟩
    have hU_right : Umat * Umatᵀ = 1 := by
      have hTU : Umatᵀ = Umat⁻¹ := by
        calc
          Umatᵀ = Umatᵀ * (Umat * Umat⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (Umatᵀ * Umat) * Umat⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = Umat⁻¹ := by rw [hU_left, Matrix.one_mul]
      rw [hTU, Matrix.mul_nonsing_inv _ hdet]
    let Uunit : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨Umat, Umatᵀ, hU_right, hU_left⟩
    S.D = KleinEquivariantMaurerCartan.transport Uunit T.D →
    S.Q = KleinEquivariantMaurerCartan.transport Uunit T.Q →
    S.Γ = KleinEquivariantMaurerCartan.transport Uunit T.Γ →
    Umatᵀ * Umat = 1 ∧
      Umat * Umatᵀ = 1 ∧
      (∀ k, chiralFeature S (KleinEquivariantMaurerCartan.transport Uunit A)
          (KleinEquivariantMaurerCartan.transport Uunit B) k =
        KleinEquivariantMaurerCartan.transport Uunit (chiralFeature T A B k)) ∧
      curvatureGram (fun _ => c) S (KleinEquivariantMaurerCartan.transport Uunit A)
          (KleinEquivariantMaurerCartan.transport Uunit B) j =
        curvatureGram (fun _ => c) T A B j ∧
      (∀ v : I → ℝ,
        0 ≤ gramForm (fun _ => c)
          (fun i => chiralFeature S (KleinEquivariantMaurerCartan.transport Uunit A)
            (KleinEquivariantMaurerCartan.transport Uunit B) (j i)) v v) := by
  intro Umat hU_left hdet hU_right Uunit hD hQ hΓ
  have htr_hs : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      FiniteTomitaKuboMori.hsPair
          (KleinEquivariantMaurerCartan.transport Uunit X)
          (KleinEquivariantMaurerCartan.transport Uunit Y) =
        FiniteTomitaKuboMori.hsPair X Y := by
    intro X Y
    have hhs_tr : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
        FiniteTomitaKuboMori.hsPair M N = (Mᵀ * N).trace := by
      intro M N
      unfold FiniteTomitaKuboMori.hsPair
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.diag, Matrix.mul_apply]
    rw [hhs_tr, hhs_tr]
    have hTX : (KleinEquivariantMaurerCartan.transport Uunit X)ᵀ =
        Umatᵀ * Xᵀ * Umat := by
      change (Umatᵀ * X * Umat)ᵀ = Umatᵀ * Xᵀ * Umat
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hTY : KleinEquivariantMaurerCartan.transport Uunit Y = Umatᵀ * Y * Umat := rfl
    rw [hTX, hTY]
    have hprod : (Umatᵀ * Xᵀ * Umat) * (Umatᵀ * Y * Umat) =
        Umatᵀ * (Xᵀ * Y) * Umat := by
      calc
        (Umatᵀ * Xᵀ * Umat) * (Umatᵀ * Y * Umat)
            = Umatᵀ * Xᵀ * (Umat * Umatᵀ) * Y * Umat := by simp only [Matrix.mul_assoc]
        _ = Umatᵀ * (Xᵀ * Y) * Umat := by
            rw [hU_right, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (Umatᵀ * (Xᵀ * Y)) Umat, ← Matrix.mul_assoc, hU_right,
      Matrix.one_mul]
  have hkubo_unif : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      FiniteTomitaKuboMori.kuboPair (fun _ : Fin n => c) X Y =
        c * FiniteTomitaKuboMori.hsPair X Y := by
    intro X Y
    unfold FiniteTomitaKuboMori.kuboPair FiniteTomitaKuboMori.hsPair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [FiniteTomitaKuboMori.kuboAction, Matrix.of_apply,
      ModularLogarithmicMean.logMean_same]
    have hsc : X ij.1 ij.2 * (c * Y ij.1 ij.2) = c * (X ij.1 ij.2 * Y ij.1 ij.2) := by ring
    exact hsc
  have hfeat : ∀ k, chiralFeature S (KleinEquivariantMaurerCartan.transport Uunit A)
      (KleinEquivariantMaurerCartan.transport Uunit B) k =
    KleinEquivariantMaurerCartan.transport Uunit (chiralFeature T A B k) :=
    fun k => feature_transport T S Uunit A B hD hQ hΓ k
  have hgram :
      curvatureGram (fun _ => c) S (KleinEquivariantMaurerCartan.transport Uunit A)
          (KleinEquivariantMaurerCartan.transport Uunit B) j =
        curvatureGram (fun _ => c) T A B j := by
    unfold curvatureGram InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram
    ext a b
    simp only [Matrix.of_apply, hfeat, hkubo_unif, htr_hs]
  have hnonneg : ∀ v : I → ℝ,
      0 ≤ gramForm (fun _ => c)
        (fun i => chiralFeature S (KleinEquivariantMaurerCartan.transport Uunit A)
          (KleinEquivariantMaurerCartan.transport Uunit B) (j i)) v v :=
    fun v => gram_nonnegative (fun _ => c) (fun _ => hc) _ v
  exact ⟨hU_left, hU_right, hfeat, hgram, hnonneg⟩

end Cluster3_LivsicBerezinianErlangen

/-! ## Cluster 4: `FiveGeneralizationsSynthesis`, `SpectralBirmanKreinLivsicErlangenBridge`, & `UnifiedSevenModuleTheoryBridge` -/

section Cluster4_FiveGenSpectralUnified

/-- Pin anomaly class matching `PolarizedPinFamily` (`indexParity * defect = 0` ↔
`FiveGeneralizationsSynthesis.pinAnomalyClass = 0` ↔ `CliffordPinGradedAnomaly.gradedAnomaly = 0`),
gating when `strictFactor` and `bundleCore` exist over `StrictFactor.BaseQuot`. -/
theorem polarizedPinFamily_anomaly_matches_fiveGen
    {X α β J : Type*} [MulAction KleinPresentedGroup.KleinGroup X] [TopologicalSpace X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : PolarizedPinFamily X α β)
    (atlas : KleinBerezinianVectorBundleCore.Atlas X J) :
    let c := KleinPinMultiplierComparison.defect F.E.multiplier
    (indexParity (α := α) (β := β) * c = 0 ↔
      FiveGeneralizationsSynthesis.pinAnomalyClass (Fintype.card α) (Fintype.card β) c c = 0) ∧
    (FiveGeneralizationsSynthesis.pinAnomalyClass (Fintype.card α) (Fintype.card β) c c = 0 ↔
      CliffordPinGradedAnomaly.gradedAnomaly (Fintype.card α) (Fintype.card β) c c = 0) ∧
    (∀ hc : indexParity (α := α) (β := β) * c = 0,
      (∀ (g h : KleinPresentedGroup.KleinGroup) (x : X),
        (F.strictFactor hc).factor g (h • x) * (F.strictFactor hc).factor h x =
          (F.strictFactor hc).factor (g * h) x) ∧
      (∀ hcont : ∀ i j, ContinuousOn (atlas.transition (F.strictFactor hc) i j)
          (atlas.baseSet i ∩ atlas.baseSet j),
        ∀ i, (F.bundleCore atlas hc hcont).baseSet i = atlas.baseSet i)) := by
  intro c
  have h1 :
      indexParity (α := α) (β := β) * c = 0 ↔
        FiveGeneralizationsSynthesis.pinAnomalyClass (Fintype.card α) (Fintype.card β) c c = 0 := by
    unfold indexParity FiveGeneralizationsSynthesis.pinAnomalyClass
    rw [sub_mul]
  have h2 :=
    (SpectralBirmanKreinLivsicErlangenBridge.lane4_gradedAnomaly_iff_pinAnomalyClass
      (Fintype.card α) (Fintype.card β) c c).symm
  refine ⟨h1, h2, fun hc => ⟨(F.strictFactor hc).product, fun _ _ => rfl⟩⟩

/-- Concrete Pin anomaly cancellation for `jordanPolarizedPinFamily`. -/
theorem jordanPolarizedPinFamily_anomaly_zero :
    let c := KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier
    indexParity (α := Fin 1) (β := Fin 1) * c = 0 ∧
      FiveGeneralizationsSynthesis.pinAnomalyClass
        (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) c c = 0 ∧
      CliffordPinGradedAnomaly.gradedAnomaly
        (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) c c = 0 := by
  intro c
  have hidx : indexParity (α := Fin 1) (β := Fin 1) * c = 0 := by
    simp [indexParity]
  have hpin := (FiveGeneralizationsSynthesis.pinAnomaly_equal_parity_cancels
    (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) c rfl)
  have hgrad := (SpectralBirmanKreinLivsicErlangenBridge.lane4_gradedAnomaly_iff_pinAnomalyClass
    (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) c c).mpr hpin
  exact ⟨hidx, hpin, hgrad⟩

/-- Connect `FiveGeneralizationsSynthesis.weil_gram_convolution_nonneg`,
`SpectralBirmanKreinLivsicErlangenBridge.galoisProjectedPrimitive_weil_and_conditional_RH`,
and `lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse` with
`operator_critical_line_criterion` and `polarized_chiral_curvature_weil_positive_realization`. -/
theorem weil_gram_positive_metric_and_polarized_critical_line
    {G : Type*} [Group G] [Fintype G] {d dH N : ℕ}
    (ρG : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (u : Fin d → ℂ) (wN : Fin N → ℝ) (hwN : ∀ k, 0 ≤ wN k) (loc : Fin N → ℝ)
    (fG : Fin d → ℂ)
    {qR : ℝ} (hqR : 1 < qR)
    (Hmetric Fmat : Matrix (Fin dH) (Fin dH) ℂ) (hHmetric : Hmetric.PosDef)
    (hFmat : Fmatᴴ * Hmetric * Fmat = (qR : ℂ) • Hmetric) (fvec : Fin dH → ℂ)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin dH → ℂ, v ≠ 0 ∧ Fmat *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v)
    {X ι I Test : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [MulAction KleinPresentedGroup.KleinGroup X]
    (F : PolarizedFamily X ι) (q : KleinGlobalBerezinianDescent.StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ)
    (hsep : ∀ i, σ i ≠ i → F.descendedFeature q (j (σ i)) ≠ F.descendedFeature q (j i))
    (ρ : I → ℂ) (hinj : Function.Injective ρ)
    (hr : ∀ i, ρ (σ i) = 1 - star (ρ i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval)
    (test : Test → ℝ → ℝ) (arch pole : Test → ℝ)
    (hformula : ∀ t, arch t + pole t + WeilPrimeDistribution.primeTerm (test t) =
      F.descendedWeil q j σ (eval t)) :
    (0 ≤ (star fG ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρG *ᵥ fG)).re ∧
      ConvexOn ℝ Set.univ (FiveGeneralizationsSynthesis.galoisProjectedPrimitive ρG u wN loc) ∧
      0 ≤ (star fvec ⬝ᵥ (Hmetric *ᵥ fvec)).re ∧
      _root_.RiemannHypothesis ∧
      (∀ rζ : ℂ, riemannZeta rζ = 0 →
        (¬ ∃ n : ℕ, rζ = -2 * ((n : ℂ) + 1)) → rζ ≠ 1 → rζ.re = 1 / 2)) ∧
    ((∀ v, 0 ≤ operatorWeil (F.descendedDensity q) (fun i => F.descendedFeature q (j i)) σ v) ↔
      ∀ i, F.descendedFeature q (j (σ i)) = F.descendedFeature q (j i)) ∧
    ((∀ t, 0 ≤ arch t + pole t + WeilPrimeDistribution.primeTerm (test t)) ↔
      ∀ i, (ρ i).re = 1 / 2) := by
  have hweyl_pos :=
    (GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant ρG).1.posSemidef
  have hweil_G := FiveGeneralizationsSynthesis.weil_gram_convolution_nonneg _ hweyl_pos fG
  have hconv := FiveGeneralizationsSynthesis.convexOn_galoisProjectedPrimitive ρG u wN hwN loc
  have hRH :=
    SpectralBirmanKreinLivsicErlangenBridge.lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse
      hqR Hmetric Fmat hHmetric hFmat fvec realization
  have hfeat := operator_weil_positivity_iff_features (F.descendedDensity q)
    (F.descended_density_positive q) (fun i => F.descendedFeature q (j i)) σ hσ
  have hreal := F.polarized_chiral_curvature_weil_positive_realization
    q j σ hσ hsep ρ hinj hr eval hs test arch pole hformula
  exact ⟨⟨hweil_G, hconv, hRH.1, hRH.2.1, fun rζ hz htriv h1 => (hRH.2.2 rζ hz htriv h1).1⟩,
    hfeat, hreal⟩

/-- **Master Cross-Theory Synthesis Theorem (`polarized_chiral_weil_seven_module_synthesis`)**:
Unites `UnifiedSevenModuleTheoryBridge.unified_structural_witnesses`, the explicit 5D
Jordan-Dirac witness (`K = diag(1/5, 1/5, 1/5, 0)`, `2/5`, `-2/5`, collapsed Weil
nonnegativity), `curvatureGram_swap`, `operator_weil_positivity_iff_features`,
`PolarizedFamily.descended_weil_iff`, `PolarizedFamily.polarized_chiral_curvature_weil_positive_realization`,
and representative invariants from all four bridge clusters across the 10 target modules. -/
theorem polarized_chiral_weil_seven_module_synthesis
    (mHN : ℕ) (tFlow : ℝ) (sHN : ℂ)
    {X ι I I' Test : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [MulAction KleinPresentedGroup.KleinGroup X]
    (F : PolarizedFamily X ι) (q : KleinGlobalBerezinianDescent.StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ)
    (hsep : ∀ i, σ i ≠ i → F.descendedFeature q (j (σ i)) ≠ F.descendedFeature q (j i))
    (ρ : I → ℂ) (hinj : Function.Injective ρ)
    (hr : ∀ i, ρ (σ i) = 1 - star (ρ i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval)
    (test : Test → ℝ → ℝ) (arch pole : Test → ℝ)
    (hformula : ∀ t, arch t + pole t + WeilPrimeDistribution.primeTerm (test t) =
      F.descendedWeil q j σ (eval t))
    (p' : ι → ℝ) (hp' : ∀ i, 0 < p' i) (T' : ChiralHodgeDrazinTriple ι)
    (A' B' : Matrix ι ι ℝ) (j' : I' → ℕ)
    (Fobs : I → Matrix ι ι ℝ)
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β ν : ℝ}
    (hadm : GrandCanonicalSouriauMetric.admissible P β ν) (a b : ℝ)
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ)
    (hR_right : LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * Rplus = 1)
    (vC : nP → ℂ) :
    -- (1) Seven-Module Joint Structural Witnesses (T16/T17)
    ((UnifiedSevenModuleTheoryBridge.unifiedNoncommR1 *
        UnifiedSevenModuleTheoryBridge.unifiedNoncommR2 ≠
      UnifiedSevenModuleTheoryBridge.unifiedNoncommR2 *
        UnifiedSevenModuleTheoryBridge.unifiedNoncommR1) ∧
      (UnifiedSevenModuleTheoryBridge.unifiedNoncommC1 *
        UnifiedSevenModuleTheoryBridge.unifiedNoncommC2 ≠
      UnifiedSevenModuleTheoryBridge.unifiedNoncommC2 *
        UnifiedSevenModuleTheoryBridge.unifiedNoncommC1) ∧
      (∀ c : ℝ, SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.H ≠
        c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      (SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0 *
          SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 ≠
        SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 *
          SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0) ∧
      (Matrix.trace ((InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Γ *
          (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Q) = 1 ∧
        Matrix.trace (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).N_Δ = 0) ∧
      (Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN)).Γ *
            NormedSpace.exp ((-sHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN)).Δ)) = 0 ∧
        Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN + 1)).Γ *
            NormedSpace.exp ((-sHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN + 1)).Δ)) = 1)) ∧
    -- (2) Explicit 5D Jordan-Dirac Witness (K = diag(1/5, 1/5, 1/5, 0), 2/5, -2/5, collapsed ≥ 0)
    ((fun k : Fin 4 => chiralCurvatureMoment triple A B k.1) = ![0, 0, 1, 0] ∧
      curvatureGram jordanUniformDensity triple A B Fin.val =
        Matrix.diagonal ![(1 / 5 : ℝ), 1 / 5, 1 / 5, 0] ∧
      gramForm jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec = 2 / 5 ∧
      operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap jordanTestVec = -2 / 5 ∧
      (∀ w : Fin 2 → ℝ,
        0 ≤ operatorWeil jordanUniformDensity
          (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap w)) ∧
    -- (3) Polarized Chiral Curvature–Weil Core & Descended Realization
    (curvatureGram p' T' B' A' j' = curvatureGram p' T' A' B' j' ∧
      ((∀ v, 0 ≤ operatorWeil p' Fobs σ v) ↔ ∀ i, Fobs (σ i) = Fobs i) ∧
      ((∀ v, 0 ≤ F.descendedWeil q j σ v) ↔
        ∀ i, F.descendedFeature q (j (σ i)) = F.descendedFeature q (j i)) ∧
      ((∀ t, 0 ≤ arch t + pole t + WeilPrimeDistribution.primeTerm (test t)) ↔
        ∀ i, (ρ i).re = 1 / 2)) ∧
    -- (4) Four-Cluster Cross-Module Synthesis
    (T'.peirceCurvature A' B' =
        -InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T'.Q A' B' ∧
      (toBismutTriple T').Q = T'.Q ∧
      0 ≤ GrandCanonicalSouriauMetric.directionalHessian P β ν a b ∧
      0 ≤ (∑ x : nP, star (vC x) *
        ((LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε).mulVec vC) x).re ∧
      indexParity (α := Fin 1) (β := Fin 1) *
        KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier = 0 ∧
      FiveGeneralizationsSynthesis.pinAnomalyClass (Fintype.card (Fin 1)) (Fintype.card (Fin 1))
        (KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier)
        (KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier) = 0 ∧
      CliffordPinGradedAnomaly.gradedAnomaly (Fintype.card (Fin 1)) (Fintype.card (Fin 1))
        (KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier)
        (KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier) = 0) := by
  have hwit := UnifiedSevenModuleTheoryBridge.unified_structural_witnesses mHN tFlow sHN
  have hswap := curvatureGram_swap p' T' A' B' j'
  have hweil_iff := operator_weil_positivity_iff_features p' hp' Fobs σ hσ
  have hdesc_iff := F.descended_weil_iff q j σ hσ
  have hreal := F.polarized_chiral_curvature_weil_positive_realization
    q j σ hσ hsep ρ hinj hr eval hs test arch pole hformula
  have hpeirce := peirceCurvature_eq_neg_bismutPeirceCurvature T' A' B'
  have hgc := (grandCanonical_hessian_eq_kubo_diagonal_and_gram P hadm a b).2.2.2.2.1.2
  have hws := (wignerSmith_vs_operatorWeil_positivity hHQ W hε E hR_right vC p' hp'
    Fobs (fun _ => 0) σ hσ).1.2.1
  have hpin := jordanPolarizedPinFamily_anomaly_zero
  exact ⟨⟨hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.1, hwit.2.2.2.2.2.1, hwit.2.2.2.2.2.2.1⟩,
    ⟨jordan_signed_moments, jordan_bkm_gram_eq_diag, jordan_even_ordinary_gram_eq,
      jordan_even_operator_weil_eq, jordan_collapsed_weil_nonneg⟩,
    ⟨hswap, hweil_iff, hdesc_iff, hreal⟩,
    ⟨hpeirce, rfl, hgc, hws, hpin.1, hpin.2.1, hpin.2.2⟩⟩

end Cluster4_FiveGenSpectralUnified

end InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge

end
