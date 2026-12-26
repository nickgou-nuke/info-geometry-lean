/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
import InfoGeometry.Physics.ChiralHodgeDiracDrazin
import InfoGeometry.Physics.ChiralHodgePeircePerturbationBridge
import InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge
import InfoGeometry.Physics.ExceptionalPointChiralCavity
import InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
import InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
import InfoGeometry.Physics.MetricGramCongruence
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Physics.PrimeOperatorCurvatureJet

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.BismutExprelPeirceGramBridge

open scoped BigOperators
open Matrix

/-! ## Section 1: Dirac–Drazin Adapters & Chiral Block Splitting -/

/-- Adapter from a real `ChiralHodgeDrazinTriple ι` (from `ChiralHodgeDiracDrazinBerezinianBridge`)
    to `BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℝ`, with nilpotency index `T.k + 1`. -/
def tripleToBismutTriple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι) :
    BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℝ where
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
    have hD_anti : T.Γ * (T.d + T.δ) = -((T.d + T.δ) * T.Γ) := T.Γ_anticomm_D
    have hD_anti' : (T.d + T.δ) * T.Γ = -(T.Γ * (T.d + T.δ)) := by
      rw [hD_anti, neg_neg]
    have hΓP : T.Γ * T.P = T.P * T.Γ := T.Γ_comm_P.eq
    have hDD_comm : (T.d + T.δ) * T.D_D.inverse = T.D_D.inverse * (T.d + T.δ) :=
      T.D_D.commute
    have hrefl : T.D_D.inverse * (T.d + T.δ) * T.D_D.inverse = T.D_D.inverse :=
      T.D_D.reflexive
    have hPD : T.P = T.D_D.inverse * (T.d + T.δ) := by
      change (T.d + T.δ) * T.D_D.inverse = T.D_D.inverse * (T.d + T.δ)
      exact hDD_comm
    have hP_def : T.P = (T.d + T.δ) * T.D_D.inverse := rfl
    calc
      T.Γ * T.D_D.inverse
          = T.Γ * (T.D_D.inverse * (T.d + T.δ) * T.D_D.inverse) := by rw [hrefl]
      _ = (T.Γ * T.P) * T.D_D.inverse := by rw [← hPD, mul_assoc]
      _ = (T.P * T.Γ) * T.D_D.inverse := by rw [hΓP]
      _ = T.D_D.inverse * ((T.d + T.δ) * T.Γ) * T.D_D.inverse := by
            rw [hPD]; noncomm_ring
      _ = T.D_D.inverse * (-(T.Γ * (T.d + T.δ))) * T.D_D.inverse := by rw [hD_anti']
      _ = -(T.D_D.inverse * (T.Γ * T.P)) := by rw [hP_def]; noncomm_ring
      _ = -(T.D_D.inverse * (T.P * T.Γ)) := by rw [hΓP]
      _ = -((T.D_D.inverse * (T.d + T.δ) * T.D_D.inverse) * T.Γ) := by
            rw [hP_def]; noncomm_ring
      _ = -T.D_D.inverse * T.Γ := by rw [hrefl, neg_mul]
  comm_D_D := T.D_D.commute
  reflexive_D_D := T.D_D.reflexive
  nilpotent_radical := by
    change T.N ^ (T.k + 1) = 0
    have hN_comm : T.N = T.Q * (T.d + T.δ) := by
      unfold ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.N
        ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.Q
      exact T.D_D.radical_commutes.eq
    calc
      T.N ^ (T.k + 1) = T.N ^ T.k * T.N := pow_succ T.N T.k
      _ = T.N ^ T.k * (T.Q * (T.d + T.δ)) := by rw [hN_comm]
      _ = (T.N ^ T.k * T.Q) * (T.d + T.δ) := (mul_assoc _ _ _).symm
      _ = 0 * (T.d + T.δ) := by rw [T.radical_power_truncation T.k le_rfl]
      _ = 0 := zero_mul _

/-- Bridge 1: Unifies `BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple`,
    `ChiralHodgeDiracDrazin` (`DiracDrazinData`, `chiralPlus`, `chiralMinus`,
    `mckeanSinger_hodgeLaplacian_supertrace_zero`, `chiralDirac_schur_det`),
    `ChiralBernoulliToddSuperconnectionBridge.supertrace_radical_pos_pow_zero`,
    `ExceptionalPointChiralCavity.hnDiracEP`, and `PrimeOperatorCurvatureJet`
    truncation/stability. -/
theorem toDiracDrazinData_and_chiralSplit
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple n ℝ)
    (T_C : BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple n ℂ)
    (T_bt : ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazinTriple n ℂ)
    (Ω : Matrix n n ℂ) (a : ℕ → ℂ) (kEP : ℕ) :
    let dData : ChiralHodgeDiracDrazin.DiracDrazinData T.D :=
      ⟨T.D_D, T.k, T.comm_D_D, T.reflexive_D_D, T.nilpotent_radical⟩
    ChiralHodgeDiracDrazin.chiralPlus T.Γ * T.D * ChiralHodgeDiracDrazin.chiralPlus T.Γ = 0 ∧
      ChiralHodgeDiracDrazin.chiralMinus T.Γ * T.D * ChiralHodgeDiracDrazin.chiralMinus T.Γ = 0 ∧
      Matrix.trace (T.Γ * (T.D * T.D)) = 0 ∧
      (dData.P = T.P ∧ dData.Q = T.Q) ∧
      (∀ m : ℕ, 1 ≤ m → Matrix.trace (T_bt.Γ * (T_bt.N ^ m) * T_bt.Q) = 0) ∧
      ExceptionalPointChiralCavity.hnDiracEP kEP ^ kEP = 0 ∧
      (∀ j r : ℕ, T_C.k ≤ j →
        PrimeOperatorCurvatureJet.jetFeature T_C.Γ Ω T_C.N T_C.Q j = 0 ∧
        PrimeOperatorCurvatureJet.jetSynthesis T_C.Γ Ω T_C.N T_C.Q a (T_C.k + r) =
          PrimeOperatorCurvatureJet.jetSynthesis T_C.Γ Ω T_C.N T_C.Q a T_C.k) := by
  intro dData
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact ChiralHodgeDiracDrazin.chiralPlus_diag_zero T.Γ_sq T.Γ_anti_D
  · exact ChiralHodgeDiracDrazin.chiralMinus_diag_zero T.Γ_sq T.Γ_anti_D
  · exact ChiralHodgeDiracDrazin.mckeanSinger_hodgeLaplacian_supertrace_zero T.Γ T.D T.Γ_anti_D
  · intro m hm
    exact ChiralBernoulliToddSuperconnectionBridge.supertrace_radical_pos_pow_zero T_bt m hm
  · exact ExceptionalPointChiralCavity.hnDiracEP_pow_k_zero kEP
  · intro j r hj
    refine ⟨?_, ?_⟩
    · exact PrimeOperatorCurvatureJet.jetFeature_truncates
        T_C.Γ Ω T_C.N T_C.Q T_C.k j T_C.nilpotent_N hj
    · exact PrimeOperatorCurvatureJet.jetSynthesis_stable
        T_C.Γ Ω T_C.N T_C.Q a T_C.k T_C.nilpotent_N r

/-- Chiral Schur–Sylvester determinant bridge for off-diagonal block Dirac operators
    paired with McKean–Singer Laplacian supertrace vanishing. -/
theorem chiralDirac_schur_and_supertrace_bridge
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (B : Matrix nP nM ℝ) (C : Matrix nM nP ℝ) {z : ℝ} (hz : z ≠ 0) :
    let Γ : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ := Matrix.fromBlocks 1 0 0 (-1)
    let D : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ := Matrix.fromBlocks 0 B C 0
    Γ * Γ = 1 ∧
      Γ * D = -D * Γ ∧
      Matrix.trace (Γ * (D * D)) = 0 ∧
      Matrix.det (z • (1 : Matrix nP nP ℝ)) *
          Matrix.det (z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) ℝ) - D) =
        Matrix.det (z • (1 : Matrix nM nM ℝ)) *
          Matrix.det ((z ^ 2) • (1 : Matrix nP nP ℝ) - B * C) := by
  intro Γ D
  have hΓ : Γ * Γ = 1 := by
    dsimp [Γ]
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hanti : Γ * D = -D * Γ := by
    rw [neg_mul D Γ]
    dsimp [Γ, D]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  refine ⟨hΓ, hanti,
    ChiralHodgeDiracDrazin.mckeanSinger_hodgeLaplacian_supertrace_zero Γ D hanti,
    ChiralHodgeDiracDrazin.chiralDirac_schur_det B C hz⟩

/-! ## Section 2: Chiral Perturbations, Neumann Resolvent & Bismut–Peirce Supertrace -/

/-- Bridge 2: Connects `ChiralHodgePeircePerturbationBridge` (`ChiralHodgePerturbation`,
    `supertrace_Δ_pert_zero`, `chiralRelativeBerezinian`, `nilpotent_laplacian_neumann_resolvent`)
    with `BismutQuillenExprelFamilyIndex` (`mckean_singer_exprel_chain_homotopy`,
    `bismut_peirce_supertrace_curvature_decomp`). -/
theorem chiralPerturbation_supertrace_and_neumann_bridge
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazinTriple n ℂ)
    (pert : ChiralHodgePeircePerturbationBridge.ChiralHodgePerturbation T)
    (T_B : BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple n ℂ)
    (detEven detOdd : Matrix n n ℂ → ℂ) {z t : ℂ} (hz : z ≠ 0)
    (dQ_X dQ_Y : Matrix n n ℂ)
    (hΓX : T_B.Γ * dQ_X = dQ_X * T_B.Γ)
    (hΓY : T_B.Γ * dQ_Y = dQ_Y * T_B.Γ)
    (hdX : dQ_X = dQ_X * T_B.Q + T_B.Q * dQ_X)
    (hdY : dQ_Y = dQ_Y * T_B.Q + T_B.Q * dQ_Y) :
    Matrix.trace (T.Γ * pert.Δ_pert) = 0 ∧
      T.Γ * pert.Δ_pert = pert.Δ_pert * T.Γ ∧
      pert.chiralRelativeBerezinian detEven detOdd z =
        detEven ((z • 1 - pert.Δ_pert) * (z • 1 - T.hodgeLaplacian)⁻¹) /
        detOdd ((z • 1 - pert.Δ_pert) * (z • 1 - T.hodgeLaplacian)⁻¹) ∧
      (z • (1 : Matrix n n ℂ) - T.N ^ 2) *
          (∑ j ∈ Finset.range T.k, (z⁻¹ ^ (j + 1)) • ((T.N ^ 2) ^ j)) = 1 ∧
      1 - NormedSpace.exp ((-t) • T_B.Δ) =
        T_B.D * T_B.mckeanSingerHomotopy t + T_B.mckeanSingerHomotopy t * T_B.D ∧
      Matrix.trace (T_B.Γ * BismutQuillenExprelFamilyIndex.bismutPeirceCurvature T_B.Q dQ_X dQ_Y) =
        Matrix.trace
            (BismutQuillenExprelFamilyIndex.plusSector T_B.Γ T_B.Q *
              (BismutQuillenExprelFamilyIndex.plusSector T_B.Γ dQ_X *
                BismutQuillenExprelFamilyIndex.plusSector T_B.Γ dQ_Y -
                BismutQuillenExprelFamilyIndex.plusSector T_B.Γ dQ_Y *
                BismutQuillenExprelFamilyIndex.plusSector T_B.Γ dQ_X) *
              BismutQuillenExprelFamilyIndex.plusSector T_B.Γ T_B.Q) -
          Matrix.trace
            (BismutQuillenExprelFamilyIndex.minusSector T_B.Γ T_B.Q *
              (BismutQuillenExprelFamilyIndex.minusSector T_B.Γ dQ_X *
                BismutQuillenExprelFamilyIndex.minusSector T_B.Γ dQ_Y -
                BismutQuillenExprelFamilyIndex.minusSector T_B.Γ dQ_Y *
                BismutQuillenExprelFamilyIndex.minusSector T_B.Γ dQ_X) *
              BismutQuillenExprelFamilyIndex.minusSector T_B.Γ T_B.Q) := by
  refine ⟨pert.supertrace_Δ_pert_zero, pert.Γ_comm_Δ_pert, rfl,
    ChiralHodgePeircePerturbationBridge.nilpotent_laplacian_neumann_resolvent T hz,
    BismutQuillenExprelFamilyIndex.mckean_singer_exprel_chain_homotopy T_B t,
    BismutQuillenExprelFamilyIndex.bismut_peirce_supertrace_curvature_decomp
      T_B.Γ T_B.Q dQ_X dQ_Y T_B.Γ_sq T_B.Q_idem T_B.Γ_comm_Q hΓX hΓY hdX hdY⟩

/-! ## Section 3: Polarized BKM Gram Positivity, Weil Involution, & Metric Congruence -/

/-- Bridge 3a: Polarized BKM curvature Gram is positive semidefinite and satisfies the
    sharp Matrix Weil involution criterion `(∀ v, 0 ≤ v ⬝ᵥ ((G * S) *ᵥ v)) ↔ G * S = G`. -/
theorem bismutPeirce_bkmGram_posSemidef
    {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (T : ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : I → ℕ)
    (S : Matrix I I ℝ) (hS : S * S = 1) :
    let G := PolarizedChiralCurvatureGram.curvatureGram p T A B j
    G.PosSemidef ∧
      ((∀ v : I → ℝ, 0 ≤ v ⬝ᵥ ((G * S) *ᵥ v)) ↔ G * S = G) := by
  intro G
  have hpsd : G.PosSemidef :=
    ChiralPeirceCurvatureGramRefinement.bkm_gram_posSemidef p hp
      (fun i => PolarizedChiralCurvatureGram.chiralFeature T A B (j i))
  exact ⟨hpsd, MatrixWeilPositiveSemidefinite.matrix_PosSemidef_twisted_iff G S hpsd hS⟩

/-- Bridge 3b: Under injective synthesis of chiral curvature probes, the curvature Gram is
    positive definite and twisted Weil positivity forces `S = 1`. -/
theorem bismutPeirce_bkmGram_posDef_of_inj
    {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (T : ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : I → ℕ)
    (hinj : Function.Injective
      (PolarizedChiralCurvatureGram.synthesis
        (fun i => PolarizedChiralCurvatureGram.chiralFeature T A B (j i))))
    (S : Matrix I I ℝ) (hS : S * S = 1) :
    let G := PolarizedChiralCurvatureGram.curvatureGram p T A B j
    G.PosDef ∧ ((∀ v : I → ℝ, 0 ≤ v ⬝ᵥ ((G * S) *ᵥ v)) ↔ S = 1) := by
  intro G
  have hpd : G.PosDef :=
    ChiralPeirceCurvatureGramRefinement.bkm_gram_posDef_of_synthesis_injective p hp
      (fun i => PolarizedChiralCurvatureGram.chiralFeature T A B (j i)) hinj
  have hsym : Gᵀ = G :=
    PolarizedChiralCurvatureGram.gram_symmetric p
      (fun i => PolarizedChiralCurvatureGram.chiralFeature T A B (j i))
  have hstrict : ∀ v : I → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v) := by
    intro v hv
    have hq := hpd.dotProduct_mulVec_pos hv
    simpa using hq
  exact ⟨hpd, MatrixWeilPositiveSemidefinite.matrix_twisted_pd_iff G S hsym hstrict hS⟩

/-- Bridge 3c: `MetricGramCongruence` invariance on equivariant chiral families and
    the constructive 5×5 witness `witnessMetricFamily`. -/
theorem metricFamily_gram_invariant_and_witness
    {X ι I : Type*} [MulAction InfoGeometry.Canonical.KleinPresentedGroup.KleinGroup X]
    [Fintype ι] [DecidableEq ι] [Fintype I]
    (F : MetricGramCongruence.MetricFamily X ι)
    (g : InfoGeometry.Canonical.KleinPresentedGroup.KleinGroup) (x : X) (j : I → ℕ) :
    F.gram (g • x) j = F.gram x j ∧
      MetricGramCongruence.witnessMetricFamily.H () = (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
  ⟨F.gram_invariant g x j, rfl⟩

/-! ## Section 4: Peirce Decomposition & Noncommutative BKM Orthogonality -/

/-- Bridge 4: When a faithful density `rho` commutes with the harmonic projector `Q_ℂ`
    (with `P_ℂᴴ = P_ℂ`), any `P`-supported observable `X * P_ℂ = X` and `Q`-supported
    observable `Y * Q_ℂ = Y` are `hermitianBKM`-orthogonal. -/
theorem chiral_peirce_orthogonal_right_support
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℂ)
    (rho : KuboMoriBogoliubov.FaithfulDensityState ι)
    (hP_herm : T.Pᴴ = T.P)
    (hQ_comm : Commute (Matrix.diagonal (fun i => (rho.eigenvalues i : ℂ))) T.Q)
    (X Y : Matrix ι ι ℂ) (hX : X * T.P = X) (hY : Y * T.Q = Y) :
    InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM rho X Y = 0 :=
  InfoGeometry.Canonical.HermitianBKMSynthesis.orthogonal_right_support
    rho X Y T.P T.Q hP_herm T.Q_mul_P hX hY hQ_comm

/-! ## Section 5: Heat Supertrace, Chiral Parity Selection, Todd–Bernoulli Coincidence, & Witnesses -/

/-- Bridge 5: Unifies arbitrary-index heat supertrace preservation `Tr(Γ exp(-t Δ)) = Tr(Γ Q) = Tr Γ`,
    chiral parity selection (`parity_cross_zero`), `todd_eq_bernoulli_chiral_curvature_jet`,
    and the concrete `witnessTriple3` / `semisimpleTriple3` / `JetExample.triple` witnesses. -/
theorem bismut_exprel_parity_and_heat_supertrace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_B : BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple ι ℝ) (t : ℝ)
    (T : ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B)
    (p : ι → ℝ)
    (hisom : ∀ X Y : Matrix ι ι ℝ,
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p (T.Γ * X * T.Γ) (T.Γ * Y * T.Γ) =
        InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X Y)
    (i j : ℕ) (hpar : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = -1)
    (T_bt : ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazinTriple ι ℝ)
    (A_bt B_bt : Matrix ι ι ℝ)
    (hA_bt : T_bt.Γ * A_bt = A_bt * T_bt.Γ)
    (hB_bt : T_bt.Γ * B_bt = B_bt * T_bt.Γ)
    (cTd cB : ℕ → ℝ) (hagree : ∀ m : ℕ, m ≠ 1 → cTd m = cB m) :
    (Matrix.trace (T_B.Γ * NormedSpace.exp ((-t) • T_B.Δ)) = Matrix.trace (T_B.Γ * T_B.Q) ∧
        Matrix.trace (T_B.Γ * T_B.Q) = Matrix.trace T_B.Γ) ∧
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p
        (PolarizedChiralCurvatureGram.chiralFeature T A B i)
        (PolarizedChiralCurvatureGram.chiralFeature T A B j) = 0 ∧
      (∑ m ∈ Finset.range T_bt.k,
          cTd m * Matrix.trace (T_bt.Γ * T_bt.peirceCurvature A_bt B_bt * (T_bt.N ^ m) * T_bt.Q)) =
        (∑ m ∈ Finset.range T_bt.k,
          cB m * Matrix.trace (T_bt.Γ * T_bt.peirceCurvature A_bt B_bt * (T_bt.N ^ m) * T_bt.Q)) :=
  ⟨BismutQuillenExprelFamilyIndex.mckean_singer_heat_supertrace_eq T_B t,
    ChiralPeirceCurvatureGramRefinement.parity_cross_zero T A B hA hB p hisom i j hpar,
    ChiralBernoulliToddSuperconnectionBridge.todd_eq_bernoulli_chiral_curvature_jet
      T_bt hA_bt hB_bt cTd cB hagree⟩

/-- Concrete non-vacuity and Trap T16 noncommutativity bundle across the 3×3 and 5×5 witnesses
    over `ℝ` and `ℂ`. -/
theorem concrete_witnesses_and_noncommutativity :
    (BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).N ^ 2 ≠ 0 ∧
      (BismutQuillenExprelFamilyIndex.semisimpleTriple3 ℂ).D *
        (BismutQuillenExprelFamilyIndex.semisimpleTriple3 ℂ).Q = 0 ∧
      ChiralHodgeDrazinBerezinianLocalIndex.chiralCurvatureMoment
        ChiralHodgeDrazinBerezinianJetExample.triple
        ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2 = 1 ∧
      (∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X) ∧
      (∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X * Y ≠ Y * X) :=
  ⟨(BismutQuillenExprelFamilyIndex.witnessTriple3_nonvacuous ℝ).2.2.1,
    (BismutQuillenExprelFamilyIndex.semisimpleTriple3_nonzero_curvature ℂ).1,
    ChiralHodgeDrazinBerezinianJetExample.graded_second_nonzero,
    BismutQuillenExprelFamilyIndex.noncomm_witness_real,
    BismutQuillenExprelFamilyIndex.noncomm_witness_complex⟩

end InfoGeometry.Physics.BismutExprelPeirceGramBridge
