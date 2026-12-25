/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
import InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
import InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
import InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
import InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel

/-!
# Global RHB-to-`ParaKahlerTriple`, Poincaré Separation & `Sp₂`/Siegel Intertwiner

Constructively unifies the nuclear Relativistic Hartree–Bogoliubov (RHB) stack with
the repository's Erlangen 2.0, Para-Kähler, `Sp₂(M_n(ℂ))`, and Operator Siegel pillars
without duplicating existing definitions or introducing any ungrounded physics identifications:

1. **Parity-Block Nambu–RHB → `ParaKahlerTriple` / `SymmetryAction` / `FrechetOperatorDerivation`:**
   - Identifies the Nambu particle-hole grading `τ_z` and 4-sector Dirac–Nambu projectors
     `pPP, pMP, pPM, pMM` (`RelativisticNambuPeirceKreinRHB`) with the bi-Lagrangian Peirce
     split `(flatLegendreParaKahlerTriple 2).K`, `.projPlus`, `.projMinus`, and extends to
     arbitrary `mixedHessianParaKahlerTriple H H_inv hL hR` on `Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ`.
   - Acts on the doubled-real parity-block Nambu–RHB Hamiltonian
     `H_rep := tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im)`
     via `unitaryConjSymmetryAction` and `FrechetOperatorDerivation ℝ`
     (`frechet_derivation_conj_equivariant`), preserving `observables J_phase` and
     `tripFrame` grades when `U` commutes with `J_phase` and `tripFrame`.
2. **Strict Separation of `𝔤_{±2}` Pair Operators from Macroscopic Poincaré Translations `P_μ`:**
   - Composes `NuclearBlockNambuTripotentFlow` (`tripFrame_grade0_tripotentEmbed`,
     `tripFrame_gradeP2_tripotentEmbed`, `tripotentEmbed_ne_gradeP2Witness`) with
     `SuperPoincareSubalgebraObservables` (`currentRHB_translations_unavailable`,
     `currentRHB_modelEnergy_not_P0`): parity-block Nambu–RHB Hamiltonians reside strictly
     in `grade0` (zero `gradeP2`/`gradeM2` parts), nonzero pair-transfer operators reside in
     `gradeP2` (`𝔤_{+2}`) / `gradeM2` (`𝔤_{-2}`), and `currentRHBGeneratorReadout` returns `none`
     for `P0..P3` and `M01..M03` while keeping `modelEnergy` separate from `P0`.
3. **End-to-End RHB-to-`Sp₂` / Siegel Carrier Intertwiner (extending `RHBSp2SiegelIntertwiner`):**
   - Lifts parity-block Nambu–Gor'kov data `(h_re, h_im, Δ_re, Δ_im)` together with
     `SouriauNuclearThermodynamicsKernel` positive partition weight `β := souriauZ k > 0`
     into `RHBSp2SiegelIntertwiner.RHBNambuDatum`, proving `IsStrictPosIm (rhbSiegelPoint R)`
     (`Z_RHB ∈ OperatorSiegelDomain`) and `IsStrictPosIm (Sp2.mobius g Z_RHB u)`.
   - Combines `rhb_souriau_momentum_equivariant`, `rhb_cayley_defect_equivariant`,
     `pgTransform_defect_eq` (on Nambu particle/hole star projections `nambuParticleProjC` and
     `pPP + pMP`), and `SouriauNuclearThermodynamicsKernel` (`souriau_legendre_entropy_identity`,
     `souriau_entropy_nonneg`, `bkmMetric_psd`) in a single kernel-checked theorem.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge

open scoped BigOperators Matrix MatrixOrder CStarAlgebra Matrix.Norms.L2Operator
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.PeircePotapovGinzburg
open InfoGeometry.Algebraic.SouriauPeirce
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.Optics.OperatorDerivationForms
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
open InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
open InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel

set_option synthInstance.maxSize 512

-- ============================================================================
-- Section 1: Nambu Particle-Hole Para-Kähler Geometry & `SymmetryAction` /
--            `FrechetOperatorDerivation` Compatibility Intertwiner
-- ============================================================================

section NambuParaKahlerAndDerivations

/-- Real Nambu particle-sector projector `diag(I_d, 0)` reindexed to `Fin (2 * d)`. -/
def nambuParticleProj (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul d) (sumFinEquivTwoMul d)
    (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 0)

/-- Real Nambu hole-sector projector `diag(0, I_d)` reindexed to `Fin (2 * d)`. -/
def nambuHoleProj (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul d) (sumFinEquivTwoMul d)
    (Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Complex Nambu particle-sector projector `diag(I_d, 0)` reindexed to `Fin (2 * d)`. -/
def nambuParticleProjC (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  Matrix.reindex (sumFinEquivTwoMul d) (sumFinEquivTwoMul d)
    (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 0)

/-- `nambuParticleProjC d` is a genuine star projection (`P² = P ∧ P* = P`). -/
theorem nambuParticleProjC_isStarProjection (d : ℕ) :
    IsStarProjection (nambuParticleProjC d) := by
  refine ⟨?_, ?_⟩
  · change nambuParticleProjC d * nambuParticleProjC d = nambuParticleProjC d
    unfold nambuParticleProjC
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  · unfold nambuParticleProjC
    change (Matrix.reindex (sumFinEquivTwoMul d) (sumFinEquivTwoMul d)
      (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 0))ᴴ = _
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
    simp

/-- Cartan involution of `nambuParticleProjC d` equals the complexified Nambu `τ_z` grading
    `diag(I_d, -I_d)`. -/
theorem cartanInvolution_nambuParticleProjC (d : ℕ) :
    cartanInvolution (nambuParticleProjC d) = (mixedK d).map Complex.ofReal := by
  unfold cartanInvolution complementIdempotent nambuParticleProjC mixedK
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.map_apply]
  rcases h : (sumFinEquivTwoMul d).symm i with i0 | i0 <;>
    rcases k : (sumFinEquivTwoMul d).symm j with j0 | j0
  · have hij : (i = j) ↔ (i0 = j0) := by
      constructor
      · intro hEq; subst hEq; rw [h] at k; exact Sum.inl.inj k
      · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
    simp [hij, Matrix.one_apply]
    by_cases h0 : i0 = j0
    · simp [h0]
    · simp [h0]
  · have hne : i ≠ j := by
      intro hEq; subst hEq; rw [h] at k; cases k
    simp [hne]
  · have hne : i ≠ j := by
      intro hEq; subst hEq; rw [h] at k; cases k
    simp [hne]
  · have hij : (i = j) ↔ (i0 = j0) := by
      constructor
      · intro hEq; subst hEq; rw [h] at k; exact Sum.inr.inj k
      · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
    simp [hij, Matrix.one_apply]
    by_cases h0 : i0 = j0
    · simp [h0]
    · simp [h0]

/-- For any invertible mixed Hessian `H : GL(d, ℝ)`, the bi-Lagrangian Peirce projectors
    `projPlus` and `projMinus` of `mixedHessianParaKahlerTriple H H_inv hL hR` coincide with
    `nambuParticleProj d` and `nambuHoleProj d`. -/
theorem mixedHessian_proj_eq_nambuProj {d : ℕ}
    (H H_inv : Matrix (Fin d) (Fin d) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1) :
    let P := mixedHessianParaKahlerTriple H H_inv hL hR
    P.projPlus = nambuParticleProj d ∧ P.projMinus = nambuHoleProj d := by
  intro P
  have hK : P.K = mixedK d := rfl
  constructor
  · unfold ParaKahlerTriple.projPlus nambuParticleProj
    rw [hK]
    unfold mixedK
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    rcases h : (sumFinEquivTwoMul d).symm i with i0 | i0 <;>
      rcases k : (sumFinEquivTwoMul d).symm j with j0 | j0
    · have hij : (i = j) ↔ (i0 = j0) := by
        constructor
        · intro hEq; subst hEq; rw [h] at k; exact Sum.inl.inj k
        · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
      by_cases h0 : i0 = j0
      · simp [hij, h0]; ring
      · simp [hij, h0]
    · have hne : i ≠ j := by intro hEq; subst hEq; rw [h] at k; cases k
      simp [hne]
    · have hne : i ≠ j := by intro hEq; subst hEq; rw [h] at k; cases k
      simp [hne]
    · have hij : (i = j) ↔ (i0 = j0) := by
        constructor
        · intro hEq; subst hEq; rw [h] at k; exact Sum.inr.inj k
        · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
      by_cases h0 : i0 = j0
      · simp [hij, h0]
      · simp [hij, h0]
  · unfold ParaKahlerTriple.projMinus nambuHoleProj
    rw [hK]
    unfold mixedK
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    rcases h : (sumFinEquivTwoMul d).symm i with i0 | i0 <;>
      rcases k : (sumFinEquivTwoMul d).symm j with j0 | j0
    · have hij : (i = j) ↔ (i0 = j0) := by
        constructor
        · intro hEq; subst hEq; rw [h] at k; exact Sum.inl.inj k
        · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
      by_cases h0 : i0 = j0
      · simp [hij, h0]
      · simp [hij, h0]
    · have hne : i ≠ j := by intro hEq; subst hEq; rw [h] at k; cases k
      simp [hne]
    · have hne : i ≠ j := by intro hEq; subst hEq; rw [h] at k; cases k
      simp [hne]
    · have hij : (i = j) ↔ (i0 = j0) := by
        constructor
        · intro hEq; subst hEq; rw [h] at k; exact Sum.inr.inj k
        · intro hEq; apply (sumFinEquivTwoMul d).symm.injective; rw [h, k, hEq]
      by_cases h0 : i0 = j0
      · simp [hij, h0]; ring
      · simp [hij, h0]

/-- Concrete `d = 2` (`2 * 2 = 4`) identification between `RelativisticNambuPeirceKreinRHB`
    4-sector projectors `(pPP, pMP, pPM, pMM)` / `tauZ4` and `flatLegendreParaKahlerTriple 2`. -/
theorem relNambu4_eq_flatLegendre2 :
    (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4 : Matrix (Fin 4) (Fin 4) ℝ) =
      (flatLegendreParaKahlerTriple 2).K ∧
    (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPP : Matrix (Fin 4) (Fin 4) ℝ) + pMP =
      (flatLegendreParaKahlerTriple 2).projPlus ∧
    (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPM : Matrix (Fin 4) (Fin 4) ℝ) + pMM =
      (flatLegendreParaKahlerTriple 2).projMinus := by
  have hproj := mixedHessian_proj_eq_nambuProj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    (one_mul 1) (one_mul 1)
  have hK : (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4 : Matrix (Fin 4) (Fin 4) ℝ) =
      (flatLegendreParaKahlerTriple 2).K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4,
        flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple, mixedK,
        Matrix.reindex_apply, sumFinEquivTwoMul, finSumFinEquiv, Fin.addCases]
  have hp : (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPP : Matrix (Fin 4) (Fin 4) ℝ) + pMP =
      nambuParticleProj 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPP, pMP, nambuParticleProj,
        Matrix.reindex_apply, sumFinEquivTwoMul, finSumFinEquiv, Fin.addCases]
  have hm : (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPM : Matrix (Fin 4) (Fin 4) ℝ) + pMM =
      nambuHoleProj 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.pPM, pMM, nambuHoleProj,
        Matrix.reindex_apply, sumFinEquivTwoMul, finSumFinEquiv, Fin.addCases]
  exact ⟨hK, hp.trans hproj.1.symm, hm.trans hproj.2.symm⟩

/-- In `Matrix (Fin 4) (Fin 4) ℂ`, the Nambu particle-sector projector `pPP + pMP`
    is a star projection whose Cartan involution is `tauZ4`. -/
theorem pPP_add_pMP_isStarProjection :
    IsStarProjection ((pPP : Matrix (Fin 4) (Fin 4) ℂ) + pMP) ∧
    cartanInvolution ((pPP : Matrix (Fin 4) (Fin 4) ℂ) + pMP) =
      InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4 := by
  constructor
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pPP, pMP, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pPP, pMP, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanInvolution, complementIdempotent, pPP, pMP,
        InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4]

/-- Any unitary matrix `u` commuting with the Nambu grading `mixedK d` stabilizes
    `nambuParticleProj d` under `unitaryConjSymmetryAction` and makes the
    `unitaryConjProjPlusIntertwiner` target equal its source. -/
theorem unitaryConj_nambuProjPlus_intertwiner {d : ℕ}
    (H H_inv : Matrix (Fin d) (Fin d) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1)
    (u : unitary (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))
    (hcomm : (u : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) * mixedK d =
      mixedK d * (u : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) :
    let P := mixedHessianParaKahlerTriple H H_inv hL hR
    (unitaryConjSymmetryAction (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)).act u (nambuParticleProj d) =
      nambuParticleProj d ∧
    (unitaryConjProjPlusIntertwiner P u).target =
      (unitaryConjProjPlusIntertwiner P u).source := by
  intro P
  have hproj := (mixedHessian_proj_eq_nambuProj H H_inv hL hR).1
  refine ⟨?_, unitaryConjProjPlusIntertwiner_target_eq_source_of_comm_K P u hcomm⟩
  rw [← hproj]
  exact unitaryConj_fixes_projPlus_of_comm_K P u hcomm

section DoubledRealTripotentAction

/-- Ambient doubled-real tripotent carrier for parity-block Nambu–RHB Hamiltonians. -/
abbrev RHBMat (β : Type*) (ι : β → Type*) :=
  Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
    (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ

/-- Parity-block Nambu–RHB Hamiltonian `H_rep` embedded into the `grade0` sector of
    the doubled-real 5-graded tripotent algebra. -/
def rhbRep {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ) : RHBMat β ι :=
  tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im)

/-- `rhbRep` belongs to `observables J_phase` whenever the single-particle and pairing
    blocks satisfy their symmetric/skew-symmetric Hermiticity constraints. -/
theorem rhbRep_mem_observables {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im) :
    rhbRep h_re h_im Δ_re Δ_im ∈
      observables (J_phase : RHBMat β ι) := by
  apply tripotentEmbed_mem_observables
  apply nambuEmbed_mem_observables _ _ Δ_re Δ_im _ _ hΔ_re hΔ_im
  · rw [blockDirectSum_star]
    exact congrArg blockDirectSum (funext hh_re)
  · rw [blockDirectSum_star]
    change Matrix.blockDiagonal' (fun b => star (h_im b)) = -Matrix.blockDiagonal' h_im
    rw [← Matrix.blockDiagonal'_neg]
    exact congrArg Matrix.blockDiagonal' (funext hh_im)

/-- Any unitary `U` commuting with `J_phase` preserves `observables J_phase` and is an
    automorphism of `phaseBracket J_phase` under `unitaryConjSymmetryAction`. -/
theorem unitaryConj_preserves_observables_J_phase {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitary (Matrix (Fin 2 × m) (Fin 2 × m) ℝ))
    (hUJ : (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * J_phase =
      J_phase * (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ))
    {X Y : Matrix (Fin 2 × m) (Fin 2 × m) ℝ}
    (hX : X ∈ observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)) :
    (unitaryConjSymmetryAction _).act U X ∈
        observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) ∧
      (unitaryConjSymmetryAction _).act U (phaseBracket J_phase X Y) =
        phaseBracket J_phase ((unitaryConjSymmetryAction _).act U X)
          ((unitaryConjSymmetryAction _).act U Y) := by
  have hXm := (mem_observables_iff _ _).mp hX
  have hUs : star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) *
      (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) = 1 := (Unitary.mem_iff.mp U.2).1
  have hU_comm_J : J_phase * (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) =
      (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * J_phase := hUJ.symm
  have hUs_comm_J : J_phase * star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) =
      star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * J_phase := by
    have h1 := congrArg star hUJ
    rw [star_mul, star_mul, J_phase_star] at h1
    calc J_phase * star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
        = -((-J_phase) * star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)) := by noncomm_ring
      _ = -(star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * (-J_phase)) := by rw [← h1]
      _ = star (U : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * J_phase := by noncomm_ring
  constructor
  · refine (mem_observables_iff _ _).mpr ⟨?_, ?_⟩
    · change star ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) =
        (U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)
      rw [star_mul, star_mul, star_star, hXm.1, mul_assoc]
    · unfold Commute SemiconjBy
      change J_phase * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) =
        ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) * J_phase
      calc J_phase * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ))
          = (J_phase * (U : Matrix _ _ ℝ)) * X * star (U : Matrix _ _ ℝ) := by
            simp only [mul_assoc]
        _ = (U : Matrix _ _ ℝ) * (J_phase * X) * star (U : Matrix _ _ ℝ) := by
            rw [hU_comm_J]; simp only [mul_assoc]
        _ = (U : Matrix _ _ ℝ) * X * (J_phase * star (U : Matrix _ _ ℝ)) := by
            rw [hXm.2.eq]; simp only [mul_assoc]
        _ = ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) * J_phase := by
            rw [hUs_comm_J]; simp only [mul_assoc]
  · unfold phaseBracket
    change (U : Matrix _ _ ℝ) * (-(J_phase * (X * Y - Y * X))) * star (U : Matrix _ _ ℝ) =
      -(J_phase * (((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ)) -
        ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ)) *
          ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ))))
    have hXY : ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
        ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ)) =
        (U : Matrix _ _ ℝ) * (X * Y) * star (U : Matrix _ _ ℝ) := by
      calc ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
            ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ))
          = (U : Matrix _ _ ℝ) * X * (star (U : Matrix _ _ ℝ) * (U : Matrix _ _ ℝ)) *
              Y * star (U : Matrix _ _ ℝ) := by noncomm_ring
        _ = (U : Matrix _ _ ℝ) * (X * Y) * star (U : Matrix _ _ ℝ) := by
            rw [hUs]; noncomm_ring
    have hYX : ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ)) *
        ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) =
        (U : Matrix _ _ ℝ) * (Y * X) * star (U : Matrix _ _ ℝ) := by
      calc ((U : Matrix _ _ ℝ) * Y * star (U : Matrix _ _ ℝ)) *
            ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ))
          = (U : Matrix _ _ ℝ) * Y * (star (U : Matrix _ _ ℝ) * (U : Matrix _ _ ℝ)) *
              X * star (U : Matrix _ _ ℝ) := by noncomm_ring
        _ = (U : Matrix _ _ ℝ) * (Y * X) * star (U : Matrix _ _ ℝ) := by
            rw [hUs]; noncomm_ring
    rw [hXY, hYX]
    calc (U : Matrix _ _ ℝ) * (-(J_phase * (X * Y - Y * X))) * star (U : Matrix _ _ ℝ)
        = -(((U : Matrix _ _ ℝ) * J_phase) * (X * Y - Y * X) * star (U : Matrix _ _ ℝ)) := by
          noncomm_ring
      _ = -(J_phase * ((U : Matrix _ _ ℝ) * (X * Y - Y * X) * star (U : Matrix _ _ ℝ))) := by
          rw [← hU_comm_J]; noncomm_ring
      _ = -(J_phase * ((U : Matrix _ _ ℝ) * (X * Y) * star (U : Matrix _ _ ℝ) -
            (U : Matrix _ _ ℝ) * (Y * X) * star (U : Matrix _ _ ℝ))) := by
          congr 2; noncomm_ring

private lemma star_comm_of_sa_comm {A : Type*} [Ring A] [StarRing A] {U P : A}
    (hP : star P = P) (hUP : U * P = P * U) :
    star U * P = P * star U := by
  have h := congrArg star hUP
  rw [star_mul, star_mul, hP] at h
  exact h.symm

/-- If a unitary `U` commutes with `(tripFrame m).Pp` and `(tripFrame m).Pm`, then
    `unitaryConjSymmetryAction` preserves the 5-graded subspaces `grade0` and `gradeP2`. -/
theorem unitaryConj_preserves_tripFrame_grades {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitary (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ))
    (hPp : (U : Matrix _ _ ℝ) * (tripFrame m).Pp = (tripFrame m).Pp * (U : Matrix _ _ ℝ))
    (hPm : (U : Matrix _ _ ℝ) * (tripFrame m).Pm = (tripFrame m).Pm * (U : Matrix _ _ ℝ))
    (X : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :
    (tripFrame m).grade0 ((unitaryConjSymmetryAction _).act U X) =
      (unitaryConjSymmetryAction _).act U ((tripFrame m).grade0 X) ∧
    (tripFrame m).gradeP2 ((unitaryConjSymmetryAction _).act U X) =
      (unitaryConjSymmetryAction _).act U ((tripFrame m).gradeP2 X) := by
  have hPp_sa : star (tripFrame m).Pp = (tripFrame m).Pp := by
    unfold tripFrame
    rw [doubledRealMat_star, star_zero, neg_zero]
    congr 1
    ext (a | (a | a)) (b | (b | b)) <;>
      simp [tripPpReal, Matrix.star_apply, Matrix.one_apply, eq_comm]
  have hPm_sa : star (tripFrame m).Pm = (tripFrame m).Pm := by
    unfold tripFrame
    rw [doubledRealMat_star, star_zero, neg_zero]
    congr 1
    ext (a | (a | a)) (b | (b | b)) <;>
      simp [tripPmReal, Matrix.star_apply, Matrix.one_apply, eq_comm]
  have hUsPp : star (U : Matrix _ _ ℝ) * (tripFrame m).Pp =
      (tripFrame m).Pp * star (U : Matrix _ _ ℝ) := star_comm_of_sa_comm hPp_sa hPp
  have hUsPm : star (U : Matrix _ _ ℝ) * (tripFrame m).Pm =
      (tripFrame m).Pm * star (U : Matrix _ _ ℝ) := star_comm_of_sa_comm hPm_sa hPm
  have hP0 : (U : Matrix _ _ ℝ) * (tripFrame m).P0 = (tripFrame m).P0 * (U : Matrix _ _ ℝ) := by
    unfold TripotentFrame.P0
    calc (U : Matrix _ _ ℝ) * (1 - (tripFrame m).Pp - (tripFrame m).Pm)
        = (U : Matrix _ _ ℝ) - (U : Matrix _ _ ℝ) * (tripFrame m).Pp -
            (U : Matrix _ _ ℝ) * (tripFrame m).Pm := by noncomm_ring
      _ = (U : Matrix _ _ ℝ) - (tripFrame m).Pp * (U : Matrix _ _ ℝ) -
            (tripFrame m).Pm * (U : Matrix _ _ ℝ) := by rw [hPp, hPm]
      _ = (1 - (tripFrame m).Pp - (tripFrame m).Pm) * (U : Matrix _ _ ℝ) := by noncomm_ring
  have hUsP0 : star (U : Matrix _ _ ℝ) * (tripFrame m).P0 =
      (tripFrame m).P0 * star (U : Matrix _ _ ℝ) := by
    unfold TripotentFrame.P0
    calc star (U : Matrix _ _ ℝ) * (1 - (tripFrame m).Pp - (tripFrame m).Pm)
        = star (U : Matrix _ _ ℝ) - star (U : Matrix _ _ ℝ) * (tripFrame m).Pp -
            star (U : Matrix _ _ ℝ) * (tripFrame m).Pm := by noncomm_ring
      _ = star (U : Matrix _ _ ℝ) - (tripFrame m).Pp * star (U : Matrix _ _ ℝ) -
            (tripFrame m).Pm * star (U : Matrix _ _ ℝ) := by rw [hUsPp, hUsPm]
      _ = (1 - (tripFrame m).Pp - (tripFrame m).Pm) * star (U : Matrix _ _ ℝ) := by noncomm_ring
  constructor
  · unfold TripotentFrame.grade0
    change (tripFrame m).Pp * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).Pp +
        (tripFrame m).P0 * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).P0 +
        (tripFrame m).Pm * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).Pm =
      (U : Matrix _ _ ℝ) *
        ((tripFrame m).Pp * X * (tripFrame m).Pp + (tripFrame m).P0 * X * (tripFrame m).P0 +
          (tripFrame m).Pm * X * (tripFrame m).Pm) * star (U : Matrix _ _ ℝ)
    have t1 : (tripFrame m).Pp * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).Pp =
        (U : Matrix _ _ ℝ) * ((tripFrame m).Pp * X * (tripFrame m).Pp) *
          star (U : Matrix _ _ ℝ) := by
      calc _ = ((tripFrame m).Pp * (U : Matrix _ _ ℝ)) * X *
              (star (U : Matrix _ _ ℝ) * (tripFrame m).Pp) := by noncomm_ring
        _ = ((U : Matrix _ _ ℝ) * (tripFrame m).Pp) * X *
              ((tripFrame m).Pp * star (U : Matrix _ _ ℝ)) := by rw [← hPp, hUsPp]
        _ = _ := by noncomm_ring
    have t2 : (tripFrame m).P0 * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).P0 =
        (U : Matrix _ _ ℝ) * ((tripFrame m).P0 * X * (tripFrame m).P0) *
          star (U : Matrix _ _ ℝ) := by
      calc _ = ((tripFrame m).P0 * (U : Matrix _ _ ℝ)) * X *
              (star (U : Matrix _ _ ℝ) * (tripFrame m).P0) := by noncomm_ring
        _ = ((U : Matrix _ _ ℝ) * (tripFrame m).P0) * X *
              ((tripFrame m).P0 * star (U : Matrix _ _ ℝ)) := by rw [← hP0, hUsP0]
        _ = _ := by noncomm_ring
    have t3 : (tripFrame m).Pm * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
          (tripFrame m).Pm =
        (U : Matrix _ _ ℝ) * ((tripFrame m).Pm * X * (tripFrame m).Pm) *
          star (U : Matrix _ _ ℝ) := by
      calc _ = ((tripFrame m).Pm * (U : Matrix _ _ ℝ)) * X *
              (star (U : Matrix _ _ ℝ) * (tripFrame m).Pm) := by noncomm_ring
        _ = ((U : Matrix _ _ ℝ) * (tripFrame m).Pm) * X *
              ((tripFrame m).Pm * star (U : Matrix _ _ ℝ)) := by rw [← hPm, hUsPm]
        _ = _ := by noncomm_ring
    rw [t1, t2, t3]
    noncomm_ring
  · unfold TripotentFrame.gradeP2
    change (tripFrame m).Pp * ((U : Matrix _ _ ℝ) * X * star (U : Matrix _ _ ℝ)) *
        (tripFrame m).Pm =
      (U : Matrix _ _ ℝ) * ((tripFrame m).Pp * X * (tripFrame m).Pm) * star (U : Matrix _ _ ℝ)
    calc _ = ((tripFrame m).Pp * (U : Matrix _ _ ℝ)) * X *
            (star (U : Matrix _ _ ℝ) * (tripFrame m).Pm) := by noncomm_ring
      _ = ((U : Matrix _ _ ℝ) * (tripFrame m).Pp) * X *
            ((tripFrame m).Pm * star (U : Matrix _ _ ℝ)) := by rw [← hPp, hUsPm]
      _ = _ := by noncomm_ring

/-- Any `FrechetOperatorDerivation ℝ` commuting with `star` and annihilating `J_phase`
    preserves `observables J_phase`. -/
theorem frechetDerivation_preserves_observables {m : Type*} [Fintype m] [DecidableEq m]
    (D : FrechetOperatorDerivation ℝ (Matrix (Fin 2 × m) (Fin 2 × m) ℝ))
    (hD_star : ∀ X, D (star X) = star (D X))
    (hD_J : D J_phase = 0)
    {X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ}
    (hX : X ∈ observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)) :
    D X ∈ observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) := by
  have hXm := (mem_observables_iff _ _).mp hX
  refine (mem_observables_iff _ _).mpr ⟨?_, ?_⟩
  · rw [← hD_star X, hXm.1]
  · have hLeib := congrArg D hXm.2.eq
    rw [D.leibniz, D.leibniz, hD_J, zero_mul, mul_zero, zero_add, add_zero] at hLeib
    exact hLeib

/-- **Combined Parity-Block Nambu–RHB `SymmetryAction` × `FrechetOperatorDerivation` ×
    `ParaKahlerTriple` Compatibility Intertwiner:**
    For a parity-block Nambu–RHB Hamiltonian `H_rep`, a symmetry unitary `U` commuting with
    `J_phase` and `tripFrame`, and a `FrechetOperatorDerivation ℝ` `D` satisfying
    `D U = 0`, `D (star U) = 0`, `D (star ·) = star (D ·)`, and `D J_phase = 0`:
    1. `H_rep` and its unitary conjugate `U • H_rep` lie in `observables J_phase` and
       strictly in `grade0` (zero `gradeP2`);
    2. `D (U • H_rep) = U • (D H_rep)` (`frechet_derivation_conj_equivariant`) and both
       remain in `observables J_phase`;
    3. `unitaryConjIntertwiner U X` intertwines `ad(X)` with `ad(U X U*)` on `RHBMat β ι`;
    4. Simultaneously, on the Nambu particle-hole space `Fin (2 * d)`, any unitary `u_ph`
       commuting with `mixedK d` fixes `(mixedHessianParaKahlerTriple H H_inv hL hR).projPlus`
       (`= nambuParticleProj d`). -/
theorem rhb_paraKahler_symmetry_frechet_intertwiner
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (U : unitary (RHBMat β ι))
    (hUJ : (U : RHBMat β ι) * J_phase = J_phase * (U : RHBMat β ι))
    (hUPp : (U : RHBMat β ι) * (tripFrame _).Pp = (tripFrame _).Pp * (U : RHBMat β ι))
    (hUPm : (U : RHBMat β ι) * (tripFrame _).Pm = (tripFrame _).Pm * (U : RHBMat β ι))
    (D : FrechetOperatorDerivation ℝ (RHBMat β ι))
    (hDU : D (U : RHBMat β ι) = 0) (hDUs : D (star (U : RHBMat β ι)) = 0)
    (hD_star : ∀ X, D (star X) = star (D X))
    (hD_J : D J_phase = 0)
    (X_ad : SkewAdjointSubalgebra (RHBMat β ι))
    {d : ℕ} (H H_inv : Matrix (Fin d) (Fin d) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1)
    (u_ph : unitary (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))
    (hu_ph : (u_ph : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) * mixedK d =
      mixedK d * (u_ph : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) :
    let H_rep := rhbRep h_re h_im Δ_re Δ_im
    let act := unitaryConjSymmetryAction (RHBMat β ι)
    let F := tripFrame (NambuIdx (BlockIdx β ι))
    let P := mixedHessianParaKahlerTriple H H_inv hL hR
    (H_rep ∈ observables (J_phase : RHBMat β ι) ∧
      act.act U H_rep ∈ observables (J_phase : RHBMat β ι)) ∧
    (F.grade0 (act.act U H_rep) = act.act U H_rep ∧
      F.gradeP2 (act.act U H_rep) = 0) ∧
    (D (act.act U H_rep) = act.act U (D H_rep) ∧
      D H_rep ∈ observables (J_phase : RHBMat β ι) ∧
      D (act.act U H_rep) ∈ observables (J_phase : RHBMat β ι)) ∧
    ((unitaryConjIntertwiner U X_ad).target ((unitaryConjIntertwiner U X_ad).carrierEquiv H_rep) =
      (unitaryConjIntertwiner U X_ad).carrierEquiv ((unitaryConjIntertwiner U X_ad).source H_rep)) ∧
    ((unitaryConjSymmetryAction (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)).act u_ph P.projPlus =
      nambuParticleProj d) := by
  intro H_rep act F P
  have hH_obs : H_rep ∈ observables (J_phase : RHBMat β ι) :=
    rhbRep_mem_observables h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im
  have hU_obs := unitaryConj_preserves_observables_J_phase U hUJ (Y := H_rep) hH_obs
  have h_grades := unitaryConj_preserves_tripFrame_grades U hUPp hUPm H_rep
  have h_g0 : F.grade0 (act.act U H_rep) = act.act U H_rep := by
    rw [h_grades.1]
    congr 1
    exact tripFrame_grade0_tripotentEmbed _
  have h_gp2 : F.gradeP2 (act.act U H_rep) = 0 := by
    rw [h_grades.2]
    dsimp [H_rep, rhbRep]
    rw [tripFrame_gradeP2_tripotentEmbed, act.act_zero]
  have hD_equiv : D (act.act U H_rep) = act.act U (D H_rep) :=
    frechet_derivation_conj_equivariant D (U : RHBMat β ι) H_rep hDU hDUs
  have hDH_obs : D H_rep ∈ observables (J_phase : RHBMat β ι) :=
    frechetDerivation_preserves_observables D hD_star hD_J hH_obs
  have hDUH_obs : D (act.act U H_rep) ∈ observables (J_phase : RHBMat β ι) :=
    frechetDerivation_preserves_observables D hD_star hD_J hU_obs.1
  have h_inter : (unitaryConjIntertwiner U X_ad).target
      ((unitaryConjIntertwiner U X_ad).carrierEquiv H_rep) =
      (unitaryConjIntertwiner U X_ad).carrierEquiv
        ((unitaryConjIntertwiner U X_ad).source H_rep) :=
    (unitaryConjIntertwiner U X_ad).intertwines H_rep
  have h_proj : (unitaryConjSymmetryAction (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)).act u_ph
      P.projPlus = nambuParticleProj d := by
    rw [(mixedHessian_proj_eq_nambuProj H H_inv hL hR).1]
    exact (unitaryConj_nambuProjPlus_intertwiner H H_inv hL hR u_ph hu_ph).1
  exact ⟨⟨hH_obs, hU_obs.1⟩, ⟨h_g0, h_gp2⟩, ⟨hD_equiv, hDH_obs, hDUH_obs⟩, h_inter, h_proj⟩

/-- `Sp₂(M_d(ℝ))` preserves the Nambu particle-hole symplectic form
    `(flatLegendreParaKahlerTriple d).Ω` on both sides and transports any Souriau Legendre
    dual `(Z, Q)` into a genuine `ParaKahlerTriple (2 * d)` via `OperatorModularParaKahlerBridge`. -/
theorem nambu_sp2_symplectic_paraKahler_compat {d : ℕ}
    (g : Sp2 (Matrix (Fin d) (Fin d) ℝ))
    (Z Q : Matrix (Fin d) (Fin d) ℝ)
    (u : (Matrix (Fin d) (Fin d) ℝ)ˣ)
    (hu : Sp2.j g Z = u)
    (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    let P_flat := flatLegendreParaKahlerTriple d
    let P_mom := souriau_momentum_paraKahler_triple g Z Q u hu hQL hQR
    (sp2ToMatrix g * P_flat.Ω * (sp2ToMatrix g).transpose = P_flat.Ω ∧
      (sp2ToMatrix g).transpose * P_flat.Ω * sp2ToMatrix g = P_flat.Ω) ∧
    (P_mom.K * P_mom.G * P_mom.K.transpose = -P_mom.G ∧
      P_mom.K * P_mom.Ω * P_mom.K.transpose = -P_mom.Ω ∧
      P_mom.projPlus = nambuParticleProj d) := by
  intro P_flat P_mom
  have hs := souriau_momentum_paraKahler_geometry g Z Q u hu hQL hQR
  have hproj := (mixedHessian_proj_eq_nambuProj
    (Sp2.mobius g Z u - star (Sp2.mobius g Z u))
    (Sp2.j g Z * Q * star (Sp2.j g Z))
    (Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR).1
    (Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR).2).1
  exact ⟨⟨sp2_preserves_flatLegendre_symplectic_right g,
      sp2_preserves_flatLegendre_symplectic_left g⟩,
    ⟨hs.1, hs.2.1, hproj⟩⟩

end DoubledRealTripotentAction

end NambuParaKahlerAndDerivations

-- ============================================================================
-- Section 2: Strict Separation of `𝔤_{±2}` Pair Operators from Poincaré `P_μ`
-- ============================================================================

section GradePoincareSeparation

/-- Explicit nonzero pair-transfer witness in `gradeM2` (`𝔤_{-2}`), dual to `gradeP2Witness`. -/
def gradeM2Witness (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ :=
  doubledRealMat
    (Matrix.of fun p q =>
      match p, q with
      | .inr (.inr i), .inl j => if i = j then 1 else 0
      | _, _ => 0)
    0

theorem gradeM2Witness_mem_gradeM2 {m : Type*} [Fintype m] [DecidableEq m] :
    (tripFrame m).gradeM2 (gradeM2Witness m) = gradeM2Witness m := by
  unfold TripotentFrame.gradeM2 tripFrame gradeM2Witness
  rw [doubledRealMat_mul, doubledRealMat_mul]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  congr 1
  ext (a | (a | a)) (b | (b | b))
  all_goals
    simp [tripPpReal, tripPmReal, Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.one_apply]

theorem gradeM2Witness_ne_zero {m : Type*} [Fintype m] [DecidableEq m] :
    (gradeM2Witness m : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (0, .inr (.inr 0))) (0, .inl 0)
  simp [gradeM2Witness, doubledRealMat,
    InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal] at h00

theorem tripFrame_gradeM2_tripotentEmbed {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).gradeM2 (tripotentEmbed X) = 0 := by
  unfold TripotentFrame.gradeM2
  have hPm : (tripFrame m).Pm * tripotentEmbed X = 0 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
      simp [tripFrame, doubledRealMat,
        InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal,
        tripPmReal, tripotentEmbed,
        Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  rw [hPm, zero_mul]

theorem tripFrame_grade0_gradeP2Witness {m : Type*} [Fintype m] [DecidableEq m] :
    (tripFrame m).grade0 (gradeP2Witness m) = 0 := by
  have h2 := (gradeP2Witness_mem_gradeP2 (m := m))
  rw [← h2]
  unfold TripotentFrame.grade0 TripotentFrame.gradeP2
  have hP0Pp := (tripFrame m).P0_Pp
  have hPmP0 := (tripFrame m).Pm_P0
  have hmp := (tripFrame m).hmp
  calc (tripFrame m).Pp * ((tripFrame m).Pp * gradeP2Witness m * (tripFrame m).Pm) *
          (tripFrame m).Pp +
        (tripFrame m).P0 * ((tripFrame m).Pp * gradeP2Witness m * (tripFrame m).Pm) *
          (tripFrame m).P0 +
        (tripFrame m).Pm * ((tripFrame m).Pp * gradeP2Witness m * (tripFrame m).Pm) *
          (tripFrame m).Pm
      = ((tripFrame m).Pp * (tripFrame m).Pp) * gradeP2Witness m *
          ((tripFrame m).Pm * (tripFrame m).Pp)
        + ((tripFrame m).P0 * (tripFrame m).Pp) * gradeP2Witness m *
          ((tripFrame m).Pm * (tripFrame m).P0)
        + ((tripFrame m).Pm * (tripFrame m).Pp) * gradeP2Witness m *
          ((tripFrame m).Pm * (tripFrame m).Pm) := by noncomm_ring
    _ = 0 := by rw [hP0Pp, hPmP0, hmp]; simp

theorem tripFrame_grade0_gradeM2Witness {m : Type*} [Fintype m] [DecidableEq m] :
    (tripFrame m).grade0 (gradeM2Witness m) = 0 := by
  have h2 := (gradeM2Witness_mem_gradeM2 (m := m))
  rw [← h2]
  unfold TripotentFrame.grade0 TripotentFrame.gradeM2
  have hP0Pm := (tripFrame m).P0_Pm
  have hPpP0 := (tripFrame m).Pp_P0
  have hpm := (tripFrame m).hpm
  have hmp := (tripFrame m).hmp
  calc (tripFrame m).Pp * ((tripFrame m).Pm * gradeM2Witness m * (tripFrame m).Pp) *
          (tripFrame m).Pp +
        (tripFrame m).P0 * ((tripFrame m).Pm * gradeM2Witness m * (tripFrame m).Pp) *
          (tripFrame m).P0 +
        (tripFrame m).Pm * ((tripFrame m).Pm * gradeM2Witness m * (tripFrame m).Pp) *
          (tripFrame m).Pm
      = ((tripFrame m).Pp * (tripFrame m).Pm) * gradeM2Witness m *
          ((tripFrame m).Pp * (tripFrame m).Pp)
        + ((tripFrame m).P0 * (tripFrame m).Pm) * gradeM2Witness m *
          ((tripFrame m).Pp * (tripFrame m).P0)
        + ((tripFrame m).Pm * (tripFrame m).Pm) * gradeM2Witness m *
          ((tripFrame m).Pp * (tripFrame m).Pm) := by noncomm_ring
    _ = 0 := by rw [hpm, hP0Pm, hPpP0]; simp

theorem tripotentEmbed_ne_gradeM2Witness {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed X ≠ gradeM2Witness m := by
  intro h
  have hg := congrArg (tripFrame m).gradeM2 h
  rw [tripFrame_gradeM2_tripotentEmbed, gradeM2Witness_mem_gradeM2] at hg
  exact gradeM2Witness_ne_zero hg.symm

/-- **Strict Separation of `𝔤_{±2}` Pair Operators, `grade0` Nambu–RHB Hamiltonians, and
    Macroscopic Poincaré Translations `P_μ`:**
    1. Parity-block Nambu–RHB Hamiltonians `H_rep` reside strictly in `grade0`, with zero
       `gradeP2` and zero `gradeM2` components (`F.gradeP2 H_rep = 0`, `F.gradeM2 H_rep = 0`);
    2. Nonzero pair-transfer operators `W_+ := gradeP2Witness` and `W_- := gradeM2Witness`
       reside in `gradeP2` (`𝔤_{+2}`) and `gradeM2` (`𝔤_{-2}`), have zero `grade0` component,
       and satisfy `H_rep ≠ W_+` and `H_rep ≠ W_-`;
    3. Simultaneously, `currentRHBGeneratorReadout D` returns `none` for all Poincaré translations
       `P0..P3`, boosts `M01..M03`, and supercharges `Q1..Qbar2`, while keeping
       `currentRHBModelEnergy D = D.modelEnergy` strictly distinct from `P0`. -/
theorem rhb_grade0_pair_poincare_separation
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (D : CurrentRHBReadoutData) :
    let F := tripFrame (NambuIdx (BlockIdx β ι))
    let H_rep := rhbRep h_re h_im Δ_re Δ_im
    let W_p := gradeP2Witness (NambuIdx (BlockIdx β ι))
    let W_m := gradeM2Witness (NambuIdx (BlockIdx β ι))
    (F.grade0 H_rep = H_rep ∧ F.gradeP2 H_rep = 0 ∧ F.gradeM2 H_rep = 0) ∧
    (F.gradeP2 W_p = W_p ∧ W_p ≠ 0 ∧ F.grade0 W_p = 0 ∧ H_rep ≠ W_p) ∧
    (F.gradeM2 W_m = W_m ∧ W_m ≠ 0 ∧ F.grade0 W_m = 0 ∧ H_rep ≠ W_m) ∧
    (currentRHBGeneratorReadout D .P0 = none ∧
      currentRHBGeneratorReadout D .P1 = none ∧
      currentRHBGeneratorReadout D .P2 = none ∧
      currentRHBGeneratorReadout D .P3 = none) ∧
    (currentRHBGeneratorReadout D .M01 = none ∧
      currentRHBGeneratorReadout D .M02 = none ∧
      currentRHBGeneratorReadout D .M03 = none) ∧
    (currentRHBGeneratorReadout D .Q1 = none ∧
      currentRHBGeneratorReadout D .Q2 = none ∧
      currentRHBGeneratorReadout D .Qbar1 = none ∧
      currentRHBGeneratorReadout D .Qbar2 = none) ∧
    (currentRHBModelEnergy D = D.modelEnergy ∧ currentRHBGeneratorReadout D .P0 = none) :=
  ⟨⟨tripFrame_grade0_tripotentEmbed _, tripFrame_gradeP2_tripotentEmbed _,
      tripFrame_gradeM2_tripotentEmbed _⟩,
    ⟨gradeP2Witness_mem_gradeP2, gradeP2Witness_ne_zero, tripFrame_grade0_gradeP2Witness,
      tripotentEmbed_ne_gradeP2Witness _⟩,
    ⟨gradeM2Witness_mem_gradeM2, gradeM2Witness_ne_zero, tripFrame_grade0_gradeM2Witness,
      tripotentEmbed_ne_gradeM2Witness _⟩,
    currentRHB_translations_unavailable D,
    currentRHB_boosts_unavailable D,
    currentRHB_supercharges_unavailable D,
    currentRHB_modelEnergy_not_P0 D⟩

end GradePoincareSeparation

-- ============================================================================
-- Section 3: End-to-End RHB-to-`Sp₂` / Siegel / PG / Souriau Intertwiner
-- ============================================================================

section RHBSp2SiegelEndToEnd

/-- Equivalence `NambuIdx m ≃ Fin (2 * d)` induced by an indexing `e : m ≃ Fin d`. -/
def nambuFinEquiv {m : Type*} {d : ℕ} (e : m ≃ Fin d) : NambuIdx m ≃ Fin (2 * d) :=
  (Equiv.sumCongr e e).trans (sumFinEquivTwoMul d)

/-- Complex Nambu–Gor'kov Hamiltonian `nambuRe + i * nambuIm` on `Fin (2 * d)` induced
    from parity-block single-particle `(h_re, h_im)` and pairing `(Δ_re, Δ_im)` data. -/
noncomputable def rhbComplexHamiltonian
    {β : Type*} [DecidableEq β]
    {ι : β → Type*}
    {d : ℕ} (e : BlockIdx β ι ≃ Fin d)
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  let ne := nambuFinEquiv e
  (Matrix.reindex ne ne (nambuRe (blockDirectSum h_re) Δ_re)).map Complex.ofReal +
    Complex.I • (Matrix.reindex ne ne (nambuIm (blockDirectSum h_im) Δ_im)).map Complex.ofReal

/-- Under symmetric `(h_re, Δ_re)` (`star h_re = h_re`, `star Δ_re = -Δ_re`) and
    skew-symmetric `(h_im, Δ_im)` (`star h_im = -h_im`, `star Δ_im = -Δ_im`),
    `rhbComplexHamiltonian` is Hermitian (`star H = H`). -/
theorem rhbComplexHamiltonian_hermitian
    {β : Type*} [DecidableEq β]
    {ι : β → Type*}
    {d : ℕ} (e : BlockIdx β ι ≃ Fin d)
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im) :
    star (rhbComplexHamiltonian e h_re h_im Δ_re Δ_im) =
      rhbComplexHamiltonian e h_re h_im Δ_re Δ_im := by
  have hReSA : star (nambuRe (blockDirectSum h_re) Δ_re) =
      nambuRe (blockDirectSum h_re) Δ_re := by
    have hbh : star (blockDirectSum h_re) = blockDirectSum h_re := by
      rw [blockDirectSum_star]; exact congrArg blockDirectSum (funext hh_re)
    change (nambuRe (blockDirectSum h_re) Δ_re)ᵀ = nambuRe (blockDirectSum h_re) Δ_re
    unfold nambuRe
    rw [Matrix.fromBlocks_transpose]
    change Matrix.fromBlocks (star (blockDirectSum h_re)) (star (-Δ_re)) (star Δ_re)
        (star (-blockDirectSum h_re)) =
      Matrix.fromBlocks (blockDirectSum h_re) Δ_re (-Δ_re) (-blockDirectSum h_re)
    rw [hbh, star_neg, hΔ_re, neg_neg, star_neg, hbh]
  have hImSkew : star (nambuIm (blockDirectSum h_im) Δ_im) =
      -nambuIm (blockDirectSum h_im) Δ_im := by
    have hbh : star (blockDirectSum h_im) = -blockDirectSum h_im := by
      rw [blockDirectSum_star]
      change Matrix.blockDiagonal' (fun b => star (h_im b)) = -Matrix.blockDiagonal' h_im
      rw [← Matrix.blockDiagonal'_neg]
      exact congrArg Matrix.blockDiagonal' (funext hh_im)
    change (nambuIm (blockDirectSum h_im) Δ_im)ᵀ = -nambuIm (blockDirectSum h_im) Δ_im
    unfold nambuIm
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    change Matrix.fromBlocks (star (blockDirectSum h_im)) (star Δ_im) (star Δ_im)
        (star (blockDirectSum h_im)) =
      Matrix.fromBlocks (-blockDirectSum h_im) (-Δ_im) (-Δ_im) (-blockDirectSum h_im)
    rw [hbh, hΔ_im]
  have hMapRe : star ((Matrix.reindex (nambuFinEquiv e) (nambuFinEquiv e)
      (nambuRe (blockDirectSum h_re) Δ_re)).map Complex.ofReal) =
      (Matrix.reindex (nambuFinEquiv e) (nambuFinEquiv e)
        (nambuRe (blockDirectSum h_re) Δ_re)).map Complex.ofReal := by
    ext i j
    have hij := congrFun (congrFun hReSA ((nambuFinEquiv e).symm j)) ((nambuFinEquiv e).symm i)
    simpa [Matrix.star_apply, Matrix.reindex_apply] using (congrArg Complex.ofReal hij).symm
  have hMapIm : star ((Matrix.reindex (nambuFinEquiv e) (nambuFinEquiv e)
      (nambuIm (blockDirectSum h_im) Δ_im)).map Complex.ofReal) =
      -((Matrix.reindex (nambuFinEquiv e) (nambuFinEquiv e)
        (nambuIm (blockDirectSum h_im) Δ_im)).map Complex.ofReal) := by
    ext i j
    have hij := congrFun (congrFun hImSkew ((nambuFinEquiv e).symm i)) ((nambuFinEquiv e).symm j)
    have htr : nambuIm (blockDirectSum h_im) Δ_im ((nambuFinEquiv e).symm j)
        ((nambuFinEquiv e).symm i) =
        -nambuIm (blockDirectSum h_im) Δ_im ((nambuFinEquiv e).symm i)
          ((nambuFinEquiv e).symm j) := by
      simpa [Matrix.star_apply] using hij
    simpa [Matrix.star_apply, Matrix.reindex_apply] using congrArg Complex.ofReal htr
  unfold rhbComplexHamiltonian
  rw [star_add, star_smul, Complex.star_def, Complex.conj_I, hMapRe, hMapIm, neg_smul, smul_neg,
    neg_neg]

/-- Compatibility with `RelativisticNambuPeirceKreinRHB.kreinMajoranaPack`:
    packing `rhbComplexHamiltonian` (pre-reindex) recovers the exact four blocks of
    `doubledReal (nambuRe ...) (nambuIm ...)` underlying `nambuEmbed`. -/
theorem rhbComplex_kreinMajorana_eq_nambuEmbed_blocks
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ) :
    let X : Matrix (NambuIdx (BlockIdx β ι)) (NambuIdx (BlockIdx β ι)) ℂ :=
      (nambuRe (blockDirectSum h_re) Δ_re).map Complex.ofReal +
        Complex.I • (nambuIm (blockDirectSum h_im) Δ_im).map Complex.ofReal
    (kreinMajoranaPack X).toBlocks₁₁ =
      InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal
        (nambuRe (blockDirectSum h_re) Δ_re) (nambuIm (blockDirectSum h_im) Δ_im) 0 0 ∧
    (kreinMajoranaPack X).toBlocks₁₂ =
      InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal
        (nambuRe (blockDirectSum h_re) Δ_re) (nambuIm (blockDirectSum h_im) Δ_im) 0 1 ∧
    (kreinMajoranaPack X).toBlocks₂₁ =
      InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal
        (nambuRe (blockDirectSum h_re) Δ_re) (nambuIm (blockDirectSum h_im) Δ_im) 1 0 ∧
    (kreinMajoranaPack X).toBlocks₂₂ =
      InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal
        (nambuRe (blockDirectSum h_re) Δ_re) (nambuIm (blockDirectSum h_im) Δ_im) 1 1 :=
  kreinMajoranaPack_eq_doubledReal_blocks
    (nambuRe (blockDirectSum h_re) Δ_re) (nambuIm (blockDirectSum h_im) Δ_im)

/-- Lift parity-block Nambu–Gor'kov data and a `SouriauNuclearThermodynamicsKernel`
    spectral partition scale `β := souriauZ k > 0` into `RHBSp2SiegelIntertwiner.RHBNambuDatum`. -/
noncomputable def rhbSouriauNambuDatum
    {β : Type*} [DecidableEq β]
    {ι : β → Type*}
    {d s : ℕ} [NeZero s] (e : BlockIdx β ι ≃ Fin d)
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (k : Fin s → ℝ) : RHBNambuDatum (2 * d) where
  h := rhbComplexHamiltonian e h_re h_im Δ_re Δ_im
  h_herm := rhbComplexHamiltonian_hermitian e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im
  β := souriauZ k
  β_pos := souriauZ_pos k

/-- Every `RHBNambuDatum n` embeds strictly inside `OperatorSiegelDomain (M_n(ℂ))`:
    `IsStrictPosIm (rhbSiegelPoint R)` via `rhbSiegelPoint_opIm`. -/
theorem rhbSiegelPoint_isStrictPosIm {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    IsStrictPosIm (rhbSiegelPoint R) := by
  refine ⟨R.β, R.β_pos, ?_⟩
  rw [rhbSiegelPoint_opIm R, Algebra.algebraMap_eq_smul_one]
  rfl

/-- `Sp2 (M_n(ℂ))` Möbius transformations preserve `IsStrictPosIm` on `rhbSiegelPoint R`. -/
theorem rhbSiegelPoint_mobius_isStrictPosIm {n : ℕ} [DecidableEq (Fin n)]
    (R : RHBNambuDatum n) (g : Sp2 (Matrix (Fin n) (Fin n) ℂ))
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hu : Sp2.j g (rhbSiegelPoint R) = u) :
    IsStrictPosIm (Sp2.mobius g (rhbSiegelPoint R) u) :=
  isStrictPosIm_mobius g (rhbSiegelPoint R) u hu (rhbSiegelPoint_isStrictPosIm R)

/-- **End-to-End RHB-to-`Sp₂` / Siegel / Potapov–Ginzburg / Souriau Intertwiner:**
    Unifies the parity-block Nambu–Gor'kov lift `R := rhbSouriauNambuDatum ... k`,
    the `OperatorSiegelDomain` positivity preservation under `Sp2.mobius`,
    `rhb_souriau_momentum_equivariant` (`Sp2.souriau_momentum_modular_law`),
    `rhb_cayley_defect_equivariant` (`cayley_mobius_defect_eq`),
    `pgTransform_defect_eq` relative to the Nambu particle/hole star projection
    `P_nambu := nambuParticleProjC d`, and the thermodynamic bounds from
    `SouriauNuclearThermodynamicsKernel` (`souriau_legendre_entropy_identity`,
    `souriau_entropy_nonneg`, `bkmMetric_psd`). -/
theorem rhb_sp2_siegel_pg_souriau_intertwiner
    {β : Type*} [DecidableEq β]
    {ι : β → Type*}
    {d s m : ℕ} [NeZero s] (e : BlockIdx β ι ≃ Fin d)
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (k : Fin s → ℝ)
    (W_bkm : Fin s → Fin s → ℝ) (hW : ∀ i j, 0 ≤ W_bkm i j)
    (O_bkm : Fin m → Fin s → Fin s → ℝ) (v_bkm : Fin m → ℝ)
    (g : Sp2 (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ))
    (u v : (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)ˣ)
    (hu : Sp2.j g (rhbSiegelPoint
      (rhbSouriauNambuDatum e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im k)) = u)
    (hv : (v : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) =
      Sp2.mobius g (rhbSiegelPoint
        (rhbSouriauNambuDatum e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im k)) u +
      Complex.I • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ))
    (g_scat : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (u_pg : (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)ˣ)
    (hu_pg : (u_pg : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) =
      complementIdempotent (nambuParticleProjC d) * g_scat + nambuParticleProjC d) :
    let R := rhbSouriauNambuDatum e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im k
    let Z_RHB := rhbSiegelPoint R
    let W_mob := Sp2.mobius g Z_RHB u
    let jZ := Sp2.j g Z_RHB
    let W_cayley := (W_mob - Complex.I • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)) *
      (↑v⁻¹ : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    let P_nambu := nambuParticleProjC d
    -- 1. Operator Siegel domain membership and preservation under `Sp2.mobius`:
    (IsStrictPosIm Z_RHB ∧ IsStrictPosIm W_mob) ∧
    -- 2. RHB Souriau momentum equivariance (`(j Q j*) * (W - W*) = 1`):
    ((jZ * rhbSouriauMomentum R * star jZ) * (W_mob - star W_mob) = 1 ∧
      (W_mob - star W_mob) * (jZ * rhbSouriauMomentum R * star jZ) = 1) ∧
    -- 3. RHB Cayley–Siegel defect equivariance:
    (1 - star W_cayley * W_cayley =
      (4 * (R.β : ℂ)) •
        (star (↑(v * u)⁻¹ : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) *
          (↑(v * u)⁻¹ : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ))) ∧
    -- 4. Potapov–Ginzburg Nambu Bogoliubov defect identity relative to `P_nambu`:
    (1 - star (pgTransform P_nambu g_scat u_pg) * pgTransform P_nambu g_scat u_pg =
      star (↑u_pg⁻¹ : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) *
        (cartanInvolution P_nambu - star g_scat * cartanInvolution P_nambu * g_scat) *
        (↑u_pg⁻¹ : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)) ∧
    -- 5. Souriau–Legendre entropy identity, entropy non-negativity & BKM PSD:
    (Real.log (souriauZ k) + ∑ i : Fin s, souriauProb k i * k i =
        -∑ i : Fin s, souriauProb k i * Real.log (souriauProb k i) ∧
      0 ≤ -∑ i : Fin s, souriauProb k i * Real.log (souriauProb k i) ∧
      0 ≤ ∑ a : Fin m, ∑ c : Fin m, v_bkm a * bkmMetric W_bkm O_bkm a c * v_bkm c) := by
  intro R Z_RHB W_mob jZ W_cayley P_nambu
  refine ⟨⟨rhbSiegelPoint_isStrictPosIm R, rhbSiegelPoint_mobius_isStrictPosIm R g u hu⟩,
    rhb_souriau_momentum_equivariant R g u hu,
    rhb_cayley_defect_equivariant R g u v hu hv,
    pgTransform_defect_eq P_nambu g_scat (nambuParticleProjC_isStarProjection d) u_pg hu_pg,
    ⟨souriau_legendre_entropy_identity k, souriau_entropy_nonneg k,
      bkmMetric_psd W_bkm O_bkm hW v_bkm⟩⟩

/-- Concrete 4-block `(++, -+, +-, --)` Nambu–Dirac specialization (`d = 2`) of
    `pgTransform_defect_eq` using `P_nambu4 := pPP + pMP` and `tauZ4`. -/
theorem nambu4_pgTransform_defect_eq
    (g_scat : Matrix (Fin 4) (Fin 4) ℂ) (u_pg : (Matrix (Fin 4) (Fin 4) ℂ)ˣ)
    (hu_pg : (u_pg : Matrix (Fin 4) (Fin 4) ℂ) =
      complementIdempotent ((pPP : Matrix (Fin 4) (Fin 4) ℂ) + pMP) * g_scat +
        ((pPP : Matrix (Fin 4) (Fin 4) ℂ) + pMP)) :
    let P_nambu4 : Matrix (Fin 4) (Fin 4) ℂ := pPP + pMP
    1 - star (pgTransform P_nambu4 g_scat u_pg) * pgTransform P_nambu4 g_scat u_pg =
      star (↑u_pg⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) *
        (InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4 -
          star g_scat * InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB.tauZ4 * g_scat) *
        (↑u_pg⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro P_nambu4
  have hP := pPP_add_pMP_isStarProjection
  have hpg := pgTransform_defect_eq P_nambu4 g_scat hP.1 u_pg hu_pg
  rwa [hP.2] at hpg

/-- Index equivalence `(Fin 4 × Fin n) ≃ Fin (4 * n)` for flattening `4N × 4N` isospin–Nambu
    block matrices `pnNambu4H` into `Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ`. -/
def isospinBlock4Equiv (n : ℕ) : Fin 4 × Fin n ≃ Fin (4 * n) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Flatten and lift a Hermitian `T = 0 ⊕ T = 1` proton–neutron Nambu Hamiltonian `pnNambu4H`
    together with `SouriauNuclearThermodynamicsKernel` partition weight `souriauZ k > 0`
    into `RHBSp2SiegelIntertwiner.RHBNambuDatum (4 * n)`. -/
noncomputable def pnNambu4H_souriau_datum {n s : ℕ} [NeZero s]
    (hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ)
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn)
    (hΔpp : Δppᵀ = -Δpp) (hΔnn : Δnnᵀ = -Δnn)
    (hΔT1 : ΔT1ᵀ = -ΔT1) (hΔT0 : ΔT0ᵀ = ΔT0)
    (k : Fin s → ℝ) : RHBNambuDatum (4 * n) where
  h := Matrix.reindex (isospinBlock4Equiv n) (isospinBlock4Equiv n)
    (Matrix.of fun p q : Fin 4 × Fin n => pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0 p.1 q.1 p.2 q.2)
  h_herm := by
    have hHerm := pnNambu4H_hermitian (hpn := hpn) hhp hhn hΔpp hΔnn hΔT1 hΔT0
    ext i j
    have hij := congrFun (congrFun (congrFun (congrFun hHerm
      ((isospinBlock4Equiv n).symm i).1) ((isospinBlock4Equiv n).symm j).1)
      ((isospinBlock4Equiv n).symm i).2) ((isospinBlock4Equiv n).symm j).2
    simpa [Matrix.star_apply, Matrix.reindex_apply, Matrix.conjTranspose_apply] using hij
  β := souriauZ k
  β_pos := souriauZ_pos k

theorem pnNambu4H_souriau_isStrictPosIm {n s : ℕ} [NeZero s]
    (hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ)
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn)
    (hΔpp : Δppᵀ = -Δpp) (hΔnn : Δnnᵀ = -Δnn)
    (hΔT1 : ΔT1ᵀ = -ΔT1) (hΔT0 : ΔT0ᵀ = ΔT0)
    (k : Fin s → ℝ) :
    IsStrictPosIm (rhbSiegelPoint
      (pnNambu4H_souriau_datum hp hn hpn Δpp Δnn ΔT1 ΔT0 hhp hhn hΔpp hΔnn hΔT1 hΔT0 k)) :=
  rhbSiegelPoint_isStrictPosIm _

end RHBSp2SiegelEndToEnd

-- ============================================================================
-- Section 4: Per-Carrier Non-Commutativity Witnesses (OpenGauss T16)
-- ============================================================================

section NonCommutativityWitnesses

/-- Non-commutativity witness on `Matrix (Fin 2 × TripIdx (NambuIdx (Fin 1))) ... ℝ`. -/
theorem rhb_tripotent_real_noncomm_witness :
    let A : RHBMat Unit (fun _ => Fin 1) := gradeP2Witness (NambuIdx (BlockIdx Unit (fun _ => Fin 1)))
    let B : RHBMat Unit (fun _ => Fin 1) := gradeM2Witness (NambuIdx (BlockIdx Unit (fun _ => Fin 1)))
    A * B ≠ B * A := by
  intro A B h
  have h00 := congrFun (congrFun h (0, .inl 0)) (0, .inl 0)
  simp [A, B, gradeP2Witness, gradeM2Witness, doubledRealMat,
    InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge.doubledReal,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two] at h00

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem nambu2C_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem nambu2R_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem nambu4R_noncomm_witness :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

/-- Non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem nambu4C_noncomm_witness :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

end NonCommutativityWitnesses

-- ============================================================================
-- Section 5: Axiom Footprint Verification
-- ============================================================================

#print axioms nambuParticleProjC_isStarProjection
#print axioms cartanInvolution_nambuParticleProjC
#print axioms mixedHessian_proj_eq_nambuProj
#print axioms relNambu4_eq_flatLegendre2
#print axioms pPP_add_pMP_isStarProjection
#print axioms unitaryConj_nambuProjPlus_intertwiner
#print axioms rhbRep_mem_observables
#print axioms unitaryConj_preserves_observables_J_phase
#print axioms unitaryConj_preserves_tripFrame_grades
#print axioms frechetDerivation_preserves_observables
#print axioms rhb_paraKahler_symmetry_frechet_intertwiner
#print axioms nambu_sp2_symplectic_paraKahler_compat
#print axioms gradeM2Witness_mem_gradeM2
#print axioms rhb_grade0_pair_poincare_separation
#print axioms rhbComplexHamiltonian_hermitian
#print axioms rhbComplex_kreinMajorana_eq_nambuEmbed_blocks
#print axioms rhbSiegelPoint_isStrictPosIm
#print axioms rhbSiegelPoint_mobius_isStrictPosIm
#print axioms rhb_sp2_siegel_pg_souriau_intertwiner
#print axioms nambu4_pgTransform_defect_eq
#print axioms pnNambu4H_souriau_isStrictPosIm

end InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge
