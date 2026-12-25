/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic

/-!
# Chiral Bag / Meissner Boundary and Chiral Circular Birefringence

This module formalizes the two mathematical pillars of R3 for a chiral-bag /
2SC color-superconducting gluon-liquid soliton:

1. **Part A — Spherical Cavity / Log-Det Barrier Boundary & Normal Flux Expulsion**:
   - Models the anisotropic local permeability tensor `cavityMetric epsR epsT` in
     `InfoGeometry.Analysis.SelfConcordant.PosDefCone 3` with exact determinant
     `epsR * epsT ^ 2`.
   - Proves that the log-determinant barrier `-Real.log det` diverges to `+∞` as
     `det → 0+` and specifically as the normal permeability `epsR → 0+` for fixed
     `epsT > 0`.
   - Proves that the tangential flux projector `tangentialFluxProj = 1 - normalFluxProj`
     is idempotent and expels radial normal flux, and that bounded cavity field energy
     uniformly in `epsR > 0` forces `radialNormalVec ⬝ᵥ B = 0` (`B 0 = 0`,
     `tangentialFluxProj *ᵥ B = B`).
   - Anchors `normalFluxProj` into the Peirce vortex-mass and chiral parity cut
     formalism (`opVortexMassSq` and `invS`, the exact underlying definition of
     `ChiralCondensateGMORBanksCasherNJLPoset.chiralGamma5`; the GMOR module was inspected
     as an anchor, while direct `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic` import
     is used here so `lake build` is not blocked by the pre-existing dirty
     `ArnoldParaKahlerBCFW.lean`).

2. **Part B — Chern–Simons / `μ₅` Helicity Operator & Chiral Circular Birefringence**:
   - Constructs the `2 × 2` transverse Pauli helicity operator `sigma2Mat` and the
     effective dispersion matrix `dispersionMatrix k mg kappa` with exact LCP/RCP
     eigenvalues `omegaPlusSq k mg kappa` and `omegaMinusSq k mg kappa` (`h = ±1`)
     and determinant equal to their product.
   - Establishes strict birefringent splitting `omegaPlusSq - omegaMinusSq = 2 * kappa * k ≠ 0`
     and distinct phase velocities `vp ≠ vm` for `k ≠ 0` and `kappa ≠ 0`.
   - Establishes the exact helical-instability windows:
     `0 < k < kappa` when `mg = 0` (`kappa > 0`), `kappa < k < 0` when `mg = 0` (`kappa < 0`),
     and the exact discriminant threshold `kappa ^ 2 > 4 * mg ^ 2` with root interval
     `((kappa - √(kappa^2 - 4*mg^2))/2, (kappa + √(kappa^2 - 4*mg^2))/2)` when `mg > 0`,
     plus global stabilization `0 ≤ omegaPlusSq, 0 ≤ omegaMinusSq` when `kappa ^ 2 ≤ 4 * mg ^ 2`.

## Epistemic Boundary

#### BUCKET 1: CLOSED FINITE & ANALYTIC THEOREMS
- All `Matrix (Fin 3) (Fin 3) ℝ` and `Matrix (Fin 2) (Fin 2) ℂ` algebraic identities,
  `PosDefCone 3` determinant, `Tendsto ... atTop` log-det barrier blowup, and quadratic
  helical-instability threshold equivalences are kernel-checked in native Mathlib.

#### BUCKET 2: CONDITIONAL EFFECTIVE-THEORY THEOREMS
- Flux expulsion from bounded cavity energy and birefringence / Meissner stabilization hold
  under the explicit anisotropic cavity permeability model and effective Chern–Simons
  dispersion matrix `dispersionMatrix k mg kappa`.

#### BUCKET 3: OPEN CLOSURE DEBT
- Derivation of the effective parameters `(mg, kappa, epsR, epsT)` from a full
  non-perturbative 4D QCD path integral is outside the scope of this algebraic/dispersion module.
-/

noncomputable section

namespace InfoGeometry.Canonical.ChiralBagMeissnerBirefringence

open InfoGeometry.Analysis.SelfConcordant
open CanonicalTwoSheetedInductiveColimit
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge
open InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
open scoped Matrix

/-! ===========================================================================
    PART A: Spherical Cavity / Log-Det Barrier Boundary & Normal Flux Expulsion
    =========================================================================== -/

/-- Anisotropic radial/tangential cavity permeability metric `diag(epsR, epsT, epsT)`. -/
def cavityMetric (epsR epsT : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![epsR, epsT, epsT]

/-- Radial outward unit normal vector `e_r = (1, 0, 0)` in the local cavity frame. -/
def radialNormalVec : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Rank-1 orthogonal projector onto the radial normal direction. -/
def normalFluxProj : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- Off-diagonal shear matrix coupling radial and tangential cavity directions. -/
def cavityShear3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- Orthogonal projector onto the tangential boundary directions `1 - normalFluxProj`. -/
def tangentialFluxProj : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - normalFluxProj

/-- Local magnetic field energy density in the anisotropic cavity metric. -/
def cavityFieldEnergy (epsR epsT : ℝ) (B : Fin 3 → ℝ) : ℝ :=
  (B 0) ^ 2 / epsR + ((B 1) ^ 2 + (B 2) ^ 2) / epsT

/-- Concrete non-commutativity pair in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm_pair :
    normalFluxProj * cavityShear3 ≠ cavityShear3 * normalFluxProj := by
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp [normalFluxProj, cavityShear3, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm_witness :
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
      normalFluxProj * cavityShear3 ≠ cavityShear3 * normalFluxProj :=
  ⟨⟨normalFluxProj, cavityShear3, mat3_real_noncomm_pair⟩, mat3_real_noncomm_pair⟩

/-- Instantiation of `cavityMetric epsR epsT` inside `PosDefCone 3` for `epsR, epsT > 0`. -/
def cavityPosDefCone (epsR epsT : ℝ) (hR : 0 < epsR) (hT : 0 < epsT) : PosDefCone 3 where
  mat := cavityMetric epsR epsT
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cavityMetric, Matrix.diagonal]
  posDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [cavityMetric, Matrix.diagonal]
    · have hdot : star x ⬝ᵥ (cavityMetric epsR epsT) *ᵥ x =
          epsR * (x 0) ^ 2 + epsT * (x 1) ^ 2 + epsT * (x 2) ^ 2 := by
        simp [cavityMetric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
        ring
      rw [hdot]
      have hx0 : 0 ≤ epsR * (x 0) ^ 2 := mul_nonneg hR.le (sq_nonneg _)
      have hx1 : 0 ≤ epsT * (x 1) ^ 2 := mul_nonneg hT.le (sq_nonneg _)
      have hx2 : 0 ≤ epsT * (x 2) ^ 2 := mul_nonneg hT.le (sq_nonneg _)
      by_contra hle
      push Not at hle
      have h0 : epsR * (x 0) ^ 2 = 0 := by linarith
      have h1 : epsT * (x 1) ^ 2 = 0 := by linarith
      have h2 : epsT * (x 2) ^ 2 = 0 := by linarith
      have x0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hR.ne')
      have x1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hT.ne')
      have x2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hT.ne')
      apply hx
      ext i
      fin_cases i <;> simp [x0, x1, x2]
  det_pos := by
    rw [cavityMetric, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity

/-- Exact determinant formula for the cavity cone element `epsR * epsT ^ 2`. -/
theorem cavity_pos_def_cone_det (epsR epsT : ℝ) (hR : 0 < epsR) (hT : 0 < epsT) :
    (cavityPosDefCone epsR epsT hR hT).mat.det = epsR * epsT ^ 2 := by
  simp only [cavityPosDefCone, cavityMetric, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The log-determinant barrier `-Real.log d` blows up to `+∞` as `d → 0+`. -/
theorem log_det_barrier_tendsto_at_top_as_det_zero :
    Filter.Tendsto (fun d : ℝ => -Real.log d) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- For fixed tangential permeability `epsT > 0`, the cavity log-det barrier diverges to `+∞`
as the radial normal permeability `epsR → 0+`. -/
theorem cavity_barrier_blowup_as_normal_permeability_zero (epsT : ℝ) (hT : 0 < epsT) :
    Filter.Tendsto (fun epsR : ℝ => -Real.log (epsR * epsT ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hmul : Filter.Tendsto (fun epsR : ℝ => epsR * epsT ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun epsR : ℝ => epsR * epsT ^ 2) :=
        continuous_id.mul continuous_const
      have ht : Filter.Tendsto (fun epsR : ℝ => epsR * epsT ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht
    · filter_upwards [self_mem_nhdsWithin] with epsR hR
      exact mul_pos hR (sq_pos_of_pos hT)
  exact log_det_barrier_tendsto_at_top_as_det_zero.comp hmul

/-- The tangential projector is idempotent, orthogonal to `normalFluxProj`, and annihilates
the radial normal component of any vector `B`. -/
theorem tangential_flux_proj_idempotent_and_expels_normal :
    tangentialFluxProj * tangentialFluxProj = tangentialFluxProj ∧
      normalFluxProj * tangentialFluxProj = 0 ∧
      ∀ B : Fin 3 → ℝ, radialNormalVec ⬝ᵥ (tangentialFluxProj.mulVec B) = 0 := by
  have hP2 : normalFluxProj * normalFluxProj = normalFluxProj := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normalFluxProj, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · unfold tangentialFluxProj
    calc
      (1 - normalFluxProj) * (1 - normalFluxProj)
          = 1 - normalFluxProj - normalFluxProj + normalFluxProj * normalFluxProj := by
        noncomm_ring
      _ = 1 - normalFluxProj := by rw [hP2]; abel
  · unfold tangentialFluxProj
    rw [mul_sub, mul_one, hP2, sub_self]
  · intro B
    simp [radialNormalVec, tangentialFluxProj, normalFluxProj, dotProduct,
      Matrix.mulVec, Fin.sum_univ_three]

/-- If the cavity field energy remains uniformly bounded as `epsR → 0+` (for fixed `epsT > 0`),
then the radial normal flux component must vanish (`radialNormalVec ⬝ᵥ B = 0`, `B 0 = 0`) and
`B` is purely tangential (`tangentialFluxProj *ᵥ B = B`). -/
theorem normal_flux_expulsion_from_bounded_energy (epsT : ℝ) (hT : 0 < epsT) (B : Fin 3 → ℝ)
    (hB : ∃ M : ℝ, ∀ epsR > 0, cavityFieldEnergy epsR epsT B ≤ M) :
    radialNormalVec ⬝ᵥ B = 0 ∧ B 0 = 0 ∧ tangentialFluxProj.mulVec B = B := by
  rcases hB with ⟨M, hM⟩
  have hB0 : B 0 = 0 := by
    by_contra hne
    have hsq : 0 < (B 0) ^ 2 := sq_pos_of_ne_zero hne
    set denom : ℝ := max M 0 + 1
    have hden : 0 < denom := by positivity
    set epsR : ℝ := (B 0) ^ 2 / denom
    have hepsR : 0 < epsR := div_pos hsq hden
    have hbound := hM epsR hepsR
    have htan : 0 ≤ ((B 1) ^ 2 + (B 2) ^ 2) / epsT := div_nonneg (by positivity) hT.le
    have hrad : (B 0) ^ 2 / epsR = denom := by
      dsimp [epsR]
      field_simp [hsq.ne', hden.ne']
    have hle : denom ≤ M := by
      have : (B 0) ^ 2 / epsR ≤ cavityFieldEnergy epsR epsT B := by
        unfold cavityFieldEnergy
        linarith
      linarith
    have hMle : M ≤ max M 0 := le_max_left M 0
    linarith
  refine ⟨?_, hB0, ?_⟩
  · simp [radialNormalVec, dotProduct, Fin.sum_univ_three, hB0]
  · ext i
    fin_cases i <;>
      simp [tangentialFluxProj, normalFluxProj, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hB0]

/-- Anchor linking the cavity radial projector `normalFluxProj` to the Peirce vortex mass squared
`opVortexMassSq` and the chiral parity involution `invS` (the exact underlying definition of
`ChiralCondensateGMORBanksCasherNJLPoset.chiralGamma5`, imported directly from
`InfoGeometry.OperatorAlgebra.PeirceSpine.Basic` so the build is not blocked by the pre-existing
dirty `ArnoldParaKahlerBCFW.lean`). -/
theorem chiral_bag_peirce_vortex_cut :
    normalFluxProj * normalFluxProj = normalFluxProj ∧
      star normalFluxProj = normalFluxProj ∧
      invS normalFluxProj * invS normalFluxProj = 1 ∧
      opVortexMassSq normalFluxProj cavityShear3 (star cavityShear3) =
        !![(4 : ℝ), 0, 0; 0, 4, 0; 0, 0, 0] ∧
      opHiggsMassOperator normalFluxProj cavityShear3 (star cavityShear3)
        (invS normalFluxProj) =
        -(opVortexMassSq normalFluxProj cavityShear3 (star cavityShear3) *
          invS normalFluxProj) := by
  have hP2 : normalFluxProj * normalFluxProj = normalFluxProj := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normalFluxProj, Matrix.mul_apply, Fin.sum_univ_three]
  have hPs : star normalFluxProj = normalFluxProj := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normalFluxProj]
  have hGamma : invS normalFluxProj * invS normalFluxProj = 1 := by
    unfold invS
    peirce_nf hP2
  have hShearStar : star cavityShear3 = cavityShear3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cavityShear3]
  have hMass : opVortexMassSq normalFluxProj cavityShear3 (star cavityShear3) =
      !![(4 : ℝ), 0, 0; 0, 4, 0; 0, 0, 0] := by
    rw [hShearStar]
    unfold opVortexMassSq opQuadraticCoupling genV anticomm conePlus coneMinus
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normalFluxProj, cavityShear3, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three, zsmul_eq_mul]
  have hHiggs :
      opHiggsMassOperator normalFluxProj cavityShear3 (star cavityShear3) (invS normalFluxProj) =
        -(opVortexMassSq normalFluxProj cavityShear3 (star cavityShear3) *
          invS normalFluxProj) := by
    unfold opHiggsMassOperator opNegativeAdjointSquare derivSqPhi opVortexMassSq
      opQuadraticCoupling invS
    rw [show (4 : ℤ) • genV normalFluxProj cavityShear3 (star cavityShear3) =
        genV normalFluxProj cavityShear3 (star cavityShear3) +
        genV normalFluxProj cavityShear3 (star cavityShear3) +
        genV normalFluxProj cavityShear3 (star cavityShear3) +
        genV normalFluxProj cavityShear3 (star cavityShear3) from by
      rw [show (4 : ℤ) = 2 + 2 by rfl, add_zsmul, two_zsmul]; abel]
    peirce_nf hP2
  exact ⟨hP2, hPs, hGamma, hMass, hHiggs⟩

/-! ===========================================================================
    PART B: Chern–Simons / `μ₅` Helicity Operator & Chiral Birefringence
    =========================================================================== -/

/-- First Pauli matrix `σ₁` in the 2D transverse polarization plane. -/
def sigma1Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Second Pauli matrix `σ₂` generating circular helicity in the transverse plane. -/
def sigma2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Circular helicity polarization vector `(1, h * i)` (`h = ±1` for RCP/LCP modes). -/
def helicityVec (h : ℝ) : Fin 2 → ℂ :=
  ![1, (h : ℂ) * Complex.I]

/-- Effective `2 × 2` transverse Chern–Simons / `μ₅` gluon dispersion matrix. -/
def dispersionMatrix (k mg kappa : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((k ^ 2 + mg ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((kappa * k : ℝ) : ℂ) • sigma2Mat

/-- Effective dispersion branch `ω²(h) = k² + m_g² + h * κ * k`. -/
def omegaSq (h k mg kappa : ℝ) : ℝ :=
  k ^ 2 + mg ^ 2 + h * kappa * k

/-- Positive-helicity (`h = +1`) dispersion branch `ω₊²(k) = k² + m_g² + κ k`. -/
def omegaPlusSq (k mg kappa : ℝ) : ℝ :=
  omegaSq 1 k mg kappa

/-- Negative-helicity (`h = -1`) dispersion branch `ω₋²(k) = k² + m_g² - κ k`. -/
def omegaMinusSq (k mg kappa : ℝ) : ℝ :=
  omegaSq (-1) k mg kappa

/-- Squared phase velocity `v² = ω² / k²`. -/
def phaseVelSq (ωSq k : ℝ) : ℝ :=
  ωSq / k ^ 2

/-- Concrete non-commutativity pair in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm_pair :
    sigma1Mat * sigma2Mat ≠ sigma2Mat * sigma1Mat := by
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp [sigma1Mat, sigma2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply hI
  linear_combination h00 / 2

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm_witness :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
      sigma1Mat * sigma2Mat ≠ sigma2Mat * sigma1Mat :=
  ⟨⟨sigma1Mat, sigma2Mat, mat2_complex_noncomm_pair⟩, mat2_complex_noncomm_pair⟩

/-- `sigma2Mat` squares to the identity and is Hermitian. -/
theorem sigma2_mat_sq_and_hermitian :
    sigma2Mat * sigma2Mat = 1 ∧ sigma2Matᴴ = sigma2Mat := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma2Mat, Matrix.conjTranspose_apply]

/-- `helicityVec 1` and `helicityVec (-1)` are exact eigenvectors of `dispersionMatrix k mg kappa`
with eigenvalues `omegaPlusSq k mg kappa` and `omegaMinusSq k mg kappa`. -/
theorem dispersion_matrix_helicity_eigenvalues (k mg kappa : ℝ) :
    dispersionMatrix k mg kappa *ᵥ helicityVec 1 =
      (omegaPlusSq k mg kappa : ℂ) • helicityVec 1 ∧
    dispersionMatrix k mg kappa *ᵥ helicityVec (-1) =
      (omegaMinusSq k mg kappa : ℂ) • helicityVec (-1) := by
  constructor
  · ext i
    fin_cases i
    · simp [dispersionMatrix, helicityVec, sigma2Mat, omegaPlusSq, omegaSq,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [dispersionMatrix, helicityVec, sigma2Mat, omegaPlusSq, omegaSq,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · ext i
    fin_cases i
    · simp [dispersionMatrix, helicityVec, sigma2Mat, omegaMinusSq, omegaSq,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [dispersionMatrix, helicityVec, sigma2Mat, omegaMinusSq, omegaSq,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

/-- The determinant of `dispersionMatrix k mg kappa` equals the product of its two helicity
eigenvalues `omegaPlusSq k mg kappa * omegaMinusSq k mg kappa`. -/
theorem dispersion_matrix_det_eq_prod (k mg kappa : ℝ) :
    (dispersionMatrix k mg kappa).det =
      ((omegaPlusSq k mg kappa * omegaMinusSq k mg kappa : ℝ) : ℂ) := by
  simp only [dispersionMatrix, sigma2Mat, omegaPlusSq, omegaMinusSq, omegaSq,
    Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact birefringent frequency-squared splitting `ω₊² - ω₋² = 2 κ k`. -/
theorem birefringent_splitting_eq (k mg kappa : ℝ) :
    omegaPlusSq k mg kappa - omegaMinusSq k mg kappa = 2 * kappa * k := by
  unfold omegaPlusSq omegaMinusSq omegaSq
  ring

/-- For nonzero wavevector `k ≠ 0` and coupling `kappa ≠ 0`, the birefringent splitting is
strictly nonzero (`ω₊² ≠ ω₋²`). -/
theorem birefringent_splitting_ne_zero (k mg kappa : ℝ) (hk : k ≠ 0) (hκ : kappa ≠ 0) :
    omegaPlusSq k mg kappa - omegaMinusSq k mg kappa ≠ 0 ∧
      omegaPlusSq k mg kappa ≠ omegaMinusSq k mg kappa := by
  have hsplit : omegaPlusSq k mg kappa - omegaMinusSq k mg kappa = 2 * kappa * k :=
    birefringent_splitting_eq k mg kappa
  have hne : 2 * kappa * k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hκ) hk
  refine ⟨by rw [hsplit]; exact hne, ?_⟩
  intro heq
  apply hne
  linarith [hsplit, heq]

/-- For `k ≠ 0` and `kappa ≠ 0`, the squared phase velocities satisfy
`v₊² - v₋² = 2 κ / k` and are strictly distinct. -/
theorem distinct_phase_velocities_sq (k mg kappa : ℝ) (hk : k ≠ 0) (hκ : kappa ≠ 0) :
    phaseVelSq (omegaPlusSq k mg kappa) k - phaseVelSq (omegaMinusSq k mg kappa) k =
      2 * kappa / k ∧
    phaseVelSq (omegaPlusSq k mg kappa) k ≠ phaseVelSq (omegaMinusSq k mg kappa) k := by
  have hdiff : phaseVelSq (omegaPlusSq k mg kappa) k - phaseVelSq (omegaMinusSq k mg kappa) k =
      2 * kappa / k := by
    unfold phaseVelSq
    rw [← sub_div, birefringent_splitting_eq]
    field_simp [hk]
  have hne : 2 * kappa / k ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hκ) hk
  refine ⟨hdiff, ?_⟩
  intro heq
  apply hne
  linarith [hdiff, heq]

/-- Any two phase velocities `vp, vm` satisfying `(k * vp)^2 = ω₊²` and `(k * vm)^2 = ω₋²`
are strictly distinct (`vp ≠ vm`) whenever `k ≠ 0` and `kappa ≠ 0`. -/
theorem distinct_phase_velocities (k mg kappa vp vm : ℝ) (hk : k ≠ 0) (hκ : kappa ≠ 0)
    (hvp : (k * vp) ^ 2 = omegaPlusSq k mg kappa)
    (hvm : (k * vm) ^ 2 = omegaMinusSq k mg kappa) :
    vp ≠ vm := by
  intro heq
  subst heq
  have hsplit := (birefringent_splitting_ne_zero k mg kappa hk hκ).2
  apply hsplit
  linarith [hvp, hvm]

/-- Constructive positive-branch corollary for `vp = √(ω₊²) / k` and `vm = √(ω₋²) / k`. -/
theorem distinct_phase_velocities_sqrt_branch (k mg kappa : ℝ) (hk : k ≠ 0) (hκ : kappa ≠ 0)
    (hp : 0 ≤ omegaPlusSq k mg kappa) (hm : 0 ≤ omegaMinusSq k mg kappa) :
    Real.sqrt (omegaPlusSq k mg kappa) / k ≠ Real.sqrt (omegaMinusSq k mg kappa) / k := by
  refine distinct_phase_velocities k mg kappa
    (Real.sqrt (omegaPlusSq k mg kappa) / k) (Real.sqrt (omegaMinusSq k mg kappa) / k)
    hk hκ ?_ ?_
  · rw [mul_div_cancel₀ _ hk, Real.sq_sqrt hp]
  · rw [mul_div_cancel₀ _ hk, Real.sq_sqrt hm]

/-- Massless helical-instability window (`m_g = 0`, `κ > 0`):
`ω₋²(k) < 0 ↔ 0 < k ∧ k < κ`. -/
theorem helical_instability_window_massless (k kappa : ℝ) (hκ : 0 < kappa) :
    omegaMinusSq k 0 kappa < 0 ↔ 0 < k ∧ k < kappa := by
  have hfac : omegaMinusSq k 0 kappa = k * (k - kappa) := by
    unfold omegaMinusSq omegaSq
    ring
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨hk0, hlt⟩ | ⟨hk0, hgt⟩)
    · exact ⟨hk0, sub_neg.mp hlt⟩
    · exfalso; linarith [hκ]
  · rintro ⟨hk0, hlt⟩
    left
    exact ⟨hk0, sub_neg.mpr hlt⟩

/-- Negative-coupling companion for the massless helical-instability window (`m_g = 0`, `κ < 0`):
`ω₋²(k) < 0 ↔ κ < k ∧ k < 0`. -/
theorem helical_instability_window_massless_neg_kappa (k kappa : ℝ) (hκ : kappa < 0) :
    omegaMinusSq k 0 kappa < 0 ↔ kappa < k ∧ k < 0 := by
  have hfac : omegaMinusSq k 0 kappa = k * (k - kappa) := by
    unfold omegaMinusSq omegaSq
    ring
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨hk0, hlt⟩ | ⟨hk0, hgt⟩)
    · exfalso; linarith [hκ]
    · exact ⟨sub_pos.mp hgt, hk0⟩
  · rintro ⟨hlt, hk0⟩
    right
    exact ⟨hk0, sub_pos.mpr hlt⟩

/-- Unrestricted discriminant criterion: there exists a real mode `k` with `ω₋²(k) < 0`
if and only if `κ² > 4 m_g²`. -/
theorem helical_instability_discriminant_unrestricted_iff (mg kappa : ℝ) :
    (∃ k : ℝ, omegaMinusSq k mg kappa < 0) ↔ kappa ^ 2 > 4 * mg ^ 2 := by
  have hcs : ∀ k : ℝ, omegaMinusSq k mg kappa =
      (k - kappa / 2) ^ 2 + (4 * mg ^ 2 - kappa ^ 2) / 4 := by
    intro k
    unfold omegaMinusSq omegaSq
    ring
  constructor
  · rintro ⟨k, hk⟩
    rw [hcs k] at hk
    have hsq : 0 ≤ (k - kappa / 2) ^ 2 := sq_nonneg _
    linarith
  · intro hdisc
    refine ⟨kappa / 2, ?_⟩
    rw [hcs (kappa / 2)]
    linarith

/-- Positive-wavevector discriminant criterion for `κ > 0` and `m_g ≥ 0`:
there exists `k > 0` with `ω₋²(k) < 0` if and only if `κ² > 4 m_g²`. -/
theorem helical_instability_discriminant_iff (mg kappa : ℝ) (hκ : 0 < kappa) (hmg : 0 ≤ mg) :
    (∃ k : ℝ, 0 < k ∧ omegaMinusSq k mg kappa < 0) ↔ kappa ^ 2 > 4 * mg ^ 2 := by
  have hcs : ∀ k : ℝ, omegaMinusSq k mg kappa =
      (k - kappa / 2) ^ 2 + (4 * mg ^ 2 - kappa ^ 2) / 4 := by
    intro k
    unfold omegaMinusSq omegaSq
    ring
  constructor
  · rintro ⟨k, hkpos, hk⟩
    have hsq : 0 ≤ (k - kappa / 2) ^ 2 := sq_nonneg _
    rw [hcs k] at hk
    have hmg2 : 0 ≤ mg * mg := mul_nonneg hmg hmg
    have h4mg : 0 ≤ 4 * mg ^ 2 := by nlinarith [hmg2]
    linarith [hsq, h4mg, hkpos]
  · intro hdisc
    refine ⟨kappa / 2, half_pos hκ, ?_⟩
    rw [hcs (kappa / 2)]
    linarith

/-- Exact massive helical-instability interval whenever `κ² > 4 m_g²`:
`ω₋²(k) < 0` iff `k` lies strictly between the two roots `(κ ± √(κ² - 4 m_g²)) / 2`. -/
theorem helical_instability_window_massive (k mg kappa : ℝ) (hdisc : kappa ^ 2 > 4 * mg ^ 2) :
    omegaMinusSq k mg kappa < 0 ↔
      (kappa - Real.sqrt (kappa ^ 2 - 4 * mg ^ 2)) / 2 < k ∧
        k < (kappa + Real.sqrt (kappa ^ 2 - 4 * mg ^ 2)) / 2 := by
  set r : ℝ := Real.sqrt (kappa ^ 2 - 4 * mg ^ 2)
  have hr2 : r ^ 2 = kappa ^ 2 - 4 * mg ^ 2 := Real.sq_sqrt (by linarith [hdisc])
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith [hdisc])
  have hfac : omegaMinusSq k mg kappa = (k - (kappa - r) / 2) * (k - (kappa + r) / 2) := by
    unfold omegaMinusSq omegaSq
    linear_combination hr2 / 4
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨sub_pos.mp h1, sub_neg.mp h2⟩
    · exfalso; linarith [hrpos]
  · rintro ⟨h1, h2⟩
    left
    exact ⟨sub_pos.mpr h1, sub_neg.mpr h2⟩

/-- When `m_g > 0`, `κ > 0`, and `κ² > 4 m_g²`, the lower instability threshold is positive. -/
theorem helical_instability_window_massive_pos_lo (mg kappa : ℝ) (hmg : 0 < mg) (hκ : 0 < kappa)
    (hdisc : kappa ^ 2 > 4 * mg ^ 2) :
    0 < (kappa - Real.sqrt (kappa ^ 2 - 4 * mg ^ 2)) / 2 := by
  set r : ℝ := Real.sqrt (kappa ^ 2 - 4 * mg ^ 2)
  have hr2 : r ^ 2 = kappa ^ 2 - 4 * mg ^ 2 := Real.sq_sqrt (by linarith [hdisc])
  have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hlt : r ^ 2 < kappa ^ 2 := by nlinarith [sq_pos_of_pos hmg]
  have hrlt : r < kappa := by nlinarith [hκ, hrnonneg]
  linarith

/-- Meissner mass stabilization: whenever `κ² ≤ 4 m_g²`, both circular helicity branches remain
nonnegative for all real wavevectors `k`. -/
theorem meissner_mass_stabilizes_chiral_instability (k mg kappa : ℝ)
    (hstab : kappa ^ 2 ≤ 4 * mg ^ 2) :
    0 ≤ omegaPlusSq k mg kappa ∧ 0 ≤ omegaMinusSq k mg kappa := by
  have hplus : omegaPlusSq k mg kappa =
      (k + kappa / 2) ^ 2 + (4 * mg ^ 2 - kappa ^ 2) / 4 := by
    unfold omegaPlusSq omegaSq
    ring
  have hminus : omegaMinusSq k mg kappa =
      (k - kappa / 2) ^ 2 + (4 * mg ^ 2 - kappa ^ 2) / 4 := by
    unfold omegaMinusSq omegaSq
    ring
  constructor
  · rw [hplus]
    have h1 : 0 ≤ (k + kappa / 2) ^ 2 := sq_nonneg _
    linarith [hstab]
  · rw [hminus]
    have h2 : 0 ≤ (k - kappa / 2) ^ 2 := sq_nonneg _
    linarith [hstab]

end InfoGeometry.Canonical.ChiralBagMeissnerBirefringence

end noncomputable section
