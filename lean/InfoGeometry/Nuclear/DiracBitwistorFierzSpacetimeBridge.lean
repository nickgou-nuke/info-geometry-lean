/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.PluckerInfinityGeometry
import InfoGeometry.Twistor.TwistorConstituentKinematics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirac–Walecka Chiral Fierz Currents & Bitwistor Spacetime Emergence

Connects the Penrose twistor/bitwistor spacetime coordinate lane
(`PluckerInfinityGeometry`, `TwistorConstituentKinematics`)
to the Dirac–Walecka nuclear spinor-bilinear 4-current $J^\mu = \bar\psi \gamma^\mu \psi$:

1. **Bitwistor Coordinate–Mass Duality (`BitwistorCoordinateMassDuality`)**:
   - Reuses `TwistorConstituentKinematics.momentum` and `pairMomentum_determinant` to identify
     `pairMassSq Z W = Complex.normSq (infinityTwistor Z W)`.
   - Proves that the summed 2-twistor 4-momentum is strictly timelike
     (`0 < ((momentum Z + momentum W).det).re`) if and only if `infinityTwistor Z W ≠ 0`—
     the exact non-degeneracy condition under which `twistorPairPlucker_graph_frame` recovers
     the spacetime coordinate matrix `X` via `Plucker6.scale (infinityTwistor (0, π) (0, ρ)) (graphPlucker X)`.
2. **Dirac–Walecka Chiral Fierz Bridge (`DiracWaleckaChiralFierz`)**:
   - Represents a 4-component Dirac nucleon spinor `ψ = (ψL, ψR)` by pairing `(0, ψL)` with
     the chiral conjugate `(0, raiseSpinor (star ψR))`.
   - Defines `diracScalarDensity ψL ψR = 2 * Re(⟨ψL, ψR⟩)` ($\rho_s = \bar\psi\psi$),
     `diracPseudoscalarDensity ψL ψR = 2 * Im(⟨ψL, ψR⟩)` ($\rho_p = i\bar\psi\gamma_5\psi$),
     and `diracCurrentMatrix ψL ψR = 2 • (momentum (0, ψL) + momentum (0, chiralConjugate ψR))`.
   - Proves exact Hermiticity and the exact Fierz norm identity
     `(diracCurrentMatrix ψL ψR).det = ρ_s² + ρ_p² = 4 * |infinityTwistor (0, ψL) (0, chiralConjugate ψR)|²`,
     so a pure left/right Weyl spinor is null (`det = 0`), while any chiral mass/pseudoscalar
     pairing produces a strictly timelike nuclear 4-current.
3. **Rest-Frame Nucleon Witness (`RestFrameNucleonWitness`)**:
   - Verifies that `restSpinor = ![1, 0]` simultaneously has `ρ_s = 2`, `ρ_p = 0`, `det J = 4`,
     and recovers `graphPlucker X` up to scale `-1`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.DiracBitwistorFierzSpacetimeBridge

open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwoTwistorPlucker
open InfoGeometry.Twistor.InfinityTwistor
open InfoGeometry.Twistor.PluckerInfinityGeometry
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open InfoGeometry.Projective.KleinQuadricPlucker
open scoped Matrix

noncomputable section

section BitwistorCoordinateMassDuality

/-- The two-twistor invariant mass-squared equals the squared modulus of the infinity-twistor pairing. -/
theorem pairMassSq_eq_normSq_infinityTwistor (Z W : Twistor4) :
    pairMassSq Z W = Complex.normSq (infinityTwistor Z W) := by
  simp [pairMassSq, spinorMinor, infinityTwistor_apply]

/-- The summed bitwistor 4-momentum is strictly timelike (`det.re > 0`) iff `infinityTwistor Z W ≠ 0`. -/
theorem pairMomentum_det_re_pos_iff_infinityTwistor_ne_zero (Z W : Twistor4) :
    0 < ((momentum Z + momentum W).det).re ↔ infinityTwistor Z W ≠ 0 := by
  rw [pairMomentum_determinant, pairMassSq_eq_normSq_infinityTwistor, Complex.ofReal_re,
    Complex.normSq_pos]

/-- Exact coordinate–mass duality on an incident bitwistor at spacetime point `X`:
    nonzero `infinityTwistor (0, π) (0, ρ)` simultaneously scales `graphPlucker X`
    (recovering the spacetime coordinate `X` via Plücker ratios) and makes the summed
    2-twistor 4-momentum strictly timelike. -/
theorem bitwistor_coordinate_and_mass_duality (X : ComplexSpacetime) (π ρ : Spinor2)
    (hI : infinityTwistor (0, π) (0, ρ) ≠ 0) :
    twistorPairPlucker (graphIncidence X π) (graphIncidence X ρ) =
        Plucker6.scale (infinityTwistor (0, π) (0, ρ)) (graphPlucker X) ∧
      0 < ((momentum (graphIncidence X π) + momentum (graphIncidence X ρ)).det).re := by
  refine ⟨twistorPairPlucker_graph_frame X π ρ, ?_⟩
  rw [pairMomentum_det_re_pos_iff_infinityTwistor_ne_zero, infinityTwistor_graphIncidence]
  exact hI

end BitwistorCoordinateMassDuality

section DiracWaleckaChiralFierz

/-- Chiral spinor-conjugation map sending a right-handed spinor `ψR` to its raised conjugate
    `raiseSpinor (star ψR)` so its null ray adds cleanly in the Dirac 4-current. -/
def chiralConjugate (ψ : Spinor2) : Spinor2 :=
  raiseSpinor (star ψ)

/-- Scalar bilinear density `ρ_s = ψ̄ ψ = 2 Re(ψ_L† ψ_R)` in the chiral Weyl representation. -/
def diracScalarDensity (ψL ψR : Spinor2) : ℝ :=
  2 * (star (ψL 0) * ψR 0 + star (ψL 1) * ψR 1).re

/-- Pseudoscalar bilinear density `ρ_p = i ψ̄ γ₅ ψ = 2 Im(ψ_L† ψ_R)` in the chiral Weyl representation. -/
def diracPseudoscalarDensity (ψL ψR : Spinor2) : ℝ :=
  2 * (star (ψL 0) * ψR 0 + star (ψL 1) * ψR 1).im

/-- Hermitian `2 × 2` Dirac–Walecka vector 4-current matrix `J^μ σ_μ = 2 (P_L + P_R)`. -/
def diracCurrentMatrix (ψL ψR : Spinor2) : ComplexSpacetime :=
  (2 : ℂ) • (momentum (0, ψL) + momentum (0, chiralConjugate ψR))

/-- The infinity-twistor pairing of a Dirac spinor's left and conjugate-right Weyl components
    equals minus the conjugate chiral inner product `-(star (ψ_L† ψ_R))`. -/
theorem infinityTwistor_chiralPair (ψL ψR : Spinor2) :
    infinityTwistor (0, ψL) (0, chiralConjugate ψR) =
      -(star (star (ψL 0) * ψR 0 + star (ψL 1) * ψR 1)) := by
  simp [infinityTwistor_apply, chiralConjugate, raiseSpinor, mul_comm]
  ring

/-- The Dirac–Walecka current matrix `J^μ σ_μ` is Hermitian. -/
theorem diracCurrentMatrix_hermitian (ψL ψR : Spinor2) :
    (diracCurrentMatrix ψL ψR)ᴴ = diracCurrentMatrix ψL ψR := by
  unfold diracCurrentMatrix
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    momentum_hermitian, momentum_hermitian]
  simp

/-- The Minkowski norm-squared `det(J^μ σ_μ)` equals `4 |I(Z_L, Z_R)|²`. -/
theorem diracCurrentMatrix_det_eq_four_pairMassSq (ψL ψR : Spinor2) :
    (diracCurrentMatrix ψL ψR).det =
      ((4 * pairMassSq (0, ψL) (0, chiralConjugate ψR) : ℝ) : ℂ) := by
  unfold diracCurrentMatrix
  rw [Matrix.det_smul, Fintype.card_fin, pairMomentum_determinant]
  push_cast
  ring

/-- **Exact Dirac–Walecka Fierz Timelikeness Identity**:
    `det(J^μ σ_μ) = J_μ J^μ = ρ_s² + ρ_p²`, equating the 4-current Minkowski norm-squared
    to the sum of squared scalar and pseudoscalar chiral-mixing densities. -/
theorem diracCurrentMatrix_det_eq_fierz (ψL ψR : Spinor2) :
    (diracCurrentMatrix ψL ψR).det =
      (((diracScalarDensity ψL ψR) ^ 2 + (diracPseudoscalarDensity ψL ψR) ^ 2 : ℝ) : ℂ) := by
  rw [diracCurrentMatrix_det_eq_four_pairMassSq, pairMassSq_eq_normSq_infinityTwistor,
    infinityTwistor_chiralPair, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj,
    Complex.normSq_apply]
  simp only [diracScalarDensity, diracPseudoscalarDensity, Complex.star_def, mul_comm]
  push_cast
  ring

/-- Pure left-handed Weyl spinors (`ψR = 0`) yield a null 4-current (`det = 0`). -/
theorem diracCurrentMatrix_null_of_pure_left (ψL : Spinor2) :
    (diracCurrentMatrix ψL 0).det = 0 := by
  rw [diracCurrentMatrix_det_eq_fierz]
  simp [diracScalarDensity, diracPseudoscalarDensity]

/-- Pure right-handed Weyl spinors (`ψL = 0`) yield a null 4-current (`det = 0`). -/
theorem diracCurrentMatrix_null_of_pure_right (ψR : Spinor2) :
    (diracCurrentMatrix 0 ψR).det = 0 := by
  rw [diracCurrentMatrix_det_eq_fierz]
  simp [diracScalarDensity, diracPseudoscalarDensity]

/-- A Dirac 4-current is strictly timelike iff chiral mixing (`ρ_s ≠ 0 ∨ ρ_p ≠ 0`) holds. -/
theorem diracCurrentMatrix_timelike_iff_chiral_pairing (ψL ψR : Spinor2) :
    0 < ((diracCurrentMatrix ψL ψR).det).re ↔
      diracScalarDensity ψL ψR ≠ 0 ∨ diracPseudoscalarDensity ψL ψR ≠ 0 := by
  rw [diracCurrentMatrix_det_eq_fierz, Complex.ofReal_re]
  constructor
  · intro h
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨hs, hp⟩
    rw [hs, hp] at h
    norm_num at h
  · intro h
    rcases h with hs | hp
    · have h1 : 0 < (diracScalarDensity ψL ψR) ^ 2 := sq_pos_of_ne_zero hs
      have h2 : 0 ≤ (diracPseudoscalarDensity ψL ψR) ^ 2 := sq_nonneg _
      linarith
    · have h1 : 0 ≤ (diracScalarDensity ψL ψR) ^ 2 := sq_nonneg _
      have h2 : 0 < (diracPseudoscalarDensity ψL ψR) ^ 2 := sq_pos_of_ne_zero hp
      linarith

end DiracWaleckaChiralFierz

section RestFrameNucleonWitness

/-- Normalized rest-frame Weyl component `![1, 0]`. -/
def restSpinor : Spinor2 := ![1, 0]

/-- Concrete rest-frame nucleon witness: `ρ_s = 2`, `ρ_p = 0`, `det J = 4 > 0`, and its
    incident bitwistor at any spacetime coordinate `X` recovers `Plucker6.scale (-1) (graphPlucker X)`. -/
theorem restFrame_nucleon_fierz_and_coordinate (X : ComplexSpacetime) :
    diracScalarDensity restSpinor restSpinor = 2 ∧
      diracPseudoscalarDensity restSpinor restSpinor = 0 ∧
      (diracCurrentMatrix restSpinor restSpinor).det = 4 ∧
      twistorPairPlucker (graphIncidence X restSpinor)
          (graphIncidence X (chiralConjugate restSpinor)) =
        Plucker6.scale (-1) (graphPlucker X) := by
  have hs : diracScalarDensity restSpinor restSpinor = 2 := by
    simp [diracScalarDensity, restSpinor]
  have hp : diracPseudoscalarDensity restSpinor restSpinor = 0 := by
    simp [diracPseudoscalarDensity, restSpinor]
  have hdet : (diracCurrentMatrix restSpinor restSpinor).det = 4 := by
    rw [diracCurrentMatrix_det_eq_fierz, hs, hp]
    norm_num
  have hpl : twistorPairPlucker (graphIncidence X restSpinor)
        (graphIncidence X (chiralConjugate restSpinor)) =
      Plucker6.scale (-1) (graphPlucker X) := by
    rw [twistorPairPlucker_graph_frame]
    have hinf : infinityTwistor (0, restSpinor) (0, chiralConjugate restSpinor) = -1 := by
      rw [infinityTwistor_chiralPair]
      simp [restSpinor]
    rw [hinf]
  exact ⟨hs, hp, hdet, hpl⟩

end RestFrameNucleonWitness

end

end InfoGeometry.Nuclear.DiracBitwistorFierzSpacetimeBridge
