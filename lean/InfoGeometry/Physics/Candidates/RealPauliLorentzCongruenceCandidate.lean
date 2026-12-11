/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge
import InfoGeometry.Canonical.RealPauliPfaffianKernel
import InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
import InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation

/-!
# Candidate: realification of the Hermitian Pauli congruence

This candidate connects the existing complex Hermitian paravector action to
the repository's interleaved real Pauli carrier.  It concerns finite matrices
only.  The Lorentz and signed-Pfaffian identities remain owned by their
existing modules; this file does not model tube handedness or twistor geometry.
-/

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Physics.Candidates.RealPauliLorentzCongruence

open scoped Matrix
open InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein

local notation "Mat2C" => InfoGeometry.Algebra.FiniteSpin.Mat2C
local notation "Mat4R" => InfoGeometry.Algebra.FiniteSpin.Mat4R

local notation "interleavedRealify" =>
  InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify

local notation "complexParavector" =>
  InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.paravectorMat

local notation "lorentzMap" =>
  InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat

local notation "realPauli" => InfoGeometry.Canonical.RealPauliPfaffianKernel.pauli

local notation "signedPauli" =>
  InfoGeometry.Canonical.RealPauliPfaffianKernel.phasePauli

/-- The complex Hermitian paravector and the existing real Pauli matrix use
the same interleaved coordinates `(Re z₀, Im z₀, Re z₁, Im z₁)`. -/
theorem interleavedRealify_paravector_eq_realPauli (x : Fin 4 → ℝ) :
    interleavedRealify (complexParavector x) =
      realPauli (x 0) (x 1) (x 2) (x 3) := by
  rw [InfoGeometry.Canonical.RealPauliPfaffianKernel.pauli_explicit]
  ext i j
  have h0 : (@finProdFinEquiv 2 2).symm 0 = (0, 0) := rfl
  have h1 : (@finProdFinEquiv 2 2).symm 1 = (0, 1) := rfl
  have h2 : (@finProdFinEquiv 2 2).symm 2 = (1, 0) := rfl
  have h3 : (@finProdFinEquiv 2 2).symm 3 = (1, 1) := rfl
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify,
      InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap,
      InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.realify,
      InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify,
      InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.reindexBlock,
      InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.paravectorMat,
      InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.pauli4,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma1,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma2,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma3,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vecMul, dotProduct,
      finProdFinEquiv_symm_apply, h0, h1, h2, h3, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_four,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

private theorem realificationOrderSwap_transpose :
    InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwapᵀ =
      InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rfl

private theorem blockRealify_conjTranspose (A : Mat2C) :
    InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify Aᴴ =
      (InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify A)ᵀ := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify,
      Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem realify_conjTranspose (A : Mat2C) :
    InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.realify Aᴴ =
      (InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.realify A)ᵀ := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv
      (InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify Aᴴ) =
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.blockRealify A))ᵀ
  rw [blockRealify_conjTranspose, Matrix.transpose_reindex]

/-- Interleaved realification turns complex adjoint into real transpose. -/
theorem interleavedRealify_conjTranspose (A : Mat2C) :
    interleavedRealify Aᴴ = (interleavedRealify A)ᵀ := by
  change InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap *
      InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.realify Aᴴ *
        InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap =
    (InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap *
      InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge.realify A *
        InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.realificationOrderSwap)ᵀ
  rw [realify_conjTranspose, Matrix.transpose_mul,
    realificationOrderSwap_transpose]
  simp [Matrix.transpose_mul, realificationOrderSwap_transpose, mul_assoc]

/-- Interleaved realification of the complex congruence `M X Mᴴ` is the
ordinary real congruence by the interleaved realification of `M`. -/
theorem realPauli_lorentz_congruence (M : Mat2C) (x : Fin 4 → ℝ) :
    realPauli ((lorentzMap M).mulVec x 0)
        ((lorentzMap M).mulVec x 1)
        ((lorentzMap M).mulVec x 2)
        ((lorentzMap M).mulVec x 3) =
      interleavedRealify M * realPauli (x 0) (x 1) (x 2) (x 3) *
        (interleavedRealify M)ᵀ := by
  calc
    _ = interleavedRealify (complexParavector ((lorentzMap M).mulVec x)) := by
      symm
      exact interleavedRealify_paravector_eq_realPauli ((lorentzMap M).mulVec x)
    _ = interleavedRealify M * interleavedRealify (complexParavector x) *
        (interleavedRealify M)ᵀ := by
      rw [InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.paravectorMat_lorentzDilation,
        InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify_mul,
        InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify_mul,
        interleavedRealify_conjTranspose]
    _ = _ := by
      rw [interleavedRealify_paravector_eq_realPauli x]

/-- The realified spin matrix commutes with the real phase axis. This is the
finite matrix condition that lets the signed phase-Pfaffian representative
transform by the same real congruence. -/
theorem interleavedRealify_commutes_phase (M : Mat2C) :
    interleavedRealify M *
        InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis =
      InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis *
        interleavedRealify M := by
  have hcentral :
      M * ((Complex.I : ℂ) • (1 : Mat2C)) =
        ((Complex.I : ℂ) • (1 : Mat2C)) * M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have h := congrArg interleavedRealify hcentral
  simpa only [InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify_mul,
    InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge.interleavedRealify_complexPhase]
    using h

/-- The phase-twisted skew representative of the real Pauli vector transforms
covariantly under the same real congruence. -/
theorem signedPauli_lorentz_congruence (M : Mat2C) (x : Fin 4 → ℝ) :
    signedPauli ((lorentzMap M).mulVec x 0)
        ((lorentzMap M).mulVec x 1)
        ((lorentzMap M).mulVec x 2)
        ((lorentzMap M).mulVec x 3) =
      interleavedRealify M * signedPauli (x 0) (x 1) (x 2) (x 3) *
        (interleavedRealify M)ᵀ := by
  change InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis *
      realPauli ((lorentzMap M).mulVec x 0) ((lorentzMap M).mulVec x 1)
        ((lorentzMap M).mulVec x 2) ((lorentzMap M).mulVec x 3) =
    interleavedRealify M *
      (InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis *
        realPauli (x 0) (x 1) (x 2) (x 3)) * (interleavedRealify M)ᵀ
  rw [realPauli_lorentz_congruence]
  calc
    _ = (InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis *
          interleavedRealify M) * realPauli (x 0) (x 1) (x 2) (x 3) *
          (interleavedRealify M)ᵀ := by noncomm_ring
    _ = (interleavedRealify M *
          InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis) *
          realPauli (x 0) (x 1) (x 2) (x 3) * (interleavedRealify M)ᵀ := by
            rw [interleavedRealify_commutes_phase]
    _ = _ := by noncomm_ring

/-- On the determinant-one complex group, the signed Pfaffian is invariant
under the realified Lorentz congruence. This reuses the owner's exact
Minkowski norm identity and does not assert a generic Pfaffian congruence law. -/
theorem signedPauli_pfaffian_SL2C_invariant
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    InfoGeometry.Canonical.RealPauliPfaffianKernel.matrixPfaffian4
        (signedPauli ((lorentzMap M.1).mulVec x 0)
          ((lorentzMap M.1).mulVec x 1)
          ((lorentzMap M.1).mulVec x 2)
          ((lorentzMap M.1).mulVec x 3)) =
      InfoGeometry.Canonical.RealPauliPfaffianKernel.matrixPfaffian4
        (signedPauli (x 0) (x 1) (x 2) (x 3)) := by
  rw [InfoGeometry.Canonical.RealPauliPfaffianKernel.phasePauli_pfaffian,
    InfoGeometry.Canonical.RealPauliPfaffianKernel.phasePauli_pfaffian]
  have hdet : Complex.normSq M.1.det = 1 := by
    rw [M.prop, Complex.normSq_one]
  have h :=
    InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat_minkowskiDot
      M.1 x
  simpa [InfoGeometry.Canonical.RealPauliPfaffianKernel.intervalSq,
    InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot,
    InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat,
    hdet, pow_two] using h

/-- Full transpose for a real `8 × 8` block matrix represented as `2 × 2`
blocks of `4 × 4` matrices. The ordinary outer `Matrix.transpose` is not this
operation: this definition also transposes each block. -/
def blockAdjoint8 (A : Mat8B) : Mat8B := fun i j => (A j i)ᵀ

/-- Flattening the block indices identifies `blockAdjoint8` with the ordinary
transpose of the resulting real matrix. -/
def flatten8 (A : Mat8B) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  fun i j => A i.1 j.1 i.2 j.2

theorem flatten8_blockAdjoint8 (A : Mat8B) :
    flatten8 (blockAdjoint8 A) = (flatten8 A)ᵀ := by
  rfl

private theorem blockAdjoint8_mul (A B : Mat8B) :
    blockAdjoint8 (A * B) = blockAdjoint8 B * blockAdjoint8 A := by
  ext i j a b
  (simp [blockAdjoint8, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.transpose_apply]; ring_nf)

private theorem blockAdjoint8_one :
    blockAdjoint8 (1 : Mat8B) = 1 := by
  ext i j a b
  by_cases hij : i = j
  · subst hij; simp [blockAdjoint8, Matrix.one_apply, eq_comm]
  · simp [blockAdjoint8, hij, Ne.symm hij]

private theorem blockAdjoint8_add (A B : Mat8B) :
    blockAdjoint8 (A + B) = blockAdjoint8 A + blockAdjoint8 B := by
  ext i j a b
  simp [blockAdjoint8]

private theorem blockAdjoint8_sub (A B : Mat8B) :
    blockAdjoint8 (A - B) = blockAdjoint8 A - blockAdjoint8 B := by
  ext i j a b
  simp [blockAdjoint8]

private theorem blockAdjoint8_smul (r : ℝ) (A : Mat8B) :
    blockAdjoint8 (r • A) = r • blockAdjoint8 A := by
  ext i j a b
  simp [blockAdjoint8]

private theorem blockAdjoint8_epsTube :
    blockAdjoint8 epsTube = -epsTube := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockAdjoint8, epsTube, Matrix.one_apply, eq_comm]

private theorem blockAdjoint8_jSpin8 :
    blockAdjoint8 jSpin8 = -jSpin8 := by
  ext i j a b
  fin_cases i <;> fin_cases j
  · simpa [jSpin8, blockAdjoint8, Matrix.neg_apply] using
      congrArg (fun M : Mat4R => M a b)
        InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.omega4_skew
  · simp [blockAdjoint8, jSpin8]
  · simp [blockAdjoint8, jSpin8]
  · simpa [jSpin8, blockAdjoint8, Matrix.neg_apply] using
      congrArg (fun M : Mat4R => M a b)
        InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.omega4_skew

private theorem blockAdjoint8_etaTwist :
    blockAdjoint8 etaTwist = etaTwist := by
  rw [InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.etaTwist]
  calc
    blockAdjoint8 (epsTube * jSpin8) = blockAdjoint8 jSpin8 * blockAdjoint8 epsTube :=
      blockAdjoint8_mul epsTube jSpin8
    _ = (-jSpin8) * (-epsTube) := by rw [blockAdjoint8_jSpin8, blockAdjoint8_epsTube]
    _ = jSpin8 * epsTube := by noncomm_ring
    _ = epsTube * jSpin8 :=
      InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.epsTube_comm_jSpin8.symm

/-- The projectors are self-adjoint for the full real `8 × 8` transpose,
represented by `blockAdjoint8` on the nested block carrier. -/
theorem tubeSplit_projectors_blockSelfAdjoint :
    blockAdjoint8 piR = piR ∧ blockAdjoint8 piL = piL := by
  constructor
  · rw [InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.piR,
      blockAdjoint8_smul,
      blockAdjoint8_add, blockAdjoint8_one, blockAdjoint8_etaTwist]
  · rw [InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.piL,
      blockAdjoint8_smul,
      blockAdjoint8_sub, blockAdjoint8_one, blockAdjoint8_etaTwist]

end InfoGeometry.Physics.Candidates.RealPauliLorentzCongruence
