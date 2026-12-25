/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.PureMath.OzakiNarainLeechCRT
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Split Orthogonal Involutions, Integral Matrices, and Modular CRT

Pure-mathematics formalization of the three-level commuting diagram linking:
1. The real split orthogonal group `SplitOrthogonalR d` (`O(d, d; ℝ)`) acting by conjugation
   on the explicitly defined isotropic involution locus `IsotropicInvolutionR d`
   (`K² = 1`, `Kᵀ J + J K = 0`), together with complementary isotropic projectors
   `P_± = (1 / 2) • (1 ± K)` satisfying
   `P_±² = P_±`, `P_+ P_- = 0`, `P_+ + P_- = 1`, and `P_±ᵀ J P_± = 0`.
2. The arithmetic subgroup `SplitOrthogonalZ d` (`O(d, d; ℤ)`) embedded injectively into
   `SplitOrthogonalR d`, acting equivariantly on integral isotropic involutions
   `IsotropicInvolutionZ d` and preserving index-2 nilpotency (`N² = 0`).
3. Modular reduction homomorphisms `SplitOrthogonalZ d →* SplitOrthogonalZMod d m` across
   residue rings `ZMod m`, preserving the conjugation action and index-2 nilpotency in every
   channel, together with multi-channel Chinese Remainder Theorem uniqueness: two bounded
   elements of `SplitOrthogonalZ d` agreeing on pairwise coprime CRT channels coincide in
   `SplitOrthogonalZ d` and therefore determine the exact same element and action in
   `SplitOrthogonalR d`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT

open scoped BigOperators
open Matrix
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.OzakiNarainLeechCRT

section ContinuousOrthogonalGrassmannian

/-- Real embedding of the `d`-fold standard hyperbolic Gram matrix `U^{⊕ d}`. -/
def standardHyperbolicGramR (d : ℕ) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ :=
  (standardHyperbolicGram d).map (Int.castRingHom ℝ)

/-- Symmetry of the real standard hyperbolic Gram matrix. -/
theorem standard_hyperbolic_gram_r_symm (d : ℕ) :
    (standardHyperbolicGramR d)ᵀ = standardHyperbolicGramR d := by
  unfold standardHyperbolicGramR
  have htr : ((standardHyperbolicGram d).map (Int.castRingHom ℝ))ᵀ =
      (standardHyperbolicGram d)ᵀ.map (Int.castRingHom ℝ) := by
    ext i j
    rfl
  rw [htr, standard_hyperbolic_gram_symm d]

/-- Involutivity `J² = 1` of the real standard hyperbolic Gram matrix. -/
theorem standard_hyperbolic_gram_r_sq (d : ℕ) :
    standardHyperbolicGramR d * standardHyperbolicGramR d = 1 := by
  unfold standardHyperbolicGramR
  rw [← Matrix.map_mul, standard_hyperbolic_gram_sq d]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Real split orthogonal group `O(d, d; ℝ)` preserving `standardHyperbolicGramR d`. -/
def SplitOrthogonalR (d : ℕ) : Type :=
  {M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ //
    Mᵀ * standardHyperbolicGramR d * M = standardHyperbolicGramR d}

namespace SplitOrthogonalR

@[ext]
theorem ext {d : ℕ} {g₁ g₂ : SplitOrthogonalR d} (h : g₁.1 = g₂.1) : g₁ = g₂ :=
  Subtype.ext h

private lemma inv_left_mul {d : ℕ} (M : SplitOrthogonalR d) :
    (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d) * M.1 = 1 := by
  calc
    (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d) * M.1
        = standardHyperbolicGramR d * (M.1ᵀ * standardHyperbolicGramR d * M.1) := by
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramR d * standardHyperbolicGramR d := by rw [M.2]
    _ = 1 := standard_hyperbolic_gram_r_sq d

private lemma mul_inv_right {d : ℕ} (M : SplitOrthogonalR d) :
    M.1 * (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d) = 1 :=
  _root_.mul_eq_one_comm.mp (inv_left_mul M)

private lemma conjugate_gram_eq {d : ℕ} (M : SplitOrthogonalR d) :
    M.1 * standardHyperbolicGramR d * M.1ᵀ = standardHyperbolicGramR d := by
  calc
    M.1 * standardHyperbolicGramR d * M.1ᵀ
        = (M.1 * standardHyperbolicGramR d * M.1ᵀ) *
            (standardHyperbolicGramR d * standardHyperbolicGramR d) := by
          rw [standard_hyperbolic_gram_r_sq d, Matrix.mul_one]
    _ = (M.1 * (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d)) *
          standardHyperbolicGramR d := by
          simp only [Matrix.mul_assoc]
    _ = 1 * standardHyperbolicGramR d := by rw [mul_inv_right M]
    _ = standardHyperbolicGramR d := Matrix.one_mul _

private lemma inv_mem {d : ℕ} (M : SplitOrthogonalR d) :
    (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d)ᵀ *
        standardHyperbolicGramR d *
        (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d) =
      standardHyperbolicGramR d := by
  calc
    (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d)ᵀ *
        standardHyperbolicGramR d *
        (standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d)
        = standardHyperbolicGramR d *
            (M.1 * (standardHyperbolicGramR d * standardHyperbolicGramR d) *
              standardHyperbolicGramR d * M.1ᵀ) * standardHyperbolicGramR d := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            standard_hyperbolic_gram_r_symm d]
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramR d *
          (M.1 * standardHyperbolicGramR d * M.1ᵀ) * standardHyperbolicGramR d := by
          rw [standard_hyperbolic_gram_r_sq d, Matrix.mul_one]
    _ = standardHyperbolicGramR d * standardHyperbolicGramR d * standardHyperbolicGramR d := by
          rw [conjugate_gram_eq M]
    _ = standardHyperbolicGramR d := by
          rw [standard_hyperbolic_gram_r_sq d, Matrix.one_mul]

instance (d : ℕ) : Group (SplitOrthogonalR d) where
  one := ⟨1, by simp⟩
  mul M N := ⟨M.1 * N.1, by
    rw [Matrix.transpose_mul]
    calc
      N.1ᵀ * M.1ᵀ * standardHyperbolicGramR d * (M.1 * N.1)
          = N.1ᵀ * (M.1ᵀ * standardHyperbolicGramR d * M.1) * N.1 := by
            simp only [Matrix.mul_assoc]
      _ = N.1ᵀ * standardHyperbolicGramR d * N.1 := by rw [M.2]
      _ = standardHyperbolicGramR d := N.2⟩
  inv M := ⟨standardHyperbolicGramR d * M.1ᵀ * standardHyperbolicGramR d, inv_mem M⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel M := Subtype.ext (inv_left_mul M)

instance (d : ℕ) : Inhabited (SplitOrthogonalR d) := ⟨1⟩

@[simp] theorem one_val (d : ℕ) : (1 : SplitOrthogonalR d).1 = 1 := rfl
@[simp] theorem mul_val {d : ℕ} (g₁ g₂ : SplitOrthogonalR d) : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
@[simp] theorem inv_val {d : ℕ} (g : SplitOrthogonalR d) :
    (g⁻¹).1 = standardHyperbolicGramR d * g.1ᵀ * standardHyperbolicGramR d := rfl

end SplitOrthogonalR

/-- A real `J`-skew involution `K` (`K² = 1`, `Kᵀ J + J K = 0`). Its two projector ranges
are complementary and isotropic by the lemmas below. This structure does not itself include
a rank or maximality proof for those ranges. -/
structure IsotropicInvolutionR (d : ℕ) where
  mat : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ
  sq_eq_one : mat * mat = 1
  skew_gram : matᵀ * standardHyperbolicGramR d + standardHyperbolicGramR d * mat = 0

@[ext]
theorem isotropic_involution_r_ext {d : ℕ} {K₁ K₂ : IsotropicInvolutionR d}
    (h : K₁.mat = K₂.mat) : K₁ = K₂ := by
  cases K₁
  cases K₂
  dsimp only at h
  subst h
  rfl

/-- Positive eigenspace projector `P_+ = (1 / 2) • (1 + K)`. -/
def projPlus {d : ℕ} (K : IsotropicInvolutionR d) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ :=
  (1 / 2 : ℝ) • (1 + K.mat)

/-- Negative eigenspace projector `P_- = (1 / 2) • (1 - K)`. -/
def projMinus {d : ℕ} (K : IsotropicInvolutionR d) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ :=
  (1 / 2 : ℝ) • (1 - K.mat)

private lemma quarter_scalar : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
private lemma half_add_half : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
private lemma quarter_two : (1 / 4 : ℝ) * (2 : ℝ) = (1 / 2 : ℝ) := by norm_num

/-- Idempotence `P_+² = P_+`. -/
theorem proj_plus_idemp {d : ℕ} (K : IsotropicInvolutionR d) :
    projPlus K * projPlus K = projPlus K := by
  unfold projPlus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, quarter_scalar]
  have hsq : (1 + K.mat) * (1 + K.mat) = (2 : ℝ) • (1 + K.mat) := by
    calc
      (1 + K.mat) * (1 + K.mat) = 1 + K.mat + K.mat + K.mat * K.mat := by noncomm_ring
      _ = 1 + K.mat + K.mat + 1 := by rw [K.sq_eq_one]
      _ = (2 : ℝ) • (1 + K.mat) := by rw [two_smul]; abel
  rw [hsq, smul_smul, quarter_two]

/-- Idempotence `P_-² = P_-`. -/
theorem proj_minus_idemp {d : ℕ} (K : IsotropicInvolutionR d) :
    projMinus K * projMinus K = projMinus K := by
  unfold projMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, quarter_scalar]
  have hsq : (1 - K.mat) * (1 - K.mat) = (2 : ℝ) • (1 - K.mat) := by
    calc
      (1 - K.mat) * (1 - K.mat) = 1 - K.mat - K.mat + K.mat * K.mat := by noncomm_ring
      _ = 1 - K.mat - K.mat + 1 := by rw [K.sq_eq_one]
      _ = (2 : ℝ) • (1 - K.mat) := by rw [two_smul]; abel
  rw [hsq, smul_smul, quarter_two]

/-- Orthogonality `P_+ P_- = 0`. -/
theorem proj_plus_mul_minus {d : ℕ} (K : IsotropicInvolutionR d) :
    projPlus K * projMinus K = 0 := by
  unfold projPlus projMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hzero : (1 + K.mat) * (1 - K.mat) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      K.sq_eq_one]
    noncomm_ring
  rw [hzero, smul_zero]

/-- Completeness `P_+ + P_- = 1`. -/
theorem proj_plus_add_minus {d : ℕ} (K : IsotropicInvolutionR d) :
    projPlus K + projMinus K = 1 := by
  unfold projPlus projMinus
  rw [← smul_add]
  have hsum : (1 + K.mat) + (1 - K.mat) = (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ) + 1 := by
    abel
  rw [hsum, smul_add, ← add_smul, half_add_half, one_smul]

/-- Isotropy of the `+1` eigenspace: `P_+ᵀ J P_+ = 0`. -/
theorem proj_plus_isotropic {d : ℕ} (K : IsotropicInvolutionR d) :
    (projPlus K)ᵀ * standardHyperbolicGramR d * projPlus K = 0 := by
  unfold projPlus
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hktj : K.matᵀ * standardHyperbolicGramR d = -(standardHyperbolicGramR d * K.mat) :=
    eq_neg_of_add_eq_zero_left K.skew_gram
  have hzero :
      (1 + K.mat)ᵀ * standardHyperbolicGramR d * (1 + K.mat) = 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
    have hlast : K.matᵀ * standardHyperbolicGramR d * K.mat = -standardHyperbolicGramR d := by
      rw [hktj, Matrix.neg_mul, Matrix.mul_assoc, K.sq_eq_one, Matrix.mul_one]
    calc
      (1 + K.matᵀ) * standardHyperbolicGramR d * (1 + K.mat)
          = standardHyperbolicGramR d +
              (K.matᵀ * standardHyperbolicGramR d + standardHyperbolicGramR d * K.mat) +
              K.matᵀ * standardHyperbolicGramR d * K.mat := by noncomm_ring
      _ = 0 := by rw [K.skew_gram, hlast]; abel
  rw [hzero, smul_zero]

/-- Isotropy of the `-1` eigenspace: `P_-ᵀ J P_- = 0`. -/
theorem proj_minus_isotropic {d : ℕ} (K : IsotropicInvolutionR d) :
    (projMinus K)ᵀ * standardHyperbolicGramR d * projMinus K = 0 := by
  unfold projMinus
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hktj : K.matᵀ * standardHyperbolicGramR d = -(standardHyperbolicGramR d * K.mat) :=
    eq_neg_of_add_eq_zero_left K.skew_gram
  have hzero :
      (1 - K.mat)ᵀ * standardHyperbolicGramR d * (1 - K.mat) = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    have hlast : K.matᵀ * standardHyperbolicGramR d * K.mat = -standardHyperbolicGramR d := by
      rw [hktj, Matrix.neg_mul, Matrix.mul_assoc, K.sq_eq_one, Matrix.mul_one]
    calc
      (1 - K.matᵀ) * standardHyperbolicGramR d * (1 - K.mat)
          = standardHyperbolicGramR d -
              (K.matᵀ * standardHyperbolicGramR d + standardHyperbolicGramR d * K.mat) +
              K.matᵀ * standardHyperbolicGramR d * K.mat := by noncomm_ring
      _ = 0 := by rw [K.skew_gram, hlast]; abel
  rw [hzero, smul_zero]

/-- Single `2 × 2` reference diagonal involution block `diag(1, -1)`. -/
def refBlockZ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- Integral reference Witt polarization `K₀ = diag(1, -1)^{⊕ d}`. -/
def referenceInvolutionZ (d : ℕ) : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ :=
  assembleBlockDiag (fun _ : Fin d => refBlockZ)

private lemma ref_block_z_sq : refBlockZ * refBlockZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refBlockZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ref_block_z_skew :
    refBlockZᵀ * InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram 1 +
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram 1 * refBlockZ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refBlockZ, InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Involutivity `K₀² = 1` of the integral reference polarization. -/
theorem reference_involution_z_sq (d : ℕ) :
    referenceInvolutionZ d * referenceInvolutionZ d = 1 := by
  unfold referenceInvolutionZ
  rw [assembleBlockDiag_mul]
  simp_rw [ref_block_z_sq]
  exact assembleBlockDiag_one

/-- Skew-symmetry `K₀ᵀ J + J K₀ = 0` of the integral reference polarization. -/
theorem reference_involution_z_skew (d : ℕ) :
    (referenceInvolutionZ d)ᵀ * standardHyperbolicGram d +
      standardHyperbolicGram d * referenceInvolutionZ d = 0 := by
  unfold referenceInvolutionZ standardHyperbolicGram rank2rSuperGram
  rw [assembleBlockDiag_transpose, assembleBlockDiag_mul, assembleBlockDiag_mul]
  ext i j
  unfold assembleBlockDiag
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  rcases hpi : (blockFinEquiv d 2).symm i with ⟨a, k⟩
  rcases hpj : (blockFinEquiv d 2).symm j with ⟨b, k'⟩
  by_cases h : k = k'
  · subst h
    simp only [Matrix.blockDiagonal_apply_eq]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) ref_block_z_skew
  · simp [Matrix.blockDiagonal_apply_ne _ _ _ h]

/-- Real reference isotropic involution embedded from `referenceInvolutionZ d`. -/
def referenceInvolutionR (d : ℕ) : IsotropicInvolutionR d where
  mat := (referenceInvolutionZ d).map (Int.castRingHom ℝ)
  sq_eq_one := by
    rw [← Matrix.map_mul, reference_involution_z_sq d]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  skew_gram := by
    unfold standardHyperbolicGramR
    have htr : ((referenceInvolutionZ d).map (Int.castRingHom ℝ))ᵀ =
        (referenceInvolutionZ d)ᵀ.map (Int.castRingHom ℝ) := by
      ext i j; rfl
    rw [htr, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (by intro a b; simp),
      reference_involution_z_skew d]
    ext i j
    simp

/-- Conjugation action of `O(d, d; ℝ)` on `IsotropicInvolutionR d`. -/
def actIsotropicInvolutionR {d : ℕ} (g : SplitOrthogonalR d) (K : IsotropicInvolutionR d) :
    IsotropicInvolutionR d where
  mat := g.1 * K.mat * (g⁻¹).1
  sq_eq_one := by
    calc
      (g.1 * K.mat * (g⁻¹).1) * (g.1 * K.mat * (g⁻¹).1)
          = g.1 * K.mat * ((g⁻¹).1 * g.1) * K.mat * (g⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1 * (K.mat * K.mat) * (g⁻¹).1 := by
            have hinv : (g⁻¹).1 * g.1 = 1 :=
              congrArg Subtype.val (inv_mul_cancel g)
            rw [hinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = g.1 * (g⁻¹).1 := by rw [K.sq_eq_one, Matrix.mul_one]
      _ = 1 := congrArg Subtype.val (mul_inv_cancel g)
  skew_gram := by
    have hginv_gram : (g⁻¹).1ᵀ * standardHyperbolicGramR d = standardHyperbolicGramR d * g.1 := by
      calc
        (g⁻¹).1ᵀ * standardHyperbolicGramR d
            = (standardHyperbolicGramR d * g.1ᵀ * standardHyperbolicGramR d)ᵀ *
                standardHyperbolicGramR d := rfl
        _ = standardHyperbolicGramR d * g.1 *
              (standardHyperbolicGramR d * standardHyperbolicGramR d) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                standard_hyperbolic_gram_r_symm d]
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramR d * g.1 := by
              rw [standard_hyperbolic_gram_r_sq d, Matrix.mul_one]
    have hgram_g : standardHyperbolicGramR d * g.1 = (g⁻¹).1ᵀ * standardHyperbolicGramR d :=
      hginv_gram.symm
    have hg_gram : g.1ᵀ * standardHyperbolicGramR d = standardHyperbolicGramR d * (g⁻¹).1 := by
      calc
        g.1ᵀ * standardHyperbolicGramR d
            = (standardHyperbolicGramR d * standardHyperbolicGramR d) *
                (g.1ᵀ * standardHyperbolicGramR d) := by
              rw [standard_hyperbolic_gram_r_sq d, Matrix.one_mul]
        _ = standardHyperbolicGramR d *
              (standardHyperbolicGramR d * g.1ᵀ * standardHyperbolicGramR d) := by
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramR d * (g⁻¹).1 := rfl
    calc
      (g.1 * K.mat * (g⁻¹).1)ᵀ * standardHyperbolicGramR d +
          standardHyperbolicGramR d * (g.1 * K.mat * (g⁻¹).1)
          = (g⁻¹).1ᵀ * K.matᵀ * (g.1ᵀ * standardHyperbolicGramR d) +
              (standardHyperbolicGramR d * g.1) * K.mat * (g⁻¹).1 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = (g⁻¹).1ᵀ * K.matᵀ * (standardHyperbolicGramR d * (g⁻¹).1) +
            ((g⁻¹).1ᵀ * standardHyperbolicGramR d) * K.mat * (g⁻¹).1 := by
            rw [hg_gram, hgram_g]
      _ = (g⁻¹).1ᵀ * (K.matᵀ * standardHyperbolicGramR d + standardHyperbolicGramR d * K.mat) *
            (g⁻¹).1 := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [K.skew_gram, Matrix.mul_zero, Matrix.zero_mul]

/-- The identity element acts trivially on `IsotropicInvolutionR d`. -/
theorem act_isotropic_involution_r_one {d : ℕ} (K : IsotropicInvolutionR d) :
    actIsotropicInvolutionR 1 K = K := by
  apply isotropic_involution_r_ext
  simp [actIsotropicInvolutionR]

/-- Group action compatibility `(g₁ * g₂) • K = g₁ • (g₂ • K)`. -/
theorem act_isotropic_involution_r_mul {d : ℕ} (g₁ g₂ : SplitOrthogonalR d)
    (K : IsotropicInvolutionR d) :
    actIsotropicInvolutionR (g₁ * g₂) K =
      actIsotropicInvolutionR g₁ (actIsotropicInvolutionR g₂ K) := by
  apply isotropic_involution_r_ext
  change (g₁ * g₂).1 * K.mat * ((g₁ * g₂)⁻¹).1 =
    g₁.1 * (g₂.1 * K.mat * (g₂⁻¹).1) * (g₁⁻¹).1
  have hinv : ((g₁ * g₂)⁻¹).1 = (g₂⁻¹).1 * (g₁⁻¹).1 :=
    congrArg Subtype.val (_root_.mul_inv_rev g₁ g₂)
  rw [SplitOrthogonalR.mul_val, hinv]
  noncomm_ring

end ContinuousOrthogonalGrassmannian

section ArithmeticLatticeEmbedding

/-- Group homomorphism embedding `O(d, d; ℤ) ↪ O(d, d; ℝ)`. -/
def embedSplitOrthogonalZ (d : ℕ) : SplitOrthogonalZ d →* SplitOrthogonalR d where
  toFun g := ⟨g.1.map (Int.castRingHom ℝ), by
    unfold standardHyperbolicGramR
    have htr : (g.1.map (Int.castRingHom ℝ))ᵀ = g.1ᵀ.map (Int.castRingHom ℝ) := by
      ext i j; rfl
    rw [htr, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
  map_one' := by
    apply SplitOrthogonalR.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalR.ext
    change (g₁.1 * g₂.1).map (Int.castRingHom ℝ) =
      g₁.1.map (Int.castRingHom ℝ) * g₂.1.map (Int.castRingHom ℝ)
    rw [Matrix.map_mul]

/-- The embedding `O(d, d; ℤ) ↪ O(d, d; ℝ)` is injective. -/
theorem embed_split_orthogonal_z_injective (d : ℕ) :
    Function.Injective (embedSplitOrthogonalZ d) := by
  intro g₁ g₂ h
  apply SplitOrthogonalZ.ext
  have hmap : g₁.1.map (Int.castRingHom ℝ) = g₂.1.map (Int.castRingHom ℝ) :=
    congrArg Subtype.val h
  ext i j
  have hentry := congrArg (fun M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ => M i j) hmap
  change ((g₁.1 i j : ℤ) : ℝ) = ((g₂.1 i j : ℤ) : ℝ) at hentry
  exact_mod_cast hentry

/-- An integral `J`-skew involution `K` (`K² = 1`, `Kᵀ J + J K = 0`). -/
structure IsotropicInvolutionZ (d : ℕ) where
  mat : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ
  sq_eq_one : mat * mat = 1
  skew_gram : matᵀ * standardHyperbolicGram d + standardHyperbolicGram d * mat = 0

@[ext]
theorem isotropic_involution_z_ext {d : ℕ} {K₁ K₂ : IsotropicInvolutionZ d}
    (h : K₁.mat = K₂.mat) : K₁ = K₂ := by
  cases K₁
  cases K₂
  dsimp only at h
  subst h
  rfl

/-- Canonical integral reference involution `K₀`. -/
def referenceInvolutionZObj (d : ℕ) : IsotropicInvolutionZ d where
  mat := referenceInvolutionZ d
  sq_eq_one := reference_involution_z_sq d
  skew_gram := reference_involution_z_skew d

/-- Embedding of integral isotropic involutions into real isotropic involutions. -/
def embedIsotropicInvolutionZ {d : ℕ} (K : IsotropicInvolutionZ d) : IsotropicInvolutionR d where
  mat := K.mat.map (Int.castRingHom ℝ)
  sq_eq_one := by
    rw [← Matrix.map_mul, K.sq_eq_one]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  skew_gram := by
    unfold standardHyperbolicGramR
    have htr : (K.mat.map (Int.castRingHom ℝ))ᵀ = K.matᵀ.map (Int.castRingHom ℝ) := by
      ext i j; rfl
    rw [htr, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (by intro a b; simp), K.skew_gram]
    ext i j
    simp

/-- Conjugation action of `O(d, d; ℤ)` on `IsotropicInvolutionZ d`. -/
def actIsotropicInvolutionZ {d : ℕ} (g : SplitOrthogonalZ d) (K : IsotropicInvolutionZ d) :
    IsotropicInvolutionZ d where
  mat := g.1 * K.mat * (g⁻¹).1
  sq_eq_one := by
    calc
      (g.1 * K.mat * (g⁻¹).1) * (g.1 * K.mat * (g⁻¹).1)
          = g.1 * K.mat * ((g⁻¹).1 * g.1) * K.mat * (g⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1 * (K.mat * K.mat) * (g⁻¹).1 := by
            have hinv : (g⁻¹).1 * g.1 = 1 :=
              congrArg Subtype.val (inv_mul_cancel g)
            rw [hinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = g.1 * (g⁻¹).1 := by rw [K.sq_eq_one, Matrix.mul_one]
      _ = 1 := congrArg Subtype.val (mul_inv_cancel g)
  skew_gram := by
    have hginv_gram : (g⁻¹).1ᵀ * standardHyperbolicGram d = standardHyperbolicGram d * g.1 := by
      calc
        (g⁻¹).1ᵀ * standardHyperbolicGram d
            = (standardHyperbolicGram d * g.1ᵀ * standardHyperbolicGram d)ᵀ *
                standardHyperbolicGram d := rfl
        _ = standardHyperbolicGram d * g.1 *
              (standardHyperbolicGram d * standardHyperbolicGram d) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                standard_hyperbolic_gram_symm d]
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGram d * g.1 := by
              rw [standard_hyperbolic_gram_sq d, Matrix.mul_one]
    have hg_gram : g.1ᵀ * standardHyperbolicGram d = standardHyperbolicGram d * (g⁻¹).1 := by
      calc
        g.1ᵀ * standardHyperbolicGram d
            = (standardHyperbolicGram d * standardHyperbolicGram d) *
                (g.1ᵀ * standardHyperbolicGram d) := by
              rw [standard_hyperbolic_gram_sq d, Matrix.one_mul]
        _ = standardHyperbolicGram d *
              (standardHyperbolicGram d * g.1ᵀ * standardHyperbolicGram d) := by
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGram d * (g⁻¹).1 := rfl
    calc
      (g.1 * K.mat * (g⁻¹).1)ᵀ * standardHyperbolicGram d +
          standardHyperbolicGram d * (g.1 * K.mat * (g⁻¹).1)
          = (g⁻¹).1ᵀ * K.matᵀ * (g.1ᵀ * standardHyperbolicGram d) +
              (standardHyperbolicGram d * g.1) * K.mat * (g⁻¹).1 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = (g⁻¹).1ᵀ * K.matᵀ * (standardHyperbolicGram d * (g⁻¹).1) +
            ((g⁻¹).1ᵀ * standardHyperbolicGram d) * K.mat * (g⁻¹).1 := by
            rw [hg_gram, hginv_gram]
      _ = (g⁻¹).1ᵀ * (K.matᵀ * standardHyperbolicGram d + standardHyperbolicGram d * K.mat) *
            (g⁻¹).1 := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [K.skew_gram, Matrix.mul_zero, Matrix.zero_mul]

/-- Equivariance of the embedding `IsotropicInvolutionZ d → IsotropicInvolutionR d`. -/
theorem embed_involution_action_comm {d : ℕ} (g : SplitOrthogonalZ d)
    (K : IsotropicInvolutionZ d) :
    embedIsotropicInvolutionZ (actIsotropicInvolutionZ g K) =
      actIsotropicInvolutionR (embedSplitOrthogonalZ d g) (embedIsotropicInvolutionZ K) := by
  apply isotropic_involution_r_ext
  have hinv : (embedSplitOrthogonalZ d g)⁻¹.1 = (g⁻¹).1.map (Int.castRingHom ℝ) := by
    change ((embedSplitOrthogonalZ d g)⁻¹).1 = (embedSplitOrthogonalZ d g⁻¹).1
    rw [map_inv]
  change (g.1 * K.mat * (g⁻¹).1).map (Int.castRingHom ℝ) =
    g.1.map (Int.castRingHom ℝ) * K.mat.map (Int.castRingHom ℝ) *
      (embedSplitOrthogonalZ d g)⁻¹.1
  rw [hinv, Matrix.map_mul, Matrix.map_mul]

/-- Conjugation by `O(d, d; ℤ)` preserves index-2 nilpotency (`N² = 0`). -/
theorem split_orthogonal_z_conj_nilpotent_index_two {d : ℕ} (g : SplitOrthogonalZ d)
    (N : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ) (hN : N * N = 0) :
    (g.1 * N * (g⁻¹).1) * (g.1 * N * (g⁻¹).1) = 0 := by
  calc
    (g.1 * N * (g⁻¹).1) * (g.1 * N * (g⁻¹).1)
        = g.1 * N * ((g⁻¹).1 * g.1) * N * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = g.1 * (N * N) * (g⁻¹).1 := by
          have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
          rw [hinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]

end ArithmeticLatticeEmbedding

section ModularCRTChannelsAndTriangle

/-- Modular reduction of the `d`-fold standard hyperbolic Gram matrix to `ZMod m`. -/
def standardHyperbolicGramZMod (d m : ℕ) : Matrix (Fin (d * 2)) (Fin (d * 2)) (ZMod m) :=
  (standardHyperbolicGram d).map (Int.castRingHom (ZMod m))

/-- Symmetry of `standardHyperbolicGramZMod d m`. -/
theorem standard_hyperbolic_gram_zmod_symm (d m : ℕ) :
    (standardHyperbolicGramZMod d m)ᵀ = standardHyperbolicGramZMod d m := by
  unfold standardHyperbolicGramZMod
  have htr : ((standardHyperbolicGram d).map (Int.castRingHom (ZMod m)))ᵀ =
      (standardHyperbolicGram d)ᵀ.map (Int.castRingHom (ZMod m)) := by
    ext i j; rfl
  rw [htr, standard_hyperbolic_gram_symm d]

/-- Involutivity `J² = 1` of `standardHyperbolicGramZMod d m`. -/
theorem standard_hyperbolic_gram_zmod_sq (d m : ℕ) :
    standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m = 1 := by
  unfold standardHyperbolicGramZMod
  rw [← Matrix.map_mul, standard_hyperbolic_gram_sq d]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Modular split orthogonal group `O(d, d; ZMod m)` preserving `standardHyperbolicGramZMod d m`. -/
def SplitOrthogonalZMod (d m : ℕ) : Type :=
  {M : Matrix (Fin (d * 2)) (Fin (d * 2)) (ZMod m) //
    Mᵀ * standardHyperbolicGramZMod d m * M = standardHyperbolicGramZMod d m}

namespace SplitOrthogonalZMod

@[ext]
theorem ext {d m : ℕ} {g₁ g₂ : SplitOrthogonalZMod d m} (h : g₁.1 = g₂.1) : g₁ = g₂ :=
  Subtype.ext h

private lemma inv_left_mul {d m : ℕ} (M : SplitOrthogonalZMod d m) :
    (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m) * M.1 = 1 := by
  calc
    (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m) * M.1
        = standardHyperbolicGramZMod d m * (M.1ᵀ * standardHyperbolicGramZMod d m * M.1) := by
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m := by rw [M.2]
    _ = 1 := standard_hyperbolic_gram_zmod_sq d m

private lemma mul_inv_right {d m : ℕ} (M : SplitOrthogonalZMod d m) :
    M.1 * (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m) = 1 :=
  _root_.mul_eq_one_comm.mp (inv_left_mul M)

private lemma conjugate_gram_eq {d m : ℕ} (M : SplitOrthogonalZMod d m) :
    M.1 * standardHyperbolicGramZMod d m * M.1ᵀ = standardHyperbolicGramZMod d m := by
  calc
    M.1 * standardHyperbolicGramZMod d m * M.1ᵀ
        = (M.1 * standardHyperbolicGramZMod d m * M.1ᵀ) *
            (standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m) := by
          rw [standard_hyperbolic_gram_zmod_sq d m, Matrix.mul_one]
    _ = (M.1 * (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m)) *
          standardHyperbolicGramZMod d m := by
          simp only [Matrix.mul_assoc]
    _ = 1 * standardHyperbolicGramZMod d m := by rw [mul_inv_right M]
    _ = standardHyperbolicGramZMod d m := Matrix.one_mul _

private lemma inv_mem {d m : ℕ} (M : SplitOrthogonalZMod d m) :
    (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m)ᵀ *
        standardHyperbolicGramZMod d m *
        (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m) =
      standardHyperbolicGramZMod d m := by
  calc
    (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m)ᵀ *
        standardHyperbolicGramZMod d m *
        (standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m)
        = standardHyperbolicGramZMod d m *
            (M.1 * (standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m) *
              standardHyperbolicGramZMod d m * M.1ᵀ) * standardHyperbolicGramZMod d m := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            standard_hyperbolic_gram_zmod_symm d m]
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramZMod d m *
          (M.1 * standardHyperbolicGramZMod d m * M.1ᵀ) * standardHyperbolicGramZMod d m := by
          rw [standard_hyperbolic_gram_zmod_sq d m, Matrix.mul_one]
    _ = standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m *
          standardHyperbolicGramZMod d m := by
          rw [conjugate_gram_eq M]
    _ = standardHyperbolicGramZMod d m := by
          rw [standard_hyperbolic_gram_zmod_sq d m, Matrix.one_mul]

instance (d m : ℕ) : Group (SplitOrthogonalZMod d m) where
  one := ⟨1, by simp⟩
  mul M N := ⟨M.1 * N.1, by
    rw [Matrix.transpose_mul]
    calc
      N.1ᵀ * M.1ᵀ * standardHyperbolicGramZMod d m * (M.1 * N.1)
          = N.1ᵀ * (M.1ᵀ * standardHyperbolicGramZMod d m * M.1) * N.1 := by
            simp only [Matrix.mul_assoc]
      _ = N.1ᵀ * standardHyperbolicGramZMod d m * N.1 := by rw [M.2]
      _ = standardHyperbolicGramZMod d m := N.2⟩
  inv M := ⟨standardHyperbolicGramZMod d m * M.1ᵀ * standardHyperbolicGramZMod d m, inv_mem M⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel M := Subtype.ext (inv_left_mul M)

instance (d m : ℕ) : Inhabited (SplitOrthogonalZMod d m) := ⟨1⟩

@[simp] theorem one_val (d m : ℕ) : (1 : SplitOrthogonalZMod d m).1 = 1 := rfl
@[simp] theorem mul_val {d m : ℕ} (g₁ g₂ : SplitOrthogonalZMod d m) :
    (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
@[simp] theorem inv_val {d m : ℕ} (g : SplitOrthogonalZMod d m) :
    (g⁻¹).1 = standardHyperbolicGramZMod d m * g.1ᵀ * standardHyperbolicGramZMod d m := rfl

end SplitOrthogonalZMod

/-- Modular reduction homomorphism `O(d, d; ℤ) →* O(d, d; ZMod m)`. -/
def reduceSplitOrthogonalZMod (d m : ℕ) : SplitOrthogonalZ d →* SplitOrthogonalZMod d m where
  toFun g := ⟨g.1.map (Int.castRingHom (ZMod m)),
    narain_orthogonal_descends_to_crt_channel m g.1 (standardHyperbolicGram d) g.2⟩
  map_one' := by
    apply SplitOrthogonalZMod.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalZMod.ext
    change (g₁.1 * g₂.1).map (Int.castRingHom (ZMod m)) =
      g₁.1.map (Int.castRingHom (ZMod m)) * g₂.1.map (Int.castRingHom (ZMod m))
    rw [Matrix.map_mul]

/-- A modular `J`-skew involution over `ZMod m`. -/
structure IsotropicInvolutionZMod (d m : ℕ) where
  mat : Matrix (Fin (d * 2)) (Fin (d * 2)) (ZMod m)
  sq_eq_one : mat * mat = 1
  skew_gram : matᵀ * standardHyperbolicGramZMod d m + standardHyperbolicGramZMod d m * mat = 0

@[ext]
theorem isotropic_involution_zmod_ext {d m : ℕ} {K₁ K₂ : IsotropicInvolutionZMod d m}
    (h : K₁.mat = K₂.mat) : K₁ = K₂ := by
  cases K₁
  cases K₂
  dsimp only at h
  subst h
  rfl

/-- Modular reduction of an integral isotropic involution to `ZMod m`. -/
def reduceIsotropicInvolutionZMod (d m : ℕ) (K : IsotropicInvolutionZ d) :
    IsotropicInvolutionZMod d m where
  mat := K.mat.map (Int.castRingHom (ZMod m))
  sq_eq_one := by
    rw [← Matrix.map_mul, K.sq_eq_one]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  skew_gram := by
    unfold standardHyperbolicGramZMod
    have htr : (K.mat.map (Int.castRingHom (ZMod m)))ᵀ =
        K.matᵀ.map (Int.castRingHom (ZMod m)) := by
      ext i j; rfl
    rw [htr, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (by intro a b; simp), K.skew_gram]
    ext i j
    simp

/-- Canonical modular reference isotropic involution `K₀ mod m`. -/
def referenceInvolutionZMod (d m : ℕ) : IsotropicInvolutionZMod d m :=
  reduceIsotropicInvolutionZMod d m (referenceInvolutionZObj d)

instance (d m : ℕ) : Inhabited (IsotropicInvolutionZMod d m) :=
  ⟨referenceInvolutionZMod d m⟩

/-- Conjugation action of `O(d, d; ZMod m)` on `IsotropicInvolutionZMod d m`. -/
def actIsotropicInvolutionZMod {d m : ℕ} (g : SplitOrthogonalZMod d m)
    (K : IsotropicInvolutionZMod d m) : IsotropicInvolutionZMod d m where
  mat := g.1 * K.mat * (g⁻¹).1
  sq_eq_one := by
    calc
      (g.1 * K.mat * (g⁻¹).1) * (g.1 * K.mat * (g⁻¹).1)
          = g.1 * K.mat * ((g⁻¹).1 * g.1) * K.mat * (g⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1 * (K.mat * K.mat) * (g⁻¹).1 := by
            have hinv : (g⁻¹).1 * g.1 = 1 :=
              congrArg Subtype.val (inv_mul_cancel g)
            rw [hinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = g.1 * (g⁻¹).1 := by rw [K.sq_eq_one, Matrix.mul_one]
      _ = 1 := congrArg Subtype.val (mul_inv_cancel g)
  skew_gram := by
    have hginv_gram :
        (g⁻¹).1ᵀ * standardHyperbolicGramZMod d m = standardHyperbolicGramZMod d m * g.1 := by
      calc
        (g⁻¹).1ᵀ * standardHyperbolicGramZMod d m
            = (standardHyperbolicGramZMod d m * g.1ᵀ * standardHyperbolicGramZMod d m)ᵀ *
                standardHyperbolicGramZMod d m := rfl
        _ = standardHyperbolicGramZMod d m * g.1 *
              (standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                standard_hyperbolic_gram_zmod_symm d m]
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramZMod d m * g.1 := by
              rw [standard_hyperbolic_gram_zmod_sq d m, Matrix.mul_one]
    have hg_gram :
        g.1ᵀ * standardHyperbolicGramZMod d m = standardHyperbolicGramZMod d m * (g⁻¹).1 := by
      calc
        g.1ᵀ * standardHyperbolicGramZMod d m
            = (standardHyperbolicGramZMod d m * standardHyperbolicGramZMod d m) *
                (g.1ᵀ * standardHyperbolicGramZMod d m) := by
              rw [standard_hyperbolic_gram_zmod_sq d m, Matrix.one_mul]
        _ = standardHyperbolicGramZMod d m *
              (standardHyperbolicGramZMod d m * g.1ᵀ * standardHyperbolicGramZMod d m) := by
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramZMod d m * (g⁻¹).1 := rfl
    calc
      (g.1 * K.mat * (g⁻¹).1)ᵀ * standardHyperbolicGramZMod d m +
          standardHyperbolicGramZMod d m * (g.1 * K.mat * (g⁻¹).1)
          = (g⁻¹).1ᵀ * K.matᵀ * (g.1ᵀ * standardHyperbolicGramZMod d m) +
              (standardHyperbolicGramZMod d m * g.1) * K.mat * (g⁻¹).1 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = (g⁻¹).1ᵀ * K.matᵀ * (standardHyperbolicGramZMod d m * (g⁻¹).1) +
            ((g⁻¹).1ᵀ * standardHyperbolicGramZMod d m) * K.mat * (g⁻¹).1 := by
            rw [hg_gram, hginv_gram]
      _ = (g⁻¹).1ᵀ *
            (K.matᵀ * standardHyperbolicGramZMod d m + standardHyperbolicGramZMod d m * K.mat) *
            (g⁻¹).1 := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [K.skew_gram, Matrix.mul_zero, Matrix.zero_mul]

/-- Equivariance of modular reduction `IsotropicInvolutionZ d → IsotropicInvolutionZMod d m`. -/
theorem reduce_involution_action_comm {d m : ℕ} (g : SplitOrthogonalZ d)
    (K : IsotropicInvolutionZ d) :
    reduceIsotropicInvolutionZMod d m (actIsotropicInvolutionZ g K) =
      actIsotropicInvolutionZMod (reduceSplitOrthogonalZMod d m g)
        (reduceIsotropicInvolutionZMod d m K) := by
  apply isotropic_involution_zmod_ext
  have hinv : (reduceSplitOrthogonalZMod d m g)⁻¹.1 =
      (g⁻¹).1.map (Int.castRingHom (ZMod m)) := by
    change ((reduceSplitOrthogonalZMod d m g)⁻¹).1 = (reduceSplitOrthogonalZMod d m g⁻¹).1
    rw [map_inv]
  change (g.1 * K.mat * (g⁻¹).1).map (Int.castRingHom (ZMod m)) =
    g.1.map (Int.castRingHom (ZMod m)) * K.mat.map (Int.castRingHom (ZMod m)) *
      (reduceSplitOrthogonalZMod d m g)⁻¹.1
  rw [hinv, Matrix.map_mul, Matrix.map_mul]

/-- Modular descent of conjugated index-2 nilpotent operators (`N² = 0`). -/
theorem reduce_nilpotent_conj_index_two {d m : ℕ} (g : SplitOrthogonalZ d)
    (N : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ) (hN : N * N = 0) :
    let Nm := N.map (Int.castRingHom (ZMod m))
    let gm := reduceSplitOrthogonalZMod d m g
    (gm.1 * Nm * (gm⁻¹).1) * (gm.1 * Nm * (gm⁻¹).1) = 0 := by
  intro Nm gm
  calc
    (gm.1 * Nm * (gm⁻¹).1) * (gm.1 * Nm * (gm⁻¹).1)
        = gm.1 * Nm * ((gm⁻¹).1 * gm.1) * Nm * (gm⁻¹).1 := by
          simp only [Matrix.mul_assoc]
    _ = gm.1 * (Nm * Nm) * (gm⁻¹).1 := by
          have hinv : (gm⁻¹).1 * gm.1 = 1 := congrArg Subtype.val (inv_mul_cancel gm)
          rw [hinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          have hNm : Nm * Nm = 0 := drazin_radical_descends_to_crt_channel m N hN
          rw [hNm, Matrix.mul_zero, Matrix.zero_mul]

private lemma eq_of_zmod_eq_and_bound {M : ℕ} (hM : 0 < M) (x y : ℤ)
    (hmod : (x : ZMod M) = (y : ZMod M))
    (hx : 2 * |x| < (M : ℤ)) (hy : 2 * |y| < (M : ℤ)) : x = y := by
  have hdvd : (M : ℤ) ∣ (x - y) := by
    have hdiff : ((x - y : ℤ) : ZMod M) = 0 := by
      calc
        ((x - y : ℤ) : ZMod M) = (x : ZMod M) - (y : ZMod M) := by simp
        _ = 0 := sub_eq_zero.mpr hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) M).mp hdiff
  rcases hdvd with ⟨k, hk⟩
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hdiff_lt : |x - y| < (M : ℤ) := by
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    linarith [htri, hx, hy]
  have hk_abs : |k| * (M : ℤ) < (M : ℤ) := by
    have h1 : |x - y| = (M : ℤ) * |k| := by
      rw [hk, abs_mul, abs_of_pos hMpos]
    linarith [hdiff_lt, h1]
  have hk0 : k = 0 := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    nlinarith [hk_abs, hMpos, hge]
  rw [hk0, mul_zero] at hk
  linarith [hk]

/-- Entrywise multi-channel Chinese Remainder Theorem uniqueness for bounded integer matrices. -/
theorem crt_int_matrix_unique {n s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hboundA : ∀ r c, 2 * |A r c| < (∏ i : Fin s, (m i : ℤ)))
    (hboundB : ∀ r c, 2 * |B r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      A.map (Int.castRingHom (ZMod (m i))) = B.map (Int.castRingHom (ZMod (m i)))) :
    A = B := by
  ext r c
  have hprod_pos : 0 < ∏ i : Fin s, m i :=
    Finset.prod_pos fun i _ => hpos i
  have hmod_all : ∀ i : Fin s, (A r c : ZMod (m i)) = (B r c : ZMod (m i)) := fun i => by
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod (m i)) => M r c) (hcong i)
    simpa using hi
  have hmod_prod : (A r c : ZMod (∏ i : Fin s, m i)) = (B r c : ZMod (∏ i : Fin s, m i)) :=
    crt_fin_prod_unique m (fun i j hij => hcop hij) (A r c) (B r c) hmod_all
  have hcast_prod : ((∏ i : Fin s, m i : ℕ) : ℤ) = ∏ i : Fin s, (m i : ℤ) := by
    simp [Nat.cast_prod]
  exact eq_of_zmod_eq_and_bound hprod_pos (A r c) (B r c) hmod_prod
    (hcast_prod.symm ▸ hboundA r c) (hcast_prod.symm ▸ hboundB r c)

/-- Bounded elements of `O(d, d; ℤ)` are uniquely determined by their pairwise coprime CRT
channel reductions. -/
theorem crt_split_orthogonal_unique {d s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (g₁ g₂ : SplitOrthogonalZ d)
    (hbound1 : ∀ r c, 2 * |g₁.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hbound2 : ∀ r c, 2 * |g₂.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      reduceSplitOrthogonalZMod d (m i) g₁ = reduceSplitOrthogonalZMod d (m i) g₂) :
    g₁ = g₂ := by
  apply SplitOrthogonalZ.ext
  exact crt_int_matrix_unique m hpos hcop g₁.1 g₂.1 hbound1 hbound2 fun i =>
    congrArg Subtype.val (hcong i)

/-- **Closing the Triangle:** Two bounded elements of `O(d, d; ℤ)` agreeing across all pairwise
coprime CRT channels determine the exact same element of `O(d, d; ℝ)` and the exact same action
on every real isotropic involution `K : IsotropicInvolutionR d`. -/
theorem crt_split_orthogonal_determines_real_action {d s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (g₁ g₂ : SplitOrthogonalZ d)
    (hbound1 : ∀ r c, 2 * |g₁.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hbound2 : ∀ r c, 2 * |g₂.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      reduceSplitOrthogonalZMod d (m i) g₁ = reduceSplitOrthogonalZMod d (m i) g₂)
    (K : IsotropicInvolutionR d) :
    embedSplitOrthogonalZ d g₁ = embedSplitOrthogonalZ d g₂ ∧
      actIsotropicInvolutionR (embedSplitOrthogonalZ d g₁) K =
        actIsotropicInvolutionR (embedSplitOrthogonalZ d g₂) K := by
  have heq : g₁ = g₂ := crt_split_orthogonal_unique m hpos hcop g₁ g₂ hbound1 hbound2 hcong
  subst heq
  exact ⟨rfl, rfl⟩

end ModularCRTChannelsAndTriangle

section NoncommutativityWitnesses

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) (ZMod m)` when `1 < m`. -/
theorem mat2_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

#print axioms standard_hyperbolic_gram_r_symm
#print axioms standard_hyperbolic_gram_r_sq
#print axioms proj_plus_idemp
#print axioms proj_minus_idemp
#print axioms proj_plus_mul_minus
#print axioms proj_plus_add_minus
#print axioms proj_plus_isotropic
#print axioms proj_minus_isotropic
#print axioms reference_involution_z_sq
#print axioms reference_involution_z_skew
#print axioms act_isotropic_involution_r_one
#print axioms act_isotropic_involution_r_mul
#print axioms embed_split_orthogonal_z_injective
#print axioms embed_involution_action_comm
#print axioms split_orthogonal_z_conj_nilpotent_index_two
#print axioms standard_hyperbolic_gram_zmod_symm
#print axioms standard_hyperbolic_gram_zmod_sq
#print axioms reduce_involution_action_comm
#print axioms reduce_nilpotent_conj_index_two
#print axioms crt_int_matrix_unique
#print axioms crt_split_orthogonal_unique
#print axioms crt_split_orthogonal_determines_real_action
#print axioms mat2_int_noncomm_witness
#print axioms mat2_real_noncomm_witness
#print axioms mat2_zmod_noncomm_witness

end InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
