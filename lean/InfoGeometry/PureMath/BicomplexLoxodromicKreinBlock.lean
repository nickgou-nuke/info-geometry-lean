/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/BicomplexLoxodromicKreinBlock.lean

  Pure-mathematics formalization of the canonical 4×4 real bicomplex
  (ℂ ⊗_ℝ ℂ') operator block with respect to the split (2,2) Witt bilinear
  form `eta4 = [[0, I₂], [I₂, 0]]`:

  1. Commuting para-complex structure `jPara` (`jPara² = I₄`) and complex
     structure `iOsc` (`iOsc² = -I₄`), yielding the second complex structure
     `kMix := jPara * iOsc` (`kMix² = -I₄`).
  2. Exact `eta4`-adjointness classification:
       `jPara`, `iOsc`, and `aLox γ ω := γ • jPara + ω • iOsc` are `eta4`-skew,
       while `kMix` is `eta4`-self-adjoint.
  3. Corrected bi-symplectic vs. symmetric (2,2) bilinear quartet:
       `eta4 * jPara` and `eta4 * iOsc` are skew-symmetric (so their quadratic
       forms vanish identically on ℝ⁴), whereas `eta4` and `eta4 * kMix` are
       symmetric (with an explicit nonzero quadratic witness for `eta4 * kMix`).
  4. Orthogonal idempotents `pPlus, pMinus = (I₄ ± jPara) / 2` commuting with
     `iOsc`, decoupling `aLox γ ω` on the two 2D isotropic sheets, and the
     exact square identity for `-(aLox γ ω)² = (ω² - γ²) I₄ - 2γω kMix`.
  5. Closed T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`.

  Zero sorry, zero custom axioms.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

open scoped Matrix

/-- 4×4 real matrix type on the split `(2, 2)` carrier. -/
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℝ

/-- 4×4 split `(2, 2)` Witt bilinear form `[[0, I₂], [I₂, 0]]`. -/
def eta4 : M4 :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Para-complex dilation generator `[[I₂, 0], [0, -I₂]]`. -/
def jPara : M4 :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Complex rotation generator `[[R₂, 0], [0, R₂]]`, `R₂ = [[0, -1], [1, 0]]`. -/
def iOsc : M4 :=
  !![0, -1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]

/-- Second complex structure `kMix = jPara * iOsc`. -/
def kMix : M4 := jPara * iOsc

/-- Canonical idempotent projector onto the `+1` eigensheet of `jPara`. -/
noncomputable def pPlus : M4 := (1 / 2 : ℝ) • (1 + jPara)

/-- Canonical idempotent projector onto the `-1` eigensheet of `jPara`. -/
noncomputable def pMinus : M4 := (1 / 2 : ℝ) • (1 - jPara)

/-- Canonical 4×4 loxodromic generator `γ • jPara + ω • iOsc`. -/
def aLox (γ ω : ℝ) : M4 := γ • jPara + ω • iOsc

/-- `eta4` is symmetric and an involution. -/
theorem eta4_symm_involution : eta4.transpose = eta4 ∧ eta4 * eta4 = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [eta4, Matrix.transpose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [eta4, Matrix.mul_apply, Fin.sum_univ_four]

/-- `jPara` squares to `+I₄`. -/
theorem j_para_sq : jPara * jPara = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jPara, Matrix.mul_apply, Fin.sum_univ_four]

/-- `iOsc` squares to `-I₄`. -/
theorem i_osc_sq : iOsc * iOsc = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [iOsc, Matrix.mul_apply, Fin.sum_univ_four]

/-- `jPara` and `iOsc` commute, generating the commutative bicomplex subalgebra `ℂ ⊗_ℝ ℂ'`. -/
theorem j_para_comm_i_osc : jPara * iOsc = iOsc * jPara := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jPara, iOsc, Matrix.mul_apply, Fin.sum_univ_four]

/-- The product `kMix = jPara * iOsc` is a second complex structure (`kMix² = -I₄`). -/
theorem k_mix_sq : kMix * kMix = -1 := by
  dsimp [kMix]
  calc jPara * iOsc * (jPara * iOsc)
      = jPara * (iOsc * jPara) * iOsc := by simp only [Matrix.mul_assoc]
    _ = jPara * (jPara * iOsc) * iOsc := by rw [← j_para_comm_i_osc]
    _ = (jPara * jPara) * (iOsc * iOsc) := by simp only [Matrix.mul_assoc]
    _ = (1 : M4) * (-1) := by rw [j_para_sq, i_osc_sq]
    _ = -1 := by simp

/-- `jPara` is `eta4`-skew. -/
theorem j_para_krein_skew : eta4 * jPara.transpose * eta4 = -jPara := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_four];
     norm_num [eta4, jPara])

/-- `iOsc` is `eta4`-skew. -/
theorem i_osc_krein_skew : eta4 * iOsc.transpose * eta4 = -iOsc := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_four];
     norm_num [eta4, iOsc])

/-- `kMix` is `eta4`-self-adjoint (not skew). -/
theorem k_mix_krein_self_adjoint : eta4 * kMix.transpose * eta4 = kMix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four];
     norm_num [eta4, jPara, iOsc, kMix])

/-- Every loxodromic combination `γ • jPara + ω • iOsc` is `eta4`-skew. -/
theorem a_lox_krein_skew (γ ω : ℝ) :
    eta4 * (aLox γ ω).transpose * eta4 = -(aLox γ ω) := by
  dsimp [aLox]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      j_para_krein_skew, i_osc_krein_skew]
  simp only [smul_neg, neg_add_rev]
  rw [add_comm]

/-- `eta4 * jPara` is skew-symmetric (symplectic 2-form, not a symmetric metric). -/
theorem omega_j_skew : (eta4 * jPara).transpose = -(eta4 * jPara) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [eta4, jPara, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- `eta4 * iOsc` is skew-symmetric (symplectic 2-form, not a symmetric metric). -/
theorem omega_i_skew : (eta4 * iOsc).transpose = -(eta4 * iOsc) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [eta4, iOsc, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- `eta4 * kMix` is symmetric (giving the second `(2, 2)` metric alongside `eta4`). -/
theorem metric_k_mix_symm : (eta4 * kMix).transpose = eta4 * kMix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [eta4, jPara, iOsc, kMix, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- Because `eta4 * jPara` is skew-symmetric, its quadratic form vanishes identically on `ℝ⁴`. -/
theorem omega_j_quadratic_vanishes (z : Fin 4 → ℝ) :
    dotProduct z ((eta4 * jPara) *ᵥ z) = 0 := by
  simp [eta4, jPara, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Because `eta4 * iOsc` is skew-symmetric, its quadratic form vanishes identically on `ℝ⁴`. -/
theorem omega_i_quadratic_vanishes (z : Fin 4 → ℝ) :
    dotProduct z ((eta4 * iOsc) *ᵥ z) = 0 := by
  simp [eta4, iOsc, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Concrete non-vanishing quadratic evaluation of the symmetric form `eta4 * kMix`. -/
theorem metric_k_mix_quadratic_nonzero :
    dotProduct ![1, 0, 0, 1] ((eta4 * kMix) *ᵥ ![1, 0, 0, 1]) ≠ 0 := by
  norm_num [eta4, jPara, iOsc, kMix, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]

/-- `pPlus` and `pMinus` form a complete pair of orthogonal idempotents. -/
theorem p_idempotents :
    pPlus * pPlus = pPlus ∧
    pMinus * pMinus = pMinus ∧
    pPlus * pMinus = 0 ∧
    pPlus + pMinus = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pPlus, pMinus, jPara, Matrix.mul_apply, Fin.sum_univ_four])

/-- Both sheet projectors commute with `iOsc`. -/
theorem p_comm_i_osc :
    pPlus * iOsc = iOsc * pPlus ∧ pMinus * iOsc = iOsc * pMinus := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pPlus, pMinus, jPara, iOsc, Matrix.mul_apply, Fin.sum_univ_four])

/-- Decoupled action of `aLox γ ω` on the two 2D eigensheets of `jPara`. -/
theorem a_lox_sheet_action (γ ω : ℝ) :
    aLox γ ω * pPlus = pPlus * (γ • (1 : M4) + ω • iOsc) ∧
    aLox γ ω * pMinus = pMinus * (-γ • (1 : M4) + ω • iOsc) := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [aLox, pPlus, pMinus, jPara, iOsc, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring)

/-- Exact square formula `aLox(γ, ω)² = (γ² - ω²) I₄ + 2γω kMix`. -/
theorem a_lox_sq (γ ω : ℝ) :
    aLox γ ω * aLox γ ω = (γ ^ 2 - ω ^ 2) • (1 : M4) + (2 * γ * ω) • kMix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [aLox, jPara, iOsc, kMix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Spectral-positivity formula `-(aLox(γ, ω)²) = (ω² - γ²) I₄ + (-2γω) kMix`,
    whose real part `ω² - γ²` changes sign exactly at `|γ| = |ω|`. -/
theorem neg_a_lox_sq (γ ω : ℝ) :
    -(aLox γ ω * aLox γ ω) = (ω ^ 2 - γ ^ 2) • (1 : M4) + (-2 * γ * ω) • kMix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [aLox, jPara, iOsc, kMix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Closed T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨eta4, jPara, ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h
  norm_num [eta4, jPara, Matrix.mul_apply, Fin.sum_univ_four] at h02

/-- **Metriplectic First & Second Laws on Loxodromic Space**:
    For `H(z) = ½ ⟨z, η₄ z⟩` (`∇H = η₄ z`) and `S(z) = ½ ⟨z, jPara z⟩` (`∇S = jPara z`):
    (1) First Law: `⟨∇H(z), aLox γ ω z⟩ = 0` (exact energy conservation),
    (2) Casimir Orthogonality: `⟨∇S(z), (ω • iOsc) z⟩ = 0` (`{S, H} = 0`),
    (3) Second Law: `⟨∇S(z), aLox γ ω z⟩ = γ ∑ zᵢ²` (strict production when `γ > 0`). -/
theorem metriplectic_loxodromic_laws (γ ω : ℝ) (z : Fin 4 → ℝ) :
    dotProduct (eta4.mulVec z) ((aLox γ ω).mulVec z) = 0 ∧
    dotProduct (jPara.mulVec z) ((ω • iOsc).mulVec z) = 0 ∧
    dotProduct (jPara.mulVec z) ((aLox γ ω).mulVec z) = γ * ∑ i : Fin 4, (z i) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta4, jPara, iOsc, aLox]
    ring

#print axioms eta4_symm_involution
#print axioms j_para_sq
#print axioms i_osc_sq
#print axioms j_para_comm_i_osc
#print axioms k_mix_sq
#print axioms j_para_krein_skew
#print axioms i_osc_krein_skew
#print axioms k_mix_krein_self_adjoint
#print axioms a_lox_krein_skew
#print axioms omega_j_skew
#print axioms omega_i_skew
#print axioms metric_k_mix_symm
#print axioms omega_j_quadratic_vanishes
#print axioms omega_i_quadratic_vanishes
#print axioms metric_k_mix_quadratic_nonzero
#print axioms p_idempotents
#print axioms p_comm_i_osc
#print axioms a_lox_sheet_action
#print axioms a_lox_sq
#print axioms neg_a_lox_sq
#print axioms mat4_real_noncomm
#print axioms metriplectic_loxodromic_laws

end InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
