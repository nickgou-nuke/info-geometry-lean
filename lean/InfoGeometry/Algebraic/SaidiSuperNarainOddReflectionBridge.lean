/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.StabilizerCodeNarainLattice
import InfoGeometry.Superalgebra.GLpqRootWeightLattices
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge

/-!
# Saidi Super-Narain Lattices Λ_{p,q} & sl(2|1) / sl(1|2) Odd-Reflection Gram Matrices

Formalizes the algebraic core of El Hassan Saidi,
*From Lie Superalgebra Root Lattices to Generalized Narain-Chern-Simons Theory* (`arXiv:2612.05626v1`),
bridging into `InfoGeometry.Algebraic.StabilizerCodeNarainLattice`:
1. All six odd-reflection Cartan/Gram matrices of `sl(2|1)` and `sl(1|2)` over `Matrix (Fin 2) (Fin 2) ℤ`:
   `!![2, -1; -1, 0]`, `!![0, 1; 1, 0]`, `!![0, -1; -1, 2]`, and their negatives.
2. Symmetry, diagonal evenness (`2 ∣ C i i`), and unimodularity (`det C = -1`) for all six.
3. Explicit index-two integer congruence matrices `W_{(a)}` (`|det W_{(a)}| = 2`) satisfying
   `W_{(a)}ᵀ * C_{(a)} * W_{(a)} = !![2, 0; 0, -2]` (matching the Construction-A split quadratic form).
4. Block decomposition of unbalanced Super-Narain lattices `Λ_{p,q}` (`ν = p - q`).
-/

open Matrix

section OddReflectionNarainRealizations

/-- First `sl(2|1)` odd-reflection Gram matrix `[[2, -1], [-1, 0]]`. -/
def gramC1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 0]
/-- Second `sl(2|1)` odd-reflection Gram matrix (hyperbolic cell `U = [[0, 1], [1, 0]]`). -/
def gramC2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
/-- Third `sl(2|1)` odd-reflection Gram matrix `[[0, -1], [-1, 2]]`. -/
def gramC3 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, 2]

/-- Indexed family of all six `sl(2|1)` / `sl(1|2)` odd-reflection Gram matrices. -/
def sl21OddGram : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => gramC1
  | 1 => gramC2
  | 2 => gramC3
  | 3 => -gramC1
  | 4 => -gramC2
  | 5 => -gramC3

/-- Target index-two diagonal split form `diag(2, -2)`. -/
def diagTwoMinusTwo : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, -2]

/-- Explicit congruence matrices `W_{(a)}` with `|det W_{(a)}| = 2` for all six realizations. -/
def sl21CongruenceW : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 1; 0, 2]
  | 1 => !![1, 1; 1, -1]
  | 2 => !![0, 2; 1, 1]
  | 3 => !![1, 1; 2, 0]
  | 4 => !![1, 1; -1, 1]
  | 5 => !![2, 0; 1, 1]

/-- **Evenness, Symmetry, and Unimodularity (`det = -1`):**
Every one of the six `sl(2|1)` / `sl(1|2)` odd-reflection Gram matrices is symmetric,
even on the diagonal, and unimodular with `det = -1`. -/
theorem sl21OddGram_even_symm_unimodular (a : Fin 6) :
    (sl21OddGram a)ᵀ = sl21OddGram a ∧
    (2 ∣ sl21OddGram a 0 0 ∧ 2 ∣ sl21OddGram a 1 1) ∧
    (sl21OddGram a).det = -1 := by
  fin_cases a <;>
  · refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sl21OddGram, gramC1, gramC2, gramC3]
    · simp [sl21OddGram, gramC1, gramC2, gramC3]
    · simp [sl21OddGram, gramC1, gramC2, gramC3]
    · simp [sl21OddGram, gramC1, gramC2, gramC3, Matrix.det_fin_two]

/-- **Index-Two Congruence Diagonalization (`Wᵀ C W = diag(2, -2)`, `|det W| = 2`):**
Every `sl(2|1)` / `sl(1|2)` odd-reflection Narain realization maps onto `diag(2, -2)`
under an integer congruence `W_{(a)}` of index `|det W_{(a)}| = 2`. -/
theorem sl21OddGram_congruence_diag (a : Fin 6) :
    (sl21CongruenceW a)ᵀ * sl21OddGram a * sl21CongruenceW a = diagTwoMinusTwo ∧
    ((sl21CongruenceW a).det = 2 ∨ (sl21CongruenceW a).det = -2) := by
  fin_cases a <;>
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl21CongruenceW, sl21OddGram, gramC1, gramC2, gramC3, diagTwoMinusTwo,
          Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sl21CongruenceW, Matrix.det_fin_two]

end OddReflectionNarainRealizations

section UnbalancedSuperNarain

variable {p q : ℕ}

/--
Block Gram matrix `fromBlocks K M Mᵀ L` modeling an unbalanced Super-Narain lattice `Λ_{p,q}`
with balanced Narain core `K` and unbalanced residual sector `L` (`ν = p - q`).
-/
def superNarainBlockGram
    (K : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks K M Mᵀ L

/-- If `K` and `L` are symmetric, the Super-Narain block Gram matrix is symmetric. -/
theorem superNarainBlockGram_symm
    (K : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hK : Kᵀ = K) (hL : Lᵀ = L) :
    (superNarainBlockGram K M L)ᵀ = superNarainBlockGram K M L := by
  unfold superNarainBlockGram
  rw [Matrix.fromBlocks_transpose, hK, hL, Matrix.transpose_transpose]

/-- Trace of the Super-Narain block Gram matrix splits additively across balanced and unbalanced sectors. -/
theorem superNarainBlockGram_trace
    (K : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ) :
    Matrix.trace (superNarainBlockGram K M L) = Matrix.trace K + Matrix.trace L := by
  unfold superNarainBlockGram
  simp [Matrix.trace, Fintype.sum_sum_type]

end UnbalancedSuperNarain

section SaidiPaperFullFormalization

/-- Eq. (3.58): `sl(3|0)` and `sl(0|3)` Cartan matrices (`det = 3`, opposite signs). -/
def gramSl30 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
def gramSl03 : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 1, -2]

theorem sl30_sl03_neg_and_det_three :
    gramSl03 = -gramSl30 ∧ gramSl30.det = 3 ∧ gramSl03.det = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gramSl30, gramSl03]
  · simp [gramSl30, Matrix.det_fin_two]
  · simp [gramSl03, Matrix.det_fin_two]

/-- Eq. (4.6)–(4.7): `gl(2|1)` `3 × 3` intersection matrix `gl(1)_{α₀} ⊕ sl(2|1)` (`det = -1`). -/
def gl21IntersectionGram (a : Fin 6) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks !![1] 0 0 (sl21OddGram a)

theorem gl21IntersectionGram_det_neg_one (a : Fin 6) :
    (gl21IntersectionGram a).det = -1 := by
  unfold gl21IntersectionGram
  rw [Matrix.det_fromBlocks_zero₂₁]
  have h1 : (!![(1 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det = 1 := by simp
  have h2 := (sl21OddGram_even_symm_unimodular a).2.2
  rw [h1, h2, one_mul]

/-- Eq. (5.136): Rank-4 `sl(2|1) ⊕ sl(2|1)` Narain-Chern-Simons block `K^{(a,b)}` (`det = 1`). -/
def narainCSRank4Gram (a b : Fin 6) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks (sl21OddGram a) 0 0 (sl21OddGram b)

theorem narainCSRank4Gram_even_symm_det_one (a b : Fin 6) :
    (narainCSRank4Gram a b)ᵀ = narainCSRank4Gram a b ∧
    (narainCSRank4Gram a b).det = 1 := by
  have ha := sl21OddGram_even_symm_unimodular a
  have hb := sl21OddGram_even_symm_unimodular b
  constructor
  · unfold narainCSRank4Gram
    rw [Matrix.fromBlocks_transpose, ha.1, hb.1, Matrix.transpose_zero]
  · unfold narainCSRank4Gram
    rw [Matrix.det_fromBlocks_zero₂₁, ha.2.2, hb.2.2]
    norm_num

/-- Unimodular `GL_n(ℤ)` congruence invariance of Chern-Simons `K`-matrix determinant. -/
theorem cs_kmatrix_unimodular_det_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (K U : Matrix n n ℤ) (hU : U.det = 1 ∨ U.det = -1) :
    (Uᵀ * K * U).det = K.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases hU with h | h <;> rw [h] <;> ring

end SaidiPaperFullFormalization

section WeylReflectionGramInvariance

/-- General Weyl reflection matrix `s_α = 1 - c • (α ⊗ (K *ᵥ α))` along a root `α`,
    with `c * (α ⬝ᵥ (K *ᵥ α)) = 2` (acting as `v ↦ v - c * ⟨α, K v⟩ α`). -/
def weylReflectionMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (K : Matrix n n R) (α : n → R) (c : R) : Matrix n n R :=
  1 - c • Matrix.vecMulVec α (K *ᵥ α)

/-- **Weyl-Reflection Gram Invariance (`s_αᵀ K s_α = K`):**
    For any symmetric Gram matrix `K` (`Kᵀ = K`) over any commutative ring `R`,
    a Weyl reflection `s_α = 1 - c • (α ⊗ (K *ᵥ α))` with `c * (α ⬝ᵥ (K *ᵥ α)) = 2`
    preserves the root-lattice bilinear form `K` identically. -/
theorem weylReflectionMatrix_preserves_gram {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (K : Matrix n n R) (α : n → R) (c : R)
    (hK : Kᵀ = K) (hcq : c * (α ⬝ᵥ (K *ᵥ α)) = 2) :
    (weylReflectionMatrix K α c)ᵀ * K * weylReflectionMatrix K α c = K := by
  unfold weylReflectionMatrix
  set u := K *ᵥ α
  have h1 : (vecMulVec α u)ᵀ = vecMulVec u α := by
    ext i j
    simp [vecMulVec, mul_comm]
  have hKu : K * vecMulVec α u = vecMulVec u u := by
    ext i j
    calc (K * vecMulVec α u) i j
        = ∑ k : n, K i k * (α k * u j) := by simp [Matrix.mul_apply, vecMulVec]
      _ = (∑ k : n, K i k * α k) * u j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (vecMulVec u u) i j := by rfl
  have huK : vecMulVec u α * K = vecMulVec u u := by
    ext i j
    calc (vecMulVec u α * K) i j
        = ∑ k : n, u i * α k * K k j := by simp [Matrix.mul_apply, vecMulVec]
      _ = u i * ∑ k : n, K j k * α k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hKj : K k j = K j k :=
            (congrArg (fun M : Matrix n n R => M k j) hK).symm
          rw [hKj]; ring
      _ = (vecMulVec u u) i j := by rfl
  have huu : vecMulVec u u * vecMulVec α u = (α ⬝ᵥ u) • vecMulVec u u := by
    ext i j
    calc (vecMulVec u u * vecMulVec α u) i j
        = ∑ k : n, u i * u k * (α k * u j) := by simp [Matrix.mul_apply, vecMulVec]
      _ = (∑ k : n, α k * u k) * (u i * u j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((α ⬝ᵥ u) • vecMulVec u u) i j := by simp [dotProduct, vecMulVec]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, h1]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hKu, huK, huu, smul_smul, smul_smul]
  have hcoeff : -c - c + c * (c * (α ⬝ᵥ u)) = 0 := by
    calc -c - c + c * (c * (α ⬝ᵥ u))
        = -c - c + c * 2 := by rw [hcq]
      _ = 0 := by ring
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc K i j - c * vecMulVec u u i j - (c * vecMulVec u u i j - c * c * (α ⬝ᵥ u) * vecMulVec u u i j)
      = K i j + (-c - c + c * (c * (α ⬝ᵥ u))) * vecMulVec u u i j := by ring
    _ = K i j := by rw [hcoeff, zero_mul, add_zero]

/-- Concrete `sl(3)` Weyl-reflection invariance (`s₁ᵀ K_{sl3} s₁ = K_{sl3}`) over `ℤ`. -/
theorem sl30_weylReflection_preserves_gram :
    (weylReflectionMatrix gramSl30 ![1, 0] 1)ᵀ * gramSl30 * weylReflectionMatrix gramSl30 ![1, 0] 1 = gramSl30 := by
  refine weylReflectionMatrix_preserves_gram gramSl30 ![1, 0] 1 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gramSl30]
  · simp [gramSl30, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete `sl(2|1)` even-root Weyl-reflection invariance (`s₁ᵀ C₁ s₁ = C₁`) over `ℤ`. -/
theorem sl21_C1_weylReflection_preserves_gram :
    (weylReflectionMatrix gramC1 ![1, 0] 1)ᵀ * gramC1 * weylReflectionMatrix gramC1 ![1, 0] 1 = gramC1 := by
  refine weylReflectionMatrix_preserves_gram gramC1 ![1, 0] 1 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gramC1]
  · simp [gramC1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end WeylReflectionGramInvariance

section GL2ZEquivalenceAndSchur

/-- Explicit `GL(2, ℤ)` odd-reflection transition `T₁₂` from Model I (`C^{(1)}`) to Model II (`U`). -/
def sl21TransitionT12 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]
/-- Explicit `GL(2, ℤ)` odd-reflection transition `T₁₃` from Model I (`C^{(1)}`) to Model III (`C^{(3)}`). -/
def sl21TransitionT13 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
/-- Explicit `GL(2, ℤ)` odd-reflection transition `T₂₃` from Model II (`U`) to Model III (`C^{(3)}`). -/
def sl21TransitionT23 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 1]
/-- Parity/sign-flip `GL(2, ℤ)` matrix `S = diag(1, -1)` mapping `U ↔ -U`. -/
def sl21SignFlipS : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- Base `GL(2, ℤ)` transformations `P_a` such that `P_aᵀ * sl21OddGram a * P_a = gramC2`
and `P_a * sl21CongruenceW 1 = sl21CongruenceW a`. -/
def sl21BaseToU : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 0; 1, -1]
  | 1 => 1
  | 2 => !![1, -1; 1, 0]
  | 3 => !![1, 0; 1, 1]
  | 4 => !![1, 0; 0, -1]
  | 5 => !![1, 1; 1, 0]

/-- Inverse base transformations `P_a⁻¹` in `GL(2, ℤ)`. -/
def sl21BaseFromU : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 0; 1, -1]
  | 1 => 1
  | 2 => !![0, 1; -1, 1]
  | 3 => !![1, 0; -1, 1]
  | 4 => !![1, 0; 0, -1]
  | 5 => !![0, 1; 1, -1]

private theorem sl21BaseToU_mul_fromU (a : Fin 6) :
    sl21BaseToU a * sl21BaseFromU a = 1 := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21BaseToU, sl21BaseFromU, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl21BaseFromU_mul_toU (a : Fin 6) :
    sl21BaseFromU a * sl21BaseToU a = 1 := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21BaseToU, sl21BaseFromU, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl21BaseToU_det (a : Fin 6) :
    (sl21BaseToU a).det = 1 ∨ (sl21BaseToU a).det = -1 := by
  fin_cases a <;> simp [sl21BaseToU, Matrix.det_fin_two]

private theorem sl21BaseFromU_det (a : Fin 6) :
    (sl21BaseFromU a).det = 1 ∨ (sl21BaseFromU a).det = -1 := by
  fin_cases a <;> simp [sl21BaseFromU, Matrix.det_fin_two]

private theorem sl21BaseToU_preserves_to_U (a : Fin 6) :
    (sl21BaseToU a)ᵀ * sl21OddGram a * sl21BaseToU a = gramC2 := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21BaseToU, sl21OddGram, gramC1, gramC2, gramC3,
        Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl21BaseFromU_preserves_from_U (b : Fin 6) :
    (sl21BaseFromU b)ᵀ * gramC2 * sl21BaseFromU b = sl21OddGram b := by
  calc
    (sl21BaseFromU b)ᵀ * gramC2 * sl21BaseFromU b
        = (sl21BaseFromU b)ᵀ * ((sl21BaseToU b)ᵀ * sl21OddGram b * sl21BaseToU b) *
            sl21BaseFromU b := by
          rw [sl21BaseToU_preserves_to_U]
    _ = ((sl21BaseToU b * sl21BaseFromU b)ᵀ * sl21OddGram b) *
          (sl21BaseToU b * sl21BaseFromU b) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = sl21OddGram b := by
          rw [sl21BaseToU_mul_fromU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem sl21BaseToU_mul_W1 (a : Fin 6) :
    sl21BaseToU a * sl21CongruenceW 1 = sl21CongruenceW a := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21BaseToU, sl21CongruenceW, Matrix.mul_apply, Fin.sum_univ_two]

/-- Universal `GL(2, ℤ)` transition matrix `T_{ab} = W_{(a)} W_{(b)}⁻¹` relating any two
of the six `sl(2|1)` / `sl(1|2)` odd-reflection Gram matrices. -/
def sl21TransitionT (a b : Fin 6) : Matrix (Fin 2) (Fin 2) ℤ :=
  sl21BaseToU a * sl21BaseFromU b

/-- **All-Pairs `GL(2, ℤ)` Equivalence:**
For all `a b : Fin 6`, `T_{ab}ᵀ * sl21OddGram a * T_{ab} = sl21OddGram b` and `det T_{ab} = ±1`. -/
theorem sl21OddGram_gl2z_equiv (a b : Fin 6) :
    ((sl21TransitionT a b)ᵀ * sl21OddGram a * sl21TransitionT a b = sl21OddGram b) ∧
    ((sl21TransitionT a b).det = 1 ∨ (sl21TransitionT a b).det = -1) := by
  constructor
  · unfold sl21TransitionT
    calc
      (sl21BaseToU a * sl21BaseFromU b)ᵀ * sl21OddGram a * (sl21BaseToU a * sl21BaseFromU b)
          = (sl21BaseFromU b)ᵀ * ((sl21BaseToU a)ᵀ * sl21OddGram a * sl21BaseToU a) *
              sl21BaseFromU b := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (sl21BaseFromU b)ᵀ * gramC2 * sl21BaseFromU b := by
            rw [sl21BaseToU_preserves_to_U]
      _ = sl21OddGram b := sl21BaseFromU_preserves_from_U b
  · unfold sl21TransitionT
    rw [Matrix.det_mul]
    rcases sl21BaseToU_det a with ha | ha <;>
      rcases sl21BaseFromU_det b with hb | hb <;>
      rw [ha, hb] <;> simp

/-- Factorizations `T_{ab} * W_{(b)} = W_{(a)}` matching `T_{ab} = W_{(a)} W_{(b)}⁻¹`. -/
theorem sl21TransitionT_mul_congruenceW (a b : Fin 6) :
    sl21TransitionT a b * sl21CongruenceW b = sl21CongruenceW a := by
  unfold sl21TransitionT
  calc
    (sl21BaseToU a * sl21BaseFromU b) * sl21CongruenceW b
        = sl21BaseToU a * (sl21BaseFromU b * (sl21BaseToU b * sl21CongruenceW 1)) := by
          rw [sl21BaseToU_mul_W1, Matrix.mul_assoc]
    _ = sl21BaseToU a * ((sl21BaseFromU b * sl21BaseToU b) * sl21CongruenceW 1) := by
          rw [Matrix.mul_assoc]
    _ = sl21CongruenceW a := by
          rw [sl21BaseFromU_mul_toU, Matrix.one_mul, sl21BaseToU_mul_W1]

theorem sl21TransitionT_self (a : Fin 6) :
    sl21TransitionT a a = 1 :=
  sl21BaseToU_mul_fromU a

theorem sl21TransitionT_comp (a b c : Fin 6) :
    sl21TransitionT a b * sl21TransitionT b c = sl21TransitionT a c := by
  unfold sl21TransitionT
  calc
    (sl21BaseToU a * sl21BaseFromU b) * (sl21BaseToU b * sl21BaseFromU c)
        = sl21BaseToU a * ((sl21BaseFromU b * sl21BaseToU b) * sl21BaseFromU c) := by
          simp only [Matrix.mul_assoc]
    _ = sl21BaseToU a * sl21BaseFromU c := by
          rw [sl21BaseFromU_mul_toU, Matrix.one_mul]

theorem sl21TransitionT_0_1 : sl21TransitionT 0 1 = sl21TransitionT12 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl21TransitionT, sl21BaseToU, sl21BaseFromU, sl21TransitionT12,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21TransitionT_0_2 : sl21TransitionT 0 2 = sl21TransitionT13 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl21TransitionT, sl21BaseToU, sl21BaseFromU, sl21TransitionT13,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21TransitionT_1_2 : sl21TransitionT 1 2 = sl21TransitionT23 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl21TransitionT, sl21BaseToU, sl21BaseFromU, sl21TransitionT23,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21TransitionT_1_4 : sl21TransitionT 1 4 = sl21SignFlipS := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl21TransitionT, sl21BaseToU, sl21BaseFromU, sl21SignFlipS,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21TransitionT12_mul_W1 :
    sl21TransitionT12 * sl21CongruenceW 1 = sl21CongruenceW 0 := by
  rw [← sl21TransitionT_0_1]
  exact sl21TransitionT_mul_congruenceW 0 1

theorem sl21TransitionT13_mul_W2 :
    sl21TransitionT13 * sl21CongruenceW 2 = sl21CongruenceW 0 := by
  rw [← sl21TransitionT_0_2]
  exact sl21TransitionT_mul_congruenceW 0 2

theorem sl21TransitionT23_mul_W2 :
    sl21TransitionT23 * sl21CongruenceW 2 = sl21CongruenceW 1 := by
  rw [← sl21TransitionT_1_2]
  exact sl21TransitionT_mul_congruenceW 1 2

theorem sl21SignFlipS_mul_W4 :
    sl21SignFlipS * sl21CongruenceW 4 = sl21CongruenceW 1 := by
  rw [← sl21TransitionT_1_4]
  exact sl21TransitionT_mul_congruenceW 1 4

/-- Alignment between `sl21OddGram` and `GLpqRootWeightLattices.sl21Cartan` / `sl12Cartan`. -/
theorem sl21OddGram_eq_cartan :
    sl21OddGram 0 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl21Cartan 0 ∧
    sl21OddGram 1 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl21Cartan 1 ∧
    sl21OddGram 2 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl21Cartan 2 ∧
    sl21OddGram 3 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl12Cartan 2 ∧
    sl21OddGram 4 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl12Cartan 1 ∧
    sl21OddGram 5 = InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl12Cartan 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21OddGram, gramC1, gramC2, gramC3,
        InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl21Cartan,
        InfoGeometry.Superalgebra.GLpqRootWeightLattices.sl12Cartan]

/-- **General Schur Complement Determinant (Eq. 3 / Eq. 299):**
For a Super-Narain block Gram matrix `superNarainBlockGram K M L` over `ℝ`, if `IsUnit K.det`
then `det (fromBlocks K M Mᵀ L) = det K * det (L - Mᵀ * K⁻¹ * M)`. -/
theorem superNarainSchurDet {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hK : IsUnit K.det) :
    (superNarainBlockGram K M L).det = K.det * (L - Mᵀ * K⁻¹ * M).det := by
  have : Invertible K := Matrix.invertibleOfIsUnitDet K hK
  unfold superNarainBlockGram
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- **Saidi Eq. (300) Schur Determinant Specialization:**
When `Mᵀ * K⁻¹ * M = ξ • L`, `det (fromBlocks K M Mᵀ L) = K.det * (1 - ξ) ^ q * L.det`. -/
theorem superNarainSchurDet_proportional {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (ξ : ℝ)
    (hK : IsUnit K.det)
    (hprop : Mᵀ * K⁻¹ * M = ξ • L) :
    (superNarainBlockGram K M L).det = K.det * (1 - ξ) ^ q * L.det := by
  rw [superNarainSchurDet K M L hK, hprop]
  have hsub : L - ξ • L = (1 - ξ) • L := by
    rw [sub_smul, one_smul]
  rw [hsub, Matrix.det_smul, Fintype.card_fin]
  ring

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem sl21Transition_mul_noncomm :
    sl21TransitionT12 * sl21TransitionT23 ≠ sl21TransitionT23 * sl21TransitionT12 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [sl21TransitionT12, sl21TransitionT23, Matrix.mul_apply, Fin.sum_univ_two] at h00

def superNarainReal2A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def superNarainReal2B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem superNarain_real2_mul_noncomm :
    superNarainReal2A * superNarainReal2B ≠ superNarainReal2B * superNarainReal2A := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [superNarainReal2A, superNarainReal2B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end GL2ZEquivalenceAndSchur

end InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge
