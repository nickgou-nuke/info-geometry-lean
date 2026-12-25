/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Superalgebra.GLpqRootWeightLattices
import InfoGeometry.Algebraic.NarainOrthogonalCore
import InfoGeometry.Algebraic.StabilizerCodeNarainLattice
import InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge
import InfoGeometry.Holography.PlabicKreinTwistedClusterMutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Narain Lattices `Λ_{r,r}` and `Λ_{p,q}` from `g_{2r}^{(n)}` and `G_{3r}^{(n)}`

Formalizes Sections 1, 5.3.3, and 6.1–6.2 of El Hassan Saidi,
*From Lie Superalgebra Root Lattices to Generalized Narain-Chern-Simons Theory* (`arXiv:2612.05626v1`):
1. General lattice Gram predicates `IsGeneralizedNarainGram` (`Kᵀ = K`, `K.det ≠ 0`) and
   `IsEvenUnimodularGram` (`Kᵀ = K`, `|det K| = 1`, `∀ i, 2 ∣ K i i`), together with
   `even_quadForm_of_evenDiag` (`∀ x, 2 ∣ x ⬝ᵥ K *ᵥ x`) and independence witnesses showing
   unimodularity does not imply evenness (`!![(1 : ℤ)]`) and evenness does not imply
   unimodularity (`gl11RootGram`, `diagTwoMinusTwo`, `gl21EvenGram`).
2. Higher-rank balanced superalgebraic Narain lattices `g_{2r}^{(n)}` (`N = 2r`):
   - `rank2rSuperGram r choices : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ`,
   - `rank2rSuperGram_isEvenUnimodular` and `rank2rSuperGram_det` (`det = (-1)^r`),
   - Explicit `r = 2` rank-4 witnesses `rank4Gram11`, `rank4Gram12`, `rank4Gram13` (`det = 1`),
   - `GL(2r, ℤ)` equivalence of every `rank2rSuperGram r choices` to the `r`-fold hyperbolic
     cell `U^{⊕ r}` (`standardHyperbolicGram r`, realizing `SplitCharge r`).
3. Higher-rank unbalanced superalgebraic Narain lattices `G_{3r}^{(n)}` (`N = 3r`):
   - `rank3rSuperGram r s : Matrix (Fin (r * 3)) (Fin (r * 3)) ℤ` indexed by
     `s : Fin r → Bool × Fin 3` (`true` = `gl(2|1)` central `+1`, `false` = `gl(1|2)` central `-1`),
   - `rank3rSuperGram_det_abs_one` (`|det K| = 1`),
   - `rank3rSuperGram_odd_witness` (`r ≥ 1 → ∃ v, ¬ (2 ∣ v ⬝ᵥ K *ᵥ v)`),
   - `rank3rSuperGram_signature_counts` (`p = 2r - n`, `q = r + n`, `ν = p - q = r - 2n`),
   - `gl21EvenGram` (central norm `2`, `det = -2`, even and non-unimodular),
   - Explicit `r = 2` rank-6 witnesses `Lambda_2_4`, `Lambda_3_3`, `Lambda_4_2`
     (documenting the Eq. 314 label swap in Saidi §6.2) and `lambda12_plus_lambda21_not_even_narain`.
-/

namespace InfoGeometry.Algebraic.GeneralizedNarainLattice

open scoped BigOperators
open Matrix
open InfoGeometry.Superalgebra.GLpqRootWeightLattices
open InfoGeometry.Algebraic.Split
open InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge

section NarainGramPredicates

/-- A generalized integral Narain Gram matrix is a symmetric non-degenerate integer matrix. -/
def IsGeneralizedNarainGram {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  Kᵀ = K ∧ K.det ≠ 0

/-- A balanced even unimodular Narain Gram matrix: symmetric, `det = ±1`, and even diagonal. -/
def IsEvenUnimodularGram {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  Kᵀ = K ∧ (K.det = 1 ∨ K.det = -1) ∧ (∀ i : Fin N, 2 ∣ K i i)

theorem isEvenUnimodularGram_isGeneralizedNarain {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℤ} (hK : IsEvenUnimodularGram K) :
    IsGeneralizedNarainGram K := by
  refine ⟨hK.1, ?_⟩
  rcases hK.2.1 with h | h <;> simp [h]

/-- General even quadratic form criterion: any symmetric integer matrix with even diagonal entries
yields an even quadratic form `2 ∣ x ⬝ᵥ (K *ᵥ x)` for all `x : Fin N → ℤ`. -/
theorem even_quadForm_of_symm_evenDiag {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (hSymm : Kᵀ = K) (hDiag : ∀ i : Fin N, 2 ∣ K i i) (x : Fin N → ℤ) :
    (2 : ℤ) ∣ dotProduct x (K *ᵥ x) := by
  have hExpand :
      dotProduct x (K *ᵥ x) =
        ∑ i : Fin N, ∑ j : Fin N, x i * K i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hTri : ∀ i j : Fin N,
      x i * K i j * x j =
        (if i = j then x i * K i i * x i else 0) +
        (if i < j then x i * K i j * x j else 0) +
        (if j < i then x i * K i j * x j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hlt)
      simp [hne, hlt, hnot]
    · simp
    · have hne : i ≠ j := ne_of_gt hgt
      have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hgt)
      simp [hne, hgt, hnot]
  have hSplit :
      (∑ i : Fin N, ∑ j : Fin N, x i * K i j * x j) =
        (∑ i : Fin N, x i * K i i * x i) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then x i * K i j * x j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then x i * K i j * x j else 0) := by
    calc (∑ i : Fin N, ∑ j : Fin N, x i * K i j * x j)
        = ∑ i : Fin N, ∑ j : Fin N,
            ((if i = j then x i * K i i * x i else 0) +
             (if i < j then x i * K i j * x j else 0) +
             (if j < i then x i * K i j * x j else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTri i j
      _ = (∑ i : Fin N, ∑ j : Fin N, if i = j then x i * K i i * x i else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then x i * K i j * x j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if j < i then x i * K i j * x j else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ i : Fin N, x i * K i i * x i) +
          (∑ i : Fin N, ∑ j : Fin N, if i < j then x i * K i j * x j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if j < i then x i * K i j * x j else 0) := by
          congr 2
          refine Finset.sum_congr rfl fun i _ => by simp
  have hSwap :
      (∑ i : Fin N, ∑ j : Fin N, if j < i then x i * K i j * x j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then x i * K i j * x j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j < i
    · have hKij : K i j = K j i :=
        congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M i j) hSymm.symm
      simp only [h, ↓reduceIte]
      rw [hKij]
      ring
    · simp [h]
  rw [hExpand, hSplit, hSwap, add_assoc, ← two_mul]
  refine dvd_add ?_ (dvd_mul_right 2 _)
  refine Finset.dvd_sum fun i _ => ?_
  rcases hDiag i with ⟨k, hk⟩
  refine ⟨x i * k * x i, ?_⟩
  rw [hk]
  ring

/-- Every even unimodular Gram matrix induces an even integral quadratic form `2 ∣ x ⬝ᵥ K *ᵥ x`. -/
theorem even_quadForm_of_evenDiag {N : ℕ} {K : Matrix (Fin N) (Fin N) ℤ}
    (hK : IsEvenUnimodularGram K) :
    ∀ x : Fin N → ℤ, (2 : ℤ) ∣ dotProduct x (K *ᵥ x) :=
  even_quadForm_of_symm_evenDiag K hK.1 hK.2.2

/-- Independence of unimodularity and evenness (§1): `K = !![(1 : ℤ)]` is unimodular (`det = 1`)
and symmetric, yet not even (`¬ 2 ∣ 1`). -/
theorem unimodular_not_implies_even :
    let K : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    IsGeneralizedNarainGram K ∧ K.det = 1 ∧ ¬ IsEvenUnimodularGram K := by
  intro K
  refine ⟨⟨by ext i j; fin_cases i; fin_cases j; simp [K], by simp [K]⟩, by simp [K], ?_⟩
  intro hEven
  have h0 := hEven.2.2 0
  norm_num [K] at h0

/-- Independence of evenness and unimodularity (§1 & §3.1): `gl11RootGram = !![0, 2; 2, 0]`
and `diagTwoMinusTwo = !![2, 0; 0, -2]` are symmetric with even quadratic forms, yet `det = -4`. -/
theorem even_not_implies_unimodular :
    (gl11RootGramᵀ = gl11RootGram ∧ (∀ i : Fin 2, 2 ∣ gl11RootGram i i) ∧ gl11RootGram.det = -4 ∧
      ¬ IsEvenUnimodularGram gl11RootGram) ∧
    (diagTwoMinusTwoᵀ = diagTwoMinusTwo ∧ (∀ i : Fin 2, 2 ∣ diagTwoMinusTwo i i) ∧
      diagTwoMinusTwo.det = -4 ∧ ¬ IsEvenUnimodularGram diagTwoMinusTwo) := by
  refine ⟨⟨?_, ?_, gl11RootGram_det, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gl11RootGram]
  · intro i; fin_cases i <;> simp [gl11RootGram]
  · intro hU
    rcases hU.2.1 with h | h <;> rw [gl11RootGram_det] at h <;> norm_num at h
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagTwoMinusTwo]
  · intro i; fin_cases i <;> simp [diagTwoMinusTwo]
  · simp [diagTwoMinusTwo, Matrix.det_fin_two]
  · intro hU
    rcases hU.2.1 with h | h
    · have hd : diagTwoMinusTwo.det = -4 := by simp [diagTwoMinusTwo, Matrix.det_fin_two]
      rw [hd] at h; norm_num at h
    · have hd : diagTwoMinusTwo.det = -4 := by simp [diagTwoMinusTwo, Matrix.det_fin_two]
      rw [hd] at h; norm_num at h

end NarainGramPredicates

section BlockIndexEquiv

/-- Canonical equivalence `Fin d × Fin r ≃ Fin (r * d)` placing each `d × d` block `k : Fin r`
at contiguous indices `k * d, ..., k * d + (d - 1)`. -/
def blockFinEquiv (r d : ℕ) : Fin d × Fin r ≃ Fin (r * d) :=
  (Equiv.prodComm (Fin d) (Fin r)).trans finProdFinEquiv

/-- Build a `Matrix (Fin (r * d)) (Fin (r * d)) R` by assembling `r` diagonal `d × d` blocks. -/
def assembleBlockDiag {r d : ℕ} {R : Type*} [Zero R]
    (blocks : Fin r → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (r * d)) (Fin (r * d)) R :=
  Matrix.reindex (blockFinEquiv r d) (blockFinEquiv r d) (Matrix.blockDiagonal blocks)

theorem assembleBlockDiag_transpose {r d : ℕ} {R : Type*} [Zero R]
    (blocks : Fin r → Matrix (Fin d) (Fin d) R) :
    (assembleBlockDiag blocks)ᵀ = assembleBlockDiag (fun k => (blocks k)ᵀ) := by
  ext i j
  unfold assembleBlockDiag
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hpi : (blockFinEquiv r d).symm i with ⟨a, k⟩
  rcases hpj : (blockFinEquiv r d).symm j with ⟨b, k'⟩
  by_cases h : k = k'
  · subst h
    simp [Matrix.blockDiagonal_apply_eq]
  · have h' : k' ≠ k := Ne.symm h
    simp [Matrix.blockDiagonal_apply_ne _ _ _ h, Matrix.blockDiagonal_apply_ne _ _ _ h']

theorem assembleBlockDiag_mul {r d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Fin r → Matrix (Fin d) (Fin d) R) :
    assembleBlockDiag A * assembleBlockDiag B = assembleBlockDiag (fun k => A k * B k) := by
  unfold assembleBlockDiag
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (blockFinEquiv r d).symm]
  rw [Matrix.blockDiagonal_mul]

theorem assembleBlockDiag_det {r d : ℕ} {R : Type*} [CommRing R]
    (blocks : Fin r → Matrix (Fin d) (Fin d) R) :
    (assembleBlockDiag blocks).det = ∏ k : Fin r, (blocks k).det := by
  unfold assembleBlockDiag
  rw [Matrix.det_reindex_self, Matrix.det_blockDiagonal]

theorem assembleBlockDiag_diag_apply {r d : ℕ} {R : Type*} [Zero R]
    (blocks : Fin r → Matrix (Fin d) (Fin d) R) (i : Fin (r * d)) :
    let p := (blockFinEquiv r d).symm i
    assembleBlockDiag blocks i i = blocks p.2 p.1 p.1 := by
  intro p
  unfold assembleBlockDiag
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Matrix.blockDiagonal_apply_eq blocks p.1 p.1 p.2

theorem assembleBlockDiag_one {r d : ℕ} {R : Type*} [Zero R] [One R] :
    assembleBlockDiag (fun _ : Fin r => (1 : Matrix (Fin d) (Fin d) R)) = 1 := by
  ext i j
  unfold assembleBlockDiag
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal_apply_eq]
    simp
  · simp only [hij, ↓reduceIte]
    rcases hpi : (blockFinEquiv r d).symm i with ⟨a, k⟩
    rcases hpj : (blockFinEquiv r d).symm j with ⟨b, k'⟩
    by_cases hk : k = k'
    · subst hk
      rw [Matrix.blockDiagonal_apply_eq]
      have h1 : a ≠ b := by
        intro heq
        subst heq
        apply hij
        apply (blockFinEquiv r d).symm.injective
        rw [hpi, hpj]
      simp [Matrix.one_apply_ne h1]
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ hk]

end BlockIndexEquiv

section BalancedRank2rSuperNarain

/-- Higher-rank balanced Narain Gram matrix for `g_{2r}^{(n)} = sl(2|1)^{⊕(r-n)} ⊕ sl(1|2)^{⊕ n}`
(§5.3.3, Eq. 272–290), assembling `r` choices from the 6 odd-reflection `sl(2|1)/sl(1|2)`
chambers (`sl21OddGram`). -/
def rank2rSuperGram (r : ℕ) (choices : Fin r → Fin 6) :
    Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ :=
  assembleBlockDiag (fun k => sl21OddGram (choices k))

theorem rank2rSuperGram_symm (r : ℕ) (choices : Fin r → Fin 6) :
    (rank2rSuperGram r choices)ᵀ = rank2rSuperGram r choices := by
  unfold rank2rSuperGram
  rw [assembleBlockDiag_transpose]
  congr 1
  ext k i j
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j)
    (sl21OddGram_even_symm_unimodular (choices k)).1

theorem rank2rSuperGram_evenDiag (r : ℕ) (choices : Fin r → Fin 6) (i : Fin (r * 2)) :
    (2 : ℤ) ∣ rank2rSuperGram r choices i i := by
  unfold rank2rSuperGram
  rw [assembleBlockDiag_diag_apply]
  rcases hpi : (blockFinEquiv r 2).symm i with ⟨a, k⟩
  have h2 := (sl21OddGram_even_symm_unimodular (choices k)).2.1
  dsimp only
  fin_cases a
  · exact h2.1
  · exact h2.2

theorem rank2rSuperGram_det (r : ℕ) (choices : Fin r → Fin 6) :
    (rank2rSuperGram r choices).det = (-1 : ℤ) ^ r := by
  unfold rank2rSuperGram
  rw [assembleBlockDiag_det]
  have hBlock : ∀ k : Fin r, (sl21OddGram (choices k)).det = (-1 : ℤ) :=
    fun k => (sl21OddGram_even_symm_unimodular (choices k)).2.2
  simp_rw [hBlock, Finset.prod_const, Finset.card_fin]

theorem rank2rSuperGram_isEvenUnimodular (r : ℕ) (choices : Fin r → Fin 6) :
    IsEvenUnimodularGram (rank2rSuperGram r choices) := by
  refine ⟨rank2rSuperGram_symm r choices, ?_, rank2rSuperGram_evenDiag r choices⟩
  rw [rank2rSuperGram_det]
  rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    rw [hm, ← two_mul, pow_mul]
    norm_num
  · right
    rw [hm, pow_succ, pow_mul]
    norm_num

theorem rank2rSuperGram_quadForm_even (r : ℕ) (choices : Fin r → Fin 6)
    (x : Fin (r * 2) → ℤ) :
    (2 : ℤ) ∣ dotProduct x (rank2rSuperGram r choices *ᵥ x) :=
  even_quadForm_of_evenDiag (rank2rSuperGram_isEvenUnimodular r choices) x

/-- Standard `r`-fold hyperbolic cell `U^{⊕ r}` (`sl21OddGram 1 = !![0, 1; 1, 0]`). -/
def standardHyperbolicGram (r : ℕ) : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ :=
  rank2rSuperGram r (fun _ => 1)

/-- Block-diagonal `GL(2r, ℤ)` transition matrix mapping `rank2rSuperGram r choices` to the
standard `r`-fold hyperbolic cell `standardHyperbolicGram r`. -/
def rank2rTransitionToU (r : ℕ) (choices : Fin r → Fin 6) :
    Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ :=
  assembleBlockDiag (fun k => sl21TransitionT (choices k) 1)

/-- **Universal `GL(2r, ℤ)` Equivalence to `U^{⊕ r}`:**
Every rank-`2r` superalgebraic Narain Gram matrix `rank2rSuperGram r choices` is `GL(2r, ℤ)`-congruent
to the standard `r`-fold hyperbolic cell `standardHyperbolicGram r`. -/
theorem rank2rSuperGram_gl_equiv_standardU (r : ℕ) (choices : Fin r → Fin 6) :
    ((rank2rTransitionToU r choices)ᵀ * rank2rSuperGram r choices *
        rank2rTransitionToU r choices = standardHyperbolicGram r) ∧
    ((rank2rTransitionToU r choices).det = 1 ∨ (rank2rTransitionToU r choices).det = -1) := by
  constructor
  · unfold rank2rTransitionToU rank2rSuperGram standardHyperbolicGram
    rw [assembleBlockDiag_transpose, assembleBlockDiag_mul, assembleBlockDiag_mul]
    congr 1
    ext k i j
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j)
      (sl21OddGram_gl2z_equiv (choices k) 1).1
  · unfold rank2rTransitionToU
    rw [assembleBlockDiag_det]
    have hprod :
        ∀ s : Finset (Fin r),
          (∏ k ∈ s, (sl21TransitionT (choices k) 1).det) = 1 ∨
          (∏ k ∈ s, (sl21TransitionT (choices k) 1).det) = -1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          rcases (sl21OddGram_gl2z_equiv (choices a) 1).2 with ha1 | ha1 <;>
            rcases ih with hs | hs <;>
            rw [ha1, hs] <;> simp
    exact hprod Finset.univ

/-- Coordinate encoding of `SplitCharge r` into `Fin (r * 2) → ℤ`, placing `(q.1 k, q.2 k)`
in block `k`. -/
def splitChargeToVec (r : ℕ) (q : SplitCharge r) : Fin (r * 2) → ℤ :=
  fun idx =>
    let p := (blockFinEquiv r 2).symm idx
    if p.1 = 0 then q.1 p.2 else q.2 p.2

/-- The `SplitCharge r` hyperbolic pairing equals the quadratic pairing of `standardHyperbolicGram r`. -/
theorem splitCharge_hyperbolicPair_eq_standardU (r : ℕ) (q q' : SplitCharge r) :
    SplitCharge.hyperbolicPair q q' =
      dotProduct (splitChargeToVec r q) (standardHyperbolicGram r *ᵥ splitChargeToVec r q') := by
  have hQuad :
      dotProduct (splitChargeToVec r q) (standardHyperbolicGram r *ᵥ splitChargeToVec r q') =
        ∑ k : Fin r,
          (q.1 k * q'.2 k + q.2 k * q'.1 k) := by
    simp only [dotProduct, Matrix.mulVec, standardHyperbolicGram, rank2rSuperGram]
    rw [← (blockFinEquiv r 2).sum_comp]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_two]
    have hSum : ∀ a : Fin 2,
        (∑ j : Fin (r * 2),
          assembleBlockDiag (fun _ => sl21OddGram 1) (blockFinEquiv r 2 (a, k)) j *
            splitChargeToVec r q' j) =
        ∑ b : Fin 2,
          (sl21OddGram 1) a b * splitChargeToVec r q' (blockFinEquiv r 2 (b, k)) := by
      intro a
      rw [← (blockFinEquiv r 2).sum_comp]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun b _ => ?_
        unfold assembleBlockDiag
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_eq]
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun b _ => ?_
        unfold assembleBlockDiag
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_ne _ _ _ hk'.symm, zero_mul]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hSum 0, hSum 1, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [splitChargeToVec, sl21OddGram, gramC2]
  rw [hQuad]
  rfl

/-- Explicit `r = 2` rank-4 Narain Gram witnesses `K^{(1,1)}`, `K^{(1,2)}`, `K^{(1,3)}`
(Eq. 280–289 in Saidi §5.3.3). -/
def rank4Gram11 : Matrix (Fin 4) (Fin 4) ℤ := rank2rSuperGram 2 ![0, 0]
def rank4Gram12 : Matrix (Fin 4) (Fin 4) ℤ := rank2rSuperGram 2 ![0, 1]
def rank4Gram13 : Matrix (Fin 4) (Fin 4) ℤ := rank2rSuperGram 2 ![0, 2]

theorem rank4Gram_witnesses_evenUnimodular_det_one :
    (IsEvenUnimodularGram rank4Gram11 ∧ rank4Gram11.det = 1) ∧
    (IsEvenUnimodularGram rank4Gram12 ∧ rank4Gram12.det = 1) ∧
    (IsEvenUnimodularGram rank4Gram13 ∧ rank4Gram13.det = 1) := by
  refine ⟨⟨rank2rSuperGram_isEvenUnimodular 2 ![0, 0], ?_⟩,
    ⟨rank2rSuperGram_isEvenUnimodular 2 ![0, 1], ?_⟩,
    ⟨rank2rSuperGram_isEvenUnimodular 2 ![0, 2], ?_⟩⟩
  · simpa [rank4Gram11] using rank2rSuperGram_det 2 ![0, 0]
  · simpa [rank4Gram12] using rank2rSuperGram_det 2 ![0, 1]
  · simpa [rank4Gram13] using rank2rSuperGram_det 2 ![0, 2]

/-- Alignment of `rank4Gram11`, `rank4Gram12`, `rank4Gram13` with `narainCSRank4Gram` from
`SaidiSuperNarainOddReflectionBridge` under `Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def fin2SumFin2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨2 + i.val, by omega⟩
  invFun k :=
    if h : k.val < 2 then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - 2, by omega⟩
  left_inv x := by
    rcases x with i | i <;> fin_cases i <;> simp
  right_inv k := by
    fin_cases k <;> simp

theorem rank4Gram_eq_reindex_narainCSRank4Gram (a b : Fin 6) :
    rank2rSuperGram 2 ![a, b] =
      Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (narainCSRank4Gram a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rank2rSuperGram, assembleBlockDiag, blockFinEquiv, Matrix.reindex_apply,
      Matrix.blockDiagonal, narainCSRank4Gram, fin2SumFin2EquivFin4, finProdFinEquiv,
      Fin.divNat, Fin.modNat]

end BalancedRank2rSuperNarain

section UnbalancedRank3rSuperNarain

/-- `gl(2|1)` even non-unimodular rank-3 Gram matrix with central norm `2` (Eq. 299–303):
`diag(2) ⊕ C^{(a)}`, which is symmetric and even-diagonal with `det = -2`. -/
def gl21EvenGram (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  match a with
  | 0 => !![2, 0, 0; 0, 2, -1; 0, -1, 0]
  | 1 => !![2, 0, 0; 0, 0, 1; 0, 1, 0]
  | 2 => !![2, 0, 0; 0, 0, -1; 0, -1, 2]

theorem gl21EvenGram_props (a : Fin 3) :
    (gl21EvenGram a)ᵀ = gl21EvenGram a ∧
    (∀ i : Fin 3, (2 : ℤ) ∣ gl21EvenGram a i i) ∧
    (gl21EvenGram a).det = -2 ∧
    ¬ IsEvenUnimodularGram (gl21EvenGram a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases a <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [gl21EvenGram]
  · fin_cases a <;> intro i <;> fin_cases i <;> simp [gl21EvenGram]
  · fin_cases a <;> simp [gl21EvenGram, Matrix.det_fin_three]
  · intro hU
    have hdet : (gl21EvenGram a).det = -2 := by
      fin_cases a <;> simp [gl21EvenGram, Matrix.det_fin_three]
    rcases hU.2.1 with h | h <;> rw [hdet] at h <;> norm_num at h

/-- Rank-3 building block for `G_{3r}^{(n)}`:
`true` selects `gl(2|1)` (`gl21Gram`, central norm `+1`, signature `(2, 1)`, `det = -1`),
`false` selects `gl(1|2)` (`gl12GramNegCentral`, central norm `-1`, signature `(1, 2)`, `det = +1`). -/
def rank3BlockGram (tag : Bool × Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  if tag.1 then gl21Gram tag.2 else gl12GramNegCentral tag.2

theorem rank3BlockGram_symm (tag : Bool × Fin 3) :
    (rank3BlockGram tag)ᵀ = rank3BlockGram tag := by
  rcases tag with ⟨b, a⟩
  cases b <;> fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rank3BlockGram, gl21Gram, gl12GramNegCentral]

theorem rank3BlockGram_det (tag : Bool × Fin 3) :
    (rank3BlockGram tag).det = if tag.1 then (-1 : ℤ) else 1 := by
  rcases tag with ⟨b, a⟩
  cases b
  · simpa [rank3BlockGram] using gl12GramNegCentral_det a
  · simpa [rank3BlockGram] using gl21Gram_det a

/-- Higher-rank unbalanced superalgebraic Gram matrix for `G_{3r}^{(n)} = GL(2|1)^{r-n} × GL(1|2)^n`
(`N = 3r`, §6.2 Eqs. 311–318). -/
def rank3rSuperGram (r : ℕ) (s : Fin r → Bool × Fin 3) :
    Matrix (Fin (r * 3)) (Fin (r * 3)) ℤ :=
  assembleBlockDiag (fun k => rank3BlockGram (s k))

theorem rank3rSuperGram_symm (r : ℕ) (s : Fin r → Bool × Fin 3) :
    (rank3rSuperGram r s)ᵀ = rank3rSuperGram r s := by
  unfold rank3rSuperGram
  rw [assembleBlockDiag_transpose]
  congr 1
  ext k i j
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j)
    (rank3BlockGram_symm (s k))

theorem rank3rSuperGram_det (r : ℕ) (s : Fin r → Bool × Fin 3) :
    (rank3rSuperGram r s).det =
      (-1 : ℤ) ^ (Finset.univ.filter (fun k : Fin r => (s k).1 = true)).card := by
  unfold rank3rSuperGram
  rw [assembleBlockDiag_det]
  have hBlock : ∀ k : Fin r,
      (rank3BlockGram (s k)).det = if (s k).1 = true then (-1 : ℤ) else 1 := by
    intro k
    simpa using rank3BlockGram_det (s k)
  simp_rw [hBlock]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem rank3rSuperGram_det_abs_one (r : ℕ) (s : Fin r → Bool × Fin 3) :
    ((rank3rSuperGram r s).det = 1 ∨ (rank3rSuperGram r s).det = -1) ∧
    Int.natAbs (rank3rSuperGram r s).det = 1 := by
  rw [rank3rSuperGram_det]
  set m := (Finset.univ.filter (fun k : Fin r => (s k).1 = true)).card
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h1 : (-1 : ℤ) ^ m = 1 := by
      rw [ht, ← two_mul, pow_mul]; norm_num
    rw [h1]
    exact ⟨Or.inl rfl, rfl⟩
  · have hm1 : (-1 : ℤ) ^ m = -1 := by
      rw [ht, pow_succ, pow_mul]; norm_num
    rw [hm1]
    exact ⟨Or.inr rfl, rfl⟩

/-- Every unbalanced `G_{3r}^{(n)}` lattice (`r ≥ 1`) is **odd unimodular**: the central basis
vector `e_0` has squared norm `±1`, violating evenness. -/
theorem rank3rSuperGram_odd_witness {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool × Fin 3) :
    ∃ v : Fin (r * 3) → ℤ, ¬ ((2 : ℤ) ∣ dotProduct v (rank3rSuperGram r s *ᵥ v)) := by
  let idx0 : Fin (r * 3) := blockFinEquiv r 3 (0, ⟨0, hr⟩)
  let v : Fin (r * 3) → ℤ := fun i => if i = idx0 then 1 else 0
  refine ⟨v, ?_⟩
  have hQuad : dotProduct v (rank3rSuperGram r s *ᵥ v) = rank3rSuperGram r s idx0 idx0 := by
    simp only [dotProduct, Matrix.mulVec, v]
    rw [Finset.sum_eq_single idx0]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single idx0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ idx0)).elim
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ idx0)).elim
  have hDiag : rank3rSuperGram r s idx0 idx0 = if (s ⟨0, hr⟩).1 then 1 else -1 := by
    unfold rank3rSuperGram
    change assembleBlockDiag (fun k => rank3BlockGram (s k))
      (blockFinEquiv r 3 (0, ⟨0, hr⟩)) (blockFinEquiv r 3 (0, ⟨0, hr⟩)) = _
    rw [assembleBlockDiag_diag_apply]
    simp only [Equiv.symm_apply_apply]
    rcases hs : s ⟨0, hr⟩ with ⟨b, a⟩
    cases b <;> fin_cases a <;> simp [rank3BlockGram, gl21Gram, gl12GramNegCentral]
  rw [hQuad, hDiag]
  cases (s ⟨0, hr⟩).1 <;> norm_num

/-- Count `n` of `gl(1|2)` blocks in `s : Fin r → Bool × Fin 3`. -/
def rank3rNegBlockCount (r : ℕ) (s : Fin r → Bool × Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin r => (s k).1 = false)).card

/-- Positive inertia count `p = 2r - n` for `G_{3r}^{(n)}`. -/
def rank3rPosCount (r : ℕ) (s : Fin r → Bool × Fin 3) : ℕ :=
  2 * r - rank3rNegBlockCount r s

/-- Negative inertia count `q = r + n` for `G_{3r}^{(n)}`. -/
def rank3rNegCount (r : ℕ) (s : Fin r → Bool × Fin 3) : ℕ :=
  r + rank3rNegBlockCount r s

/-- Signature imbalance `ν = p - q = r - 2n` for `G_{3r}^{(n)}`. -/
def rank3rSignatureImbalance (r : ℕ) (s : Fin r → Bool × Fin 3) : ℤ :=
  (rank3rPosCount r s : ℤ) - (rank3rNegCount r s : ℤ)

theorem rank3rNegBlockCount_le (r : ℕ) (s : Fin r → Bool × Fin 3) :
    rank3rNegBlockCount r s ≤ r := by
  unfold rank3rNegBlockCount
  calc (Finset.univ.filter (fun k : Fin r => (s k).1 = false)).card
      ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
    _ = r := Fintype.card_fin r

/-- **Signature Counts & Chiral Imbalance for `G_{3r}^{(n)}` (`p = 2r - n`, `q = r + n`,
`ν = p - q = r - 2n`):** -/
theorem rank3rSuperGram_signature_counts (r : ℕ) (s : Fin r → Bool × Fin 3) :
    let n := rank3rNegBlockCount r s
    let p := rank3rPosCount r s
    let q := rank3rNegCount r s
    p + q = r * 3 ∧
    p = 2 * r - n ∧
    q = r + n ∧
    rank3rSignatureImbalance r s = (r : ℤ) - 2 * (n : ℤ) := by
  intro n p q
  have hn : n ≤ r := rank3rNegBlockCount_le r s
  refine ⟨?_, rfl, rfl, ?_⟩
  · dsimp [p, q, rank3rPosCount, rank3rNegCount]
    omega
  · unfold rank3rSignatureImbalance rank3rPosCount rank3rNegCount
    dsimp only [n]
    have h2 : rank3rNegBlockCount r s ≤ 2 * r := by omega
    zify [h2]
    ring

/-- Explicit `r = 2` rank-6 witness `Λ_{4,2} = Λ_{2,1} ⊕ Λ_{2,1}` from `G_6^{(0)} = GL(2|1)^2`
(true signature `(4, 2)`, `ν = +2`, `det = +1`, odd unimodular; corrects the `Λ_{2,4}` vs `Λ_{4,2}`
index swap in Saidi §6.2 Eq. 314). -/
def Lambda_4_2 : Matrix (Fin 6) (Fin 6) ℤ :=
  rank3rSuperGram 2 (fun _ => (true, 0))

/-- Explicit `r = 2` rank-6 witness `Λ_{3,3} = Λ_{2,1} ⊕ Λ_{1,2}` from `G_6^{(1)} = GL(2|1) × GL(1|2)`
(signature `(3, 3)`, `ν = 0`, `det = -1`, odd unimodular — contrasting with even `Λ_{1,1}^{⊕ 3}`). -/
def Lambda_3_3 : Matrix (Fin 6) (Fin 6) ℤ :=
  rank3rSuperGram 2 ![ (true, 0), (false, 0) ]

/-- Explicit `r = 2` rank-6 witness `Λ_{2,4} = Λ_{1,2} ⊕ Λ_{1,2}` from `G_6^{(2)} = GL(1|2)^2`
(true signature `(2, 4)`, `ν = -2`, `det = +1`, odd unimodular; corrects the `Λ_{2,4}` vs `Λ_{4,2}`
index swap in Saidi §6.2 Eq. 314). -/
def Lambda_2_4 : Matrix (Fin 6) (Fin 6) ℤ :=
  rank3rSuperGram 2 (fun _ => (false, 0))

theorem rank6_examples_signatures_and_dets :
    (rank3rPosCount 2 (fun _ => (true, 0)) = 4 ∧
      rank3rNegCount 2 (fun _ => (true, 0)) = 2 ∧
      rank3rSignatureImbalance 2 (fun _ => (true, 0)) = 2 ∧
      Lambda_4_2.det = 1) ∧
    (rank3rPosCount 2 ![ (true, 0), (false, 0) ] = 3 ∧
      rank3rNegCount 2 ![ (true, 0), (false, 0) ] = 3 ∧
      rank3rSignatureImbalance 2 ![ (true, 0), (false, 0) ] = 0 ∧
      Lambda_3_3.det = -1) ∧
    (rank3rPosCount 2 (fun _ => (false, 0)) = 2 ∧
      rank3rNegCount 2 (fun _ => (false, 0)) = 4 ∧
      rank3rSignatureImbalance 2 (fun _ => (false, 0)) = -2 ∧
      Lambda_2_4.det = 1) := by
  have h42 : rank3rNegBlockCount 2 (fun _ => (true, 0)) = 0 := by decide
  have h33 : rank3rNegBlockCount 2 ![ (true, 0), (false, 0) ] = 1 := by decide
  have h24 : rank3rNegBlockCount 2 (fun _ => (false, 0)) = 2 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [rank3rPosCount, h42]
  · simp [rank3rNegCount, h42]
  · simp [rank3rSignatureImbalance, rank3rPosCount, rank3rNegCount, h42]
  · unfold Lambda_4_2
    rw [rank3rSuperGram_det]
    have hc : (Finset.univ.filter (fun k : Fin 2 => (true : Bool) = true)).card = 2 := by decide
    rw [hc]; norm_num
  · simp [rank3rPosCount, h33]
  · simp [rank3rNegCount, h33]
  · simp [rank3rSignatureImbalance, rank3rPosCount, rank3rNegCount, h33]
  · unfold Lambda_3_3
    rw [rank3rSuperGram_det]
    have hc : (Finset.univ.filter (fun k : Fin 2 =>
        ((![(true, (0 : Fin 3)), (false, 0)] : Fin 2 → Bool × Fin 3) k).1 = true)).card = 1 := by
      decide
    rw [hc]; norm_num
  · simp [rank3rPosCount, h24]
  · simp [rank3rNegCount, h24]
  · simp [rank3rSignatureImbalance, rank3rPosCount, rank3rNegCount, h24]
  · unfold Lambda_2_4
    rw [rank3rSuperGram_det]
    have hc : (Finset.univ.filter (fun k : Fin 2 => (false : Bool) = true)).card = 0 := by decide
    rw [hc]; norm_num

/-- `Λ_{3,3} = Λ_{2,1} ⊕ Λ_{1,2}` has balanced signature `(3, 3)` (`ν = 0`) and `det = -1`,
yet is **not** an even Narain lattice (unlike `Λ_{1,1}^{⊕ 3} = rank2rSuperGram 3 ...`). -/
theorem lambda12_plus_lambda21_not_even_narain :
    ¬ IsEvenUnimodularGram Lambda_3_3 ∧
    ∃ v : Fin 6 → ℤ, ¬ ((2 : ℤ) ∣ dotProduct v (Lambda_3_3 *ᵥ v)) := by
  refine ⟨?_, ?_⟩
  · intro hEven
    obtain ⟨v, hv⟩ := rank3rSuperGram_odd_witness (by norm_num : 1 ≤ 2) ![ (true, 0), (false, 0) ]
    exact hv (even_quadForm_of_evenDiag hEven v)
  · exact rank3rSuperGram_odd_witness (by norm_num : 1 ≤ 2) ![ (true, 0), (false, 0) ]

end UnbalancedRank3rSuperNarain

section T16MatrixWitnesses

/-- T16 non-commutativity witness for `Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ` whenever `1 ≤ r`. -/
theorem matrix2rZ_mul_noncomm {r : ℕ} (hr : 1 ≤ r) :
    ∃ A B : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ, A * B ≠ B * A := by
  let u : Fin (r * 2) := ⟨0, Nat.mul_pos hr (by decide)⟩
  let v : Fin (r * 2) := ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_right 2 hr)⟩
  have huv : u ≠ v := by
    intro h
    have hv := congrArg Fin.val h
    simp [u, v] at hv
  let A : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ := Matrix.single u v 1
  let B : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ := Matrix.single v u 1
  refine ⟨A, B, ?_⟩
  intro hcomm
  have h00 := congrArg (fun M : Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ => M u u) hcomm
  have hAB : (A * B) u u = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · simp [A, B]
    · intro w _ hw
      simp [A, hw.symm]
    · intro hvMem
      exact (hvMem (Finset.mem_univ v)).elim
  have hBA : (B * A) u u = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [B, mul_eq_zero]
    left
    rw [Matrix.single_apply]
    split_ifs with hsingle
    · exfalso; exact huv hsingle.1.symm
    · rfl
  rw [hAB, hBA] at h00
  exact one_ne_zero h00

end T16MatrixWitnesses

end InfoGeometry.Algebraic.GeneralizedNarainLattice
