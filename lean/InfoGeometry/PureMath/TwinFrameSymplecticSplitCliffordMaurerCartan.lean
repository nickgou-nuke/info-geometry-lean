/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.Order12OperatorCalculusAbstract
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twin-Frame Symplectic Pairing, Split-Clifford CAR, and Maurer-Cartan Projections

Pure-mathematics formalization of Milestone 4:
1. **Twin-Frame Block Algebra & `K`-Twisted Symplectic Pairing:**
   Off-diagonal block operators `twinBlockOp e = fromBlocks 0 e eᴴ 0`, vanishing of the
   untwisted commutator trace, reduction of `kTwistedSymplectic` to `Tr(e₁ e₂ᴴ - e₂ e₁ᴴ)`,
   skew-symmetry, `n = 2` non-degeneracy witness, and vanishing over `ℝ` with transpose.
2. **Interleaved Split-Clifford CAR, Deformed-CAR Counterexamples, & `ad_N` vs Parity:**
   Abstract split-Clifford algebra (`e_{2r}^2 = 1`, `e_{2r+1}^2 = -1`) over `[Ring A]`,
   ladder operators `ladderMinus`/`ladderPlus`, exact CAR anticommutators and zero remainder,
   explicit `3 × 3` and `2 × 2` deformed-CAR counterexamples (`q = 0`, `q = 3`, `su(3)`),
   sheet grading `[numberSum, ladderPlus] = ladderPlus`, `[numberSum, ladderMinus] = -ladderMinus`
   vs parity involution `parityProd` negating both sheets, plus concrete `m = 1` (`2 × 2`) and
   `m = 2` (`4 × 4`) realizations.
3. **Maurer-Cartan Block & Cartan Projections (`P_± = (1 ± K) / 2`):**
   Reconciliation of `mcLeft_maurerCartan_eq` with `dΩ + (1/2)[Ω, Ω]_graded = 0`,
   projections `sheetProjPlus`, `sheetProjMinus`, `cartanEven`, `cartanOdd`, and all coupled
   block Maurer-Cartan equations (`++`, `--`, `+-`, `-+`, `even`, `odd`).
4. **T16 Witnesses & Epistemic Boundary:**
   Explicit non-commutativity witnesses on every matrix carrier used in operator products
   (`2 × 2` `ℝ`, `2 × 2` `ℂ`, `3 × 3` `ℝ`, `4 × 4` `ℝ`, `Fin 2 ⊕ Fin 2` `ℂ`).
   All theorems above are kernel-checked in Lean 4 with standard axioms only; symbolic `8 × 8`
   determinant and continuous-path calculations live in
   `scripts/cas/parakahler_odds_berezinian_twinframe_audit.json`; infinite-dimensional QFT and
   physical spacetime interpretations are out of scope.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan

open Matrix
open scoped BigOperators
open InfoGeometry.PureMath.Order12OperatorCalculusAbstract
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

section TwinFrameSymplectic

/-- Block grading involution `K = diag(1, -1)` on `Fin n ⊕ Fin n`. -/
def blockGradingK (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Off-diagonal twin-frame block operator `fromBlocks 0 e eᴴ 0`. -/
def twinBlockOp {n : ℕ} (e : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 e eᴴ 0

/-- Trace on `(Fin n ⊕ Fin n)` square complex matrices as an additive homomorphism. -/
def complexBlockTraceHom (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →+ ℂ where
  toFun := Matrix.trace
  map_zero' := Matrix.trace_zero _ _
  map_add' := Matrix.trace_add

theorem block_grading_k_sq (n : ℕ) : blockGradingK n * blockGradingK n = 1 := by
  unfold blockGradingK
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

theorem block_grading_k_hermitian (n : ℕ) : (blockGradingK n)ᴴ = blockGradingK n := by
  unfold blockGradingK
  rw [Matrix.fromBlocks_conjTranspose]
  simp

theorem twin_block_op_mul {n : ℕ} (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) :
    twinBlockOp e₁ * twinBlockOp e₂ = Matrix.fromBlocks (e₁ * e₂ᴴ) 0 0 (e₁ᴴ * e₂) := by
  unfold twinBlockOp
  rw [Matrix.fromBlocks_multiply]
  simp

private lemma trace_from_blocks_complex {n : ℕ}
    (a b c d : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Matrix.fromBlocks a b c d) = Matrix.trace a + Matrix.trace d := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma from_blocks_sub {l r : Type*} {R : Type*} [Sub R]
    (a₁ : Matrix l l R) (b₁ : Matrix l r R) (c₁ : Matrix r l R) (d₁ : Matrix r r R)
    (a₂ : Matrix l l R) (b₂ : Matrix l r R) (c₂ : Matrix r l R) (d₂ : Matrix r r R) :
    Matrix.fromBlocks a₁ b₁ c₁ d₁ - Matrix.fromBlocks a₂ b₂ c₂ d₂ =
      Matrix.fromBlocks (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem untwisted_twin_block_comm_trace_zero {n : ℕ}
    (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) :
    (1 / 2 : ℂ) * Matrix.trace (twinBlockOp e₁ * twinBlockOp e₂ -
      twinBlockOp e₂ * twinBlockOp e₁) = 0 := by
  rw [twin_block_op_mul, twin_block_op_mul, from_blocks_sub, trace_from_blocks_complex]
  simp only [Matrix.trace_sub]
  rw [Matrix.trace_mul_comm e₁ᴴ e₂, Matrix.trace_mul_comm e₂ᴴ e₁]
  have hz : Matrix.trace (e₁ * e₂ᴴ) - Matrix.trace (e₂ * e₁ᴴ) +
      (Matrix.trace (e₂ * e₁ᴴ) - Matrix.trace (e₁ * e₂ᴴ)) = 0 := by abel
  rw [hz, mul_zero]

/-- `K`-twisted symplectic pairing `(1/2) Tr(K [E₁, E₂])` on twin-frame block operators. -/
noncomputable def kTwistedSymplectic {n : ℕ}
    (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (blockGradingK n *
    (twinBlockOp e₁ * twinBlockOp e₂ - twinBlockOp e₂ * twinBlockOp e₁))

theorem k_twisted_symplectic_eq_para_symplectic {n : ℕ}
    (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) :
    kTwistedSymplectic e₁ e₂ =
      (1 / 2 : ℂ) * paraSymplectic (complexBlockTraceHom n) (blockGradingK n)
        (twinBlockOp e₁) (twinBlockOp e₂) := rfl

theorem k_twisted_symplectic_eq {n : ℕ} (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) :
    kTwistedSymplectic e₁ e₂ = Matrix.trace (e₁ * e₂ᴴ - e₂ * e₁ᴴ) := by
  unfold kTwistedSymplectic blockGradingK
  rw [twin_block_op_mul, twin_block_op_mul, from_blocks_sub, Matrix.fromBlocks_multiply]
  simp only [sub_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul,
    Matrix.neg_mul, trace_from_blocks_complex, Matrix.trace_neg, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm e₁ᴴ e₂, Matrix.trace_mul_comm e₂ᴴ e₁]
  have hsum : Matrix.trace (e₁ * e₂ᴴ) - Matrix.trace (e₂ * e₁ᴴ) +
      -(Matrix.trace (e₂ * e₁ᴴ) - Matrix.trace (e₁ * e₂ᴴ)) =
      (2 : ℂ) * (Matrix.trace (e₁ * e₂ᴴ) - Matrix.trace (e₂ * e₁ᴴ)) := by
    rw [two_mul]; abel
  rw [hsum, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]

theorem k_twisted_symplectic_skew {n : ℕ} (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ) :
    kTwistedSymplectic e₂ e₁ = -kTwistedSymplectic e₁ e₂ := by
  rw [k_twisted_symplectic_eq_para_symplectic, k_twisted_symplectic_eq_para_symplectic,
    parasymplectic_skew, mul_neg]

theorem k_twisted_symplectic_nondegenerate_witness :
    let e₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let e₂ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    kTwistedSymplectic e₁ e₂ ≠ 0 := by
  intro e₁ e₂
  rw [k_twisted_symplectic_eq]
  have h1 : e₁ * e₂ᴴ = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [e₁, e₂, Matrix.conjTranspose_smul]
  have h2 : e₂ * e₁ᴴ = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [e₁, e₂]
  rw [h1, h2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  intro h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-- Real block grading involution `diag(1, -1)` on `Fin n ⊕ Fin n`. -/
def realBlockGradingK (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Real off-diagonal twin-frame block operator `fromBlocks 0 e eᵀ 0`. -/
def realTwinBlockOp {n : ℕ} (e : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 e eᵀ 0

/-- Real transpose-twisted pairing `(1/2) Tr(K [E₁, E₂])` on real twin-frame blocks. -/
def realTransposeTwistedSymplectic {n : ℕ} (e₁ e₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (realBlockGradingK n *
    (realTwinBlockOp e₁ * realTwinBlockOp e₂ - realTwinBlockOp e₂ * realTwinBlockOp e₁))

private lemma trace_from_blocks_real {n : ℕ} (a b c d : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Matrix.fromBlocks a b c d) = Matrix.trace a + Matrix.trace d := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

theorem real_transpose_twisted_symplectic_zero {n : ℕ}
    (e₁ e₂ : Matrix (Fin n) (Fin n) ℝ) :
    realTransposeTwistedSymplectic e₁ e₂ = 0 := by
  unfold realTransposeTwistedSymplectic realBlockGradingK realTwinBlockOp
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  rw [from_blocks_sub, Matrix.fromBlocks_multiply]
  simp only [sub_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul,
    Matrix.neg_mul, trace_from_blocks_real, Matrix.trace_neg, Matrix.trace_sub]
  have htr1 : Matrix.trace (e₂ * e₁ᵀ) = Matrix.trace (e₁ * e₂ᵀ) := by
    calc Matrix.trace (e₂ * e₁ᵀ)
        = Matrix.trace ((e₂ * e₁ᵀ)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (e₁ * e₂ᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr2 : Matrix.trace (e₂ᵀ * e₁) = Matrix.trace (e₁ᵀ * e₂) := by
    calc Matrix.trace (e₂ᵀ * e₁)
        = Matrix.trace ((e₂ᵀ * e₁)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (e₁ᵀ * e₂) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr1, htr2]
  have hz : Matrix.trace (e₁ * e₂ᵀ) - Matrix.trace (e₁ * e₂ᵀ) +
      -(Matrix.trace (e₁ᵀ * e₂) - Matrix.trace (e₁ᵀ * e₂)) = 0 := by simp
  rw [hz, mul_zero]

end TwinFrameSymplectic

section SplitCliffordCAR

/-- Even generator index `2 * r` inside `Fin (2 * m)`. -/
def evenIdx {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨2 * r.1, by omega⟩

/-- Odd generator index `2 * r + 1` inside `Fin (2 * m)`. -/
def oddIdx {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨2 * r.1 + 1, by omega⟩

lemma even_idx_ne_odd_idx {m : ℕ} (r s : Fin m) : evenIdx r ≠ oddIdx s := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [evenIdx, oddIdx] at hval
  omega

lemma even_idx_ne_of_ne {m : ℕ} {r s : Fin m} (h : r ≠ s) : evenIdx r ≠ evenIdx s := by
  intro heq
  apply h
  apply Fin.ext
  have hval := congrArg Fin.val heq
  dsimp [evenIdx] at hval
  omega

lemma odd_idx_ne_of_ne {m : ℕ} {r s : Fin m} (h : r ≠ s) : oddIdx r ≠ oddIdx s := by
  intro heq
  apply h
  apply Fin.ext
  have hval := congrArg Fin.val heq
  dsimp [oddIdx] at hval
  omega

/-- Abstract interleaved split-Clifford CAR presentation for `m` modes over a `*`-ring `A`:
`e_{2r}^2 = 1`, `e_{2r+1}^2 = -1`, `{e_μ, e_ν} = 0` (`μ ≠ ν`),
`star e_{2r} = e_{2r}`, and `star e_{2r+1} = -e_{2r+1}`. -/
structure SplitCliffordCAR (m : ℕ) (A : Type*) [Ring A] [StarRing A] where
  e : Fin (2 * m) → A
  sq_even : ∀ r : Fin m, e (evenIdx r) * e (evenIdx r) = 1
  sq_odd : ∀ r : Fin m, e (oddIdx r) * e (oddIdx r) = -1
  anticomm_ne : ∀ μ ν : Fin (2 * m), μ ≠ ν → e μ * e ν + e ν * e μ = 0
  star_even : ∀ r : Fin m, star (e (evenIdx r)) = e (evenIdx r)
  star_odd : ∀ r : Fin m, star (e (oddIdx r)) = -e (oddIdx r)

section AbstractCARCalculus

variable {m : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- Annihilation sheet generator `a_r = (1/2)(e_{2r} + e_{2r+1})`. -/
def ladderMinus (C : SplitCliffordCAR m A) (r : Fin m) : A :=
  (1 / 2 : ℝ) • (C.e (evenIdx r) + C.e (oddIdx r))

/-- Creation sheet generator `a_r^+ = (1/2)(e_{2r} - e_{2r+1})`. -/
def ladderPlus (C : SplitCliffordCAR m A) (r : Fin m) : A :=
  (1 / 2 : ℝ) • (C.e (evenIdx r) - C.e (oddIdx r))

theorem star_ladder_minus_eq_ladder_plus [StarModule ℝ A]
    (C : SplitCliffordCAR m A) (r : Fin m) :
    star (ladderMinus C r) = ladderPlus C r := by
  unfold ladderMinus ladderPlus
  rw [star_smul, star_trivial, star_add, C.star_even, C.star_odd, ← sub_eq_add_neg]

omit [StarRing A] in
private lemma smul_half_mul_half (x y : A) :
    ((1 / 2 : ℝ) • x) * ((1 / 2 : ℝ) • y) = (1 / 4 : ℝ) • (x * y) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  norm_num

theorem ladder_anticomm_minus_plus (C : SplitCliffordCAR m A) (r s : Fin m) :
    ladderMinus C r * ladderPlus C s + ladderPlus C s * ladderMinus C r =
      if r = s then 1 else 0 := by
  unfold ladderMinus ladderPlus
  rw [smul_half_mul_half, smul_half_mul_half, ← smul_add]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    have h12 : C.e (evenIdx r) * C.e (oddIdx r) + C.e (oddIdx r) * C.e (evenIdx r) = 0 :=
      C.anticomm_ne _ _ (even_idx_ne_odd_idx r r)
    have hhexp :
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r)) +
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r)) =
        (2 : ℝ) • (1 : A) - (2 : ℝ) • (-1 : A) := by
      have hev := C.sq_even r
      have hod := C.sq_odd r
      calc
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r)) +
          (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r))
            = (C.e (evenIdx r) * C.e (evenIdx r) + C.e (evenIdx r) * C.e (evenIdx r)) -
              (C.e (oddIdx r) * C.e (oddIdx r) + C.e (oddIdx r) * C.e (oddIdx r)) +
              ((C.e (oddIdx r) * C.e (evenIdx r) + C.e (evenIdx r) * C.e (oddIdx r)) -
               (C.e (evenIdx r) * C.e (oddIdx r) + C.e (oddIdx r) * C.e (evenIdx r))) := by
              noncomm_ring
        _ = (1 + 1 : A) - (-1 + -1 : A) + (0 - 0) := by
              rw [hev, hod, add_comm (C.e (oddIdx r) * C.e (evenIdx r)), h12]
        _ = (2 : ℝ) • (1 : A) - (2 : ℝ) • (-1 : A) := by
              simp [two_smul]
    rw [hhexp, smul_neg, sub_neg_eq_add, ← add_smul, smul_smul]
    norm_num
  · simp only [hrs, ↓reduceIte]
    have h_ee := C.anticomm_ne _ _ (even_idx_ne_of_ne hrs)
    have h_oo := C.anticomm_ne _ _ (odd_idx_ne_of_ne hrs)
    have h_eo := C.anticomm_ne _ _ (even_idx_ne_odd_idx r s)
    have h_oe := C.anticomm_ne _ _ (even_idx_ne_odd_idx s r).symm
    have hzero :
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx s) - C.e (oddIdx s)) +
        (C.e (evenIdx s) - C.e (oddIdx s)) * (C.e (evenIdx r) + C.e (oddIdx r)) = 0 := by
      calc
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx s) - C.e (oddIdx s)) +
          (C.e (evenIdx s) - C.e (oddIdx s)) * (C.e (evenIdx r) + C.e (oddIdx r))
            = (C.e (evenIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (evenIdx r)) -
              (C.e (evenIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (evenIdx r)) +
              (C.e (oddIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (oddIdx r)) -
              (C.e (oddIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (oddIdx r)) := by
              noncomm_ring
        _ = 0 := by rw [h_ee, h_eo, h_oe, h_oo]; simp
    rw [hzero, smul_zero]

theorem ladder_anticomm_minus_minus (C : SplitCliffordCAR m A) (r s : Fin m) :
    ladderMinus C r * ladderMinus C s + ladderMinus C s * ladderMinus C r = 0 := by
  unfold ladderMinus
  rw [smul_half_mul_half, smul_half_mul_half, ← smul_add]
  by_cases hrs : r = s
  · subst hrs
    have h12 := C.anticomm_ne _ _ (even_idx_ne_odd_idx r r)
    have hz :
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r)) +
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r)) = 0 := by
      have hev := C.sq_even r
      have hod := C.sq_odd r
      calc
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r)) +
          (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx r) + C.e (oddIdx r))
            = (2 : A) * (C.e (evenIdx r) * C.e (evenIdx r) + C.e (oddIdx r) * C.e (oddIdx r)) +
              (2 : A) * (C.e (evenIdx r) * C.e (oddIdx r) + C.e (oddIdx r) * C.e (evenIdx r)) := by
              noncomm_ring
        _ = (2 : A) * (1 + (-1 : A)) + (2 : A) * 0 := by rw [hev, hod, h12]
        _ = 0 := by simp
    rw [hz, smul_zero]
  · have h_ee := C.anticomm_ne _ _ (even_idx_ne_of_ne hrs)
    have h_oo := C.anticomm_ne _ _ (odd_idx_ne_of_ne hrs)
    have h_eo := C.anticomm_ne _ _ (even_idx_ne_odd_idx r s)
    have h_oe := C.anticomm_ne _ _ (even_idx_ne_odd_idx s r).symm
    have hz :
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx s) + C.e (oddIdx s)) +
        (C.e (evenIdx s) + C.e (oddIdx s)) * (C.e (evenIdx r) + C.e (oddIdx r)) = 0 := by
      calc
        (C.e (evenIdx r) + C.e (oddIdx r)) * (C.e (evenIdx s) + C.e (oddIdx s)) +
          (C.e (evenIdx s) + C.e (oddIdx s)) * (C.e (evenIdx r) + C.e (oddIdx r))
            = (C.e (evenIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (evenIdx r)) +
              (C.e (evenIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (evenIdx r)) +
              (C.e (oddIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (oddIdx r)) +
              (C.e (oddIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (oddIdx r)) := by
              noncomm_ring
        _ = 0 := by rw [h_ee, h_eo, h_oe, h_oo]; simp
    rw [hz, smul_zero]

theorem ladder_anticomm_plus_plus (C : SplitCliffordCAR m A) (r s : Fin m) :
    ladderPlus C r * ladderPlus C s + ladderPlus C s * ladderPlus C r = 0 := by
  unfold ladderPlus
  rw [smul_half_mul_half, smul_half_mul_half, ← smul_add]
  by_cases hrs : r = s
  · subst hrs
    have h12 := C.anticomm_ne _ _ (even_idx_ne_odd_idx r r)
    have hz :
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r)) +
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r)) = 0 := by
      have hev := C.sq_even r
      have hod := C.sq_odd r
      calc
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r)) +
          (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx r) - C.e (oddIdx r))
            = (2 : A) * (C.e (evenIdx r) * C.e (evenIdx r) + C.e (oddIdx r) * C.e (oddIdx r)) -
              (2 : A) * (C.e (evenIdx r) * C.e (oddIdx r) + C.e (oddIdx r) * C.e (evenIdx r)) := by
              noncomm_ring
        _ = (2 : A) * (1 + (-1 : A)) - (2 : A) * 0 := by rw [hev, hod, h12]
        _ = 0 := by simp
    rw [hz, smul_zero]
  · have h_ee := C.anticomm_ne _ _ (even_idx_ne_of_ne hrs)
    have h_oo := C.anticomm_ne _ _ (odd_idx_ne_of_ne hrs)
    have h_eo := C.anticomm_ne _ _ (even_idx_ne_odd_idx r s)
    have h_oe := C.anticomm_ne _ _ (even_idx_ne_odd_idx s r).symm
    have hz :
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx s) - C.e (oddIdx s)) +
        (C.e (evenIdx s) - C.e (oddIdx s)) * (C.e (evenIdx r) - C.e (oddIdx r)) = 0 := by
      calc
        (C.e (evenIdx r) - C.e (oddIdx r)) * (C.e (evenIdx s) - C.e (oddIdx s)) +
          (C.e (evenIdx s) - C.e (oddIdx s)) * (C.e (evenIdx r) - C.e (oddIdx r))
            = (C.e (evenIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (evenIdx r)) -
              (C.e (evenIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (evenIdx r)) -
              (C.e (oddIdx r) * C.e (evenIdx s) + C.e (evenIdx s) * C.e (oddIdx r)) +
              (C.e (oddIdx r) * C.e (oddIdx s) + C.e (oddIdx s) * C.e (oddIdx r)) := by
              noncomm_ring
        _ = 0 := by rw [h_ee, h_eo, h_oe, h_oo]; simp
    rw [hz, smul_zero]

theorem standard_car_deformed_remainder_zero (C : SplitCliffordCAR m A) (r s : Fin m) :
    ladderMinus C r * ladderPlus C s + ladderPlus C s * ladderMinus C r -
      (if r = s then 1 else 0) = 0 := by
  rw [ladder_anticomm_minus_plus, sub_self]

lemma ladder_minus_sq_eq_zero (C : SplitCliffordCAR m A) (r : Fin m) :
    ladderMinus C r * ladderMinus C r = 0 := by
  have h := ladder_anticomm_minus_minus C r r
  have h2 : (2 : ℝ) • (ladderMinus C r * ladderMinus C r) = 0 := by
    rw [two_smul]; exact h
  have h1 := congrArg (fun x : A => (1 / 2 : ℝ) • x) h2
  simpa [smul_smul] using h1

lemma ladder_plus_sq_eq_zero (C : SplitCliffordCAR m A) (r : Fin m) :
    ladderPlus C r * ladderPlus C r = 0 := by
  have h := ladder_anticomm_plus_plus C r r
  have h2 : (2 : ℝ) • (ladderPlus C r * ladderPlus C r) = 0 := by
    rw [two_smul]; exact h
  have h1 := congrArg (fun x : A => (1 / 2 : ℝ) • x) h2
  simpa [smul_smul] using h1

/-- Mode occupation operator `n_r = a_r^+ a_r`. -/
def modeNumber (C : SplitCliffordCAR m A) (r : Fin m) : A :=
  ladderPlus C r * ladderMinus C r

/-- Total number operator `N = ∑ r, a_r^+ a_r`. -/
def numberSum (C : SplitCliffordCAR m A) : A :=
  ∑ r : Fin m, modeNumber C r

/-- Single-mode parity involution `1 - 2 n_r`. -/
def modeParity (C : SplitCliffordCAR m A) (r : Fin m) : A :=
  1 - (2 : ℝ) • modeNumber C r

/-- Ordered parity product `∏_r (1 - 2 n_r)` using `List.prod` over non-commutative `A`. -/
def parityProd (C : SplitCliffordCAR m A) : A :=
  ((List.finRange m).map (modeParity C)).prod

private lemma ladder_minus_mul_plus_same (C : SplitCliffordCAR m A) (s : Fin m) :
    ladderMinus C s * ladderPlus C s = 1 - modeNumber C s := by
  have h := ladder_anticomm_minus_plus C s s
  simp only [↓reduceIte] at h
  unfold modeNumber
  exact eq_sub_of_add_eq h

lemma mode_number_ladder_plus_same (C : SplitCliffordCAR m A) (s : Fin m) :
    modeNumber C s * ladderPlus C s - ladderPlus C s * modeNumber C s = ladderPlus C s := by
  unfold modeNumber
  have hp2 := ladder_plus_sq_eq_zero C s
  have h1 : ladderPlus C s * (ladderMinus C s * ladderPlus C s) = ladderPlus C s := by
    rw [ladder_minus_mul_plus_same]
    unfold modeNumber
    calc ladderPlus C s * (1 - ladderPlus C s * ladderMinus C s)
        = ladderPlus C s - (ladderPlus C s * ladderPlus C s) * ladderMinus C s := by noncomm_ring
      _ = ladderPlus C s - 0 * ladderMinus C s := by rw [hp2]
      _ = ladderPlus C s := by simp
  have h2 : ladderPlus C s * (ladderPlus C s * ladderMinus C s) = 0 := by
    rw [← mul_assoc, hp2, zero_mul]
  calc ladderPlus C s * ladderMinus C s * ladderPlus C s -
      ladderPlus C s * (ladderPlus C s * ladderMinus C s)
      = ladderPlus C s * (ladderMinus C s * ladderPlus C s) - 0 := by rw [h2]; noncomm_ring
    _ = ladderPlus C s := by rw [h1, sub_zero]

lemma mode_number_ladder_minus_same (C : SplitCliffordCAR m A) (s : Fin m) :
    modeNumber C s * ladderMinus C s - ladderMinus C s * modeNumber C s = -ladderMinus C s := by
  unfold modeNumber
  have hm2 := ladder_minus_sq_eq_zero C s
  have h1 : ladderPlus C s * ladderMinus C s * ladderMinus C s = 0 := by
    rw [mul_assoc, hm2, mul_zero]
  have h2 : ladderMinus C s * (ladderPlus C s * ladderMinus C s) = ladderMinus C s := by
    rw [← mul_assoc, ladder_minus_mul_plus_same]
    unfold modeNumber
    calc (1 - ladderPlus C s * ladderMinus C s) * ladderMinus C s
        = ladderMinus C s - ladderPlus C s * (ladderMinus C s * ladderMinus C s) := by noncomm_ring
      _ = ladderMinus C s := by rw [hm2, mul_zero, sub_zero]
  rw [h1, h2, zero_sub]

private lemma mode_number_comm_ladder_plus_ne (C : SplitCliffordCAR m A) {r s : Fin m}
    (h : r ≠ s) :
    Commute (modeNumber C r) (ladderPlus C s) := by
  unfold modeNumber Commute SemiconjBy
  have hmp := ladder_anticomm_minus_plus C r s
  simp only [h, ↓reduceIte] at hmp
  have hpp := ladder_anticomm_plus_plus C r s
  have hm : ladderMinus C r * ladderPlus C s = -(ladderPlus C s * ladderMinus C r) :=
    eq_neg_of_add_eq_zero_left hmp
  have hp : ladderPlus C r * ladderPlus C s = -(ladderPlus C s * ladderPlus C r) :=
    eq_neg_of_add_eq_zero_left hpp
  calc ladderPlus C r * ladderMinus C r * ladderPlus C s
      = ladderPlus C r * (ladderMinus C r * ladderPlus C s) := by noncomm_ring
    _ = ladderPlus C r * -(ladderPlus C s * ladderMinus C r) := by rw [hm]
    _ = -(ladderPlus C r * ladderPlus C s) * ladderMinus C r := by noncomm_ring
    _ = -(-(ladderPlus C s * ladderPlus C r)) * ladderMinus C r := by rw [hp]
    _ = ladderPlus C s * (ladderPlus C r * ladderMinus C r) := by noncomm_ring

private lemma mode_number_comm_ladder_minus_ne (C : SplitCliffordCAR m A) {r s : Fin m}
    (h : r ≠ s) :
    Commute (modeNumber C r) (ladderMinus C s) := by
  unfold modeNumber Commute SemiconjBy
  have hmm := ladder_anticomm_minus_minus C r s
  have hpm := ladder_anticomm_minus_plus C s r
  simp only [h.symm, ↓reduceIte] at hpm
  have hm : ladderMinus C r * ladderMinus C s = -(ladderMinus C s * ladderMinus C r) :=
    eq_neg_of_add_eq_zero_left hmm
  have hp : ladderPlus C r * ladderMinus C s = -(ladderMinus C s * ladderPlus C r) :=
    eq_neg_of_add_eq_zero_right hpm
  calc ladderPlus C r * ladderMinus C r * ladderMinus C s
      = ladderPlus C r * (ladderMinus C r * ladderMinus C s) := by noncomm_ring
    _ = ladderPlus C r * -(ladderMinus C s * ladderMinus C r) := by rw [hm]
    _ = -(ladderPlus C r * ladderMinus C s) * ladderMinus C r := by noncomm_ring
    _ = -(-(ladderMinus C s * ladderPlus C r)) * ladderMinus C r := by rw [hp]
    _ = ladderMinus C s * (ladderPlus C r * ladderMinus C r) := by noncomm_ring

theorem ad_number_ladder_plus (C : SplitCliffordCAR m A) (s : Fin m) :
    numberSum C * ladderPlus C s - ladderPlus C s * numberSum C = ladderPlus C s := by
  unfold numberSum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s]
  · exact mode_number_ladder_plus_same C s
  · intro r _ hrs
    rw [(mode_number_comm_ladder_plus_ne C hrs).eq, sub_self]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

theorem ad_number_ladder_minus (C : SplitCliffordCAR m A) (s : Fin m) :
    numberSum C * ladderMinus C s - ladderMinus C s * numberSum C = -ladderMinus C s := by
  unfold numberSum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s]
  · exact mode_number_ladder_minus_same C s
  · intro r _ hrs
    rw [(mode_number_comm_ladder_minus_ne C hrs).eq, sub_self]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

theorem ad_number_sq_on_sheets (C : SplitCliffordCAR m A) (s : Fin m) :
    (numberSum C * (numberSum C * ladderPlus C s - ladderPlus C s * numberSum C) -
      (numberSum C * ladderPlus C s - ladderPlus C s * numberSum C) * numberSum C =
        ladderPlus C s) ∧
    (numberSum C * (numberSum C * ladderMinus C s - ladderMinus C s * numberSum C) -
      (numberSum C * ladderMinus C s - ladderMinus C s * numberSum C) * numberSum C =
        ladderMinus C s) := by
  refine ⟨?_, ?_⟩
  · rw [ad_number_ladder_plus, ad_number_ladder_plus]
  · rw [ad_number_ladder_minus]
    calc numberSum C * -ladderMinus C s - -ladderMinus C s * numberSum C
        = -(numberSum C * ladderMinus C s - ladderMinus C s * numberSum C) := by noncomm_ring
      _ = - -ladderMinus C s := by rw [ad_number_ladder_minus]
      _ = ladderMinus C s := neg_neg _

private lemma mode_number_idemp (C : SplitCliffordCAR m A) (r : Fin m) :
    modeNumber C r * modeNumber C r = modeNumber C r := by
  unfold modeNumber
  have hm2 := ladder_minus_sq_eq_zero C r
  calc (ladderPlus C r * ladderMinus C r) * (ladderPlus C r * ladderMinus C r)
      = ladderPlus C r * (ladderMinus C r * ladderPlus C r) * ladderMinus C r := by noncomm_ring
    _ = ladderPlus C r * (1 - ladderPlus C r * ladderMinus C r) * ladderMinus C r := by
          rw [ladder_minus_mul_plus_same]; rfl
    _ = ladderPlus C r * ladderMinus C r -
          ladderPlus C r * ladderPlus C r * (ladderMinus C r * ladderMinus C r) := by noncomm_ring
    _ = ladderPlus C r * ladderMinus C r := by rw [hm2, mul_zero, sub_zero]

private lemma mode_number_comm (C : SplitCliffordCAR m A) (r s : Fin m) :
    Commute (modeNumber C r) (modeNumber C s) := by
  by_cases hrs : r = s
  · subst hrs; exact Commute.refl _
  · unfold modeNumber Commute SemiconjBy
    have h1 := (mode_number_comm_ladder_plus_ne C hrs).eq
    have h2 := (mode_number_comm_ladder_minus_ne C hrs).eq
    calc modeNumber C r * (ladderPlus C s * ladderMinus C s)
        = (modeNumber C r * ladderPlus C s) * ladderMinus C s := by noncomm_ring
      _ = (ladderPlus C s * modeNumber C r) * ladderMinus C s := by rw [h1]
      _ = ladderPlus C s * (modeNumber C r * ladderMinus C s) := by noncomm_ring
      _ = ladderPlus C s * (ladderMinus C s * modeNumber C r) := by rw [h2]
      _ = (ladderPlus C s * ladderMinus C s) * modeNumber C r := by noncomm_ring

private lemma mode_parity_sq (C : SplitCliffordCAR m A) (r : Fin m) :
    modeParity C r * modeParity C r = 1 := by
  unfold modeParity
  have hid := mode_number_idemp C r
  have hmul : ((2 : ℝ) • modeNumber C r) * ((2 : ℝ) • modeNumber C r) =
      (4 : ℝ) • modeNumber C r := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hid]
    norm_num
  have hsub : (2 : ℝ) • modeNumber C r + (2 : ℝ) • modeNumber C r = (4 : ℝ) • modeNumber C r := by
    rw [← add_smul]; norm_num
  simp only [sub_mul, mul_sub, one_mul, mul_one, hmul]
  calc 1 - (2 : ℝ) • modeNumber C r - ((2 : ℝ) • modeNumber C r - (4 : ℝ) • modeNumber C r)
      = 1 - ((2 : ℝ) • modeNumber C r + (2 : ℝ) • modeNumber C r) + (4 : ℝ) • modeNumber C r := by
          abel
    _ = 1 := by rw [hsub, sub_add_cancel]

private lemma mode_parity_comm (C : SplitCliffordCAR m A) (r s : Fin m) :
    Commute (modeParity C r) (modeParity C s) := by
  unfold modeParity
  exact (Commute.one_right _).sub_right
    ((Commute.one_left _).sub_left
      (((mode_number_comm C r s).smul_left (2 : ℝ)).smul_right (2 : ℝ)))

private lemma mode_parity_comm_ladder_plus_ne (C : SplitCliffordCAR m A) {r s : Fin m}
    (h : r ≠ s) :
    Commute (modeParity C r) (ladderPlus C s) := by
  unfold modeParity
  exact (Commute.one_left _).sub_left ((mode_number_comm_ladder_plus_ne C h).smul_left (2 : ℝ))

private lemma mode_parity_comm_ladder_minus_ne (C : SplitCliffordCAR m A) {r s : Fin m}
    (h : r ≠ s) :
    Commute (modeParity C r) (ladderMinus C s) := by
  unfold modeParity
  exact (Commute.one_left _).sub_left ((mode_number_comm_ladder_minus_ne C h).smul_left (2 : ℝ))

private lemma mode_parity_negates_ladder_minus_same (C : SplitCliffordCAR m A) (s : Fin m) :
    modeParity C s * ladderMinus C s * modeParity C s = -ladderMinus C s := by
  unfold modeParity
  have hm2 := ladder_minus_sq_eq_zero C s
  have hL : modeNumber C s * ladderMinus C s = 0 := by
    unfold modeNumber; rw [mul_assoc, hm2, mul_zero]
  have hR : ladderMinus C s * modeNumber C s = ladderMinus C s := by
    unfold modeNumber
    rw [← mul_assoc, ladder_minus_mul_plus_same]
    unfold modeNumber
    calc (1 - ladderPlus C s * ladderMinus C s) * ladderMinus C s
        = ladderMinus C s - ladderPlus C s * (ladderMinus C s * ladderMinus C s) := by noncomm_ring
      _ = ladderMinus C s := by rw [hm2, mul_zero, sub_zero]
  have hleft : (1 - (2 : ℝ) • modeNumber C s) * ladderMinus C s = ladderMinus C s := by
    rw [sub_mul, one_mul, Algebra.smul_mul_assoc, hL, smul_zero, sub_zero]
  rw [hleft, mul_sub, mul_one, Algebra.mul_smul_comm, hR, two_smul]
  abel

private lemma mode_parity_negates_ladder_plus_same (C : SplitCliffordCAR m A) (s : Fin m) :
    modeParity C s * ladderPlus C s * modeParity C s = -ladderPlus C s := by
  unfold modeParity
  have hp2 := ladder_plus_sq_eq_zero C s
  have hR : ladderPlus C s * modeNumber C s = 0 := by
    unfold modeNumber; rw [← mul_assoc, hp2, zero_mul]
  have hL : modeNumber C s * ladderPlus C s = ladderPlus C s := by
    unfold modeNumber
    rw [mul_assoc, ladder_minus_mul_plus_same]
    unfold modeNumber
    calc ladderPlus C s * (1 - ladderPlus C s * ladderMinus C s)
        = ladderPlus C s - (ladderPlus C s * ladderPlus C s) * ladderMinus C s := by noncomm_ring
      _ = ladderPlus C s := by rw [hp2, zero_mul, sub_zero]
  have hleft : (1 - (2 : ℝ) • modeNumber C s) * ladderPlus C s = -ladderPlus C s := by
    rw [sub_mul, one_mul, Algebra.smul_mul_assoc, hL, two_smul]
    abel
  rw [hleft, neg_mul, mul_sub, mul_one, Algebra.mul_smul_comm, hR, smul_zero, sub_zero]

private lemma list_prod_comm_of_forall {B : Type*} [Monoid B]
    (x : B) (xs : List B) (hcomm : ∀ y ∈ xs, Commute x y) :
    Commute x xs.prod := by
  induction xs with
  | nil => simp [Commute.one_right]
  | cons y ys ih =>
      rw [List.prod_cons]
      exact (hcomm y List.mem_cons_self).mul_right
        (ih (fun z hz => hcomm z (List.mem_cons_of_mem y hz)))

private lemma list_prod_sq_one_of_pairwise {B : Type*} [Monoid B]
    (xs : List B) (hsq : ∀ y ∈ xs, y * y = 1)
    (hpair : xs.Pairwise Commute) :
    xs.prod * xs.prod = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.pairwise_cons] at hpair
      rw [List.prod_cons]
      have hx_comm : Commute x xs.prod := list_prod_comm_of_forall x xs hpair.1
      have hxs_sq : xs.prod * xs.prod = 1 :=
        ih (fun y hy => hsq y (List.mem_cons_of_mem x hy)) hpair.2
      have hx_sq : x * x = 1 := hsq x List.mem_cons_self
      calc (x * xs.prod) * (x * xs.prod)
          = x * (xs.prod * x) * xs.prod := by simp [mul_assoc]
        _ = x * (x * xs.prod) * xs.prod := by rw [hx_comm.eq]
        _ = (x * x) * (xs.prod * xs.prod) := by simp [mul_assoc]
        _ = 1 := by rw [hx_sq, hxs_sq, mul_one]

theorem parity_prod_sq_eq_one (C : SplitCliffordCAR m A) :
    parityProd C * parityProd C = 1 := by
  unfold parityProd
  refine list_prod_sq_one_of_pairwise _ ?_ ?_
  · intro y hy
    rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
    exact mode_parity_sq C r
  · exact List.pairwise_map.mpr ((List.nodup_finRange m).imp (fun {r s} _ => mode_parity_comm C r s))

private lemma list_parity_conj_aux (C : SplitCliffordCAR m A) (s : Fin m) (y : A)
    (hy_neg : modeParity C s * y * modeParity C s = -y)
    (hy_comm : ∀ r : Fin m, r ≠ s → Commute (modeParity C r) y)
    (l : List (Fin m)) (hl : l.Nodup) (hs : s ∈ l) :
    (l.map (modeParity C)).prod * y * (l.map (modeParity C)).prod = -y := by
  induction l with
  | nil => cases hs
  | cons r rs ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      have hcomm_prod : Commute (modeParity C r) (rs.map (modeParity C)).prod := by
        refine list_prod_comm_of_forall _ _ ?_
        intro z hz
        rcases List.mem_map.mp hz with ⟨t, _, rfl⟩
        exact mode_parity_comm C r t
      have hsq_rs : (rs.map (modeParity C)).prod * (rs.map (modeParity C)).prod = 1 := by
        refine list_prod_sq_one_of_pairwise _ ?_ ?_
        · intro z hz
          rcases List.mem_map.mp hz with ⟨t, _, rfl⟩
          exact mode_parity_sq C t
        · exact List.pairwise_map.mpr (hl.2.imp (fun {a b} _ => mode_parity_comm C a b))
      rcases List.mem_cons.mp hs with hrs | hs_rs
      · have hcomm_y : Commute (rs.map (modeParity C)).prod y := by
          refine (list_prod_comm_of_forall y (rs.map (modeParity C)) ?_).symm
          intro z hz
          rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
          have hts : t ≠ s := fun h => hl.1 (hrs ▸ h ▸ ht)
          exact (hy_comm t hts).symm
        have hy_neg' : modeParity C r * y * modeParity C r = -y := hrs ▸ hy_neg
        calc (modeParity C r * (rs.map (modeParity C)).prod) * y *
              (modeParity C r * (rs.map (modeParity C)).prod)
            = modeParity C r * ((rs.map (modeParity C)).prod * y) *
                (modeParity C r * (rs.map (modeParity C)).prod) := by noncomm_ring
          _ = modeParity C r * (y * (rs.map (modeParity C)).prod) *
                (modeParity C r * (rs.map (modeParity C)).prod) := by rw [hcomm_y.eq]
          _ = modeParity C r * (y * (rs.map (modeParity C)).prod) *
                ((rs.map (modeParity C)).prod * modeParity C r) := by rw [hcomm_prod.eq]
          _ = modeParity C r * y *
                ((rs.map (modeParity C)).prod * (rs.map (modeParity C)).prod) *
                modeParity C r := by noncomm_ring
          _ = modeParity C r * y * modeParity C r := by rw [hsq_rs, mul_one]
          _ = -y := hy_neg'
      · have hne : r ≠ s := fun h => hl.1 (h ▸ hs_rs)
        have hih := ih hl.2 hs_rs
        have hcomm_ry : Commute (modeParity C r) y := hy_comm r hne
        have hcomm_rP : Commute (modeParity C r) (rs.map (modeParity C)).prod := hcomm_prod
        calc (modeParity C r * (rs.map (modeParity C)).prod) * y *
              (modeParity C r * (rs.map (modeParity C)).prod)
            = modeParity C r * ((rs.map (modeParity C)).prod * y) *
                (modeParity C r * (rs.map (modeParity C)).prod) := by noncomm_ring
          _ = modeParity C r * ((rs.map (modeParity C)).prod * y) *
                ((rs.map (modeParity C)).prod * modeParity C r) := by rw [hcomm_rP.eq]
          _ = modeParity C r * ((rs.map (modeParity C)).prod * y *
                (rs.map (modeParity C)).prod) * modeParity C r := by noncomm_ring
          _ = modeParity C r * (-y) * modeParity C r := by rw [hih]
          _ = -(modeParity C r * y * modeParity C r) := by noncomm_ring
          _ = -((y * modeParity C r) * modeParity C r) := by rw [hcomm_ry.eq]
          _ = -(y * (modeParity C r * modeParity C r)) := by noncomm_ring
          _ = -y := by rw [mode_parity_sq C r, mul_one]

theorem parity_prod_negates_both (C : SplitCliffordCAR m A) (s : Fin m) :
    parityProd C * ladderMinus C s * parityProd C = -ladderMinus C s ∧
    parityProd C * ladderPlus C s * parityProd C = -ladderPlus C s := by
  refine ⟨?_, ?_⟩
  · exact list_parity_conj_aux C s (ladderMinus C s)
      (mode_parity_negates_ladder_minus_same C s)
      (fun r h => mode_parity_comm_ladder_minus_ne C h)
      (List.finRange m) (List.nodup_finRange m) (List.mem_finRange s)
  · exact list_parity_conj_aux C s (ladderPlus C s)
      (mode_parity_negates_ladder_plus_same C s)
      (fun r h => mode_parity_comm_ladder_plus_ne C h)
      (List.finRange m) (List.nodup_finRange m) (List.mem_finRange s)

end AbstractCARCalculus

section ConcreteSplitCliffordAndDeformedCounterexamples

private def scReal1Gen : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, 1; -1, 0]

/-- Concrete `m = 1` (`2 × 2` real) realization of `SplitCliffordCAR 1`. -/
def splitCliffordReal1 : SplitCliffordCAR 1 (Matrix (Fin 2) (Fin 2) ℝ) where
  e := scReal1Gen
  sq_even r := by
    fin_cases r
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [evenIdx, scReal1Gen, Matrix.mul_apply, Fin.sum_univ_two]
  sq_odd r := by
    fin_cases r
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [oddIdx, scReal1Gen, Matrix.mul_apply, Fin.sum_univ_two]
  anticomm_ne μ ν hne := by
    fin_cases μ <;> fin_cases ν
    · exact False.elim (hne rfl)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [scReal1Gen]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [scReal1Gen]
    · exact False.elim (hne rfl)
  star_even r := by
    fin_cases r
    ext i j; fin_cases i <;> fin_cases j <;> simp [evenIdx, scReal1Gen]
  star_odd r := by
    fin_cases r
    ext i j; fin_cases i <;> fin_cases j <;> simp [oddIdx, scReal1Gen]

private def scReal2Gen : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
  | 2 => !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  | 3 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private lemma sc_real2_anti_01 :
    scReal2Gen 0 * scReal2Gen 1 + scReal2Gen 1 * scReal2Gen 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

private lemma sc_real2_anti_02 :
    scReal2Gen 0 * scReal2Gen 2 + scReal2Gen 2 * scReal2Gen 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

private lemma sc_real2_anti_03 :
    scReal2Gen 0 * scReal2Gen 3 + scReal2Gen 3 * scReal2Gen 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

private lemma sc_real2_anti_12 :
    scReal2Gen 1 * scReal2Gen 2 + scReal2Gen 2 * scReal2Gen 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

private lemma sc_real2_anti_13 :
    scReal2Gen 1 * scReal2Gen 3 + scReal2Gen 3 * scReal2Gen 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

private lemma sc_real2_anti_23 :
    scReal2Gen 2 * scReal2Gen 3 + scReal2Gen 3 * scReal2Gen 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scReal2Gen]

/-- Concrete `m = 2` (`4 × 4` real) realization of `SplitCliffordCAR 2`. -/
def splitCliffordReal2 : SplitCliffordCAR 2 (Matrix (Fin 4) (Fin 4) ℝ) where
  e := scReal2Gen
  sq_even r := by
    fin_cases r <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [evenIdx, scReal2Gen]
  sq_odd r := by
    fin_cases r <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [oddIdx, scReal2Gen]
  anticomm_ne μ ν hne := by
    fin_cases μ <;> fin_cases ν
    · exact False.elim (hne rfl)
    · exact sc_real2_anti_01
    · exact sc_real2_anti_02
    · exact sc_real2_anti_03
    · rw [add_comm]; exact sc_real2_anti_01
    · exact False.elim (hne rfl)
    · exact sc_real2_anti_12
    · exact sc_real2_anti_13
    · rw [add_comm]; exact sc_real2_anti_02
    · rw [add_comm]; exact sc_real2_anti_12
    · exact False.elim (hne rfl)
    · exact sc_real2_anti_23
    · rw [add_comm]; exact sc_real2_anti_03
    · rw [add_comm]; exact sc_real2_anti_13
    · rw [add_comm]; exact sc_real2_anti_23
    · exact False.elim (hne rfl)
  star_even r := by
    fin_cases r <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [evenIdx, scReal2Gen]
  star_odd r := by
    fin_cases r <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [oddIdx, scReal2Gen]

/-- `q = 0` Cuntz/Boltzmann deformed ladder on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def deformedQ0Ladder : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- `q = 3` deformed ladder on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def deformedQ3Ladder : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 2; 0, 0, 0]

/-- Two-mode `su(3)` ladder operators on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def deformedSu3Mode1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 0; 0, 0, 0]

def deformedSu3Mode2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- `2 × 2` deformed ladder counterexample on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def deformedTwoByTwoOp : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 0]

theorem deformed_q0_breaks_car :
    deformedQ0Ladder * deformedQ0Ladderᵀ + deformedQ0Ladderᵀ * deformedQ0Ladder - 1 ≠ 0 ∧
    deformedQ0Ladder * deformedQ0Ladder ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at h11
    simp only [Matrix.transpose_apply] at h11
    simp [deformedQ0Ladder, Fin.sum_univ_three] at h11
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    simp [deformedQ0Ladder, Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem deformed_q3_breaks_car :
    deformedQ3Ladder * deformedQ3Ladderᵀ + deformedQ3Ladderᵀ * deformedQ3Ladder - 1 ≠ 0 ∧
    deformedQ3Ladder * deformedQ3Ladder ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at h11
    simp only [Matrix.transpose_apply] at h11
    simp [deformedQ3Ladder, Fin.sum_univ_three] at h11
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    simp [deformedQ3Ladder, Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem deformed_su3_breaks_car :
    deformedSu3Mode1 * deformedSu3Mode1ᵀ + deformedSu3Mode1ᵀ * deformedSu3Mode1 - 1 ≠ 0 ∧
    deformedSu3Mode1 * deformedSu3Mode2ᵀ + deformedSu3Mode2ᵀ * deformedSu3Mode1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) h
    simp [deformedSu3Mode1, Matrix.mul_apply, Fin.sum_univ_three] at h22
  · intro h
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) h
    simp [deformedSu3Mode1, deformedSu3Mode2, Matrix.mul_apply, Fin.sum_univ_three] at h21

theorem deformed_two_by_two_breaks_car :
    deformedTwoByTwoOp * deformedTwoByTwoOpᵀ + deformedTwoByTwoOpᵀ * deformedTwoByTwoOp - 1 ≠ 0 ∧
    deformedTwoByTwoOp * deformedTwoByTwoOp ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at h00
    simp only [Matrix.transpose_apply] at h00
    simp [deformedTwoByTwoOp, Fin.sum_univ_two] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [deformedTwoByTwoOp, Matrix.mul_apply, Fin.sum_univ_two] at h00

end ConcreteSplitCliffordAndDeformedCounterexamples

end SplitCliffordCAR

section MaurerCartanProjections

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Plus-sheet projector `P_+ = (1/2)(1 + K)`. -/
def sheetProjPlus (K : A) : A :=
  (1 / 2 : ℝ) • (1 + K)

/-- Minus-sheet projector `P_- = (1/2)(1 - K)`. -/
def sheetProjMinus (K : A) : A :=
  (1 / 2 : ℝ) • (1 - K)

/-- Cartan conjugation involution `θ_K(X) = K X K`. -/
def cartanTheta (K X : A) : A :=
  K * X * K

/-- Even Cartan projection `(1/2)(X + K X K)`. -/
def cartanEven (K X : A) : A :=
  (1 / 2 : ℝ) • (X + cartanTheta K X)

/-- Odd Cartan projection `(1/2)(X - K X K)`. -/
def cartanOdd (K X : A) : A :=
  (1 / 2 : ℝ) • (X - cartanTheta K X)

/-- Block-projected element `P X Q`. -/
def blockProj {B : Type*} [Ring B] (P Q X : B) : B :=
  P * X * Q

theorem sheet_proj_plus_add_minus (K : A) :
    sheetProjPlus K + sheetProjMinus K = 1 := by
  unfold sheetProjPlus sheetProjMinus
  rw [← smul_add]
  have h : (1 + K) + (1 - K) = (2 : ℝ) • (1 : A) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem sheet_proj_plus_sq {K : A} (hK : K * K = 1) :
    sheetProjPlus K * sheetProjPlus K = sheetProjPlus K := by
  unfold sheetProjPlus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h : (1 + K) * (1 + K) = (2 : ℝ) • (1 + K) := by
    calc (1 + K) * (1 + K) = 1 + K + K + K * K := by noncomm_ring
      _ = 1 + K + K + 1 := by rw [hK]
      _ = (2 : ℝ) • (1 + K) := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem sheet_proj_minus_sq {K : A} (hK : K * K = 1) :
    sheetProjMinus K * sheetProjMinus K = sheetProjMinus K := by
  unfold sheetProjMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h : (1 - K) * (1 - K) = (2 : ℝ) • (1 - K) := by
    calc (1 - K) * (1 - K) = 1 - K - K + K * K := by noncomm_ring
      _ = 1 - K - K + 1 := by rw [hK]
      _ = (2 : ℝ) • (1 - K) := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem sheet_proj_plus_mul_minus {K : A} (hK : K * K = 1) :
    sheetProjPlus K * sheetProjMinus K = 0 := by
  unfold sheetProjPlus sheetProjMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 + K) * (1 - K) = 0 := by
    calc (1 + K) * (1 - K) = 1 - K * K := by noncomm_ring
      _ = 1 - 1 := by rw [hK]
      _ = 0 := sub_self _
  rw [h, smul_zero, smul_zero]

theorem sheet_proj_minus_mul_plus {K : A} (hK : K * K = 1) :
    sheetProjMinus K * sheetProjPlus K = 0 := by
  unfold sheetProjPlus sheetProjMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 - K) * (1 + K) = 0 := by
    calc (1 - K) * (1 + K) = 1 - K * K := by noncomm_ring
      _ = 1 - 1 := by rw [hK]
      _ = 0 := sub_self _
  rw [h, smul_zero, smul_zero]

theorem cartan_even_add_odd (K X : A) :
    cartanEven K X + cartanOdd K X = X := by
  unfold cartanEven cartanOdd
  rw [← smul_add]
  have h : (X + cartanTheta K X) + (X - cartanTheta K X) = (2 : ℝ) • X := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem cartan_even_eq_blocks (K X : A) :
    cartanEven K X =
      blockProj (sheetProjPlus K) (sheetProjPlus K) X +
      blockProj (sheetProjMinus K) (sheetProjMinus K) X := by
  unfold cartanEven cartanTheta blockProj sheetProjPlus sheetProjMinus
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, ← smul_add]
  have h : (1 + K) * X * (1 + K) + (1 - K) * X * (1 - K) = (2 : ℝ) • (X + K * X * K) := by
    rw [two_smul]
    noncomm_ring
  rw [h, smul_smul]
  norm_num

theorem cartan_odd_eq_blocks (K X : A) :
    cartanOdd K X =
      blockProj (sheetProjPlus K) (sheetProjMinus K) X +
      blockProj (sheetProjMinus K) (sheetProjPlus K) X := by
  unfold cartanOdd cartanTheta blockProj sheetProjPlus sheetProjMinus
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, ← smul_add]
  have h : (1 + K) * X * (1 - K) + (1 - K) * X * (1 + K) = (2 : ℝ) • (X - K * X * K) := by
    rw [two_smul]
    noncomm_ring
  rw [h, smul_smul]
  norm_num

omit [Algebra ℝ A] in
/-- Reconciliation of `mcLeft_maurerCartan_eq` for commuting derivations with `dΩ + (1/2)[Ω, Ω]_graded = 0`. -/
theorem mc_left_commuting_derivs_eq (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0) :
    D₁ (mcLeft D₂ g) - D₂ (mcLeft D₁ g) +
      (mcLeft D₁ g * mcLeft D₂ g - mcLeft D₂ g * mcLeft D₁ g) = 0 := by
  have hmc := mcLeft_maurerCartan_eq D₁ D₂ g
  have hc0 : mcLeft (NoncommDerivation.commutator D₁ D₂) g = 0 := by
    unfold mcLeft
    rw [hcomm (g : A), mul_zero]
  rw [hc0, sub_zero] at hmc
  exact hmc

theorem mc_left_graded_bracket_reconcile (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0) :
    D₁ (mcLeft D₂ g) - D₂ (mcLeft D₁ g) +
      (1 / 2 : ℝ) • ((2 : ℝ) • (mcLeft D₁ g * mcLeft D₂ g - mcLeft D₂ g * mcLeft D₁ g)) = 0 := by
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact mc_left_commuting_derivs_eq D₁ D₂ g hcomm

private lemma deriv_sheet_proj_plus (D : NoncommDerivation A)
    (hlin : ∀ (r : ℝ) (x : A), D (r • x) = r • D x) {K : A} (hDK : D K = 0) :
    D (sheetProjPlus K) = 0 := by
  unfold sheetProjPlus
  rw [hlin, D.map_add, D.map_one, hDK, add_zero, smul_zero]

private lemma deriv_sheet_proj_minus (D : NoncommDerivation A)
    (hlin : ∀ (r : ℝ) (x : A), D (r • x) = r • D x) {K : A} (hDK : D K = 0) :
    D (sheetProjMinus K) = 0 := by
  unfold sheetProjMinus
  rw [hlin, D.map_sub, D.map_one, hDK, sub_zero, smul_zero]

omit [Algebra ℝ A] in
private lemma deriv_block_proj (D : NoncommDerivation A) {P Q : A}
    (hDP : D P = 0) (hDQ : D Q = 0) (X : A) :
    D (blockProj P Q X) = blockProj P Q (D X) := by
  unfold blockProj
  rw [D.map_leibniz, D.map_leibniz, hDP, hDQ, zero_mul, mul_zero, zero_add, add_zero]

private lemma block_mc_proj_identity {P Q : A} (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0)
    (hD₁P : D₁ P = 0) (hD₁Q : D₁ Q = 0)
    (hD₂P : D₂ P = 0) (hD₂Q : D₂ Q = 0)
    {K : A} (hK : K * K = 1) :
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    D₁ (blockProj P Q Ω₂) - D₂ (blockProj P Q Ω₁) +
      (blockProj P (sheetProjPlus K) Ω₁ * blockProj (sheetProjPlus K) Q Ω₂ -
       blockProj P (sheetProjPlus K) Ω₂ * blockProj (sheetProjPlus K) Q Ω₁) +
      (blockProj P (sheetProjMinus K) Ω₁ * blockProj (sheetProjMinus K) Q Ω₂ -
       blockProj P (sheetProjMinus K) Ω₂ * blockProj (sheetProjMinus K) Q Ω₁) = 0 := by
  intro Ω₁ Ω₂
  rw [deriv_block_proj D₁ hD₁P hD₁Q Ω₂, deriv_block_proj D₂ hD₂P hD₂Q Ω₁]
  have hmc := mc_left_commuting_derivs_eq D₁ D₂ g hcomm
  change D₁ Ω₂ - D₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁) = 0 at hmc
  have hp_sq := sheet_proj_plus_sq hK
  have hm_sq := sheet_proj_minus_sq hK
  have hsum := sheet_proj_plus_add_minus K
  have hsplit : ∀ X Y : A,
      blockProj P (sheetProjPlus K) X * blockProj (sheetProjPlus K) Q Y +
      blockProj P (sheetProjMinus K) X * blockProj (sheetProjMinus K) Q Y =
      P * X * Y * Q := by
    intro X Y
    unfold blockProj
    calc P * X * sheetProjPlus K * (sheetProjPlus K * Y * Q) +
        P * X * sheetProjMinus K * (sheetProjMinus K * Y * Q)
        = P * X * (sheetProjPlus K * sheetProjPlus K) * Y * Q +
          P * X * (sheetProjMinus K * sheetProjMinus K) * Y * Q := by noncomm_ring
      _ = P * X * (sheetProjPlus K + sheetProjMinus K) * Y * Q := by
            rw [hp_sq, hm_sq]; noncomm_ring
      _ = P * X * Y * Q := by rw [hsum, mul_one]
  calc blockProj P Q (D₁ Ω₂) - blockProj P Q (D₂ Ω₁) +
        (blockProj P (sheetProjPlus K) Ω₁ * blockProj (sheetProjPlus K) Q Ω₂ -
         blockProj P (sheetProjPlus K) Ω₂ * blockProj (sheetProjPlus K) Q Ω₁) +
        (blockProj P (sheetProjMinus K) Ω₁ * blockProj (sheetProjMinus K) Q Ω₂ -
         blockProj P (sheetProjMinus K) Ω₂ * blockProj (sheetProjMinus K) Q Ω₁)
      = blockProj P Q (D₁ Ω₂) - blockProj P Q (D₂ Ω₁) +
          ((blockProj P (sheetProjPlus K) Ω₁ * blockProj (sheetProjPlus K) Q Ω₂ +
            blockProj P (sheetProjMinus K) Ω₁ * blockProj (sheetProjMinus K) Q Ω₂) -
           (blockProj P (sheetProjPlus K) Ω₂ * blockProj (sheetProjPlus K) Q Ω₁ +
            blockProj P (sheetProjMinus K) Ω₂ * blockProj (sheetProjMinus K) Q Ω₁)) := by abel
    _ = P * (D₁ Ω₂ - D₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁)) * Q := by
          rw [hsplit Ω₁ Ω₂, hsplit Ω₂ Ω₁]
          unfold blockProj
          noncomm_ring
    _ = 0 := by rw [hmc, mul_zero, zero_mul]

section CoupledBlocks

variable (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
variable (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0)
variable (hlin₁ : ∀ (r : ℝ) (x : A), D₁ (r • x) = r • D₁ x)
variable (hlin₂ : ∀ (r : ℝ) (x : A), D₂ (r • x) = r • D₂ x)
variable {K : A} (hK : K * K = 1) (hD₁K : D₁ K = 0) (hD₂K : D₂ K = 0)

include hcomm hlin₁ hlin₂ hK hD₁K hD₂K in
theorem mc_block_pp_eq :
    let P := sheetProjPlus K
    let M := sheetProjMinus K
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    D₁ (blockProj P P Ω₂) - D₂ (blockProj P P Ω₁) +
      (blockProj P P Ω₁ * blockProj P P Ω₂ - blockProj P P Ω₂ * blockProj P P Ω₁) +
      (blockProj P M Ω₁ * blockProj M P Ω₂ - blockProj P M Ω₂ * blockProj M P Ω₁) = 0 := by
  exact block_mc_proj_identity D₁ D₂ g hcomm
    (deriv_sheet_proj_plus D₁ hlin₁ hD₁K) (deriv_sheet_proj_plus D₁ hlin₁ hD₁K)
    (deriv_sheet_proj_plus D₂ hlin₂ hD₂K) (deriv_sheet_proj_plus D₂ hlin₂ hD₂K) hK

include hcomm hlin₁ hlin₂ hK hD₁K hD₂K in
theorem mc_block_mm_eq :
    let P := sheetProjPlus K
    let M := sheetProjMinus K
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    D₁ (blockProj M M Ω₂) - D₂ (blockProj M M Ω₁) +
      (blockProj M M Ω₁ * blockProj M M Ω₂ - blockProj M M Ω₂ * blockProj M M Ω₁) +
      (blockProj M P Ω₁ * blockProj P M Ω₂ - blockProj M P Ω₂ * blockProj P M Ω₁) = 0 := by
  have hid := block_mc_proj_identity D₁ D₂ g hcomm
    (deriv_sheet_proj_minus D₁ hlin₁ hD₁K) (deriv_sheet_proj_minus D₁ hlin₁ hD₁K)
    (deriv_sheet_proj_minus D₂ hlin₂ hD₂K) (deriv_sheet_proj_minus D₂ hlin₂ hD₂K) hK
  rw [← hid]
  abel

include hcomm hlin₁ hlin₂ hK hD₁K hD₂K in
theorem mc_block_pm_eq :
    let P := sheetProjPlus K
    let M := sheetProjMinus K
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    D₁ (blockProj P M Ω₂) - D₂ (blockProj P M Ω₁) +
      (blockProj P P Ω₁ * blockProj P M Ω₂ - blockProj P P Ω₂ * blockProj P M Ω₁) +
      (blockProj P M Ω₁ * blockProj M M Ω₂ - blockProj P M Ω₂ * blockProj M M Ω₁) = 0 := by
  exact block_mc_proj_identity D₁ D₂ g hcomm
    (deriv_sheet_proj_plus D₁ hlin₁ hD₁K) (deriv_sheet_proj_minus D₁ hlin₁ hD₁K)
    (deriv_sheet_proj_plus D₂ hlin₂ hD₂K) (deriv_sheet_proj_minus D₂ hlin₂ hD₂K) hK

include hcomm hlin₁ hlin₂ hK hD₁K hD₂K in
theorem mc_block_mp_eq :
    let P := sheetProjPlus K
    let M := sheetProjMinus K
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    D₁ (blockProj M P Ω₂) - D₂ (blockProj M P Ω₁) +
      (blockProj M P Ω₁ * blockProj P P Ω₂ - blockProj M P Ω₂ * blockProj P P Ω₁) +
      (blockProj M M Ω₁ * blockProj M P Ω₂ - blockProj M M Ω₂ * blockProj M P Ω₁) = 0 := by
  exact block_mc_proj_identity D₁ D₂ g hcomm
    (deriv_sheet_proj_minus D₁ hlin₁ hD₁K) (deriv_sheet_proj_plus D₁ hlin₁ hD₁K)
    (deriv_sheet_proj_minus D₂ hlin₂ hD₂K) (deriv_sheet_proj_plus D₂ hlin₂ hD₂K) hK

omit [Algebra ℝ A] in
private lemma deriv_cartan_theta (D : NoncommDerivation A) {K : A} (hDK : D K = 0) (X : A) :
    D (cartanTheta K X) = cartanTheta K (D X) := by
  unfold cartanTheta
  rw [D.map_leibniz, D.map_leibniz, hDK, zero_mul, mul_zero, zero_add, add_zero]

omit [Algebra ℝ A] in
private lemma cartan_theta_mul {K : A} (hK : K * K = 1) (X Y : A) :
    cartanTheta K (X * Y) = cartanTheta K X * cartanTheta K Y := by
  unfold cartanTheta
  calc K * (X * Y) * K = K * X * (K * K) * Y * K := by rw [hK]; noncomm_ring
    _ = (K * X * K) * (K * Y * K) := by noncomm_ring

private lemma cartan_theta_even {K : A} (hK : K * K = 1) (X : A) :
    cartanTheta K (cartanEven K X) = cartanEven K X := by
  unfold cartanEven cartanTheta
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  calc K * (X + K * X * K) * K = K * X * K + (K * K) * X * (K * K) := by noncomm_ring
    _ = X + K * X * K := by rw [hK, one_mul, mul_one, add_comm]

private lemma cartan_theta_odd {K : A} (hK : K * K = 1) (X : A) :
    cartanTheta K (cartanOdd K X) = -cartanOdd K X := by
  unfold cartanOdd cartanTheta
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_neg]
  congr 1
  calc K * (X - K * X * K) * K = K * X * K - (K * K) * X * (K * K) := by noncomm_ring
    _ = -(X - K * X * K) := by rw [hK, one_mul, mul_one]; abel

omit hlin₁ hlin₂ in
include hcomm hK hD₁K hD₂K in
theorem mc_cartan_even_odd_eq :
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    let E₁ := cartanEven K Ω₁
    let E₂ := cartanEven K Ω₂
    let O₁ := cartanOdd K Ω₁
    let O₂ := cartanOdd K Ω₂
    (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁) = 0) ∧
    (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁) = 0) := by
  intro Ω₁ Ω₂ E₁ E₂ O₁ O₂
  have hmc := mc_left_commuting_derivs_eq D₁ D₂ g hcomm
  change D₁ Ω₂ - D₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁) = 0 at hmc
  have hsplit1 : Ω₁ = E₁ + O₁ := (cartan_even_add_odd K Ω₁).symm
  have hsplit2 : Ω₂ = E₂ + O₂ := (cartan_even_add_odd K Ω₂).symm
  have hfull :
      (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) +
      (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁)) = 0 := by
    calc (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) +
          (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁))
        = D₁ (E₂ + O₂) - D₂ (E₁ + O₁) +
            ((E₁ + O₁) * (E₂ + O₂) - (E₂ + O₂) * (E₁ + O₁)) := by
            rw [D₁.map_add, D₂.map_add]; noncomm_ring
      _ = D₁ Ω₂ - D₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁) := by rw [← hsplit1, ← hsplit2]
      _ = 0 := hmc
  have htheta :
      (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) -
      (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁)) = 0 := by
    have hA :
        cartanTheta K ((D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) +
          (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁))) = 0 := by
      rw [hfull]; simp [cartanTheta]
    have hDE₁ : cartanTheta K (D₁ E₂) = D₁ E₂ := by
      rw [← deriv_cartan_theta D₁ hD₁K E₂, cartan_theta_even hK]
    have hDE₂ : cartanTheta K (D₂ E₁) = D₂ E₁ := by
      rw [← deriv_cartan_theta D₂ hD₂K E₁, cartan_theta_even hK]
    have hDO₁ : cartanTheta K (D₁ O₂) = -D₁ O₂ := by
      rw [← deriv_cartan_theta D₁ hD₁K O₂, cartan_theta_odd hK, D₁.map_neg]
    have hDO₂ : cartanTheta K (D₂ O₁) = -D₂ O₁ := by
      rw [← deriv_cartan_theta D₂ hD₂K O₁, cartan_theta_odd hK, D₂.map_neg]
    have hth_add : ∀ x y : A, cartanTheta K (x + y) = cartanTheta K x + cartanTheta K y := by
      intro x y; unfold cartanTheta; noncomm_ring
    have hth_sub : ∀ x y : A, cartanTheta K (x - y) = cartanTheta K x - cartanTheta K y := by
      intro x y; unfold cartanTheta; noncomm_ring
    have hE₁ : cartanTheta K E₁ = E₁ := cartan_theta_even hK _
    have hE₂ : cartanTheta K E₂ = E₂ := cartan_theta_even hK _
    have hO₁ : cartanTheta K O₁ = -O₁ := cartan_theta_odd hK _
    have hO₂ : cartanTheta K O₂ = -O₂ := cartan_theta_odd hK _
    simp only [hth_add, hth_sub, cartan_theta_mul hK, hDE₁, hDE₂, hDO₁, hDO₂,
      hE₁, hE₂, hO₁, hO₂] at hA
    calc (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) -
          (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁))
        = (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + ((-O₁) * (-O₂) - (-O₂) * (-O₁))) +
          (-D₁ O₂ - -D₂ O₁ + (E₁ * (-O₂) - (-O₂) * E₁) + ((-O₁) * E₂ - E₂ * (-O₁))) := by
          noncomm_ring
      _ = 0 := hA
  have h2even :
      (2 : ℝ) • (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) = 0 := by
    rw [two_smul]
    calc (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) +
          (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁))
        = ((D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) +
            (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁))) +
          ((D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁)) -
            (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁))) := by abel
      _ = 0 := by rw [hfull, htheta, add_zero]
  have heven : D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁) = 0 := by
    have h := congrArg (fun x : A => (1 / 2 : ℝ) • x) h2even
    simpa [smul_smul] using h
  refine ⟨heven, ?_⟩
  rw [heven, zero_add] at hfull
  exact hfull

end CoupledBlocks

section ConcreteOriginCoupling

/-- Concrete `4 × 4` real block involution `K = diag(1, 1, -1, -1)` matching CAS Suite 5. -/
def originK4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- Origin `Ω₁(0, 0)` from CAS Suite 5 (`parakahler_odds_berezinian_twinframe_audit.json`). -/
def originOm1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 0; 0, -1, 0, 1; 1, 0, 0, 1; 0, 1, -1, 1]

/-- Origin `Ω₂(0, 0)` from CAS Suite 5 (`parakahler_odds_berezinian_twinframe_audit.json`). -/
def originOm2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 1, 0, 1, 0; 0, -1, 1, 0; 1, 0, 0, -1]

theorem mc_origin_coupling_ne_zero :
    let P := sheetProjPlus originK4
    let M := sheetProjMinus originK4
    blockProj P M originOm1 * blockProj M P originOm2 -
      blockProj P M originOm2 * blockProj M P originOm1 ≠ 0 := by
  intro P M h
  have h01 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 1) h
  simp [P, M, blockProj, sheetProjPlus, sheetProjMinus, originK4, originOm1, originOm2,
    Matrix.mul_apply, Fin.sum_univ_four] at h01
  norm_num at h01

end ConcreteOriginCoupling

end MaurerCartanProjections

section T16NoncommutativityWitnesses

/-- Witness matrices on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def witnessMat2RealA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def witnessMat2RealB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem mat2_real_noncomm_witness :
    witnessMat2RealA * witnessMat2RealB ≠ witnessMat2RealB * witnessMat2RealA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [witnessMat2RealA, witnessMat2RealB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Witness matrices on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def witnessMat2ComplexA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def witnessMat2ComplexB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem mat2_complex_noncomm_witness :
    witnessMat2ComplexA * witnessMat2ComplexB ≠ witnessMat2ComplexB * witnessMat2ComplexA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [witnessMat2ComplexA, witnessMat2ComplexB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Witness matrices on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def witnessMat3RealA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def witnessMat3RealB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

theorem mat3_real_noncomm_witness :
    witnessMat3RealA * witnessMat3RealB ≠ witnessMat3RealB * witnessMat3RealA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [witnessMat3RealA, witnessMat3RealB, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Witness matrices on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def witnessMat4RealA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
def witnessMat4RealB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem mat4_real_noncomm_witness :
    witnessMat4RealA * witnessMat4RealB ≠ witnessMat4RealB * witnessMat4RealA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [witnessMat4RealA, witnessMat4RealB, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Witness matrices on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
def witnessBlockMat2ComplexA : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  twinBlockOp (1 : Matrix (Fin 2) (Fin 2) ℂ)

def witnessBlockMat2ComplexB : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  twinBlockOp (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem block_mat2_complex_noncomm_witness :
    witnessBlockMat2ComplexA * witnessBlockMat2ComplexB ≠
      witnessBlockMat2ComplexB * witnessBlockMat2ComplexA := by
  intro h
  have htr : Matrix.trace (blockGradingK 2 *
      (witnessBlockMat2ComplexA * witnessBlockMat2ComplexB -
        witnessBlockMat2ComplexB * witnessBlockMat2ComplexA)) = 0 := by
    rw [h, sub_self, mul_zero, Matrix.trace_zero]
  have hne : kTwistedSymplectic (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 :=
    k_twisted_symplectic_nondegenerate_witness
  apply hne
  unfold kTwistedSymplectic
  change (1 / 2 : ℂ) * Matrix.trace (blockGradingK 2 *
      (witnessBlockMat2ComplexA * witnessBlockMat2ComplexB -
        witnessBlockMat2ComplexB * witnessBlockMat2ComplexA)) = 0
  rw [htr, mul_zero]

/-- Witness matrices on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`. -/
def witnessBlockMat2RealA : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  realTwinBlockOp !![1, 0; 0, 0]

def witnessBlockMat2RealB : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  realTwinBlockOp !![0, 0; 1, 0]

theorem block_mat2_real_noncomm_witness :
    witnessBlockMat2RealA * witnessBlockMat2RealB ≠
      witnessBlockMat2RealB * witnessBlockMat2RealA := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  simp [witnessBlockMat2RealA, witnessBlockMat2RealB, realTwinBlockOp,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

end T16NoncommutativityWitnesses

#print axioms k_twisted_symplectic_eq
#print axioms k_twisted_symplectic_nondegenerate_witness
#print axioms real_transpose_twisted_symplectic_zero
#print axioms ladder_anticomm_minus_plus
#print axioms ad_number_sq_on_sheets
#print axioms parity_prod_sq_eq_one
#print axioms parity_prod_negates_both
#print axioms mc_block_pp_eq
#print axioms mc_cartan_even_odd_eq
#print axioms block_mat2_complex_noncomm_witness
#print axioms block_mat2_real_noncomm_witness

end InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan

end
