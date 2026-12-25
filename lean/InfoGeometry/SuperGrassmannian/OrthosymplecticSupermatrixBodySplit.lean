/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian

set_option autoImplicit false

/-!
# $\mathbb{Z}_2$-Graded Orthosymplectic Supermatrices, Supertrace, and Berezinian Body Split

This module formalizes the algebraic structure of $\mathbb{Z}_2$-graded block supermatrices,
the orthosymplectic Lie superalgebra $\mathfrak{osp}(m|2b)$, supertrace cyclic/anticyclic
identities, and the unipotent/Schur-complement Berezinian body reduction, bridging directly to
`InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian` (`NambuMat n`, `frobInner`).

1. **$\mathbb{Z}_2$-Graded Supermatrix Algebra (`Z2GradedSupermatrix`):**
   - `isEven`, `isOdd`, `evenPart`, `oddPart`, and grading involution `paritySign = diag(1, -1)`.
   - Parity multiplication laws (`even * even = even`, `odd * odd = even`,
     `even * odd = odd`, `odd * even = odd`) and conjugation `paritySign * X * paritySign`.

2. **Supertrace and Super-Jacobi Identities (`SupertraceAndSuperbracket`):**
   - `superTrace X = Tr(X₁₁) - Tr(X₂₂) = Tr(paritySign * X)`.
   - Cyclic / anticyclic supertrace identities: `superTrace [E₁, E₂] = 0` and
     `superTrace {O₁, O₂} = 0` for even `Eᵢ` and odd `Oᵢ`, plus `superTrace O = 0`.
   - All four $\mathbb{Z}_2$-graded super-Jacobi identities (`eee`, `eeo`, `eoo`, `ooo`).

3. **Orthosymplectic Superalgebra $\mathfrak{osp}(m|2b)$ (`OrthosymplecticSuperalgebra`):**
   - Canonical symplectic form `sympJ b` (`Jᵀ = -J`, `J² = -1`).
   - Even subalgebra factorization `isOspEven_iff_so_and_sp` ($\mathfrak{so}(m) \times \mathfrak{sp}(2b)$).
   - Closure of `[even, even]`, `[even, odd]`, and `{odd, odd}`, and vanishing `superTrace`.
   - Fermionic Nambu embedding `embedFermionicNambu` linking `NambuMat n` and `frobInner`.

4. **Berezinian / Schur-Complement Body Reduction (`BerezinianSchurBodyReduction`):**
   - Unipotent triangular decoupling `unipotentL`, `unipotentR`, and
     `berezinian_schur_factorization` over general rings `[Ring R]`.
   - `schurComp M = M₁₁ - M₁₂ M₂₂⁻¹ M₂₁` and `blockBerezinian M = det(schurComp M) / det(M₂₂)`
     over fields `[Field K]`, multiplicativity on even blocks (`blockBerezinian_mul_even`),
     and exact factorization `M.det = (schurComp M).det * M₂₂.det` (`det_eq_det_schurComp_mul_det`).
-/

namespace InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBodySplit

open Matrix
open InfoGeometry.SuperGrassmannian

-- ============================================================================
-- Section 1: Z₂-Graded Supermatrix Algebra
-- ============================================================================

section BlockHelpers

lemma fromBlocks_sub_eq {α β R : Type*} [Sub R]
    (A₁ A₂ : Matrix α α R) (B₁ B₂ : Matrix α β R)
    (C₁ C₂ : Matrix β α R) (D₁ D₂ : Matrix β β R) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  cases i <;> cases j <;> simp

@[simp]
lemma toBlocks₁₁_fromBlocks_eq {α β R : Type*} (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) :
    (fromBlocks A B C D).toBlocks₁₁ = A := by
  ext i j; rfl

@[simp]
lemma toBlocks₁₂_fromBlocks_eq {α β R : Type*} (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) :
    (fromBlocks A B C D).toBlocks₁₂ = B := by
  ext i j; rfl

@[simp]
lemma toBlocks₂₁_fromBlocks_eq {α β R : Type*} (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) :
    (fromBlocks A B C D).toBlocks₂₁ = C := by
  ext i j; rfl

@[simp]
lemma toBlocks₂₂_fromBlocks_eq {α β R : Type*} (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) :
    (fromBlocks A B C D).toBlocks₂₂ = D := by
  ext i j; rfl

lemma toBlocks₁₁_neg_eq {α β R : Type*} [Neg R] (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    (-X).toBlocks₁₁ = -X.toBlocks₁₁ := by
  ext i j; rfl

lemma toBlocks₂₂_neg_eq {α β R : Type*} [Neg R] (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    (-X).toBlocks₂₂ = -X.toBlocks₂₂ := by
  ext i j; rfl

lemma toBlocks₁₁_smul_eq {α β R : Type*} [SMul R R] (c : R) (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    (c • X).toBlocks₁₁ = c • X.toBlocks₁₁ := by
  ext i j; rfl

lemma toBlocks₂₂_smul_eq {α β R : Type*} [SMul R R] (c : R) (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    (c • X).toBlocks₂₂ = c • X.toBlocks₂₂ := by
  ext i j; rfl

lemma trace_fromBlocks_eq {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

end BlockHelpers

section Z2GradedSupermatrix

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Ring R]

/-- A `(α ⊕ β) × (α ⊕ β)` block matrix is even (grade `0`) when both off-diagonal
blocks vanish. -/
def isEven (X : Matrix (α ⊕ β) (α ⊕ β) R) : Prop :=
  X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0

/-- A `(α ⊕ β) × (α ⊕ β)` block matrix is odd (grade `1`) when both diagonal
blocks vanish. -/
def isOdd (X : Matrix (α ⊕ β) (α ⊕ β) R) : Prop :=
  X.toBlocks₁₁ = 0 ∧ X.toBlocks₂₂ = 0

/-- Even (diagonal) projection of a `2 × 2` block matrix. -/
def evenPart (X : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂

/-- Odd (off-diagonal) projection of a `2 × 2` block matrix. -/
def oddPart (X : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0

/-- Grading involution `diag(1, -1)` separating even and odd matrix sectors. -/
def paritySign : Matrix (α ⊕ β) (α ⊕ β) R :=
  fromBlocks (1 : Matrix α α R) 0 0 (-1 : Matrix β β R)

lemma superMat_eq_fromBlocks (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    X = fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
  (fromBlocks_toBlocks X).symm

lemma eq_fromBlocks_of_isEven {X : Matrix (α ⊕ β) (α ⊕ β) R} (hX : isEven X) :
    X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [hX.1, hX.2]

lemma eq_fromBlocks_of_isOdd {X : Matrix (α ⊕ β) (α ⊕ β) R} (hX : isOdd X) :
    X = fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0 := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [hX.1, hX.2]

theorem superMat_even_add_odd (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    evenPart X + oddPart X = X := by
  unfold evenPart oddPart
  rw [fromBlocks_add]
  simp only [add_zero, zero_add]
  exact fromBlocks_toBlocks X

theorem paritySign_sq :
    (paritySign : Matrix (α ⊕ β) (α ⊕ β) R) * paritySign = 1 := by
  unfold paritySign
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

theorem paritySign_conj_eq (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    paritySign * X * paritySign = evenPart X - oddPart X := by
  unfold paritySign evenPart oddPart
  conv_lhs => rw [superMat_eq_fromBlocks X]
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_sub_eq]
  simp [sub_eq_add_neg]

theorem isEven_mul_isEven {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isEven X) (hY : isEven Y) : isEven (X * Y) := by
  have hmul : X * Y =
      fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁) 0 0 (X.toBlocks₂₂ * Y.toBlocks₂₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isEven hX, eq_fromBlocks_of_isEven hY]
    rw [fromBlocks_multiply]
    simp
  rw [hmul]
  exact ⟨by simp, by simp⟩

theorem isOdd_mul_isOdd {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isOdd X) (hY : isOdd Y) : isEven (X * Y) := by
  have hmul : X * Y =
      fromBlocks (X.toBlocks₁₂ * Y.toBlocks₂₁) 0 0 (X.toBlocks₂₁ * Y.toBlocks₁₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isOdd hX, eq_fromBlocks_of_isOdd hY]
    rw [fromBlocks_multiply]
    simp
  rw [hmul]
  exact ⟨by simp, by simp⟩

theorem isEven_mul_isOdd {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isEven X) (hY : isOdd Y) : isOdd (X * Y) := by
  have hmul : X * Y =
      fromBlocks 0 (X.toBlocks₁₁ * Y.toBlocks₁₂) (X.toBlocks₂₂ * Y.toBlocks₂₁) 0 := by
    conv_lhs => rw [eq_fromBlocks_of_isEven hX, eq_fromBlocks_of_isOdd hY]
    rw [fromBlocks_multiply]
    simp
  rw [hmul]
  exact ⟨by simp, by simp⟩

theorem isOdd_mul_isEven {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isOdd X) (hY : isEven Y) : isOdd (X * Y) := by
  have hmul : X * Y =
      fromBlocks 0 (X.toBlocks₁₂ * Y.toBlocks₂₂) (X.toBlocks₂₁ * Y.toBlocks₁₁) 0 := by
    conv_lhs => rw [eq_fromBlocks_of_isOdd hX, eq_fromBlocks_of_isEven hY]
    rw [fromBlocks_multiply]
    simp
  rw [hmul]
  exact ⟨by simp, by simp⟩

end Z2GradedSupermatrix

-- ============================================================================
-- Section 2: Supertrace and Z₂-Graded Super-Jacobi Identities
-- ============================================================================

section SupertraceAndSuperbracket

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Supertrace of a `(α ⊕ β) × (α ⊕ β)` block matrix: `Tr(X₁₁) - Tr(X₂₂)`. -/
def superTrace [AddCommGroup R] (X : Matrix (α ⊕ β) (α ⊕ β) R) : R :=
  X.toBlocks₁₁.trace - X.toBlocks₂₂.trace

/-- Graded commutator `[X, Y] = X * Y - Y * X`. -/
def superComm [Ring R] (X Y : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  X * Y - Y * X

/-- Graded anticommutator `{X, Y} = X * Y + Y * X`. -/
def superAntiComm [Ring R] (X Y : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  X * Y + Y * X

theorem superTrace_eq_trace_paritySign_mul [Ring R]
    (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    superTrace X = (paritySign * X).trace := by
  unfold superTrace paritySign
  conv_rhs => rw [superMat_eq_fromBlocks X, fromBlocks_multiply]
  rw [trace_fromBlocks_eq]
  simp [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, sub_eq_add_neg]

theorem superTrace_add [AddCommGroup R] (X Y : Matrix (α ⊕ β) (α ⊕ β) R) :
    superTrace (X + Y) = superTrace X + superTrace Y := by
  unfold superTrace
  have h1 : (X + Y).toBlocks₁₁ = X.toBlocks₁₁ + Y.toBlocks₁₁ := by ext i j; rfl
  have h2 : (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := by ext i j; rfl
  rw [h1, h2, trace_add, trace_add]
  abel

theorem superTrace_smul [CommRing R] (c : R) (X : Matrix (α ⊕ β) (α ⊕ β) R) :
    superTrace (c • X) = c * superTrace X := by
  unfold superTrace
  rw [toBlocks₁₁_smul_eq, toBlocks₂₂_smul_eq, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    mul_sub]

theorem superTrace_odd_eq_zero [AddCommGroup R] {X : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : X.toBlocks₁₁ = 0 ∧ X.toBlocks₂₂ = 0) : superTrace X = 0 := by
  unfold superTrace
  rw [hX.1, hX.2, trace_zero, trace_zero, sub_self]

theorem superTrace_mul_even_even [CommRing R] {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isEven X) (hY : isEven Y) :
    superTrace (X * Y) = superTrace (Y * X) := by
  have hXY : X * Y =
      fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁) 0 0 (X.toBlocks₂₂ * Y.toBlocks₂₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isEven hX, eq_fromBlocks_of_isEven hY]
    rw [fromBlocks_multiply]; simp
  have hYX : Y * X =
      fromBlocks (Y.toBlocks₁₁ * X.toBlocks₁₁) 0 0 (Y.toBlocks₂₂ * X.toBlocks₂₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isEven hY, eq_fromBlocks_of_isEven hX]
    rw [fromBlocks_multiply]; simp
  unfold superTrace
  rw [hXY, hYX]
  simp only [toBlocks₁₁_fromBlocks_eq, toBlocks₂₂_fromBlocks_eq]
  rw [trace_mul_comm X.toBlocks₁₁ Y.toBlocks₁₁, trace_mul_comm X.toBlocks₂₂ Y.toBlocks₂₂]

theorem superTrace_mul_odd_odd [CommRing R] {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isOdd X) (hY : isOdd Y) :
    superTrace (X * Y) = - superTrace (Y * X) := by
  have hXY : X * Y =
      fromBlocks (X.toBlocks₁₂ * Y.toBlocks₂₁) 0 0 (X.toBlocks₂₁ * Y.toBlocks₁₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isOdd hX, eq_fromBlocks_of_isOdd hY]
    rw [fromBlocks_multiply]; simp
  have hYX : Y * X =
      fromBlocks (Y.toBlocks₁₂ * X.toBlocks₂₁) 0 0 (Y.toBlocks₂₁ * X.toBlocks₁₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isOdd hY, eq_fromBlocks_of_isOdd hX]
    rw [fromBlocks_multiply]; simp
  unfold superTrace
  rw [hXY, hYX]
  simp only [toBlocks₁₁_fromBlocks_eq, toBlocks₂₂_fromBlocks_eq]
  rw [trace_mul_comm X.toBlocks₁₂ Y.toBlocks₂₁, trace_mul_comm X.toBlocks₂₁ Y.toBlocks₁₂]
  abel

theorem superTrace_comm_even_even [CommRing R] {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isEven X) (hY : isEven Y) :
    superTrace (superComm X Y) = 0 := by
  unfold superComm
  rw [sub_eq_add_neg, superTrace_add]
  have hneg : superTrace (-(Y * X)) = - superTrace (Y * X) := by
    unfold superTrace
    rw [toBlocks₁₁_neg_eq, toBlocks₂₂_neg_eq, trace_neg, trace_neg]
    abel
  rw [hneg, superTrace_mul_even_even hX hY, add_neg_cancel]

theorem superTrace_antiComm_odd_odd [CommRing R] {X Y : Matrix (α ⊕ β) (α ⊕ β) R}
    (hX : isOdd X) (hY : isOdd Y) :
    superTrace (superAntiComm X Y) = 0 := by
  unfold superAntiComm
  rw [superTrace_add, superTrace_mul_odd_odd hX hY, neg_add_cancel]

theorem superJacobi_eee [Ring R] (X Y Z : Matrix (α ⊕ β) (α ⊕ β) R) :
    superComm X (superComm Y Z) + superComm Y (superComm Z X) +
      superComm Z (superComm X Y) = 0 := by
  unfold superComm
  noncomm_ring

theorem superJacobi_eeo [Ring R] (E₁ E₂ X : Matrix (α ⊕ β) (α ⊕ β) R) :
    superComm E₁ (superComm E₂ X) + superComm E₂ (superComm X E₁) +
      superComm X (superComm E₁ E₂) = 0 := by
  unfold superComm
  noncomm_ring

theorem superJacobi_eoo [Ring R] (E X Y : Matrix (α ⊕ β) (α ⊕ β) R) :
    superComm E (superAntiComm X Y) =
      superAntiComm (superComm E X) Y + superAntiComm X (superComm E Y) := by
  unfold superComm superAntiComm
  noncomm_ring

theorem superJacobi_ooo [Ring R] (X Y Z : Matrix (α ⊕ β) (α ⊕ β) R) :
    superComm X (superAntiComm Y Z) + superComm Y (superAntiComm Z X) +
      superComm Z (superAntiComm X Y) = 0 := by
  unfold superComm superAntiComm
  noncomm_ring

end SupertraceAndSuperbracket

-- ============================================================================
-- Section 3: Orthosymplectic Lie Superalgebra osp(m | 2b)
-- ============================================================================

section OrthosymplecticSuperalgebra

variable {R : Type*} [CommRing R]

/-- Canonical `2b × 2b` symplectic form `J = [[0, I], [-I, 0]]`. -/
def sympJ (b : ℕ) : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R :=
  fromBlocks 0 1 (-1) 0

@[simp]
theorem sympJ_transpose (b : ℕ) :
    (sympJ b : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R)ᵀ = -sympJ b := by
  unfold sympJ
  rw [fromBlocks_transpose, fromBlocks_neg]
  simp

@[simp]
theorem sympJ_sq (b : ℕ) :
    (sympJ b : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R) * sympJ b = -1 := by
  unfold sympJ
  rw [fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.neg_apply]

/-- Even Lie-subalgebra predicate for `so(m) × sp(2b)` on diagonal blocks `(A, D)`. -/
def ospEven {m b : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (D : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R) : Prop :=
  Aᵀ + A = 0 ∧ Dᵀ * sympJ b + sympJ b * D = 0

/-- Even orthosymplectic supermatrices `osp(m | 2b)₀`. -/
def isOspEven {m b : ℕ}
    (X : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R) : Prop :=
  isEven X ∧ ospEven X.toBlocks₁₁ X.toBlocks₂₂

/-- Odd orthosymplectic supermatrices `osp(m | 2b)₁`. -/
def isOspOdd {m b : ℕ}
    (X : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R) : Prop :=
  isOdd X ∧ X.toBlocks₁₂ = X.toBlocks₂₁ᵀ * sympJ b

theorem isOspEven_iff_so_and_sp {m b : ℕ}
    (X : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R) :
    isOspEven X ↔
      X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
      X.toBlocks₁₁ᵀ + X.toBlocks₁₁ = 0 ∧
      X.toBlocks₂₂ᵀ * sympJ b + sympJ b * X.toBlocks₂₂ = 0 := by
  unfold isOspEven isEven ospEven
  tauto

theorem isOspEven_comm {m b : ℕ}
    {E₁ E₂ : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R}
    (h1 : isOspEven E₁) (h2 : isOspEven E₂) :
    isOspEven (superComm E₁ E₂) := by
  rcases h1 with ⟨h1even, h1A, h1D⟩
  rcases h2 with ⟨h2even, h2A, h2D⟩
  have hcomm : superComm E₁ E₂ =
      fromBlocks (E₁.toBlocks₁₁ * E₂.toBlocks₁₁ - E₂.toBlocks₁₁ * E₁.toBlocks₁₁) 0 0
        (E₁.toBlocks₂₂ * E₂.toBlocks₂₂ - E₂.toBlocks₂₂ * E₁.toBlocks₂₂) := by
    unfold superComm
    conv_lhs =>
      arg 1; rw [eq_fromBlocks_of_isEven h1even, eq_fromBlocks_of_isEven h2even]
    conv_lhs =>
      arg 2; rw [eq_fromBlocks_of_isEven h2even, eq_fromBlocks_of_isEven h1even]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_sub_eq]
    simp
  rw [hcomm]
  refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
  · simp only [toBlocks₁₁_fromBlocks_eq]
    have h1At : E₁.toBlocks₁₁ᵀ = -E₁.toBlocks₁₁ := eq_neg_of_add_eq_zero_left h1A
    have h2At : E₂.toBlocks₁₁ᵀ = -E₂.toBlocks₁₁ := eq_neg_of_add_eq_zero_left h2A
    rw [transpose_sub, transpose_mul, transpose_mul, h1At, h2At]
    noncomm_ring
  · simp only [toBlocks₂₂_fromBlocks_eq]
    have h1Dt : E₁.toBlocks₂₂ᵀ * sympJ b = -(sympJ b * E₁.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left h1D
    have h2Dt : E₂.toBlocks₂₂ᵀ * sympJ b = -(sympJ b * E₂.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left h2D
    rw [transpose_sub, transpose_mul, transpose_mul, sub_mul]
    calc (E₂.toBlocks₂₂ᵀ * E₁.toBlocks₂₂ᵀ) * sympJ b -
          (E₁.toBlocks₂₂ᵀ * E₂.toBlocks₂₂ᵀ) * sympJ b +
          sympJ b * (E₁.toBlocks₂₂ * E₂.toBlocks₂₂ - E₂.toBlocks₂₂ * E₁.toBlocks₂₂)
        = E₂.toBlocks₂₂ᵀ * (E₁.toBlocks₂₂ᵀ * sympJ b) -
          E₁.toBlocks₂₂ᵀ * (E₂.toBlocks₂₂ᵀ * sympJ b) +
          (sympJ b * E₁.toBlocks₂₂) * E₂.toBlocks₂₂ -
          (sympJ b * E₂.toBlocks₂₂) * E₁.toBlocks₂₂ := by
          simp only [Matrix.mul_assoc, mul_sub]
          abel
      _ = E₂.toBlocks₂₂ᵀ * (-(sympJ b * E₁.toBlocks₂₂)) -
          E₁.toBlocks₂₂ᵀ * (-(sympJ b * E₂.toBlocks₂₂)) +
          (sympJ b * E₁.toBlocks₂₂) * E₂.toBlocks₂₂ -
          (sympJ b * E₂.toBlocks₂₂) * E₁.toBlocks₂₂ := by
          rw [h1Dt, h2Dt]
      _ = -((E₂.toBlocks₂₂ᵀ * sympJ b) * E₁.toBlocks₂₂) +
          (E₁.toBlocks₂₂ᵀ * sympJ b) * E₂.toBlocks₂₂ +
          (sympJ b * E₁.toBlocks₂₂) * E₂.toBlocks₂₂ -
          (sympJ b * E₂.toBlocks₂₂) * E₁.toBlocks₂₂ := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
          abel
      _ = -((-(sympJ b * E₂.toBlocks₂₂)) * E₁.toBlocks₂₂) +
          (-(sympJ b * E₁.toBlocks₂₂)) * E₂.toBlocks₂₂ +
          (sympJ b * E₁.toBlocks₂₂) * E₂.toBlocks₂₂ -
          (sympJ b * E₂.toBlocks₂₂) * E₁.toBlocks₂₂ := by
          rw [h2Dt, h1Dt]
      _ = 0 := by
          simp only [Matrix.neg_mul, neg_neg]
          abel

theorem isOspOdd_comm_even {m b : ℕ}
    {E X : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R}
    (hE : isOspEven E) (hX : isOspOdd X) :
    isOspOdd (superComm E X) := by
  rcases hE with ⟨hEeven, hEA, hED⟩
  rcases hX with ⟨hXodd, hX12⟩
  have hcomm : superComm E X =
      fromBlocks 0 (E.toBlocks₁₁ * X.toBlocks₁₂ - X.toBlocks₁₂ * E.toBlocks₂₂)
        (E.toBlocks₂₂ * X.toBlocks₂₁ - X.toBlocks₂₁ * E.toBlocks₁₁) 0 := by
    unfold superComm
    conv_lhs =>
      arg 1; rw [eq_fromBlocks_of_isEven hEeven, eq_fromBlocks_of_isOdd hXodd]
    conv_lhs =>
      arg 2; rw [eq_fromBlocks_of_isOdd hXodd, eq_fromBlocks_of_isEven hEeven]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_sub_eq]
    simp
  rw [hcomm]
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  simp only [toBlocks₁₂_fromBlocks_eq, toBlocks₂₁_fromBlocks_eq]
  have hEAt : E.toBlocks₁₁ᵀ = -E.toBlocks₁₁ := eq_neg_of_add_eq_zero_left hEA
  have hEDt : E.toBlocks₂₂ᵀ * sympJ b = -(sympJ b * E.toBlocks₂₂) :=
    eq_neg_of_add_eq_zero_left hED
  have hR1 : (E.toBlocks₂₂ * X.toBlocks₂₁ - X.toBlocks₂₁ * E.toBlocks₁₁)ᵀ * sympJ b =
      (X.toBlocks₂₁ᵀ * E.toBlocks₂₂ᵀ - E.toBlocks₁₁ᵀ * X.toBlocks₂₁ᵀ) * sympJ b := by
    rw [transpose_sub, transpose_mul, transpose_mul]
  rw [hX12, hR1, Matrix.sub_mul, hEAt]
  simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
  rw [hEDt]
  simp only [Matrix.mul_neg, sub_eq_add_neg, add_comm]

theorem isOspEven_antiComm_odd {m b : ℕ}
    {X Y : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R}
    (hX : isOspOdd X) (hY : isOspOdd Y) :
    isOspEven (superAntiComm X Y) := by
  rcases hX with ⟨hXodd, hX12⟩
  rcases hY with ⟨hYodd, hY12⟩
  have hanti : superAntiComm X Y =
      fromBlocks (X.toBlocks₁₂ * Y.toBlocks₂₁ + Y.toBlocks₁₂ * X.toBlocks₂₁) 0 0
        (X.toBlocks₂₁ * Y.toBlocks₁₂ + Y.toBlocks₂₁ * X.toBlocks₁₂) := by
    unfold superAntiComm
    conv_lhs =>
      arg 1; rw [eq_fromBlocks_of_isOdd hXodd, eq_fromBlocks_of_isOdd hYodd]
    conv_lhs =>
      arg 2; rw [eq_fromBlocks_of_isOdd hYodd, eq_fromBlocks_of_isOdd hXodd]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp
  rw [hanti]
  refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
  · simp only [toBlocks₁₁_fromBlocks_eq]
    rw [hX12, hY12, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_mul]
    simp only [transpose_transpose, sympJ_transpose, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
    abel
  · simp only [toBlocks₂₂_fromBlocks_eq]
    rw [hX12, hY12, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      add_mul]
    simp only [transpose_transpose, sympJ_transpose, Matrix.neg_mul,
      Matrix.mul_assoc, mul_add]
    abel

theorem two_mul_superTrace_isOspEven {m b : ℕ}
    {E : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R}
    (hE : isOspEven E) : (2 : R) * superTrace E = 0 := by
  rcases hE with ⟨_, hEA, hED⟩
  have htrA : (2 : R) * E.toBlocks₁₁.trace = 0 := by
    have h0 : E.toBlocks₁₁ᵀ.trace + E.toBlocks₁₁.trace = 0 := by
      rw [← trace_add, hEA, trace_zero]
    rw [trace_transpose] at h0
    calc (2 : R) * E.toBlocks₁₁.trace = E.toBlocks₁₁.trace + E.toBlocks₁₁.trace := two_mul _
      _ = 0 := h0
  have htrD : (2 : R) * E.toBlocks₂₂.trace = 0 := by
    have hJ : E.toBlocks₂₂ᵀ * (sympJ b * sympJ b) + sympJ b * E.toBlocks₂₂ * sympJ b = 0 := by
      calc E.toBlocks₂₂ᵀ * (sympJ b * sympJ b) + sympJ b * E.toBlocks₂₂ * sympJ b
          = (E.toBlocks₂₂ᵀ * sympJ b + sympJ b * E.toBlocks₂₂) * sympJ b := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 * sympJ b := by rw [hED]
        _ = 0 := Matrix.zero_mul _
    rw [sympJ_sq, Matrix.mul_neg, Matrix.mul_one] at hJ
    have hDt : E.toBlocks₂₂ᵀ = sympJ b * E.toBlocks₂₂ * sympJ b := by
      calc E.toBlocks₂₂ᵀ
          = E.toBlocks₂₂ᵀ + (-E.toBlocks₂₂ᵀ + sympJ b * E.toBlocks₂₂ * sympJ b) := by
            rw [hJ, add_zero]
        _ = sympJ b * E.toBlocks₂₂ * sympJ b := by abel
    have hnegD : E.toBlocks₂₂.trace = -E.toBlocks₂₂.trace := by
      calc E.toBlocks₂₂.trace
          = E.toBlocks₂₂ᵀ.trace := (trace_transpose _).symm
        _ = (sympJ b * E.toBlocks₂₂ * sympJ b).trace := by rw [hDt]
        _ = (sympJ b * (sympJ b * E.toBlocks₂₂)).trace := by
          rw [trace_mul_comm (sympJ b * E.toBlocks₂₂) (sympJ b)]
        _ = ((sympJ b * sympJ b) * E.toBlocks₂₂).trace := by rw [Matrix.mul_assoc]
        _ = (-E.toBlocks₂₂).trace := by rw [sympJ_sq, Matrix.neg_mul, Matrix.one_mul]
        _ = -E.toBlocks₂₂.trace := trace_neg _
    calc (2 : R) * E.toBlocks₂₂.trace = E.toBlocks₂₂.trace + E.toBlocks₂₂.trace := two_mul _
      _ = E.toBlocks₂₂.trace + (-E.toBlocks₂₂.trace) := by conv_lhs => rhs; rw [hnegD]
      _ = 0 := add_neg_cancel _
  unfold superTrace
  rw [mul_sub, htrA, htrD, sub_zero]

theorem superTrace_isOspEven_zero {m b : ℕ}
    {E : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) ℝ}
    (hE : isOspEven E) : superTrace E = 0 := by
  have h2 := two_mul_superTrace_isOspEven hE
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem superTrace_isOspOdd_zero {m b : ℕ}
    {X : Matrix (Fin m ⊕ (Fin b ⊕ Fin b)) (Fin m ⊕ (Fin b ⊕ Fin b)) R}
    (hX : isOspOdd X) : superTrace X = 0 :=
  superTrace_odd_eq_zero hX.1

/-- Canonical embedding of the fermionic real Nambu algebra `NambuMat n`
(`Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`) into the even upper-left body block
of a `((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b))` supermatrix. -/
def embedFermionicNambu {n b : ℕ} (X : NambuMat n) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b)) ((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b)) ℝ :=
  fromBlocks X 0 0 0

theorem embedFermionicNambu_isEven {n b : ℕ} (X : NambuMat n) :
    isEven (embedFermionicNambu (b := b) X) := by
  unfold isEven embedFermionicNambu
  exact ⟨by simp, by simp⟩

theorem embedFermionicNambu_mul {n b : ℕ} (X Y : NambuMat n) :
    embedFermionicNambu (b := b) (X * Y) =
      embedFermionicNambu (b := b) X * embedFermionicNambu (b := b) Y := by
  unfold embedFermionicNambu
  rw [fromBlocks_multiply]
  simp

theorem frobInner_eq_trace_embedFermionicNambu {n b : ℕ} (A B : NambuMat n) :
    frobInner A B =
      ((embedFermionicNambu (b := b) A)ᵀ * embedFermionicNambu (b := b) B).trace := by
  unfold frobInner embedFermionicNambu
  rw [fromBlocks_transpose, fromBlocks_multiply, trace_fromBlocks_eq]
  simp

theorem superTrace_embedFermionicNambu {n b : ℕ} (X : NambuMat n) :
    superTrace (embedFermionicNambu (b := b) X) = X.trace := by
  unfold superTrace embedFermionicNambu
  simp

end OrthosymplecticSuperalgebra

-- ============================================================================
-- Section 4: Berezinian / Schur-Complement Body Reduction
-- ============================================================================

section BerezinianSchurBodyReduction

section UnipotentRingFactorization

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Ring R]

/-- Left unipotent triangular eliminator `[[I, -B D⁻¹], [0, I]]`. -/
def unipotentL (B : Matrix α β R) (Dinv : Matrix β β R) :
    Matrix (α ⊕ β) (α ⊕ β) R :=
  fromBlocks 1 (-(B * Dinv)) 0 1

/-- Right unipotent triangular eliminator `[[I, 0], [-D⁻¹ C, I]]`. -/
def unipotentR (Dinv : Matrix β β R) (C : Matrix β α R) :
    Matrix (α ⊕ β) (α ⊕ β) R :=
  fromBlocks 1 0 (-(Dinv * C)) 1

/-- Exact unipotent Berezinian/Schur decoupling over any ring `[Ring R]`:
`L * M * R = diag(M₁₁ - M₁₂ * D⁻¹ * M₂₁, M₂₂)`. -/
theorem berezinian_schur_factorization
    (M : Matrix (α ⊕ β) (α ⊕ β) R) (Dinv : Matrix β β R)
    (hDL : Dinv * M.toBlocks₂₂ = 1) (hDR : M.toBlocks₂₂ * Dinv = 1) :
    unipotentL M.toBlocks₁₂ Dinv * M * unipotentR Dinv M.toBlocks₂₁ =
      fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * Dinv * M.toBlocks₂₁) 0 0 M.toBlocks₂₂ := by
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  unfold unipotentL unipotentR
  have hM : M = fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  conv_lhs =>
    arg 1; arg 2; rw [hM]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dinv D, hDL, Matrix.one_mul, sub_eq_add_neg]
    abel
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_assoc, hDL]
    exact add_neg_cancel B
  · simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_one,
      Matrix.mul_neg, ← Matrix.mul_assoc, hDR]
    exact add_neg_cancel C
  · simp

end UnipotentRingFactorization

section FieldBerezinian

variable {α β K : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Field K]

/-- Schur complement of the bottom-right bosonic block `M₂₂`: `M₁₁ - M₁₂ M₂₂⁻¹ M₂₁`. -/
noncomputable def schurComp (M : Matrix (α ⊕ β) (α ⊕ β) K) : Matrix α α K :=
  M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁

/-- Body Berezinian (superdeterminant) on `Matrix (α ⊕ β) (α ⊕ β) K`:
`det(M₁₁ - M₁₂ M₂₂⁻¹ M₂₁) / det(M₂₂)`. -/
noncomputable def blockBerezinian (M : Matrix (α ⊕ β) (α ⊕ β) K) : K :=
  (schurComp M).det / M.toBlocks₂₂.det

theorem blockBerezinian_even {M : Matrix (α ⊕ β) (α ⊕ β) K} (hM : isEven M) :
    blockBerezinian M = M.toBlocks₁₁.det / M.toBlocks₂₂.det := by
  unfold blockBerezinian schurComp
  rw [hM.1, hM.2]
  simp

theorem blockBerezinian_mul_even {M₁ M₂ : Matrix (α ⊕ β) (α ⊕ β) K}
    (h1 : isEven M₁) (h2 : isEven M₂) :
    blockBerezinian (M₁ * M₂) = blockBerezinian M₁ * blockBerezinian M₂ := by
  have h12 : M₁ * M₂ =
      fromBlocks (M₁.toBlocks₁₁ * M₂.toBlocks₁₁) 0 0 (M₁.toBlocks₂₂ * M₂.toBlocks₂₂) := by
    conv_lhs => rw [eq_fromBlocks_of_isEven h1, eq_fromBlocks_of_isEven h2]
    rw [fromBlocks_multiply]; simp
  rw [blockBerezinian_even (isEven_mul_isEven h1 h2)]
  rw [blockBerezinian_even h1, blockBerezinian_even h2]
  rw [h12]
  simp only [toBlocks₁₁_fromBlocks_eq, toBlocks₂₂_fromBlocks_eq, det_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem det_eq_det_schurComp_mul_det {M : Matrix (α ⊕ β) (α ⊕ β) K}
    (hdet : IsUnit M.toBlocks₂₂.det) :
    M.det = (schurComp M).det * M.toBlocks₂₂.det := by
  let _ : Invertible M.toBlocks₂₂ := Matrix.invertibleOfIsUnitDet M.toBlocks₂₂ hdet
  have hinv : ⅟M.toBlocks₂₂ = M.toBlocks₂₂⁻¹ := Matrix.invOf_eq_nonsing_inv M.toBlocks₂₂
  conv_lhs => rw [superMat_eq_fromBlocks M]
  rw [det_fromBlocks₂₂ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂, hinv, mul_comm]
  rfl

end FieldBerezinian

end BerezinianSchurBodyReduction

end InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBodySplit
