/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian

set_option autoImplicit false

/-!
# Z₂-Graded Orthosymplectic Supermatrix & Berezinian Formalization

This module formalizes the finite-dimensional $\mathbb{Z}_2$-graded matrix superalgebra
on `(Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b)` on top of `InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian`:

1. **Block Parity, Supertrace, and Parity Operator**:
   - `OSpMat n b R`: `(2n | 2b)` block supermatrices with even/odd projectors (`evenProj`,
     `oddProj`), grading involution `parityOp := fromBlocks 1 0 0 (-1)`, `bodyPart`, `oddPart`,
     and supertrace `supertrace M := M.toBlocks₁₁.trace - M.toBlocks₂₂.trace = Tr(parityOp * M)`.
   - Vanishing of `supertrace` on odd matrices (`supertrace_odd_eq_zero`), even commutators
     (`supertrace_comm_even_zero`), and odd anticommutators (`supertrace_anticomm_odd_zero`).

2. **Homogeneous Z₂-Graded Superbracket & Super-Jacobi Identity**:
   - `superBracket p q X Y := if p && q then X * Y + Y * X else X * Y - Y * X`.
   - Graded antisymmetry (`superBracket_graded_antisymm`), parity closure (`superBracket_grade_closure`),
     supertrace vanishing (`supertrace_superBracket_zero`), and full 8-sector super-Jacobi
     identity (`superBracket_jacobi`).

3. **Orthosymplectic Lie Superalgebra `osp(2n|2b)` Closure**:
   - Split symmetric orthogonal form `ospSymForm n := fromBlocks 0 1 1 0` and standard
     symplectic form `ospSympForm b := fromBlocks 0 1 (-1) 0`.
   - Even/odd sectors `IsOSpEven` and `IsOSpOdd` closed under `[even, even] ⊆ even`
     (`isOSpEven_comm`), `[even, odd] ⊆ odd` (`isOSpOdd_comm_even_odd`), and
     `{odd, odd} ⊆ even` (`isOSpEven_anticomm_odd`), with `supertrace X = 0` on `IsOSpEven`.

4. **Berezinian Body/Odd Split & UL Factorization (over `ℝ`)**:
   - Schur complement `schurCompl M Dinv := M₁₁ - M₁₂ Dinv M₂₁` and Berezinian ratio
     `berezinianRatio M Dinv := det(schurCompl M Dinv) / det(M₂₂)`.
   - Block UL factorization `ospMat_ul_factorization`, body reduction `berezinianRatio_body_eq`,
     multiplicativity on body matrices (`berezinianRatio_body_mul`), and unipotent normalization
     (`berezinianRatio_unipotent_upper_one`, `berezinianRatio_unipotent_lower_one`), contrasted
     with ordinary block determinant `det_bodyPart`.

5. **Embedding of `NambuMat n` and Metriplectic Connection**:
   - `embedNambu b A := fromBlocks A 0 0 0` lifts `NambuMat n` from `SuperMetriplecticGrassmannian`
     into the fermion-even `0|0` body sector, matching `superBracket false false` to `[A, B]` and
     `liePoisson R A B` to `supertrace (embedNambu b R * superBracket false false ...)`.
-/

namespace InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

open Matrix
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.SuperGrassmannian

/-! ## Section 1: Z₂-Graded Supermatrix Blocks & Supertrace -/

section SupermatrixBlocks

/-- Real or ring-valued `(2n | 2b) × (2n | 2b)` supermatrix space partitioned into
even (`Fin n ⊕ Fin n`) and odd (`Fin b ⊕ Fin b`) sectors. -/
abbrev OSpMat (n b : ℕ) (R : Type*) :=
  Matrix ((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b)) ((Fin n ⊕ Fin n) ⊕ (Fin b ⊕ Fin b)) R

/-- Projector onto the fermion/even subspace (`Fin n ⊕ Fin n`). -/
def evenProj (n b : ℕ) (R : Type*) [Zero R] [One R] : OSpMat n b R :=
  Matrix.fromBlocks 1 0 0 0

/-- Projector onto the boson/odd subspace (`Fin b ⊕ Fin b`). -/
def oddProj (n b : ℕ) (R : Type*) [Zero R] [One R] : OSpMat n b R :=
  Matrix.fromBlocks 0 0 0 1

/-- $\mathbb{Z}_2$-grading parity involution `diag(I_{2n}, -I_{2b})`. -/
def parityOp (n b : ℕ) (R : Type*) [Ring R] : OSpMat n b R :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Diagonal (even/body) Peirce block of a supermatrix. -/
def bodyPart {n b : ℕ} {R : Type*} [Zero R] (M : OSpMat n b R) : OSpMat n b R :=
  Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂

/-- Off-diagonal (odd/soul) Peirce block of a supermatrix. -/
def oddPart {n b : ℕ} {R : Type*} [Zero R] (M : OSpMat n b R) : OSpMat n b R :=
  Matrix.fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0

/-- A supermatrix is even (degree `0`) when both off-diagonal blocks vanish. -/
def IsEvenSuperMat {n b : ℕ} {R : Type*} [Zero R] (M : OSpMat n b R) : Prop :=
  M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0

/-- A supermatrix is odd (degree `1`) when both diagonal blocks vanish. -/
def IsOddSuperMat {n b : ℕ} {R : Type*} [Zero R] (M : OSpMat n b R) : Prop :=
  M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0

/-- Parity predicate selecting even (`false`) or odd (`true`) supermatrices. -/
def IsHomogeneous {n b : ℕ} {R : Type*} [Zero R] (p : Bool) (M : OSpMat n b R) : Prop :=
  if p then IsOddSuperMat M else IsEvenSuperMat M

/-- Supertrace `STr(M) = Tr(M₁₁) - Tr(M₂₂)`. -/
def supertrace {n b : ℕ} {R : Type*} [AddCommGroup R] (M : OSpMat n b R) : R :=
  M.toBlocks₁₁.trace - M.toBlocks₂₂.trace

theorem trace_fromBlocks {l m : Type*} [Fintype l] [Fintype m] {R : Type*} [AddCommMonoid R]
    (A : Matrix l l R) (B : Matrix l m R) (C : Matrix m l R) (D : Matrix m m R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  unfold Matrix.trace Matrix.diag
  simpa only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂] using
    Fintype.sum_sum_type fun i : l ⊕ m => (Matrix.fromBlocks A B C D) i i

theorem trace_ospMat {n b : ℕ} {R : Type*} [AddCommMonoid R] (M : OSpMat n b R) :
    M.trace = M.toBlocks₁₁.trace + M.toBlocks₂₂.trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  exact trace_fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂

theorem ospMat_body_add_odd {n b : ℕ} {R : Type*} [AddMonoid R] (M : OSpMat n b R) :
    M = bodyPart M + oddPart M := by
  unfold bodyPart oddPart
  rw [Matrix.fromBlocks_add, add_zero, zero_add, zero_add, add_zero, Matrix.fromBlocks_toBlocks]

theorem evenProj_add_oddProj (n b : ℕ) (R : Type*) [AddMonoidWithOne R] :
    evenProj n b R + oddProj n b R = 1 := by
  unfold evenProj oddProj
  rw [Matrix.fromBlocks_add, add_zero, zero_add, add_zero, zero_add, Matrix.fromBlocks_one]

theorem parityOp_eq_evenProj_sub_oddProj (n b : ℕ) (R : Type*) [Ring R] :
    parityOp n b R = evenProj n b R - oddProj n b R := by
  unfold parityOp evenProj oddProj
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [neg_zero, add_zero, zero_add]

theorem parityOp_sq (n b : ℕ) (R : Type*) [Ring R] :
    parityOp n b R * parityOp n b R = 1 := by
  unfold parityOp
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg,
    neg_zero, neg_neg, add_zero, zero_add, Matrix.fromBlocks_one]

theorem supertrace_eq_trace_parityOp_mul {n b : ℕ} {R : Type*} [Ring R] (M : OSpMat n b R) :
    supertrace M = (parityOp n b R * M).trace := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
  unfold parityOp supertrace
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
    Matrix.trace_neg, sub_eq_add_neg]

theorem supertrace_add {n b : ℕ} {R : Type*} [Ring R] (X Y : OSpMat n b R) :
    supertrace (X + Y) = supertrace X + supertrace Y := by
  simp only [supertrace_eq_trace_parityOp_mul, Matrix.mul_add, Matrix.trace_add]

theorem supertrace_neg {n b : ℕ} {R : Type*} [Ring R] (X : OSpMat n b R) :
    supertrace (-X) = -supertrace X := by
  simp only [supertrace_eq_trace_parityOp_mul, Matrix.mul_neg, Matrix.trace_neg]

theorem supertrace_smul {n b : ℕ} {R : Type*} [CommRing R] (c : R) (X : OSpMat n b R) :
    supertrace (c • X) = c * supertrace X := by
  simp only [supertrace_eq_trace_parityOp_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem supertrace_odd_eq_zero {n b : ℕ} {R : Type*} [Ring R] {M : OSpMat n b R}
    (hodd : IsOddSuperMat M) :
    supertrace M = 0 := by
  unfold supertrace
  rw [hodd.1, hodd.2, Matrix.trace_zero, Matrix.trace_zero, sub_self]

theorem supertrace_comm_even_zero {n b : ℕ} {R : Type*} [CommRing R] {X Y : OSpMat n b R}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) :
    supertrace (X * Y - Y * X) = 0 := by
  rw [supertrace_eq_trace_parityOp_mul, Matrix.mul_sub, Matrix.trace_sub]
  have hXY : parityOp n b R * (X * Y) =
      Matrix.fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁) 0 0 (-(X.toBlocks₂₂ * Y.toBlocks₂₂)) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1, hX.2, hY.1, hY.2]
    unfold parityOp
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  have hYX : parityOp n b R * (Y * X) =
      Matrix.fromBlocks (Y.toBlocks₁₁ * X.toBlocks₁₁) 0 0 (-(Y.toBlocks₂₂ * X.toBlocks₂₂)) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1, hX.2, hY.1, hY.2]
    unfold parityOp
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  rw [hXY, hYX, trace_fromBlocks, trace_fromBlocks]
  rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm X.toBlocks₁₁ Y.toBlocks₁₁,
    Matrix.trace_mul_comm X.toBlocks₂₂ Y.toBlocks₂₂, sub_self]

/-- **Supertrace Anticommutator Vanishing**: For two odd supermatrices `X, Y`, their
anticommutator `X * Y + Y * X` has strictly zero supertrace because the fermionic and
bosonic trace swaps cancel with opposite signs. -/
theorem supertrace_anticomm_odd_zero {n b : ℕ} {R : Type*} [CommRing R] {X Y : OSpMat n b R}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) :
    supertrace (X * Y + Y * X) = 0 := by
  rw [supertrace_eq_trace_parityOp_mul, Matrix.mul_add, Matrix.trace_add]
  have hXY : parityOp n b R * (X * Y) =
      Matrix.fromBlocks (X.toBlocks₁₂ * Y.toBlocks₂₁) 0 0 (-(X.toBlocks₂₁ * Y.toBlocks₁₂)) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1, hX.2, hY.1, hY.2]
    unfold parityOp
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  have hYX : parityOp n b R * (Y * X) =
      Matrix.fromBlocks (Y.toBlocks₁₂ * X.toBlocks₂₁) 0 0 (-(Y.toBlocks₂₁ * X.toBlocks₁₂)) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1, hX.2, hY.1, hY.2]
    unfold parityOp
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  rw [hXY, hYX, trace_fromBlocks, trace_fromBlocks]
  rw [Matrix.trace_neg, Matrix.trace_neg,
    Matrix.trace_mul_comm X.toBlocks₁₂ Y.toBlocks₂₁,
    Matrix.trace_mul_comm Y.toBlocks₁₂ X.toBlocks₂₁]
  abel

end SupermatrixBlocks

/-! ## Section 2: Homogeneous Z₂-Graded Superbracket & Super-Jacobi -/

section SuperBracket

/-- $\mathbb{Z}_2$-graded superbracket `[X, Y]_s`: anticommutator `X * Y + Y * X` when both
`p` and `q` are odd (`true`), and commutator `X * Y - Y * X` otherwise. -/
def superBracket {n b : ℕ} {R : Type*} [Ring R] (p q : Bool) (X Y : OSpMat n b R) :
    OSpMat n b R :=
  if p && q then X * Y + Y * X else X * Y - Y * X

/-- Koszul sign `(-1)^{p q}` encoded for boolean parities `p, q : Bool`. -/
def koszulSign (R : Type*) [Ring R] (p q : Bool) : R :=
  if p && q then -1 else 1

theorem superBracket_graded_antisymm {n b : ℕ} {R : Type*} [Ring R]
    (p q : Bool) (X Y : OSpMat n b R) :
    superBracket p q X Y =
      if p && q then superBracket q p Y X else -superBracket q p Y X := by
  cases p <;> cases q <;> simp [superBracket, add_comm, neg_sub]

theorem superBracket_grade_closure {n b : ℕ} {R : Type*} [Ring R]
    {p q : Bool} {X Y : OSpMat n b R}
    (hX : IsHomogeneous p X) (hY : IsHomogeneous q Y) :
    IsHomogeneous (xor p q) (superBracket p q X Y) := by
  cases p <;> cases q
  · dsimp [IsHomogeneous, superBracket, IsEvenSuperMat] at hX hY ⊢
    have hmat : X * Y - Y * X =
        Matrix.fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁ - Y.toBlocks₁₁ * X.toBlocks₁₁)
          0 0 (X.toBlocks₂₂ * Y.toBlocks₂₂ - Y.toBlocks₂₂ * X.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
      rw [hX.1, hX.2, hY.1, hY.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, sub_eq_add_neg]
    rw [hmat, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
    exact ⟨rfl, rfl⟩
  · dsimp [IsHomogeneous, superBracket, IsEvenSuperMat, IsOddSuperMat] at hX hY ⊢
    have hmat : X * Y - Y * X =
        Matrix.fromBlocks 0 (X.toBlocks₁₁ * Y.toBlocks₁₂ - Y.toBlocks₁₂ * X.toBlocks₂₂)
          (X.toBlocks₂₂ * Y.toBlocks₂₁ - Y.toBlocks₂₁ * X.toBlocks₁₁) 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
      rw [hX.1, hX.2, hY.1, hY.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, sub_eq_add_neg]
    rw [hmat, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
    exact ⟨rfl, rfl⟩
  · dsimp [IsHomogeneous, superBracket, IsOddSuperMat, IsEvenSuperMat] at hX hY ⊢
    have hmat : X * Y - Y * X =
        Matrix.fromBlocks 0 (X.toBlocks₁₂ * Y.toBlocks₂₂ - Y.toBlocks₁₁ * X.toBlocks₁₂)
          (X.toBlocks₂₁ * Y.toBlocks₁₁ - Y.toBlocks₂₂ * X.toBlocks₂₁) 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
      rw [hX.1, hX.2, hY.1, hY.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, sub_eq_add_neg]
    rw [hmat, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
    exact ⟨rfl, rfl⟩
  · dsimp [IsHomogeneous, superBracket, IsOddSuperMat, IsEvenSuperMat] at hX hY ⊢
    have hmat : X * Y + Y * X =
        Matrix.fromBlocks (X.toBlocks₁₂ * Y.toBlocks₂₁ + Y.toBlocks₁₂ * X.toBlocks₂₁)
          0 0 (X.toBlocks₂₁ * Y.toBlocks₁₂ + Y.toBlocks₂₁ * X.toBlocks₁₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
      rw [hX.1, hX.2, hY.1, hY.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hmat, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
    exact ⟨rfl, rfl⟩

theorem supertrace_superBracket_zero {n b : ℕ} {R : Type*} [CommRing R]
    {p q : Bool} {X Y : OSpMat n b R}
    (hX : IsHomogeneous p X) (hY : IsHomogeneous q Y) :
    supertrace (superBracket p q X Y) = 0 := by
  cases p <;> cases q
  · exact supertrace_comm_even_zero hX hY
  · exact supertrace_odd_eq_zero (superBracket_grade_closure (p := false) (q := true) hX hY)
  · exact supertrace_odd_eq_zero (superBracket_grade_closure (p := true) (q := false) hX hY)
  · exact supertrace_anticomm_odd_zero hX hY

/-- **Z₂-Graded Super-Jacobi Identity** across all 8 parity sectors `(p, q, r)`:
`[X, [Y, Z]] = [[X, Y], Z] + (-1)^{pq} [Y, [X, Z]]`. -/
theorem superBracket_jacobi {n b : ℕ} {R : Type*} [Ring R]
    (p q r : Bool) (X Y Z : OSpMat n b R) :
    superBracket p (xor q r) X (superBracket q r Y Z) =
      superBracket (xor p q) r (superBracket p q X Y) Z +
        (if p && q then -superBracket q (xor p r) Y (superBracket p r X Z)
         else superBracket q (xor p r) Y (superBracket p r X Z)) := by
  cases p <;> cases q <;> cases r <;>
    simp [superBracket] <;>
    noncomm_ring

end SuperBracket

/-! ## Section 3: Orthosymplectic Form & `osp(2n|2b)` Closure -/

section OrthosymplecticSubalgebra

/-- Split symmetric orthogonal bilinear form `Σ_n = [[0, I_n], [I_n, 0]]` on `Fin n ⊕ Fin n`. -/
def ospSymForm (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks 0 1 1 0

/-- Standard skew-symmetric symplectic form `Ω_b = [[0, I_b], [-I_b, 0]]` on `Fin b ⊕ Fin b`. -/
def ospSympForm (b : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) R :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem ospSymForm_transpose (n : ℕ) (R : Type*) [Ring R] :
    (ospSymForm n R)ᵀ = ospSymForm n R := by
  unfold ospSymForm
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]

theorem ospSymForm_sq (n : ℕ) (R : Type*) [Ring R] :
    ospSymForm n R * ospSymForm n R = 1 := by
  unfold ospSymForm
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add,
    Matrix.fromBlocks_one]

theorem ospSympForm_transpose (b : ℕ) (R : Type*) [Ring R] :
    (ospSympForm b R)ᵀ = -ospSympForm b R := by
  unfold ospSympForm
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_one, neg_zero, neg_neg]

theorem ospSympForm_sq (b : ℕ) (R : Type*) [Ring R] :
    ospSympForm b R * ospSympForm b R = -1 := by
  unfold ospSympForm
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    neg_zero, add_zero, zero_add]

/-- Even Lie superalgebra sector $\mathfrak{osp}(2n|2b)_0$: block-diagonal pairs `(A, D)`
preserving `Σ_n` orthogonally (`Aᵀ Σ + Σ A = 0`) and `Ω_b` symplectically (`Dᵀ Ω + Ω D = 0`). -/
def IsOSpEven {n b : ℕ} {R : Type*} [Ring R] (X : OSpMat n b R) : Prop :=
  IsEvenSuperMat X ∧
    X.toBlocks₁₁ᵀ * ospSymForm n R + ospSymForm n R * X.toBlocks₁₁ = 0 ∧
    X.toBlocks₂₂ᵀ * ospSympForm b R + ospSympForm b R * X.toBlocks₂₂ = 0

/-- Odd Lie superalgebra sector $\mathfrak{osp}(2n|2b)_1$: off-diagonal pairs `(B, C)` coupled
by `Cᵀ Ω_b = Σ_n B` and `Ω_b C = - Bᵀ Σ_n`. -/
def IsOSpOdd {n b : ℕ} {R : Type*} [Ring R] (Y : OSpMat n b R) : Prop :=
  IsOddSuperMat Y ∧
    Y.toBlocks₂₁ᵀ * ospSympForm b R = ospSymForm n R * Y.toBlocks₁₂ ∧
    ospSympForm b R * Y.toBlocks₂₁ = -(Y.toBlocks₁₂ᵀ * ospSymForm n R)

/-- Closure `[even, even] ⊆ even` in $\mathfrak{osp}(2n|2b)$. -/
theorem isOSpEven_comm {n b : ℕ} {R : Type*} [CommRing R] {X₁ X₂ : OSpMat n b R}
    (h₁ : IsOSpEven X₁) (h₂ : IsOSpEven X₂) :
    IsOSpEven (superBracket false false X₁ X₂) := by
  have hev : IsEvenSuperMat (superBracket false false X₁ X₂) :=
    superBracket_grade_closure (p := false) (q := false) h₁.1 h₂.1
  have h11 : (superBracket false false X₁ X₂).toBlocks₁₁ =
      X₁.toBlocks₁₁ * X₂.toBlocks₁₁ - X₂.toBlocks₁₁ * X₁.toBlocks₁₁ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X₁, ← Matrix.fromBlocks_toBlocks X₂]
    rw [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, add_zero, toBlocks_fromBlocks₁₁, sub_eq_add_neg]
  have h22 : (superBracket false false X₁ X₂).toBlocks₂₂ =
      X₁.toBlocks₂₂ * X₂.toBlocks₂₂ - X₂.toBlocks₂₂ * X₁.toBlocks₂₂ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X₁, ← Matrix.fromBlocks_toBlocks X₂]
    rw [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, zero_add, toBlocks_fromBlocks₂₂, sub_eq_add_neg]
  refine ⟨hev, ?_, ?_⟩
  · have hA₁ : X₁.toBlocks₁₁ᵀ * ospSymForm n R = -(ospSymForm n R * X₁.toBlocks₁₁) :=
      eq_neg_of_add_eq_zero_left h₁.2.1
    have hA₂ : X₂.toBlocks₁₁ᵀ * ospSymForm n R = -(ospSymForm n R * X₂.toBlocks₁₁) :=
      eq_neg_of_add_eq_zero_left h₂.2.1
    rw [h11, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub]
    calc
      (X₂.toBlocks₁₁ᵀ * X₁.toBlocks₁₁ᵀ * ospSymForm n R -
          X₁.toBlocks₁₁ᵀ * X₂.toBlocks₁₁ᵀ * ospSymForm n R) +
        (ospSymForm n R * (X₁.toBlocks₁₁ * X₂.toBlocks₁₁) -
          ospSymForm n R * (X₂.toBlocks₁₁ * X₁.toBlocks₁₁))
          = X₂.toBlocks₁₁ᵀ * (X₁.toBlocks₁₁ᵀ * ospSymForm n R) -
              X₁.toBlocks₁₁ᵀ * (X₂.toBlocks₁₁ᵀ * ospSymForm n R) +
              (ospSymForm n R * X₁.toBlocks₁₁ * X₂.toBlocks₁₁ -
                ospSymForm n R * X₂.toBlocks₁₁ * X₁.toBlocks₁₁) := by
            simp only [Matrix.mul_assoc]
      _ = X₂.toBlocks₁₁ᵀ * (-(ospSymForm n R * X₁.toBlocks₁₁)) -
            X₁.toBlocks₁₁ᵀ * (-(ospSymForm n R * X₂.toBlocks₁₁)) +
            (ospSymForm n R * X₁.toBlocks₁₁ * X₂.toBlocks₁₁ -
              ospSymForm n R * X₂.toBlocks₁₁ * X₁.toBlocks₁₁) := by
            rw [hA₁, hA₂]
      _ = -(X₂.toBlocks₁₁ᵀ * ospSymForm n R) * X₁.toBlocks₁₁ +
            (X₁.toBlocks₁₁ᵀ * ospSymForm n R) * X₂.toBlocks₁₁ +
            (ospSymForm n R * X₁.toBlocks₁₁ * X₂.toBlocks₁₁ -
              ospSymForm n R * X₂.toBlocks₁₁ * X₁.toBlocks₁₁) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
      _ = (ospSymForm n R * X₂.toBlocks₁₁) * X₁.toBlocks₁₁ -
            (ospSymForm n R * X₁.toBlocks₁₁) * X₂.toBlocks₁₁ +
            (ospSymForm n R * X₁.toBlocks₁₁ * X₂.toBlocks₁₁ -
              ospSymForm n R * X₂.toBlocks₁₁ * X₁.toBlocks₁₁) := by
            rw [hA₁, hA₂]
            simp only [Matrix.neg_mul, neg_neg, sub_eq_add_neg]
      _ = 0 := by
            simp only [Matrix.mul_assoc]
            abel
  · have hD₁ : X₁.toBlocks₂₂ᵀ * ospSympForm b R = -(ospSympForm b R * X₁.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left h₁.2.2
    have hD₂ : X₂.toBlocks₂₂ᵀ * ospSympForm b R = -(ospSympForm b R * X₂.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left h₂.2.2
    rw [h22, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub]
    calc
      (X₂.toBlocks₂₂ᵀ * X₁.toBlocks₂₂ᵀ * ospSympForm b R -
          X₁.toBlocks₂₂ᵀ * X₂.toBlocks₂₂ᵀ * ospSympForm b R) +
        (ospSympForm b R * (X₁.toBlocks₂₂ * X₂.toBlocks₂₂) -
          ospSympForm b R * (X₂.toBlocks₂₂ * X₁.toBlocks₂₂))
          = X₂.toBlocks₂₂ᵀ * (X₁.toBlocks₂₂ᵀ * ospSympForm b R) -
              X₁.toBlocks₂₂ᵀ * (X₂.toBlocks₂₂ᵀ * ospSympForm b R) +
              (ospSympForm b R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
                ospSympForm b R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by
            simp only [Matrix.mul_assoc]
      _ = X₂.toBlocks₂₂ᵀ * (-(ospSympForm b R * X₁.toBlocks₂₂)) -
            X₁.toBlocks₂₂ᵀ * (-(ospSympForm b R * X₂.toBlocks₂₂)) +
            (ospSympForm b R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
              ospSympForm b R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by
            rw [hD₁, hD₂]
      _ = -(X₂.toBlocks₂₂ᵀ * ospSympForm b R) * X₁.toBlocks₂₂ +
            (X₁.toBlocks₂₂ᵀ * ospSympForm b R) * X₂.toBlocks₂₂ +
            (ospSympForm b R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
              ospSympForm b R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
      _ = (ospSympForm b R * X₂.toBlocks₂₂) * X₁.toBlocks₂₂ -
            (ospSympForm b R * X₁.toBlocks₂₂) * X₂.toBlocks₂₂ +
            (ospSympForm b R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
              ospSympForm b R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by
            rw [hD₁, hD₂]
            simp only [Matrix.neg_mul, neg_neg, sub_eq_add_neg]
      _ = 0 := by
            simp only [Matrix.mul_assoc]
            abel

/-- Closure `[even, odd] ⊆ odd` in $\mathfrak{osp}(2n|2b)$. -/
theorem isOSpOdd_comm_even_odd {n b : ℕ} {R : Type*} [CommRing R] {X Y : OSpMat n b R}
    (hX : IsOSpEven X) (hY : IsOSpOdd Y) :
    IsOSpOdd (superBracket false true X Y) := by
  have hodd : IsOddSuperMat (superBracket false true X Y) :=
    superBracket_grade_closure (p := false) (q := true) hX.1 hY.1
  have h12 : (superBracket false true X Y).toBlocks₁₂ =
      X.toBlocks₁₁ * Y.toBlocks₁₂ - Y.toBlocks₁₂ * X.toBlocks₂₂ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1.1, hX.1.2, hY.1.1, hY.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, toBlocks_fromBlocks₁₂,
      sub_eq_add_neg]
  have h21 : (superBracket false true X Y).toBlocks₂₁ =
      X.toBlocks₂₂ * Y.toBlocks₂₁ - Y.toBlocks₂₁ * X.toBlocks₁₁ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1.1, hX.1.2, hY.1.1, hY.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      sub_eq_add_neg]
  have hA : X.toBlocks₁₁ᵀ * ospSymForm n R = -(ospSymForm n R * X.toBlocks₁₁) :=
    eq_neg_of_add_eq_zero_left hX.2.1
  have hD : X.toBlocks₂₂ᵀ * ospSympForm b R = -(ospSympForm b R * X.toBlocks₂₂) :=
    eq_neg_of_add_eq_zero_left hX.2.2
  have hDo : ospSympForm b R * X.toBlocks₂₂ = -(X.toBlocks₂₂ᵀ * ospSympForm b R) := by
    rw [hD, neg_neg]
  refine ⟨hodd, ?_, ?_⟩
  · rw [h21, h12, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub]
    calc
      Y.toBlocks₂₁ᵀ * X.toBlocks₂₂ᵀ * ospSympForm b R -
          X.toBlocks₁₁ᵀ * Y.toBlocks₂₁ᵀ * ospSympForm b R
          = Y.toBlocks₂₁ᵀ * (X.toBlocks₂₂ᵀ * ospSympForm b R) -
              X.toBlocks₁₁ᵀ * (Y.toBlocks₂₁ᵀ * ospSympForm b R) := by
            simp only [Matrix.mul_assoc]
      _ = Y.toBlocks₂₁ᵀ * (-(ospSympForm b R * X.toBlocks₂₂)) -
              X.toBlocks₁₁ᵀ * (ospSymForm n R * Y.toBlocks₁₂) := by
            rw [hD, hY.2.1]
      _ = -((Y.toBlocks₂₁ᵀ * ospSympForm b R) * X.toBlocks₂₂) -
              (X.toBlocks₁₁ᵀ * ospSymForm n R) * Y.toBlocks₁₂ := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((ospSymForm n R * Y.toBlocks₁₂) * X.toBlocks₂₂) -
              (-(ospSymForm n R * X.toBlocks₁₁)) * Y.toBlocks₁₂ := by
            rw [hY.2.1, hA]
      _ = ospSymForm n R * (X.toBlocks₁₁ * Y.toBlocks₁₂) -
              ospSymForm n R * (Y.toBlocks₁₂ * X.toBlocks₂₂) := by
            simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
            abel
  · rw [h21, h12, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.sub_mul]
    calc
      ospSympForm b R * (X.toBlocks₂₂ * Y.toBlocks₂₁) -
          ospSympForm b R * (Y.toBlocks₂₁ * X.toBlocks₁₁)
          = (ospSympForm b R * X.toBlocks₂₂) * Y.toBlocks₂₁ -
              (ospSympForm b R * Y.toBlocks₂₁) * X.toBlocks₁₁ := by
            simp only [Matrix.mul_assoc]
      _ = (-(X.toBlocks₂₂ᵀ * ospSympForm b R)) * Y.toBlocks₂₁ -
              (-(Y.toBlocks₁₂ᵀ * ospSymForm n R)) * X.toBlocks₁₁ := by
            rw [hDo, hY.2.2]
      _ = -X.toBlocks₂₂ᵀ * (ospSympForm b R * Y.toBlocks₂₁) +
              Y.toBlocks₁₂ᵀ * (ospSymForm n R * X.toBlocks₁₁) := by
            simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
      _ = -X.toBlocks₂₂ᵀ * (-(Y.toBlocks₁₂ᵀ * ospSymForm n R)) +
              Y.toBlocks₁₂ᵀ * (-(X.toBlocks₁₁ᵀ * ospSymForm n R)) := by
            have hAo : ospSymForm n R * X.toBlocks₁₁ = -(X.toBlocks₁₁ᵀ * ospSymForm n R) := by
              rw [hA, neg_neg]
            rw [hY.2.2, hAo]
      _ = -(Y.toBlocks₁₂ᵀ * X.toBlocks₁₁ᵀ * ospSymForm n R -
              X.toBlocks₂₂ᵀ * Y.toBlocks₁₂ᵀ * ospSymForm n R) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
            abel

/-- Closure `{odd, odd} ⊆ even` in $\mathfrak{osp}(2n|2b)$. -/
theorem isOSpEven_anticomm_odd {n b : ℕ} {R : Type*} [CommRing R] {Y₁ Y₂ : OSpMat n b R}
    (h₁ : IsOSpOdd Y₁) (h₂ : IsOSpOdd Y₂) :
    IsOSpEven (superBracket true true Y₁ Y₂) := by
  have hev : IsEvenSuperMat (superBracket true true Y₁ Y₂) :=
    superBracket_grade_closure (p := true) (q := true) h₁.1 h₂.1
  have h11 : (superBracket true true Y₁ Y₂).toBlocks₁₁ =
      Y₁.toBlocks₁₂ * Y₂.toBlocks₂₁ + Y₂.toBlocks₁₂ * Y₁.toBlocks₂₁ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y₁, ← Matrix.fromBlocks_toBlocks Y₂]
    rw [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp only [Matrix.zero_mul, zero_add, toBlocks_fromBlocks₁₁]
  have h22 : (superBracket true true Y₁ Y₂).toBlocks₂₂ =
      Y₁.toBlocks₂₁ * Y₂.toBlocks₁₂ + Y₂.toBlocks₂₁ * Y₁.toBlocks₁₂ := by
    dsimp [superBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y₁, ← Matrix.fromBlocks_toBlocks Y₂]
    rw [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, add_zero, toBlocks_fromBlocks₂₂]
  have hB₁ : Y₁.toBlocks₁₂ᵀ * ospSymForm n R = -(ospSympForm b R * Y₁.toBlocks₂₁) := by
    rw [h₁.2.2, neg_neg]
  have hB₂ : Y₂.toBlocks₁₂ᵀ * ospSymForm n R = -(ospSympForm b R * Y₂.toBlocks₂₁) := by
    rw [h₂.2.2, neg_neg]
  refine ⟨hev, ?_, ?_⟩
  · rw [h11, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add]
    calc
      (Y₂.toBlocks₂₁ᵀ * Y₁.toBlocks₁₂ᵀ * ospSymForm n R +
          Y₁.toBlocks₂₁ᵀ * Y₂.toBlocks₁₂ᵀ * ospSymForm n R) +
        (ospSymForm n R * (Y₁.toBlocks₁₂ * Y₂.toBlocks₂₁) +
          ospSymForm n R * (Y₂.toBlocks₁₂ * Y₁.toBlocks₂₁))
          = Y₂.toBlocks₂₁ᵀ * (Y₁.toBlocks₁₂ᵀ * ospSymForm n R) +
              Y₁.toBlocks₂₁ᵀ * (Y₂.toBlocks₁₂ᵀ * ospSymForm n R) +
              ((ospSymForm n R * Y₁.toBlocks₁₂) * Y₂.toBlocks₂₁ +
                (ospSymForm n R * Y₂.toBlocks₁₂) * Y₁.toBlocks₂₁) := by
            simp only [Matrix.mul_assoc]
      _ = -(Y₂.toBlocks₂₁ᵀ * ospSympForm b R) * Y₁.toBlocks₂₁ -
              (Y₁.toBlocks₂₁ᵀ * ospSympForm b R) * Y₂.toBlocks₂₁ +
              ((ospSymForm n R * Y₁.toBlocks₁₂) * Y₂.toBlocks₂₁ +
                (ospSymForm n R * Y₂.toBlocks₁₂) * Y₁.toBlocks₂₁) := by
            rw [hB₁, hB₂]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = -(ospSymForm n R * Y₂.toBlocks₁₂) * Y₁.toBlocks₂₁ -
              (ospSymForm n R * Y₁.toBlocks₁₂) * Y₂.toBlocks₂₁ +
              ((ospSymForm n R * Y₁.toBlocks₁₂) * Y₂.toBlocks₂₁ +
                (ospSymForm n R * Y₂.toBlocks₁₂) * Y₁.toBlocks₂₁) := by
            rw [h₂.2.1, h₁.2.1]
      _ = 0 := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
            abel
  · rw [h22, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add]
    calc
      (Y₂.toBlocks₁₂ᵀ * Y₁.toBlocks₂₁ᵀ * ospSympForm b R +
          Y₁.toBlocks₁₂ᵀ * Y₂.toBlocks₂₁ᵀ * ospSympForm b R) +
        (ospSympForm b R * (Y₁.toBlocks₂₁ * Y₂.toBlocks₁₂) +
          ospSympForm b R * (Y₂.toBlocks₂₁ * Y₁.toBlocks₁₂))
          = Y₂.toBlocks₁₂ᵀ * (Y₁.toBlocks₂₁ᵀ * ospSympForm b R) +
              Y₁.toBlocks₁₂ᵀ * (Y₂.toBlocks₂₁ᵀ * ospSympForm b R) +
              ((ospSympForm b R * Y₁.toBlocks₂₁) * Y₂.toBlocks₁₂ +
                (ospSympForm b R * Y₂.toBlocks₂₁) * Y₁.toBlocks₁₂) := by
            simp only [Matrix.mul_assoc]
      _ = (Y₂.toBlocks₁₂ᵀ * ospSymForm n R) * Y₁.toBlocks₁₂ +
              (Y₁.toBlocks₁₂ᵀ * ospSymForm n R) * Y₂.toBlocks₁₂ +
              ((-(Y₁.toBlocks₁₂ᵀ * ospSymForm n R)) * Y₂.toBlocks₁₂ +
                (-(Y₂.toBlocks₁₂ᵀ * ospSymForm n R)) * Y₁.toBlocks₁₂) := by
            rw [h₁.2.1, h₂.2.1, h₁.2.2, h₂.2.2]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            simp only [Matrix.neg_mul]
            abel

/-- Every real even element of $\mathfrak{osp}(2n|2b)$ is separately traceless in both the
orthogonal (`A`) and symplectic (`D`) blocks, hence supertraceless (`STr(X) = 0`). -/
theorem supertrace_isOSpEven_eq_zero {n b : ℕ} {X : OSpMat n b ℝ} (hX : IsOSpEven X) :
    X.toBlocks₁₁.trace = 0 ∧ X.toBlocks₂₂.trace = 0 ∧ supertrace X = 0 := by
  have hA_eq : X.toBlocks₁₁ᵀ + ospSymForm n ℝ * (X.toBlocks₁₁ * ospSymForm n ℝ) = 0 := by
    have hmul := congrArg (· * ospSymForm n ℝ) hX.2.1
    simpa only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, ospSymForm_sq,
      Matrix.mul_one] using hmul
  have hA_tr : X.toBlocks₁₁.trace = 0 := by
    have htr := congrArg Matrix.trace hA_eq
    rw [Matrix.trace_add, Matrix.trace_zero, Matrix.trace_transpose,
      Matrix.trace_mul_comm (ospSymForm n ℝ) (X.toBlocks₁₁ * ospSymForm n ℝ),
      Matrix.mul_assoc, ospSymForm_sq, Matrix.mul_one] at htr
    linarith
  have hD_eq : -X.toBlocks₂₂ᵀ + ospSympForm b ℝ * (X.toBlocks₂₂ * ospSympForm b ℝ) = 0 := by
    have hmul := congrArg (· * ospSympForm b ℝ) hX.2.2
    simpa only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, ospSympForm_sq,
      Matrix.mul_neg, Matrix.mul_one] using hmul
  have hD_tr : X.toBlocks₂₂.trace = 0 := by
    have htr := congrArg Matrix.trace hD_eq
    rw [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_zero, Matrix.trace_transpose,
      Matrix.trace_mul_comm (ospSympForm b ℝ) (X.toBlocks₂₂ * ospSympForm b ℝ),
      Matrix.mul_assoc, ospSympForm_sq, Matrix.mul_neg, Matrix.mul_one,
      Matrix.trace_neg] at htr
    linarith
  refine ⟨hA_tr, hD_tr, ?_⟩
  unfold supertrace
  rw [hA_tr, hD_tr, sub_zero]

end OrthosymplecticSubalgebra

/-! ## Section 4: Berezinian Body/Odd Split & UL Factorization (over `ℝ`) -/

section BerezinianSplit

/-- Schur complement `A - B D⁻¹ C` in the fermion-even (`Fin n ⊕ Fin n`) block. -/
def schurCompl {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  M.toBlocks₁₁ - M.toBlocks₁₂ * Dinv * M.toBlocks₂₁

/-- Berezinian ratio `Ber(M) = det(M₁₁ - M₁₂ D⁻¹ M₂₁) / det(M₂₂)` on the even/body
invertible locus (`M₂₂ * Dinv = 1`). -/
noncomputable def berezinianRatio {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) : ℝ :=
  (schurCompl M Dinv).det / M.toBlocks₂₂.det

/-- **Supermatrix U-D-L Factorization**: When `M₂₂` has two-sided inverse `Dinv`, `M` factors
explicitly into upper unipotent × block diagonal `(schurCompl, M₂₂)` × lower unipotent. -/
theorem ospMat_ul_factorization {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (hDr : M.toBlocks₂₂ * Dinv = 1) (hDl : Dinv * M.toBlocks₂₂ = 1) :
    Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (M.toBlocks₁₂ * Dinv) 0 1 *
      Matrix.fromBlocks (schurCompl M Dinv) 0 0 M.toBlocks₂₂ *
      Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        0 (Dinv * M.toBlocks₂₁) 1 = M := by
  have h12 :
      Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
          (M.toBlocks₁₂ * Dinv) 0 1 *
        Matrix.fromBlocks (schurCompl M Dinv) 0 0 M.toBlocks₂₂ =
      Matrix.fromBlocks (schurCompl M Dinv) M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.mul_assoc, hDl, Matrix.mul_one]
  rw [h12, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
  have hA : schurCompl M Dinv + M.toBlocks₁₂ * (Dinv * M.toBlocks₂₁) = M.toBlocks₁₁ := by
    unfold schurCompl
    rw [Matrix.mul_assoc, sub_add_cancel]
  have hC : M.toBlocks₂₂ * (Dinv * M.toBlocks₂₁) = M.toBlocks₂₁ := by
    rw [← Matrix.mul_assoc, hDr, Matrix.one_mul]
  rw [hA, hC, Matrix.fromBlocks_toBlocks]

/-- On the body (`IsEvenSuperMat`) slice, `schurCompl` reduces to `M₁₁` and the Berezinian
equals the determinant ratio `det(M₁₁) / det(M₂₂)`. -/
theorem berezinianRatio_body_eq {n b : ℕ} {M : OSpMat n b ℝ}
    (hM : IsEvenSuperMat M) (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio M Dinv = M.toBlocks₁₁.det / M.toBlocks₂₂.det := by
  unfold berezinianRatio schurCompl
  rw [hM.1, hM.2, Matrix.zero_mul, Matrix.mul_zero, sub_zero]

/-- Multiplicativity of the Berezinian ratio on the even/body sector:
`Ber(M * N) = Ber(M) * Ber(N)`. -/
theorem berezinianRatio_body_mul {n b : ℕ} {M N : OSpMat n b ℝ}
    (hM : IsEvenSuperMat M) (hN : IsEvenSuperMat N)
    (DinvM DinvN DinvMN : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio (M * N) DinvMN =
      berezinianRatio M DinvM * berezinianRatio N DinvN := by
  have hMN_blocks : M * N =
      Matrix.fromBlocks (M.toBlocks₁₁ * N.toBlocks₁₁) 0 0 (M.toBlocks₂₂ * N.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
    rw [hM.1, hM.2, hN.1, hN.2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hMN_even : IsEvenSuperMat (M * N) := by
    rw [hMN_blocks]
    exact ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩
  rw [berezinianRatio_body_eq hMN_even DinvMN, berezinianRatio_body_eq hM DinvM,
    berezinianRatio_body_eq hN DinvN, hMN_blocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂,
    Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

theorem berezinianRatio_unipotent_upper_one {n b : ℕ}
    (B : Matrix (Fin n ⊕ Fin n) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio (Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) B 0 1) 1 =
      1 := by
  unfold berezinianRatio schurCompl
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.mul_zero, sub_zero, Matrix.det_one, div_self one_ne_zero]

theorem berezinianRatio_unipotent_lower_one {n b : ℕ}
    (C : Matrix (Fin b ⊕ Fin b) (Fin n ⊕ Fin n) ℝ) :
    berezinianRatio (Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) 0 C 1) 1 =
      1 := by
  unfold berezinianRatio schurCompl
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.zero_mul, sub_zero, Matrix.det_one, div_self one_ne_zero]

/-- Contrast with ordinary determinant: on the body block `bodyPart M`, the ordinary
determinant multiplies `det(M₁₁) * det(M₂₂)`, whereas `berezinianRatio` divides them. -/
theorem det_bodyPart {n b : ℕ} {R : Type*} [CommRing R] (M : OSpMat n b R) :
    (bodyPart M).det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  unfold bodyPart
  exact Matrix.det_fromBlocks_zero₂₁ M.toBlocks₁₁ 0 M.toBlocks₂₂

end BerezinianSplit

/-! ## Section 5: Bridge to `SuperMetriplecticGrassmannian` (`NambuMat n`) -/

section MetriplecticBridge

/-- Embed a real `(2n × 2n)` Nambu matrix `A : NambuMat n` into the fermion-even `0|0` block
of `OSpMat n b ℝ`. -/
def embedNambu {n : ℕ} (b : ℕ) (A : NambuMat n) : OSpMat n b ℝ :=
  Matrix.fromBlocks A 0 0 0

theorem embedNambu_isEven {n : ℕ} (b : ℕ) (A : NambuMat n) :
    IsEvenSuperMat (embedNambu b A) :=
  ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩

theorem supertrace_embedNambu {n : ℕ} (b : ℕ) (A : NambuMat n) :
    supertrace (embedNambu b A) = A.trace := by
  unfold supertrace embedNambu
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, Matrix.trace_zero, sub_zero]

theorem embedNambu_mul {n : ℕ} (b : ℕ) (A B : NambuMat n) :
    embedNambu b A * embedNambu b B = embedNambu b (A * B) := by
  unfold embedNambu
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem embedNambu_sub {n : ℕ} (b : ℕ) (A B : NambuMat n) :
    embedNambu b A - embedNambu b B = embedNambu b (A - B) := by
  unfold embedNambu
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [neg_zero, add_zero, sub_eq_add_neg]

theorem embedNambu_superBracket_eq_comm {n : ℕ} (b : ℕ) (A B : NambuMat n) :
    superBracket false false (embedNambu b A) (embedNambu b B) =
      embedNambu b (A * B - B * A) := by
  unfold superBracket
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [embedNambu_mul, embedNambu_mul, embedNambu_sub]

/-- The Lie–Poisson reversible bracket `{A, B}_R` from `SuperMetriplecticGrassmannian` equals
the supertrace of `embedNambu b R * [embedNambu b A, embedNambu b B]_s`. -/
theorem supertrace_embedNambu_liePoisson {n : ℕ} (b : ℕ) (R A B : NambuMat n) :
    supertrace (embedNambu b R * superBracket false false (embedNambu b A) (embedNambu b B)) =
      liePoisson R A B := by
  rw [embedNambu_superBracket_eq_comm, embedNambu_mul, supertrace_embedNambu]
  rfl

/-- Cranked Routhian conservation from `SuperMetriplecticGrassmannian` holds identically on
the embedded `OSpMat` body slice via the supertrace pairing. -/
theorem embedNambu_routhian_conservation {n : ℕ} (b : ℕ) (R : NambuMat n)
    (M : SymmetricPsdMetric n) (H_mat : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ) (gradS : NambuMat n) :
    supertrace
        (embedNambu b R *
          superBracket false false (embedNambu b (routhian H_mat Jx ω))
            (embedNambu b (routhian H_mat Jx ω))) = 0 ∧
      matrixMetriplecticDeriv R M (routhian H_mat Jx ω) gradS (routhian H_mat Jx ω) = 0 := by
  refine ⟨?_, matrix_metriplectic_routhian_conservation R M H_mat Jx ω gradS⟩
  rw [supertrace_embedNambu_liePoisson, liePoisson_self_eq_zero]

end MetriplecticBridge

end InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
