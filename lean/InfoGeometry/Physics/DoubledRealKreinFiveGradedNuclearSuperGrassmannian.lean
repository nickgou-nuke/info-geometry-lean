/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Doubled-Real Krein Space, 5-Graded Nuclear Symmetry, Super-Grassmannian & Para-Kähler Base

Self-contained Lean 4 `module` formalizing the five geometric and algebraic layers unifying
complex Bogoliubov / 3D-TAC HFB dynamics with doubled-real Krein super-Grassmannian geometry:

1. **Complex as Doubled Real (`realify`, `J_real`, Hermitian ↔ Real-Symmetric Commutant):**
   - `realify A = [[Re A, -Im A], [Im A, Re A]]`, `J_real = [[0, -1], [1, 0]]` (`J_real^2 = -1`).
   - Unital ring homomorphism properties (`realify_add`, `realify_mul`, `realify_one`),
     `J_real`-commutant characterization (`mem_range_realify_iff_comm_J`), Hermitian ↔ symmetric
     correspondence (`realify_hermitian_iff_symm`), and doubled-real trace of purely imaginary
     Hermitian operators (`realify_trace_purelyImaginary_hermitian`).
2. **Doubled Real → Krein Space & Split-Quaternion Triad (`etaComm`, `etaSplit`, `splitQuatK`):**
   - Over arbitrary involutive symmetric `η₀`: `etaComm η₀ = diag(η₀, η₀)` commutes with `J_real`,
     making `J_real` Krein-skew; `etaSplit η₀ = diag(η₀, -η₀)` anticommutes with `J_real`,
     making `J_real` Krein-self-adjoint.
   - `kreinAdj η A = η * Aᵀ * η` involution and anti-homomorphism.
   - Split-quaternion triad `(J_real, etaSplit η₀, K = J_real * etaSplit η₀)` satisfying
     `J_real^2 = -1`, `E_s^2 = 1`, `K^2 = 1`, and mutual anticommutation.
3. **Arbitrary-Dimension 5-Graded Nuclear Symmetry (`(ι_p ⊕ ι_c) ⊕ ι_h` over `[Ring R]`):**
   - `nuclearP1`, `nuclearPcore`, `nuclearP2`, `nuclearH5 = diag(I_p, 0_c, -I_h)`, `adH5`.
   - Exact **Kantor–Tanaka quintic identity** `adH5^[5] X - 5 • adH5^[3] X + 4 • adH5 X = 0`,
     5-grade decomposition `IsGrade k X`, and **grade-additivity** `[g_i, g_j] ⊆ g_{i+j}`.
4. **$\mathbb{Z}_2$-Graded Superalgebra, Krein Super-Grassmannian & Plücker–Klein Quadric Incidence:**
   - `nuclearZ2Parity = diag(I_p, -I_c, I_h)`, graded `superBracket`, `STr([X, Y]_s) = 0`.
   - `IsKreinSuperProjector`, Krein Gram identity `Z₀(X)ᵀ * etaSplit η * Z₀(X) = η - Xᵀ * η * X`,
     and `2×4` / `2×2` graph-section Plücker–Klein quadratic incidence.
5. **Para-Kähler Base (`[Ring A]` with cyclic trace `τ : A →+ M`):**
   - `K_tan (δX, δY) = (δX, -δY)`, neutral metric `gU`, symplectic 2-form `omegaU`,
     skew-symmetry, `K_tan`-anti-invariance, and Lagrangian vanishing on `T^+` and `T^-`.
-/

namespace InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearSuperGrassmannian

open Matrix

/-! ## Layer 1: Complex as Doubled Real (`realify`, `J_real`, Hermitian ↔ Real-Symmetric Commutant) -/

section DoubledReal

variable {l m n : Type*}

/-- Embed a complex matrix `A : Matrix m n ℂ` into doubled real form `[[Re A, -Im A], [Im A, Re A]]`. -/
def realify (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im))
    (A.map Complex.im) (A.map Complex.re)

/-- Extract a complex matrix from the left block column of a doubled real matrix. -/
def unrealify (M : Matrix (m ⊕ m) (n ⊕ n) ℝ) : Matrix m n ℂ :=
  fun i j => ⟨M (Sum.inl i) (Sum.inl j), M (Sum.inr i) (Sum.inl j)⟩

/-- Canonical doubled-real complex structure `J_real = [[0, -1], [1, 0]]`. -/
def J_real [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (0 : Matrix n n ℝ) (-1) 1 0

@[simp] theorem realify_inl_inl (A : Matrix m n ℂ) (i : m) (j : n) :
    realify A (Sum.inl i) (Sum.inl j) = (A i j).re := rfl

@[simp] theorem realify_inl_inr (A : Matrix m n ℂ) (i : m) (j : n) :
    realify A (Sum.inl i) (Sum.inr j) = -(A i j).im := rfl

@[simp] theorem realify_inr_inl (A : Matrix m n ℂ) (i : m) (j : n) :
    realify A (Sum.inr i) (Sum.inl j) = (A i j).im := rfl

@[simp] theorem realify_inr_inr (A : Matrix m n ℂ) (i : m) (j : n) :
    realify A (Sum.inr i) (Sum.inr j) = (A i j).re := rfl

@[simp] theorem unrealify_realify (A : Matrix m n ℂ) :
    unrealify (realify A) = A := by
  ext i j
  rfl

theorem realify_injective : Function.Injective (realify (m := m) (n := n)) := by
  intro A B h
  simpa only [unrealify_realify] using congrArg unrealify h

@[simp] theorem realify_zero : realify (0 : Matrix m n ℂ) = 0 := by
  ext i j
  cases i <;> cases j <;> simp

@[simp] theorem realify_add (A B : Matrix m n ℂ) :
    realify (A + B) = realify A + realify B := by
  ext i j
  cases i <;> cases j <;> simp [add_comm]

@[simp] theorem realify_neg (A : Matrix m n ℂ) :
    realify (-A) = -realify A := by
  ext i j
  cases i <;> cases j <;> simp

@[simp] theorem realify_sub (A B : Matrix m n ℂ) :
    realify (A - B) = realify A - realify B := by
  simp only [sub_eq_add_neg, realify_add, realify_neg]

@[simp] theorem realify_smul (r : ℝ) (A : Matrix m n ℂ) :
    realify (r • A) = r • realify A := by
  ext i j
  cases i <;> cases j <;> simp

@[simp] theorem realify_one [DecidableEq n] :
    realify (1 : Matrix n n ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, apply_ite]

@[simp] theorem realify_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    realify (A * B) = realify A * realify B := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;>
    ring

@[simp] theorem realify_conjTranspose_eq_transpose (A : Matrix m n ℂ) :
    realify Aᴴ = (realify A)ᵀ := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply]

/-- Complex Hermiticity `Aᴴ = A` is equivalent to real symmetry `(realify A)ᵀ = realify A`. -/
theorem realify_hermitian_iff_symm (A : Matrix n n ℂ) :
    Aᴴ = A ↔ (realify A)ᵀ = realify A := by
  rw [← realify_conjTranspose_eq_transpose]
  exact realify_injective.eq_iff.symm

@[simp] theorem J_real_sq [Fintype n] [DecidableEq n] :
    J_real (n := n) * J_real = -1 := by
  simp only [J_real, Matrix.fromBlocks_multiply,
    mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

@[simp] theorem J_real_transpose [DecidableEq n] :
    (J_real (n := n))ᵀ = -J_real := by
  ext i j
  cases i <;> cases j <;> simp [J_real, Matrix.one_apply, eq_comm]

/-- Every doubled-real complex matrix commutes with `J_real`. -/
theorem realify_comm_J [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    realify A * J_real = J_real * realify A := by
  simp [realify, J_real, Matrix.fromBlocks_multiply]

private theorem mul_J_real [Fintype n] [DecidableEq n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    M * J_real = Matrix.fromBlocks M.toBlocks₁₂ (-M.toBlocks₁₁)
      M.toBlocks₂₂ (-M.toBlocks₂₁) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [J_real, Matrix.fromBlocks_multiply]

private theorem J_real_mul [Fintype n] [DecidableEq n] (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    J_real * M = Matrix.fromBlocks (-M.toBlocks₂₁) (-M.toBlocks₂₂)
      M.toBlocks₁₁ M.toBlocks₁₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [J_real, Matrix.fromBlocks_multiply]

/-- A real `(n ⊕ n) × (n ⊕ n)` matrix is in the image of `realify` iff it commutes with `J_real`. -/
theorem mem_range_realify_iff_comm_J [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (∃ A : Matrix n n ℂ, realify A = M) ↔ M * J_real = J_real * M := by
  constructor
  · rintro ⟨A, rfl⟩
    exact realify_comm_J A
  · intro hM
    refine ⟨unrealify M, ?_⟩
    rw [mul_J_real, J_real_mul] at hM
    have hb := Matrix.fromBlocks_inj.mp hM
    have h₁₂ : M.toBlocks₁₂ = -M.toBlocks₂₁ := hb.1
    have h₁₁ : M.toBlocks₁₁ = M.toBlocks₂₂ := neg_injective hb.2.1
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact (congrArg (fun B : Matrix n n ℝ => B i j) h₁₂).symm
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact congrArg (fun B : Matrix n n ℝ => B i j) h₁₁

/-- Complex Hermiticity `Aᴴ = A` is equivalent to `(realify A)ᵀ = realify A ∧ Commute (realify A) J_real`. -/
theorem realify_hermitian_iff_symm_comm [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Aᴴ = A ↔ (realify A)ᵀ = realify A ∧ Commute (realify A) J_real := by
  constructor
  · intro h
    exact ⟨(realify_hermitian_iff_symm A).mp h, realify_comm_J A⟩
  · intro h
    exact (realify_hermitian_iff_symm A).mpr h.1

/-- Doubled-real trace doubles the real part of the complex trace. -/
theorem trace_realify [Fintype n] (A : Matrix n n ℂ) :
    Matrix.trace (realify A) = 2 * (Matrix.trace A).re := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Complex.re_sum, two_mul]

/-- A purely imaginary matrix `J_y = i • Y` built from a real skew-symmetric matrix `Yᵀ = -Y`
is Hermitian, and its doubled-real trace pairing with `realify ρ` equals `-2 * Tr(Y * Im ρ)`. -/
theorem realify_trace_purelyImaginary_hermitian [Fintype n]
    (Y : Matrix n n ℝ) (hY : Yᵀ = -Y) (ρ : Matrix n n ℂ) :
    let J_y : Matrix n n ℂ := Complex.I • (Y.map Complex.ofReal)
    J_yᴴ = J_y ∧
      Matrix.trace (realify J_y * realify ρ) = -2 * Matrix.trace (Y * ρ.map Complex.im) := by
  dsimp
  constructor
  · ext i j
    have hij : Y j i = -Y i j := by
      have := congrArg (fun B : Matrix n n ℝ => B i j) hY
      simpa using this
    simp [Matrix.conjTranspose_apply, hij]
  · rw [← realify_mul, trace_realify]
    have hre : (Matrix.trace ((Complex.I • (Y.map Complex.ofReal)) * ρ)).re =
        -Matrix.trace (Y * ρ.map Complex.im) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
    rw [hre]
    ring

/-- On any real density matrix (`Im ρ = 0`), a purely imaginary Hermitian operator has zero
doubled-real expectation trace. -/
theorem realify_trace_purelyImaginary_hermitian_of_real [Fintype n]
    (Y : Matrix n n ℝ) (hY : Yᵀ = -Y) (ρ : Matrix n n ℂ) (hρ : ρ.map Complex.im = 0) :
    Matrix.trace (realify (Complex.I • (Y.map Complex.ofReal)) * realify ρ) = 0 := by
  rw [(realify_trace_purelyImaginary_hermitian Y hY ρ).2, hρ, Matrix.mul_zero,
    Matrix.trace_zero, mul_zero]

end DoubledReal

/-! ## Layer 2: Doubled Real → Krein Space & `etaComm` vs `etaSplit` Split-Quaternion Triad -/

section KreinSplitQuaternion

variable {m n : Type*}

/-- Phase-commuting doubled-real Krein metric `diag(η₀, η₀)`. -/
def etaComm (η₀ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks η₀ 0 0 η₀

/-- Phase-anticommuting split-signature Krein metric `diag(η₀, -η₀)`. -/
def etaSplit (η₀ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks η₀ 0 0 (-η₀)

/-- Standard split Krein fundamental symmetry `diag(1, -1)`. -/
def kreinEta [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  etaSplit (1 : Matrix n n ℝ)

/-- Krein adjoint `A^[η] = η * Aᵀ * η` induced by a fundamental symmetry `η`. -/
def kreinAdj [Fintype m] (η A : Matrix m m ℝ) : Matrix m m ℝ :=
  η * Aᵀ * η

/-- Split-quaternion third generator `K = J_real * etaSplit η₀`. -/
def splitQuatK [Fintype n] [DecidableEq n] (η₀ : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  J_real * etaSplit η₀

theorem etaComm_sq [Fintype n] [DecidableEq n] {η₀ : Matrix n n ℝ} (hη : η₀ * η₀ = 1) :
    etaComm η₀ * etaComm η₀ = 1 := by
  simp only [etaComm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hη]
  exact Matrix.fromBlocks_one

theorem etaComm_transpose {η₀ : Matrix n n ℝ} (hηT : η₀ᵀ = η₀) :
    (etaComm η₀)ᵀ = etaComm η₀ := by
  simp only [etaComm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hηT]

/-- `etaComm η₀` strictly commutes with `J_real`. -/
theorem J_real_comm_etaComm [Fintype n] [DecidableEq n] (η₀ : Matrix n n ℝ) :
    J_real * etaComm η₀ = etaComm η₀ * J_real := by
  simp [J_real, etaComm, Matrix.fromBlocks_multiply]

theorem etaSplit_sq [Fintype n] [DecidableEq n] {η₀ : Matrix n n ℝ} (hη : η₀ * η₀ = 1) :
    etaSplit η₀ * etaSplit η₀ = 1 := by
  simp only [etaSplit, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, neg_mul_neg, hη]
  exact Matrix.fromBlocks_one

theorem etaSplit_transpose {η₀ : Matrix n n ℝ} (hηT : η₀ᵀ = η₀) :
    (etaSplit η₀)ᵀ = etaSplit η₀ := by
  simp only [etaSplit, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, hηT]

/-- `etaSplit η₀` strictly anticommutes with `J_real`. -/
theorem J_real_anticomm_etaSplit [Fintype n] [DecidableEq n] (η₀ : Matrix n n ℝ) :
    J_real * etaSplit η₀ + etaSplit η₀ * J_real = 0 := by
  simp [J_real, etaSplit, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

theorem kreinEta_sq [Fintype n] [DecidableEq n] :
    kreinEta (n := n) * kreinEta = 1 :=
  etaSplit_sq (Matrix.one_mul 1)

theorem kreinEta_transpose [DecidableEq n] :
    (kreinEta (n := n))ᵀ = kreinEta :=
  etaSplit_transpose Matrix.transpose_one

theorem kreinAdj_involutive [Fintype m] [DecidableEq m] {η : Matrix m m ℝ} (hη : η * η = 1)
    (hηT : ηᵀ = η) (A : Matrix m m ℝ) :
    kreinAdj η (kreinAdj η A) = A := by
  unfold kreinAdj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hηT]
  calc
    η * (η * (A * η)) * η = (η * η) * A * (η * η) := by simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by rw [hη]
    _ = A := by simp only [Matrix.one_mul, Matrix.mul_one]

theorem kreinAdj_mul [Fintype m] [DecidableEq m] {η : Matrix m m ℝ} (hη : η * η = 1)
    (A B : Matrix m m ℝ) :
    kreinAdj η (A * B) = kreinAdj η B * kreinAdj η A := by
  unfold kreinAdj
  rw [Matrix.transpose_mul]
  calc
    η * (Bᵀ * Aᵀ) * η = η * Bᵀ * (1 * Aᵀ) * η := by
        rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = η * Bᵀ * ((η * η) * Aᵀ) * η := by rw [hη]
    _ = (η * Bᵀ * η) * (η * Aᵀ * η) := by simp only [Matrix.mul_assoc]

theorem kreinAdj_one [Fintype m] [DecidableEq m] {η : Matrix m m ℝ} (hη : η * η = 1) :
    kreinAdj η 1 = 1 := by
  unfold kreinAdj
  rw [Matrix.transpose_one, Matrix.mul_one, hη]

theorem kreinAdj_add [Fintype m] (η A B : Matrix m m ℝ) :
    kreinAdj η (A + B) = kreinAdj η A + kreinAdj η B := by
  unfold kreinAdj
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Under `etaComm η₀`, `J_real` is Krein-skew-adjoint (`J^[η_comm] = -J`). -/
theorem kreinAdj_J_real_etaComm [Fintype n] [DecidableEq n] {η₀ : Matrix n n ℝ}
    (hη : η₀ * η₀ = 1) :
    kreinAdj (etaComm η₀) J_real = -J_real := by
  unfold kreinAdj
  rw [J_real_transpose, Matrix.mul_neg, Matrix.neg_mul, ← J_real_comm_etaComm,
    Matrix.mul_assoc, etaComm_sq hη, Matrix.mul_one]

/-- Under `etaSplit η₀`, `J_real` is Krein-self-adjoint (`J^[η_split] = J`). -/
theorem kreinAdj_J_real_etaSplit [Fintype n] [DecidableEq n] {η₀ : Matrix n n ℝ}
    (hη : η₀ * η₀ = 1) :
    kreinAdj (etaSplit η₀) J_real = J_real := by
  unfold kreinAdj
  have hanti : etaSplit η₀ * J_real = -(J_real * etaSplit η₀) :=
    eq_neg_of_add_eq_zero_right (J_real_anticomm_etaSplit η₀)
  rw [J_real_transpose, Matrix.mul_neg, hanti, neg_neg, Matrix.mul_assoc,
    etaSplit_sq hη, Matrix.mul_one]

theorem splitQuatK_sq [Fintype n] [DecidableEq n] {η₀ : Matrix n n ℝ} (hη : η₀ * η₀ = 1) :
    splitQuatK η₀ * splitQuatK η₀ = 1 := by
  unfold splitQuatK
  have hanti : etaSplit η₀ * J_real = -(J_real * etaSplit η₀) :=
    eq_neg_of_add_eq_zero_right (J_real_anticomm_etaSplit η₀)
  calc
    (J_real * etaSplit η₀) * (J_real * etaSplit η₀)
      = J_real * (etaSplit η₀ * J_real) * etaSplit η₀ := by simp only [Matrix.mul_assoc]
    _ = J_real * (-(J_real * etaSplit η₀)) * etaSplit η₀ := by rw [hanti]
    _ = -((J_real * J_real) * (etaSplit η₀ * etaSplit η₀)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((-1) * (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by rw [J_real_sq, etaSplit_sq hη]
    _ = 1 := by simp

theorem J_real_anticomm_splitQuatK [Fintype n] [DecidableEq n] (η₀ : Matrix n n ℝ) :
    J_real * splitQuatK η₀ + splitQuatK η₀ * J_real = 0 := by
  unfold splitQuatK
  have hanti : etaSplit η₀ * J_real = -(J_real * etaSplit η₀) :=
    eq_neg_of_add_eq_zero_right (J_real_anticomm_etaSplit η₀)
  calc
    J_real * (J_real * etaSplit η₀) + (J_real * etaSplit η₀) * J_real
      = (J_real * J_real) * etaSplit η₀ + J_real * (etaSplit η₀ * J_real) := by
        simp only [Matrix.mul_assoc]
    _ = (-1) * etaSplit η₀ + J_real * (-(J_real * etaSplit η₀)) := by
        rw [J_real_sq, hanti]
    _ = -etaSplit η₀ - (J_real * J_real) * etaSplit η₀ := by
        simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    _ = 0 := by rw [J_real_sq]; simp

theorem etaSplit_anticomm_splitQuatK [Fintype n] [DecidableEq n] (η₀ : Matrix n n ℝ) :
    etaSplit η₀ * splitQuatK η₀ + splitQuatK η₀ * etaSplit η₀ = 0 := by
  unfold splitQuatK
  have hanti : etaSplit η₀ * J_real = -(J_real * etaSplit η₀) :=
    eq_neg_of_add_eq_zero_right (J_real_anticomm_etaSplit η₀)
  calc
    etaSplit η₀ * (J_real * etaSplit η₀) + (J_real * etaSplit η₀) * etaSplit η₀
      = (etaSplit η₀ * J_real) * etaSplit η₀ + J_real * (etaSplit η₀ * etaSplit η₀) := by
        simp only [Matrix.mul_assoc]
    _ = (-(J_real * etaSplit η₀)) * etaSplit η₀ + J_real * (etaSplit η₀ * etaSplit η₀) := by
        rw [hanti]
    _ = -(J_real * (etaSplit η₀ * etaSplit η₀)) + J_real * (etaSplit η₀ * etaSplit η₀) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = 0 := by simp

/-- **Split-Quaternion Triad Theorem**: `(J_real, etaSplit η₀, K = J_real * etaSplit η₀)`
satisfies the exact split-quaternion algebra `J^2 = -1`, `E_s^2 = 1`, `K^2 = 1` with mutual
anticommutation `{J, E_s} = {J, K} = {E_s, K} = 0`. -/
theorem splitQuaternion_triad_relations [Fintype n] [DecidableEq n]
    {η₀ : Matrix n n ℝ} (hη : η₀ * η₀ = 1) :
    J_real (n := n) * J_real = -1 ∧
    etaSplit η₀ * etaSplit η₀ = 1 ∧
    splitQuatK η₀ * splitQuatK η₀ = 1 ∧
    J_real * etaSplit η₀ + etaSplit η₀ * J_real = 0 ∧
    J_real * splitQuatK η₀ + splitQuatK η₀ * J_real = 0 ∧
    etaSplit η₀ * splitQuatK η₀ + splitQuatK η₀ * etaSplit η₀ = 0 :=
  ⟨J_real_sq, etaSplit_sq hη, splitQuatK_sq hη,
    J_real_anticomm_etaSplit η₀, J_real_anticomm_splitQuatK η₀,
    etaSplit_anticomm_splitQuatK η₀⟩

end KreinSplitQuaternion

/-! ## Layer 3: Arbitrary-Dimension 5-Graded Nuclear Symmetry (`(ι_p ⊕ ι_c) ⊕ ι_h`) -/

section FiveGradedNuclear

/-- 3-sector nuclear carrier index `(ι_p ⊕ ι_c) ⊕ ι_h` (particle, core, hole). -/
abbrev NuclearIdx (ι_p ι_c ι_h : Type*) := (ι_p ⊕ ι_c) ⊕ ι_h

/-- Integer sector weight `w : (ι_p ⊕ ι_c) ⊕ ι_h → ℤ` taking values `+1, 0, -1`. -/
def sectorWeight {ι_p ι_c ι_h : Type*} : NuclearIdx ι_p ι_c ι_h → ℤ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr _ => -1

section RingCarrier

variable {R : Type*} [Ring R]
variable {ι_p ι_c ι_h : Type*} [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h]

/-- Particle-sector projector `P₁ = diag(I_p, 0_c, 0_h)`. -/
def nuclearP1 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 0) 0 0 0

/-- Core-sector projector `P_c = diag(0_p, I_c, 0_h)`. -/
def nuclearPcore : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 1) 0 0 0

/-- Hole-sector projector `P₂ = diag(0_p, 0_c, I_h)`. -/
def nuclearP2 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  Matrix.fromBlocks 0 0 0 1

/-- 5-grading Cartan element `H₅ = diag(I_p, 0_c, -I_h)` on `(ι_p ⊕ ι_c) ⊕ ι_h`. -/
def nuclearH5 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 0) 0 0 (-1)

omit [DecidableEq ι_c] in
theorem nuclearH5_eq_sub :
    (nuclearH5 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) =
      nuclearP1 - nuclearP2 := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearH5, nuclearP1, nuclearP2, Matrix.one_apply]

theorem nuclearH5_eq_diagonal :
    (nuclearH5 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) =
      Matrix.diagonal (fun i => (sectorWeight i : R)) := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearH5, sectorWeight, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem nuclearP1_add_nuclearPcore_add_nuclearP2 :
    (nuclearP1 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) +
      nuclearPcore + nuclearP2 = 1 := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearP1, nuclearPcore, nuclearP2, Matrix.one_apply]

section MulOps

variable [Fintype ι_p] [Fintype ι_c] [Fintype ι_h]

theorem nuclearP1_sq :
    (nuclearP1 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) * nuclearP1 =
      nuclearP1 := by
  simp [nuclearP1, Matrix.fromBlocks_multiply]

theorem nuclearP2_sq :
    (nuclearP2 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) * nuclearP2 =
      nuclearP2 := by
  simp [nuclearP2, Matrix.fromBlocks_multiply]

theorem nuclearP1_mul_nuclearP2 :
    (nuclearP1 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) * nuclearP2 = 0 := by
  simp [nuclearP1, nuclearP2, Matrix.fromBlocks_multiply]

theorem nuclearP2_mul_nuclearP1 :
    (nuclearP2 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) * nuclearP1 = 0 := by
  simp [nuclearP1, nuclearP2, Matrix.fromBlocks_multiply]

/-- Adjoint derivation `ad_{H₅}(X) = H₅ * X - X * H₅` on `M_{(ι_p ⊕ ι_c) ⊕ ι_h}(R)`. -/
def adH5 (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  nuclearH5 * X - X * nuclearH5

theorem adH5_apply (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R)
    (i j : NuclearIdx ι_p ι_c ι_h) :
    adH5 X i j = ((sectorWeight i - sectorWeight j : ℤ) : R) * X i j := by
  have hdiag : (nuclearH5 : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) =
      Matrix.diagonal (fun k => (sectorWeight k : R)) := nuclearH5_eq_diagonal
  simp only [adH5, Matrix.sub_apply, hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [← Int.cast_comm (sectorWeight j) (X i j), ← sub_mul, ← Int.cast_sub]

theorem adH5_iterate_apply (m : ℕ)
    (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R)
    (i j : NuclearIdx ι_p ι_c ι_h) :
    (adH5^[m] X) i j = (((sectorWeight i - sectorWeight j) ^ m : ℤ) : R) * X i j := by
  induction m generalizing X with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', adH5_apply, ih, ← mul_assoc, ← Int.cast_mul, pow_succ']

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] [Fintype ι_p] [Fintype ι_c]
  [Fintype ι_h] in
private theorem sectorWeight_diff_quintic (i j : NuclearIdx ι_p ι_c ι_h) :
    let d := sectorWeight i - sectorWeight j
    d ^ 5 - 5 * d ^ 3 + 4 * d = 0 := by
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [sectorWeight]

/-- **Arbitrary-Dimension Kantor–Tanaka Quintic Identity**: for every matrix `X` of arbitrary
particle/core/hole dimensions `(ι_p ⊕ ι_c) ⊕ ι_h` over any associative ring `[Ring R]`,
`adH5^5 X - 5 • adH5^3 X + 4 • adH5 X = 0`. -/
theorem adH5_quintic_identity
    (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    adH5^[5] X - 5 • adH5^[3] X + 4 • adH5 X = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
  simp only [nsmul_eq_mul]
  rw [adH5_iterate_apply 5 X i j, adH5_iterate_apply 3 X i j, adH5_apply X i j]
  set d : ℤ := sectorWeight i - sectorWeight j
  have hd : d ^ 5 - 5 * d ^ 3 + 4 * d = 0 := sectorWeight_diff_quintic i j
  calc
    ((d ^ 5 : ℤ) : R) * X i j - (5 : R) * (((d ^ 3 : ℤ) : R) * X i j) +
        (4 : R) * (((d : ℤ) : R) * X i j)
      = ((d ^ 5 - 5 * d ^ 3 + 4 * d : ℤ) : R) * X i j := by
        push_cast
        noncomm_ring
    _ = 0 := by rw [hd, Int.cast_zero, zero_mul]

/-- Grade-`k` eigenspace predicate on `M_{(ι_p ⊕ ι_c) ⊕ ι_h}(R)`: `X i j = 0` whenever
`sectorWeight i - sectorWeight j ≠ k`. Avoids characteristic-2 degeneracy on `2 • X = 0`. -/
def IsGrade (k : ℤ) (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) : Prop :=
  ∀ i j : NuclearIdx ι_p ι_c ι_h, sectorWeight i - sectorWeight j ≠ k → X i j = 0

/-- Orthogonal entrywise projection onto grade `k ∈ {-2, -1, 0, 1, 2}`. -/
def gradeProj (k : ℤ) (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  fun i j => if sectorWeight i - sectorWeight j = k then X i j else 0

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] [Fintype ι_p] [Fintype ι_c]
  [Fintype ι_h] in
theorem isGrade_gradeProj (k : ℤ)
    (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    IsGrade k (gradeProj k X) := by
  intro i j hij
  simp [gradeProj, hij]

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] [Fintype ι_p] [Fintype ι_c]
  [Fintype ι_h] in
/-- Exact 5-grade decomposition `X = g_{-2} + g_{-1} + g_0 + g_1 + g_2`. -/
theorem sum_gradeProj (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    gradeProj (-2) X + gradeProj (-1) X + gradeProj 0 X + gradeProj 1 X + gradeProj 2 X = X := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [gradeProj, sectorWeight]

theorem adH5_eq_smul_of_isGrade {k : ℤ}
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k X) :
    adH5 X = k • X := by
  ext i j
  rw [adH5_apply, Matrix.smul_apply, zsmul_eq_mul]
  by_cases h : sectorWeight i - sectorWeight j = k
  · rw [h]
  · rw [hX i j h, mul_zero, mul_zero]

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] in
/-- **Multiplicative Grade-Additivity**: `IsGrade i X → IsGrade j Y → IsGrade (i + j) (X * Y)`. -/
theorem isGrade_mul {k₁ k₂ : ℤ}
    {X Y : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k₁ X) (hY : IsGrade k₂ Y) :
    IsGrade (k₁ + k₂) (X * Y) := by
  intro a c hac
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero ?_
  intro b _
  by_cases h1 : sectorWeight a - sectorWeight b = k₁
  · have h2 : sectorWeight b - sectorWeight c ≠ k₂ := by omega
    rw [hY b c h2, mul_zero]
  · rw [hX a b h1, zero_mul]

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] in
/-- **Lie-Bracket Grade-Additivity**: `[g_i, g_j] ⊆ g_{i+j}` over any `[Ring R]`. -/
theorem isGrade_bracket {k₁ k₂ : ℤ}
    {X Y : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k₁ X) (hY : IsGrade k₂ Y) :
    IsGrade (k₁ + k₂) (X * Y - Y * X) := by
  intro a c hac
  have hXY : (X * Y) a c = 0 := isGrade_mul hX hY a c hac
  have hYX : (Y * X) a c = 0 := isGrade_mul hY hX a c (by omega)
  simp [hXY, hYX]

omit [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h] [Fintype ι_p] [Fintype ι_c]
  [Fintype ι_h] in
theorem isGrade_out_of_range_eq_zero {k : ℤ} (hk : k < -2 ∨ 2 < k)
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k X) :
    X = 0 := by
  ext i j
  apply hX i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [sectorWeight] <;> rcases hk with hk | hk <;> omega

/-- Bosonic 3-graded reduction: on `g_{-2} ⊕ g_0 ⊕ g_2`, `adH5^3 X = 4 • adH5 X`. -/
theorem adH5_bosonic_cubic
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hneg1 : gradeProj (-1) X = 0) (hpos1 : gradeProj 1 X = 0) :
    adH5^[3] X = 4 • adH5 X := by
  ext i j
  rw [adH5_iterate_apply 3 X i j, Matrix.smul_apply, adH5_apply, nsmul_eq_mul]
  have hn1 : gradeProj (-1) X i j = 0 := congrArg (fun M => M i j) hneg1
  have hp1 : gradeProj 1 X i j = 0 := congrArg (fun M => M i j) hpos1
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp only [sectorWeight, gradeProj] at hn1 hp1 ⊢
  · simp
  · norm_num at hp1; simp [hp1]
  · norm_num; noncomm_ring
  · norm_num at hn1; simp [hn1]
  · simp
  · norm_num at hp1; simp [hp1]
  · norm_num; noncomm_ring
  · norm_num at hn1; simp [hn1]
  · simp

/-- Fermionic reflection reduction: on `g_{-1} ⊕ g_0 ⊕ g_1`, `adH5^3 X = adH5 X`. -/
theorem adH5_fermionic_cubic
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hneg2 : gradeProj (-2) X = 0) (hpos2 : gradeProj 2 X = 0) :
    adH5^[3] X = adH5 X := by
  ext i j
  rw [adH5_iterate_apply 3 X i j, adH5_apply]
  have hn2 : gradeProj (-2) X i j = 0 := congrArg (fun M => M i j) hneg2
  have hp2 : gradeProj 2 X i j = 0 := congrArg (fun M => M i j) hpos2
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp only [sectorWeight, gradeProj] at hn2 hp2 ⊢
  · simp
  · norm_num
  · norm_num at hp2; simp [hp2]
  · norm_num
  · simp
  · norm_num
  · norm_num at hn2; simp [hn2]
  · norm_num
  · simp

omit [DecidableEq ι_c] in
/-- Bosonic pair-creation sector `g_{+2}` equals `P₁ * X * P₂`. -/
theorem isGrade_two_iff_P1_X_P2
    (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    IsGrade 2 X ↔ nuclearP1 * X * nuclearP2 = X := by
  constructor
  · intro hX
    ext i j
    rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
      simp [nuclearP1, nuclearP2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
  · intro h i j hij
    have hij' := congrArg (fun M : Matrix _ _ R => M i j) h
    rw [← hij']
    rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh
    all_goals
      simp [nuclearP1, nuclearP2, Matrix.mul_apply, Fintype.sum_sum_type]
    exact False.elim (hij (by simp [sectorWeight]))

omit [DecidableEq ι_c] in
/-- Bosonic pair-annihilation sector `g_{-2}` equals `P₂ * X * P₁`. -/
theorem isGrade_neg_two_iff_P2_X_P1
    (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) :
    IsGrade (-2) X ↔ nuclearP2 * X * nuclearP1 = X := by
  constructor
  · intro hX
    ext i j
    rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
      simp [nuclearP1, nuclearP2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
    · exact (hX _ _ (by simp [sectorWeight])).symm
  · intro h i j hij
    have hij' := congrArg (fun M : Matrix _ _ R => M i j) h
    rw [← hij']
    rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh
    all_goals
      simp [nuclearP1, nuclearP2, Matrix.mul_apply, Fintype.sum_sum_type]
    exact False.elim (hij (by simp [sectorWeight]))

end MulOps

end RingCarrier

end FiveGradedNuclear

/-! ## Layer 4: $\mathbb{Z}_2$-Graded Superalgebra, Krein Super-Grassmannian & Plücker–Klein Quadric -/

section Z2SuperAndKreinGrassmannian

section Z2Superalgebra

variable {R : Type*} [Ring R]
variable {ι_p ι_c ι_h : Type*} [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h]

/-- Nuclear `ℤ₂`-grading parity operator `diag(I_p, -I_c, I_h)` separating bosonic
(`±2, 0`) and fermionic (`±1`) sectors. -/
def nuclearZ2Parity : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (-1)) 0 0 1

theorem nuclearZ2Parity_sq [Fintype ι_p] [Fintype ι_c] [Fintype ι_h] :
    (nuclearZ2Parity : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) *
      nuclearZ2Parity = 1 := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearZ2Parity, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Even grades `k ∈ {-2, 0, 2}` strictly commute with `nuclearZ2Parity`. -/
theorem nuclearZ2Parity_comm_of_even_grade [Fintype ι_p] [Fintype ι_c] [Fintype ι_h]
    {k : ℤ} (hk : k = -2 ∨ k = 0 ∨ k = 2)
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k X) :
    nuclearZ2Parity * X = X * nuclearZ2Parity := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearZ2Parity, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  all_goals
    rw [hX _ _ (by rcases hk with rfl | rfl | rfl <;> simp [sectorWeight])]
    simp

/-- Odd grades `k ∈ {-1, 1}` strictly anticommute with `nuclearZ2Parity`. -/
theorem nuclearZ2Parity_anticomm_of_odd_grade [Fintype ι_p] [Fintype ι_c] [Fintype ι_h]
    {k : ℤ} (hk : k = -1 ∨ k = 1)
    {X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    (hX : IsGrade k X) :
    nuclearZ2Parity * X = -(X * nuclearZ2Parity) := by
  ext i j
  rcases i with (ip | ic) | ih <;> rcases j with (jp | jc) | jh <;>
    simp [nuclearZ2Parity, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  all_goals
    rw [hX _ _ (by rcases hk with rfl | rfl <;> simp [sectorWeight])]
    simp

end Z2Superalgebra

section AbstractSupertrace

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- `ℤ₂`-graded supertrace `STr(X) = τ (Z * X)` induced by a parity operator `Z` and cyclic trace `τ`. -/
def z2Supertrace (τ : A →+ M) (Z X : A) : M :=
  τ (Z * X)

/-- `ℤ₂`-graded super-bracket `[X, Y]_s` (`XY + YX` when both `X, Y` are odd; `XY - YX` otherwise). -/
def superBracket (pX pY : Bool) (X Y : A) : A :=
  if pX && pY then X * Y + Y * X else X * Y - Y * X

/-- Homogeneous `ℤ₂` parity predicate relative to `Z`: `false` = even (`ZX = XZ`), `true` = odd (`ZX = -XZ`). -/
def HasZ2Parity (Z : A) (p : Bool) (X : A) : Prop :=
  if p then Z * X = -(X * Z) else Z * X = X * Z

/-- **Master Supertrace Vanishing Theorem**: for any homogeneous elements `X, Y` and cyclic
trace `τ`, `STr([X, Y]_s) = 0`. -/
theorem z2Supertrace_superBracket_eq_zero (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {Z X Y : A} {pX pY : Bool}
    (hX : HasZ2Parity Z pX X) (hY : HasZ2Parity Z pY Y) :
    z2Supertrace τ Z (superBracket pX pY X Y) = 0 := by
  unfold z2Supertrace superBracket
  cases pX <;> cases pY
  · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    have hX' : Z * X = X * Z := hX
    have h1 : Z * (X * Y - Y * X) = X * (Z * Y) - (Z * Y) * X := by
      calc
        Z * (X * Y - Y * X) = (Z * X) * Y - (Z * Y) * X := by noncomm_ring
        _ = (X * Z) * Y - (Z * Y) * X := by rw [hX']
        _ = X * (Z * Y) - (Z * Y) * X := by noncomm_ring
    rw [h1, map_sub, hcyc X (Z * Y), sub_self]
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hX' : Z * X = X * Z := hX
    have h1 : Z * (X * Y - Y * X) = X * (Z * Y) - (Z * Y) * X := by
      calc
        Z * (X * Y - Y * X) = (Z * X) * Y - (Z * Y) * X := by noncomm_ring
        _ = (X * Z) * Y - (Z * Y) * X := by rw [hX']
        _ = X * (Z * Y) - (Z * Y) * X := by noncomm_ring
    rw [h1, map_sub, hcyc X (Z * Y), sub_self]
  · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have hY' : Z * Y = Y * Z := hY
    have h1 : Z * (X * Y - Y * X) = (Z * X) * Y - Y * (Z * X) := by
      calc
        Z * (X * Y - Y * X) = (Z * X) * Y - (Z * Y) * X := by noncomm_ring
        _ = (Z * X) * Y - (Y * Z) * X := by rw [hY']
        _ = (Z * X) * Y - Y * (Z * X) := by noncomm_ring
    rw [h1, map_sub, hcyc (Z * X) Y, sub_self]
  · simp only [Bool.and_self, ↓reduceIte]
    have hX' : Z * X = -(X * Z) := hX
    have h1 : Z * (X * Y + Y * X) = (Z * Y) * X - X * (Z * Y) := by
      calc
        Z * (X * Y + Y * X) = (Z * X) * Y + (Z * Y) * X := by noncomm_ring
        _ = (-(X * Z)) * Y + (Z * Y) * X := by rw [hX']
        _ = (Z * Y) * X - X * (Z * Y) := by noncomm_ring
    rw [h1, map_sub, hcyc (Z * Y) X, sub_self]

end AbstractSupertrace

section ConcreteNuclearSupertrace

variable {R : Type*} [CommRing R]
variable {ι_p ι_c ι_h : Type*} [Fintype ι_p] [Fintype ι_c] [Fintype ι_h]
variable [DecidableEq ι_p] [DecidableEq ι_c] [DecidableEq ι_h]

/-- Nuclear matrix supertrace `STr(X) = Tr(Z₂ * X)` on `(ι_p ⊕ ι_c) ⊕ ι_h`. -/
def nuclearSupertrace (X : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R) : R :=
  Matrix.trace (nuclearZ2Parity * X)

/-- Every homogeneous super-bracket in the nuclear carrier has vanishing supertrace. -/
theorem nuclearSupertrace_superBracket_eq_zero
    {X Y : Matrix (NuclearIdx ι_p ι_c ι_h) (NuclearIdx ι_p ι_c ι_h) R}
    {pX pY : Bool}
    (hX : HasZ2Parity nuclearZ2Parity pX X)
    (hY : HasZ2Parity nuclearZ2Parity pY Y) :
    nuclearSupertrace (superBracket pX pY X Y) = 0 := by
  change z2Supertrace (Matrix.traceAddMonoidHom _ R) nuclearZ2Parity
    (superBracket pX pY X Y) = 0
  exact z2Supertrace_superBracket_eq_zero (Matrix.traceAddMonoidHom _ R)
    (fun A B => Matrix.trace_mul_comm A B) hX hY

end ConcreteNuclearSupertrace

section KreinSuperGrassmannian

variable {m n : Type*}

/-- Predicate characterizing an `η`-Krein super-Grassmannian projector: idempotent and
Krein-self-adjoint (`R^[η] = R`). -/
structure IsKreinSuperProjector [Fintype m] [DecidableEq m] (η R : Matrix m m ℝ) : Prop where
  idem : R * R = R
  krein_selfAdj : kreinAdj η R = R

/-- Conjugation by a Krein-unitary matrix (`U^[η] * U = 1`, `U * U^[η] = 1`) preserves
`IsKreinSuperProjector`. -/
theorem isKreinSuperProjector_conj [Fintype m] [DecidableEq m] {η R U : Matrix m m ℝ}
    (hη : η * η = 1) (hηT : ηᵀ = η)
    (hU1 : kreinAdj η U * U = 1)
    (hR : IsKreinSuperProjector η R) :
    IsKreinSuperProjector η (U * R * kreinAdj η U) where
  idem := by
    calc
      (U * R * kreinAdj η U) * (U * R * kreinAdj η U)
        = U * R * (kreinAdj η U * U) * R * kreinAdj η U := by simp only [Matrix.mul_assoc]
      _ = U * R * 1 * R * kreinAdj η U := by rw [hU1]
      _ = U * (R * R) * kreinAdj η U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * R * kreinAdj η U := by rw [hR.idem]
  krein_selfAdj := by
    rw [kreinAdj_mul hη, kreinAdj_mul hη, kreinAdj_involutive hη hηT U, hR.krein_selfAdj,
      Matrix.mul_assoc]

/-- Graph-section frame `Z₀(X) = [1; X]` on doubled space `n ⊕ n`. -/
def kreinGraphFrame [DecidableEq n] (X : Matrix n n ℝ) : Matrix (n ⊕ n) n ℝ :=
  fun i j => match i with
    | Sum.inl a => (1 : Matrix n n ℝ) a j
    | Sum.inr b => X b j

/-- General split-signature metric `diag(η_base, -η_comp)`. -/
def splitKreinMetric (η_base η_comp : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks η_base 0 0 (-η_comp)

/-- **Krein Gram Identity**: `Z₀(X)ᵀ * diag(η_base, -η_comp) * Z₀(X) = η_base - Xᵀ * η_comp * X`. -/
theorem kreinGraphFrame_gram_eq [Fintype n] [DecidableEq n]
    (η_base η_comp X : Matrix n n ℝ) :
    (kreinGraphFrame X)ᵀ * splitKreinMetric η_base η_comp * kreinGraphFrame X =
      η_base - Xᵀ * η_comp * X := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, splitKreinMetric, kreinGraphFrame,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.sub_apply]
  have hL :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * η_base x₁ x) +
          ∑ x₁ : n, X x₁ i * (0 : ℝ)) * (1 : Matrix n n ℝ) x j) = η_base i j := by
    simp [Matrix.one_apply]
  have hR :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * (0 : ℝ)) +
          ∑ x₁ : n, X x₁ i * (-η_comp x₁ x)) * X x j) =
        -(∑ x : n, (∑ x₁ : n, X x₁ i * η_comp x₁ x) * X x j) := by
    simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib,
      neg_mul]
  rw [hL, hR, sub_eq_add_neg]

theorem kreinGraphFrame_etaSplit_gram_eq [Fintype n] [DecidableEq n] (η X : Matrix n n ℝ) :
    (kreinGraphFrame X)ᵀ * etaSplit η * kreinGraphFrame X = η - Xᵀ * η * X :=
  kreinGraphFrame_gram_eq η η X

theorem kreinGraphFrame_kreinEta_gram_eq [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    (kreinGraphFrame X)ᵀ * kreinEta * kreinGraphFrame X = 1 - Xᵀ * X := by
  simpa only [kreinEta, Matrix.mul_one] using kreinGraphFrame_etaSplit_gram_eq 1 X

/-- Explicit graph-chart Krein Grassmannian projector `P(X) = Z₀(X) * G⁻¹ * Z₀(X)ᵀ * etaSplit η`. -/
def kreinGraphProjector [Fintype n] [DecidableEq n] (η X Ginv : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η

theorem isKreinSuperProjector_kreinGraphProjector [Fintype n] [DecidableEq n]
    {η X Ginv : Matrix n n ℝ}
    (hη : η * η = 1) (hηT : ηᵀ = η)
    (hGinv : Ginv * (η - Xᵀ * η * X) = 1) (hGinvT : Ginvᵀ = Ginv) :
    IsKreinSuperProjector (etaSplit η) (kreinGraphProjector η X Ginv) where
  idem := by
    have hGram : (kreinGraphFrame X)ᵀ * etaSplit η * kreinGraphFrame X = η - Xᵀ * η * X :=
      kreinGraphFrame_etaSplit_gram_eq η X
    unfold kreinGraphProjector
    calc
      (kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η) *
          (kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η)
        = kreinGraphFrame X *
            (Ginv * ((kreinGraphFrame X)ᵀ * etaSplit η * kreinGraphFrame X)) *
            Ginv * (kreinGraphFrame X)ᵀ * etaSplit η := by simp only [Matrix.mul_assoc]
      _ = kreinGraphFrame X * (1 : Matrix n n ℝ) * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η := by
          rw [hGram, hGinv]
      _ = kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η := by
          rw [Matrix.mul_one]
  krein_selfAdj := by
    unfold kreinAdj kreinGraphProjector
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, etaSplit_transpose hηT, hGinvT]
    calc
      etaSplit η * (etaSplit η * (kreinGraphFrame X * (Ginv * (kreinGraphFrame X)ᵀ))) *
          etaSplit η
        = (etaSplit η * etaSplit η) *
            (kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * (kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η) := by
          rw [etaSplit_sq hη]
      _ = kreinGraphFrame X * Ginv * (kreinGraphFrame X)ᵀ * etaSplit η := Matrix.one_mul _

end KreinSuperGrassmannian

section KreinSuperGrassmannianWitness

/-- Concrete constructive witness of a `kreinEta`-Krein super-Grassmannian projector
`diag(1, 0)` on `Fin 1 ⊕ Fin 1` (zero ambient section variables). -/
theorem isKreinSuperProjector_fin1_witness :
    IsKreinSuperProjector (kreinEta (n := Fin 1))
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0) := by
  constructor
  · simp [Matrix.fromBlocks_multiply]
  · unfold kreinAdj kreinEta etaSplit
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

end KreinSuperGrassmannianWitness

section PluckerKlein

variable {R : Type*} [CommRing R]

/-- `2×2` Plücker minor `p_{ab} = W_{0a} W_{1b} - W_{0b} W_{1a}` of a `2×4` frame `W`. -/
def pluckerMinor (W : Matrix (Fin 2) (Fin 4) R) (a b : Fin 4) : R :=
  W 0 a * W 1 b - W 0 b * W 1 a

/-- **Plücker–Klein Quadric Incidence Identity**: every `2×4` frame satisfies
`p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂ = 0`. -/
theorem plucker_klein_identity (W : Matrix (Fin 2) (Fin 4) R) :
    pluckerMinor W 0 1 * pluckerMinor W 2 3 -
      pluckerMinor W 0 2 * pluckerMinor W 1 3 +
      pluckerMinor W 0 3 * pluckerMinor W 1 2 = 0 := by
  unfold pluckerMinor
  ring

/-- `2×4` homogeneous graph-section matrix `[I₂ | X]` for `X : Matrix (Fin 2) (Fin 2) R`. -/
def graphSection2x4 (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 4) R :=
  ![![1, 0, X 0 0, X 0 1], ![0, 1, X 1 0, X 1 1]]

theorem graphSection2x4_p01 (X : Matrix (Fin 2) (Fin 2) R) :
    pluckerMinor (graphSection2x4 X) 0 1 = 1 := by
  simp [pluckerMinor, graphSection2x4]

theorem graphSection2x4_p23_eq_det (X : Matrix (Fin 2) (Fin 2) R) :
    pluckerMinor (graphSection2x4 X) 2 3 = X.det := by
  simp [pluckerMinor, graphSection2x4, Matrix.det_fin_two]

/-- Every `2×2` graph section `[I₂ | X]` satisfies the quadratic Plücker–Klein determinant incidence. -/
theorem graphSection2x4_plucker_klein (X : Matrix (Fin 2) (Fin 2) R) :
    pluckerMinor (graphSection2x4 X) 0 1 * X.det -
      pluckerMinor (graphSection2x4 X) 0 2 * pluckerMinor (graphSection2x4 X) 1 3 +
      pluckerMinor (graphSection2x4 X) 0 3 * pluckerMinor (graphSection2x4 X) 1 2 = 0 := by
  rw [← graphSection2x4_p23_eq_det X]
  exact plucker_klein_identity (graphSection2x4 X)

end PluckerKlein

end Z2SuperAndKreinGrassmannian

/-! ## Layer 5: Para-Kähler Base (`[Ring A]` with Cyclic Trace `τ : A →+ M`) -/

section ParaKahlerBase

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- Doubled-tangent para-complex involution `K_tan (δX, δY) = (δX, -δY)`. -/
def K_tan (v : A × A) : A × A :=
  (v.1, -v.2)

@[simp] theorem K_tan_involutive (v : A × A) : K_tan (K_tan v) = v := by
  ext <;> simp [K_tan]

@[simp] theorem K_tan_add (v₁ v₂ : A × A) : K_tan (v₁ + v₂) = K_tan v₁ + K_tan v₂ := by
  ext <;> simp [K_tan]
  abel

@[simp] theorem K_tan_neg (v : A × A) : K_tan (-v) = -K_tan v := by
  ext <;> simp [K_tan]

/-- Neutral pseudo-Riemannian metric `g_U((δX₁, δY₁), (δX₂, δY₂)) = τ(δX₁ δY₂ + δY₁ δX₂)`. -/
def gU (τ : A →+ M) (v₁ v₂ : A × A) : M :=
  τ (v₁.1 * v₂.2 + v₁.2 * v₂.1)

/-- Canonical symplectic 2-form `ω_U(v₁, v₂) = g_U(K_tan v₁, v₂)`. -/
def omegaU (τ : A →+ M) (v₁ v₂ : A × A) : M :=
  gU τ (K_tan v₁) v₂

theorem gU_symm (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (v₁ v₂ : A × A) :
    gU τ v₁ v₂ = gU τ v₂ v₁ := by
  unfold gU
  rw [map_add, map_add, hcyc v₁.1 v₂.2, hcyc v₁.2 v₂.1, add_comm]

theorem gU_K_tan_anti_inv (τ : A →+ M) (v₁ v₂ : A × A) :
    gU τ (K_tan v₁) (K_tan v₂) = -gU τ v₁ v₂ := by
  unfold gU K_tan
  simp only [mul_neg, neg_mul, ← neg_add, map_neg]

theorem omegaU_skew (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (v₁ v₂ : A × A) :
    omegaU τ v₁ v₂ = -omegaU τ v₂ v₁ := by
  unfold omegaU gU K_tan
  simp only [neg_mul, map_add, map_neg]
  rw [hcyc v₂.1 v₁.2, hcyc v₂.2 v₁.1]
  abel

theorem omegaU_K_tan_anti_inv (τ : A →+ M) (v₁ v₂ : A × A) :
    omegaU τ (K_tan v₁) (K_tan v₂) = -omegaU τ v₁ v₂ := by
  unfold omegaU
  rw [K_tan_involutive]
  conv_rhs => rw [← K_tan_involutive v₂]
  rw [gU_K_tan_anti_inv, neg_neg]

theorem gU_eq_neg_omegaU_K_tan (τ : A →+ M) (v₁ v₂ : A × A) :
    gU τ v₁ v₂ = -omegaU τ v₁ (K_tan v₂) := by
  unfold omegaU
  rw [gU_K_tan_anti_inv, neg_neg]

/-- Lagrangian vanishing of `gU` on `T^+ = {v | v.2 = 0}`. -/
theorem gU_TPlus_vanish (τ : A →+ M) {v₁ v₂ : A × A}
    (hv₁ : v₁.2 = 0) (hv₂ : v₂.2 = 0) :
    gU τ v₁ v₂ = 0 := by
  simp [gU, hv₁, hv₂]

/-- Lagrangian vanishing of `gU` on `T^- = {v | v.1 = 0}`. -/
theorem gU_TMinus_vanish (τ : A →+ M) {v₁ v₂ : A × A}
    (hv₁ : v₁.1 = 0) (hv₂ : v₂.1 = 0) :
    gU τ v₁ v₂ = 0 := by
  simp [gU, hv₁, hv₂]

/-- Lagrangian vanishing of `ω_U` on `T^+ = {v | v.2 = 0}`. -/
theorem omegaU_TPlus_vanish (τ : A →+ M) {v₁ v₂ : A × A}
    (hv₁ : v₁.2 = 0) (hv₂ : v₂.2 = 0) :
    omegaU τ v₁ v₂ = 0 := by
  simp [omegaU, gU, K_tan, hv₁, hv₂]

/-- Lagrangian vanishing of `ω_U` on `T^- = {v | v.1 = 0}`. -/
theorem omegaU_TMinus_vanish (τ : A →+ M) {v₁ v₂ : A × A}
    (hv₁ : v₁.1 = 0) (hv₂ : v₂.1 = 0) :
    omegaU τ v₁ v₂ = 0 := by
  simp [omegaU, gU, K_tan, hv₁, hv₂]

/-- Eigenspace Lagrangian isotropy on `T^+ = {v | K_tan v = v}` (up to 2-torsion). -/
theorem omegaU_two_mul_eq_zero_of_K_tan_pos (τ : A →+ M)
    {v₁ v₂ : A × A} (hv₁ : K_tan v₁ = v₁) (hv₂ : K_tan v₂ = v₂) :
    (2 : ℕ) • omegaU τ v₁ v₂ = 0 := by
  have h1 : omegaU τ (K_tan v₁) (K_tan v₂) = omegaU τ v₁ v₂ := by rw [hv₁, hv₂]
  rw [omegaU_K_tan_anti_inv] at h1
  have h2 : omegaU τ v₁ v₂ + omegaU τ v₁ v₂ = 0 := eq_neg_iff_add_eq_zero.mp h1.symm
  simpa [two_nsmul] using h2

/-- Eigenspace Lagrangian isotropy on `T^- = {v | K_tan v = -v}` (up to 2-torsion). -/
theorem omegaU_two_mul_eq_zero_of_K_tan_neg (τ : A →+ M)
    {v₁ v₂ : A × A} (hv₁ : K_tan v₁ = -v₁) (hv₂ : K_tan v₂ = -v₂) :
    (2 : ℕ) • omegaU τ v₁ v₂ = 0 := by
  have hneg : omegaU τ (-v₁) (-v₂) = omegaU τ v₁ v₂ := by
    unfold omegaU gU K_tan
    simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, neg_mul, mul_neg]
  have h1 : omegaU τ (K_tan v₁) (K_tan v₂) = omegaU τ v₁ v₂ := by rw [hv₁, hv₂, hneg]
  rw [omegaU_K_tan_anti_inv] at h1
  have h2 : omegaU τ v₁ v₂ + omegaU τ v₁ v₂ = 0 := eq_neg_iff_add_eq_zero.mp h1.symm
  simpa [two_nsmul] using h2

end ParaKahlerBase

end InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearSuperGrassmannian
