/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Bell / CHSH Inequality (`|S| ≤ 2`) vs. Quantum Tsirelson Violation (`2√2`)

This module formalizes Bell's theorem and its dependence on incompatible
non-commuting quantum observables:

1. **Classical LHV CHSH bound (`|S_LHV| ≤ 2`):** proved both pointwise for
   deterministic local response values `a₀, a₁, b₀, b₁ ∈ [-1, 1]` and for any
   finite hidden-variable probability distribution `(p, A₀, A₁, B₀, B₁)`.
2. **Exact Landau–Tsirelson operator square identity:** on the two-qubit
   Kronecker carrier `Mat4Bell = Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`,
   for any involutive local observables `Aᵢ² = 1`, `Bⱼ² = 1`,
   `B_CHSH² = 4·I₄ - [A₀⊗I, A₁⊗I] * [I⊗B₀, I⊗B₁]`.
   Incompatible Pauli settings (`[σ_z, σ_x] = 2i σ_y ≠ 0`) are therefore
   necessary to surpass the classical bound `2`.
3. **Bell state Tsirelson violation (`2√2 > 2`) and no-LHV theorem:** on
   `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` with `B₀ = (σ_z + σ_x)/√2`, `B₁ = (σ_z - σ_x)/√2`,
   `⟨Φ⁺ | B_CHSH | Φ⁺⟩ = 2√2 > 2`, ruling out any finite LHV probability model.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Quantum.BellCHSHNonlocality

open Matrix
open scoped Kronecker
open InfoGeometry.Algebra.FiniteSpin

local notation "QubitPair" => Fin 2 × Fin 2
local notation "Mat4Bell" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ## 1. Pure scalar helpers & classical LHV CHSH bound -/

private lemma scalar_chsh_factor (a₀ a₁ b₀ b₁ : ℝ) :
    a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by
  ring

private lemma scalar_chsh_abs_le_two
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  rw [scalar_chsh_factor]
  have htri : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| :=
    abs_add_le _ _
  have h1 : |a₀ * (b₀ + b₁)| ≤ |b₀ + b₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha₀
  have h2 : |a₁ * (b₀ - b₁)| ≤ |b₀ - b₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha₁
  have hb₀' := abs_le.mp hb₀
  have hb₁' := abs_le.mp hb₁
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rcases le_total 0 (b₀ + b₁) with hp | hp <;>
      rcases le_total 0 (b₀ - b₁) with hm | hm
    · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith [hb₀'.2]
    · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith [hb₁'.2]
    · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith [hb₁'.1]
    · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith [hb₀'.1]
  linarith

private lemma scalar_inv_sqrt2_sq :
    ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

private lemma scalar_tsirelson_value :
    (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹ =
      2 * Real.sqrt 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

/-- Exact strict violation of the Bell bound: `2 < 2√2`. -/
theorem tsirelson_exceeds_bell_bound : (2 : ℝ) < 2 * Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Pointwise CHSH combination `a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁`. -/
def chshPointwise (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁

/-- Deterministic LHV CHSH bound: `|a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁| ≤ 2` whenever
all local responses take values in `[-1, 1]`. -/
theorem deterministic_chsh_bound
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |chshPointwise a₀ a₁ b₀ b₁| ≤ 2 :=
  scalar_chsh_abs_le_two ha₀ ha₁ hb₀ hb₁

/-- Ensemble LHV correlator `E(A, B) = ∑ λ, p(λ) A(λ) B(λ)`. -/
def lhvCorrelator {n : ℕ} (p A B : Fin n → ℝ) : ℝ :=
  ∑ l, p l * (A l * B l)

/-- Ensemble LHV CHSH parameter `S = E(A₀, B₀) + E(A₀, B₁) + E(A₁, B₀) - E(A₁, B₁)`. -/
def lhvCHSH {n : ℕ} (p A₀ A₁ B₀ B₁ : Fin n → ℝ) : ℝ :=
  lhvCorrelator p A₀ B₀ + lhvCorrelator p A₀ B₁ +
    lhvCorrelator p A₁ B₀ - lhvCorrelator p A₁ B₁

/-- **Classical Bell / CHSH theorem:** any finite convex probability mixture of
bounded local responses `A_i(λ), B_j(λ) ∈ [-1, 1]` satisfies `|S_LHV| ≤ 2`. -/
theorem lhv_chsh_bound
    {n : ℕ} (p A₀ A₁ B₀ B₁ : Fin n → ℝ)
    (hp_nonneg : ∀ l, 0 ≤ p l)
    (hp_sum : ∑ l, p l = 1)
    (hA₀ : ∀ l, |A₀ l| ≤ 1)
    (hA₁ : ∀ l, |A₁ l| ≤ 1)
    (hB₀ : ∀ l, |B₀ l| ≤ 1)
    (hB₁ : ∀ l, |B₁ l| ≤ 1) :
    |lhvCHSH p A₀ A₁ B₀ B₁| ≤ 2 := by
  have hrewrite :
      lhvCHSH p A₀ A₁ B₀ B₁ =
        ∑ l, p l * chshPointwise (A₀ l) (A₁ l) (B₀ l) (B₁ l) := by
    unfold lhvCHSH lhvCorrelator chshPointwise
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_add, mul_sub]
  rw [hrewrite]
  have htri : |∑ l, p l * chshPointwise (A₀ l) (A₁ l) (B₀ l) (B₁ l)| ≤
      ∑ l, |p l * chshPointwise (A₀ l) (A₁ l) (B₀ l) (B₁ l)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm :
      ∑ l, |p l * chshPointwise (A₀ l) (A₁ l) (B₀ l) (B₁ l)| ≤ ∑ l, p l * 2 := by
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul, abs_of_nonneg (hp_nonneg l)]
    exact mul_le_mul_of_nonneg_left
      (deterministic_chsh_bound (hA₀ l) (hA₁ l) (hB₀ l) (hB₁ l)) (hp_nonneg l)
  have hsum2 : ∑ l, p l * 2 = 2 := by
    rw [← Finset.sum_mul, hp_sum, one_mul]
  linarith

/-! ## 2. Pauli algebra, incompatible settings, and Landau–Tsirelson identity -/

def pauliId : Mat2C := !![1, 0; 0, 1]
def pauliX : Mat2C := !![0, 1; 1, 0]
def pauliY : Mat2C := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Mat2C := !![1, 0; 0, -1]

theorem pauliId_eq_one : pauliId = (1 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliId]

theorem pauliX_sq : pauliX * pauliX = (1 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_sq : pauliZ * pauliZ = (1 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(Complex.I • pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Incompatible Pauli commutator `[σ_z, σ_x] = 2i σ_y`. -/
theorem pauliZ_pauliX_commutator :
    pauliZ * pauliX - pauliX * pauliZ = ((2 : ℂ) * Complex.I) • pauliY := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, sub_neg_eq_add, ← add_smul, ← two_mul]

/-- Closed non-commutativity witness for `Mat2C`: `σ_z σ_x ≠ σ_x σ_z`. -/
theorem pauliZ_pauliX_noncomm_witness :
    pauliZ * pauliX ≠ pauliX * pauliZ := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Closed non-commutativity witness for `Mat4Bell`: `(σ_z ⊗ I) * (σ_x ⊗ I) ≠ (σ_x ⊗ I) * (σ_z ⊗ I)`. -/
theorem mat4Bell_noncomm_witness :
    (pauliZ ⊗ₖ pauliId) * (pauliX ⊗ₖ pauliId) ≠
      (pauliX ⊗ₖ pauliId) * (pauliZ ⊗ₖ pauliId) := by
  intro hEq
  have h01 := congrArg (fun M : Mat4Bell => M (0, 0) (1, 0)) hEq
  simp [pauliZ, pauliX, pauliId, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type] at h01
  norm_num at h01

/-- Two-qubit CHSH Bell operator `(A₀ ⊗ I)(I ⊗ B₀) + (A₀ ⊗ I)(I ⊗ B₁) + (A₁ ⊗ I)(I ⊗ B₀) - (A₁ ⊗ I)(I ⊗ B₁)`. -/
def chshOp (A₀ A₁ B₀ B₁ : Mat2C) : Mat4Bell :=
  (A₀ ⊗ₖ pauliId) * (pauliId ⊗ₖ B₀) +
    (A₀ ⊗ₖ pauliId) * (pauliId ⊗ₖ B₁) +
    (A₁ ⊗ₖ pauliId) * (pauliId ⊗ₖ B₀) -
    (A₁ ⊗ₖ pauliId) * (pauliId ⊗ₖ B₁)

private lemma alice_sq_eq_one {A : Mat2C} (hA : A * A = 1) :
    (A ⊗ₖ pauliId) * (A ⊗ₖ pauliId) = (1 : Mat4Bell) := by
  rw [← Matrix.mul_kronecker_mul, hA, pauliId_eq_one, mul_one, Matrix.one_kronecker_one]

private lemma bob_sq_eq_one {B : Mat2C} (hB : B * B = 1) :
    (pauliId ⊗ₖ B) * (pauliId ⊗ₖ B) = (1 : Mat4Bell) := by
  rw [← Matrix.mul_kronecker_mul, hB, pauliId_eq_one, mul_one, Matrix.one_kronecker_one]

private lemma alice_commutes_bob (A B : Mat2C) :
    (A ⊗ₖ pauliId) * (pauliId ⊗ₖ B) = (pauliId ⊗ₖ B) * (A ⊗ₖ pauliId) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliId_eq_one]
  simp only [mul_one, one_mul]

/-- **Landau–Tsirelson operator identity:**
For any involutive local qubit observables `Aᵢ² = 1`, `Bⱼ² = 1`,
`B_CHSH² = 4·I₄ - [A₀⊗I, A₁⊗I] * [I⊗B₀, I⊗B₁]`.
Thus commuting measurements (`[A₀, A₁] = 0` or `[B₀, B₁] = 0`) collapse `B_CHSH² = 4·I₄`. -/
theorem landau_tsirelson_identity
    (A₀ A₁ B₀ B₁ : Mat2C)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1) :
    chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁ =
      (4 : ℂ) • (1 : Mat4Bell) -
        ((A₀ ⊗ₖ pauliId) * (A₁ ⊗ₖ pauliId) - (A₁ ⊗ₖ pauliId) * (A₀ ⊗ₖ pauliId)) *
          ((pauliId ⊗ₖ B₀) * (pauliId ⊗ₖ B₁) - (pauliId ⊗ₖ B₁) * (pauliId ⊗ₖ B₀)) := by
  set a0 : Mat4Bell := A₀ ⊗ₖ pauliId
  set a1 : Mat4Bell := A₁ ⊗ₖ pauliId
  set b0 : Mat4Bell := pauliId ⊗ₖ B₀
  set b1 : Mat4Bell := pauliId ⊗ₖ B₁
  have ha0 : a0 * a0 = 1 := alice_sq_eq_one hA₀
  have ha1 : a1 * a1 = 1 := alice_sq_eq_one hA₁
  have hb0 : b0 * b0 = 1 := bob_sq_eq_one hB₀
  have hb1 : b1 * b1 = 1 := bob_sq_eq_one hB₁
  have hc00 : a0 * b0 = b0 * a0 := alice_commutes_bob A₀ B₀
  have hc01 : a0 * b1 = b1 * a0 := alice_commutes_bob A₀ B₁
  have hc10 : a1 * b0 = b0 * a1 := alice_commutes_bob A₁ B₀
  have hc11 : a1 * b1 = b1 * a1 := alice_commutes_bob A₁ B₁
  unfold chshOp
  change (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) *
      (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) =
    (4 : ℂ) • (1 : Mat4Bell) - (a0 * a1 - a1 * a0) * (b0 * b1 - b1 * b0)
  have hmid :
      (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) *
          (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) =
        (a0 * (b0 + b1) + a1 * (b0 - b1)) * (a0 * (b0 + b1) + a1 * (b0 - b1)) := by
    simp only [mul_add, mul_sub, add_mul, sub_mul]
    abel
  rw [hmid]
  calc
    (a0 * (b0 + b1) + a1 * (b0 - b1)) * (a0 * (b0 + b1) + a1 * (b0 - b1))
        = (a0 * (b0 + b1)) * (a0 * (b0 + b1)) +
            (a0 * (b0 + b1)) * (a1 * (b0 - b1)) +
            (a1 * (b0 - b1)) * (a0 * (b0 + b1)) +
            (a1 * (b0 - b1)) * (a1 * (b0 - b1)) := by
          simp only [add_mul, mul_add]
          abel
    _ = ((b0 + b1) * (b0 + b1) + (b0 - b1) * (b0 - b1)) +
          (a0 * a1 - a1 * a0) * (b1 * b0 - b0 * b1) := by
          have hab0 : (b0 + b1) * a0 = a0 * (b0 + b1) := by
            simp only [add_mul, mul_add, hc00, hc01]
          have hab1 : (b0 - b1) * a1 = a1 * (b0 - b1) := by
            simp only [sub_mul, mul_sub, hc10, hc11]
          have hcA0b : (b0 + b1) * a1 = a1 * (b0 + b1) := by
            simp only [add_mul, mul_add, hc10, hc11]
          have hcA1b : (b0 - b1) * a0 = a0 * (b0 - b1) := by
            simp only [sub_mul, mul_sub, hc00, hc01]
          have ht1 : (a0 * (b0 + b1)) * (a0 * (b0 + b1)) = (b0 + b1) * (b0 + b1) := by
            calc
              (a0 * (b0 + b1)) * (a0 * (b0 + b1))
                  = (a0 * ((b0 + b1) * a0)) * (b0 + b1) := by simp only [mul_assoc]
              _ = (a0 * (a0 * (b0 + b1))) * (b0 + b1) := by rw [hab0]
              _ = ((a0 * a0) * (b0 + b1)) * (b0 + b1) := by rw [← mul_assoc a0 a0 (b0 + b1)]
              _ = (b0 + b1) * (b0 + b1) := by rw [ha0, one_mul]
          have ht4 : (a1 * (b0 - b1)) * (a1 * (b0 - b1)) = (b0 - b1) * (b0 - b1) := by
            calc
              (a1 * (b0 - b1)) * (a1 * (b0 - b1))
                  = (a1 * ((b0 - b1) * a1)) * (b0 - b1) := by simp only [mul_assoc]
              _ = (a1 * (a1 * (b0 - b1))) * (b0 - b1) := by rw [hab1]
              _ = ((a1 * a1) * (b0 - b1)) * (b0 - b1) := by rw [← mul_assoc a1 a1 (b0 - b1)]
              _ = (b0 - b1) * (b0 - b1) := by rw [ha1, one_mul]
          have ht2 : (a0 * (b0 + b1)) * (a1 * (b0 - b1)) =
              (a0 * a1) * ((b0 + b1) * (b0 - b1)) := by
            calc
              (a0 * (b0 + b1)) * (a1 * (b0 - b1))
                  = (a0 * ((b0 + b1) * a1)) * (b0 - b1) := by simp only [mul_assoc]
              _ = (a0 * (a1 * (b0 + b1))) * (b0 - b1) := by rw [hcA0b]
              _ = (a0 * a1) * ((b0 + b1) * (b0 - b1)) := by simp only [mul_assoc]
          have ht3 : (a1 * (b0 - b1)) * (a0 * (b0 + b1)) =
              (a1 * a0) * ((b0 - b1) * (b0 + b1)) := by
            calc
              (a1 * (b0 - b1)) * (a0 * (b0 + b1))
                  = (a1 * ((b0 - b1) * a0)) * (b0 + b1) := by simp only [mul_assoc]
              _ = (a1 * (a0 * (b0 - b1))) * (b0 + b1) := by rw [hcA1b]
              _ = (a1 * a0) * ((b0 - b1) * (b0 + b1)) := by simp only [mul_assoc]
          rw [ht1, ht4, ht2, ht3]
          have hbb_plus : (b0 + b1) * (b0 - b1) = b1 * b0 - b0 * b1 := by
            rw [mul_sub, add_mul, add_mul, hb0, hb1]
            abel
          have hbb_minus : (b0 - b1) * (b0 + b1) = -(b1 * b0 - b0 * b1) := by
            rw [mul_add, sub_mul, sub_mul, hb0, hb1]
            abel
          rw [hbb_plus, hbb_minus, mul_neg]
          rw [sub_mul (a0 * a1) (a1 * a0) (b1 * b0 - b0 * b1)]
          abel
    _ = (4 : ℂ) • (1 : Mat4Bell) - (a0 * a1 - a1 * a0) * (b0 * b1 - b1 * b0) := by
          have hsum4 : (b0 + b1) * (b0 + b1) + (b0 - b1) * (b0 - b1) = (4 : ℂ) • (1 : Mat4Bell) := by
            have h4 : (4 : ℂ) • (1 : Mat4Bell) = 1 + 1 + 1 + 1 := by
              have h4c : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
              rw [h4c, add_smul, add_smul, add_smul, one_smul]
            rw [h4]
            simp only [add_mul, mul_add, sub_mul, mul_sub, hb0, hb1]
            abel
          have hflip : b1 * b0 - b0 * b1 = -(b0 * b1 - b1 * b0) := by abel
          rw [hsum4, hflip, mul_neg, ← sub_eq_add_neg]

/-! ## 3. Bell state Tsirelson violation (`2√2`) and no-LHV theorem -/

def invSqrt2C : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

def tsirelsonB₀ : Mat2C := invSqrt2C • (pauliZ + pauliX)
def tsirelsonB₁ : Mat2C := invSqrt2C • (pauliZ - pauliX)

def bellPhiPlusVec : QubitPair → ℂ :=
  fun p => if p = (0, 0) ∨ p = (1, 1) then invSqrt2C else 0

/-- Expectation value `⟨ψ | M | ψ⟩ = ∑ i, star (ψ i) * (M *ᵥ ψ) i`. -/
def expectation (M : Mat4Bell) (ψ : QubitPair → ℂ) : ℂ :=
  ∑ i : QubitPair, star (ψ i) * (M *ᵥ ψ) i

private lemma invSqrt2C_sq : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
  unfold invSqrt2C
  rw [← Complex.ofReal_mul, scalar_inv_sqrt2_sq]
  push_cast
  norm_num

private lemma invSqrt2C_three : invSqrt2C * invSqrt2C * invSqrt2C = (1 / 2 : ℂ) * invSqrt2C := by
  rw [invSqrt2C_sq]

theorem tsirelsonB₀_sq : tsirelsonB₀ * tsirelsonB₀ = (1 : Mat2C) := by
  unfold tsirelsonB₀
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2C_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX] <;> norm_num

theorem tsirelsonB₁_sq : tsirelsonB₁ * tsirelsonB₁ = (1 : Mat2C) := by
  unfold tsirelsonB₁
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2C_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX] <;> norm_num

private lemma invSqrt2C_conj : star invSqrt2C = invSqrt2C :=
  Complex.conj_ofReal _

private lemma complex_inv_sqrt2_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹) = invSqrt2C := by simp [invSqrt2C]
  rw [h, invSqrt2C_sq]

private lemma complex_two_inv_sqrt2_cube :
    ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) +
      ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) =
        ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [← mul_assoc, complex_inv_sqrt2_sq]
  ring

private lemma complex_two_neg_inv_sqrt2_cube :
    -((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) +
      -((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)) =
        -((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [← mul_assoc, complex_inv_sqrt2_sq]
  ring

theorem bellPhiPlus_norm_sq :
    ∑ i : QubitPair, star (bellPhiPlusVec i) * bellPhiPlusVec i = 1 := by
  simp [bellPhiPlusVec, Fintype.sum_prod_type, invSqrt2C]
  rw [complex_inv_sqrt2_sq]
  norm_num

theorem bellPhiPlus_corr_A0B0 :
    expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec = invSqrt2C := by
  simp [expectation, bellPhiPlusVec, pauliZ, pauliX, pauliId, tsirelsonB₀,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  exact complex_two_inv_sqrt2_cube

theorem bellPhiPlus_corr_A0B1 :
    expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec = invSqrt2C := by
  simp [expectation, bellPhiPlusVec, pauliZ, pauliX, pauliId, tsirelsonB₁,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  exact complex_two_inv_sqrt2_cube

theorem bellPhiPlus_corr_A1B0 :
    expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec = invSqrt2C := by
  simp [expectation, bellPhiPlusVec, pauliZ, pauliX, pauliId, tsirelsonB₀,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  exact complex_two_inv_sqrt2_cube

theorem bellPhiPlus_corr_A1B1 :
    expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec = -invSqrt2C := by
  simp [expectation, bellPhiPlusVec, pauliZ, pauliX, pauliId, tsirelsonB₁,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  exact complex_two_neg_inv_sqrt2_cube

/-- **Quantum Tsirelson CHSH violation:** on `|Φ⁺⟩`, the CHSH operator expectation
equals the Tsirelson bound `2√2 > 2`. -/
theorem bellPhiPlus_chsh_tsirelson :
    (expectation (chshOp pauliZ pauliX tsirelsonB₀ tsirelsonB₁) bellPhiPlusVec).re =
      2 * Real.sqrt 2 := by
  have hexp :
      expectation (chshOp pauliZ pauliX tsirelsonB₀ tsirelsonB₁) bellPhiPlusVec =
        expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec +
          expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec +
          expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec -
          expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec := by
    unfold chshOp expectation
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, bellPhiPlus_corr_A0B0, bellPhiPlus_corr_A0B1,
    bellPhiPlus_corr_A1B0, bellPhiPlus_corr_A1B1]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, invSqrt2C,
    Complex.ofReal_re]
  exact scalar_tsirelson_value

/-- **Bell's No-LHV Theorem:** No finite local hidden-variable probability model
`(p, A₀, A₁, B₀, B₁)` with responses in `[-1, 1]` can reproduce the four quantum
correlators `(1/√2, 1/√2, 1/√2, -1/√2)` of `|Φ⁺⟩`. -/
theorem no_lhv_model_for_tsirelson :
    ¬ ∃ (n : ℕ) (p A₀ A₁ B₀ B₁ : Fin n → ℝ),
        (∀ l, 0 ≤ p l) ∧
        (∑ l, p l = 1) ∧
        (∀ l, |A₀ l| ≤ 1) ∧
        (∀ l, |A₁ l| ≤ 1) ∧
        (∀ l, |B₀ l| ≤ 1) ∧
        (∀ l, |B₁ l| ≤ 1) ∧
        lhvCorrelator p A₀ B₀ = (expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec).re ∧
        lhvCorrelator p A₀ B₁ = (expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec).re ∧
        lhvCorrelator p A₁ B₀ = (expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀)) bellPhiPlusVec).re ∧
        lhvCorrelator p A₁ B₁ = (expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₁)) bellPhiPlusVec).re := by
  rintro ⟨n, p, A₀, A₁, B₀, B₁, hp0, hpsum, hA0, hA1, hB0, hB1, h00, h01, h10, h11⟩
  have hbound : |lhvCHSH p A₀ A₁ B₀ B₁| ≤ 2 :=
    lhv_chsh_bound p A₀ A₁ B₀ B₁ hp0 hpsum hA0 hA1 hB0 hB1
  have hs : lhvCHSH p A₀ A₁ B₀ B₁ = 2 * Real.sqrt 2 := by
    unfold lhvCHSH
    rw [h00, h01, h10, h11, bellPhiPlus_corr_A0B0, bellPhiPlus_corr_A0B1,
      bellPhiPlus_corr_A1B0, bellPhiPlus_corr_A1B1]
    simp only [invSqrt2C, Complex.neg_re, Complex.ofReal_re]
    exact scalar_tsirelson_value
  have hle : lhvCHSH p A₀ A₁ B₀ B₁ ≤ 2 := (abs_le.mp hbound).2
  rw [hs] at hle
  linarith [tsirelson_exceeds_bell_bound]

end InfoGeometry.Quantum.BellCHSHNonlocality
