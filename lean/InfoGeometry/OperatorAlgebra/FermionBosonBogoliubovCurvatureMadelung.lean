/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fermion CAR vs. Boson CCR Bogoliubov Groups, Curvature Sign Inversion, & Madelung Metric

Formalizes the three missing structural theorems connecting nuclear Bogoliubov algebra,
Grassmann vs. cone curvature geometry, and quantum hydrodynamics in native Mathlib `v4.36.0`
(zero `sorry`, `admit`, or custom axioms):

1. **Fermionic CAR (`O(2n)`) vs. Bosonic CCR (`U(n, n)`) Bogoliubov Separation**:
   - Fermionic Nambu transformations `IsFermionBogoliubov W` (`Wᴴ W = 1 ∧ Wᵀ σₓ W = σₓ`)
     and bosonic Krein-unitary transformations `IsBosonBogoliubov W` (`Wᴴ J W = J`) are
     each closed under matrix multiplication.
   - `boson_squeeze_not_fermion_unitary`: exhibits the explicit symplectic squeeze
     `bosonSqueeze` in `U(1, 1)` (`Wᴴ J W = J`) that fails fermion unitarity (`Wᴴ W ≠ 1`),
     formally separating fermionic CAR (`HFB`/`RHB`) from bosonic CCR (`U(n, n)`).
2. **Compact Grassmannian vs. Non-Compact Positive-Cone Sectional Curvature Sign Inversion**:
   - Using `lieCurv X Y Z = -[[X, Y], Z]` and `secCurvNum τ X Y = τ (X* * lieCurv X Y Y)`:
     - On compact Grassmannian tangents (`star X = -X`, `star Y = -Y`),
       `secCurvNum τ X Y = τ ((X Y - Y X)* * (X Y - Y X)) ≥ 0` (`compact_grassmann_curv_eq_norm_sq`).
     - On non-compact cone tangents (`star X = X`, `star Y = Y`),
       `secCurvNum τ X Y = -τ ((X Y - Y X)* * (X Y - Y X)) ≤ 0` (`noncompact_cone_curv_eq_neg_norm_sq`).
3. **Madelung / Khesin–Modin Fubini–Study Decomposition (`Fin n → ℝ`, `0 < ρ i`)**:
   - `madelung_fubini_study_eq_fisher_add_kinetic`:
     `∑ i, normSq (madelungTangent ρ δρ S δS i) = (1/4) ∑ i, (δρ i)² / ρ i + ∑ i, ρ i * (δS i)²`,
     decomposing the quantum Fubini–Study pullback orthogonally into Fisher–Rao plus
     kinetic phase velocity.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.FermionBosonBogoliubovCurvatureMadelung

/-! ## Part 1: Fermion CAR (`O(2n)`) vs. Boson CCR (`U(n, n)`) Bogoliubov Groups -/

section FermionCARvsBosonCCRBogoliubov

open scoped Matrix

/-- Nambu particle–hole exchange matrix `σ_x = [[0, 1], [1, 0]]` on `Fin n ⊕ Fin n`. -/
def sigmaX (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- Bosonic indefinite Krein metric `J = diag(1, -1)` on `Fin n ⊕ Fin n`. -/
def kreinJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Fermionic CAR Bogoliubov predicate (`O(2n)`): unitary and preserving the CAR pairing form `σ_x`. -/
def IsFermionBogoliubov {n : ℕ} (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  Wᴴ * W = 1 ∧ Wᵀ * sigmaX n * W = sigmaX n

/-- Bosonic CCR Bogoliubov predicate (`U(n, n)`): preserving the indefinite Krein metric `J`. -/
def IsBosonBogoliubov {n : ℕ} (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop :=
  Wᴴ * kreinJ n * W = kreinJ n

/-- Closure of the fermionic CAR Bogoliubov group `O(2n)` under multiplication. -/
theorem IsFermionBogoliubov.mul {n : ℕ}
    {W₁ W₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (h₁ : IsFermionBogoliubov W₁) (h₂ : IsFermionBogoliubov W₂) :
    IsFermionBogoliubov (W₁ * W₂) := by
  refine ⟨?_, ?_⟩
  · calc
      (W₁ * W₂)ᴴ * (W₁ * W₂) = W₂ᴴ * (W₁ᴴ * W₁) * W₂ := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      _ = W₂ᴴ * 1 * W₂ := by rw [h₁.1]
      _ = 1 := by rw [Matrix.mul_one, h₂.1]
  · calc
      (W₁ * W₂)ᵀ * sigmaX n * (W₁ * W₂)
          = W₂ᵀ * (W₁ᵀ * sigmaX n * W₁) * W₂ := by
            rw [Matrix.transpose_mul]
            noncomm_ring
      _ = W₂ᵀ * sigmaX n * W₂ := by rw [h₁.2]
      _ = sigmaX n := h₂.2

/-- Closure of the bosonic CCR Bogoliubov group `U(n, n)` under multiplication. -/
theorem IsBosonBogoliubov.mul {n : ℕ}
    {W₁ W₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (h₁ : IsBosonBogoliubov W₁) (h₂ : IsBosonBogoliubov W₂) :
    IsBosonBogoliubov (W₁ * W₂) := by
  calc
    (W₁ * W₂)ᴴ * kreinJ n * (W₁ * W₂)
        = W₂ᴴ * (W₁ᴴ * kreinJ n * W₁) * W₂ := by
          rw [Matrix.conjTranspose_mul]
          noncomm_ring
    _ = W₂ᴴ * kreinJ n * W₂ := by rw [h₁]
    _ = kreinJ n := h₂

/-- Explicit 1-mode bosonic symplectic squeeze `cosh η = 5/3`, `sinh η = 4/3`. -/
noncomputable def bosonSqueeze : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks ((5 / 3 : ℂ) • 1) ((4 / 3 : ℂ) • 1)
    ((4 / 3 : ℂ) • 1) ((5 / 3 : ℂ) • 1)

/-- **Strict Separation of Bosonic CCR (`U(n, n)`) from Fermionic CAR (`O(2n)`)**:
`bosonSqueeze` lies in `U(1, 1)` (`Wᴴ J W = J`), yet violates `Wᴴ W = 1`. -/
theorem boson_squeeze_not_fermion_unitary :
    IsBosonBogoliubov bosonSqueeze ∧ ¬ IsFermionBogoliubov bosonSqueeze := by
  have h5 : star (5 / 3 : ℂ) = 5 / 3 := by norm_num
  have h4 : star (4 / 3 : ℂ) = 4 / 3 := by norm_num
  constructor
  · dsimp only [IsBosonBogoliubov, bosonSqueeze, kreinJ]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, h5, h4, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  · rintro ⟨hunit, _⟩
    have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ =>
      M (Sum.inl 0) (Sum.inl 0)) hunit
    dsimp only [bosonSqueeze] at h00
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, h5, h4, Matrix.fromBlocks_multiply] at h00
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h00
    norm_num at h00

end FermionCARvsBosonCCRBogoliubov

/-! ## Part 2: Compact vs. Non-Compact Sectional Curvature Sign Inversion -/

section CompactVsNoncompactCurvatureSign

variable {A : Type*} [Ring A] [StarRing A]

/-- Triple-bracket Riemannian curvature tensor `R(X, Y)Z = -[[X, Y], Z]` on a symmetric space. -/
def lieCurv (X Y Z : A) : A :=
  -((X * Y - Y * X) * Z - Z * (X * Y - Y * X))

/-- Unnormalized sectional curvature numerator `τ (X* * R(X, Y)Y)` relative to trace `τ`. -/
def secCurvNum (τ : A →+ ℝ) (X Y : A) : ℝ :=
  τ (star X * lieCurv X Y Y)

private lemma secCurvNum_eq_neg_trace (τ : A →+ ℝ) (X Y : A) :
    secCurvNum τ X Y = -τ (star X * ((X * Y - Y * X) * Y - Y * (X * Y - Y * X))) := by
  dsimp only [secCurvNum, lieCurv]
  rw [mul_neg, map_neg]

omit [StarRing A] in
private lemma trace_double_comm_reduce (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X_comm Z Y : A) :
    τ (Z * (X_comm * Y - Y * X_comm)) =
      τ (X_comm * (Y * Z) - X_comm * (Z * Y)) := by
  calc
    τ (Z * (X_comm * Y - Y * X_comm))
        = τ (Z * (X_comm * Y)) - τ (Z * (Y * X_comm)) := by rw [mul_sub, map_sub]
    _ = τ ((Z * X_comm) * Y) - τ ((Z * Y) * X_comm) := by simp only [mul_assoc]
    _ = τ (Y * (Z * X_comm)) - τ (X_comm * (Z * Y)) := by
          rw [hcyc (Z * X_comm) Y, hcyc (Z * Y) X_comm]
    _ = τ ((Y * Z) * X_comm) - τ (X_comm * (Z * Y)) := by simp only [mul_assoc]
    _ = τ (X_comm * (Y * Z)) - τ (X_comm * (Z * Y)) := by rw [hcyc (Y * Z) X_comm]
    _ = τ (X_comm * (Y * Z) - X_comm * (Z * Y)) := (map_sub τ _ _).symm

/-- **Compact Grassmannian Curvature (`0 ≤ secCurvNum`)**:
For skew-adjoint tangents (`star X = -X`, `star Y = -Y`),
`secCurvNum τ X Y = τ ((X Y - Y X)* * (X Y - Y X)) ≥ 0`. -/
theorem compact_grassmann_curv_eq_norm_sq (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    secCurvNum τ X Y = τ (star (X * Y - Y * X) * (X * Y - Y * X)) ∧
      0 ≤ secCurvNum τ X Y := by
  have hstarC : star (X * Y - Y * X) = -(X * Y - Y * X) := by
    rw [star_sub, star_mul, star_mul, hX, hY]
    noncomm_ring
  have hstep :
      τ (star X * ((X * Y - Y * X) * Y - Y * (X * Y - Y * X))) =
        τ ((X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [trace_double_comm_reduce τ hcyc (X * Y - Y * X) (star X) Y, hX]
    congr 1
    noncomm_ring
  have hnorm :
      τ (star (X * Y - Y * X) * (X * Y - Y * X)) =
        -τ ((X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [hstarC, neg_mul, map_neg]
  have hsec : secCurvNum τ X Y = τ (star (X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [secCurvNum_eq_neg_trace τ X Y, hstep, ← hnorm]
  refine ⟨hsec, ?_⟩
  rw [hsec]
  exact hpos (X * Y - Y * X)

/-- **Non-Compact Cone Curvature Sign Inversion (`secCurvNum ≤ 0`)**:
For self-adjoint positive-cone tangents (`star X = X`, `star Y = Y`),
`secCurvNum τ X Y = -τ ((X Y - Y X)* * (X Y - Y X)) ≤ 0`. -/
theorem noncompact_cone_curv_eq_neg_norm_sq (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {X Y : A} (hX : star X = X) (hY : star Y = Y) :
    secCurvNum τ X Y = -τ (star (X * Y - Y * X) * (X * Y - Y * X)) ∧
      secCurvNum τ X Y ≤ 0 := by
  have hstarC : star (X * Y - Y * X) = -(X * Y - Y * X) := by
    rw [star_sub, star_mul, star_mul, hX, hY]
    noncomm_ring
  have hstep :
      τ (star X * ((X * Y - Y * X) * Y - Y * (X * Y - Y * X))) =
        -τ ((X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [trace_double_comm_reduce τ hcyc (X * Y - Y * X) (star X) Y, hX]
    calc
      τ ((X * Y - Y * X) * (Y * X) - (X * Y - Y * X) * (X * Y))
          = τ (-((X * Y - Y * X) * (X * Y - Y * X))) := by
            congr 1
            noncomm_ring
      _ = -τ ((X * Y - Y * X) * (X * Y - Y * X)) := map_neg τ _
  have hnorm :
      τ (star (X * Y - Y * X) * (X * Y - Y * X)) =
        -τ ((X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [hstarC, neg_mul, map_neg]
  have hsec : secCurvNum τ X Y = -τ (star (X * Y - Y * X) * (X * Y - Y * X)) := by
    rw [secCurvNum_eq_neg_trace τ X Y, hstep, neg_neg, hnorm, neg_neg]
  refine ⟨hsec, ?_⟩
  rw [hsec]
  linarith [hpos (X * Y - Y * X)]

end CompactVsNoncompactCurvatureSign

/-! ## Part 3: Madelung / Khesin–Modin Fubini–Study = Fisher–Rao + Kinetic -/

section MadelungFubiniStudyFisherKinetic

open scoped BigOperators

/-- Madelung polar tangent variation `δ(√ρ e^{iS}) = (δρ/(2√ρ) + i √ρ δS) e^{iS}`. -/
noncomputable def madelungTangent {n : ℕ} (ρ δρ S δS : Fin n → ℝ) (i : Fin n) : ℂ :=
  (((δρ i / (2 * Real.sqrt (ρ i)) : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (ρ i) * δS i : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (S i : ℂ))

theorem normSq_cexp_I_mul_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  have h : (Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
      Complex.exp_zero]
  exact_mod_cast h

/-- **Madelung / Khesin–Modin Fubini–Study Metric Decomposition**:
`∑ i, |δψᵢ|² = (1/4) ∑ i, (δρᵢ)² / ρᵢ + ∑ i, ρᵢ (δSᵢ)²`. -/
theorem madelung_fubini_study_eq_fisher_add_kinetic {n : ℕ}
    (ρ δρ S δS : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∑ i : Fin n, Complex.normSq (madelungTangent ρ δρ S δS i) =
      (1 / 4 : ℝ) * (∑ i : Fin n, (δρ i) ^ 2 / ρ i) +
        ∑ i : Fin n, ρ i * (δS i) ^ 2 := by
  have hterm : ∀ i : Fin n,
      Complex.normSq (madelungTangent ρ δρ S δS i) =
        (1 / 4 : ℝ) * ((δρ i) ^ 2 / ρ i) + ρ i * (δS i) ^ 2 := by
    intro i
    dsimp only [madelungTangent]
    rw [Complex.normSq_mul, normSq_cexp_I_mul_ofReal (S i), mul_one]
    have hns : Complex.normSq
        (((δρ i / (2 * Real.sqrt (ρ i)) : ℝ) : ℂ) +
          ((Real.sqrt (ρ i) * δS i : ℝ) : ℂ) * Complex.I) =
        (δρ i / (2 * Real.sqrt (ρ i))) ^ 2 + (Real.sqrt (ρ i) * δS i) ^ 2 := by
      simpa [add_comm, mul_comm] using
        Complex.normSq_add_mul_I (δρ i / (2 * Real.sqrt (ρ i))) (Real.sqrt (ρ i) * δS i)
    rw [mul_comm Complex.I (((Real.sqrt (ρ i) * δS i : ℝ) : ℂ)), hns]
    have hsq : Real.sqrt (ρ i) ^ 2 = ρ i := Real.sq_sqrt (le_of_lt (hρ i))
    have hsne : Real.sqrt (ρ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hρ i))
    have hne : ρ i ≠ 0 := ne_of_gt (hρ i)
    calc
      (δρ i / (2 * Real.sqrt (ρ i))) ^ 2 + (Real.sqrt (ρ i) * δS i) ^ 2
          = (δρ i) ^ 2 / (4 * (Real.sqrt (ρ i) ^ 2)) + (Real.sqrt (ρ i) ^ 2) * (δS i) ^ 2 := by
            field_simp [hsne]
            ring
      _ = (δρ i) ^ 2 / (4 * ρ i) + ρ i * (δS i) ^ 2 := by rw [hsq]
      _ = (1 / 4 : ℝ) * ((δρ i) ^ 2 / ρ i) + ρ i * (δS i) ^ 2 := by
            field_simp [hne]
  calc
    ∑ i : Fin n, Complex.normSq (madelungTangent ρ δρ S δS i)
        = ∑ i : Fin n, ((1 / 4 : ℝ) * ((δρ i) ^ 2 / ρ i) + ρ i * (δS i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin n, (1 / 4 : ℝ) * ((δρ i) ^ 2 / ρ i)) +
          ∑ i : Fin n, ρ i * (δS i) ^ 2 := Finset.sum_add_distrib
    _ = (1 / 4 : ℝ) * (∑ i : Fin n, (δρ i) ^ 2 / ρ i) +
          ∑ i : Fin n, ρ i * (δS i) ^ 2 := by
          rw [← Finset.mul_sum]

end MadelungFubiniStudyFisherKinetic

end InfoGeometry.OperatorAlgebra.FermionBosonBogoliubovCurvatureMadelung
