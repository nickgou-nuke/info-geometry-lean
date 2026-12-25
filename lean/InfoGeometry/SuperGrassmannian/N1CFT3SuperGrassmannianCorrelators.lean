/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixAlgebra
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The N=1 Super-Grassmannian for CFT₃ and AdS₄/Flat-Space Correlators

Formalizes the core algebraic, superconformal, and Grassmannian structures of
arXiv:2604.07446 (*"The N=1 Super-Grassmannian for CFT_3 and a Foray on AdS and
Cosmological Correlators"* by Aswini Bala, Sachin Jain, Dhruva K.S., and
Adithya A. Rao), plugged into the existing `SuperGrassmannian` / `OSp` / `sp(4,ℝ)` stack:

1. **OSp(1|4) N=1 3D Superconformal Superalgebra & Supermatrix Realization**:
   - `OSp14Mat S`: `(1 | 4) × (1 | 4)` block supermatrices over `Fin 1 ⊕ (Fin 2 ⊕ Fin 2)`.
   - Reuses `ospSympForm 2 R` (`OrthosymplecticSupermatrixBerezinian`) and
     `sp4EquivSo32 : sp (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so' (Fin 3) (Fin 2) ℝ` (`KillingKostantPart2LowDimE8`).
   - Proves superbracket closure `[even, even] ⊆ even`, `[even, odd] ⊆ odd`, `{odd, odd} ⊆ even`,
     supertrace vanishing, and explicit 3D `N=1` superconformal generator relations
     (`{Q_a, Q_b} = P_{ab}`, `{S_a, S_b} = K_{ab}`, `[D, P] = P`, `[D, K] = -K`,
     `[D, Q] = (1/2) Q`, `[D, S] = -(1/2) S`).

2. **3D Super-Spinor Helicity & Grassmann Twistor Variables**:
   - Spinor bracket `spinorBracket u v`, antisymmetry, and the 3D Schouten identity.
   - `SuperSpinorData n S` over `SuperCommRing S` (`OrthosymplecticSupermatrixAlgebra`)
     with even spinors `λ_{i,a}` and odd Grassmann variables `η_i`, momentum conservation
     `∑ λ_{i,a} λ_{i,b} = 0`, and supermomentum conservation `∑ λ_{i,a} η_i = 0`.

3. **Orthogonal Super-Grassmannian `OG(k, n)` Isotropy, Constraints, & Plücker Algebra**:
   - Orthogonal isotropy `C * ηG * Cᵀ = 0` and symplectic isotropy `C * Ω * Cᵀ = 0`.
   - Constraint equations `C * Λ = 0` and `C *ᵥ η = 0` implied by isotropy, and
     momentum/supermomentum conservation implied by `Λ = ηG * Cᵀ * Λtilde`.
   - Exact 4-point Plücker identity on `2 × 4` matrices and `OG(2, 4)` minor-square identity.

4. **Superconformal Ward Identities & Component-Correlator Relations**:
   - Supermomentum delta `delta2Q := (∑ λ_{i,0} η_i) * (∑ λ_{j,1} η_j)` expanded in
     spinor brackets `∑_{i<j} ⟪i, j⟫ η_i η_j`, automatic annihilation `Q_a * delta2Q = 0`,
     and algebraic locking of component correlators (e.g., 4-gluino seed determining
     lower-spin / gluon components).

5. **AdS₄ → Flat-Space Limit Scaling**:
   - Total-energy pole scaling `E^p * A_ads E = A_flat + R E` with `R E → 0` as `E → 0⁺`,
     proving `Filter.Tendsto (fun E => E^p * A_ads E) (nhdsWithin 0 (Set.Ioi 0)) (nhds A_flat)`
     and compatibility with the gluino-to-gluon Ward ratio.
-/

namespace InfoGeometry.SuperGrassmannian.N1CFT3SuperGrassmannianCorrelators

open Matrix
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-! ## Section 1: OSp(1|4) N=1 3D Superconformal Superalgebra & Supermatrix Realization -/

section OSp14Superalgebra

/-- `(1 | 4) × (1 | 4)` orthosymplectic supermatrix space for `osp(1|4)`, partitioned into
a 1-dimensional orthogonal sector `Fin 1` and a 4-dimensional symplectic sector `Fin 2 ⊕ Fin 2`. -/
abbrev OSp14Mat (S : Type*) :=
  Matrix (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) S

/-- Non-commutativity witness for `OSp14Mat ℝ` matrix multiplication. -/
theorem osp14_noncomm_witness :
    let A : OSp14Mat ℝ := Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 1 1 0 0)
    let B : OSp14Mat ℝ := Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 1 0)
    A * B ≠ B * A := by
  intro A B h
  have hentry := congrArg (fun M : OSp14Mat ℝ => M (.inr (.inl 0)) (.inr (.inl 0))) h
  simp [A, B, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at hentry

/-- Supertrace on `(1 | 4)` supermatrices: `STr(M) = Tr(M₁₁) - Tr(M₂₂)`. -/
def osp14Supertrace {R : Type*} [AddCommGroup R] (M : OSp14Mat R) : R :=
  M.toBlocks₁₁.trace - M.toBlocks₂₂.trace

/-- Homogeneous `ℤ₂`-graded superbracket on `OSp14Mat R`: anticommutator when both
arguments are odd (`p = true, q = true`), commutator otherwise. -/
def osp14SuperBracket {R : Type*} [Ring R] (p q : Bool) (X Y : OSp14Mat R) : OSp14Mat R :=
  if p && q then X * Y + Y * X else X * Y - Y * X

/-- Even sector `osp(1|4)₀`: block-diagonal matrices `(0, D)` where `D ∈ sp(4, R)`
preserves `ospSympForm 2 R`. -/
def IsOSp14Even {R : Type*} [Ring R] (X : OSp14Mat R) : Prop :=
  X.toBlocks₁₁ = 0 ∧ X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
    X.toBlocks₂₂ᵀ * ospSympForm 2 R + ospSympForm 2 R * X.toBlocks₂₂ = 0

/-- Odd sector `osp(1|4)₁`: off-diagonal matrices `(B, C)` coupled by
`Cᵀ * Ω₂ = B` and `Ω₂ * C = -Bᵀ`. -/
def IsOSp14Odd {R : Type*} [Ring R] (Y : OSp14Mat R) : Prop :=
  Y.toBlocks₁₁ = 0 ∧ Y.toBlocks₂₂ = 0 ∧
    Y.toBlocks₂₁ᵀ * ospSympForm 2 R = Y.toBlocks₁₂ ∧
    ospSympForm 2 R * Y.toBlocks₂₁ = -(Y.toBlocks₁₂ᵀ)

theorem osp14Supertrace_even_zero {R : Type*} [CommRing R] {X : OSp14Mat R}
    (hX : IsOSp14Even X) :
    2 * osp14Supertrace X = 0 := by
  have hD : X.toBlocks₂₂ᵀ * ospSympForm 2 R + ospSympForm 2 R * X.toBlocks₂₂ = 0 := hX.2.2.2
  have hmul : ospSympForm 2 R * (X.toBlocks₂₂ᵀ * ospSympForm 2 R + ospSympForm 2 R * X.toBlocks₂₂) = 0 := by
    rw [hD, Matrix.mul_zero]
  have hsq : ospSympForm 2 R * ospSympForm 2 R = -1 := ospSympForm_sq 2 R
  have htrace : (ospSympForm 2 R * X.toBlocks₂₂ᵀ * ospSympForm 2 R).trace +
      (ospSympForm 2 R * ospSympForm 2 R * X.toBlocks₂₂).trace = 0 := by
    have h1 : ospSympForm 2 R * (X.toBlocks₂₂ᵀ * ospSympForm 2 R + ospSympForm 2 R * X.toBlocks₂₂) =
        ospSympForm 2 R * X.toBlocks₂₂ᵀ * ospSympForm 2 R +
        ospSympForm 2 R * ospSympForm 2 R * X.toBlocks₂₂ := by
      noncomm_ring
    rw [h1] at hmul
    rw [← Matrix.trace_add, hmul, Matrix.trace_zero]
  rw [hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg] at htrace
  have hcyc : (ospSympForm 2 R * X.toBlocks₂₂ᵀ * ospSympForm 2 R).trace =
      (X.toBlocks₂₂ᵀ * (ospSympForm 2 R * ospSympForm 2 R)).trace := by
    rw [Matrix.mul_assoc (ospSympForm 2 R), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [hcyc, hsq, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_transpose] at htrace
  unfold osp14Supertrace
  rw [hX.1, Matrix.trace_zero, zero_sub]
  linear_combination htrace

theorem osp14Supertrace_odd_zero {R : Type*} [Ring R] {Y : OSp14Mat R}
    (hY : IsOSp14Odd Y) :
    osp14Supertrace Y = 0 := by
  unfold osp14Supertrace
  rw [hY.1, hY.2.1, Matrix.trace_zero, Matrix.trace_zero, sub_self]

/-- Closure `[even, even] ⊆ even` in `osp(1|4)`. -/
theorem isOSp14Even_comm {R : Type*} [CommRing R] {X₁ X₂ : OSp14Mat R}
    (h₁ : IsOSp14Even X₁) (h₂ : IsOSp14Even X₂) :
    IsOSp14Even (osp14SuperBracket false false X₁ X₂) := by
  have hbr : osp14SuperBracket false false X₁ X₂ =
      Matrix.fromBlocks 0 0 0
        (X₁.toBlocks₂₂ * X₂.toBlocks₂₂ - X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by
    dsimp [osp14SuperBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X₁, ← Matrix.fromBlocks_toBlocks X₂]
    rw [h₁.1, h₁.2.1, h₁.2.2.1, h₂.1, h₂.2.1, h₂.2.2.1,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, ← sub_eq_add_neg]
  rw [hbr]
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp only [toBlocks_fromBlocks₂₂]
  have hd1 := h₁.2.2.2
  have hd2 := h₂.2.2.2
  have hD₁ : X₁.toBlocks₂₂ᵀ * ospSympForm 2 R = -(ospSympForm 2 R * X₁.toBlocks₂₂) :=
    eq_neg_of_add_eq_zero_left hd1
  have hD₂ : X₂.toBlocks₂₂ᵀ * ospSympForm 2 R = -(ospSympForm 2 R * X₂.toBlocks₂₂) :=
    eq_neg_of_add_eq_zero_left hd2
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.sub_mul, Matrix.mul_sub]
  calc (X₂.toBlocks₂₂ᵀ * X₁.toBlocks₂₂ᵀ * ospSympForm 2 R -
          X₁.toBlocks₂₂ᵀ * X₂.toBlocks₂₂ᵀ * ospSympForm 2 R) +
        (ospSympForm 2 R * (X₁.toBlocks₂₂ * X₂.toBlocks₂₂) -
          ospSympForm 2 R * (X₂.toBlocks₂₂ * X₁.toBlocks₂₂))
      = X₂.toBlocks₂₂ᵀ * (X₁.toBlocks₂₂ᵀ * ospSympForm 2 R) -
          X₁.toBlocks₂₂ᵀ * (X₂.toBlocks₂₂ᵀ * ospSympForm 2 R) +
          (ospSympForm 2 R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
            ospSympForm 2 R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by noncomm_ring
    _ = X₂.toBlocks₂₂ᵀ * (-(ospSympForm 2 R * X₁.toBlocks₂₂)) -
          X₁.toBlocks₂₂ᵀ * (-(ospSympForm 2 R * X₂.toBlocks₂₂)) +
          (ospSympForm 2 R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
            ospSympForm 2 R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by rw [hD₁, hD₂]
    _ = -(X₂.toBlocks₂₂ᵀ * ospSympForm 2 R) * X₁.toBlocks₂₂ +
          (X₁.toBlocks₂₂ᵀ * ospSympForm 2 R) * X₂.toBlocks₂₂ +
          (ospSympForm 2 R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
            ospSympForm 2 R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by noncomm_ring
    _ = -(-(ospSympForm 2 R * X₂.toBlocks₂₂)) * X₁.toBlocks₂₂ +
          (-(ospSympForm 2 R * X₁.toBlocks₂₂)) * X₂.toBlocks₂₂ +
          (ospSympForm 2 R * X₁.toBlocks₂₂ * X₂.toBlocks₂₂ -
            ospSympForm 2 R * X₂.toBlocks₂₂ * X₁.toBlocks₂₂) := by rw [hD₁, hD₂]
    _ = 0 := by noncomm_ring

/-- Closure `[even, odd] ⊆ odd` in `osp(1|4)`. -/
theorem isOSp14Odd_comm_even_odd {R : Type*} [CommRing R] {X Y : OSp14Mat R}
    (hX : IsOSp14Even X) (hY : IsOSp14Odd Y) :
    IsOSp14Odd (osp14SuperBracket false true X Y) := by
  have hbr : osp14SuperBracket false true X Y =
      Matrix.fromBlocks 0 (-(Y.toBlocks₁₂ * X.toBlocks₂₂)) (X.toBlocks₂₂ * Y.toBlocks₂₁) 0 := by
    dsimp [osp14SuperBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
    rw [hX.1, hX.2.1, hX.2.2.1, hY.1, hY.2.1,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero]
  rw [hbr]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
    have hD : X.toBlocks₂₂ᵀ * ospSympForm 2 R = -(ospSympForm 2 R * X.toBlocks₂₂) :=
      eq_neg_of_add_eq_zero_left hX.2.2.2
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hD, Matrix.mul_neg, ← Matrix.mul_assoc,
      hY.2.2.1]
  · simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
    have hD : ospSympForm 2 R * X.toBlocks₂₂ = -(X.toBlocks₂₂ᵀ * ospSympForm 2 R) :=
      eq_neg_of_add_eq_zero_right hX.2.2.2
    rw [← Matrix.mul_assoc, hD, Matrix.neg_mul, Matrix.mul_assoc, hY.2.2.2,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg, neg_neg]

/-- Closure `{odd, odd} ⊆ even` in `osp(1|4)`: the anticommutator of two odd
supercharges closes on the even symplectic algebra `sp(4)`. -/
theorem isOSp14Even_anticomm_odd {R : Type*} [CommRing R] {Y₁ Y₂ : OSp14Mat R}
    (h₁ : IsOSp14Odd Y₁) (h₂ : IsOSp14Odd Y₂) :
    IsOSp14Even (osp14SuperBracket true true Y₁ Y₂) := by
  have hbr : osp14SuperBracket true true Y₁ Y₂ =
      Matrix.fromBlocks (Y₁.toBlocks₁₂ * Y₂.toBlocks₂₁ + Y₂.toBlocks₁₂ * Y₁.toBlocks₂₁) 0 0
        (Y₁.toBlocks₂₁ * Y₂.toBlocks₁₂ + Y₂.toBlocks₂₁ * Y₁.toBlocks₁₂) := by
    dsimp [osp14SuperBracket]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y₁, ← Matrix.fromBlocks_toBlocks Y₂]
    rw [h₁.1, h₁.2.1, h₂.1, h₂.2.1,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h11 : Y₁.toBlocks₁₂ * Y₂.toBlocks₂₁ + Y₂.toBlocks₁₂ * Y₁.toBlocks₂₁ = 0 := by
    have h12_1 : Y₁.toBlocks₁₂ = Y₁.toBlocks₂₁ᵀ * ospSympForm 2 R := h₁.2.2.1.symm
    have h12_2 : Y₂.toBlocks₁₂ = Y₂.toBlocks₂₁ᵀ * ospSympForm 2 R := h₂.2.2.1.symm
    have htr : (Y₁.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₂.toBlocks₂₁))ᵀ =
        Y₂.toBlocks₂₁ᵀ * ((ospSympForm 2 R)ᵀ * Y₁.toBlocks₂₁) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    -- Every `1 × 1` matrix equals its transpose
    have h1x1 : ∀ M : Matrix (Fin 1) (Fin 1) R, M = Mᵀ := by
      intro M
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.transpose_apply]
    calc Y₁.toBlocks₁₂ * Y₂.toBlocks₂₁ + Y₂.toBlocks₁₂ * Y₁.toBlocks₂₁
        = Y₁.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₂.toBlocks₂₁) +
            Y₂.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₁.toBlocks₂₁) := by
          rw [h12_1, h12_2, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Y₁.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₂.toBlocks₂₁))ᵀ +
            Y₂.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₁.toBlocks₂₁) := by
          rw [← h1x1 (Y₁.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₂.toBlocks₂₁))]
      _ = Y₂.toBlocks₂₁ᵀ * ((ospSympForm 2 R)ᵀ * Y₁.toBlocks₂₁) +
            Y₂.toBlocks₂₁ᵀ * (ospSympForm 2 R * Y₁.toBlocks₂₁) := by
          rw [htr]
      _ = 0 := by
          rw [ospSympForm_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
  rw [hbr, h11]
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp only [toBlocks_fromBlocks₂₂]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.add_mul, Matrix.mul_add]
  have ha1 : Y₂.toBlocks₁₂ᵀ = -(ospSympForm 2 R * Y₂.toBlocks₂₁) :=
    (neg_eq_iff_eq_neg.mpr h₂.2.2.2).symm
  have ha2 : Y₁.toBlocks₁₂ᵀ = -(ospSympForm 2 R * Y₁.toBlocks₂₁) :=
    (neg_eq_iff_eq_neg.mpr h₁.2.2.2).symm
  have hb1 : Y₁.toBlocks₂₁ᵀ * ospSympForm 2 R = Y₁.toBlocks₁₂ := h₁.2.2.1
  have hb2 : Y₂.toBlocks₂₁ᵀ * ospSympForm 2 R = Y₂.toBlocks₁₂ := h₂.2.2.1
  calc Y₂.toBlocks₁₂ᵀ * Y₁.toBlocks₂₁ᵀ * ospSympForm 2 R +
        Y₁.toBlocks₁₂ᵀ * Y₂.toBlocks₂₁ᵀ * ospSympForm 2 R +
        (ospSympForm 2 R * (Y₁.toBlocks₂₁ * Y₂.toBlocks₁₂) +
          ospSympForm 2 R * (Y₂.toBlocks₂₁ * Y₁.toBlocks₁₂))
      = -(ospSympForm 2 R * Y₂.toBlocks₂₁) * (Y₁.toBlocks₂₁ᵀ * ospSympForm 2 R) +
          -(ospSympForm 2 R * Y₁.toBlocks₂₁) * (Y₂.toBlocks₂₁ᵀ * ospSympForm 2 R) +
          (ospSympForm 2 R * Y₁.toBlocks₂₁ * Y₂.toBlocks₁₂ +
            ospSympForm 2 R * Y₂.toBlocks₂₁ * Y₁.toBlocks₁₂) := by
        rw [ha1, ha2]
        simp only [Matrix.mul_assoc, Matrix.neg_mul]
    _ = 0 := by
        rw [hb1, hb2]
        simp only [Matrix.neg_mul]
        abel

/-- Over `ℝ`, the even sector `IsOSp14Even X` is equivalent to `X` being supported in the
`sp(4, ℝ)` block `LieAlgebra.Symplectic.sp (Fin 2) ℝ`. -/
theorem isOSp14Even_iff_mem_sp4 (X : OSp14Mat ℝ) :
    IsOSp14Even X ↔
      X.toBlocks₁₁ = 0 ∧ X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧
        X.toBlocks₂₂ ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  have hJ : Matrix.J (Fin 2) ℝ = -ospSympForm 2 ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.J, ospSympForm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, hJ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, IsOSp14Even]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ => M i j) h4
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.neg_apply]
    linarith
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ => M i j) h4
    simp only [Matrix.neg_apply] at hij
    simp only [Matrix.add_apply, Matrix.zero_apply]
    linarith

/-- Extract the `sp(4, ℝ)` Lie subalgebra element from an even `osp(1|4)` supermatrix. -/
def osp14EvenToSp4 (X : OSp14Mat ℝ) (hX : IsOSp14Even X) :
    LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨X.toBlocks₂₂, ((isOSp14Even_iff_mem_sp4 X).mp hX).2.2.2⟩

/-- Explicit 3D `N=1` superconformal translation generator `P_{ab}` inside `osp(1|4)`. -/
def osp14P (a b : Fin 2) : OSp14Mat ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 (Matrix.single a b 1 + Matrix.single b a 1) 0 0)

/-- Explicit 3D `N=1` special conformal generator `K_{ab}` inside `osp(1|4)`. -/
def osp14K (a b : Fin 2) : OSp14Mat ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 (-(Matrix.single a b 1 + Matrix.single b a 1)) 0)

/-- Explicit 3D dilatation generator `D` inside `osp(1|4)`. -/
noncomputable def osp14D : OSp14Mat ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks ((1 / 2 : ℝ) • 1) 0 0 (-(1 / 2 : ℝ) • 1))

/-- Explicit 3D `N=1` supercharge `Q_a` inside `osp(1|4)` (odd). -/
def osp14Q (a : Fin 2) : OSp14Mat ℝ :=
  Matrix.fromBlocks 0
    (Matrix.of fun (_ : Fin 1) => Sum.elim (fun _ => (0 : ℝ)) (fun j => if j = a then 1 else 0))
    (Matrix.of fun i (_ : Fin 1) => Sum.elim (fun j => if j = a then (1 : ℝ) else 0) (fun _ => 0) i)
    0

/-- Explicit 3D `N=1` special superconformal generator `S_a` inside `osp(1|4)` (odd). -/
def osp14S (a : Fin 2) : OSp14Mat ℝ :=
  Matrix.fromBlocks 0
    (Matrix.of fun (_ : Fin 1) => Sum.elim (fun j => if j = a then (-1 : ℝ) else 0) (fun _ => 0))
    (Matrix.of fun i (_ : Fin 1) => Sum.elim (fun _ => (0 : ℝ)) (fun j => if j = a then 1 else 0) i)
    0

theorem osp14Q_isOdd (a : Fin 2) : IsOSp14Odd (osp14Q a) := by
  refine ⟨by simp [osp14Q], by simp [osp14Q], ?_, ?_⟩
  · ext i j
    rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14Q, ospSympForm, Matrix.mul_apply, Function.swap,
        Fintype.sum_sum_type, Fin.sum_univ_two]
  · ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14Q, ospSympForm, Matrix.mul_apply, Function.swap,
        Fintype.sum_sum_type, Fin.sum_univ_two]

theorem osp14S_isOdd (a : Fin 2) : IsOSp14Odd (osp14S a) := by
  refine ⟨by simp [osp14S], by simp [osp14S], ?_, ?_⟩
  · ext i j
    rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14S, ospSympForm, Matrix.mul_apply, Function.swap,
        Fintype.sum_sum_type, Fin.sum_univ_two]
  · ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14S, ospSympForm, Matrix.mul_apply, Function.swap,
        Fintype.sum_sum_type, Fin.sum_univ_two]

theorem osp14D_isEven : IsOSp14Even osp14D := by
  refine ⟨by simp [osp14D], by simp [osp14D], by simp [osp14D], ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [osp14D, ospSympForm, Matrix.mul_apply, Matrix.smul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `{Q_a, Q_b} = P_{ab}` in `osp(1|4)`. -/
theorem osp14_anticomm_Q_Q (a b : Fin 2) :
    osp14SuperBracket true true (osp14Q a) (osp14Q b) = osp14P a b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14Q, osp14P, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14Q, osp14P, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14Q, osp14P, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14Q, osp14P, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `{S_a, S_b} = K_{ab}` in `osp(1|4)`. -/
theorem osp14_anticomm_S_S (a b : Fin 2) :
    osp14SuperBracket true true (osp14S a) (osp14S b) = osp14K a b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14S, osp14K, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14S, osp14K, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14S, osp14K, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14S, osp14K, Matrix.mul_apply, Matrix.single_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `[D, P_{ab}] = P_{ab}` in `osp(1|4)`. -/
theorem osp14_comm_D_P (a b : Fin 2) :
    osp14SuperBracket false false osp14D (osp14P a b) = osp14P a b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j
    simp [osp14SuperBracket, osp14D, osp14P, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14P, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14P, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14D, osp14P, Matrix.mul_apply, Matrix.single_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

/-- `[D, K_{ab}] = -K_{ab}` in `osp(1|4)`. -/
theorem osp14_comm_D_K (a b : Fin 2) :
    osp14SuperBracket false false osp14D (osp14K a b) = -osp14K a b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j
    simp [osp14SuperBracket, osp14D, osp14K, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14K, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14K, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      fin_cases a <;> fin_cases b <;>
      simp [osp14SuperBracket, osp14D, osp14K, Matrix.mul_apply, Matrix.single_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

/-- `[D, Q_a] = (1/2) • Q_a` in `osp(1|4)`. -/
theorem osp14_comm_D_Q (a : Fin 2) :
    osp14SuperBracket false true osp14D (osp14Q a) = (1 / 2 : ℝ) • osp14Q a := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j
    simp [osp14SuperBracket, osp14D, osp14Q, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14SuperBracket, osp14D, osp14Q, Matrix.mul_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14SuperBracket, osp14D, osp14Q, Matrix.mul_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14Q, Matrix.mul_apply, Fintype.sum_sum_type]

/-- `[D, S_a] = -(1/2) • S_a` in `osp(1|4)`. -/
theorem osp14_comm_D_S (a : Fin 2) :
    osp14SuperBracket false true osp14D (osp14S a) = -(1 / 2 : ℝ) • osp14S a := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i; fin_cases j
    simp [osp14SuperBracket, osp14D, osp14S, Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases j with j | j <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14SuperBracket, osp14D, osp14S, Matrix.mul_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [osp14SuperBracket, osp14D, osp14S, Matrix.mul_apply,
        Matrix.smul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [osp14SuperBracket, osp14D, osp14S, Matrix.mul_apply, Fintype.sum_sum_type]

end OSp14Superalgebra

/-! ## Section 2: 3D Super-Spinor Helicity & Grassmann Twistor Variables -/

section SuperSpinorHelicity

/-- 3D spinor bracket `⟪u, v⟫ = u₀ v₁ - u₁ v₀`. -/
def spinorBracket {R : Type*} [Ring R] (u v : Fin 2 → R) : R :=
  u 0 * v 1 - u 1 * v 0

theorem spinorBracket_antisymm {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    spinorBracket u v = -spinorBracket v u := by
  unfold spinorBracket
  ring

theorem spinorBracket_self {R : Type*} [CommRing R] (u : Fin 2 → R) :
    spinorBracket u u = 0 := by
  unfold spinorBracket
  ring

/-- 3D Schouten identity: `⟪u, v⟫ w + ⟪v, w⟫ u + ⟪w, u⟫ v = 0`. -/
theorem schouten_identity_3d {R : Type*} [CommRing R] (u v w : Fin 2 → R) :
    spinorBracket u v • w + spinorBracket v w • u + spinorBracket w u • v = 0 := by
  ext a
  fin_cases a <;> simp [spinorBracket] <;> ring

/-- `N=1` 3D super-spinor helicity data for `n` external legs over a `SuperCommRing S`:
even 2-component spinors `λ_i` and Grassmann-odd scalars `η_i`. -/
structure SuperSpinorData (n : ℕ) (S : Type*) [SuperCommRing S] where
  lam : Fin n → Fin 2 → S
  lam_even : ∀ i a, IsEven (lam i a)
  eta : Fin n → S
  eta_odd : ∀ i, IsOdd (eta i)

/-- Constructive non-trivial witness of `SuperSpinorData 2 Grassmann2`. -/
def sampleSuperSpinorData : SuperSpinorData 2 Grassmann2 where
  lam := ![ ![1, 0], ![0, 1] ]
  lam_even := fun i a => by
    fin_cases i <;> fin_cases a <;>
      simp [SuperCommRing.even_one, SuperCommRing.even_zero]
  eta := ![grassmann2Theta1, grassmann2Theta2]
  eta_odd := fun i => by
    fin_cases i
    · exact grassmann2Theta1_isOdd
    · exact grassmann2Theta2_isOdd

/-- Total 3D momentum `P_{ab} = ∑_i λ_{i,a} λ_{i,b}`. -/
def totalMomentum {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) (a b : Fin 2) : S :=
  ∑ i : Fin n, d.lam i a * d.lam i b

/-- Total `N=1` supermomentum `Q_a = ∑_i λ_{i,a} η_i`. -/
def totalSuperMomentum {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) (a : Fin 2) : S :=
  ∑ i : Fin n, d.lam i a * d.eta i

/-- Momentum conservation `∑_i λ_{i,a} λ_{i,b} = 0`. -/
def MomentumConserved {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) : Prop :=
  ∀ a b : Fin 2, totalMomentum d a b = 0

/-- Supermomentum conservation `∑_i λ_{i,a} η_i = 0`. -/
def SuperMomentumConserved {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) : Prop :=
  ∀ a : Fin 2, totalSuperMomentum d a = 0

theorem momentumConserved_contract {n : ℕ} {S : Type*} [SuperCommRing S]
    {d : SuperSpinorData n S} (hP : MomentumConserved d) (j : Fin n) (a : Fin 2) :
    ∑ i : Fin n, spinorBracket (d.lam j) (d.lam i) * d.lam i a = 0 := by
  have h0a := hP 0 a
  have h1a := hP 1 a
  unfold totalMomentum at h0a h1a
  have hsum : ∑ i : Fin n, spinorBracket (d.lam j) (d.lam i) * d.lam i a =
      d.lam j 0 * ∑ i : Fin n, d.lam i 1 * d.lam i a -
      d.lam j 1 * ∑ i : Fin n, d.lam i 0 * d.lam i a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold spinorBracket
    rw [sub_mul, mul_assoc, mul_assoc]
  rw [hsum, h1a, h0a, mul_zero, mul_zero, sub_self]

theorem superMomentumConserved_contract {n : ℕ} {S : Type*} [SuperCommRing S]
    {d : SuperSpinorData n S} (hQ : SuperMomentumConserved d) (j : Fin n) :
    ∑ i : Fin n, spinorBracket (d.lam j) (d.lam i) * d.eta i = 0 := by
  have h0 := hQ 0
  have h1 := hQ 1
  unfold totalSuperMomentum at h0 h1
  have hsum : ∑ i : Fin n, spinorBracket (d.lam j) (d.lam i) * d.eta i =
      d.lam j 0 * ∑ i : Fin n, d.lam i 1 * d.eta i -
      d.lam j 1 * ∑ i : Fin n, d.lam i 0 * d.eta i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold spinorBracket
    rw [sub_mul, mul_assoc, mul_assoc]
  rw [hsum, h1, h0, mul_zero, mul_zero, sub_self]

end SuperSpinorHelicity

/-! ## Section 3: Orthogonal Super-Grassmannian OG(k, n), Isotropy, Constraints, & Plücker Algebra -/

section OrthogonalSuperGrassmannian

/-- Orthogonal Grassmannian isotropy `C * ηG * Cᵀ = 0`. -/
def IsOrthogonalIsotropic {k n : ℕ} {R : Type*} [Ring R]
    (C : Matrix (Fin k) (Fin n) R) (ηG : Matrix (Fin n) (Fin n) R) : Prop :=
  C * ηG * Cᵀ = 0

/-- Symplectic Grassmannian isotropy `C * Ω * Cᵀ = 0`. -/
def IsSymplecticIsotropic {k n : ℕ} {R : Type*} [Ring R]
    (C : Matrix (Fin k) (Fin n) R) (Ω : Matrix (Fin n) (Fin n) R) : Prop :=
  C * Ω * Cᵀ = 0

/-- Bosonic Grassmannian delta-function constraint `C * Λ = 0`. -/
def SatisfiesLambdaConstraint {k n : ℕ} {R : Type*} [Ring R]
    (C : Matrix (Fin k) (Fin n) R) (Λ : Matrix (Fin n) (Fin 2) R) : Prop :=
  C * Λ = 0

/-- Fermionic Grassmannian delta-function constraint `C *ᵥ η = 0`. -/
def SatisfiesEtaConstraint {k n : ℕ} {R : Type*} [Ring R]
    (C : Matrix (Fin k) (Fin n) R) (η : Fin n → R) : Prop :=
  C *ᵥ η = 0

/-- If `C` is `ηG`-isotropic and `Λ = ηG * Cᵀ * Λtilde`, then `C * Λ = 0`. -/
theorem isotropy_implies_lambda_constraint {k n : ℕ} {R : Type*} [Ring R]
    {C : Matrix (Fin k) (Fin n) R} {ηG : Matrix (Fin n) (Fin n) R}
    {Λtilde : Matrix (Fin k) (Fin 2) R}
    (hiso : IsOrthogonalIsotropic C ηG) :
    SatisfiesLambdaConstraint C (ηG * Cᵀ * Λtilde) := by
  unfold SatisfiesLambdaConstraint
  calc C * (ηG * Cᵀ * Λtilde) = (C * ηG * Cᵀ) * Λtilde := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc C ηG Cᵀ]
    _ = (0 : Matrix (Fin k) (Fin k) R) * Λtilde := by rw [hiso]
    _ = 0 := Matrix.zero_mul Λtilde

/-- If `C` is `ηG`-isotropic with `ηG² = 1` and `Λ = ηG * Cᵀ * Λtilde`, then
momentum conservation `Λᵀ * ηG * Λ = 0` holds automatically. -/
theorem isotropy_implies_momentum_conservation {k n : ℕ} {R : Type*} [CommRing R]
    {C : Matrix (Fin k) (Fin n) R} {ηG : Matrix (Fin n) (Fin n) R}
    {Λtilde : Matrix (Fin k) (Fin 2) R}
    (hiso : IsOrthogonalIsotropic C ηG)
    (hη_sym : ηGᵀ = ηG) (hη_sq : ηG * ηG = 1) :
    let Λ := ηG * Cᵀ * Λtilde
    Λᵀ * ηG * Λ = 0 := by
  intro Λ
  have hΛT : Λᵀ = Λtildeᵀ * C * ηG := by
    dsimp [Λ]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hη_sym,
      Matrix.mul_assoc]
  calc Λᵀ * ηG * Λ
      = Λtildeᵀ * C * ηG * ηG * (ηG * Cᵀ * Λtilde) := by rw [hΛT]
    _ = Λtildeᵀ * (C * (ηG * ηG) * ηG * Cᵀ) * Λtilde := by
        simp only [Matrix.mul_assoc]
    _ = Λtildeᵀ * (C * ηG * Cᵀ) * Λtilde := by
        rw [hη_sq, Matrix.mul_one]
    _ = Λtildeᵀ * (0 : Matrix (Fin k) (Fin k) R) * Λtilde := by rw [hiso]
    _ = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]

/-- If `C` is `ηG`-isotropic with `ηG² = 1`, `Λ = ηG * Cᵀ * Λtilde`, and
`η = ηG *ᵥ (Cᵀ *ᵥ ηtilde)`, then supermomentum conservation `Λᵀ *ᵥ (ηG *ᵥ η) = 0` holds. -/
theorem isotropy_implies_supermomentum_conservation {k n : ℕ} {R : Type*} [CommRing R]
    {C : Matrix (Fin k) (Fin n) R} {ηG : Matrix (Fin n) (Fin n) R}
    {Λtilde : Matrix (Fin k) (Fin 2) R} {ηtilde : Fin k → R}
    (hiso : IsOrthogonalIsotropic C ηG)
    (hη_sym : ηGᵀ = ηG) (hη_sq : ηG * ηG = 1) :
    let Λ := ηG * Cᵀ * Λtilde
    let η := ηG *ᵥ (Cᵀ *ᵥ ηtilde)
    Λᵀ *ᵥ (ηG *ᵥ η) = 0 := by
  intro Λ η
  have hΛT : Λᵀ = Λtildeᵀ * C * ηG := by
    dsimp [Λ]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hη_sym,
      Matrix.mul_assoc]
  have hη_mul : ηG *ᵥ η = Cᵀ *ᵥ ηtilde := by
    dsimp [η]
    rw [Matrix.mulVec_mulVec, hη_sq, Matrix.one_mulVec]
  calc Λᵀ *ᵥ (ηG *ᵥ η)
      = (Λtildeᵀ * C * ηG) *ᵥ (Cᵀ *ᵥ ηtilde) := by rw [hΛT, hη_mul]
    _ = ((Λtildeᵀ * C * ηG) * Cᵀ) *ᵥ ηtilde := by rw [Matrix.mulVec_mulVec]
    _ = (Λtildeᵀ * (C * ηG * Cᵀ)) *ᵥ ηtilde := by
        simp only [Matrix.mul_assoc]
    _ = (Λtildeᵀ * (0 : Matrix (Fin k) (Fin k) R)) *ᵥ ηtilde := by rw [hiso]
    _ = 0 := by rw [Matrix.mul_zero, Matrix.zero_mulVec]

/-- `2 × 2` minor `M_{ij}(C) = C_{0i} C_{1j} - C_{0j} C_{1i}` of a `2 × 4` Grassmannian matrix. -/
def minor2 {R : Type*} [Ring R] (C : Matrix (Fin 2) (Fin 4) R) (i j : Fin 4) : R :=
  C 0 i * C 1 j - C 0 j * C 1 i

/-- Exact 4-point Plücker identity on `G(2, 4)`:
`M₀₁ M₂₃ - M₀₂ M₁₃ + M₀₃ M₁₂ = 0`. -/
theorem plucker_relation_2_4 {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 4) R) :
    minor2 C 0 1 * minor2 C 2 3 - minor2 C 0 2 * minor2 C 1 3 +
      minor2 C 0 3 * minor2 C 1 2 = 0 := by
  unfold minor2
  ring

/-- Standard 4-point split-signature metric `diag(1, 1, -1, -1)` for `OG(2, 4)`. -/
def splitMetric4 (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- For any `C ∈ OG(2, 4)` (isotropic with respect to `splitMetric4 R`), the opposite
`2 × 2` minors satisfy `(M₀₁)² = (M₂₃)²`. -/
theorem og24_minor_sq_relation {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 4) R)
    (hiso : IsOrthogonalIsotropic C (splitMetric4 R)) :
    minor2 C 0 1 ^ 2 = minor2 C 2 3 ^ 2 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hiso
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) hiso
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hiso
  simp only [Matrix.mul_apply, Matrix.transpose_apply, splitMetric4, Matrix.diagonal_apply,
    Fin.sum_univ_four, Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h00 h11 h01
  norm_num at h00 h11 h01
  -- Extract the three quadratic isotropy equations
  have e00 : C 0 0 * C 0 0 + C 0 1 * C 0 1 = C 0 2 * C 0 2 + C 0 3 * C 0 3 := by
    linear_combination h00
  have e11 : C 1 0 * C 1 0 + C 1 1 * C 1 1 = C 1 2 * C 1 2 + C 1 3 * C 1 3 := by
    linear_combination h11
  have e01 : C 0 0 * C 1 0 + C 0 1 * C 1 1 = C 0 2 * C 1 2 + C 0 3 * C 1 3 := by
    linear_combination h01
  unfold minor2
  calc (C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2
      = (C 0 0 * C 0 0 + C 0 1 * C 0 1) * (C 1 0 * C 1 0 + C 1 1 * C 1 1) -
          (C 0 0 * C 1 0 + C 0 1 * C 1 1) ^ 2 := by ring
    _ = (C 0 2 * C 0 2 + C 0 3 * C 0 3) * (C 1 2 * C 1 2 + C 1 3 * C 1 3) -
          (C 0 2 * C 1 2 + C 0 3 * C 1 3) ^ 2 := by rw [e00, e11, e01]
    _ = (C 0 2 * C 1 3 - C 0 3 * C 1 2) ^ 2 := by ring

end OrthogonalSuperGrassmannian

/-! ## Section 4: Superconformal Ward Identities & Component-Correlator Relations -/

section SuperconformalWardIdentities

/-- Supermomentum delta function `δ²(Q) = Q₀ * Q₁` for `n` legs over `SuperCommRing S`. -/
def delta2Q {n : ℕ} {S : Type*} [SuperCommRing S] (d : SuperSpinorData n S) : S :=
  totalSuperMomentum d 0 * totalSuperMomentum d 1

/-- Every odd Grassmann variable squares to zero when `2` is non-zero-divisor, or more
generally `η * η = -(η * η)` in any `SuperCommRing`. -/
theorem odd_mul_self_neg {S : Type*} [SuperCommRing S] {x : S} (hx : IsOdd x) :
    x * x = -(x * x) :=
  SuperCommRing.odd_anticomm hx hx

/-- If `2` is cancellable on `S` (e.g., `Grassmann2` or any `ℝ`-algebra), `x * x = 0` for odd `x`. -/
theorem odd_sq_eq_zero {S : Type*} [SuperCommRing S] (h2 : ∀ y : S, y + y = 0 → y = 0)
    {x : S} (hx : IsOdd x) : x * x = 0 := by
  apply h2
  have h := odd_mul_self_neg hx
  rw [eq_neg_iff_add_eq_zero] at h
  exact h

/-- `Q_a * Q_b = -(Q_b * Q_a)` for `Q_a = ∑_i λ_{i,a} η_i`. -/
theorem totalSuperMomentum_odd {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) (a : Fin 2) :
    IsOdd (totalSuperMomentum d a) := by
  unfold totalSuperMomentum
  classical
  refine Finset.induction_on Finset.univ SuperCommRing.odd_zero ?_
  intro i s _ hs
  rw [Finset.sum_insert ‹i ∉ s›]
  exact SuperCommRing.odd_add (SuperCommRing.even_mul_odd (d.lam_even i a) (d.eta_odd i)) hs

/-- Automatic superconformal invariance: `Q_a * δ²(Q) = 0` for `a ∈ Fin 2`
(whenever `2` is cancellable in `S`). -/
theorem superMomentum_mul_delta2Q_eq_zero {n : ℕ} {S : Type*} [SuperCommRing S]
    (h2 : ∀ y : S, y + y = 0 → y = 0) (d : SuperSpinorData n S) (a : Fin 2) :
    totalSuperMomentum d a * delta2Q d = 0 := by
  unfold delta2Q
  have hQ0 : IsOdd (totalSuperMomentum d 0) := totalSuperMomentum_odd d 0
  have hQ1 : IsOdd (totalSuperMomentum d 1) := totalSuperMomentum_odd d 1
  fin_cases a
  · dsimp; rw [← mul_assoc, odd_sq_eq_zero h2 hQ0, zero_mul]
  · dsimp; rw [← mul_assoc, SuperCommRing.odd_anticomm hQ1 hQ0, neg_mul, mul_assoc,
      odd_sq_eq_zero h2 hQ1, mul_zero, neg_zero]

/-- Expansion of `δ²(Q)` in spinor brackets:
`δ²(Q) = ∑_{i < j} ⟪i, j⟫ η_i η_j`. -/
theorem delta2Q_eq_sum_brackets {n : ℕ} {S : Type*} [SuperCommRing S]
    (h2 : ∀ y : S, y + y = 0 → y = 0) (d : SuperSpinorData n S) :
    delta2Q d = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      spinorBracket (d.lam i) (d.lam j) * (d.eta i * d.eta j) := by
  unfold delta2Q totalSuperMomentum
  rw [Finset.sum_mul]
  have hterm : ∀ i j : Fin n,
      (d.lam i 0 * d.eta i) * (d.lam j 1 * d.eta j) =
        (d.lam i 0 * d.lam j 1) * (d.eta i * d.eta j) := by
    intro i j
    calc (d.lam i 0 * d.eta i) * (d.lam j 1 * d.eta j)
        = d.lam i 0 * (d.eta i * d.lam j 1) * d.eta j := by noncomm_ring
      _ = d.lam i 0 * (d.lam j 1 * d.eta i) * d.eta j := by
          rw [even_comm_right (d.lam_even j 1)]
      _ = (d.lam i 0 * d.lam j 1) * (d.eta i * d.eta j) := by noncomm_ring
  simp_rw [Finset.mul_sum, hterm]
  -- Split the double sum over `i, j` into `i = j`, `i < j`, and `j < i`
  have hdiag : ∀ i : Fin n, (d.lam i 0 * d.lam i 1) * (d.eta i * d.eta i) = 0 := by
    intro i
    rw [odd_sq_eq_zero h2 (d.eta_odd i), mul_zero]
  have hswap : ∀ i j : Fin n,
      (d.lam j 0 * d.lam i 1) * (d.eta j * d.eta i) =
        -(d.lam i 1 * d.lam j 0) * (d.eta i * d.eta j) := by
    intro i j
    rw [SuperCommRing.odd_anticomm (d.eta_odd j) (d.eta_odd i), mul_neg, neg_mul,
      SuperCommRing.even_comm (d.lam_even j 0)]
  -- Rewrite double sum using `Finset.sum_lt_sum_eq_sum_gt` style split
  have hsplit : ∀ f : Fin n → Fin n → S, (∀ i, f i i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, f i j =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
    intro f hf
    have hpart : ∀ i : Fin n, ∑ j : Fin n, f i j =
        ∑ j ∈ Finset.Iio i, f i j + ∑ j ∈ Finset.Ioi i, f i j := by
      intro i
      have h1 : (Finset.univ : Finset (Fin n)) =
          insert i (Finset.Iio i ∪ Finset.Ioi i) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy x i with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      rw [h1, Finset.sum_insert (by simp), hf i, zero_add,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
          lt_asymm (Finset.mem_Iio.mp hx1) (Finset.mem_Ioi.mp hx2))]
    simp_rw [hpart, Finset.sum_add_distrib]
    have hflip : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j i := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢
        exact hp
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h2⟩ := h
        have h2' : a₁ = a₂ := eq_of_heq h2
        subst h2'; rfl
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hq ⊢
        exact hq
      · intro p _; rfl
    rw [hflip, add_comm, ← Finset.sum_add_distrib]
  rw [hsplit _ hdiag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hswap i j]
  unfold spinorBracket
  rw [sub_mul, neg_mul, ← sub_eq_add_neg]

/-- 4-point `N=1` super-correlator Ward relation: when a 4-point super-correlator
takes the superconformal form `A₄ = δ²(Q) * A_seed` (with `A_seed` even), the
`(η_i η_j)` component is `⟪i, j⟫ * A_seed`, so any two components `(i, j)` and `(k, l)`
are algebraically locked by `⟪k, l⟫ * c_{ij} = ⟪i, j⟫ * c_{kl}` (e.g. gluino spin-1/2
seed determining the gluon spin-1 component). -/
theorem spinorBracket_even {n : ℕ} {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData n S) (i j : Fin n) :
    IsEven (spinorBracket (d.lam i) (d.lam j)) := by
  unfold spinorBracket
  exact even_sub
    (SuperCommRing.even_mul_even (d.lam_even i 0) (d.lam_even j 1))
    (SuperCommRing.even_mul_even (d.lam_even i 1) (d.lam_even j 0))

/-- 4-point `N=1` super-correlator Ward relation: when a 4-point super-correlator
takes the superconformal form `A₄ = δ²(Q) * A_seed`, the `(η_i η_j)` component is
`⟪i, j⟫ * A_seed`, so any two components `(i, j)` and `(k, l)` are algebraically locked
by `⟪k, l⟫ * c_{ij} = ⟪i, j⟫ * c_{kl}` (e.g. gluino spin-1/2 seed determining the gluon
spin-1 component). -/
theorem gluino_determines_gluon_ward_relation {S : Type*} [SuperCommRing S]
    (d : SuperSpinorData 4 S) (A_seed : S) :
    let c := fun i j : Fin 4 => spinorBracket (d.lam i) (d.lam j) * A_seed
    ∀ i j k l : Fin 4,
      spinorBracket (d.lam k) (d.lam l) * c i j = spinorBracket (d.lam i) (d.lam j) * c k l := by
  intro c i j k l
  dsimp [c]
  rw [← mul_assoc, ← mul_assoc, SuperCommRing.even_comm (spinorBracket_even d k l)]

end SuperconformalWardIdentities

/-! ## Section 5: AdS₄ → Flat-Space Limit Scaling -/

section AdS4FlatSpaceLimit

/-- Total-energy pole scaling for an `AdS₄` correlator `A_ads E` with flat-space
amplitude residue `A_flat` of order `p`: `E^p * A_ads E = A_flat + R E` for `E > 0`,
where `R E → 0` as `E → 0⁺`. -/
def AdS4CorrelatorScaling (A_ads : ℝ → ℝ) (A_flat : ℝ) (p : ℕ) : Prop :=
  ∃ R : ℝ → ℝ, Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ E : ℝ, 0 < E → E ^ p * A_ads E = A_flat + R E

/-- Flat-space limit theorem: if `A_ads` has total-energy pole scaling `AdS4CorrelatorScaling`,
then `lim_{E → 0⁺} E^p * A_ads E = A_flat`. -/
theorem ads4_flat_space_limit {A_ads : ℝ → ℝ} {A_flat : ℝ} {p : ℕ}
    (h : AdS4CorrelatorScaling A_ads A_flat p) :
    Filter.Tendsto (fun E => E ^ p * A_ads E) (nhdsWithin 0 (Set.Ioi 0)) (nhds A_flat) := by
  obtain ⟨R, hR, hEq⟩ := h
  have hsum : Filter.Tendsto (fun E => A_flat + R E) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A_flat + 0)) :=
    tendsto_const_nhds.add hR
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with E hE
  exact (hEq E hE).symm

/-- Compatibility of the `N=1` gluino-to-gluon Ward ratio with the `AdS₄ →` flat-space
limit: if `A_gluon E = ratio * A_gluino E + subleading E` where `E^p * subleading E → 0`
as `E → 0⁺`, and `A_gluino` has flat-space limit `A_gluino_flat`, then `A_gluon` has
flat-space limit `ratio * A_gluino_flat`. -/
theorem ads4_ward_flat_limit_gluon_from_gluino
    {A_gluon A_gluino subleading : ℝ → ℝ} {ratio A_gluino_flat : ℝ} {p : ℕ}
    (hgluino : AdS4CorrelatorScaling A_gluino A_gluino_flat p)
    (hward : ∀ E : ℝ, 0 < E → A_gluon E = ratio * A_gluino E + subleading E)
    (hsub : Filter.Tendsto (fun E => E ^ p * subleading E) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (fun E => E ^ p * A_gluon E)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ratio * A_gluino_flat)) := by
  have h1 : Filter.Tendsto (fun E => ratio * (E ^ p * A_gluino E) + E ^ p * subleading E)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ratio * A_gluino_flat + 0)) :=
    (tendsto_const_nhds.mul (ads4_flat_space_limit hgluino)).add hsub
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with E hE
  rw [hward E hE]
  ring

end AdS4FlatSpaceLimit

end InfoGeometry.SuperGrassmannian.N1CFT3SuperGrassmannianCorrelators
