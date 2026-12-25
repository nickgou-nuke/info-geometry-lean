/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis
import InfoGeometry.PureMath.SplitG22WignerLittleGroups
import InfoGeometry.Canonical.MoorePenroseDrazinObstruction
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.PureMath.WignerE2MatrixRepresentation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NoncommRing

/-!
# Split `g₂` and Wigner `e(2)` null stabilizer

Formalizes the root-span `e(2)` algebra in the concrete `16 × 16` split-`g₂`
matrix carrier and an injective Lie-algebra map from that span to the explicit
`4 × 4` Lorentz null-stabilizer model. The separate `7 × 7` split-octonion
derivation representation is included with its square-zero translation
operators; no map intertwining these distinct representations is asserted.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.SplitG2P1WignerCenter
open InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis
open InfoGeometry.PureMath.SplitG22WignerLittleGroups
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.MoorePenroseDrazinObstruction
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PureMath.NarainSpacetimeDrazin
open InfoGeometry.PureMath.WignerE2MatrixRepresentation
open scoped Matrix

abbrev G2Mat := Matrix Krein16Idx Krein16Idx ℝ

def p1PositiveRootIndex : Fin 5 → Fin 14
  | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 8 | 4 => 10

def p1NilBasis : Fin 5 → G2Mat := g2Basis ∘ p1PositiveRootIndex
def p1Nilradical : Submodule ℝ G2Mat := Submodule.span ℝ (Set.range p1NilBasis)

def p1TopGradeIndex : Fin 2 → Fin 14
  | 0 => 1 | 1 => 8

def p1TopGradeBasis : Fin 2 → G2Mat := g2Basis ∘ p1TopGradeIndex
def p1TopGradePlane : Submodule ℝ G2Mat :=
  Submodule.span ℝ (Set.range p1TopGradeBasis)

/-- The nine root and Cartan basis elements with nonnegative `g2AlphaWeight`,
which specify the matrix parabolic containing `p1Nilradical`. -/
def p1ParabolicIndex : Fin 9 → Fin 14
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 8
  | 5 => 10 | 6 => 11 | 7 => 12 | 8 => 13

def p1ParabolicBasis : Fin 9 → G2Mat := g2Basis ∘ p1ParabolicIndex
def p1Parabolic : Submodule ℝ G2Mat := Submodule.span ℝ (Set.range p1ParabolicBasis)

/-- In the parabolic, the `so(2)` generator and its two central translations. -/
def p1WignerHelicity : G2Mat := g2Basis 11 - g2Basis 0
def p1WignerTranslations : Fin 2 → G2Mat := p1TopGradeBasis
def p1WignerE2Basis : Fin 3 → G2Mat
  | 0 => p1WignerHelicity
  | 1 => p1WignerTranslations 0
  | 2 => p1WignerTranslations 1
def p1WignerE2 : Submodule ℝ G2Mat := Submodule.span ℝ (Set.range p1WignerE2Basis)

/-- The center predicate for the matrix Lie bracket restricted to the declared
five-dimensional nilradical span. -/
def p1CenterSet : Set G2Mat :=
  {Z | Z ∈ p1Nilradical ∧ ∀ B ∈ p1Nilradical, Z * B - B * Z = 0}

private theorem p1PositiveRootIndex_injective : Function.Injective p1PositiveRootIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [p1PositiveRootIndex] at h ⊢

private theorem p1TopGradeIndex_injective : Function.Injective p1TopGradeIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [p1TopGradeIndex] at h ⊢

private theorem p1ParabolicIndex_injective : Function.Injective p1ParabolicIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [p1ParabolicIndex] at h ⊢

theorem p1NilBasis_linearIndependent : LinearIndependent ℝ p1NilBasis :=
  g2Basis_linearIndependent.comp p1PositiveRootIndex p1PositiveRootIndex_injective

theorem p1TopGradeBasis_linearIndependent : LinearIndependent ℝ p1TopGradeBasis :=
  g2Basis_linearIndependent.comp p1TopGradeIndex p1TopGradeIndex_injective

theorem p1ParabolicBasis_linearIndependent : LinearIndependent ℝ p1ParabolicBasis :=
  g2Basis_linearIndependent.comp p1ParabolicIndex p1ParabolicIndex_injective

theorem p1Nilradical_finrank : Module.finrank ℝ p1Nilradical = 5 := by
  rw [p1Nilradical, finrank_span_eq_card p1NilBasis_linearIndependent, Fintype.card_fin]

theorem p1TopGradePlane_finrank : Module.finrank ℝ p1TopGradePlane = 2 := by
  rw [p1TopGradePlane, finrank_span_eq_card p1TopGradeBasis_linearIndependent, Fintype.card_fin]

theorem p1Parabolic_finrank : Module.finrank ℝ p1Parabolic = 9 := by
  rw [p1Parabolic, finrank_span_eq_card p1ParabolicBasis_linearIndependent, Fintype.card_fin]

private theorem alphaWeight_le_three (i : Fin 14) : g2AlphaWeight i ≤ 3 := by
  fin_cases i <;> norm_num [g2AlphaWeight]

private theorem basis_bracket_zero_of_alpha_sum_gt_three
    (i j : Fin 14) (hweight : 3 < g2AlphaWeight i + g2AlphaWeight j) :
    g2Basis i * g2Basis j - g2Basis j * g2Basis i = 0 := by
  obtain ⟨c, hrepr, hsupp⟩ := g2_basis_bracket_support i j
  have hc : ∀ k : Fin 14, c k = 0 := by
    intro k; by_contra hne
    have heq := hsupp k hne
    have hle := alphaWeight_le_three k
    have hweight' : (3 : ℝ) < (g2AlphaWeight i : ℝ) + (g2AlphaWeight j : ℝ) := by
      exact_mod_cast hweight
    have hle' : (g2AlphaWeight k : ℝ) ≤ 3 := by
      exact_mod_cast hle
    have heq' : (g2AlphaWeight k : ℝ) =
        (g2AlphaWeight i : ℝ) + (g2AlphaWeight j : ℝ) := by
      simpa only [Int.cast_add] using heq.2
    linarith
  rw [hrepr]; simp [hc]

private theorem p1_positive_weight_sum_gt_three (u : Fin 2) (v : Fin 5) :
    3 < g2AlphaWeight (p1TopGradeIndex u) + g2AlphaWeight (p1PositiveRootIndex v) := by
  fin_cases u <;> fin_cases v <;>
    norm_num [p1TopGradeIndex, p1PositiveRootIndex, g2AlphaWeight]

private theorem topGrade_bracket_basis_zero (u : Fin 2) (v : Fin 5) :
    p1TopGradeBasis u * p1NilBasis v - p1NilBasis v * p1TopGradeBasis u = 0 := by
  change g2Basis (p1TopGradeIndex u) * g2Basis (p1PositiveRootIndex v) -
    g2Basis (p1PositiveRootIndex v) * g2Basis (p1TopGradeIndex u) = 0
  exact basis_bracket_zero_of_alpha_sum_gt_three
    (p1TopGradeIndex u) (p1PositiveRootIndex v)
    (p1_positive_weight_sum_gt_three u v)

theorem p1TopGradePlane_central
    {Z B : G2Mat} (hZ : Z ∈ p1TopGradePlane) (hB : B ∈ p1Nilradical) :
    Z * B - B * Z = 0 := by
  refine Submodule.span_induction (hx := hZ) ?_ ?_ ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine Submodule.span_induction (hx := hB) ?_ ?_ ?_ ?_
    · rintro _ ⟨v, rfl⟩; exact topGrade_bracket_basis_zero u v
    · simp
    · intro X Y _ _ hX hY
      rw [Matrix.mul_add, Matrix.add_mul]
      have hlin : p1TopGradeBasis u * X + p1TopGradeBasis u * Y -
          (X * p1TopGradeBasis u + Y * p1TopGradeBasis u) =
          (p1TopGradeBasis u * X - X * p1TopGradeBasis u) +
            (p1TopGradeBasis u * Y - Y * p1TopGradeBasis u) := by abel
      rw [hlin, hX, hY, add_zero]
    · intro r X _ hX
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hX, smul_zero]
  · simp
  · intro X Y _ _ hX hY
    rw [Matrix.add_mul, Matrix.mul_add]
    have hlin : X * B + Y * B - (B * X + B * Y) =
        (X * B - B * X) + (Y * B - B * Y) := by abel
    rw [hlin, hX, hY, zero_add]
  · intro r X _ hX
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hX, smul_zero]

theorem p1TopGradePlane_le_nilradical : p1TopGradePlane ≤ p1Nilradical := by
  apply Submodule.span_le.2
  rintro _ ⟨u, rfl⟩
  fin_cases u
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩

theorem p1Nilradical_le_parabolic : p1Nilradical ≤ p1Parabolic := by
  apply Submodule.span_le.2
  rintro _ ⟨u, rfl⟩
  fin_cases u
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩

theorem p1WignerHelicity_mem_parabolic : p1WignerHelicity ∈ p1Parabolic := by
  apply Submodule.sub_mem
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨0, rfl⟩

/-- The exact three-generator `e(2)` span lies in the specified nine-dimensional
root-and-Cartan parabolic subspace. -/
theorem p1WignerE2_le_parabolic : p1WignerE2 ≤ p1Parabolic := by
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact p1WignerHelicity_mem_parabolic
  · exact p1Nilradical_le_parabolic <|
      p1TopGradePlane_le_nilradical (Submodule.subset_span ⟨0, rfl⟩)
  · exact p1Nilradical_le_parabolic <|
      p1TopGradePlane_le_nilradical (Submodule.subset_span ⟨1, rfl⟩)

/-- The specified parabolic matrix carrier contains the exact Euclidean Little
algebra bracket table: the helicity generator rotates the central two-plane,
and the two translation generators commute. This is a Lie-algebra statement
on the `16 × 16` real split-`g₂` carrier. -/
theorem p1WignerE2_bracket_data :
    (p1WignerHelicity * p1WignerTranslations 0 -
        p1WignerTranslations 0 * p1WignerHelicity = p1WignerTranslations 1) ∧
    (p1WignerHelicity * p1WignerTranslations 1 -
        p1WignerTranslations 1 * p1WignerHelicity = -p1WignerTranslations 0) ∧
    (p1WignerTranslations 0 * p1WignerTranslations 1 -
        p1WignerTranslations 1 * p1WignerTranslations 0 = 0) := by
  simpa [p1WignerHelicity, p1WignerTranslations, p1TopGradeBasis,
    p1TopGradeIndex, g2Basis] using g2_p1_wigner_e2_bracket_data

private theorem p1WignerE2Basis_sum_expand (c : Fin 3 → ℝ) :
    (∑ i, c i • p1WignerE2Basis i) =
      (-c 0) • g2Basis 0 + c 1 • g2Basis 1 + c 2 • g2Basis 8 +
        c 0 • g2Basis 11 := by
  simp [Fin.sum_univ_three, p1WignerE2Basis, p1WignerHelicity,
    p1WignerTranslations, p1TopGradeBasis, p1TopGradeIndex]
  module

theorem p1WignerE2Basis_linearIndependent : LinearIndependent ℝ p1WignerE2Basis := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hcoeff :
      (-c 0) • g2Basis 0 + c 1 • g2Basis 1 + c 2 • g2Basis 8 +
        c 0 • g2Basis 11 = 0 := by
    calc
      _ = ∑ k, c k • p1WignerE2Basis k :=
        (p1WignerE2Basis_sum_expand c).symm
      _ = 0 := hsum
  let d : Fin 14 → ℝ := fun k =>
    if k = 0 then -c 0 else if k = 1 then c 1 else
      if k = 8 then c 2 else if k = 11 then c 0 else 0
  have hroot : ∑ k : Fin 14, d k • g2Basis k = 0 := by
    have hsupport : ∑ k : Fin 14, d k • g2Basis k =
        (-c 0) • g2Basis 0 + c 1 • g2Basis 1 + c 2 • g2Basis 8 +
          c 0 • g2Basis 11 := by
      calc
        (∑ k, d k • g2Basis k) =
            ∑ k ∈ ({(0 : Fin 14), 1, 8, 11} : Finset (Fin 14)), d k • g2Basis k := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k hk hnot
          have hk0 : k ≠ (0 : Fin 14) := by intro h; apply hnot; simp [h]
          have hk1 : k ≠ (1 : Fin 14) := by intro h; apply hnot; simp [h]
          have hk8 : k ≠ (8 : Fin 14) := by intro h; apply hnot; simp [h]
          have hk11 : k ≠ (11 : Fin 14) := by intro h; apply hnot; simp [h]
          simp [d, hk0, hk1, hk8, hk11]
        _ = (-c 0) • g2Basis 0 + c 1 • g2Basis 1 + c 2 • g2Basis 8 +
            c 0 • g2Basis 11 := by
          simp [d]
          module
    rw [hsupport, hcoeff]
  have hlin := Fintype.linearIndependent_iff.mp g2Basis_linearIndependent
  have hd := hlin d hroot
  have hc0 : c 0 = 0 := by
    have h := hd 0
    simp [d] at h
    linarith
  have hc1 : c 1 = 0 := by
    have h := hd 1
    simp [d] at h
    linarith
  have hc2 : c 2 = 0 := by
    have h := hd 8
    simp [d] at h
    linarith
  fin_cases i <;> simp [hc0, hc1, hc2]

theorem p1WignerE2_finrank : Module.finrank ℝ p1WignerE2 = 3 := by
  rw [p1WignerE2, finrank_span_eq_card p1WignerE2Basis_linearIndependent, Fintype.card_fin]

private theorem p1WignerE2Basis_mem (i : Fin 3) :
    p1WignerE2Basis i ∈ p1WignerE2 :=
  Submodule.subset_span ⟨i, rfl⟩

set_option maxHeartbeats 400000 in
private theorem p1WignerE2Basis_bracket (i j : Fin 3) :
    p1WignerE2Basis i * p1WignerE2Basis j -
      p1WignerE2Basis j * p1WignerE2Basis i ∈ p1WignerE2 := by
  have h := p1WignerE2_bracket_data
  fin_cases i <;> fin_cases j
  all_goals simp only [p1WignerE2Basis]
  · change p1WignerHelicity * p1WignerHelicity -
      p1WignerHelicity * p1WignerHelicity ∈ p1WignerE2
    simp
  · rw [h.1]
    exact p1WignerE2Basis_mem 2
  · change p1WignerHelicity * p1WignerTranslations 1 -
      p1WignerTranslations 1 * p1WignerHelicity ∈ p1WignerE2
    rw [h.2.1]
    exact Submodule.neg_mem _ (p1WignerE2Basis_mem 1)
  · change p1WignerTranslations 0 * p1WignerHelicity -
      p1WignerHelicity * p1WignerTranslations 0 ∈ p1WignerE2
    rw [show p1WignerTranslations 0 * p1WignerHelicity -
        p1WignerHelicity * p1WignerTranslations 0 =
          -(p1WignerHelicity * p1WignerTranslations 0 -
            p1WignerTranslations 0 * p1WignerHelicity) by abel, h.1]
    exact Submodule.neg_mem _ (p1WignerE2Basis_mem 2)
  · change p1WignerTranslations 0 * p1WignerTranslations 0 -
      p1WignerTranslations 0 * p1WignerTranslations 0 ∈ p1WignerE2
    simp
  · change p1WignerTranslations 0 * p1WignerTranslations 1 -
      p1WignerTranslations 1 * p1WignerTranslations 0 ∈ p1WignerE2
    rw [h.2.2]
    exact Submodule.zero_mem _
  · change p1WignerTranslations 1 * p1WignerHelicity -
      p1WignerHelicity * p1WignerTranslations 1 ∈ p1WignerE2
    rw [show p1WignerTranslations 1 * p1WignerHelicity -
        p1WignerHelicity * p1WignerTranslations 1 =
          -(p1WignerHelicity * p1WignerTranslations 1 -
            p1WignerTranslations 1 * p1WignerHelicity) by abel, h.2.1]
    rw [neg_neg]
    exact p1WignerE2Basis_mem 1
  · change p1WignerTranslations 1 * p1WignerTranslations 0 -
      p1WignerTranslations 0 * p1WignerTranslations 1 ∈ p1WignerE2
    rw [show p1WignerTranslations 1 * p1WignerTranslations 0 -
        p1WignerTranslations 0 * p1WignerTranslations 1 =
          -(p1WignerTranslations 0 * p1WignerTranslations 1 -
            p1WignerTranslations 1 * p1WignerTranslations 0) by abel, h.2.2]
    simp
  · change p1WignerTranslations 1 * p1WignerTranslations 1 -
      p1WignerTranslations 1 * p1WignerTranslations 1 ∈ p1WignerE2
    simp

/-- The three-dimensional span is closed under the matrix commutator. Thus the
explicit helicity and central translation matrices form a Lie subalgebra of
the `16 × 16` real split-`g₂` matrix algebra, with its `e(2)` brackets. -/
theorem p1WignerE2_bracket_closed {X Y : G2Mat}
    (hX : X ∈ p1WignerE2) (hY : Y ∈ p1WignerE2) :
    X * Y - Y * X ∈ p1WignerE2 := by
  refine Submodule.span_induction (hx := hX) ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction (hx := hY) ?_ ?_ ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact p1WignerE2Basis_bracket i j
    · simp
    · intro U V _ _ hU hV
      rw [Matrix.mul_add, Matrix.add_mul]
      have hlin : p1WignerE2Basis i * U + p1WignerE2Basis i * V -
          (U * p1WignerE2Basis i + V * p1WignerE2Basis i) =
          (p1WignerE2Basis i * U - U * p1WignerE2Basis i) +
            (p1WignerE2Basis i * V - V * p1WignerE2Basis i) := by abel
      rw [hlin]
      exact Submodule.add_mem _ hU hV
    · intro r U _ hU
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact Submodule.smul_mem _ _ hU
  · simp
  · intro U V _ _ hU hV
    rw [Matrix.add_mul, Matrix.mul_add]
    have hlin : U * Y + V * Y - (Y * U + Y * V) =
        (U * Y - Y * U) + (V * Y - Y * V) := by abel
    rw [hlin]
    exact Submodule.add_mem _ hU hV
  · intro r U _ hU
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hU

/-- Coordinate synthesis of the helicity and translation basis in the concrete
`16 × 16` split-`g₂` root-matrix carrier. Coordinates are ordered `(R,T₁,T₂)`. -/
def p1WignerE2RootMatrix (x : Fin 3 → ℝ) : G2Mat :=
  x 0 • p1WignerHelicity + x 1 • p1WignerTranslations 0 +
    x 2 • p1WignerTranslations 1

private def p1MatrixComm (A B : G2Mat) : G2Mat := A * B - B * A

private theorem p1MatrixComm_add_left (A B C : G2Mat) :
    p1MatrixComm (A + B) C = p1MatrixComm A C + p1MatrixComm B C := by
  change (A + B) * C - C * (A + B) =
    (A * C - C * A) + (B * C - C * B)
  rw [Matrix.add_mul, Matrix.mul_add]
  abel

private theorem p1MatrixComm_add_right (A B C : G2Mat) :
    p1MatrixComm A (B + C) = p1MatrixComm A B + p1MatrixComm A C := by
  change A * (B + C) - (B + C) * A =
    (A * B - B * A) + (A * C - C * A)
  rw [Matrix.mul_add, Matrix.add_mul]
  abel

private theorem p1MatrixComm_smul_left (r : ℝ) (A B : G2Mat) :
    p1MatrixComm (r • A) B = r • p1MatrixComm A B := by
  change (r • A) * B - B * (r • A) = r • (A * B - B * A)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

private theorem p1MatrixComm_smul_right (r : ℝ) (A B : G2Mat) :
    p1MatrixComm A (r • B) = r • p1MatrixComm A B := by
  change A * (r • B) - (r • B) * A = r • (A * B - B * A)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]

/-- This coordinate synthesis realizes the same special-fiber structure
constants as the existing Wigner Inönü–Wigner bracket. -/
theorem p1WignerE2RootMatrix_bracket (x y : Fin 3 → ℝ) :
    p1WignerE2RootMatrix x * p1WignerE2RootMatrix y -
      p1WignerE2RootMatrix y * p1WignerE2RootMatrix x =
        p1WignerE2RootMatrix (wignerIWBracket 0 x y) := by
  let R := p1WignerHelicity
  let T₁ := p1WignerTranslations 0
  let T₂ := p1WignerTranslations 1
  have h := p1WignerE2_bracket_data
  have hR1 : p1MatrixComm R T₁ = T₂ := by
    simpa [p1MatrixComm, R, T₁, T₂] using h.1
  have hR2 : p1MatrixComm R T₂ = -T₁ := by
    simpa [p1MatrixComm, R, T₁, T₂] using h.2.1
  have h12 : p1MatrixComm T₁ T₂ = 0 := by
    simpa [p1MatrixComm, R, T₁, T₂] using h.2.2
  have hT1R : p1MatrixComm T₁ R = -T₂ := by
    rw [show p1MatrixComm T₁ R = -p1MatrixComm R T₁ by
      simp only [p1MatrixComm]; abel, hR1]
  have hT2R : p1MatrixComm T₂ R = T₁ := by
    rw [show p1MatrixComm T₂ R = -p1MatrixComm R T₂ by
      simp only [p1MatrixComm]; abel, hR2]
    simp
  have h21 : p1MatrixComm T₂ T₁ = 0 := by
    rw [show p1MatrixComm T₂ T₁ = -p1MatrixComm T₁ T₂ by
      simp only [p1MatrixComm]; abel, h12]
    simp
  have hRR : p1MatrixComm R R = 0 := by simp [p1MatrixComm]
  have h11 : p1MatrixComm T₁ T₁ = 0 := by simp [p1MatrixComm]
  have h22 : p1MatrixComm T₂ T₂ = 0 := by simp [p1MatrixComm]
  change p1MatrixComm (p1WignerE2RootMatrix x)
      (p1WignerE2RootMatrix y) = _
  simp only [p1WignerE2RootMatrix, R, T₁, T₂,
    p1MatrixComm_add_left, p1MatrixComm_add_right,
    p1MatrixComm_smul_left, p1MatrixComm_smul_right, smul_smul,
    hRR, hR1, hR2, hT1R, hT2R, h12, h21, h11, h22, smul_zero,
    zero_add, add_zero]
  simp [wignerIWBracket, p1WignerTranslations]
  module

private theorem p1WignerE2Basis_sum_eq_rootMatrix (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, x i • p1WignerE2Basis i) = p1WignerE2RootMatrix x := by
  rw [p1WignerE2Basis_sum_expand]
  simp [p1WignerE2RootMatrix, p1WignerHelicity,
    p1WignerTranslations, p1TopGradeBasis, p1TopGradeIndex]
  module

/-- The canonical synthesis map from Wigner coordinates into the concrete
`16 × 16` root-matrix span. The ordered coordinates are `(R,T₁,T₂)`. -/
def p1WignerE2CoordinateSynthesis : (Fin 3 → ℝ) →ₗ[ℝ] p1WignerE2 where
  toFun x := ⟨p1WignerE2RootMatrix x, by
    have hsum : (∑ i : Fin 3, x i • p1WignerE2Basis i) ∈ p1WignerE2 :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (p1WignerE2Basis_mem i)
    rw [p1WignerE2Basis_sum_eq_rootMatrix] at hsum
    exact hsum⟩
  map_add' x y := by
    apply Subtype.ext
    simp [p1WignerE2RootMatrix, Pi.add_apply]
    module
  map_smul' c x := by
    apply Subtype.ext
    simp [p1WignerE2RootMatrix, Pi.smul_apply]
    module

/-- The explicit root-matrix expansion is the value of the synthesis map. -/
@[simp] theorem p1WignerE2CoordinateSynthesis_apply (x : Fin 3 → ℝ) :
    (p1WignerE2CoordinateSynthesis x : G2Mat) = p1WignerE2RootMatrix x := rfl

private theorem p1WignerE2CoordinateSynthesis_injective :
    Function.Injective p1WignerE2CoordinateSynthesis := by
  intro x y h
  have hval := congrArg (fun z : p1WignerE2 => (z : G2Mat)) h
  have hdiff : (∑ i : Fin 3, (x i - y i) • p1WignerE2Basis i) = 0 := by
    calc
      (∑ i : Fin 3, (x i - y i) • p1WignerE2Basis i) =
          (∑ i : Fin 3, x i • p1WignerE2Basis i) -
            (∑ i : Fin 3, y i • p1WignerE2Basis i) := by
        calc
          (∑ i : Fin 3, (x i - y i) • p1WignerE2Basis i) =
              ∑ i : Fin 3, (x i • p1WignerE2Basis i -
                y i • p1WignerE2Basis i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [sub_smul]
          _ = (∑ i : Fin 3, x i • p1WignerE2Basis i) -
              (∑ i : Fin 3, y i • p1WignerE2Basis i) := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := by
        rw [p1WignerE2Basis_sum_eq_rootMatrix,
          p1WignerE2Basis_sum_eq_rootMatrix,
          ← p1WignerE2CoordinateSynthesis_apply,
          ← p1WignerE2CoordinateSynthesis_apply]
        exact sub_eq_zero.mpr hval
  have hlin := Fintype.linearIndependent_iff.mp p1WignerE2Basis_linearIndependent
  have hcoeff := hlin (fun i => x i - y i) hdiff
  funext i
  exact sub_eq_zero.mp (hcoeff i)

/-- Coordinate synthesis is an isomorphism onto the three-dimensional concrete
root span; injectivity comes from the explicit independent root basis and
surjectivity from the independently established span dimension. -/
noncomputable def p1WignerE2CoordinateEquiv :
    (Fin 3 → ℝ) ≃ₗ[ℝ] p1WignerE2 :=
  LinearEquiv.ofInjectiveOfFinrankEq p1WignerE2CoordinateSynthesis
    p1WignerE2CoordinateSynthesis_injective (by
      rw [Module.finrank_fin_fun, p1WignerE2_finrank])

@[simp] theorem p1WignerE2CoordinateEquiv_apply (x : Fin 3 → ℝ) :
    (p1WignerE2CoordinateEquiv x : G2Mat) = p1WignerE2RootMatrix x := by
  change (p1WignerE2CoordinateSynthesis x : G2Mat) = _
  rfl

/-- The bracket inherited from the `16 × 16` matrix commutator on the root
span. Closure is the previously proved finite matrix theorem. -/
def p1WignerE2Bracket (X Y : p1WignerE2) : p1WignerE2 :=
  ⟨(X : G2Mat) * (Y : G2Mat) - (Y : G2Mat) * (X : G2Mat),
    p1WignerE2_bracket_closed X.property Y.property⟩

/-- In root coordinates, the inherited matrix commutator has precisely the
special-fiber `e(2)` structure constants used by the repository's Wigner
contraction model. -/
theorem p1WignerE2CoordinateEquiv_bracket (x y : Fin 3 → ℝ) :
    p1WignerE2CoordinateEquiv (wignerIWBracket 0 x y) =
      p1WignerE2Bracket (p1WignerE2CoordinateEquiv x)
        (p1WignerE2CoordinateEquiv y) := by
  apply Subtype.ext
  change p1WignerE2RootMatrix (wignerIWBracket 0 x y) =
    ((p1WignerE2CoordinateEquiv x : p1WignerE2) : G2Mat) *
      ((p1WignerE2CoordinateEquiv y : p1WignerE2) : G2Mat) -
      ((p1WignerE2CoordinateEquiv y : p1WignerE2) : G2Mat) *
      ((p1WignerE2CoordinateEquiv x : p1WignerE2) : G2Mat)
  rw [p1WignerE2CoordinateEquiv_apply, p1WignerE2CoordinateEquiv_apply]
  exact (p1WignerE2RootMatrix_bracket x y).symm

/-- The canonical linear map from the concrete split-`g₂` root span to the
repository's four-dimensional Lorentz null-stabilizer carrier. It is defined
through the shared `(R,T₁,T₂)` coordinates, rather than identifying matrices
on their different underlying carriers. -/
noncomputable def p1WignerE2ToNullStabilizer :
    p1WignerE2 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  toNullStabilizerLinearMap.comp p1WignerE2CoordinateEquiv.symm.toLinearMap

/-- The map from the `16 × 16` root span to the `4 × 4` Lorentz carrier is
injective. -/
theorem p1WignerE2ToNullStabilizer_injective :
    Function.Injective p1WignerE2ToNullStabilizer := by
  exact toNullStabilizerLinearMap_injective.comp
    p1WignerE2CoordinateEquiv.symm.injective

/-- The root-span-to-Lorentz map preserves Lie brackets. The conclusion is a
finite-dimensional Lie-algebra homomorphism; it does not claim an equality of
the `7 × 7`, `16 × 16`, and `4 × 4` translation matrices. -/
theorem p1WignerE2ToNullStabilizer_bracket (X Y : p1WignerE2) :
    lieBracketMat (p1WignerE2ToNullStabilizer X)
        (p1WignerE2ToNullStabilizer Y) =
      p1WignerE2ToNullStabilizer (p1WignerE2Bracket X Y) := by
  let x := p1WignerE2CoordinateEquiv.symm X
  let y := p1WignerE2CoordinateEquiv.symm Y
  have hcoord : p1WignerE2CoordinateEquiv (wignerIWBracket 0 x y) =
      p1WignerE2Bracket X Y := by
    simpa [x, y] using p1WignerE2CoordinateEquiv_bracket x y
  change lieBracketMat (toNullStabilizerLinearMap x)
      (toNullStabilizerLinearMap y) =
    toNullStabilizerLinearMap
      (p1WignerE2CoordinateEquiv.symm (p1WignerE2Bracket X Y))
  rw [toNullStabilizerLinearMap_lieBracket]
  have hsymm := congrArg p1WignerE2CoordinateEquiv.symm hcoord
  simpa [x, y] using congrArg toNullStabilizerLinearMap hsymm

/-- The transferred `e(2)` algebra fixes the standard null reference vector in
the Lorentz model and is skew-adjoint for `diag(-1,1,1,1)`. -/
theorem p1WignerE2ToNullStabilizer_fixes_null_vector (X : p1WignerE2) :
    p1WignerE2ToNullStabilizer X *ᵥ ![1, 0, 0, 1] = 0 := by
  exact toNullStabilizerMatrix_fixes_null_vector
    (p1WignerE2CoordinateEquiv.symm X)

theorem p1WignerE2ToNullStabilizer_lorentz_skew_adjoint (X : p1WignerE2) :
    (p1WignerE2ToNullStabilizer X)ᵀ * wignerMinkowskiEta4 +
      wignerMinkowskiEta4 * p1WignerE2ToNullStabilizer X = 0 := by
  exact toNullStabilizerMatrix_lorentz_skew_adjoint
    (p1WignerE2CoordinateEquiv.symm X)

private def p1E0BracketTerm (i : Fin 5) : G2Mat :=
  if i = 1 then (3 : ℝ) • g2Basis 1
  else if i = 4 then (3 : ℝ) • g2Basis 8 else 0

private theorem p1E0_bracket_basis (i : Fin 5) :
    g2Basis 5 * p1NilBasis i - p1NilBasis i * g2Basis 5 = p1E0BracketTerm i := by
  fin_cases i
  · change g2Basis 5 * g2Basis 1 - g2Basis 1 * g2Basis 5 = 0
    apply basis_bracket_zero_of_alpha_sum_gt_three
    norm_num [g2AlphaWeight]
  · change g2Basis 5 * g2Basis 4 - g2Basis 4 * g2Basis 5 = (3 : ℝ) • g2Basis 1
    have h := g2_p1_nilradical_bracket_data.1
    dsimp [g2X4, g2E0, g2X1] at h ⊢
    calc
      g2Basis 5 * g2Basis 4 - g2Basis 4 * g2Basis 5 =
          -(g2Basis 4 * g2Basis 5 - g2Basis 5 * g2Basis 4) := by abel
      _ = -((-3 : ℝ) • g2Basis 1) := congrArg Neg.neg h
      _ = (3 : ℝ) • g2Basis 1 := by module
  · change g2Basis 5 * g2Basis 5 - g2Basis 5 * g2Basis 5 = 0
    simp
  · change g2Basis 5 * g2Basis 8 - g2Basis 8 * g2Basis 5 = 0
    apply basis_bracket_zero_of_alpha_sum_gt_three
    norm_num [g2AlphaWeight]
  · change g2Basis 5 * g2Basis 10 - g2Basis 10 * g2Basis 5 = (3 : ℝ) • g2Basis 8
    exact g2_p1_nilradical_bracket_data.2.1

private def p1X4BracketTerm (i : Fin 5) : G2Mat :=
  if i = 2 then (-3 : ℝ) • g2Basis 1
  else if i = 4 then (-2 : ℝ) • g2Basis 5 else 0

private theorem p1X4_bracket_basis (i : Fin 5) :
    g2Basis 4 * p1NilBasis i - p1NilBasis i * g2Basis 4 = p1X4BracketTerm i := by
  fin_cases i
  · change g2Basis 4 * g2Basis 1 - g2Basis 1 * g2Basis 4 = 0
    apply basis_bracket_zero_of_alpha_sum_gt_three
    norm_num [g2AlphaWeight]
  · change g2Basis 4 * g2Basis 4 - g2Basis 4 * g2Basis 4 = 0
    simp
  · change g2Basis 4 * g2Basis 5 - g2Basis 5 * g2Basis 4 = (-3 : ℝ) • g2Basis 1
    exact g2_p1_nilradical_bracket_data.1
  · change g2Basis 4 * g2Basis 8 - g2Basis 8 * g2Basis 4 = 0
    apply basis_bracket_zero_of_alpha_sum_gt_three
    norm_num [g2AlphaWeight]
  · change g2Basis 4 * g2Basis 10 - g2Basis 10 * g2Basis 4 = (-2 : ℝ) • g2Basis 5
    exact g2_p1_nilradical_bracket_data.2.2

private theorem p1_bracket_sum_left (X : G2Mat) (c : Fin 5 → ℝ) :
    X * (∑ i, c i • p1NilBasis i) - (∑ i, c i • p1NilBasis i) * X =
      ∑ i, c i • (X * p1NilBasis i - p1NilBasis i * X) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.sum_sub_distrib]
  congr 1
  ext i
  rw [smul_sub]

private theorem p1E0_bracket_sum (c : Fin 5 → ℝ) :
    (∑ i, c i • p1E0BracketTerm i) =
      c 1 • ((3 : ℝ) • g2Basis 1) + c 4 • ((3 : ℝ) • g2Basis 8) := by
  calc
    (∑ i, c i • p1E0BracketTerm i) =
        ∑ i ∈ ({(1 : Fin 5), 4} : Finset (Fin 5)), c i • p1E0BracketTerm i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      have hi1 : i ≠ (1 : Fin 5) := by
        intro h; apply hnot; simp [h]
      have hi4 : i ≠ (4 : Fin 5) := by
        intro h; apply hnot; simp [h]
      simp [p1E0BracketTerm, hi1, hi4]
    _ = c 1 • ((3 : ℝ) • g2Basis 1) + c 4 • ((3 : ℝ) • g2Basis 8) := by
      simp [p1E0BracketTerm]

private theorem p1X4_bracket_sum (c : Fin 5 → ℝ) :
    (∑ i, c i • p1X4BracketTerm i) =
      c 2 • ((-3 : ℝ) • g2Basis 1) + c 4 • ((-2 : ℝ) • g2Basis 5) := by
  calc
    (∑ i, c i • p1X4BracketTerm i) =
        ∑ i ∈ ({(2 : Fin 5), 4} : Finset (Fin 5)), c i • p1X4BracketTerm i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      have hi2 : i ≠ (2 : Fin 5) := by
        intro h; apply hnot; simp [h]
      have hi4 : i ≠ (4 : Fin 5) := by
        intro h; apply hnot; simp [h]
      simp [p1X4BracketTerm, hi2, hi4]
    _ = c 2 • ((-3 : ℝ) • g2Basis 1) + c 4 • ((-2 : ℝ) • g2Basis 5) := by
      simp [p1X4BracketTerm]

/-- The center of the stated five-dimensional positive-root nilradical is
exactly the two-dimensional top-grade span. Both inclusions are proved in the
declared `16 × 16` real matrix carrier. -/
theorem p1_center_eq_top_grade_plane : p1CenterSet = p1TopGradePlane := by
  ext Z
  constructor
  · rintro ⟨hZ, hcent⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZ
    have hE0mem : g2Basis 5 ∈ p1Nilradical := by
      exact Submodule.subset_span ⟨2, by simp [p1NilBasis, p1PositiveRootIndex]⟩
    have hE0center := hcent (g2Basis 5) hE0mem
    have hE0 : g2Basis 5 * Z - Z * g2Basis 5 = 0 := by
      calc
        g2Basis 5 * Z - Z * g2Basis 5 = -(Z * g2Basis 5 - g2Basis 5 * Z) := by abel
        _ = 0 := by rw [hE0center]; simp
    rw [← hc] at hE0
    rw [p1_bracket_sum_left] at hE0
    have hE0raw : ∑ i, c i • p1E0BracketTerm i = 0 := by
      simpa only [p1E0_bracket_basis] using hE0
    have hE0sum :
        c 1 • ((3 : ℝ) • g2Basis 1) + c 4 • ((3 : ℝ) • g2Basis 8) = 0 := by
      calc
        _ = ∑ i, c i • p1E0BracketTerm i := (p1E0_bracket_sum c).symm
        _ = 0 := hE0raw
    let dE0 : Fin 14 → ℝ := fun k =>
      if k = 1 then c 1 * 3 else if k = 8 then c 4 * 3 else 0
    have hE0lin : ∑ k : Fin 14, dE0 k • g2Basis k = 0 := by
      have hsum : ∑ k : Fin 14, dE0 k • g2Basis k =
          c 1 • ((3 : ℝ) • g2Basis 1) + c 4 • ((3 : ℝ) • g2Basis 8) := by
        calc
          (∑ k, dE0 k • g2Basis k) =
              ∑ k ∈ ({(1 : Fin 14), 8} : Finset (Fin 14)), dE0 k • g2Basis k := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k hk hnot
            have hk1 : k ≠ (1 : Fin 14) := by
              intro h; apply hnot; simp [h]
            have hk8 : k ≠ (8 : Fin 14) := by
              intro h; apply hnot; simp [h]
            simp [dE0, hk1, hk8]
          _ = c 1 • ((3 : ℝ) • g2Basis 1) + c 4 • ((3 : ℝ) • g2Basis 8) := by
            simp [dE0]
            module
      rw [hsum, hE0sum]
    have hlin := Fintype.linearIndependent_iff.mp g2Basis_linearIndependent
    have hc1 : c 1 = 0 := by
      have h := hlin dE0 hE0lin 1
      dsimp [dE0] at h
      linarith
    have hc4 : c 4 = 0 := by
      have h := hlin dE0 hE0lin 8
      dsimp [dE0] at h
      linarith
    have hX4mem : g2Basis 4 ∈ p1Nilradical := by
      exact Submodule.subset_span ⟨1, by simp [p1NilBasis, p1PositiveRootIndex]⟩
    have hX4center := hcent (g2Basis 4) hX4mem
    have hX4 : g2Basis 4 * Z - Z * g2Basis 4 = 0 := by
      calc
        g2Basis 4 * Z - Z * g2Basis 4 = -(Z * g2Basis 4 - g2Basis 4 * Z) := by abel
        _ = 0 := by rw [hX4center]; simp
    rw [← hc] at hX4
    rw [p1_bracket_sum_left] at hX4
    have hX4raw : ∑ i, c i • p1X4BracketTerm i = 0 := by
      simpa only [p1X4_bracket_basis] using hX4
    have hX4sum :
        c 2 • ((-3 : ℝ) • g2Basis 1) +
          c 4 • ((-2 : ℝ) • g2Basis 5) = 0 := by
      calc
        _ = ∑ i, c i • p1X4BracketTerm i := (p1X4_bracket_sum c).symm
        _ = 0 := hX4raw
    let dX4 : Fin 14 → ℝ := fun k => if k = 1 then c 2 * (-3) else 0
    have hX4lin : ∑ k : Fin 14, dX4 k • g2Basis k = 0 := by
      have hsum : ∑ k : Fin 14, dX4 k • g2Basis k =
          c 2 • ((-3 : ℝ) • g2Basis 1) := by
        calc
          (∑ k, dX4 k • g2Basis k) =
              ∑ k ∈ ({(1 : Fin 14)} : Finset (Fin 14)), dX4 k • g2Basis k := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k hk hnot
            have hk1 : k ≠ (1 : Fin 14) := by
              intro h; apply hnot; simp [h]
            simp [dX4, hk1]
          _ = c 2 • ((-3 : ℝ) • g2Basis 1) := by
            simp [dX4]
            module
      rw [hsum]
      have hc4zero : c 4 • ((-2 : ℝ) • g2Basis 5) = 0 := by simp [hc4]
      calc
        c 2 • ((-3 : ℝ) • g2Basis 1) =
            c 2 • ((-3 : ℝ) • g2Basis 1) + c 4 • ((-2 : ℝ) • g2Basis 5) := by
              rw [hc4zero, add_zero]
        _ = 0 := hX4sum
    have hc2 : c 2 = 0 := by
      have h := hlin dX4 hX4lin 1
      dsimp [dX4] at h
      linarith
    have hsumTop : ∑ i, c i • p1NilBasis i =
        c 0 • p1TopGradeBasis 0 + c 3 • p1TopGradeBasis 1 := by
      calc
        (∑ i, c i • p1NilBasis i) =
            ∑ i ∈ ({(0 : Fin 5), 3} : Finset (Fin 5)), c i • p1NilBasis i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i hi hnot
          fin_cases i <;> simp [p1NilBasis, p1PositiveRootIndex, *] at hnot ⊢
        _ = c 0 • p1TopGradeBasis 0 + c 3 • p1TopGradeBasis 1 := by
          simp [p1NilBasis, p1PositiveRootIndex, p1TopGradeBasis, p1TopGradeIndex]
    have hZtop : Z = c 0 • p1TopGradeBasis 0 + c 3 • p1TopGradeBasis 1 := by
      calc Z = ∑ i, c i • p1NilBasis i := hc.symm
        _ = _ := hsumTop
    rw [hZtop]
    apply add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro hZ
    refine ⟨p1TopGradePlane_le_nilradical hZ, ?_⟩
    intro B hB
    exact p1TopGradePlane_central hZ hB

/-- The proven top-grade plane is a two-dimensional central subspace. Equality
with the full center is established by `p1_center_eq_top_grade_plane`. -/
theorem p1_center_candidate_data :
    Module.finrank ℝ p1Nilradical = 5 ∧
    Module.finrank ℝ p1TopGradePlane = 2 ∧
    p1TopGradePlane ≤ p1Nilradical ∧
    ∀ Z ∈ p1TopGradePlane, ∀ B ∈ p1Nilradical, Z * B - B * Z = 0 :=
  ⟨p1Nilradical_finrank, p1TopGradePlane_finrank,
    p1TopGradePlane_le_nilradical,
    fun _Z hZ _B hB => p1TopGradePlane_central hZ hB⟩

/-- Exact e(2) brackets and square-zero translations in the independent 7D
imaginary split-octonion derivation representation. -/
theorem explicit_wigner_e2_data :
    (∀ a : Fin 3, isSplitOctDer (euc2Gen a)) ∧
    matComm (euc2Gen 0) (euc2Gen 1) = euc2Gen 2 ∧
    matComm (euc2Gen 0) (euc2Gen 2) = -euc2Gen 1 ∧
    matComm (euc2Gen 1) (euc2Gen 2) = 0 ∧
    euc2Gen 1 * euc2Gen 1 = 0 ∧ euc2Gen 2 * euc2Gen 2 = 0 ∧
    euc2Gen 1 ≠ 0 ∧ euc2Gen 2 ≠ 0 := by
  exact ⟨euc2_are_derivations, euc2_brackets.1, euc2_brackets.2.1,
    euc2_brackets.2.2, euc2_translations_nilpotent_index_two.1,
    euc2_translations_nilpotent_index_two.2.1,
    euc2_translations_nilpotent_index_two.2.2.1,
    euc2_translations_nilpotent_index_two.2.2.2⟩

/-! ## The root-span and split-octonion `e(2)` matrix realizations

The following map identifies the two concrete Lie algebras through their
shared `(R,T₁,T₂)` coordinates. Its codomain is the `7 × 7` matrix carrier;
the three image generators are casts of the already-certified integer
split-octonion derivations. This is a Lie-algebra map, not an intertwiner of
the `16`- and `7`-dimensional actions. -/

abbrev Mat7Real := Matrix (Fin 7) (Fin 7) ℝ

def euc2BasisReal (i : Fin 3) : Mat7Real :=
  (euc2Gen i).map (Int.castRingHom ℝ)

def euc2CoordinateMatrix (x : Fin 3 → ℝ) : Mat7Real :=
  ∑ i : Fin 3, x i • euc2BasisReal i

set_option maxHeartbeats 400000 in
theorem euc2CoordinateMatrix_bracket (x y : Fin 3 → ℝ) :
    euc2CoordinateMatrix (wignerIWBracket 0 x y) =
      euc2CoordinateMatrix x * euc2CoordinateMatrix y -
        euc2CoordinateMatrix y * euc2CoordinateMatrix x := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [euc2CoordinateMatrix, euc2BasisReal, wignerIWBracket,
      euc2Gen, so21Gen, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def euc2CoordinateMatrixLinear : (Fin 3 → ℝ) →ₗ[ℝ] Mat7Real where
  toFun := euc2CoordinateMatrix
  map_add' x y := by
    simp only [euc2CoordinateMatrix, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  map_smul' a x := by
    simp [euc2CoordinateMatrix, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, mul_smul]

theorem euc2CoordinateMatrix_entry_12 (x : Fin 3 → ℝ) :
    euc2CoordinateMatrix x 1 2 = x 0 := by
  simp [euc2CoordinateMatrix, euc2BasisReal, euc2Gen, so21Gen,
    Fin.sum_univ_three]

theorem euc2CoordinateMatrix_entry_01 (x : Fin 3 → ℝ) :
    euc2CoordinateMatrix x 0 1 = x 1 + x 2 := by
  simp [euc2CoordinateMatrix, euc2BasisReal, euc2Gen, so21Gen,
    Fin.sum_univ_three]

theorem euc2CoordinateMatrix_entry_02 (x : Fin 3 → ℝ) :
    euc2CoordinateMatrix x 0 2 = x 1 - x 2 := by
  simp [euc2CoordinateMatrix, euc2BasisReal, euc2Gen, so21Gen,
    Fin.sum_univ_three]
  ring

theorem euc2CoordinateMatrixLinear_injective :
    Function.Injective euc2CoordinateMatrixLinear := by
  intro x y h
  have hmat := congrArg (fun M : Mat7Real => M 1 2) h
  have hsum := congrArg (fun M : Mat7Real => M 0 1) h
  have hdiff := congrArg (fun M : Mat7Real => M 0 2) h
  have hx0 : x 0 = y 0 := by
    change euc2CoordinateMatrix x 1 2 = euc2CoordinateMatrix y 1 2 at hmat
    rw [euc2CoordinateMatrix_entry_12, euc2CoordinateMatrix_entry_12] at hmat
    exact hmat
  have hplus : x 1 + x 2 = y 1 + y 2 := by
    change euc2CoordinateMatrix x 0 1 = euc2CoordinateMatrix y 0 1 at hsum
    rw [euc2CoordinateMatrix_entry_01, euc2CoordinateMatrix_entry_01] at hsum
    exact hsum
  have hminus : x 1 - x 2 = y 1 - y 2 := by
    change euc2CoordinateMatrix x 0 2 = euc2CoordinateMatrix y 0 2 at hdiff
    rw [euc2CoordinateMatrix_entry_02, euc2CoordinateMatrix_entry_02] at hdiff
    exact hdiff
  ext i
  fin_cases i
  · exact hx0
  · simpa using (show x 1 = y 1 by linarith [hplus, hminus])
  · simpa using (show x 2 = y 2 by linarith [hplus, hminus])

noncomputable def p1WignerE2ToOctonionDerivationMatrix :
    p1WignerE2 →ₗ[ℝ] Mat7Real :=
  euc2CoordinateMatrixLinear.comp p1WignerE2CoordinateEquiv.symm.toLinearMap

theorem p1WignerE2ToOctonionDerivationMatrix_injective :
    Function.Injective p1WignerE2ToOctonionDerivationMatrix :=
  euc2CoordinateMatrixLinear_injective.comp
    p1WignerE2CoordinateEquiv.symm.injective

theorem p1WignerE2ToOctonionDerivationMatrix_bracket (X Y : p1WignerE2) :
    p1WignerE2ToOctonionDerivationMatrix (p1WignerE2Bracket X Y) =
      p1WignerE2ToOctonionDerivationMatrix X *
          p1WignerE2ToOctonionDerivationMatrix Y -
        p1WignerE2ToOctonionDerivationMatrix Y *
          p1WignerE2ToOctonionDerivationMatrix X := by
  let x := p1WignerE2CoordinateEquiv.symm X
  let y := p1WignerE2CoordinateEquiv.symm Y
  have hcoord : p1WignerE2CoordinateEquiv (wignerIWBracket 0 x y) =
      p1WignerE2Bracket X Y := by
    simpa [x, y] using p1WignerE2CoordinateEquiv_bracket x y
  have hsymm := congrArg p1WignerE2CoordinateEquiv.symm hcoord
  have hsymm' : wignerIWBracket 0 x y =
      p1WignerE2CoordinateEquiv.symm (p1WignerE2Bracket X Y) := by
    simpa using hsymm
  change euc2CoordinateMatrix (p1WignerE2CoordinateEquiv.symm
      (p1WignerE2Bracket X Y)) =
    euc2CoordinateMatrix (p1WignerE2CoordinateEquiv.symm X) *
        euc2CoordinateMatrix (p1WignerE2CoordinateEquiv.symm Y) -
      euc2CoordinateMatrix (p1WignerE2CoordinateEquiv.symm Y) *
        euc2CoordinateMatrix (p1WignerE2CoordinateEquiv.symm X)
  rw [← hsymm', euc2CoordinateMatrix_bracket]

theorem explicit_wigner_e2_translation_drazin_zero (i : Fin 2) :
    IsDrazinInverse (euc2Gen i.succ) 0 2 := by
  apply (drazin_zero_iff_power_zero (euc2Gen i.succ) 2).2
  fin_cases i
  · simpa [pow_two] using euc2_translations_nilpotent_index_two.1
  · simpa [pow_two] using euc2_translations_nilpotent_index_two.2.1

/-- The exact rational matrix for one of the two explicit translations. -/
def euc2TranslationQ (i : Fin 2) : Matrix (Fin 7) (Fin 7) ℚ :=
  toMat7Q (euc2Gen i.succ)

private def euc2T1FactorLeft : Matrix (Fin 7) (Fin 2) ℚ := fun r c =>
  match r.val, c.val with
  | 0, 1 => 1
  | 1, 0 => -1
  | 2, 0 => -1
  | 3, 1 => -1
  | 5, 0 => -1
  | 6, 0 => 1
  | _, _ => 0

private def euc2T1FactorRight : Matrix (Fin 2) (Fin 7) ℚ := fun r c =>
  match r.val, c.val with
  | 0, 0 => 1
  | 0, 3 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 5 => -1
  | 1, 6 => 1
  | _, _ => 0

private def euc2T2FactorLeft : Matrix (Fin 7) (Fin 2) ℚ := fun r c =>
  match r.val, c.val with
  | 0, 1 => 1
  | 1, 0 => -1
  | 2, 0 => 1
  | 3, 1 => -1
  | 5, 0 => 1
  | 6, 0 => 1
  | _, _ => 0

private def euc2T2FactorRight : Matrix (Fin 2) (Fin 7) ℚ := fun r c =>
  match r.val, c.val with
  | 0, 0 => 1
  | 0, 3 => 1
  | 1, 1 => 1
  | 1, 5 => 1
  | 1, 6 => 1
  | 1, 2 => -1
  | _, _ => 0

private theorem euc2Translation_factorization (i : Fin 2) :
    euc2TranslationQ i =
      (if i = 0 then euc2T1FactorLeft else euc2T2FactorLeft) *
      (if i = 0 then euc2T1FactorRight else euc2T2FactorRight) := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [euc2TranslationQ, euc2T1FactorLeft, euc2T1FactorRight,
      euc2T2FactorLeft, euc2T2FactorRight, toMat7Q, euc2Gen, so21Gen,
      Matrix.mul_apply]

private def euc2TranslationMinorMap : Fin 2 → Fin 7 :=
  fun i => ⟨i.val, by omega⟩

private theorem euc2Translation_minor (i : Fin 2) :
    (euc2TranslationQ i).submatrix euc2TranslationMinorMap
      euc2TranslationMinorMap = !![0, 1; -1, 0] := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [euc2TranslationQ, euc2TranslationMinorMap, toMat7Q,
      euc2Gen, so21Gen, Matrix.submatrix_apply]

private theorem euc2Translation_minor_det_ne_zero (i : Fin 2) :
    ((euc2TranslationQ i).submatrix euc2TranslationMinorMap
      euc2TranslationMinorMap).det ≠ 0 := by
  rw [euc2Translation_minor]
  norm_num

/-- Both explicit translation operators have exact rank two on the rational
seven-dimensional imaginary split-octonion carrier. The upper bound follows
from a displayed 7×2 by 2×7 factorization; the lower bound is witnessed by a
nonzero 2×2 minor. -/
theorem euc2Translation_rank_two (i : Fin 2) :
    (euc2TranslationQ i).rank = 2 := by
  have hminor := Matrix.rank_submatrix_le (euc2TranslationQ i)
    euc2TranslationMinorMap euc2TranslationMinorMap
  have hminor_rank :
      ((euc2TranslationQ i).submatrix euc2TranslationMinorMap
        euc2TranslationMinorMap).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero (euc2Translation_minor_det_ne_zero i)]
    simp
  have hupper : (euc2TranslationQ i).rank ≤ 2 := by
    rw [euc2Translation_factorization i]
    calc
      ((if i = 0 then euc2T1FactorLeft else euc2T2FactorLeft) *
        (if i = 0 then euc2T1FactorRight else euc2T2FactorRight)).rank ≤
          (if i = 0 then euc2T1FactorRight else euc2T2FactorRight).rank :=
            Matrix.rank_mul_le_right _ _
      _ ≤ 2 := by
        simpa using Matrix.rank_le_height
          (if i = 0 then euc2T1FactorRight else euc2T2FactorRight)
  exact (Nat.le_antisymm (hminor_rank.symm.trans_le hminor) hupper).symm

/-- The rational `7×7` translation matrices have rank two, mutually annihilate,
and have zero as their index-two Drazin inverse. -/
theorem explicit_wigner_e2_translation_exact_data :
    (∀ i : Fin 2, (euc2TranslationQ i).rank = 2) ∧
    (euc2Gen 1 * euc2Gen 2 = 0 ∧ euc2Gen 2 * euc2Gen 1 = 0) ∧
    (∀ i : Fin 2, IsDrazinInverse (euc2Gen i.succ) 0 2) := by
  exact ⟨euc2Translation_rank_two, euc2_translation_products_zero,
    explicit_wigner_e2_translation_drazin_zero⟩

/-- The induced endomorphism of the rational imaginary-octonion coordinate space. -/
def euc2TranslationEnd (i : Fin 2) : Module.End ℚ (Fin 7 → ℚ) :=
  Matrix.toLin' (euc2TranslationQ i)

private theorem euc2TranslationQ_sq (i : Fin 2) :
    euc2TranslationQ i * euc2TranslationQ i = 0 := by
  have hcast (A : Mat7) :
      toMat7Q A * toMat7Q A = toMat7Q (A * A) := by
    simpa [toMat7Q] using
      (Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := A)).symm
  fin_cases i
  · change toMat7Q (euc2Gen 1) * toMat7Q (euc2Gen 1) = 0
    rw [hcast]
    simpa [toMat7Q] using
      congrArg toMat7Q euc2_translations_nilpotent_index_two.1
  · change toMat7Q (euc2Gen 2) * toMat7Q (euc2Gen 2) = 0
    rw [hcast]
    simpa [toMat7Q] using
      congrArg toMat7Q euc2_translations_nilpotent_index_two.2.1

private theorem euc2TranslationEnd_sq (i : Fin 2) :
    euc2TranslationEnd i ^ 2 = 0 := by
  change Matrix.toLin' (euc2TranslationQ i) ^ 2 = 0
  calc
    Matrix.toLin' (euc2TranslationQ i) ^ 2 =
        Matrix.toLin' ((euc2TranslationQ i) ^ 2) := by simp
    _ = 0 := by rw [pow_two, euc2TranslationQ_sq]; simp

/-- Each explicit translation instantiates the repository's `Index2Drazin` type
over ℚ, with zero Drazin inverse. -/
noncomputable def euc2TranslationIndex2Drazin (i : Fin 2) :
    Index2Drazin ℚ (Fin 7 → ℚ) :=
  Index2Drazin.ofIsDrazinInverse
    ((drazin_zero_iff_power_zero (euc2TranslationEnd i) 2).2
      (euc2TranslationEnd_sq i))

theorem euc2TranslationIndex2Drazin_core_radical (i : Fin 2) :
    (euc2TranslationIndex2Drazin i).Pcore = 0 ∧
    (euc2TranslationIndex2Drazin i).Qrad = LinearMap.id ∧
    (euc2TranslationIndex2Drazin i).Nrad = euc2TranslationEnd i := by
  simp [euc2TranslationIndex2Drazin, Index2Drazin.ofIsDrazinInverse,
    Index2Drazin.Pcore, Index2Drazin.Qrad, Index2Drazin.Nrad]

/-- The e(2) matrices fix the null reference vector e₁−e₄ pointwise on the 7D
imaginary split-octonion carrier. -/
theorem explicit_wigner_e2_fixes_null_reference (a : Fin 3) (r : Fin 8) :
    applyDer7 (euc2Gen a) (octBasis 1 - octBasis 4) r = 0 := by
  exact euc2_fixes_null_reference a r

theorem explicit_wigner_e2_reference_is_null :
    splitOctNorm (octBasis 1 - octBasis 4) = 0 :=
  euc2_null_reference_norm

#print axioms p1Nilradical_finrank
#print axioms p1TopGradePlane_finrank
#print axioms p1Parabolic_finrank
#print axioms p1WignerE2Basis_linearIndependent
#print axioms p1WignerE2_finrank
#print axioms p1WignerE2_le_parabolic
#print axioms p1WignerE2_bracket_data
#print axioms p1WignerE2_bracket_closed
#print axioms p1TopGradePlane_central
#print axioms p1_center_eq_top_grade_plane
#print axioms explicit_wigner_e2_data
#print axioms explicit_wigner_e2_translation_drazin_zero
#print axioms explicit_wigner_e2_fixes_null_reference
#print axioms euc2Translation_rank_two
#print axioms explicit_wigner_e2_translation_exact_data
#print axioms euc2TranslationIndex2Drazin_core_radical
#print axioms p1WignerE2CoordinateSynthesis
#print axioms p1WignerE2CoordinateEquiv
#print axioms p1WignerE2CoordinateEquiv_bracket
#print axioms p1WignerE2ToNullStabilizer_injective
#print axioms p1WignerE2ToNullStabilizer_bracket
#print axioms p1WignerE2ToNullStabilizer_fixes_null_vector
#print axioms p1WignerE2ToNullStabilizer_lorentz_skew_adjoint
#print axioms euc2CoordinateMatrixLinear_injective
#print axioms p1WignerE2ToOctonionDerivationMatrix_injective
#print axioms p1WignerE2ToOctonionDerivationMatrix_bracket

end InfoGeometry.PureMath.SplitG2P1WignerCenter

private theorem noncomm_witness_mat_7_Rat :
    ∃ X Y : Matrix (Fin 7) (Fin 7) ℚ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 7, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 7)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 7, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_7_Real :
    ∃ X Y : Matrix (Fin 7) (Fin 7) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 7, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 7)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 7, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
