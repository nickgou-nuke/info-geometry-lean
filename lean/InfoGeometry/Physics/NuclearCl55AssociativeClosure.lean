/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.NuclearCl55FiveGrade
import InfoGeometry.Clifford.Cl11TensorTower
import InfoGeometry.Canonical.Cl55WittCAR
import InfoGeometry.Canonical.Cl55WittLieRouting
import InfoGeometry.OperatorAlgebra.ChiralRetainedWordFiveGradeClosure
import Mathlib.Tactic
set_option autoImplicit false

open scoped Matrix Kronecker
open InfoGeometry.Clifford
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Canonical.Cl55WittCAR
open InfoGeometry.Canonical.Cl55WittLieRouting
open InfoGeometry.OperatorAlgebra

namespace InfoGeometry.Physics.NuclearCl55FiveGrade

private lemma matStage0_one_apply (i j : Idx 0) :
    (1 : MatStage 0) i j = 1 := by
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]

private lemma jwCreation4_0_apply (r0 c0 : Idx 0)
    (rb0 rb1 rb2 rb3 cb0 cb1 cb2 cb3 : Fin 2) :
    jwCreation 4 0 ((((r0, rb0), rb1), rb2), rb3)
        ((((c0, cb0), cb1), cb2), cb3) =
      wittCreationBase rb0 cb0 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb1 cb1 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb2 cb2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb3 cb3 := by
  dsimp [jwCreation, jwStringWithBase, globalChirality, kronPow, Matrix.kroneckerMap]
  rw [matStage0_one_apply, one_mul]

private lemma jwCreation4_1_apply (r0 c0 : Idx 0)
    (rb0 rb1 rb2 rb3 cb0 cb1 cb2 cb3 : Fin 2) :
    jwCreation 4 1 ((((r0, rb0), rb1), rb2), rb3)
        ((((c0, cb0), cb1), cb2), cb3) =
      gamma_chiral_base rb0 cb0 *
        wittCreationBase rb1 cb1 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb2 cb2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb3 cb3 := by
  dsimp [jwCreation, jwStringWithBase, globalChirality, kronPow, Matrix.kroneckerMap]
  rw [matStage0_one_apply, one_mul]

private lemma jwCreation4_2_apply (r0 c0 : Idx 0)
    (rb0 rb1 rb2 rb3 cb0 cb1 cb2 cb3 : Fin 2) :
    jwCreation 4 2 ((((r0, rb0), rb1), rb2), rb3)
        ((((c0, cb0), cb1), cb2), cb3) =
      gamma_chiral_base rb0 cb0 *
        gamma_chiral_base rb1 cb1 *
        wittCreationBase rb2 cb2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) rb3 cb3 := by
  dsimp [jwCreation, jwStringWithBase, globalChirality, kronPow, Matrix.kroneckerMap]
  rw [matStage0_one_apply, one_mul]

private lemma jwCreation4_3_apply (r0 c0 : Idx 0)
    (rb0 rb1 rb2 rb3 cb0 cb1 cb2 cb3 : Fin 2) :
    jwCreation 4 3 ((((r0, rb0), rb1), rb2), rb3)
        ((((c0, cb0), cb1), cb2), cb3) =
      gamma_chiral_base rb0 cb0 *
        gamma_chiral_base rb1 cb1 *
        gamma_chiral_base rb2 cb2 *
        wittCreationBase rb3 cb3 := by
  dsimp [jwCreation, jwStringWithBase, globalChirality, kronPow, Matrix.kroneckerMap]
  rw [matStage0_one_apply, one_mul]

private theorem jwCreation4_fourfold_ne_zero :
    jwCreation 4 0 * jwCreation 4 1 * jwCreation 4 2 * jwCreation 4 3 ≠ 0 := by
  let r0 : Idx 4 := ((((default, 0), 0), 0), 0)
  let r1 : Idx 4 := ((((default, 1), 0), 0), 0)
  let r2 : Idx 4 := ((((default, 1), 1), 0), 0)
  let r3 : Idx 4 := ((((default, 1), 1), 1), 0)
  let r4 : Idx 4 := ((((default, 1), 1), 1), 1)
  intro h0
  have hEntry := congrArg (fun M : MatStage 4 => M r0 r4) h0
  have hu0 : ∀ k : Idx 4, jwCreation 4 0 r0 k ≠ 0 → k = r1 := by
    intro k hk
    rcases k with ⟨⟨⟨⟨k0, b0⟩, b1⟩, b2⟩, b3⟩
    have hk0 : k0 = default := Subsingleton.elim k0 default
    dsimp only [r0, r1] at hk ⊢
    rw [hk0, jwCreation4_0_apply] at hk
    rw [hk0]
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
      · (try norm_num [wittCreationBase, Matrix.one_apply] at hk)
        try rfl
  have hu1 : ∀ k : Idx 4, jwCreation 4 1 r1 k ≠ 0 → k = r2 := by
    intro k hk
    rcases k with ⟨⟨⟨⟨k0, b0⟩, b1⟩, b2⟩, b3⟩
    have hk0 : k0 = default := Subsingleton.elim k0 default
    dsimp only [r1, r2] at hk ⊢
    rw [hk0, jwCreation4_1_apply] at hk
    rw [hk0]
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
      · (try norm_num [wittCreationBase, gamma_chiral_base, gamma_0_base,
          gamma_1_base, Cl11Matrix.J1, Cl11Matrix.Eminus, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_two] at hk)
        try rfl
  have hu2 : ∀ k : Idx 4, jwCreation 4 2 r2 k ≠ 0 → k = r3 := by
    intro k hk
    rcases k with ⟨⟨⟨⟨k0, b0⟩, b1⟩, b2⟩, b3⟩
    have hk0 : k0 = default := Subsingleton.elim k0 default
    dsimp only [r2, r3] at hk ⊢
    rw [hk0, jwCreation4_2_apply] at hk
    rw [hk0]
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
      · (try norm_num [wittCreationBase, gamma_chiral_base, gamma_0_base,
          gamma_1_base, Cl11Matrix.J1, Cl11Matrix.Eminus, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_two] at hk)
        try rfl
  have hProd :
      (jwCreation 4 0 * jwCreation 4 1 * jwCreation 4 2 * jwCreation 4 3) r0 r4 =
        jwCreation 4 0 r0 r1 * jwCreation 4 1 r1 r2 *
          jwCreation 4 2 r2 r3 * jwCreation 4 3 r3 r4 := by
    have hm1 : ∀ c, (jwCreation 4 0 * jwCreation 4 1) r0 c =
        jwCreation 4 0 r0 r1 * jwCreation 4 1 r1 c := by
      intro c
      rw [Matrix.mul_apply, Finset.sum_eq_single r1]
      · intro k _ hkne
        have h0k : jwCreation 4 0 r0 k = 0 := by
          by_contra hne
          exact hkne (hu0 k hne)
        rw [h0k, zero_mul]
      · simp
    have hm2 : ∀ c, (jwCreation 4 0 * jwCreation 4 1 * jwCreation 4 2) r0 c =
        jwCreation 4 0 r0 r1 * jwCreation 4 1 r1 r2 * jwCreation 4 2 r2 c := by
      intro c
      rw [Matrix.mul_apply, Finset.sum_eq_single r2]
      · rw [hm1 r2, mul_assoc]
      · intro k _ hkne
        rw [hm1 k]
        by_cases hk2 : jwCreation 4 1 r1 k = 0
        · rw [hk2, mul_zero, zero_mul]
        · exact absurd (hu1 k hk2) hkne
      · simp
    rw [Matrix.mul_apply, Finset.sum_eq_single r3]
    · rw [hm2 r3]
    · intro k _ hkne
      rw [hm2 k]
      by_cases hk3 : jwCreation 4 2 r2 k = 0
      · rw [hk3, mul_zero, zero_mul]
      · exact absurd (hu2 k hk3) hkne
    · simp
  rw [hProd, Matrix.zero_apply] at hEntry
  have hv0 : jwCreation 4 0 r0 r1 = 1 := by
    simp [r0, r1, jwCreation4_0_apply, wittCreationBase]
  have hv1 : jwCreation 4 1 r1 r2 = 1 := by
    norm_num [r1, r2, jwCreation4_1_apply, wittCreationBase, gamma_chiral_base,
      gamma_0_base, gamma_1_base, Cl11Matrix.J1, Cl11Matrix.Eminus,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hv2 : jwCreation 4 2 r2 r3 = 1 := by
    norm_num [r2, r3, jwCreation4_2_apply, wittCreationBase, gamma_chiral_base,
      gamma_0_base, gamma_1_base, Cl11Matrix.J1, Cl11Matrix.Eminus,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hv3 : jwCreation 4 3 r3 r4 = 1 := by
    norm_num [r3, r4, jwCreation4_3_apply, wittCreationBase, gamma_chiral_base,
      gamma_0_base, gamma_1_base, Cl11Matrix.J1, Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]
  rw [hv0, hv1, hv2, hv3] at hEntry
  norm_num at hEntry

private theorem creationFour_ne_zero :
    creation 0 * creation 1 * creation 2 * creation 3 ≠ 0 := by
  let P : MatStage 4 :=
    jwCreation 4 0 * jwCreation 4 1 * jwCreation 4 2 * jwCreation 4 3
  intro h
  have hEmbed : matStageEmbed 4 P = 0 := by
    simpa [P, creation] using h
  have hP0 : P = 0 := by
    apply matStageEmbed_injective 4
    simpa using hEmbed
  exact jwCreation4_fourfold_ne_zero hP0

private noncomputable def operatorGradeSpace : Grade5 → Submodule ℝ (MatStage 5)
  | .minusTwo => wittNegTwo
  | .minusOne => wittNegOne
  | .zero => wittZero
  | .plusOne => wittPosOne
  | .plusTwo => wittPosTwo

/-- Five-grade Lie carrier spanned by the `±2, ±1, 0` operator eigenspaces of `numberAdjoint`. -/
noncomputable def operatorFiveGrade : Submodule ℝ (MatStage 5) :=
  ⨆ g : Grade5, operatorGradeSpace g

private theorem operatorGradeSpace_le_operatorFiveGrade (g : Grade5) :
    operatorGradeSpace g ≤ operatorFiveGrade :=
  le_iSup operatorGradeSpace g

private theorem operatorFiveGrade_eq_iSup_gradeSpace :
    operatorFiveGrade = ⨆ g : Grade5, operatorGradeSpace g :=
  rfl

private theorem operatorGradeSpace_number_weight (g : Grade5) {X : MatStage 5}
    (hX : X ∈ operatorGradeSpace g) :
    bracket numberOperator X = (gradeValue g : ℝ) • X := by
  have hg : X ∈ InfoGeometry.Canonical.Cl55WittLieRouting.gradeSubmodule (gradeValue g) := by
    cases g with
    | minusTwo => exact wittNegTwo_le_gradeSubmodule hX
    | minusOne => exact wittNegOne_le_gradeSubmodule hX
    | zero => exact wittZero_le_gradeSubmodule hX
    | plusOne => exact wittPosOne_le_gradeSubmodule hX
    | plusTwo => exact wittPosTwo_le_gradeSubmodule hX
  exact hg

private noncomputable def gradeSpacePlusFour : Option Grade5 → Submodule ℝ (MatStage 5)
  | none => Module.End.eigenspace numberAdjoint 4
  | some g => operatorGradeSpace g

private def gradeValuePlusFour : Option Grade5 → ℝ
  | none => 4
  | some g => (gradeValue g : ℝ)

private theorem gradeValuePlusFour_injective :
    Function.Injective gradeValuePlusFour := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some g => cases g <;> norm_num [gradeValuePlusFour, gradeValue] at hij
  | some g =>
      cases j with
      | none => cases g <;> norm_num [gradeValuePlusFour, gradeValue] at hij
      | some g' =>
          cases g <;> cases g' <;>
            first | rfl | norm_num [gradeValuePlusFour, gradeValue] at hij

private theorem gradeSpacePlusFour_independent :
    iSupIndep gradeSpacePlusFour := by
  have hEig := (Module.End.eigenspaces_iSupIndep numberAdjoint).comp
    gradeValuePlusFour_injective
  apply hEig.mono
  intro i X hX
  cases i with
  | none => exact hX
  | some g =>
      change X ∈ Module.End.eigenspace numberAdjoint (gradeValue g : ℝ)
      rw [Module.End.mem_eigenspace_iff]
      simpa [numberAdjoint] using operatorGradeSpace_number_weight g hX

/-- The five-grade Lie space is not an associative subalgebra of `MatStage 5`:
products of two `+2` creation-pair elements can have grade `+4`, which is
nonzero and disjoint from the five included eigenspaces. -/
theorem operatorFiveGrade_not_closed_under_mul :
    ∃ x y : MatStage 5,
      x ∈ operatorFiveGrade ∧ y ∈ operatorFiveGrade ∧ x * y ∉ operatorFiveGrade := by
  let P : MatStage 5 := creation 0 * creation 1
  let Q : MatStage 5 := creation 2 * creation 3
  have hPspace : P ∈ operatorGradeSpace Grade5.plusTwo := by
    change creation 0 * creation 1 ∈ wittPosTwo
    unfold wittPosTwo
    exact Submodule.subset_span ⟨(0, 1), rfl⟩
  have hQspace : Q ∈ operatorGradeSpace Grade5.plusTwo := by
    change creation 2 * creation 3 ∈ wittPosTwo
    unfold wittPosTwo
    exact Submodule.subset_span ⟨(2, 3), rfl⟩
  have hPmem : P ∈ operatorFiveGrade :=
    (operatorGradeSpace_le_operatorFiveGrade Grade5.plusTwo) hPspace
  have hQmem : Q ∈ operatorFiveGrade :=
    (operatorGradeSpace_le_operatorFiveGrade Grade5.plusTwo) hQspace
  have hPgrade : P ∈ InfoGeometry.Canonical.Cl55WittLieRouting.gradeSubmodule 2 := by
    simpa [P] using creation_quadratic_mem_gradeSubmodule 0 1
  have hQgrade : Q ∈ InfoGeometry.Canonical.Cl55WittLieRouting.gradeSubmodule 2 := by
    simpa [Q] using creation_quadratic_mem_gradeSubmodule 2 3
  have hPQgrade : P * Q ∈ InfoGeometry.Canonical.Cl55WittLieRouting.gradeSubmodule 4 := by
    simpa using gradeSubmodule_mul_mem hPgrade hQgrade
  have hPQeigen : P * Q ∈ Module.End.eigenspace numberAdjoint 4 := by
    rw [Module.End.mem_eigenspace_iff]
    change HasOperatorGrade numberOperator (P * Q) 4 at hPQgrade
    unfold HasOperatorGrade at hPQgrade
    simpa [numberAdjoint, bracket] using hPQgrade
  have hPQne : P * Q ≠ 0 := by
    intro h
    apply creationFour_ne_zero
    simpa [P, Q, mul_assoc] using h
  have hPQnot : P * Q ∉ operatorFiveGrade := by
    intro hmem
    have hmem' : P * Q ∈ ⨆ g : Grade5, operatorGradeSpace g := by
      rw [← operatorFiveGrade_eq_iSup_gradeSpace]
      exact hmem
    have hrest : P * Q ∈
        ⨆ (j : Option Grade5) (_ : j ≠ none), gradeSpacePlusFour j := by
      have hle : (⨆ g : Grade5, operatorGradeSpace g) ≤
          ⨆ (j : Option Grade5) (_ : j ≠ none), gradeSpacePlusFour j := by
        apply iSup_le
        intro g
        exact le_iSup₂_of_le (some g) (by simp) le_rfl
      exact hle hmem'
    have hbot : P * Q ∈ (⊥ : Submodule ℝ (MatStage 5)) :=
      (gradeSpacePlusFour_independent none).le_bot ⟨hPQeigen, hrest⟩
    have hzero : P * Q = 0 := by simpa using hbot
    exact hPQne hzero
  exact ⟨P, Q, hPmem, hQmem, hPQnot⟩

end InfoGeometry.Physics.NuclearCl55FiveGrade
