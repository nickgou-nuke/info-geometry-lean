/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Cl55WittFullLieClosure
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.LinearIndependent.Basic

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-!
# The compact negative sector of the five-mode Clifford representation

The five matrices `creation i - annihilation i` are the negative Clifford
generators on the existing `MatStage 5` carrier. Their five linear words and
ten ordered quadratic words form a fifteen-dimensional Lie subalgebra.

This file proves the negative Clifford relations, closure, generatedness,
linear independence, dimension, and skew-adjointness inside the native
five-grade Lie algebra. It does not infer a classical Lie equivalence from
dimension, or assume an equivalence with `su(4)`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Canonical.Cl55CompactNegativeLieSector

open scoped Matrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl55WittCAR
open InfoGeometry.Canonical.Cl55WittLieRouting
open InfoGeometry.Canonical.Cl55WittFullLieClosure

/-- The negative Clifford generators in the existing five-mode CAR model. -/
def negative (i : Fin 5) : MatStage 5 := creation i - annihilation i

/-- The antisymmetrized quadratic word; it is zero when the indices agree. -/
def negativeBivector (i j : Fin 5) : MatStage 5 :=
  (1 / 2 : ℝ) • bracket (negative i) (negative j)

/-- An ordered pair indexes one of the ten distinct quadratic generators. -/
@[reducible] def NegativePair := {ij : Fin 5 × Fin 5 // ij.1 < ij.2}

/-- Five vectors and ten ordered bivectors. -/
@[reducible] def NegativeIndex := Fin 5 ⊕ NegativePair

def compactGenerator : NegativeIndex → MatStage 5 :=
  Sum.elim negative (fun p => negativeBivector p.1.1 p.1.2)

/-- The actual linear span of the fifteen concrete generators. -/
def compactNegativeSpan : Submodule ℝ (MatStage 5) :=
  Submodule.span ℝ (Set.range compactGenerator)

theorem negative_sq (i : Fin 5) : negative i * negative i = -1 := by
  calc
    negative i * negative i =
        creation i * creation i + annihilation i * annihilation i -
          (creation i * annihilation i + annihilation i * creation i) := by
      unfold negative
      noncomm_ring
    _ = -1 := by
      rw [creation_same_site_sq, annihilation_same_site_sq,
        creation_annihilation_same_site]
      simp

/-- The negative-definite Clifford relation, including the diagonal. -/
theorem negative_anticomm (i j : Fin 5) :
    negative i * negative j + negative j * negative i =
      if i = j then (-2 : ℝ) • (1 : MatStage 5) else 0 := by
  calc
    negative i * negative j + negative j * negative i =
        (creation i * creation j + creation j * creation i) +
          (annihilation i * annihilation j + annihilation j * annihilation i) -
          (creation i * annihilation j + annihilation j * creation i) -
          (annihilation i * creation j + creation j * annihilation i) := by
      unfold negative
      noncomm_ring
    _ = if i = j then (-2 : ℝ) • (1 : MatStage 5) else 0 := by
      rw [creation_anticomm, annihilation_anticomm,
        creation_annihilation_anticomm, annihilation_creation_anticomm]
      split_ifs <;> module

theorem negative_mul_swap {i j : Fin 5} (h : i ≠ j) :
    negative j * negative i = -(negative i * negative j) := by
  apply add_eq_zero_iff_eq_neg.mp
  simpa [h, add_comm] using negative_anticomm i j

@[simp] theorem negativeBivector_self (i : Fin 5) :
    negativeBivector i i = 0 := by
  simp [negativeBivector, bracket_self]

theorem negativeBivector_swap (i j : Fin 5) :
    negativeBivector i j = -negativeBivector j i := by
  unfold negativeBivector
  rw [bracket_swap, smul_neg]

theorem negativeBivector_eq_product {i j : Fin 5} (h : i ≠ j) :
    negativeBivector i j = negative i * negative j := by
  unfold negativeBivector bracket
  rw [negative_mul_swap h]
  module

theorem negative_bracket_negative (i j : Fin 5) :
    bracket (negative i) (negative j) = (2 : ℝ) • negativeBivector i j := by
  unfold negativeBivector
  rw [smul_smul]
  norm_num

/-- The Clifford vector-bivector action, with its exact normalization. -/
theorem negative_product_bracket (i j k : Fin 5) :
    bracket (negative i * negative j) (negative k) =
      (if i = k then (2 : ℝ) • negative j else 0) -
        (if j = k then (2 : ℝ) • negative i else 0) := by
  calc
    bracket (negative i * negative j) (negative k) =
        negative i * (negative j * negative k + negative k * negative j) -
          (negative i * negative k + negative k * negative i) * negative j := by
      unfold bracket
      noncomm_ring
    _ = (if i = k then (2 : ℝ) • negative j else 0) -
        (if j = k then (2 : ℝ) • negative i else 0) := by
      rw [negative_anticomm, negative_anticomm]
      by_cases hik : i = k <;> by_cases hjk : j = k <;>
        simp only [hik, hjk, if_true, if_false, Matrix.mul_smul,
          Matrix.smul_mul, mul_one, one_mul, mul_zero, zero_mul] <;> module

theorem negativeBivector_bracket_negative (i j k : Fin 5) :
    bracket (negativeBivector i j) (negative k) =
      (if i = k then (2 : ℝ) • negative j else 0) -
        (if j = k then (2 : ℝ) • negative i else 0) := by
  by_cases h : i = j
  · subst j
    simp [bracket, negativeBivector_self]
  · rw [negativeBivector_eq_product h]
    exact negative_product_bracket i j k

theorem negative_mem_span (i : Fin 5) : negative i ∈ compactNegativeSpan := by
  exact Submodule.subset_span (Set.mem_range_self (Sum.inl i))

theorem negativeBivector_mem_span (i j : Fin 5) :
    negativeBivector i j ∈ compactNegativeSpan := by
  rcases lt_trichotomy i j with h | h | h
  · exact Submodule.subset_span
      (Set.mem_range_self (Sum.inr (⟨(i, j), h⟩ : NegativePair)))
  · subst j
    simp
  · rw [negativeBivector_swap]
    exact compactNegativeSpan.neg_mem (Submodule.subset_span
      (Set.mem_range_self (Sum.inr (⟨(j, i), h⟩ : NegativePair))))

theorem negative_bracket_negative_mem (i j : Fin 5) :
    bracket (negative i) (negative j) ∈ compactNegativeSpan := by
  rw [negative_bracket_negative]
  exact compactNegativeSpan.smul_mem 2 (negativeBivector_mem_span i j)

theorem negativeBivector_bracket_negative_mem (i j k : Fin 5) :
    bracket (negativeBivector i j) (negative k) ∈ compactNegativeSpan := by
  rw [negativeBivector_bracket_negative]
  apply compactNegativeSpan.sub_mem
  · split_ifs
    · exact compactNegativeSpan.smul_mem 2 (negative_mem_span j)
    · exact compactNegativeSpan.zero_mem
  · split_ifs
    · exact compactNegativeSpan.smul_mem 2 (negative_mem_span i)
    · exact compactNegativeSpan.zero_mem

/-- Each original negative generator normalizes the entire fifteen-word span. -/
theorem negative_bracket_span (i : Fin 5) {Y : MatStage 5}
    (hY : Y ∈ compactNegativeSpan) :
    bracket (negative i) Y ∈ compactNegativeSpan := by
  refine Submodule.span_induction
    (p := fun Y _ => bracket (negative i) Y ∈ compactNegativeSpan)
    ?_ ?_ ?_ ?_ hY
  · rintro Y ⟨j | p, rfl⟩
    · exact negative_bracket_negative_mem i j
    · change bracket (negative i) (negativeBivector p.1.1 p.1.2) ∈ _
      rw [bracket_swap]
      exact compactNegativeSpan.neg_mem
        (negativeBivector_bracket_negative_mem p.1.1 p.1.2 i)
  · simp [bracket]
  · intro X Y _ _ hX hY
    rw [bracket_add_right]
    exact compactNegativeSpan.add_mem hX hY
  · intro c Y _ hY
    rw [bracket_smul_right]
    exact compactNegativeSpan.smul_mem c hY

/-- Jacobi promotes normalization by the five generators to full Lie closure. -/
theorem compactNegativeSpan_bracket_mem {X Y : MatStage 5}
    (hX : X ∈ compactNegativeSpan) (hY : Y ∈ compactNegativeSpan) :
    bracket X Y ∈ compactNegativeSpan := by
  refine Submodule.span_induction
    (p := fun X _ => bracket X Y ∈ compactNegativeSpan)
    ?_ ?_ ?_ ?_ hX
  · rintro X ⟨i | p, rfl⟩
    · exact negative_bracket_span i hY
    · change bracket (negativeBivector p.1.1 p.1.2) Y ∈ _
      rw [negativeBivector, bracket_smul_left, bracket_jacobi_left]
      apply compactNegativeSpan.smul_mem
      exact compactNegativeSpan.sub_mem
        (negative_bracket_span p.1.1 (negative_bracket_span p.1.2 hY))
        (negative_bracket_span p.1.2 (negative_bracket_span p.1.1 hY))
  · simp [bracket]
  · intro X₁ X₂ _ _ h₁ h₂
    rw [bracket_add_left]
    exact compactNegativeSpan.add_mem h₁ h₂
  · intro c X _ hX
    rw [bracket_smul_left]
    exact compactNegativeSpan.smul_mem c hX

/-- The native compact negative Lie sector on the existing matrix carrier. -/
def compactNegativeLieSubalgebra : LieSubalgebra ℝ (MatStage 5) :=
  { compactNegativeSpan with
    lie_mem' := by
      intro X Y hX hY
      exact compactNegativeSpan_bracket_mem hX hY }

theorem compactNegativeLieSubalgebra_eq_lieSpan :
    compactNegativeLieSubalgebra =
      LieSubalgebra.lieSpan ℝ (MatStage 5) (Set.range negative) := by
  apply le_antisymm
  · change compactNegativeSpan ≤
      (LieSubalgebra.lieSpan ℝ (MatStage 5) (Set.range negative) :
        Submodule ℝ (MatStage 5))
    apply Submodule.span_le.mpr
    rintro X ⟨i | p, rfl⟩
    · exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
    · change negativeBivector p.1.1 p.1.2 ∈ _
      apply (LieSubalgebra.lieSpan ℝ (MatStage 5) (Set.range negative)).smul_mem
      exact (LieSubalgebra.lieSpan ℝ (MatStage 5) (Set.range negative)).lie_mem
        (LieSubalgebra.subset_lieSpan (Set.mem_range_self p.1.1))
        (LieSubalgebra.subset_lieSpan (Set.mem_range_self p.1.2))
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨i, rfl⟩
    exact negative_mem_span i

theorem negative_mem_witt (i : Fin 5) :
    negative i ∈ wittFiveGradeLieSubalgebra := by
  apply wittFiveGradeLieSubalgebra.sub_mem
  · exact laneSpace_le_span .posOne
      (Submodule.subset_span (Set.mem_range_self i))
  · exact laneSpace_le_span .negOne
      (Submodule.subset_span (Set.mem_range_self i))

/-- The compact sector is a subalgebra of the already certified full CAR closure. -/
theorem compactNegativeLieSubalgebra_le_witt :
    compactNegativeLieSubalgebra ≤ wittFiveGradeLieSubalgebra := by
  rw [compactNegativeLieSubalgebra_eq_lieSpan, LieSubalgebra.lieSpan_le]
  rintro X ⟨i, rfl⟩
  exact negative_mem_witt i

theorem negative_transpose (i : Fin 5) : (negative i)ᵀ = -negative i := by
  have ha : (annihilation i)ᵀ = creation i := by
    rw [← creation_transpose, Matrix.transpose_transpose]
  unfold negative
  rw [Matrix.transpose_sub, creation_transpose, ha]
  module

/-- Compactness evidence uses the positive real transpose form on the spinor carrier. -/
theorem compactNegativeLieSubalgebra_le_so :
    compactNegativeLieSubalgebra ≤
      LieAlgebra.Orthogonal.so (InfoGeometry.Clifford.TowerMatrix.Idx 5) ℝ := by
  rw [compactNegativeLieSubalgebra_eq_lieSpan, LieSubalgebra.lieSpan_le]
  rintro X ⟨i, rfl⟩
  exact (LieAlgebra.Orthogonal.mem_so (R := ℝ)
    (n := InfoGeometry.Clifford.TowerMatrix.Idx 5) (negative i)).mpr
    (negative_transpose i)

theorem compactNegative_transpose {X : MatStage 5}
    (hX : X ∈ compactNegativeLieSubalgebra) : Xᵀ = -X := by
  exact (LieAlgebra.Orthogonal.mem_so (R := ℝ)
    (n := InfoGeometry.Clifford.TowerMatrix.Idx 5) X).mp
    (compactNegativeLieSubalgebra_le_so hX)

/-- Anticommuting with one negative generator is a linear coefficient readout. -/
def negativeAnticommutator (i : Fin 5) : MatStage 5 →ₗ[ℝ] MatStage 5 where
  toFun X := negative i * X + X * negative i
  map_add' X Y := by noncomm_ring
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

@[simp] theorem negativeAnticommutator_negative (i j : Fin 5) :
    negativeAnticommutator i (negative j) =
      if i = j then (-2 : ℝ) • (1 : MatStage 5) else 0 :=
  negative_anticomm i j

theorem negative_linearIndependent : LinearIndependent ℝ negative := by
  rw [Fintype.linearIndependent_iff]
  intro g h j
  have hr := congrArg (negativeAnticommutator j) h
  simp only [map_sum, map_smul, map_zero] at hr
  simp_rw [negativeAnticommutator_negative] at hr
  have hz : (g j * (-2 : ℝ)) • (1 : MatStage 5) = 0 := by
    simpa [smul_smul] using hr
  have hs : g j * (-2 : ℝ) = 0 :=
    (smul_eq_zero.mp hz).resolve_right one_ne_zero
  linarith

/-- A two-step readout extracts an ordered bivector coefficient. -/
def negativePairReadout (p : NegativePair) : MatStage 5 →ₗ[ℝ] MatStage 5 :=
  (negativeAnticommutator p.1.1).comp
    (LinearMap.mulRight ℝ (negative p.1.2) -
      LinearMap.mulLeft ℝ (negative p.1.2))

@[simp] theorem negativePairReadout_apply (p : NegativePair) (X : MatStage 5) :
    negativePairReadout p X =
      negativeAnticommutator p.1.1 (bracket X (negative p.1.2)) := rfl

theorem negativePairReadout_bivector (p x : NegativePair) :
    negativePairReadout p (negativeBivector x.1.1 x.1.2) =
      if x = p then (4 : ℝ) • (1 : MatStage 5) else 0 := by
  rw [negativePairReadout_apply, negativeBivector_bracket_negative]
  by_cases hxp : x = p
  · subst x
    have hne := ne_of_lt p.2
    norm_num [hne, negativeAnticommutator_negative, smul_smul]
  · by_cases ha : x.1.1 = p.1.2
    · have hlt : p.1.2 < x.1.2 := by simpa [ha] using x.2
      have hb : x.1.2 ≠ p.1.2 := (ne_of_lt hlt).symm
      have hc : p.1.1 ≠ x.1.2 := ne_of_lt (lt_trans p.2 hlt)
      simp [ha, hb, hc, hxp, negativeAnticommutator_negative]
    · by_cases hb : x.1.2 = p.1.2
      · have hc : p.1.1 ≠ x.1.1 := by
          intro heq
          apply hxp
          apply Subtype.ext
          exact Prod.ext heq.symm hb
        simp [ha, hb, hc, hxp, negativeAnticommutator_negative]
      · simp [ha, hb, hxp]

theorem negativeBivector_linearIndependent :
    LinearIndependent ℝ
      (fun p : NegativePair => negativeBivector p.1.1 p.1.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g h p
  have hr := congrArg (negativePairReadout p) h
  simp only [map_sum, map_smul, map_zero] at hr
  simp_rw [negativePairReadout_bivector] at hr
  have hz : (g p * (4 : ℝ)) • (1 : MatStage 5) = 0 := by
    simpa [smul_smul] using hr
  have hs : g p * (4 : ℝ) = 0 :=
    (smul_eq_zero.mp hz).resolve_right one_ne_zero
  linarith

/- The following private linear map uses the already imported global parity
   relations; no additional Fock or physical carrier is introduced. -/
private def parityConjugation : MatStage 5 →ₗ[ℝ] MatStage 5 where
  toFun X := globalChirality 5 * X * globalChirality 5
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem parityConjugation_mul (X Y : MatStage 5) :
    parityConjugation (X * Y) = parityConjugation X * parityConjugation Y := by
  change globalChirality 5 * (X * Y) * globalChirality 5 =
    (globalChirality 5 * X * globalChirality 5) *
      (globalChirality 5 * Y * globalChirality 5)
  calc
    globalChirality 5 * (X * Y) * globalChirality 5 =
        globalChirality 5 * X * (globalChirality 5 * globalChirality 5) *
          Y * globalChirality 5 := by
      rw [InfoGeometry.Clifford.JordanWignerCAR.globalChirality_sq]
      noncomm_ring
    _ = _ := by noncomm_ring

private theorem parityConjugation_negative (i : Fin 5) :
    parityConjugation (negative i) = -negative i := by
  have hc :=
    InfoGeometry.Canonical.Cl11TensorTowerGlobalParity.globalChirality_anticomm_jwCreation 5 i
  have ha :=
    InfoGeometry.Canonical.Cl11TensorTowerGlobalParity.globalChirality_anticomm_jwAnnihilation 5 i
  have hanti : globalChirality 5 * negative i =
      -(negative i * globalChirality 5) := by
    apply add_eq_zero_iff_eq_neg.mp
    calc
      globalChirality 5 * negative i + negative i * globalChirality 5 =
          (globalChirality 5 * creation i + creation i * globalChirality 5) -
            (globalChirality 5 * annihilation i + annihilation i * globalChirality 5) := by
        unfold negative
        noncomm_ring
      _ = 0 := by rw [hc, ha]; simp
  change globalChirality 5 * negative i * globalChirality 5 = -negative i
  rw [hanti, neg_mul, mul_assoc,
    InfoGeometry.Clifford.JordanWignerCAR.globalChirality_sq, mul_one]

private theorem parityConjugation_bivector (i j : Fin 5) :
    parityConjugation (negativeBivector i j) = negativeBivector i j := by
  unfold negativeBivector bracket
  rw [map_smul, map_sub, parityConjugation_mul, parityConjugation_mul,
    parityConjugation_negative, parityConjugation_negative]
  simp

theorem negative_span_disjoint_bivector_span :
    Disjoint (Submodule.span ℝ (Set.range negative))
      (Submodule.span ℝ
        (Set.range (fun p : NegativePair => negativeBivector p.1.1 p.1.2))) := by
  have ho : ∀ X ∈ Submodule.span ℝ (Set.range negative),
      parityConjugation X = -X := by
    intro X hX
    refine Submodule.span_induction
      (p := fun X _ => parityConjugation X = -X) ?_ ?_ ?_ ?_ hX
    · rintro X ⟨i, rfl⟩
      exact parityConjugation_negative i
    · simp
    · intro X Y _ _ hX hY
      rw [map_add, hX, hY, neg_add]
    · intro c X _ hX
      rw [map_smul, hX, smul_neg]
  have he : ∀ X ∈ Submodule.span ℝ
      (Set.range (fun p : NegativePair => negativeBivector p.1.1 p.1.2)),
      parityConjugation X = X := by
    intro X hX
    refine Submodule.span_induction
      (p := fun X _ => parityConjugation X = X) ?_ ?_ ?_ ?_ hX
    · rintro X ⟨p, rfl⟩
      exact parityConjugation_bivector p.1.1 p.1.2
    · simp
    · intro X Y _ _ hX hY
      rw [map_add, hX, hY]
    · intro c X _ hX
      rw [map_smul, hX]
  apply Submodule.disjoint_def.mpr
  intro X hX hY
  have hodd := ho X hX
  have heven := he X hY
  have hsum : X + X = 0 := by
    calc
      X + X = parityConjugation X + X := by rw [heven]
      _ = -X + X := by rw [hodd]
      _ = 0 := neg_add_cancel X
  have hz : (2 : ℝ) • X = 0 := by simpa [two_smul] using hsum
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- All fifteen displayed generators are independent; dimension is not a fingerprint. -/
theorem compactGenerator_linearIndependent : LinearIndependent ℝ compactGenerator := by
  exact negative_linearIndependent.sum_type negativeBivector_linearIndependent
    negative_span_disjoint_bivector_span

theorem compactNegativeSpan_finrank : Module.finrank ℝ compactNegativeSpan = 15 := by
  unfold compactNegativeSpan
  rw [finrank_span_eq_card compactGenerator_linearIndependent]
  decide

/-- Exact dimension of the closed native Lie sector. -/
theorem compactNegativeLieSubalgebra_finrank :
    Module.finrank ℝ compactNegativeLieSubalgebra = 15 :=
  compactNegativeSpan_finrank

/-- The complete bivector commutation table, derived from the vector action and Jacobi. -/
theorem negativeBivector_bracket_negativeBivector (i j k l : Fin 5) :
    bracket (negativeBivector i j) (negativeBivector k l) =
      (if i = k then (2 : ℝ) • negativeBivector j l else 0) -
        (if j = k then (2 : ℝ) • negativeBivector i l else 0) +
        (if i = l then (2 : ℝ) • negativeBivector k j else 0) -
        (if j = l then (2 : ℝ) • negativeBivector k i else 0) := by
  have hjac :
      bracket (negativeBivector i j) (bracket (negative k) (negative l)) =
        bracket (bracket (negativeBivector i j) (negative k)) (negative l) +
          bracket (negative k) (bracket (negativeBivector i j) (negative l)) := by
    rw [bracket_jacobi_left]
    module
  have hsubLeft (X Y Z : MatStage 5) :
      bracket (X - Y) Z = bracket X Z - bracket Y Z := by
    unfold bracket
    noncomm_ring
  have hsubRight (X Y Z : MatStage 5) :
      bracket X (Y - Z) = bracket X Y - bracket X Z := by
    unfold bracket
    noncomm_ring
  have hnegLeft (X Y : MatStage 5) : bracket (-X) Y = -bracket X Y := by
    unfold bracket
    noncomm_ring
  have hnegRight (X Y : MatStage 5) : bracket X (-Y) = -bracket X Y := by
    unfold bracket
    noncomm_ring
  have hzeroLeft (X : MatStage 5) : bracket 0 X = 0 := by simp [bracket]
  have hzeroRight (X : MatStage 5) : bracket X 0 = 0 := by simp [bracket]
  by_cases hkl : k = l
  · subst l
    by_cases hik : i = k
    · subst i
      by_cases hjk : j = k
      · subst j
        simp [negativeBivector_self, bracket]
      · simp only [negativeBivector_self, if_pos rfl, if_neg hjk, hzeroRight]
        rw [negativeBivector_swap k j]
        simp only [smul_neg, ite_true, sub_zero, add_neg_cancel]
    · by_cases hjk : j = k
      · subst j
        simp only [negativeBivector_self, if_neg hik, if_pos rfl, hzeroRight]
        rw [negativeBivector_swap k i]
        simp only [smul_neg, ite_true, zero_sub, add_zero, sub_self]
      · simp [hik, hjk, negativeBivector_self, bracket]
  · change bracket (negativeBivector i j)
        ((1 / 2 : ℝ) • bracket (negative k) (negative l)) = _
    rw [bracket_smul_right, hjac, negativeBivector_bracket_negative,
      negativeBivector_bracket_negative]
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      by_cases hil : i = l <;> by_cases hjl : j = l <;>
      all_goals try omega
    all_goals
      simp_all [negativeBivector_self,
        hsubLeft, hsubRight, hnegLeft, hnegRight, hzeroLeft, hzeroRight,
        bracket_smul_left, bracket_smul_right, negative_bracket_negative,
        smul_add, smul_sub, smul_smul]
      <;> module

end InfoGeometry.Canonical.Cl55CompactNegativeLieSector
