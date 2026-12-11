/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Cl55CompactNegativeLieSector
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Basis

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-!
# An explicit orthogonal model of the negative Clifford Lie sector

The map is constructed from coordinates, not from a comparison of dimensions.
Its normalization is `fᵢ ↦ 2 J₀ᵢ` and `fᵢ fⱼ ↦ -2 Jᵢⱼ`. A coordinate
inverse reconstructs every skew-symmetric six-by-six matrix. The exact
Clifford commutation tables prove that the resulting linear equivalence
preserves Lie brackets.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Canonical.Cl55CompactOrthogonalEquiv

open scoped Matrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl55WittLieRouting
open InfoGeometry.Canonical.Cl55CompactNegativeLieSector

@[reducible] def CompactSector := compactNegativeLieSubalgebra
@[reducible] def SixIndex := Option (Fin 5)
@[reducible] def Mat6 := Matrix SixIndex SixIndex ℝ
@[reducible] def Orthogonal6 := LieAlgebra.Orthogonal.so SixIndex ℝ

def nativeVector (i : Fin 5) : CompactSector := ⟨negative i, negative_mem_span i⟩

def nativeBivector (i j : Fin 5) : CompactSector :=
  ⟨negativeBivector i j, negativeBivector_mem_span i j⟩

/-- The span carrier and its Lie-subalgebra refinement have the same elements. -/
def compactSpanEquiv :
    (Submodule.span ℝ (Set.range compactGenerator)) ≃ₗ[ℝ] CompactSector where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compactBasis : Module.Basis NegativeIndex ℝ CompactSector :=
  (Module.Basis.span compactGenerator_linearIndependent).map compactSpanEquiv

@[simp] theorem compactBasis_inl (i : Fin 5) :
    compactBasis (Sum.inl i) = nativeVector i := by
  change ((Module.Basis.span compactGenerator_linearIndependent).map
    compactSpanEquiv) (Sum.inl i) = nativeVector i
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

@[simp] theorem compactBasis_inr (p : NegativePair) :
    compactBasis (Sum.inr p) = nativeBivector p.1.1 p.1.2 := by
  change ((Module.Basis.span compactGenerator_linearIndependent).map
    compactSpanEquiv) (Sum.inr p) = nativeBivector p.1.1 p.1.2
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

def elementary (a b : SixIndex) : Mat6 :=
  Matrix.single a b 1 - Matrix.single b a 1

@[simp] theorem elementary_self (a : SixIndex) : elementary a a = 0 := by
  simp [elementary]

theorem elementary_swap (a b : SixIndex) : elementary a b = -elementary b a := by
  unfold elementary
  module

@[simp] theorem elementary_some_none (i : Fin 5) :
    elementary (some i) none = -elementary none (some i) := elementary_swap _ _

private theorem single_mul (a b c d : SixIndex) :
    (Matrix.single a b (1 : ℝ) : Mat6) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by
  by_cases h : b = c
  · subst c
    simp
  · simpa [h] using Matrix.single_mul_single_of_ne (1 : ℝ) a b c h (1 : ℝ)

theorem elementary_bracket (a b c d : SixIndex) :
    ⁅elementary a b, elementary c d⁆ =
      (if b = c then elementary a d else 0) -
        (if b = d then elementary a c else 0) -
        (if a = c then elementary b d else 0) +
        (if a = d then elementary b c else 0) := by
  simp only [LieRing.of_associative_ring_bracket, elementary,
    sub_mul, mul_sub, single_mul]
  by_cases hbc : b = c <;> by_cases hbd : b = d <;>
    by_cases hac : a = c <;> by_cases had : a = d <;>
    simp_all [hbc, hbd, hac, had, eq_comm] <;> module

def vectorRotation (i : Fin 5) : Mat6 := (2 : ℝ) • elementary none (some i)

def bivectorRotation (i j : Fin 5) : Mat6 :=
  (-2 : ℝ) • elementary (some i) (some j)

@[simp] theorem bivectorRotation_self (i : Fin 5) : bivectorRotation i i = 0 := by
  simp [bivectorRotation]

theorem bivectorRotation_swap (i j : Fin 5) :
    bivectorRotation i j = -bivectorRotation j i := by
  unfold bivectorRotation
  rw [elementary_swap, smul_neg]

theorem vectorRotation_bracket (i j : Fin 5) :
    ⁅vectorRotation i, vectorRotation j⁆ = (2 : ℝ) • bivectorRotation i j := by
  simp only [vectorRotation, bivectorRotation, smul_lie, lie_smul, elementary_bracket]
  by_cases h : i = j <;> simp [h] <;> module

theorem bivectorRotation_bracket_vector (i j k : Fin 5) :
    ⁅bivectorRotation i j, vectorRotation k⁆ =
      (if i = k then (2 : ℝ) • vectorRotation j else 0) -
        (if j = k then (2 : ℝ) • vectorRotation i else 0) := by
  simp only [vectorRotation, bivectorRotation, smul_lie, lie_smul, elementary_bracket]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp [hik, hjk, elementary_some_none] <;> module

theorem bivectorRotation_bracket_bivector (i j k l : Fin 5) :
    ⁅bivectorRotation i j, bivectorRotation k l⁆ =
      (if i = k then (2 : ℝ) • bivectorRotation j l else 0) -
        (if j = k then (2 : ℝ) • bivectorRotation i l else 0) +
        (if i = l then (2 : ℝ) • bivectorRotation k j else 0) -
        (if j = l then (2 : ℝ) • bivectorRotation k i else 0) := by
  simp only [bivectorRotation, smul_lie, lie_smul, elementary_bracket,
    Option.some.injEq]
  rw [elementary_swap (some k) (some j), elementary_swap (some k) (some i)]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    by_cases hil : i = l <;> by_cases hjl : j = l <;>
    simp_all [hik, hjk, hil, hjl, eq_comm] <;> module

/-- Coordinate reconstruction with the normalization of the Clifford commutator. -/
def skewMatrix (c : NegativeIndex → ℝ) : Mat6
  | none, none => 0
  | none, some j => 2 * c (Sum.inl j)
  | some i, none => -2 * c (Sum.inl i)
  | some i, some j =>
      if h : i < j then -2 * c (Sum.inr ⟨(i, j), h⟩)
      else if h : j < i then 2 * c (Sum.inr ⟨(j, i), h⟩)
      else 0

theorem skewMatrix_transpose (c : NegativeIndex → ℝ) :
    (skewMatrix c)ᵀ = -skewMatrix c := by
  ext i j
  cases i with
  | none => cases j <;> simp [skewMatrix]
  | some i =>
      cases j with
      | none => simp [skewMatrix]
      | some j =>
          by_cases hij : i < j
          · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
            simp [skewMatrix, hij, hji]
          · by_cases hji : j < i
            · simp [skewMatrix, hij, hji]
            · simp [skewMatrix, hij, hji]

def skewCoordinateMap : (NegativeIndex → ℝ) →ₗ[ℝ] Orthogonal6 where
  toFun c := ⟨skewMatrix c,
    (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := SixIndex) (skewMatrix c)).mpr
    (skewMatrix_transpose c)⟩
  map_add' c d := by
    apply Subtype.ext
    ext i j
    change (skewMatrix (c + d)) i j = (skewMatrix c + skewMatrix d) i j
    cases i <;> cases j <;>
      simp only [skewMatrix, Matrix.add_apply, Pi.add_apply]
    all_goals (try split_ifs) <;> ring
  map_smul' r c := by
    apply Subtype.ext
    ext i j
    change (skewMatrix (r • c)) i j = (r • skewMatrix c) i j
    cases i <;> cases j <;>
      simp only [skewMatrix, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    all_goals (try split_ifs) <;> ring

def skewCoordinates : Orthogonal6 →ₗ[ℝ] (NegativeIndex → ℝ) where
  toFun A := Sum.elim (fun i => A.1 none (some i) / 2)
    (fun p => -A.1 (some p.1.1) (some p.1.2) / 2)
  map_add' A B := by
    funext p
    cases p <;> simp <;> ring
  map_smul' r A := by
    funext p
    cases p <;> simp <;> ring

theorem skewCoordinates_skewCoordinateMap (c : NegativeIndex → ℝ) :
    skewCoordinates (skewCoordinateMap c) = c := by
  funext p
  cases p with
  | inl i => simp [skewCoordinates, skewCoordinateMap, skewMatrix]
  | inr p => simp [skewCoordinates, skewCoordinateMap, skewMatrix, p.2]

private theorem two_mul_div_two (x : ℝ) : (2 : ℝ) * (x / 2) = x := by
  ring

private theorem neg_two_mul_neg_div_two (x : ℝ) :
    -((2 : ℝ) * (-x / 2)) = x := by
  rw [two_mul_div_two]
  simp

theorem skewCoordinateMap_skewCoordinates (A : Orthogonal6) :
    skewCoordinateMap (skewCoordinates A) = A := by
  have hA := (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := SixIndex)
    (A : Mat6)).mp A.2
  have hskew (i j : SixIndex) : A.1 j i = -A.1 i j :=
    congrFun (congrFun hA i) j
  have hdiag (i : SixIndex) : A.1 i i = 0 := by
    have h := hskew i i
    linarith
  apply Subtype.ext
  ext i j
  cases i with
  | none =>
      cases j with
      | none => simp [skewCoordinateMap, skewCoordinates, skewMatrix, hdiag]
      | some j =>
          simp only [skewCoordinateMap, skewCoordinates, skewMatrix,
            LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
          exact two_mul_div_two _
  | some i =>
      cases j with
      | none =>
          simp only [skewCoordinateMap, skewCoordinates, skewMatrix,
            LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
          rw [hskew none (some i)]
          ring
      | some j =>
          by_cases hij : i < j
          · simp [skewCoordinateMap, skewCoordinates, skewMatrix, hij] <;> ring
          · by_cases hji : j < i
            · simp only [skewCoordinateMap, skewCoordinates, skewMatrix, hij, hji,
                dite_false, dite_true, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
              rw [hskew (some i) (some j)]
              ring
            · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
              subst j
              simp [skewCoordinateMap, skewCoordinates, skewMatrix, hdiag]

def skewCoordinateEquiv : (NegativeIndex → ℝ) ≃ₗ[ℝ] Orthogonal6 :=
  { skewCoordinateMap with
    invFun := skewCoordinates
    left_inv := skewCoordinates_skewCoordinateMap
    right_inv := skewCoordinateMap_skewCoordinates }

/-- An explicit linear equivalence with a proved coordinate inverse. -/
def compactOrthogonalLinearEquiv : CompactSector ≃ₗ[ℝ] Orthogonal6 :=
  compactBasis.equivFun.trans skewCoordinateEquiv

def rho : CompactSector →ₗ[ℝ] Mat6 :=
  (LieAlgebra.Orthogonal.so SixIndex ℝ).toSubmodule.subtype.comp
    compactOrthogonalLinearEquiv.toLinearMap

theorem rho_basis (p : NegativeIndex) :
    rho (compactBasis p) = skewMatrix (fun q => if p = q then 1 else 0) := by
  change skewMatrix (compactBasis.equivFun (compactBasis p)) = _
  congr 1
  funext q
  exact Module.Basis.equivFun_self compactBasis p q

theorem rho_nativeVector (i : Fin 5) : rho (nativeVector i) = vectorRotation i := by
  rw [← compactBasis_inl i, rho_basis]
  ext a b
  cases a <;> cases b <;>
    simp [skewMatrix, vectorRotation, elementary, Matrix.single_apply, eq_comm] <;>
    split_ifs <;> ring

private theorem rho_ordered_bivector (p : NegativePair) :
    rho (nativeBivector p.1.1 p.1.2) = bivectorRotation p.1.1 p.1.2 := by
  rw [← compactBasis_inr p, rho_basis]
  ext a b
  have hp : p.1.1 < p.1.2 := p.2
  cases a with
  | none => cases b <;> simp [skewMatrix, bivectorRotation, elementary]
  | some a =>
    cases b with
    | none => simp [skewMatrix, bivectorRotation, elementary]
    | some b =>
      simp only [skewMatrix, bivectorRotation, elementary, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, Option.some.injEq,
        Sum.inr.injEq]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hne : ¬ (p.1.2 = a ∧ p.1.1 = b) := fun ⟨h1, h2⟩ => by omega
        have heq : (p = ⟨(a, b), hab⟩) ↔ (p.1.1 = a ∧ p.1.2 = b) := by
          simp [Subtype.ext_iff, Prod.ext_iff]
        simp [hab, hne, heq]
      · have h1 : ¬ (p.1.1 = a ∧ p.1.2 = a) := fun ⟨h1, h2⟩ => by omega
        have h2 : ¬ (p.1.2 = a ∧ p.1.1 = a) := fun ⟨h1, h2⟩ => by omega
        simp [h1, h2]
      · have hnab : ¬ a < b := not_lt_of_gt hba
        have hne : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ => by omega
        have heq : (p = ⟨(b, a), hba⟩) ↔ (p.1.2 = a ∧ p.1.1 = b) := by
          simp [Subtype.ext_iff, Prod.ext_iff, and_comm]
        simp [hnab, hba, hne, heq]
        split_ifs <;> ring

theorem nativeBivector_self (i : Fin 5) : nativeBivector i i = 0 := by
  apply Subtype.ext
  exact negativeBivector_self i

theorem nativeBivector_swap (i j : Fin 5) :
    nativeBivector i j = -nativeBivector j i := by
  apply Subtype.ext
  exact negativeBivector_swap i j

theorem rho_nativeBivector (i j : Fin 5) :
    rho (nativeBivector i j) = bivectorRotation i j := by
  rcases lt_trichotomy i j with h | h | h
  · exact rho_ordered_bivector ⟨(i, j), h⟩
  · subst j
    rw [nativeBivector_self, map_zero, bivectorRotation_self]
  · rw [nativeBivector_swap, map_neg, rho_ordered_bivector ⟨(j, i), h⟩,
      bivectorRotation_swap j i, neg_neg]

theorem nativeVector_bracket (i j : Fin 5) :
    ⁅nativeVector i, nativeVector j⁆ = (2 : ℝ) • nativeBivector i j := by
  apply Subtype.ext
  exact negative_bracket_negative i j

theorem nativeBivector_bracket_vector (i j k : Fin 5) :
    ⁅nativeBivector i j, nativeVector k⁆ =
      (if i = k then (2 : ℝ) • nativeVector j else 0) -
        (if j = k then (2 : ℝ) • nativeVector i else 0) := by
  apply Subtype.ext
  change bracket (negativeBivector i j) (negative k) = _
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simpa [hik, hjk, nativeVector, nativeBivector] using
      negativeBivector_bracket_negative i j k

private theorem compactSector_coe_ite (p : Prop) [Decidable p]
    (x y : CompactSector) :
    ((if p then x else y : CompactSector) : MatStage 5) =
      if p then (x : MatStage 5) else y := by
  by_cases hp : p <;> simp [hp]

theorem nativeBivector_bracket_bivector (i j k l : Fin 5) :
    ⁅nativeBivector i j, nativeBivector k l⁆ =
      (if i = k then (2 : ℝ) • nativeBivector j l else 0) -
        (if j = k then (2 : ℝ) • nativeBivector i l else 0) +
        (if i = l then (2 : ℝ) • nativeBivector k j else 0) -
        (if j = l then (2 : ℝ) • nativeBivector k i else 0) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    by_cases hil : i = l <;> by_cases hjl : j = l <;>
    simpa [LieRing.of_associative_ring_bracket, bracket, nativeBivector,
      compactSector_coe_ite, hik, hjk, hil, hjl] using
      negativeBivector_bracket_negativeBivector i j k l

private theorem rho_bivector_vector (i j k : Fin 5) :
    rho ⁅nativeBivector i j, nativeVector k⁆ =
      ⁅rho (nativeBivector i j), rho (nativeVector k)⁆ := by
  rw [nativeBivector_bracket_vector, rho_nativeBivector, rho_nativeVector,
    bivectorRotation_bracket_vector]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp [hik, hjk, rho_nativeVector]

theorem rho_lie_basis (p q : NegativeIndex) :
    rho ⁅compactBasis p, compactBasis q⁆ =
      ⁅rho (compactBasis p), rho (compactBasis q)⁆ := by
  cases p with
  | inl i =>
      cases q with
      | inl j =>
          simp only [compactBasis_inl, nativeVector_bracket, map_smul,
            rho_nativeVector, rho_nativeBivector, vectorRotation_bracket]
      | inr q =>
          simp only [compactBasis_inl, compactBasis_inr]
          calc
            rho ⁅nativeVector i, nativeBivector q.1.1 q.1.2⁆ =
                -rho ⁅nativeBivector q.1.1 q.1.2, nativeVector i⁆ := by
              have hskew :
                  ⁅nativeVector i, nativeBivector q.1.1 q.1.2⁆ =
                    -⁅nativeBivector q.1.1 q.1.2, nativeVector i⁆ :=
                (lie_skew (nativeVector i)
                  (nativeBivector q.1.1 q.1.2)).symm
              rw [hskew, map_neg]
            _ = -⁅rho (nativeBivector q.1.1 q.1.2), rho (nativeVector i)⁆ := by
              rw [rho_bivector_vector]
            _ = ⁅rho (nativeVector i), rho (nativeBivector q.1.1 q.1.2)⁆ :=
              lie_skew (rho (nativeVector i))
                (rho (nativeBivector q.1.1 q.1.2))
  | inr p =>
      cases q with
      | inl k =>
          simpa only [compactBasis_inl, compactBasis_inr] using
            rho_bivector_vector p.1.1 p.1.2 k
      | inr q =>
          simp only [compactBasis_inr]
          rw [nativeBivector_bracket_bivector, rho_nativeBivector,
            rho_nativeBivector, bivectorRotation_bracket_bivector]
          have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
          by_cases hik : p.1.1 = q.1.1 <;> by_cases hjk : p.1.2 = q.1.1 <;>
            by_cases hil : p.1.1 = q.1.2 <;> by_cases hjl : p.1.2 = q.1.2 <;>
            simp_all [rho_nativeBivector, hne]

/-- Basis checking is promoted to all pairs by bilinearity. -/
theorem rho_map_lie (X Y : CompactSector) : rho ⁅X, Y⁆ = ⁅rho X, rho Y⁆ := by
  let F : CompactSector →ₗ[ℝ] CompactSector →ₗ[ℝ] Mat6 :=
    LinearMap.mk₂ ℝ (fun X Y => rho ⁅X, Y⁆)
      (by intros; simp only [add_lie, map_add])
      (by intros; simp only [smul_lie, map_smul])
      (by intros; simp only [lie_add, map_add])
      (by intros; simp only [lie_smul, map_smul])
  let G : CompactSector →ₗ[ℝ] CompactSector →ₗ[ℝ] Mat6 :=
    LinearMap.mk₂ ℝ (fun X Y => ⁅rho X, rho Y⁆)
      (by intros; simp only [map_add, add_lie])
      (by intros; simp only [map_smul, smul_lie])
      (by intros; simp only [map_add, lie_add])
      (by intros; simp only [map_smul, lie_smul])
  have hFG : F = G := by
    apply compactBasis.ext
    intro p
    apply compactBasis.ext
    intro q
    exact rho_lie_basis p q
  exact congrArg (fun H : CompactSector →ₗ[ℝ] CompactSector →ₗ[ℝ] Mat6 => H X Y) hFG

/-- The fifteen-dimensional negative sector is explicitly the compact orthogonal algebra. -/
def compactOrthogonalEquiv : CompactSector ≃ₗ⁅ℝ⁆ Orthogonal6 :=
  { compactOrthogonalLinearEquiv with
    map_lie' := by
      intro X Y
      apply Subtype.ext
      exact rho_map_lie X Y }

/-- Standard numerical indexing of the six-dimensional orthogonal carrier. -/
def orthogonalFinSixEquiv :
    Orthogonal6 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 6) ℝ where
  toFun A := ⟨Matrix.reindex (finSuccEquiv 5).symm (finSuccEquiv 5).symm A.1, by
    apply (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := Fin 6)
      (Matrix.reindex (finSuccEquiv 5).symm (finSuccEquiv 5).symm A.1)).mpr
    have hA := (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := SixIndex)
      (A : Mat6)).mp A.2
    ext i j
    exact congrFun (congrFun hA (finSuccEquiv 5 i)) (finSuccEquiv 5 j)⟩
  invFun A := ⟨Matrix.reindex (finSuccEquiv 5) (finSuccEquiv 5) A.1, by
    apply (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := SixIndex)
      (Matrix.reindex (finSuccEquiv 5) (finSuccEquiv 5) A.1)).mpr
    have hA := (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := Fin 6)
      (A : Matrix (Fin 6) (Fin 6) ℝ)).mp A.2
    ext i j
    simpa [Matrix.reindex_apply, Matrix.transpose_apply] using
      congrFun (congrFun hA ((finSuccEquiv 5).symm i))
        ((finSuccEquiv 5).symm j)⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  right_inv A := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  map_add' A B := by
    apply Subtype.ext
    rfl
  map_smul' c A := by
    apply Subtype.ext
    rfl
  map_lie' := by
    intro A B
    apply Subtype.ext
    exact (Matrix.reindexLieEquiv (finSuccEquiv 5).symm).map_lie A.1 B.1

/-- A genuine native Lie equivalence to Mathlib's definite `so(6,ℝ)`. -/
def compactNegativeSoSixEquiv :
    compactNegativeLieSubalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 6) ℝ :=
  compactOrthogonalEquiv.trans orthogonalFinSixEquiv

end InfoGeometry.Canonical.Cl55CompactOrthogonalEquiv
