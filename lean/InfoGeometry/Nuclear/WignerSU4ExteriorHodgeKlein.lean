/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Projective.KleinQuadricPlucker
import InfoGeometry.Algebra.HodgeStarSignatureFour
import InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
import InfoGeometry.Physics.NuclearWignerSupermultipletSymmetry

/-!
# Wigner SU(4) Exterior Algebra `Λ^k(ℝ⁴)`, Hodge Star, Klein Quadric `6 = 3_{T=1} ⊕ 3_{T=0}`, & Casimir

Formalizes:
1. The 5-graded real exterior algebra `Λ(ℝ⁴)` with grade dimensions `(1, 4, 6, 4, 1)` and total
   dimension `16`.
2. Constructive Hodge star `hodgeStar4 : Ext4R →ₗ[ℝ] Ext4R` reversing grade `k ↦ 4 - k`,
   satisfying `⋆² = (-1)^(k(4-k))`, matching `HodgeStarSignatureFour.hodgeEuclidean` on `Λ²(ℝ⁴)`,
   and obeying `blade S * ⋆(blade T) = δ_{S,T} vol₄`.
3. The Klein quadric / Plücker relation `p ∧ p = (2 * kleinQ p) • vol₄` on `Λ²(ℝ⁴)`.
4. Orthogonal self-dual / anti-self-dual projector decomposition `6 = 3_{T=1} ⊕ 3_{T=0}`,
   the `3 + 3` norm-difference characterization of the Klein quadric, and its bridge to the
   two-nucleon `6_A = (S=0, T=1) ⊕ (S=1, T=0)` Wigner pairing sector.
5. Wigner `SU(4)` Casimir `C₂(P, P', P'')` for `(0,0,0)`, `(1/2,1/2,±1/2)`, `(1,0,0)`,
   `(1,1,±1)` and `(Z, N)` cluster-patch symmetry energy / Wigner cusp.
-/

noncomputable section

namespace InfoGeometry.Nuclear.WignerSU4ExteriorHodgeKlein

open scoped BigOperators Matrix TensorProduct
open Algebra.TensorProduct
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Algebra.HodgeStarSignatureFour
open InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
open InfoGeometry.Physics.NuclearWignerSupermultiplet

/-! ### 1. 5-Graded Exterior Carrier (`Ext4R`) -/

/-- Dimension `C(4, k)` of the `k`-th exterior grade of `ℝ⁴`. -/
def wignerExteriorDim (k : ℕ) : ℕ := Nat.choose 4 k

/-- Fundamental 4-dimensional real spin-isospin vector space `ℝ⁴`. -/
abbrev V4R := Fin 4 → ℝ

/-- Real 16-dimensional exterior algebra `Λ(ℝ⁴)`. -/
abbrev Ext4R := ExteriorAlgebra ℝ V4R

/-- Standard basis vector `e_i` of `ℝ⁴`. -/
def eVec (i : Fin 4) : V4R := Pi.single i 1

/-- Standard exterior generator `e_i ∈ Λ¹(ℝ⁴) ⊂ Λ(ℝ⁴)`. -/
def eGen (i : Fin 4) : Ext4R := ExteriorAlgebra.ι ℝ (eVec i)

/-- Standard basis of `ℝ⁴`. -/
def vBasis4 : Module.Basis (Fin 4) ℝ V4R := Pi.basisFun ℝ (Fin 4)

/-- Basis of `⋀[ℝ]^k V4R` indexed by `k`-element subsets of `Fin 4`. -/
def degreeBasis4 (k : ℕ) :
    Module.Basis (Set.powersetCard (Fin 4) k) ℝ (⋀[ℝ]^k V4R) :=
  vBasis4.exteriorPower k

instance degree4_finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (⋀[ℝ]^k V4R) :=
  Module.Basis.finiteDimensional_of_finite (degreeBasis4 k)

/-- Full 16-element `Finset (Fin 4)` basis of `Ext4R = Λ(ℝ⁴)`. -/
def ext4BasisFinset : Module.Basis (Finset (Fin 4)) ℝ Ext4R :=
  vBasis4.ExteriorAlgebra

theorem ext4Degree_finrank (k : ℕ) :
    Module.finrank ℝ (⋀[ℝ]^k V4R) = wignerExteriorDim k := by
  rw [exteriorPower.finrank_eq]
  simp [V4R, wignerExteriorDim]

theorem ext4Degree_values :
    Module.finrank ℝ (⋀[ℝ]^0 V4R) = 1 ∧
    Module.finrank ℝ (⋀[ℝ]^1 V4R) = 4 ∧
    Module.finrank ℝ (⋀[ℝ]^2 V4R) = 6 ∧
    Module.finrank ℝ (⋀[ℝ]^3 V4R) = 4 ∧
    Module.finrank ℝ (⋀[ℝ]^4 V4R) = 1 := by
  rw [ext4Degree_finrank, ext4Degree_finrank, ext4Degree_finrank,
    ext4Degree_finrank, ext4Degree_finrank]
  norm_num [wignerExteriorDim, Nat.choose]

theorem ext4_finrank : Module.finrank ℝ Ext4R = 16 := by
  rw [Module.finrank_eq_card_basis ext4BasisFinset]
  rw [Fintype.card_finset, Fintype.card_fin]
  norm_num

/-- Ordered basis blade in `Ext4R` for a subset `S ⊆ {0,1,2,3}`. -/
def blade (S : Finset (Fin 4)) : Ext4R :=
  ext4BasisFinset S

/-- Top volume form `e₀ ∧ e₁ ∧ e₂ ∧ e₃` in `Λ⁴(ℝ⁴)`. -/
def vol4 : Ext4R := eGen 0 * eGen 1 * eGen 2 * eGen 3

private theorem vBasis4_eq_eVec (i : Fin 4) : vBasis4 i = eVec i := by
  ext j
  simp [vBasis4, eVec, Pi.basisFun_apply]

private theorem blade_of_sort (S : Finset (Fin 4)) :
    blade S = ((S.sort (· ≤ ·)).map eGen).prod := by
  unfold blade ext4BasisFinset
  rw [ExteriorAlgebra.basis_apply_ofCard vBasis4 (rfl : S.card = S.card)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  have hfn :
      (List.ofFn fun i : Fin S.card =>
        ExteriorAlgebra.ι ℝ ((vBasis4 ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (rfl : S.card = S.card)))) i)) =
      List.map eGen (S.sort (· ≤ ·)) := by
    rw [← Finset.listMap_orderEmbOfFin_finRange S (rfl : S.card = S.card),
      ← List.ofFn_eq_map, ← List.ofFn_comp']
    congr 1
    funext i
    simp [vBasis4_eq_eVec, eGen]
    rfl
  rw [hfn]

private theorem blade_eq_orderedProd (S : Finset (Fin 4)) :
    blade S =
      (if (0 : Fin 4) ∈ S then eGen 0 else 1) *
      (if (1 : Fin 4) ∈ S then eGen 1 else 1) *
      (if (2 : Fin 4) ∈ S then eGen 2 else 1) *
      (if (3 : Fin 4) ∈ S then eGen 3 else 1) := by
  by_cases h0 : (0 : Fin 4) ∈ S <;>
  by_cases h1 : (1 : Fin 4) ∈ S <;>
  by_cases h2 : (2 : Fin 4) ∈ S <;>
  by_cases h3 : (3 : Fin 4) ∈ S
  all_goals
    have hS : S =
        (if (0 : Fin 4) ∈ S then ({0} : Finset (Fin 4)) else ∅) ∪
        ((if (1 : Fin 4) ∈ S then ({1} : Finset (Fin 4)) else ∅) ∪
        ((if (2 : Fin 4) ∈ S then ({2} : Finset (Fin 4)) else ∅) ∪
        (if (3 : Fin 4) ∈ S then ({3} : Finset (Fin 4)) else ∅))) := by
      ext x
      fin_cases x <;> simp [h0, h1, h2, h3]
    simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty,
      Finset.singleton_union] at hS
    subst hS
    simp only [h0, h1, h2, h3, ↓reduceIte, mul_one, one_mul]
    rw [blade_of_sort]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_singleton]
    simp [mul_assoc]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_singleton]
    simp [mul_assoc]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_singleton]
    simp [mul_assoc]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_singleton]
    simp [mul_assoc]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_singleton]
    simp
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_insert (· ≤ ·) (by decide) (by decide),
        Finset.sort_singleton]
    simp [mul_assoc]
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_singleton]
    simp
  · rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    simp
  · rw [Finset.sort_singleton]
    simp
  · rw [Finset.sort_singleton]
    simp
  · rw [Finset.sort_empty]
    simp

theorem blade_univ_eq_vol4 : blade Finset.univ = vol4 := by
  rw [blade_eq_orderedProd]
  simp [vol4]

theorem vol4_ne_zero : vol4 ≠ 0 := by
  rw [← blade_univ_eq_vol4]
  exact ext4BasisFinset.ne_zero Finset.univ

theorem smul_vol4_eq_zero_iff (c : ℝ) : c • vol4 = 0 ↔ c = 0 := by
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_right vol4_ne_zero
  · intro h
    rw [h, zero_smul]

theorem blade_empty : blade ∅ = 1 := by
  rw [blade_eq_orderedProd]
  simp

theorem blade_singleton (i : Fin 4) : blade {i} = eGen i := by
  rw [blade_eq_orderedProd]
  fin_cases i <;> simp

theorem blade_pair_01 : blade {0, 1} = eGen 0 * eGen 1 := by
  rw [blade_eq_orderedProd]; simp
theorem blade_pair_02 : blade {0, 2} = eGen 0 * eGen 2 := by
  rw [blade_eq_orderedProd]; simp
theorem blade_pair_03 : blade {0, 3} = eGen 0 * eGen 3 := by
  rw [blade_eq_orderedProd]; simp
theorem blade_pair_12 : blade {1, 2} = eGen 1 * eGen 2 := by
  rw [blade_eq_orderedProd]; simp
theorem blade_pair_13 : blade {1, 3} = eGen 1 * eGen 3 := by
  rw [blade_eq_orderedProd]; simp
theorem blade_pair_23 : blade {2, 3} = eGen 2 * eGen 3 := by
  rw [blade_eq_orderedProd]; simp

private theorem eGen_sq_zero (i : Fin 4) : eGen i * eGen i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private theorem eGen_anticomm (i j : Fin 4) : eGen i * eGen j = -(eGen j * eGen i) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (eVec i + eVec j)
  rw [map_add, add_mul, mul_add, mul_add] at h
  change eGen i * eGen i + eGen i * eGen j + (eGen j * eGen i + eGen j * eGen j) = 0 at h
  rw [eGen_sq_zero, eGen_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem eGen_1_0 : eGen 1 * eGen 0 = -(eGen 0 * eGen 1) := eGen_anticomm 1 0
private theorem eGen_2_0 : eGen 2 * eGen 0 = -(eGen 0 * eGen 2) := eGen_anticomm 2 0
private theorem eGen_2_1 : eGen 2 * eGen 1 = -(eGen 1 * eGen 2) := eGen_anticomm 2 1
private theorem eGen_3_0 : eGen 3 * eGen 0 = -(eGen 0 * eGen 3) := eGen_anticomm 3 0
private theorem eGen_3_1 : eGen 3 * eGen 1 = -(eGen 1 * eGen 3) := eGen_anticomm 3 1
private theorem eGen_3_2 : eGen 3 * eGen 2 = -(eGen 2 * eGen 3) := eGen_anticomm 3 2

/-! ### 2. Constructive Hodge Star `hodgeStar4 : Ext4R →ₗ[ℝ] Ext4R` -/

/-- Inversion count between `S` and `T` in `Fin 4`. -/
def hodgeInversions (S T : Finset (Fin 4)) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ T, if j < i then 1 else 0

/-- Orientation sign `(-1)^(inv(S, Sᶜ))` ensuring `blade S * hodgeStar4 (blade S) = vol4`. -/
def hodgeSign (S : Finset (Fin 4)) : ℝ :=
  (-1 : ℝ) ^ (hodgeInversions S (Finset.univ \ S))

theorem hodgeSign_empty : hodgeSign ∅ = 1 := by
  unfold hodgeSign hodgeInversions; norm_num
theorem hodgeSign_univ : hodgeSign Finset.univ = 1 := by
  unfold hodgeSign hodgeInversions; simp
theorem hodgeSign_pair_01 : hodgeSign {0, 1} = 1 := by
  unfold hodgeSign
  rw [show hodgeInversions {0, 1} (Finset.univ \ {0, 1}) = 0 by decide]
  norm_num
theorem hodgeSign_pair_02 : hodgeSign {0, 2} = -1 := by
  unfold hodgeSign
  rw [show hodgeInversions {0, 2} (Finset.univ \ {0, 2}) = 1 by decide]
  norm_num
theorem hodgeSign_pair_03 : hodgeSign {0, 3} = 1 := by
  unfold hodgeSign
  rw [show hodgeInversions {0, 3} (Finset.univ \ {0, 3}) = 2 by decide]
  norm_num
theorem hodgeSign_pair_12 : hodgeSign {1, 2} = 1 := by
  unfold hodgeSign
  rw [show hodgeInversions {1, 2} (Finset.univ \ {1, 2}) = 2 by decide]
  norm_num
theorem hodgeSign_pair_13 : hodgeSign {1, 3} = -1 := by
  unfold hodgeSign
  rw [show hodgeInversions {1, 3} (Finset.univ \ {1, 3}) = 3 by decide]
  norm_num
theorem hodgeSign_pair_23 : hodgeSign {2, 3} = 1 := by
  unfold hodgeSign
  rw [show hodgeInversions {2, 3} (Finset.univ \ {2, 3}) = 4 by decide]
  norm_num

/-- Constructive Hodge star operator on `Ext4R = Λ(ℝ⁴)`. -/
def hodgeStar4 : Ext4R →ₗ[ℝ] Ext4R :=
  ext4BasisFinset.constr ℝ (fun S => hodgeSign S • blade (Finset.univ \ S))

@[simp]
theorem hodgeStar4_blade (S : Finset (Fin 4)) :
    hodgeStar4 (blade S) = hodgeSign S • blade (Finset.univ \ S) := by
  unfold hodgeStar4 blade
  exact ext4BasisFinset.constr_basis ℝ _ S

theorem hodgeStar4_one : hodgeStar4 1 = vol4 := by
  rw [← blade_empty, hodgeStar4_blade, hodgeSign_empty, one_smul]
  have h : Finset.univ \ (∅ : Finset (Fin 4)) = Finset.univ := by simp
  rw [h, blade_univ_eq_vol4]

theorem hodgeStar4_vol4 : hodgeStar4 vol4 = 1 := by
  rw [← blade_univ_eq_vol4, hodgeStar4_blade, hodgeSign_univ, one_smul]
  have h : Finset.univ \ (Finset.univ : Finset (Fin 4)) = ∅ := by simp
  rw [h, blade_empty]

theorem hodgeStar4_pair_01 : hodgeStar4 (eGen 0 * eGen 1) = eGen 2 * eGen 3 := by
  rw [← blade_pair_01, hodgeStar4_blade, hodgeSign_pair_01, one_smul]
  have h : Finset.univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  rw [h, blade_pair_23]

theorem hodgeStar4_pair_02 : hodgeStar4 (eGen 0 * eGen 2) = -(eGen 1 * eGen 3) := by
  rw [← blade_pair_02, hodgeStar4_blade, hodgeSign_pair_02, neg_one_smul]
  have h : Finset.univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} := by decide
  rw [h, blade_pair_13]

theorem hodgeStar4_pair_03 : hodgeStar4 (eGen 0 * eGen 3) = eGen 1 * eGen 2 := by
  rw [← blade_pair_03, hodgeStar4_blade, hodgeSign_pair_03, one_smul]
  have h : Finset.univ \ ({0, 3} : Finset (Fin 4)) = {1, 2} := by decide
  rw [h, blade_pair_12]

theorem hodgeStar4_pair_12 : hodgeStar4 (eGen 1 * eGen 2) = eGen 0 * eGen 3 := by
  rw [← blade_pair_12, hodgeStar4_blade, hodgeSign_pair_12, one_smul]
  have h : Finset.univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} := by decide
  rw [h, blade_pair_03]

theorem hodgeStar4_pair_13 : hodgeStar4 (eGen 1 * eGen 3) = -(eGen 0 * eGen 2) := by
  rw [← blade_pair_13, hodgeStar4_blade, hodgeSign_pair_13, neg_one_smul]
  have h : Finset.univ \ ({1, 3} : Finset (Fin 4)) = {0, 2} := by decide
  rw [h, blade_pair_02]

theorem hodgeStar4_pair_23 : hodgeStar4 (eGen 2 * eGen 3) = eGen 0 * eGen 1 := by
  rw [← blade_pair_23, hodgeStar4_blade, hodgeSign_pair_23, one_smul]
  have h : Finset.univ \ ({2, 3} : Finset (Fin 4)) = {0, 1} := by decide
  rw [h, blade_pair_01]

/-- Grade reversal on cardinalities: `|(Fin 4) \ S| = 4 - |S|`. -/
theorem hodge_complement_card (S : Finset (Fin 4)) :
    (Finset.univ \ S).card = 4 - S.card := by
  rw [Finset.card_sdiff]
  simp

/-- `blade S` belongs to the exterior power grade `⋀[ℝ]^(S.card) V4R`. -/
theorem blade_mem_exteriorPower (S : Finset (Fin 4)) :
    blade S ∈ ⋀[ℝ]^(S.card) V4R := by
  unfold blade ext4BasisFinset
  rw [ExteriorAlgebra.basis_apply]
  exact (exteriorPower.ιMulti_family ℝ S.card vBasis4 (Set.powersetCard.prodEquiv.symm S).2).2

/-- Grade-reversal theorem: `hodgeStar4` maps every degree-`k` basis blade into `⋀[ℝ]^(4 - k) V4R`. -/
theorem hodgeStar4_blade_mem_complement_grade (S : Finset (Fin 4)) :
    hodgeStar4 (blade S) ∈ ⋀[ℝ]^(4 - S.card) V4R := by
  rw [hodgeStar4_blade]
  refine Submodule.smul_mem _ _ ?_
  rw [← hodge_complement_card S]
  exact blade_mem_exteriorPower (Finset.univ \ S)

private theorem hodgeInversions_compl_sum (S : Finset (Fin 4)) :
    hodgeInversions S (Finset.univ \ S) + hodgeInversions (Finset.univ \ S) S =
      S.card * (4 - S.card) := by
  unfold hodgeInversions
  rw [Finset.sum_comm (s := Finset.univ \ S) (t := S)]
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i ∈ S,
      (∑ j ∈ Finset.univ \ S, (if j < i then 1 else 0)) +
      (∑ j ∈ Finset.univ \ S, (if i < j then 1 else 0)) =
      4 - S.card := by
    intro i hi
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ Finset.univ \ S,
        (if j < i then (1 : ℕ) else 0) + (if i < j then 1 else 0) = 1 := by
      intro j hj
      have hij : i ≠ j := by
        intro heq
        rw [heq] at hi
        exact (Finset.mem_sdiff.mp hj).2 hi
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hgt, not_lt_of_gt hgt]
    rw [Finset.sum_congr rfl hpt]
    simp [hodge_complement_card S]
  rw [Finset.sum_congr rfl hrow]
  simp [Finset.sum_const, smul_eq_mul]

/-- Signed Hodge involution: `⋆² = (-1)^(k(4-k))` on any degree-`k` basis blade. -/
theorem hodgeStar4_hodgeStar4_blade (S : Finset (Fin 4)) :
    hodgeStar4 (hodgeStar4 (blade S)) =
      ((-1 : ℝ) ^ (S.card * (4 - S.card))) • blade S := by
  rw [hodgeStar4_blade, map_smul, hodgeStar4_blade, smul_smul]
  have hcompl : Finset.univ \ (Finset.univ \ S) = S := by
    ext x; simp
  rw [hcompl]
  congr 1
  unfold hodgeSign
  rw [hcompl, mul_comm, ← pow_add, add_comm, hodgeInversions_compl_sum S]

theorem hodgeStar4_hodgeStar4_even (S : Finset (Fin 4)) (heven : Even (S.card * (4 - S.card))) :
    hodgeStar4 (hodgeStar4 (blade S)) = blade S := by
  rw [hodgeStar4_hodgeStar4_blade, Even.neg_one_pow heven, one_smul]

theorem hodgeStar4_hodgeStar4_grade2 (S : Finset (Fin 4)) (hS : S.card = 2) :
    hodgeStar4 (hodgeStar4 (blade S)) = blade S := by
  apply hodgeStar4_hodgeStar4_even
  rw [hS]
  decide

theorem hodgeStar4_hodgeStar4_odd (S : Finset (Fin 4)) (hS : S.card = 1 ∨ S.card = 3) :
    hodgeStar4 (hodgeStar4 (blade S)) = -blade S := by
  rw [hodgeStar4_hodgeStar4_blade]
  rcases hS with h1 | h3
  · rw [h1]; norm_num
  · rw [h3]; norm_num

/-- Ordered `Fin 6` indexing of the bivector basis `(01, 02, 03, 12, 13, 23)`. -/
def pairIndex6 : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {1, 2}
  | 4 => {1, 3}
  | 5 => {2, 3}

/-- Matrix agreement on `Λ²(ℝ⁴)`: `hodgeStar4` restricted to the ordered `Fin 6` bivector basis
equals `HodgeStarSignatureFour.hodgeEuclidean (R := ℝ)`. -/
theorem hodgeStar4_on_grade2_eq_hodgeEuclidean (j : Fin 6) :
    hodgeStar4 (blade (pairIndex6 j)) =
      ∑ i : Fin 6, (hodgeEuclidean (R := ℝ) i j) • blade (pairIndex6 i) := by
  fin_cases j <;>
    simp [pairIndex6, hodgeEuclidean, sum_fin6, hodgeStar4_blade,
      hodgeSign_pair_01, hodgeSign_pair_02, hodgeSign_pair_03,
      hodgeSign_pair_12, hodgeSign_pair_13, hodgeSign_pair_23,
      show Finset.univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} by decide,
      show Finset.univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} by decide,
      show Finset.univ \ ({0, 3} : Finset (Fin 4)) = {1, 2} by decide,
      show Finset.univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} by decide,
      show Finset.univ \ ({1, 3} : Finset (Fin 4)) = {0, 2} by decide,
      show Finset.univ \ ({2, 3} : Finset (Fin 4)) = {0, 1} by decide]

private theorem pair_mul_pair_01_23 :
    (eGen 0 * eGen 1) * (eGen 2 * eGen 3) = vol4 := by
  simp [vol4, mul_assoc]

private theorem pair_mul_pair_23_01 :
    (eGen 2 * eGen 3) * (eGen 0 * eGen 1) = vol4 := by
  calc
    (eGen 2 * eGen 3) * (eGen 0 * eGen 1)
        = eGen 2 * (eGen 3 * eGen 0) * eGen 1 := by simp [mul_assoc]
    _ = -(eGen 2 * (eGen 0 * eGen 3) * eGen 1) := by rw [eGen_3_0]; simp [mul_assoc]
    _ = -((eGen 2 * eGen 0) * (eGen 3 * eGen 1)) := by simp [mul_assoc]
    _ = (eGen 0 * eGen 2) * (eGen 3 * eGen 1) := by rw [eGen_2_0, neg_mul, neg_neg]
    _ = -(eGen 0 * ((eGen 2 * eGen 1) * eGen 3)) := by rw [eGen_3_1]; simp [mul_assoc]
    _ = eGen 0 * (eGen 1 * (eGen 2 * eGen 3)) := by rw [eGen_2_1]; simp [mul_assoc]
    _ = vol4 := by simp [vol4, mul_assoc]

private theorem pair_mul_pair_02_13 :
    (eGen 0 * eGen 2) * (eGen 1 * eGen 3) = -vol4 := by
  calc
    (eGen 0 * eGen 2) * (eGen 1 * eGen 3)
        = eGen 0 * (eGen 2 * eGen 1) * eGen 3 := by simp [mul_assoc]
    _ = -(eGen 0 * (eGen 1 * eGen 2) * eGen 3) := by rw [eGen_2_1]; simp [mul_assoc]
    _ = -vol4 := by simp [vol4, mul_assoc]

private theorem pair_mul_pair_13_02 :
    (eGen 1 * eGen 3) * (eGen 0 * eGen 2) = -vol4 := by
  calc
    (eGen 1 * eGen 3) * (eGen 0 * eGen 2)
        = eGen 1 * (eGen 3 * eGen 0) * eGen 2 := by simp [mul_assoc]
    _ = -(eGen 1 * eGen 0 * (eGen 3 * eGen 2)) := by rw [eGen_3_0]; simp [mul_assoc]
    _ = (eGen 0 * eGen 1) * (eGen 3 * eGen 2) := by rw [eGen_1_0, neg_mul, neg_neg]
    _ = -vol4 := by rw [eGen_3_2, mul_neg]; simp [vol4, mul_assoc]

private theorem pair_mul_pair_03_12 :
    (eGen 0 * eGen 3) * (eGen 1 * eGen 2) = vol4 := by
  calc
    (eGen 0 * eGen 3) * (eGen 1 * eGen 2)
        = eGen 0 * ((eGen 3 * eGen 1) * eGen 2) := by simp [mul_assoc]
    _ = -(eGen 0 * (eGen 1 * (eGen 3 * eGen 2))) := by rw [eGen_3_1]; simp [mul_assoc]
    _ = eGen 0 * (eGen 1 * (eGen 2 * eGen 3)) := by rw [eGen_3_2]; simp
    _ = vol4 := by simp [vol4, mul_assoc]

private theorem pair_mul_pair_12_03 :
    (eGen 1 * eGen 2) * (eGen 0 * eGen 3) = vol4 := by
  calc
    (eGen 1 * eGen 2) * (eGen 0 * eGen 3)
        = eGen 1 * (eGen 2 * eGen 0) * eGen 3 := by simp [mul_assoc]
    _ = -(eGen 1 * eGen 0 * (eGen 2 * eGen 3)) := by rw [eGen_2_0]; simp [mul_assoc]
    _ = vol4 := by rw [eGen_1_0, neg_mul, neg_neg]; simp [vol4, mul_assoc]

private theorem triple_mul_0_123 : eGen 0 * (eGen 1 * eGen 2 * eGen 3) = vol4 := by
  simp [vol4, mul_assoc]

private theorem triple_mul_1_023 : eGen 1 * (eGen 0 * eGen 2 * eGen 3) = -vol4 := by
  calc
    eGen 1 * (eGen 0 * eGen 2 * eGen 3)
        = (eGen 1 * eGen 0) * (eGen 2 * eGen 3) := by simp [mul_assoc]
    _ = -vol4 := by rw [eGen_1_0, neg_mul]; simp [vol4, mul_assoc]

private theorem triple_mul_2_013 : eGen 2 * (eGen 0 * eGen 1 * eGen 3) = vol4 := by
  calc
    eGen 2 * (eGen 0 * eGen 1 * eGen 3)
        = (eGen 2 * eGen 0) * eGen 1 * eGen 3 := by simp [mul_assoc]
    _ = -(eGen 0 * (eGen 2 * eGen 1) * eGen 3) := by rw [eGen_2_0]; simp [mul_assoc]
    _ = vol4 := by rw [eGen_2_1]; simp [vol4, mul_assoc]

private theorem triple_mul_3_012 : eGen 3 * (eGen 0 * eGen 1 * eGen 2) = -vol4 := by
  calc
    eGen 3 * (eGen 0 * eGen 1 * eGen 2)
        = (eGen 3 * eGen 0) * eGen 1 * eGen 2 := by simp [mul_assoc]
    _ = -(eGen 0 * (eGen 3 * eGen 1) * eGen 2) := by rw [eGen_3_0]; simp [mul_assoc]
    _ = eGen 0 * (eGen 1 * (eGen 3 * eGen 2)) := by rw [eGen_3_1]; simp [mul_assoc]
    _ = -vol4 := by rw [eGen_3_2]; simp [vol4, mul_assoc]

private theorem triple_mul_012_3 : (eGen 0 * eGen 1 * eGen 2) * eGen 3 = vol4 := by
  simp [vol4]

private theorem triple_mul_013_2 : (eGen 0 * eGen 1 * eGen 3) * eGen 2 = -vol4 := by
  calc
    (eGen 0 * eGen 1 * eGen 3) * eGen 2
        = eGen 0 * eGen 1 * (eGen 3 * eGen 2) := by simp [mul_assoc]
    _ = -vol4 := by rw [eGen_3_2]; simp [vol4, mul_assoc]

private theorem triple_mul_023_1 : (eGen 0 * eGen 2 * eGen 3) * eGen 1 = vol4 := by
  calc
    (eGen 0 * eGen 2 * eGen 3) * eGen 1
        = eGen 0 * eGen 2 * (eGen 3 * eGen 1) := by simp [mul_assoc]
    _ = -(eGen 0 * (eGen 2 * eGen 1) * eGen 3) := by rw [eGen_3_1]; simp [mul_assoc]
    _ = vol4 := by rw [eGen_2_1]; simp [vol4, mul_assoc]

private theorem triple_mul_123_0 : (eGen 1 * eGen 2 * eGen 3) * eGen 0 = -vol4 := by
  calc
    (eGen 1 * eGen 2 * eGen 3) * eGen 0
        = eGen 1 * eGen 2 * (eGen 3 * eGen 0) := by simp [mul_assoc]
    _ = -(eGen 1 * (eGen 2 * eGen 0) * eGen 3) := by rw [eGen_3_0]; simp [mul_assoc]
    _ = (eGen 1 * eGen 0) * (eGen 2 * eGen 3) := by rw [eGen_2_0]; simp [mul_assoc]
    _ = -vol4 := by rw [eGen_1_0]; simp [vol4, mul_assoc]

private theorem blade_mul_compl_self (S : Finset (Fin 4)) :
    blade S * blade (Finset.univ \ S) = hodgeSign S • vol4 := by
  by_cases h0 : (0 : Fin 4) ∈ S <;>
  by_cases h1 : (1 : Fin 4) ∈ S <;>
  by_cases h2 : (2 : Fin 4) ∈ S <;>
  by_cases h3 : (3 : Fin 4) ∈ S
  all_goals
    have hS : S =
        (if (0 : Fin 4) ∈ S then ({0} : Finset (Fin 4)) else ∅) ∪
        ((if (1 : Fin 4) ∈ S then ({1} : Finset (Fin 4)) else ∅) ∪
        ((if (2 : Fin 4) ∈ S then ({2} : Finset (Fin 4)) else ∅) ∪
        (if (3 : Fin 4) ∈ S then ({3} : Finset (Fin 4)) else ∅))) := by
      ext x
      fin_cases x <;> simp [h0, h1, h2, h3]
    simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty,
      Finset.singleton_union] at hS
    subst hS
    rw [blade_eq_orderedProd, blade_eq_orderedProd]
    unfold hodgeSign
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, h0, h1, h2, h3,
      ↓reduceIte, not_true_eq_false, not_false_eq_true, mul_one, one_mul]
  · rw [show hodgeInversions {0, 1, 2, 3} (Finset.univ \ {0, 1, 2, 3}) = 0 by decide]
    simp [vol4, mul_assoc]
  · rw [show hodgeInversions {0, 1, 2} (Finset.univ \ {0, 1, 2}) = 0 by decide]
    simp [vol4, mul_assoc]
  · rw [show hodgeInversions {0, 1, 3} (Finset.univ \ {0, 1, 3}) = 1 by decide]
    rw [mul_assoc (eGen 0 * eGen 1) (eGen 3) (eGen 2), eGen_3_2]
    simp [vol4, mul_assoc]
  · rw [show hodgeInversions {0, 1} (Finset.univ \ {0, 1}) = 0 by decide]
    simp [pair_mul_pair_01_23]
  · rw [show hodgeInversions {0, 2, 3} (Finset.univ \ {0, 2, 3}) = 2 by decide]
    simp [triple_mul_023_1]
  · rw [show hodgeInversions {0, 2} (Finset.univ \ {0, 2}) = 1 by decide]
    simp [pair_mul_pair_02_13]
  · rw [show hodgeInversions {0, 3} (Finset.univ \ {0, 3}) = 2 by decide]
    simp [pair_mul_pair_03_12]
  · rw [show hodgeInversions {0} (Finset.univ \ {0}) = 0 by decide]
    rw [show eGen 0 * (eGen 1 * eGen 2 * eGen 3) = vol4 from triple_mul_0_123]
    norm_num
  · rw [show hodgeInversions {1, 2, 3} (Finset.univ \ {1, 2, 3}) = 3 by decide]
    rw [show (eGen 1 * eGen 2 * eGen 3) * eGen 0 = -vol4 from triple_mul_123_0]
    norm_num
  · rw [show hodgeInversions {1, 2} (Finset.univ \ {1, 2}) = 2 by decide]
    simp [pair_mul_pair_12_03]
  · rw [show hodgeInversions {1, 3} (Finset.univ \ {1, 3}) = 3 by decide]
    rw [pair_mul_pair_13_02]
    norm_num
  · rw [show hodgeInversions {1} (Finset.univ \ {1}) = 1 by decide]
    rw [show eGen 1 * (eGen 0 * eGen 2 * eGen 3) = -vol4 from triple_mul_1_023]
    norm_num
  · rw [show hodgeInversions {2, 3} (Finset.univ \ {2, 3}) = 4 by decide]
    rw [pair_mul_pair_23_01]
    norm_num
  · rw [show hodgeInversions {2} (Finset.univ \ {2}) = 2 by decide]
    rw [show eGen 2 * (eGen 0 * eGen 1 * eGen 3) = vol4 from triple_mul_2_013]
    norm_num
  · rw [show hodgeInversions {3} (Finset.univ \ {3}) = 3 by decide]
    rw [show eGen 3 * (eGen 0 * eGen 1 * eGen 2) = -vol4 from triple_mul_3_012]
    norm_num
  · rw [show hodgeInversions (∅ : Finset (Fin 4)) (Finset.univ \ ∅) = 0 by decide]
    simp [vol4, mul_assoc]

/-- Wedge-Hodge inner product on equal-grade basis blades: `blade S * ⋆(blade T) = δ_{S,T} vol₄`. -/
theorem blade_mul_hodgeStar4_blade {S T : Finset (Fin 4)} (hcard : S.card = T.card) :
    blade S * hodgeStar4 (blade T) = (if S = T then 1 else 0) • vol4 := by
  rw [hodgeStar4_blade, mul_smul_comm]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, one_smul]
    rw [blade_mul_compl_self, smul_smul]
    have hsq : hodgeSign S * hodgeSign S = 1 := by
      unfold hodgeSign
      rw [← pow_add, ← two_mul]
      norm_num
    rw [hsq, one_smul]
  · simp only [hST, ↓reduceIte, zero_smul, smul_eq_zero]
    right
    have hnot : ¬Disjoint S (Finset.univ \ T) := by
      intro hdisj
      have hsub : S ⊆ T := by
        intro x hx
        by_contra hxT
        exact Finset.disjoint_left.mp hdisj hx
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩)
      exact hST (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
    unfold blade ext4BasisFinset
    exact ExteriorAlgebra.basis_mul_of_not_disjoint vBasis4 ⟨S, rfl⟩ ⟨Finset.univ \ T, rfl⟩ hnot

/-! ### 3. Klein Quadric & Plücker Relation on `Λ²(ℝ⁴)` -/

/-- Embed a `Plucker6 ℝ` coordinate vector into `Λ²(ℝ⁴) ⊂ Ext4R`. -/
def bivectorOfPlucker6 (p : Plucker6 ℝ) : Ext4R :=
  p.p01 • (eGen 0 * eGen 1) +
  p.p02 • (eGen 0 * eGen 2) +
  p.p03 • (eGen 0 * eGen 3) +
  p.p12 • (eGen 1 * eGen 2) +
  p.p13 • (eGen 1 * eGen 3) +
  p.p23 • (eGen 2 * eGen 3)

private theorem v4r_expand (x : V4R) :
    x = x 0 • eVec 0 + x 1 • eVec 1 + x 2 • eVec 2 + x 3 • eVec 3 := by
  ext i
  fin_cases i <;> simp [eVec]

/-- Decomposable bivector `ι(x) ∧ ι(y)` equals `bivectorOfPlucker6 (pluckerLine x y)`. -/
theorem ι_mul_ι_eq_bivectorOfPlucker6 (x y : V4R) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      bivectorOfPlucker6 (Plucker6.pluckerLine ⟨x 0, x 1, x 2, x 3⟩ ⟨y 0, y 1, y 2, y 3⟩) := by
  have hx : ExteriorAlgebra.ι ℝ x =
      x 0 • eGen 0 + x 1 • eGen 1 + x 2 • eGen 2 + x 3 • eGen 3 := by
    conv_lhs => rw [v4r_expand x]
    simp [eGen, map_add, map_smul]
  have hy : ExteriorAlgebra.ι ℝ y =
      y 0 • eGen 0 + y 1 • eGen 1 + y 2 • eGen 2 + y 3 • eGen 3 := by
    conv_lhs => rw [v4r_expand y]
    simp [eGen, map_add, map_smul]
  rw [hx, hy]
  unfold bivectorOfPlucker6 Plucker6.pluckerLine
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    eGen_sq_zero, smul_zero, add_zero, zero_add,
    eGen_1_0, eGen_2_0, eGen_2_1, eGen_3_0, eGen_3_1, eGen_3_2, smul_neg]
  simp only [sub_smul]
  module

/-- Wedge-square Klein quadric theorem: `ω ∧ ω = (2 * kleinQ p) • vol₄` for any `ω ∈ Λ²(ℝ⁴)`. -/
theorem bivectorOfPlucker6_mul_self (p : Plucker6 ℝ) :
    bivectorOfPlucker6 p * bivectorOfPlucker6 p = (2 * Plucker6.kleinQ p) • vol4 := by
  have hzero (a b c d : Fin 4) (h : a = c ∨ a = d ∨ b = c ∨ b = d) :
      (eGen a * eGen b) * (eGen c * eGen d) = 0 := by
    rcases h with rfl | rfl | rfl | rfl
    · calc (eGen a * eGen b) * (eGen a * eGen d)
          = eGen a * (eGen b * eGen a) * eGen d := by simp [mul_assoc]
        _ = eGen a * (-(eGen a * eGen b)) * eGen d := by rw [eGen_anticomm b a]
        _ = -(eGen a * eGen a * eGen b * eGen d) := by simp [mul_assoc]
        _ = 0 := by rw [eGen_sq_zero, zero_mul, zero_mul, neg_zero]
    · calc (eGen a * eGen b) * (eGen c * eGen a)
          = -(eGen a * eGen b * (eGen a * eGen c)) := by
              rw [eGen_anticomm c a, mul_neg]
        _ = -(eGen a * (eGen b * eGen a) * eGen c) := by simp [mul_assoc]
        _ = -(eGen a * (-(eGen a * eGen b)) * eGen c) := by rw [eGen_anticomm b a]
        _ = (eGen a * eGen a) * eGen b * eGen c := by simp [mul_assoc]
        _ = 0 := by rw [eGen_sq_zero, zero_mul, zero_mul]
    · calc (eGen a * eGen b) * (eGen b * eGen d)
          = eGen a * (eGen b * eGen b) * eGen d := by simp [mul_assoc]
        _ = 0 := by rw [eGen_sq_zero, mul_zero, zero_mul]
    · calc (eGen a * eGen b) * (eGen c * eGen b)
          = -(eGen a * eGen b * (eGen b * eGen c)) := by
              rw [eGen_anticomm c b, mul_neg]
        _ = -(eGen a * (eGen b * eGen b) * eGen c) := by simp [mul_assoc]
        _ = 0 := by rw [eGen_sq_zero, mul_zero, zero_mul, neg_zero]
  unfold bivectorOfPlucker6 Plucker6.kleinQ
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h0101 : (eGen 0 * eGen 1) * (eGen 0 * eGen 1) = 0 := hzero 0 1 0 1 (by decide)
  have h0102 : (eGen 0 * eGen 1) * (eGen 0 * eGen 2) = 0 := hzero 0 1 0 2 (by decide)
  have h0103 : (eGen 0 * eGen 1) * (eGen 0 * eGen 3) = 0 := hzero 0 1 0 3 (by decide)
  have h0112 : (eGen 0 * eGen 1) * (eGen 1 * eGen 2) = 0 := hzero 0 1 1 2 (by decide)
  have h0113 : (eGen 0 * eGen 1) * (eGen 1 * eGen 3) = 0 := hzero 0 1 1 3 (by decide)
  have h0201 : (eGen 0 * eGen 2) * (eGen 0 * eGen 1) = 0 := hzero 0 2 0 1 (by decide)
  have h0202 : (eGen 0 * eGen 2) * (eGen 0 * eGen 2) = 0 := hzero 0 2 0 2 (by decide)
  have h0203 : (eGen 0 * eGen 2) * (eGen 0 * eGen 3) = 0 := hzero 0 2 0 3 (by decide)
  have h0212 : (eGen 0 * eGen 2) * (eGen 1 * eGen 2) = 0 := hzero 0 2 1 2 (by decide)
  have h0223 : (eGen 0 * eGen 2) * (eGen 2 * eGen 3) = 0 := hzero 0 2 2 3 (by decide)
  have h0301 : (eGen 0 * eGen 3) * (eGen 0 * eGen 1) = 0 := hzero 0 3 0 1 (by decide)
  have h0302 : (eGen 0 * eGen 3) * (eGen 0 * eGen 2) = 0 := hzero 0 3 0 2 (by decide)
  have h0303 : (eGen 0 * eGen 3) * (eGen 0 * eGen 3) = 0 := hzero 0 3 0 3 (by decide)
  have h0313 : (eGen 0 * eGen 3) * (eGen 1 * eGen 3) = 0 := hzero 0 3 1 3 (by decide)
  have h0323 : (eGen 0 * eGen 3) * (eGen 2 * eGen 3) = 0 := hzero 0 3 2 3 (by decide)
  have h1201 : (eGen 1 * eGen 2) * (eGen 0 * eGen 1) = 0 := hzero 1 2 0 1 (by decide)
  have h1202 : (eGen 1 * eGen 2) * (eGen 0 * eGen 2) = 0 := hzero 1 2 0 2 (by decide)
  have h1212 : (eGen 1 * eGen 2) * (eGen 1 * eGen 2) = 0 := hzero 1 2 1 2 (by decide)
  have h1213 : (eGen 1 * eGen 2) * (eGen 1 * eGen 3) = 0 := hzero 1 2 1 3 (by decide)
  have h1223 : (eGen 1 * eGen 2) * (eGen 2 * eGen 3) = 0 := hzero 1 2 2 3 (by decide)
  have h1301 : (eGen 1 * eGen 3) * (eGen 0 * eGen 1) = 0 := hzero 1 3 0 1 (by decide)
  have h1303 : (eGen 1 * eGen 3) * (eGen 0 * eGen 3) = 0 := hzero 1 3 0 3 (by decide)
  have h1312 : (eGen 1 * eGen 3) * (eGen 1 * eGen 2) = 0 := hzero 1 3 1 2 (by decide)
  have h1313 : (eGen 1 * eGen 3) * (eGen 1 * eGen 3) = 0 := hzero 1 3 1 3 (by decide)
  have h1323 : (eGen 1 * eGen 3) * (eGen 2 * eGen 3) = 0 := hzero 1 3 2 3 (by decide)
  have h2302 : (eGen 2 * eGen 3) * (eGen 0 * eGen 2) = 0 := hzero 2 3 0 2 (by decide)
  have h2303 : (eGen 2 * eGen 3) * (eGen 0 * eGen 3) = 0 := hzero 2 3 0 3 (by decide)
  have h2312 : (eGen 2 * eGen 3) * (eGen 1 * eGen 2) = 0 := hzero 2 3 1 2 (by decide)
  have h2313 : (eGen 2 * eGen 3) * (eGen 1 * eGen 3) = 0 := hzero 2 3 1 3 (by decide)
  have h2323 : (eGen 2 * eGen 3) * (eGen 2 * eGen 3) = 0 := hzero 2 3 2 3 (by decide)
  rw [h0101, h0102, h0103, h0112, h0113,
      h0201, h0202, h0203, h0212, h0223,
      h0301, h0302, h0303, h0313, h0323,
      h1201, h1202, h1212, h1213, h1223,
      h1301, h1303, h1312, h1313, h1323,
      h2302, h2303, h2312, h2313, h2323,
      pair_mul_pair_01_23, pair_mul_pair_23_01,
      pair_mul_pair_02_13, pair_mul_pair_13_02,
      pair_mul_pair_03_12, pair_mul_pair_12_03]
  simp only [smul_zero, smul_neg, zero_add, add_zero]
  module

theorem bivectorOfPlucker6_mul_self_eq_zero_iff (p : Plucker6 ℝ) :
    bivectorOfPlucker6 p * bivectorOfPlucker6 p = 0 ↔ Plucker6.kleinQ p = 0 := by
  rw [bivectorOfPlucker6_mul_self, smul_vol4_eq_zero_iff]
  constructor
  · intro h; linarith
  · intro h; rw [h, mul_zero]

theorem decomposable_bivector_sq_zero (x y : V4R) :
    (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) *
      (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) = 0 := by
  rw [ι_mul_ι_eq_bivectorOfPlucker6, bivectorOfPlucker6_mul_self_eq_zero_iff]
  exact Plucker6.kleinQ_pluckerLine _ _

/-! ### 4. `6 = 3_{T=1} ⊕ 3_{T=0}` Orthogonal Projector Split & `6_A` Pairing Bridge -/

/-- Self-dual projector `P_{T=1} = (1 + ⋆)/2` on `Λ²(ℝ⁴)`. -/
def P_T1 : Matrix (Fin 6) (Fin 6) ℝ := projSelfDual (R := ℝ)

/-- Anti-self-dual projector `P_{T=0} = (1 - ⋆)/2` on `Λ²(ℝ⁴)`. -/
def P_T0 : Matrix (Fin 6) (Fin 6) ℝ := projAntiSelfDual (R := ℝ)

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem mat6R_noncomm_witness :
    matrixCarrierForward (R := ℝ) * matrixCarrierBackward (R := ℝ) ≠
      matrixCarrierBackward (R := ℝ) * matrixCarrierForward (R := ℝ) :=
  matrixCarrier_noncommutative

theorem P_T1_symm : P_T1ᵀ = P_T1 := by
  unfold P_T1 projSelfDual
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeEuclidean]

theorem P_T0_symm : P_T0ᵀ = P_T0 := by
  unfold P_T0 projAntiSelfDual
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeEuclidean]

theorem P_T1_sq : P_T1 * P_T1 = P_T1 := projSelfDual_sq
theorem P_T0_sq : P_T0 * P_T0 = P_T0 := projAntiSelfDual_sq
theorem P_T1_mul_P_T0 : P_T1 * P_T0 = 0 := proj_self_dual_mul_proj_anti_self_dual
theorem P_T0_mul_P_T1 : P_T0 * P_T1 = 0 := proj_anti_self_dual_mul_proj_self_dual
theorem P_T1_add_P_T0 : P_T1 + P_T0 = 1 := projSelfDual_add_projAntiSelfDual

theorem P_T1_trace : Matrix.trace P_T1 = 3 := by
  unfold P_T1 projSelfDual Matrix.trace
  rw [sum_fin6]
  simp [Matrix.diag, hodgeEuclidean]
  norm_num

theorem P_T0_trace : Matrix.trace P_T0 = 3 := by
  unfold P_T0 projAntiSelfDual Matrix.trace
  rw [sum_fin6]
  simp [Matrix.diag, hodgeEuclidean]
  norm_num

theorem hodgeEuclidean_mul_P_T1 :
    (hodgeEuclidean : Matrix (Fin 6) (Fin 6) ℝ) * P_T1 = P_T1 := by
  unfold P_T1 projSelfDual
  rw [mul_smul_comm, mul_add, mul_one, hodgeEuclidean_sq, add_comm]

theorem hodgeEuclidean_mul_P_T0 :
    (hodgeEuclidean : Matrix (Fin 6) (Fin 6) ℝ) * P_T0 = -P_T0 := by
  unfold P_T0 projAntiSelfDual
  rw [mul_smul_comm, mul_sub, mul_one, hodgeEuclidean_sq, ← smul_neg, neg_sub]

/-- Coordinate map `Plucker6 ℝ → (Fin 6 → ℝ)` in order `(01, 02, 03, 12, 13, 23)`. -/
def plucker6ToVec6 (p : Plucker6 ℝ) : Fin 6 → ℝ :=
  ![p.p01, p.p02, p.p03, p.p12, p.p13, p.p23]

/-- Inverse coordinate map `(Fin 6 → ℝ) → Plucker6 ℝ`. -/
def vec6ToPlucker6 (v : Fin 6 → ℝ) : Plucker6 ℝ :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩

theorem vec6ToPlucker6_plucker6ToVec6 (p : Plucker6 ℝ) :
    vec6ToPlucker6 (plucker6ToVec6 p) = p := by
  cases p
  rfl

theorem plucker6ToVec6_vec6ToPlucker6 (v : Fin 6 → ℝ) :
    plucker6ToVec6 (vec6ToPlucker6 v) = v := by
  ext i
  fin_cases i <;> rfl

theorem bivectorOfPlucker6_eq_sum (p : Plucker6 ℝ) :
    bivectorOfPlucker6 p = ∑ i : Fin 6, plucker6ToVec6 p i • blade (pairIndex6 i) := by
  rw [sum_fin6]
  simp [bivectorOfPlucker6, plucker6ToVec6, pairIndex6,
    blade_pair_01, blade_pair_02, blade_pair_03,
    blade_pair_12, blade_pair_13, blade_pair_23]

/-- 3-component self-dual (`⋆ = +1`, `T = 1, S = 0`) projection coordinates. -/
def selfDual3 (p : Plucker6 ℝ) : Fin 3 → ℝ :=
  ![p.p01 + p.p23, p.p02 - p.p13, p.p03 + p.p12]

/-- 3-component anti-self-dual (`⋆ = -1`, `T = 0, S = 1`) projection coordinates. -/
def antiSelfDual3 (p : Plucker6 ℝ) : Fin 3 → ℝ :=
  ![p.p01 - p.p23, p.p02 + p.p13, p.p03 - p.p12]

/-- `3 + 3` norm-difference characterization of the Klein quadric:
`4 Q(p) = ‖selfDual3 p‖² - ‖antiSelfDual3 p‖²`. -/
theorem four_mul_kleinQ_eq_norm_diff (p : Plucker6 ℝ) :
    4 * Plucker6.kleinQ p =
      (∑ i : Fin 3, (selfDual3 p i) ^ 2) - (∑ i : Fin 3, (antiSelfDual3 p i) ^ 2) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [selfDual3, antiSelfDual3, Plucker6.kleinQ]
  ring

theorem kleinQ_eq_zero_iff_selfDual3_norm_eq_antiSelfDual3_norm (p : Plucker6 ℝ) :
    Plucker6.kleinQ p = 0 ↔
      (∑ i : Fin 3, (selfDual3 p i) ^ 2) = (∑ i : Fin 3, (antiSelfDual3 p i) ^ 2) := by
  rw [← mul_right_inj' (by norm_num : (4 : ℝ) ≠ 0), mul_zero,
    four_mul_kleinQ_eq_norm_diff, sub_eq_zero]

/-- Dimension-16 trace functional on `TwoNucleonSpinIsospin = (M₂(ℂ) ⊗ M₂(ℂ)) ⊗ (M₂(ℂ) ⊗ M₂(ℂ))`. -/
def twoNucleonTrace : TwoNucleonSpinIsospin →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun (A : ChiralTensorRecoupling.SpinPair) =>
        { toFun := fun (B : ChiralTensorRecoupling.SpinPair) =>
            (16 : ℂ) * pairTrace A * pairTrace B
          map_add' := fun B₁ B₂ => by simp [map_add, mul_add]
          map_smul' := fun c B => by simp [map_smul]; ring }
      map_add' := fun A₁ A₂ => by ext B; simp [map_add]; ring
      map_smul' := fun c A => by ext B; simp [map_smul]; ring }

@[simp]
theorem twoNucleonTrace_tmul (A B : ChiralTensorRecoupling.SpinPair) :
    twoNucleonTrace (A ⊗ₜ[ℂ] B) = (16 : ℂ) * pairTrace A * pairTrace B := by
  simp [twoNucleonTrace]

private theorem trace_pauliBasis_zero (i : Fin 3) : Matrix.trace (pauliBasis i) = 0 := by
  fin_cases i
  · change Matrix.trace WeakIsospinSU2.I₁ = 0
    rw [← pauli1_eq_I₁]
    simp [pauli1, Matrix.trace]
  · change Matrix.trace WeakIsospinSU2.I₂ = 0
    rw [← pauli2_eq_I₂]
    simp [pauli2, Matrix.trace]
  · change Matrix.trace WeakIsospinSU2.I₃ = 0
    rw [← pauli3_eq_I₃]
    simp [pauli3, Matrix.trace]

private theorem pairTrace_pauli_sum :
    pairTrace (∑ i : Fin 3, pauliBasis i ⊗ₜ[ℂ] pauliBasis i) = 0 := by
  rw [Fin.sum_univ_three, map_add, map_add]
  have htr (i : Fin 3) : pairTrace (pauliBasis i ⊗ₜ[ℂ] pauliBasis i) = 0 := by
    rw [pairTrace_tmul, trace_pauliBasis_zero i]
    ring
  rw [htr 0, htr 1, htr 2]
  ring

private theorem pairTrace_one :
    pairTrace (1 : ChiralTensorRecoupling.SpinPair) = 1 := by
  rw [Algebra.TensorProduct.one_def, pairTrace_tmul]
  have htr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [Matrix.trace]
  rw [htr]
  norm_num

theorem pairTrace_singletProjector : pairTrace singletProjector = (1 / 4 : ℂ) := by
  unfold singletProjector singletProjectorOf pauliTripleM2C
  dsimp only
  rw [map_smul, map_sub, ← Algebra.TensorProduct.one_def, pairTrace_one, pairTrace_pauli_sum]
  norm_num

theorem pairTrace_tripletProjector : pairTrace tripletProjector = (3 / 4 : ℂ) := by
  have h := congrArg pairTrace singlet_add_triplet
  rw [map_add, pairTrace_one, pairTrace_singletProjector] at h
  rw [eq_sub_iff_add_eq'.mpr h]
  norm_num

/-- Bridge: `6_A = (S=0, T=1) ⊕ (S=1, T=0)` splits into two orthogonal rank-3 idempotent
pairing channels (`3_{T=1} ⊕ 3_{T=0}`), matching `P_T1` and `P_T0` on `Λ²(ℝ⁴)`. -/
theorem wignerPairing6A_orthogonal_3_plus_3_split :
    pairingChannel01 * pairingChannel01 = pairingChannel01 ∧
    pairingChannel10 * pairingChannel10 = pairingChannel10 ∧
    pairingChannel01 * pairingChannel10 = 0 ∧
    pairingChannel10 * pairingChannel01 = 0 ∧
    wignerPairing6A = pairingChannel01 + pairingChannel10 ∧
    twoNucleonTrace pairingChannel01 = 3 ∧
    twoNucleonTrace pairingChannel10 = 3 ∧
    twoNucleonTrace wignerPairing6A = 6 ∧
    twoNucleonSU4Casimir * wignerPairing6A = (5 : ℂ) • wignerPairing6A := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, twoNucleonSU4Casimir_mul_wignerPairing6A⟩
  · unfold pairingChannel01 pairingChannel01Of
    rw [Algebra.TensorProduct.tmul_mul_tmul, singletProjectorOf_idem, tripletProjectorOf_idem]
  · unfold pairingChannel10 pairingChannel10Of
    rw [Algebra.TensorProduct.tmul_mul_tmul, tripletProjectorOf_idem, singletProjectorOf_idem]
  · unfold pairingChannel01 pairingChannel10 pairingChannel01Of pairingChannel10Of
    rw [Algebra.TensorProduct.tmul_mul_tmul, singletOf_mul_tripletOf, tripletOf_mul_singletOf,
      TensorProduct.zero_tmul]
  · unfold pairingChannel01 pairingChannel10 pairingChannel01Of pairingChannel10Of
    rw [Algebra.TensorProduct.tmul_mul_tmul, tripletOf_mul_singletOf, singletOf_mul_tripletOf,
      TensorProduct.zero_tmul]
  · unfold pairingChannel01 pairingChannel01Of
    change twoNucleonTrace (singletProjector ⊗ₜ[ℂ] tripletProjector) = 3
    rw [twoNucleonTrace_tmul, pairTrace_singletProjector, pairTrace_tripletProjector]
    norm_num
  · unfold pairingChannel10 pairingChannel10Of
    change twoNucleonTrace (tripletProjector ⊗ₜ[ℂ] singletProjector) = 3
    rw [twoNucleonTrace_tmul, pairTrace_tripletProjector, pairTrace_singletProjector]
    norm_num
  · change twoNucleonTrace (pairingChannel01 + pairingChannel10) = 6
    rw [map_add]
    have h01 : twoNucleonTrace pairingChannel01 = 3 := by
      unfold pairingChannel01 pairingChannel01Of
      change twoNucleonTrace (singletProjector ⊗ₜ[ℂ] tripletProjector) = 3
      rw [twoNucleonTrace_tmul, pairTrace_singletProjector, pairTrace_tripletProjector]
      norm_num
    have h10 : twoNucleonTrace pairingChannel10 = 3 := by
      unfold pairingChannel10 pairingChannel10Of
      change twoNucleonTrace (tripletProjector ⊗ₜ[ℂ] singletProjector) = 3
      rw [twoNucleonTrace_tmul, pairTrace_tripletProjector, pairTrace_singletProjector]
      norm_num
    rw [h01, h10]
    norm_num

/-! ### 5. Wigner `SU(4)` Casimir `C₂(P, P', P'')` & `(Z, N)` Quantum Numbers -/

/-- Wigner `SU(4)` quadratic Casimir formula `C₂(P, P', P'') = P(P+4) + P'(P'+2) + P''²`
in the repository's `σ/2` generator normalization. -/
def wignerCasimirFormula (P P' P'' : ℝ) : ℝ :=
  P * (P + 4) + P' * (P' + 2) + P'' ^ 2

theorem wignerCasimir_core_alpha :
    wignerCasimirFormula 0 0 0 = 0 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_fundamental_plus :
    wignerCasimirFormula (1 / 2) (1 / 2) (1 / 2) = 15 / 4 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_fundamental_minus :
    wignerCasimirFormula (1 / 2) (1 / 2) (-(1 / 2)) = 15 / 4 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_6A :
    wignerCasimirFormula 1 0 0 = 5 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_10S_plus :
    wignerCasimirFormula 1 1 1 = 9 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_10S_minus :
    wignerCasimirFormula 1 1 (-1) = 9 := by
  unfold wignerCasimirFormula; norm_num

theorem wignerCasimir_fundamental_matches_operator :
    wignerSU4Casimir =
      ((wignerCasimirFormula (1 / 2) (1 / 2) (1 / 2) : ℝ) : ℂ) •
        (1 : ChiralTensorRecoupling.SpinPair) := by
  rw [wigner_su4_casimir, wignerCasimir_fundamental_plus]
  norm_num

theorem wignerCasimir_6A_10S_matches_operator :
    twoNucleonSU4Casimir * wignerPairing6A =
      ((wignerCasimirFormula 1 0 0 : ℝ) : ℂ) • wignerPairing6A ∧
    twoNucleonSU4Casimir * wignerPairing10S =
      ((wignerCasimirFormula 1 1 1 : ℝ) : ℂ) • wignerPairing10S := by
  have h := general_wigner_pairing_splitting pauliTripleM2C
  rw [wignerCasimir_6A, wignerCasimir_10S_plus]
  norm_num
  exact h

/-- Third component of nuclear isospin `T_z = (Z - N) / 2` (with `p = +1/2, n = -1/2`). -/
def isospinTz (Z N : ℕ) : ℝ := ((Z : ℝ) - (N : ℝ)) / 2

/-- Lowest-weight Wigner supermultiplet Casimir `(P, P', P'') = (|T_z|, 0, 0)` for a `(Z, N)` nucleus. -/
def wignerSymmetryCasimir (Z N : ℕ) : ℝ :=
  wignerCasimirFormula |isospinTz Z N| 0 0

theorem wignerSymmetryCasimir_eq (Z N : ℕ) :
    wignerSymmetryCasimir Z N = |isospinTz Z N| * (|isospinTz Z N| + 4) := by
  unfold wignerSymmetryCasimir wignerCasimirFormula
  ring

theorem wignerSymmetryCasimir_self_conjugate (Z : ℕ) :
    wignerSymmetryCasimir Z Z = 0 := by
  simp [wignerSymmetryCasimir, isospinTz, wignerCasimirFormula]

theorem wignerSymmetryCasimir_charge_symmetric (Z N : ℕ) :
    wignerSymmetryCasimir Z N = wignerSymmetryCasimir N Z := by
  unfold wignerSymmetryCasimir isospinTz
  rw [show ((Z : ℝ) - (N : ℝ)) / 2 = -(((N : ℝ) - (Z : ℝ)) / 2) by ring, abs_neg]

theorem wignerSymmetryCasimir_pos_of_ne {Z N : ℕ} (hZN : Z ≠ N) :
    0 < wignerSymmetryCasimir Z N := by
  rw [wignerSymmetryCasimir_eq]
  have htz : 0 < |isospinTz Z N| := by
    unfold isospinTz
    rw [abs_pos]
    intro h0
    apply hZN
    have hsub : (Z : ℝ) = (N : ℝ) := by linarith
    exact_mod_cast hsub
  nlinarith

end InfoGeometry.Nuclear.WignerSU4ExteriorHodgeKlein
