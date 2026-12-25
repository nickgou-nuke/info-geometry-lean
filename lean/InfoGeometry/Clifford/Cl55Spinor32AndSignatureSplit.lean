/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Cl55SpinorChirality
import InfoGeometry.Clifford.SplitCliffordMatrixEquiv
import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
import InfoGeometry.Canonical.Drazin

/-!
# `Cl(5,5)` Associativity, 32D Exterior Spinors, Parabolic `G/P`, Drazin Split, and `(1,3) ⊕ (4,2)`

This module complements `Cl55SpinorChirality`, `SplitCliffordMatrixEquiv`,
`O55WittLeviAndCompactSubalgebras`, `CayleyDicksonKreinEmbeddings`, and `Drazin`:

1. **Associativity & Exact Dimension of `Cl(5,5)` and `Λ•(ℝ⁵)`:**
   - `cl55_assoc`, `cl55_finrank`: associativity on `Cl_split 5` and `Matrix (Fin 32) (Fin 32) ℝ`,
     with `Module.finrank ℝ (Cl_split 5) = 2 ^ 10 = 1024`.
   - `SpinorExterior5 := ExteriorAlgebra ℝ (Fin 5 → ℝ)` with `spinor_exterior5_finrank`
     (`2 ^ 5 = ∑ k ∈ Finset.range 6, Nat.choose 5 k = 32`) and `spinor_exterior5_chiral_split`
     (`16 + 16 = 32`).
   - `split_octonion_nonassoc_witness`: explicit non-associative triple in 8D `ZornVectorMatrix ℝ`
     and non-embedding into `Cl_split 5`.
2. **Parabolic Cartan `G/P`, Tractor Filtration, Infinity Twistor, & Drazin Radical:**
   - `wittParabolicSubalgebra` (`p = g₀ ⊕ g₊₁ ≤ so55Witt55Lie`, `finrank = 35`), abelian nilradical
     closure (`[g₊₁, g₊₁] = 0`), and stabilization of the 5D maximal isotropic subspace.
   - `P`-invariant tractor filtration `0 ⊂ F¹ ⊂ F⁰ ⊂ F⁻¹ = ℝ¹⁰` and Infinity Twistor radical
     `infinityTwistorRad` (`N_rad² = 0`, `im N_rad ⊆ ker N_rad`).
   - `IsIndexTwoNilpotent` and `drazin_core_nilpotent_split` for `A = blockDiag C N`.
3. **Signature Splitting `(5,5) = (1,3) ⊕ (4,2)` & Trap T16 Witnesses:**
   - `signature55_split_13_42` with orthogonal block commutation and closed non-commutativity
     witnesses across all matrix carriers (`Fin 4`, `Fin 6`, `Fin 10`, `Fin 32`, `Fin 5 ⊕ Fin 5`,
     polymorphic `Fin m`, and `Cl_split 5`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit

open Matrix
open InfoGeometry.Clifford.SpinorRep
open InfoGeometry.Clifford.SplitCliffordMatrixEquiv
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Section 1: Associativity & Exact Dimension of `Cl(5,5)` and `Λ•(ℝ⁵)` -/

/-- Exact algebra isomorphism `Cl_split 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. -/
def cl55EquivMat32 : Cl_split 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  splitSpinorAlgEquiv 5

/-- Both `Cl_split 5` and its `32 × 32` real matrix model are strictly associative. -/
theorem cl55_assoc :
    (∀ a b c : Cl_split 5, (a * b) * c = a * (b * c)) ∧
      (∀ A B C : Matrix (Fin 32) (Fin 32) ℝ, (A * B) * C = A * (B * C)) :=
  ⟨fun a b c => _root_.mul_assoc a b c, fun A B C => Matrix.mul_assoc A B C⟩

/-- Exact real vector-space dimension of `Cl(5,5)`: `2 ^ 10 = 1024`. -/
theorem cl55_finrank :
    Module.finrank ℝ (Cl_split 5) = 2 ^ 10 ∧
      Module.finrank ℝ (Cl_split 5) = 1024 := by
  have h : Module.finrank ℝ (Cl_split 5) = 4 ^ 5 := splitClNNAlg_finrank 5
  exact ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

/-- The 32-dimensional exterior spinor algebra `Λ•(ℝ⁵)`. -/
def SpinorExterior5 : Type := ExteriorAlgebra ℝ (Fin 5 → ℝ)

noncomputable instance : AddCommGroup SpinorExterior5 :=
  inferInstanceAs (AddCommGroup (ExteriorAlgebra ℝ (Fin 5 → ℝ)))

noncomputable instance : Module ℝ SpinorExterior5 :=
  inferInstanceAs (Module ℝ (ExteriorAlgebra ℝ (Fin 5 → ℝ)))

/-- Canonical `2⁵ = 32` basis of `SpinorExterior5` indexed by `Finset (Fin 5)`. -/
def spinorExterior5Basis : Module.Basis (Finset (Fin 5)) ℝ SpinorExterior5 :=
  (Pi.basisFun ℝ (Fin 5)).ExteriorAlgebra

/-- Exact dimension of `SpinorExterior5`: `2 ^ 5 = ∑ k ∈ range 6, choose 5 k = 32`. -/
theorem spinor_exterior5_finrank :
    Module.finrank ℝ SpinorExterior5 = 2 ^ 5 ∧
      (∑ k ∈ Finset.range 6, Nat.choose 5 k) = 32 ∧
      Module.finrank ℝ SpinorExterior5 = 32 := by
  have hdim : Module.finrank ℝ SpinorExterior5 = 32 := by
    rw [Module.finrank_eq_card_basis spinorExterior5Basis, Fintype.card_finset, Fintype.card_fin]
    norm_num
  have hsum : (∑ k ∈ Finset.range 6, Nat.choose 5 k) = 32 := by decide
  exact ⟨by rw [hdim]; norm_num, hsum, hdim⟩

/-- Even-degree exterior spinor subspace `Λ^{even}(ℝ⁵)`. -/
def spinorExterior5Even : Submodule ℝ SpinorExterior5 :=
  Submodule.span ℝ (Set.range fun s : {s : Finset (Fin 5) // Even s.card} =>
    spinorExterior5Basis s.1)

/-- Odd-degree exterior spinor subspace `Λ^{odd}(ℝ⁵)`. -/
def spinorExterior5Odd : Submodule ℝ SpinorExterior5 :=
  Submodule.span ℝ (Set.range fun s : {s : Finset (Fin 5) // Odd s.card} =>
    spinorExterior5Basis s.1)

private theorem spinor_exterior5_even_card :
    Fintype.card {s : Finset (Fin 5) // Even s.card} = 16 := by decide

private theorem spinor_exterior5_odd_card :
    Fintype.card {s : Finset (Fin 5) // Odd s.card} = 16 := by decide

/-- Chiral `16 ⊕ 16 = 32` splitting of `SpinorExterior5` into even and odd exterior blades. -/
theorem spinor_exterior5_chiral_split :
    IsCompl spinorExterior5Even spinorExterior5Odd ∧
      Module.finrank ℝ spinorExterior5Even = 16 ∧
      Module.finrank ℝ spinorExterior5Odd = 16 ∧
      Module.finrank ℝ spinorExterior5Even + Module.finrank ℝ spinorExterior5Odd = 32 := by
  have hliEven :
      LinearIndependent ℝ (fun s : {s : Finset (Fin 5) // Even s.card} =>
        spinorExterior5Basis s.1) :=
    spinorExterior5Basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hliOdd :
      LinearIndependent ℝ (fun s : {s : Finset (Fin 5) // Odd s.card} =>
        spinorExterior5Basis s.1) :=
    spinorExterior5Basis.linearIndependent.comp Subtype.val Subtype.val_injective
  let bEven : Module.Basis {s : Finset (Fin 5) // Even s.card} ℝ spinorExterior5Even :=
    Module.Basis.span hliEven
  let bOdd : Module.Basis {s : Finset (Fin 5) // Odd s.card} ℝ spinorExterior5Odd :=
    Module.Basis.span hliOdd
  have hdimEven : Module.finrank ℝ spinorExterior5Even = 16 := by
    rw [Module.finrank_eq_card_basis bEven, spinor_exterior5_even_card]
  have hdimOdd : Module.finrank ℝ spinorExterior5Odd = 16 := by
    rw [Module.finrank_eq_card_basis bOdd, spinor_exterior5_odd_card]
  have hdisj : Disjoint spinorExterior5Even spinorExterior5Odd := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨hxE, hxO⟩
      have hcoordE : ∀ s : Finset (Fin 5), Odd s.card → spinorExterior5Basis.repr x s = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxE
        · rintro _ ⟨s, rfl⟩ t ht
          rw [spinorExterior5Basis.repr_self, Finsupp.single_apply]
          split_ifs with hst
          · exfalso
            subst hst
            exact (Nat.not_odd_iff_even.mpr s.2) ht
          · rfl
        · intro t _; simp
        · intro u v _ _ hu hv t ht
          simp [map_add, hu t ht, hv t ht]
        · intro r u _ hu t ht
          simp [map_smul, hu t ht]
      have hcoordO : ∀ s : Finset (Fin 5), Even s.card → spinorExterior5Basis.repr x s = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxO
        · rintro _ ⟨s, rfl⟩ t ht
          rw [spinorExterior5Basis.repr_self, Finsupp.single_apply]
          split_ifs with hst
          · exfalso
            subst hst
            exact (Nat.not_odd_iff_even.mpr ht) s.2
          · rfl
        · intro t _; simp
        · intro u v _ _ hu hv t ht
          simp [map_add, hu t ht, hv t ht]
        · intro r u _ hu t ht
          simp [map_smul, hu t ht]
      apply spinorExterior5Basis.repr.injective
      ext s
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      rcases Nat.even_or_odd s.card with hs | hs
      · exact hcoordO s hs
      · exact hcoordE s hs
    · rintro rfl
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  have hcodisj : Codisjoint spinorExterior5Even spinorExterior5Odd := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : x ∈ Submodule.span ℝ (Set.range spinorExterior5Basis) := by
      rw [spinorExterior5Basis.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨s, rfl⟩
      rcases Nat.even_or_odd s.card with hs | hs
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
    · exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      exact Submodule.smul_mem _ r hu
  exact ⟨⟨hdisj, hcodisj⟩, hdimEven, hdimOdd, by rw [hdimEven, hdimOdd]⟩

/-- Explicit non-associative triple in the 8D split-octonions `ZornVectorMatrix ℝ`,
separating 8D non-associative split-octonions from associative 1024D `Cl(5,5)`. -/
theorem split_octonion_nonassoc_witness :
    (∃ x y z : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z ≠
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z)) ∧
    Module.finrank ℝ (ZornVectorMatrix ℝ) = 8 ∧
    (∀ f : ZornVectorMatrix ℝ → Cl_split 5,
      (∀ x y : ZornVectorMatrix ℝ, f (ZornVectorMatrix.mul x y) = f x * f y) →
      ¬ Function.Injective f) := by
  have hdim8 : Module.finrank ℝ (ZornVectorMatrix ℝ) = 8 := by
    let e : ZornVectorMatrix ℝ ≃ₗ[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) :=
      { toFun := ZornVectorMatrix.coordEquiv
        invFun := ZornVectorMatrix.coordEquiv.symm
        left_inv := ZornVectorMatrix.coordEquiv.left_inv
        right_inv := ZornVectorMatrix.coordEquiv.right_inv
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
  refine ⟨zornVectorMatrix_nonassociative_witness, hdim8, ?_⟩
  intro f hmul hinj
  let _ : Mul (ZornVectorMatrix ℝ) := ⟨ZornVectorMatrix.mul⟩
  exact no_faithful_mul_rep_to_associative_of_nonassoc (A := Cl_split 5)
    zornVectorMatrix_nonassociative_witness ⟨f, hmul, hinj⟩

/-! ## Section 2: Parabolic Cartan `G/P`, Tractor Filtration, & Infinity Twistor -/

/-- The 5D maximal isotropic subspace `W_iso = span{e_inl_i}` of `(Fin 5 ⊕ Fin 5 → ℝ)`
with respect to the Witt metric `etaW5`. -/
def wittIsotropicSubspace : Submodule ℝ (Fin 5 ⊕ Fin 5 → ℝ) where
  carrier := {v | ∀ i : Fin 5, v (Sum.inr i) = 0}
  zero_mem' _ := rfl
  add_mem' ha hb i := by simp [ha i, hb i]
  smul_mem' c _ ha i := by simp [ha i]

/-- Linear equivalence `wittIsotropicSubspace ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def wittIsotropicEquivFin5 : wittIsotropicSubspace ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v i := v.1 (Sum.inl i)
  invFun u := ⟨Sum.elim u 0, fun _ => rfl⟩
  left_inv v := by
    apply Subtype.ext
    ext s
    rcases s with i | i
    · rfl
    · exact (v.2 i).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem witt_isotropic_finrank : Module.finrank ℝ wittIsotropicSubspace = 5 := by
  rw [LinearEquiv.finrank_eq wittIsotropicEquivFin5, Module.finrank_pi, Fintype.card_fin]

theorem witt_isotropic_pairing_zero {u v : Fin 5 ⊕ Fin 5 → ℝ}
    (hu : u ∈ wittIsotropicSubspace) (hv : v ∈ wittIsotropicSubspace) :
    dotProduct u (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ v) = 0 := by
  simp only [dotProduct, Matrix.mulVec, InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hu' : ∀ i : Fin 5, u (Sum.inr i) = 0 := hu
  have hv' : ∀ i : Fin 5, v (Sum.inr i) = 0 := hv
  simp [hu', hv']

/-- The maximal parabolic Lie subalgebra `p = g₀ ⊕ g₊₁ ≤ so55Witt55Lie` (`finrank = 35`). -/
def wittParabolicSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | ∀ i j : Fin 5, X.1 (Sum.inr i) (Sum.inl j) = 0}
  zero_mem' _ _ := rfl
  add_mem' hX hY i j := by simp [hX i j, hY i j]
  smul_mem' c _ hX i j := by simp [hX i j]
  lie_mem' {X Y} hX hY i j := by
    have hX' : ∀ a b : Fin 5, X.1 (Sum.inr a) (Sum.inl b) = 0 := hX
    have hY' : ∀ a b : Fin 5, Y.1 (Sum.inr a) (Sum.inl b) = 0 := hY
    change (X.1 * Y.1 - Y.1 * X.1) (Sum.inr i) (Sum.inl j) = 0
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, hX', hY']

theorem witt_grade0_le_parabolic : wittGrade0Subalgebra ≤ wittParabolicSubalgebra :=
  fun _ hX => hX.2

theorem witt_grade_plus_le_parabolic : wittGradePlusSubalgebra ≤ wittParabolicSubalgebra :=
  fun _ hX => hX.2.2

/-- Direct-sum linear equivalence `wittParabolicSubalgebra ≃ₗ[ℝ] (g₀ × g₊₁)`. -/
def wittParabolicEquiv :
    wittParabolicSubalgebra ≃ₗ[ℝ] (wittGrade0Subalgebra × wittGradePlusSubalgebra) where
  toFun X :=
    (⟨⟨wittGrade0Mat (fun i j => X.1.1 (Sum.inl i) (Sum.inl j)), wittGrade0Mat_mem _⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩,
     ⟨⟨Matrix.fromBlocks 0 (fun i j => X.1.1 (Sum.inl i) (Sum.inr j)) 0 0,
        (mem_so55Witt55Lie_fromBlocks 0 _ 0 0).mpr ⟨by simp, by
          ext i j
          have hB := (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.1 i j
          exact eq_neg_of_add_eq_zero_left hB, by simp⟩⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩)
  invFun p :=
    ⟨p.1.1 + p.2.1, fun i j => by
      change (p.1.1.1 + p.2.1.1) (Sum.inr i) (Sum.inl j) = 0
      simp [p.1.2.2 i j, p.2.2.2.2 i j]⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext; ext s t
    have hdiag := (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.2
    rcases s with i | i <;> rcases t with j | j
    · simp [wittGrade0Mat, Matrix.fromBlocks]
    · simp [wittGrade0Mat, Matrix.fromBlocks]
    · simp [wittGrade0Mat, Matrix.fromBlocks, (X.2 i j).symm]
    · change -(X.1.1 (Sum.inl j) (Sum.inl i)) + 0 = X.1.1 (Sum.inr i) (Sum.inr j)
      rw [add_zero]
      exact (eq_neg_of_add_eq_zero_right (hdiag i j)).symm
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;> apply Subtype.ext <;> ext s t <;>
      rcases s with i | i <;> rcases t with j | j <;>
      simp [wittGrade0Mat, Matrix.fromBlocks, p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
    have hdiag := (mem_so55Witt55Lie_iff p.1.1.1).mp p.1.1.2 |>.2.2 i j
    exact (eq_neg_of_add_eq_zero_right hdiag).symm
  map_add' _ _ := by
    refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;> apply Subtype.ext <;> ext s t <;>
      rcases s with i | i <;> rcases t with j | j <;>
      simp [wittGrade0Mat, Matrix.fromBlocks, Matrix.transpose]
    ring
  map_smul' _ _ := by
    refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;> apply Subtype.ext <;> ext s t <;>
      rcases s with i | i <;> rcases t with j | j <;>
      simp [wittGrade0Mat, Matrix.fromBlocks, Matrix.transpose]

/-- Exact real dimension of the maximal parabolic subalgebra `p = g₀ ⊕ g₊₁`: `35 = 25 + 10`. -/
theorem parabolic_subalgebra_finrank :
    Module.finrank ℝ wittParabolicSubalgebra = 35 ∧
      Module.finrank ℝ wittGrade0Subalgebra + Module.finrank ℝ wittGradePlusSubalgebra = 35 := by
  have h35 : Module.finrank ℝ wittParabolicSubalgebra = 35 := by
    rw [LinearEquiv.finrank_eq wittParabolicEquiv, Module.finrank_prod,
      finrank_wittGrade0Subalgebra, finrank_wittGradePlusSubalgebra]
  exact ⟨h35, by rw [finrank_wittGrade0Subalgebra, finrank_wittGradePlusSubalgebra]⟩

/-- Abelian nilradical closure: `[g₊₁, g₊₁] = 0`, `[g₀, g₊₁] ≤ g₊₁`, and `[p, g₊₁] ≤ g₊₁`. -/
theorem parabolic_nilradical_abelian_closure :
    (∀ X Y : so55Witt55Lie,
      X ∈ wittGradePlusSubalgebra → Y ∈ wittGradePlusSubalgebra → ⁅X, Y⁆ = 0) ∧
    (∀ X Y : so55Witt55Lie,
      X ∈ wittGrade0Subalgebra → Y ∈ wittGradePlusSubalgebra →
      ⁅X, Y⁆ ∈ wittGradePlusSubalgebra) ∧
    (∀ X Y : so55Witt55Lie,
      X ∈ wittParabolicSubalgebra → Y ∈ wittGradePlusSubalgebra →
      ⁅X, Y⁆ ∈ wittGradePlusSubalgebra) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY
    apply Subtype.ext; ext s t
    change (X.1 * Y.1 - Y.1 * X.1) s t = 0
    rcases s with i | i <;> rcases t with j | j <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]
  · intro X Y hX hY
    exact witt_bracket_grade0_plus hX hY
  · intro X Y hX hY
    have hX' : ∀ a b : Fin 5, X.1 (Sum.inr a) (Sum.inl b) = 0 := hX
    refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
      change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX', hY.1, hY.2.1, hY.2.2]

/-- Infinitesimal `G/P` stabilizer characterization: `X ∈ so55Witt55Lie` lies in
`wittParabolicSubalgebra` iff `X` stabilizes the 5D maximal isotropic subspace `wittIsotropicSubspace`. -/
theorem parabolic_stabilizes_isotropic (X : so55Witt55Lie) :
    X ∈ wittParabolicSubalgebra ↔
      ∀ v : Fin 5 ⊕ Fin 5 → ℝ, v ∈ wittIsotropicSubspace →
        X.1 *ᵥ v ∈ wittIsotropicSubspace := by
  constructor
  · intro hX v hv i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ j : Fin 5, X.1 (Sum.inr i) (Sum.inl j) * v (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hX i j, zero_mul]
    have h2 : (∑ j : Fin 5, X.1 (Sum.inr i) (Sum.inr j) * v (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hv j, mul_zero]
    rw [h1, h2, add_zero]
  · intro hstab i j
    have hv : (Pi.single (Sum.inl j) (1 : ℝ) : Fin 5 ⊕ Fin 5 → ℝ) ∈ wittIsotropicSubspace := by
      intro k
      simp
    have hres := hstab _ hv i
    simpa [Matrix.mulVec_single] using hres

/-- One-dimensional isotropic ray `F¹ = span{e_inl_0}` for the tractor filtration. -/
def tractorF1 : Submodule ℝ (Fin 5 ⊕ Fin 5 → ℝ) :=
  Submodule.span ℝ {Pi.single (Sum.inl 0) (1 : ℝ)}

/-- Coisotropic hyperplane `F⁰ = (F¹)^⊥` for the tractor filtration (`dim = 9`). -/
def tractorF0 : Submodule ℝ (Fin 5 ⊕ Fin 5 → ℝ) where
  carrier := {v | v (Sum.inr 0) = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a (Sum.inr 0) = 0 at ha
    change b (Sum.inr 0) = 0 at hb
    change (a + b) (Sum.inr 0) = 0
    simp [ha, hb]
  smul_mem' c {a} ha := by
    change a (Sum.inr 0) = 0 at ha
    change (c • a) (Sum.inr 0) = 0
    simp [ha]

/-- Maximal parabolic subalgebra stabilizing the isotropic line `tractorF1`. -/
def tractorParabolicSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | ∀ v ∈ tractorF1, X.1 *ᵥ v ∈ tractorF1}
  zero_mem' v _ := by simp
  add_mem' {X Y} hX hY v hv := by
    change (X.1 + Y.1) *ᵥ v ∈ tractorF1
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ (hX v hv) (hY v hv)
  smul_mem' c {X} hX v hv := by
    change (c • X.1) *ᵥ v ∈ tractorF1
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (hX v hv)
  lie_mem' {X Y} hX hY v hv := by
    change (X.1 * Y.1 - Y.1 * X.1) *ᵥ v ∈ tractorF1
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.sub_mem _ (hX _ (hY v hv)) (hY _ (hX v hv))

/-- `P`-invariant tractor filtration `0 ⊂ F¹ ⊂ F⁰ ⊂ F⁻¹ = ℝ¹⁰` with exact strict inclusions
and preservation by `tractorParabolicSubalgebra`. -/
theorem tractor_filtration_preserved :
    (⊥ < tractorF1) ∧
    (tractorF1 < tractorF0) ∧
    (tractorF0 < (⊤ : Submodule ℝ (Fin 5 ⊕ Fin 5 → ℝ))) ∧
    (Module.finrank ℝ tractorF1 = 1) ∧
    (Module.finrank ℝ tractorF0 = 9) ∧
    (Module.finrank ℝ (Fin 5 ⊕ Fin 5 → ℝ) = 10) ∧
    (∀ X : so55Witt55Lie, X ∈ tractorParabolicSubalgebra →
      (∀ v ∈ tractorF1, X.1 *ᵥ v ∈ tractorF1) ∧
      (∀ v ∈ tractorF0, X.1 *ᵥ v ∈ tractorF0) ∧
      (∀ v : Fin 5 ⊕ Fin 5 → ℝ, X.1 *ᵥ v ∈ (⊤ : Submodule ℝ (Fin 5 ⊕ Fin 5 → ℝ)))) := by
  let e0 : Fin 5 ⊕ Fin 5 → ℝ := Pi.single (Sum.inl 0) (1 : ℝ)
  let f0 : Fin 5 ⊕ Fin 5 → ℝ := Pi.single (Sum.inr 0) (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl 0)
    simp [e0] at h0
  have he0_F1 : e0 ∈ tractorF1 := Submodule.subset_span (Set.mem_singleton e0)
  have hF1_le_F0 : tractorF1 ≤ tractorF0 := by
    rw [tractorF1, Submodule.span_singleton_le_iff_mem]
    change e0 (Sum.inr 0) = 0
    simp [e0]
  have hf0_not_F0 : f0 ∉ tractorF0 := by
    intro h
    change f0 (Sum.inr 0) = 0 at h
    simp [f0] at h
  have he1_in_F0 : (Pi.single (Sum.inl 1) (1 : ℝ) : Fin 5 ⊕ Fin 5 → ℝ) ∈ tractorF0 := by
    change (Pi.single (Sum.inl 1) (1 : ℝ) : Fin 5 ⊕ Fin 5 → ℝ) (Sum.inr 0) = 0
    simp
  have he1_not_F1 : (Pi.single (Sum.inl 1) (1 : ℝ) : Fin 5 ⊕ Fin 5 → ℝ) ∉ tractorF1 := by
    rintro h
    rw [tractorF1, Submodule.mem_span_singleton] at h
    rcases h with ⟨c, hc⟩
    have h1 := congrFun hc (Sum.inl 1)
    simp at h1
  have hdim1 : Module.finrank ℝ tractorF1 = 1 :=
    finrank_span_singleton he0_ne
  have hdim10 : Module.finrank ℝ (Fin 5 ⊕ Fin 5 → ℝ) = 10 := by
    rw [Module.finrank_pi_fintype]
    simp
  have hdim9 : Module.finrank ℝ tractorF0 = 9 := by
    let proj : (Fin 5 ⊕ Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v (Sum.inr 0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker proj = tractorF0 := rfl
    have hsurj : LinearMap.range proj = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      exact ⟨r • f0, by simp [proj, f0]⟩
    have hnd := LinearMap.finrank_range_add_finrank_ker proj
    rw [hker, hsurj, finrank_top, Module.finrank_self, hdim10] at hnd
    omega
  refine ⟨bot_lt_iff_ne_bot.mpr (fun h => by
      have hm := h ▸ he0_F1
      exact he0_ne hm),
    lt_of_le_of_ne hF1_le_F0 (fun h => he1_not_F1 (h ▸ he1_in_F0)),
    lt_of_le_of_ne le_top (fun h => hf0_not_F0 (h ▸ trivial)),
    hdim1, hdim9, hdim10, ?_⟩
  intro X hX
  refine ⟨hX, ?_, fun _ => trivial⟩
  intro v hv
  have hv_pair : dotProduct e0 (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ v) = 0 := by
    have h1 : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ v =
        fun s => match s with | Sum.inl i => v (Sum.inr i) | Sum.inr i => v (Sum.inl i) := by
      ext s
      rcases s with i | i <;>
        simp [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    rw [h1]
    simp [dotProduct, e0, Pi.single_apply]
    exact hv
  have hXe0 : X.1 *ᵥ e0 ∈ tractorF1 := hX e0 he0_F1
  rw [tractorF1, Submodule.mem_span_singleton] at hXe0
  rcases hXe0 with ⟨c, hc⟩
  have hskew : X.1ᵀ * InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 +
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 * X.1 = 0 :=
    (mem_skewAdjoint_iff_add_eq_zero _ _).mp X.2
  have hbil : dotProduct (X.1 *ᵥ e0) (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ v) +
      dotProduct e0 (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ (X.1 *ᵥ v)) = 0 := by
    have ht : dotProduct (X.1 *ᵥ e0) (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ v) =
        dotProduct e0 ((X.1ᵀ * InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5) *ᵥ v) := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hm : dotProduct e0 (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ (X.1 *ᵥ v)) =
        dotProduct e0 ((InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 * X.1) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec]
    rw [ht, hm, ← dotProduct_add, ← Matrix.add_mulVec, hskew, Matrix.zero_mulVec, dotProduct_zero]
  rw [← hc, smul_dotProduct, hv_pair, smul_zero, zero_add] at hbil
  change (X.1 *ᵥ v) (Sum.inr 0) = 0
  have h2 : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *ᵥ (X.1 *ᵥ v) =
      fun s => match s with
        | Sum.inl i => (X.1 *ᵥ v) (Sum.inr i)
        | Sum.inr i => (X.1 *ᵥ v) (Sum.inl i) := by
    ext s
    rcases s with i | i <;>
      simp [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
  rw [h2] at hbil
  simpa [dotProduct, e0, Pi.single_apply, Fintype.sum_sum_type] using hbil

/-- Explicit Infinity Twistor radical `N_rad` inside the abelian nilradical `g₊₁ ∩ p_tractor`
(`N_rad = fromBlocks 0 (E₀₁ - E₁₀) 0 0` in Witt coordinates). -/
def infinityTwistorRad : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10 :=
  Matrix.fromBlocks 0 (Matrix.single 0 1 1 - Matrix.single 1 0 1) 0 0

theorem infinity_twistor_mem_parabolic :
    ∃ X : so55Witt55Lie,
      X.1 = infinityTwistorRad ∧
      X ∈ wittGradePlusSubalgebra ∧
      X ∈ tractorParabolicSubalgebra := by
  have hmem : infinityTwistorRad ∈ so55Witt55Lie := by
    rw [infinityTwistorRad, mem_so55Witt55Lie_fromBlocks]
    refine ⟨by simp, ?_, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨⟨infinityTwistorRad, hmem⟩, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro v hv
  rw [tractorF1, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  have hz : infinityTwistorRad *ᵥ (Pi.single (Sum.inl 0) (1 : ℝ)) = 0 := by
    ext s
    rcases s with i | i <;>
      simp [infinityTwistorRad, Matrix.mulVec, dotProduct,
        Matrix.fromBlocks, Pi.single_apply]
  rw [Matrix.mulVec_smul, hz, smul_zero]
  exact Submodule.zero_mem _

/-- Nilpotency `N_rad² = 0` and non-vanishing of the Infinity Twistor radical `infinityTwistorRad`. -/
theorem infinity_twistor_sq_zero :
    infinityTwistorRad ≠ 0 ∧ infinityTwistorRad * infinityTwistorRad = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 1)
    simp [infinityTwistorRad, Matrix.fromBlocks] at h01
  · rw [infinityTwistorRad, Matrix.fromBlocks_multiply]
    simp

/-- Infinity Twistor scale selection: `im N_rad ⊆ ker N_rad` and `im N_rad ⊆ W_iso ∩ F⁰`,
selecting a distinguished 2-plane of scales inside the isotropic subspace. -/
theorem infinity_twistor_scale_selection :
    LinearMap.range (Matrix.mulVecLin infinityTwistorRad) ≤
      LinearMap.ker (Matrix.mulVecLin infinityTwistorRad) ∧
    LinearMap.range (Matrix.mulVecLin infinityTwistorRad) ≤ wittIsotropicSubspace ∧
    LinearMap.range (Matrix.mulVecLin infinityTwistorRad) ≤ tractorF0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      infinity_twistor_sq_zero.2, Matrix.zero_mulVec]
  · rintro y ⟨v, rfl⟩ i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      infinityTwistorRad, Matrix.fromBlocks]
  · rintro y ⟨v, rfl⟩
    change (Matrix.mulVecLin infinityTwistorRad v) (Sum.inr 0) = 0
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      infinityTwistorRad, Matrix.fromBlocks]

/-! ## Section 3: Drazin Index-2 Radical & Block Core-Nilpotent Decomposition -/

/-- Index-2 nilpotent matrix predicate `N ≠ 0 ∧ N * N = 0`. -/
def IsIndexTwoNilpotent {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  N ≠ 0 ∧ N * N = 0

/-- Block-diagonal embedding of `Matrix (Fin p) (Fin p) ℝ` and `Matrix (Fin q) (Fin q) ℝ`
into `Matrix (Fin (p + q)) (Fin (p + q)) ℝ`. -/
def blockDiag {p q : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

private theorem reindex_fin_sum_eq {p q : ℕ}
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M =
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv M := rfl

theorem block_diag_mul {p q : ℕ} (X₁ X₂ : Matrix (Fin p) (Fin p) ℝ)
    (Y₁ Y₂ : Matrix (Fin q) (Fin q) ℝ) :
    blockDiag X₁ Y₁ * blockDiag X₂ Y₂ = blockDiag (X₁ * X₂) (Y₁ * Y₂) := by
  simp only [blockDiag, reindex_fin_sum_eq, ← map_mul, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem block_diag_one {p q : ℕ} :
    blockDiag (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) = 1 := by
  simp only [blockDiag, reindex_fin_sum_eq, Matrix.fromBlocks_one, _root_.map_one]

theorem block_diag_pow {p q : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin q) (Fin q) ℝ)
    (k : ℕ) :
    blockDiag X Y ^ k = blockDiag (X ^ k) (Y ^ k) := by
  induction k with
  | zero =>
      simp [pow_zero, block_diag_one]
  | succ k ih =>
      rw [pow_succ, ih, block_diag_mul, ← pow_succ, ← pow_succ]

/-- Drazin core-nilpotent decomposition for `A = blockDiag C N` with invertible core `C`
and index-2 nilpotent radical `N` (`N² = 0`):
- `N` has Drazin inverse `0` at index `2`,
- `A` has Drazin inverse `drazinInv = blockDiag C_inv 0` at index `2`,
- `A * drazinInv = projCore = blockDiag 1 0` is an idempotent projector annihilating `N`. -/
theorem drazin_core_nilpotent_split {p q : ℕ}
    (C C_inv : Matrix (Fin p) (Fin p) ℝ)
    (hC1 : C * C_inv = 1) (hC2 : C_inv * C = 1)
    (N : Matrix (Fin q) (Fin q) ℝ) (hN : IsIndexTwoNilpotent N) :
    let A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := blockDiag C N
    let drazinInv : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := blockDiag C_inv 0
    let projCore : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := blockDiag 1 0
    IsDrazinInverse N (0 : Matrix (Fin q) (Fin q) ℝ) 2 ∧
    IsDrazinInverse A drazinInv 2 ∧
    A * drazinInv = projCore ∧
    projCore * projCore = projCore ∧
    projCore * blockDiag 0 N = 0 := by
  intro A drazinInv projCore
  have hN0 : IsDrazinInverse N (0 : Matrix (Fin q) (Fin q) ℝ) 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    have hN3 : N ^ 3 = 0 := by
      calc N ^ 3 = (N * N) * N := by simp [pow_succ]
        _ = 0 * N := by rw [hN.2]
        _ = 0 := Matrix.zero_mul N
    have hN2 : N ^ 2 = 0 := by simpa [pow_two] using hN.2
    simp [hN2]
  have hA : IsDrazinInverse A drazinInv 2 := by
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · dsimp [A, drazinInv]
      rw [block_diag_mul, block_diag_mul, hC1, hC2, mul_zero, zero_mul]
    · dsimp [A, drazinInv]
      rw [block_diag_mul, block_diag_mul, hC2, Matrix.one_mul, mul_zero]
    · dsimp [A, drazinInv]
      rw [block_diag_pow, block_diag_pow, block_diag_mul, mul_zero]
      have hCpow : C ^ 3 * C_inv = C ^ 2 := by
        calc C ^ 3 * C_inv = (C ^ 2 * C) * C_inv := by rw [pow_succ]
          _ = C ^ 2 * (C * C_inv) := _root_.mul_assoc _ _ _
          _ = C ^ 2 := by rw [hC1, Matrix.mul_one]
      have hN2 : N ^ 2 = 0 := by simpa [pow_two] using hN.2
      rw [hCpow, hN2]
  have hAd : A * drazinInv = projCore := by
    dsimp [A, drazinInv, projCore]
    rw [block_diag_mul, hC1, mul_zero]
  have hP2 : projCore * projCore = projCore := by
    dsimp [projCore]
    rw [block_diag_mul, Matrix.one_mul, Matrix.zero_mul]
  have hPN : projCore * blockDiag 0 N = 0 := by
    dsimp [projCore]
    rw [block_diag_mul, Matrix.one_mul, Matrix.zero_mul]
    simp only [blockDiag, reindex_fin_sum_eq, Matrix.fromBlocks_zero, map_zero]
  exact ⟨hN0, hA, hAd, hP2, hPN⟩

/-! ## Section 4: Signature Splitting `(5,5) = (1,3) ⊕ (4,2)` -/

/-- `(1,3)` Lorentz signature vector `![1, -1, -1, -1]`. -/
def sign13Split : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- `(4,2)` conformal signature vector `![1, 1, 1, 1, -1, -1]`. -/
def sign42Split : Fin 6 → ℝ := ![1, 1, 1, 1, -1, -1]

/-- `(5,5)` signature vector ordered as `(1,3) ⊕ (4,2)`. -/
def sign55Split1342 : Fin 10 → ℝ := ![1, -1, -1, -1, 1, 1, 1, 1, -1, -1]

/-- `(1,3)` diagonal signature matrix in `Matrix (Fin 4) (Fin 4) ℝ`. -/
def eta13Split : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal sign13Split

/-- `(4,2)` diagonal signature matrix in `Matrix (Fin 6) (Fin 6) ℝ`. -/
def eta42Split : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal sign42Split

/-- `(5,5)` diagonal signature matrix ordered as `(1,3) ⊕ (4,2)` in `Matrix (Fin 10) (Fin 10) ℝ`. -/
def eta55Split1342 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.diagonal sign55Split1342

/-- Block-diagonal `(4, 6)` embedding into `Matrix (Fin 10) (Fin 10) ℝ`. -/
def blockDiag46 (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  blockDiag A B

/-- Left `(1,3)` block embedding `Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 10) (Fin 10) ℝ`. -/
def embed13In10 (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  blockDiag46 A 0

/-- Right `(4,2)` block embedding `Matrix (Fin 6) (Fin 6) ℝ → Matrix (Fin 10) (Fin 10) ℝ`. -/
def embed42In10 (B : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  blockDiag46 0 B

private def permSplit1342ToJ55 : Equiv.Perm (Fin 10) where
  toFun i :=
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 5
    | ⟨2, _⟩ => 6
    | ⟨3, _⟩ => 7
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 3
    | ⟨7, _⟩ => 4
    | ⟨8, _⟩ => 8
    | ⟨9, _⟩ => 9
  invFun i :=
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 4
    | ⟨2, _⟩ => 5
    | ⟨3, _⟩ => 6
    | ⟨4, _⟩ => 7
    | ⟨5, _⟩ => 1
    | ⟨6, _⟩ => 2
    | ⟨7, _⟩ => 3
    | ⟨8, _⟩ => 8
    | ⟨9, _⟩ => 9
  left_inv := by decide
  right_inv := by decide

/-- Explicit `(5,5) = (1,3) ⊕ (4,2)` diagonal signature split in `Matrix (Fin 10) (Fin 10) ℝ`
(`1 + 4 = 5` positive, `3 + 2 = 5` negative, permutation-congruent to `J55`, and orthogonal
block commutation between the `(1,3)` and `(4,2)` sectors). -/
theorem signature55_split_13_42 :
    blockDiag46 eta13Split eta42Split = eta55Split1342 ∧
    (Finset.univ.filter fun i : Fin 10 => sign55Split1342 i = 1).card = 5 ∧
    (Finset.univ.filter fun i : Fin 10 => sign55Split1342 i = -1).card = 5 ∧
    (Finset.univ.filter fun i : Fin 4 => sign13Split i = 1).card +
      (Finset.univ.filter fun i : Fin 6 => sign42Split i = 1).card = 5 ∧
    (Finset.univ.filter fun i : Fin 4 => sign13Split i = -1).card +
      (Finset.univ.filter fun i : Fin 6 => sign42Split i = -1).card = 5 ∧
    Matrix.reindex permSplit1342ToJ55 permSplit1342ToJ55 eta55Split1342 =
      InfoGeometry.Lie.Pin55NondegenerateKreinBridge.J55 ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, ∀ B : Matrix (Fin 6) (Fin 6) ℝ,
      embed13In10 A * embed42In10 B = 0 ∧
      embed42In10 B * embed13In10 A = 0 ∧
      embed13In10 A * embed42In10 B = embed42In10 B * embed13In10 A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockDiag46, blockDiag, eta13Split, eta42Split, eta55Split1342,
        sign13Split, sign42Split, sign55Split1342, Matrix.reindex_apply,
        finSumFinEquiv, Fin.addCases]
  · rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sign55Split1342,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sign55Split1342,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_six]
    norm_num [sign13Split, sign42Split]
  · rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_six]
    norm_num [sign13Split, sign42Split]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, permSplit1342ToJ55, eta55Split1342, sign55Split1342,
        InfoGeometry.Lie.Pin55NondegenerateKreinBridge.J55]
  · intro A B
    have h1 : embed13In10 A * embed42In10 B = 0 := by
      dsimp [embed13In10, embed42In10, blockDiag46]
      rw [block_diag_mul, Matrix.mul_zero, Matrix.zero_mul]
      simp only [blockDiag, reindex_fin_sum_eq, Matrix.fromBlocks_zero, map_zero]
    have h2 : embed42In10 B * embed13In10 A = 0 := by
      dsimp [embed13In10, embed42In10, blockDiag46]
      rw [block_diag_mul, Matrix.mul_zero, Matrix.zero_mul]
      simp only [blockDiag, reindex_fin_sum_eq, Matrix.fromBlocks_zero, map_zero]
    exact ⟨h1, h2, h1.trans h2.symm⟩

/-- Lie algebra embedding of `so(1,3)` into `so(5,5)` (`eta55Split1342`). -/
def so13EmbedIn55Split :
    skewAdjointMatricesLieSubalgebra eta13Split →ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta55Split1342 where
  toFun X := ⟨embed13In10 X.1, by
    rw [mem_skewAdjoint_iff_add_eq_zero, ← signature55_split_13_42.1]
    have hX := (mem_skewAdjoint_iff_add_eq_zero eta13Split X.1).mp X.2
    have hT : (embed13In10 X.1)ᵀ = embed13In10 X.1ᵀ := by
      ext i j
      obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := 4) (n := 6)).surjective i
      obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := 4) (n := 6)).surjective j
      rcases si with a | a <;> rcases sj with b | b <;>
        simp [embed13In10, blockDiag46, blockDiag, Matrix.reindex_apply, Matrix.transpose_apply]
    change (embed13In10 X.1)ᵀ * blockDiag46 eta13Split eta42Split +
        blockDiag46 eta13Split eta42Split * embed13In10 X.1 = 0
    rw [hT]
    dsimp [embed13In10, blockDiag46]
    rw [block_diag_mul, block_diag_mul, Matrix.zero_mul, Matrix.mul_zero]
    simp only [blockDiag, reindex_fin_sum_eq, ← map_add, Matrix.fromBlocks_add, add_zero, hX,
      Matrix.fromBlocks_zero, map_zero]⟩
  map_add' X Y := by
    apply Subtype.ext
    change embed13In10 (X.1 + Y.1) = embed13In10 X.1 + embed13In10 Y.1
    simp only [embed13In10, blockDiag46, blockDiag, reindex_fin_sum_eq, ← map_add]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp
  map_smul' c X := by
    apply Subtype.ext
    change embed13In10 (c • X.1) = c • embed13In10 X.1
    simp only [embed13In10, blockDiag46, blockDiag, reindex_fin_sum_eq, ← map_smul]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp
  map_lie' {X Y} := by
    apply Subtype.ext
    change embed13In10 (X.1 * Y.1 - Y.1 * X.1) =
      embed13In10 X.1 * embed13In10 Y.1 - embed13In10 Y.1 * embed13In10 X.1
    dsimp [embed13In10, blockDiag46]
    rw [block_diag_mul, block_diag_mul, zero_mul]
    simp only [blockDiag, reindex_fin_sum_eq, ← map_sub]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp

/-- Lie algebra embedding of `so(4,2)` into `so(5,5)` (`eta55Split1342`). -/
def so42EmbedIn55Split :
    skewAdjointMatricesLieSubalgebra eta42Split →ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta55Split1342 where
  toFun Y := ⟨embed42In10 Y.1, by
    rw [mem_skewAdjoint_iff_add_eq_zero, ← signature55_split_13_42.1]
    have hY := (mem_skewAdjoint_iff_add_eq_zero eta42Split Y.1).mp Y.2
    have hT : (embed42In10 Y.1)ᵀ = embed42In10 Y.1ᵀ := by
      ext i j
      obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := 4) (n := 6)).surjective i
      obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := 4) (n := 6)).surjective j
      rcases si with a | a <;> rcases sj with b | b <;>
        simp [embed42In10, blockDiag46, blockDiag, Matrix.reindex_apply, Matrix.transpose_apply]
    change (embed42In10 Y.1)ᵀ * blockDiag46 eta13Split eta42Split +
        blockDiag46 eta13Split eta42Split * embed42In10 Y.1 = 0
    rw [hT]
    dsimp [embed42In10, blockDiag46]
    rw [block_diag_mul, block_diag_mul, Matrix.zero_mul, Matrix.mul_zero]
    simp only [blockDiag, reindex_fin_sum_eq, ← map_add, Matrix.fromBlocks_add, zero_add, hY,
      Matrix.fromBlocks_zero, map_zero]⟩
  map_add' X Y := by
    apply Subtype.ext
    change embed42In10 (X.1 + Y.1) = embed42In10 X.1 + embed42In10 Y.1
    simp only [embed42In10, blockDiag46, blockDiag, reindex_fin_sum_eq, ← map_add]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp
  map_smul' c X := by
    apply Subtype.ext
    change embed42In10 (c • X.1) = c • embed42In10 X.1
    simp only [embed42In10, blockDiag46, blockDiag, reindex_fin_sum_eq, ← map_smul]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp
  map_lie' {X Y} := by
    apply Subtype.ext
    change embed42In10 (X.1 * Y.1 - Y.1 * X.1) =
      embed42In10 X.1 * embed42In10 Y.1 - embed42In10 Y.1 * embed42In10 X.1
    dsimp [embed42In10, blockDiag46]
    rw [block_diag_mul, block_diag_mul, zero_mul]
    simp only [blockDiag, reindex_fin_sum_eq, ← map_sub]
    congr 1
    ext s t
    rcases s with a | a <;> rcases t with b | b <;> simp

/-- `so(1,3)` and `so(4,2)` commute identically inside `so(5,5)` (`eta55Split1342`). -/
theorem so13_so42_commute_in_so55 (X : skewAdjointMatricesLieSubalgebra eta13Split)
    (Y : skewAdjointMatricesLieSubalgebra eta42Split) :
    ⁅so13EmbedIn55Split X, so42EmbedIn55Split Y⁆ = 0 := by
  apply Subtype.ext
  have hcomm := (signature55_split_13_42.2.2.2.2.2.2 X.1 Y.1)
  change embed13In10 X.1 * embed42In10 Y.1 - embed42In10 Y.1 * embed13In10 X.1 = 0
  rw [hcomm.1, hcomm.2.1, sub_self]

/-! ## Section 5: Closed Non-Commutativity Witnesses (OpenGauss Trap T16) -/

private theorem single01_mul_single10_ne {n : ℕ} (h1 : 0 < n) (h2 : 1 < n) :
    (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) (1 : ℝ)) *
      (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) (1 : ℝ)) ≠
      (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) (1 : ℝ)) *
      (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) (1 : ℝ)) := by
  intro h
  have h00 := congrFun (congrFun h (⟨0, h1⟩ : Fin n)) (⟨0, h1⟩ : Fin n)
  have h10 : (⟨1, h2⟩ : Fin n) ≠ ⟨0, h1⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, Matrix.single_apply, h10, false_and, and_false, ite_false,
    mul_zero, Finset.sum_const_zero, true_and, and_true] at h00
  rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)] at h00
  · simp only [ite_true] at h00
    norm_num at h00
  · intro x _ hx
    simp [hx.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨1, h2⟩ : Fin n)) hmem

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncommutative :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, single01_mul_single10_ne (by decide) (by decide)⟩

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem mat6_real_noncommutative :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, single01_mul_single10_ne (by decide) (by decide)⟩

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin 10) (Fin 10) ℝ`. -/
theorem mat10_real_noncommutative :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, single01_mul_single10_ne (by decide) (by decide)⟩

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_real_noncommutative :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, single01_mul_single10_ne (by decide) (by decide)⟩

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ`. -/
theorem mat55witt_real_noncommutative :
    ∃ A B : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single (Sum.inl 0) (Sum.inr 0) 1, Matrix.single (Sum.inr 0) (Sum.inl 0) 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- Trap T16 closed non-commutativity witness for polymorphic `Matrix (Fin m) (Fin m) ℝ`. -/
theorem mat_fin_noncommutative {m : ℕ} [Fact (2 ≤ m)] :
    ∃ A B : Matrix (Fin m) (Fin m) ℝ, A * B ≠ B * A :=
  have hm : 2 ≤ m := Fact.out
  ⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1,
   Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1,
   single01_mul_single10_ne (by omega) (by omega)⟩

/-- Trap T16 closed non-commutativity witness for `Matrix (Fin (p + q)) (Fin (p + q)) ℝ`. -/
theorem mat_fin_add_noncommutative {p q : ℕ} [Fact (2 ≤ p + q)] :
    ∃ A B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ, A * B ≠ B * A :=
  mat_fin_noncommutative

/-- Trap T16 closed non-commutativity witness for `Cl_split 5`. -/
theorem cl_split5_noncommutative :
    ∃ a b : Cl_split 5, a * b ≠ b * a := by
  refine ⟨cl55EquivMat32.symm (Matrix.single 0 1 1),
    cl55EquivMat32.symm (Matrix.single 1 0 1), ?_⟩
  intro h
  have hm := congrArg cl55EquivMat32 h
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at hm
  exact single01_mul_single10_ne (by decide) (by decide) hm

end InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit
