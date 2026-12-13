/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.AssociativeRegularCommutant
import InfoGeometry.Algebra.QuadraticCrossedProduct
import InfoGeometry.Canonical.OperatorErlangenFixedPoints
import InfoGeometry.Canonical.ErlangenOperator2
import InfoGeometry.Canonical.QutritGellMannFierz
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Algebra.IdempotentProjector
import InfoGeometry.Algebra.PeirceLieJordanResolution

/-!
# Operator Erlangen, Conditional Expectations, Covariant Crossed Products, and Fierz Recoupling

Formalizes Pillar 2 (Erlangen 2 for noncommutative rings of operators) across five
kernel-checked components and explicit countermodels:

1. **Inner vs. outer automorphisms** (`[kernel_verified]`, `[countermodel_found]`):
   `innerAlgEquiv` fixes every central element (`innerAlgEquiv_fixes_center`);
   `swapFactorEquiv` on `Mat2R × Mat2R` moves `(1, 0)` to `(0, 1)` and is therefore
   outer (`outer_automorphism_exists`); `Matrix.transpose` on `Mat2R` is an
   anti-automorphism distinct from every `innerAlgEquiv` (`mat2_transpose_not_inner`).
   Also connects to `OperatorErlangenFixedPoints` and `ErlangenOperator2`.

2. **Commutant and two-sided bimodule conditional expectations** (`[kernel_verified]`):
   `subalgebraCommutant` and `subalgebraCommutant_center`, link to
   `AssociativeRegularCommutant.leftRegularCommutant_eq_rightRegular_range`,
   `ConditionalExpectation` with two-sided bimodule intertwining
   `E (b₁ * a * b₂) = b₁ * E a * b₂`, and concrete diagonal realization
   `diagConditionalExpectation` on `Matrix (Fin n) (Fin n) ℂ`.

3. **Crossed-product covariant representations** (`[kernel_verified]`):
   `CovariantRepresentation` for `α : G →* MulAut A` and concrete complex-conjugation
   covariant representation `complexConjCovariantRep` in `Matrix (Fin 2) (Fin 2) ℂ`
   reusing `QuadraticCrossedProduct`.

4. **Matrix positivity vs. 2-positivity failure** (`[kernel_verified]`, `[countermodel_found]`):
   `transpose_isMatrixPositive` vs. `transpose_not_2_positive` via the Bell Choi
   matrix `bellChoi` and the 4×4 swap matrix `swapMatrix4`.

5. **Fierz rank-1 idempotence, Fierz defect / linear entropy, and 4-point recoupling**
   (`[kernel_verified]`): `fierz_rankOne_idem`, `fierzDefect_binary_mixture`,
   `swapMatrix4_eq_pauli_fierz_completeness`, `gellMann_fierz_swap_link`
   (reusing `QutritGellMannFierz.standard_gellMann_fierz`), and `recoupling_F_involution`.

Scope boundary: all concrete matrix results carry explicit finite dimensions (`Fin 2`,
`Fin 3`, `Fin n`); infinite-dimensional von Neumann conditional expectations and general
modular crossed products remain outside this finite-matrix and algebraic scope.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling

open Matrix
open scoped Kronecker ComplexOrder
open InfoGeometry.Clifford.RealDiracMassExtensions

/-! ## Section 1: Inner vs. Outer Automorphisms and Erlangen Invariants -/

section InnerOuterAutomorphisms

/-- Inner `R`-algebra automorphism induced by a unit `u : Aˣ`. -/
def innerAlgEquiv {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ) :
    A ≃ₐ[R] A where
  toFun x := (u : A) * x * ((u⁻¹ : Aˣ) : A)
  invFun x := ((u⁻¹ : Aˣ) : A) * x * (u : A)
  left_inv x := by
    dsimp only
    calc
      ((u⁻¹ : Aˣ) : A) * ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * (u : A)
          = (((u⁻¹ : Aˣ) : A) * (u : A)) * x * (((u⁻¹ : Aˣ) : A) * (u : A)) := by
              simp only [mul_assoc]
      _ = x := by simp only [Units.inv_mul, one_mul, mul_one]
  right_inv x := by
    dsimp only
    calc
      (u : A) * (((u⁻¹ : Aˣ) : A) * x * (u : A)) * ((u⁻¹ : Aˣ) : A)
          = ((u : A) * ((u⁻¹ : Aˣ) : A)) * x * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
              simp only [mul_assoc]
      _ = x := by simp only [Units.mul_inv, one_mul, mul_one]
  map_mul' x y := by
    calc
      (u : A) * (x * y) * ((u⁻¹ : Aˣ) : A)
          = (u : A) * x * (1 : A) * y * ((u⁻¹ : Aˣ) : A) := by
              simp only [mul_one, mul_assoc]
      _ = (u : A) * x * (((u⁻¹ : Aˣ) : A) * (u : A)) * y * ((u⁻¹ : Aˣ) : A) := by
              rw [Units.inv_mul]
      _ = ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y * ((u⁻¹ : Aˣ) : A)) := by
              simp only [mul_assoc]
  map_add' x y := by
    simp only [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv]

@[simp]
theorem innerAlgEquiv_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Aˣ) (x : A) :
    innerAlgEquiv (R := R) u x = (u : A) * x * ((u⁻¹ : Aˣ) : A) := rfl

/-- `[kernel_verified]` Every inner automorphism fixes every central element. -/
theorem innerAlgEquiv_fixes_center {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Aˣ) {z : A} (hz : ∀ x : A, z * x = x * z) :
    innerAlgEquiv (R := R) u z = z := by
  rw [innerAlgEquiv_apply, ← hz (u : A), mul_assoc, Units.mul_inv, mul_one]

/-- Factor-swap `ℝ`-algebra automorphism on `Mat2R × Mat2R`. -/
def swapFactorEquiv : (Mat2R × Mat2R) ≃ₐ[ℝ] (Mat2R × Mat2R) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem swapFactorEquiv_apply (p : Mat2R × Mat2R) :
    swapFactorEquiv p = (p.2, p.1) := rfl

/-- `[countermodel_found]` `swapFactorEquiv` moves the central element `(1, 0)` to `(0, 1)`,
so no unit `u` implements it as an inner automorphism. -/
theorem outer_automorphism_exists :
    ¬ ∃ u : (Mat2R × Mat2R)ˣ, swapFactorEquiv = innerAlgEquiv (R := ℝ) u := by
  rintro ⟨u, hu⟩
  have h10 : swapFactorEquiv ((1 : Mat2R), (0 : Mat2R)) =
      innerAlgEquiv (R := ℝ) u ((1 : Mat2R), (0 : Mat2R)) :=
    congrArg (fun f => f ((1 : Mat2R), (0 : Mat2R))) hu
  have hz : ∀ x : Mat2R × Mat2R, ((1 : Mat2R), (0 : Mat2R)) * x = x * ((1 : Mat2R), (0 : Mat2R)) := by
    intro x
    ext <;> simp
  rw [innerAlgEquiv_fixes_center u hz] at h10
  have h01 : (0 : Mat2R) = (1 : Mat2R) := congrArg Prod.fst h10
  have hne : (0 : Mat2R) ≠ (1 : Mat2R) := by
    intro h
    have h00 := congrArg (fun M : Mat2R => M 0 0) h
    norm_num at h00
  exact hne h01

/-- `[kernel_verified]` Matrix transposition on `Mat2R` is an order-reversing anti-automorphism. -/
theorem mat2_transpose_antiAut (A B : Mat2R) : (A * B)ᵀ = Bᵀ * Aᵀ :=
  Matrix.transpose_mul A B

/-- Witness that `sigmaZ` and `sigmaX` do not commute in `Mat2R`. -/
theorem sigmaZ_sigmaX_noncommute : sigmaZ * sigmaX ≠ sigmaX * sigmaZ := by
  intro h
  have h01 := congrArg (fun M : Mat2R => M 0 1) h
  norm_num [sigmaZ, sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- `[countermodel_found]` Matrix transposition on `Mat2R` is not an inner automorphism. -/
theorem mat2_transpose_not_inner :
    ¬ ∃ u : Mat2Rˣ, ∀ X : Mat2R, Xᵀ = innerAlgEquiv (R := ℝ) u X := by
  rintro ⟨u, hu⟩
  have hanti : (sigmaZ * sigmaX)ᵀ = sigmaX * sigmaZ := by
    rw [mat2_transpose_antiAut, pauli_real_relations.1, pauli_real_relations.2.1]
  have hinner : (sigmaZ * sigmaX)ᵀ = sigmaZ * sigmaX := by
    calc
      (sigmaZ * sigmaX)ᵀ = innerAlgEquiv (R := ℝ) u (sigmaZ * sigmaX) := hu _
      _ = innerAlgEquiv (R := ℝ) u sigmaZ * innerAlgEquiv (R := ℝ) u sigmaX := map_mul _ _ _
      _ = sigmaZᵀ * sigmaXᵀ := by rw [← hu sigmaZ, ← hu sigmaX]
      _ = sigmaZ * sigmaX := by rw [pauli_real_relations.1, pauli_real_relations.2.1]
  exact sigmaZ_sigmaX_noncommute (hinner.symm.trans hanti)

/-- `Multiplicative (ZMod 2)` acts on `Mat2R × Mat2R` by factor swap (`swapFactorEquiv`). -/
instance instMulSemiringActionSwap :
    MulSemiringAction (Multiplicative (ZMod 2)) (Mat2R × Mat2R) where
  smul g p := if g.toAdd = 0 then p else swapFactorEquiv p
  one_smul p := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then p else swapFactorEquiv p) = p
    simp
  mul_smul g h p := by
    have z2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases z2_cases g.toAdd with hg0 | hg1 <;> rcases z2_cases h.toAdd with hh0 | hh1
    · change (if (g * h).toAdd = 0 then p else swapFactorEquiv p) =
        (if g.toAdd = 0 then (if h.toAdd = 0 then p else swapFactorEquiv p) else
          swapFactorEquiv (if h.toAdd = 0 then p else swapFactorEquiv p))
      simp [toAdd_mul, hg0, hh0]
    · change (if (g * h).toAdd = 0 then p else swapFactorEquiv p) =
        (if g.toAdd = 0 then (if h.toAdd = 0 then p else swapFactorEquiv p) else
          swapFactorEquiv (if h.toAdd = 0 then p else swapFactorEquiv p))
      simp [toAdd_mul, hg0, hh1]
    · change (if (g * h).toAdd = 0 then p else swapFactorEquiv p) =
        (if g.toAdd = 0 then (if h.toAdd = 0 then p else swapFactorEquiv p) else
          swapFactorEquiv (if h.toAdd = 0 then p else swapFactorEquiv p))
      simp [toAdd_mul, hg1, hh0]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      change (if (g * h).toAdd = 0 then p else swapFactorEquiv p) =
        (if g.toAdd = 0 then (if h.toAdd = 0 then p else swapFactorEquiv p) else
          swapFactorEquiv (if h.toAdd = 0 then p else swapFactorEquiv p))
      simp [toAdd_mul, hg1, hh1, h11]
  smul_zero g := by
    change (if g.toAdd = 0 then (0 : Mat2R × Mat2R) else swapFactorEquiv 0) = 0
    split_ifs <;> simp
  smul_add g x y := by
    change (if g.toAdd = 0 then x + y else swapFactorEquiv (x + y)) =
      (if g.toAdd = 0 then x else swapFactorEquiv x) +
      (if g.toAdd = 0 then y else swapFactorEquiv y)
    split_ifs <;> simp
  smul_one g := by
    change (if g.toAdd = 0 then (1 : Mat2R × Mat2R) else swapFactorEquiv 1) = 1
    split_ifs <;> simp
  smul_mul g x y := by
    change (if g.toAdd = 0 then x * y else swapFactorEquiv (x * y)) =
      (if g.toAdd = 0 then x else swapFactorEquiv x) *
      (if g.toAdd = 0 then y else swapFactorEquiv y)
    split_ifs <;> simp

/-- `[kernel_verified]` Link to `OperatorErlangenFixedPoints`: the fixed-point subsemiring
of the factor-swap action on `Mat2R × Mat2R` is the diagonal subsemiring `{(A, A)}`. -/
theorem swap_fixedPointSubsemiring_eq_diagonal (p : Mat2R × Mat2R) :
    p ∈ InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixedPointSubsemiring
        (G := Multiplicative (ZMod 2)) (A := Mat2R × Mat2R) ⊤ ↔
      p.1 = p.2 := by
  rw [InfoGeometry.Canonical.OperatorErlangenFixedPoints.mem_fixedPointSubsemiring_iff]
  constructor
  · intro hp
    have h1 := hp ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_top _⟩
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then p else swapFactorEquiv p) = p at h1
    simp only [toAdd_ofAdd, hne, ↓reduceIte, swapFactorEquiv_apply] at h1
    exact (congrArg Prod.fst h1).symm
  · intro hp ⟨g, _⟩
    change (if g.toAdd = 0 then p else swapFactorEquiv p) = p
    split_ifs
    · rfl
    · exact Prod.ext hp.symm hp

/-- Concrete `ErlangenOperator2` datum on `Mat2R` under conjugation by `Mat2Rˣ`. -/
def mat2ConjugationErlangenDatum :
    InfoGeometry.Canonical.ErlangenOperator2.ErlangenOperatorDatum
      ℝ Mat2Rˣ Mat2R Mat2R where
  entropy s := s.trace
  responseMetric s A B := (s * A * s * B).trace
  onsagerPairing _ A B := (A * B).trace
  stateAct u s := innerAlgEquiv (R := ℝ) u s
  obsAct u A := innerAlgEquiv (R := ℝ) u A
  casimirJ A := Aᵀ
  stateAct_one s := by simp
  stateAct_mul u v s := by
    simp only [innerAlgEquiv_apply, Units.val_mul, _root_.mul_inv_rev, mul_assoc]
  obsAct_one A := by simp
  obsAct_mul u v A := by
    simp only [innerAlgEquiv_apply, Units.val_mul, _root_.mul_inv_rev, mul_assoc]
  entropy_invariant u s := by
    simp only [innerAlgEquiv_apply]
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  response_invariant u A B s := by
    simp only [innerAlgEquiv_apply]
    have h1 : ((u : Mat2R) * s * ((u⁻¹ : Mat2Rˣ) : Mat2R)) *
        ((u : Mat2R) * A * ((u⁻¹ : Mat2Rˣ) : Mat2R)) *
        ((u : Mat2R) * s * ((u⁻¹ : Mat2Rˣ) : Mat2R)) *
        ((u : Mat2R) * B * ((u⁻¹ : Mat2Rˣ) : Mat2R)) =
        (u : Mat2R) * (s * A * s * B) * ((u⁻¹ : Mat2Rˣ) : Mat2R) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [h1, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  onsager_reciprocity A B _ := by
    change (A * B).trace = (Bᵀ * Aᵀ).trace
    rw [← Matrix.trace_transpose (A * B), Matrix.transpose_mul]

/-- `[kernel_verified]` Erlangen Operator 2.0 closure for `mat2ConjugationErlangenDatum`. -/
theorem mat2Conjugation_erlangen_geometry :
    InfoGeometry.Canonical.ErlangenOperator2.ErlangenOperatorDatum.ErlangenOperatorGeometry
      mat2ConjugationErlangenDatum :=
  InfoGeometry.Canonical.ErlangenOperator2.ErlangenOperatorDatum.erlangen_operator_geometry_closure
    mat2ConjugationErlangenDatum

end InnerOuterAutomorphisms

/-! ## Section 2: Commutant and Two-Sided Bimodule Conditional Expectations -/

section CommutantAndConditionalExpectation

/-- The relative commutant of a subset `S : Set A` as an `R`-subalgebra of `A`. -/
def subalgebraCommutant {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Set A) : Subalgebra R A where
  carrier := {x | ∀ s ∈ S, x * s = s * x}
  zero_mem' s _ := by simp
  one_mem' s _ := by simp
  add_mem' {x y} hx hy s hs := by rw [add_mul, mul_add, hx s hs, hy s hs]
  mul_mem' {x y} hx hy s hs := by
    calc
      (x * y) * s = x * (y * s) := mul_assoc _ _ _
      _ = x * (s * y) := by rw [hy s hs]
      _ = (x * s) * y := (mul_assoc _ _ _).symm
      _ = (s * x) * y := by rw [hx s hs]
      _ = s * (x * y) := mul_assoc _ _ _
  algebraMap_mem' r s _ := Algebra.commutes r s

/-- `[kernel_verified]` Elements of `B` lying in `subalgebraCommutant B` form the center of `B`. -/
theorem subalgebraCommutant_center {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (B : Subalgebra R A) :
    ∀ x ∈ B, x ∈ subalgebraCommutant (R := R) (B : Set A) ↔ ∀ y ∈ B, x * y = y * x :=
  fun _ _ => Iff.rfl

/-- `[kernel_verified]` Link to `AssociativeRegularCommutant`: central elements in `A`
correspond to left-regular maps lying in the left-regular commutant (the right-regular range). -/
theorem subalgebraCommutant_univ_iff_leftRegularCommutant
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A) :
    x ∈ subalgebraCommutant (R := R) (Set.univ : Set A) ↔
      InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegular (R := R) x ∈
        InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegularCommutant (R := R) (A := A) := by
  rw [InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegularCommutant_eq_rightRegular_range]
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    apply LinearMap.ext
    intro y
    simpa only [InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegular_apply,
      InfoGeometry.Algebra.AssociativeRegularCommutant.rightRegular_apply] using
      hx y (Set.mem_univ y)
  · rintro ⟨b, hb⟩ y _
    have h1 := congrArg (fun T : Module.End R A => T 1) hb
    simp only [InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegular_apply,
      InfoGeometry.Algebra.AssociativeRegularCommutant.rightRegular_apply,
      mul_one, one_mul] at h1
    subst h1
    have hy := congrArg (fun T : Module.End R A => T y) hb
    simpa only [InfoGeometry.Algebra.AssociativeRegularCommutant.leftRegular_apply,
      InfoGeometry.Algebra.AssociativeRegularCommutant.rightRegular_apply] using hy

/-- Two-sided bimodule conditional expectation onto a subalgebra `B ≤ A`. -/
structure ConditionalExpectation {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (B : Subalgebra R A) where
  toLinearMap : A →ₗ[R] A
  range_mem : ∀ a : A, toLinearMap a ∈ B
  map_one : toLinearMap 1 = 1
  idempotent : ∀ a : A, toLinearMap (toLinearMap a) = toLinearMap a
  bimodule_mul : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ a : A,
    toLinearMap (b₁ * a * b₂) = b₁ * toLinearMap a * b₂

namespace ConditionalExpectation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {B : Subalgebra R A}

/-- `[kernel_verified]` A conditional expectation fixes every element of its target subalgebra `B`. -/
theorem fixes_subalgebra (E : ConditionalExpectation (R := R) (A := A) B)
    {b : A} (hb : b ∈ B) : E.toLinearMap b = b := by
  have h := E.bimodule_mul b hb 1 B.one_mem 1
  simpa only [mul_one, E.map_one] using h

/-- `[kernel_verified]` Left `B`-module property of a conditional expectation. -/
theorem left_module (E : ConditionalExpectation (R := R) (A := A) B)
    {b : A} (hb : b ∈ B) (a : A) :
    E.toLinearMap (b * a) = b * E.toLinearMap a := by
  have h := E.bimodule_mul b hb 1 B.one_mem a
  simpa only [mul_one] using h

/-- `[kernel_verified]` Right `B`-module property of a conditional expectation. -/
theorem right_module (E : ConditionalExpectation (R := R) (A := A) B)
    (a : A) {b : A} (hb : b ∈ B) :
    E.toLinearMap (a * b) = E.toLinearMap a * b := by
  have h := E.bimodule_mul 1 B.one_mem b hb a
  simpa only [one_mul] using h

end ConditionalExpectation

/-- Subalgebra of diagonal `n × n` complex matrices. -/
def diagSubalgebra (n : ℕ) : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  zero_mem' _ _ _ := rfl
  one_mem' i j hij := Matrix.one_apply_ne hij
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  mul_mem' hx hy i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      rw [hy k j hij, mul_zero]
    · rw [hx i k (Ne.symm hki), zero_mul]
  algebraMap_mem' c i j hij := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij]

/-- `[kernel_verified]` Concrete two-sided bimodule conditional expectation onto diagonal
`n × n` matrices: `M ↦ Matrix.diagonal M.diag`. -/
def diagConditionalExpectation (n : ℕ) :
    ConditionalExpectation (R := ℂ) (A := Matrix (Fin n) (Fin n) ℂ) (diagSubalgebra n) where
  toLinearMap :=
    { toFun := fun M => Matrix.diagonal M.diag
      map_add' := fun M N => by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      map_smul' := fun c M => by
        ext i j
        by_cases hij : i = j <;> simp [hij] }
  range_mem M i j hij := by
    simp [Matrix.diagonal_apply_ne _ hij]
  map_one := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Matrix.one_apply]
  idempotent M := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  bimodule_mul b₁ hb₁ b₂ hb₂ a := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hl : (b₁ * a * b₂) i i = b₁ i i * a i i * b₂ i i := by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · intro k _ hki
            rw [hb₁ i k (Ne.symm hki), zero_mul]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        · intro l _ hli
          rw [hb₂ l i hli, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have hr : (b₁ * Matrix.diagonal a.diag * b₂) i i = b₁ i i * a i i * b₂ i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            rw [hb₁ i k (Ne.symm hki), zero_mul]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        · intro l _ hli
          rw [hb₂ l i hli, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      simp [hl, hr]
    · have hr : (b₁ * Matrix.diagonal a.diag * b₂) i j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hlj : l = j
        · subst hlj
          rw [Matrix.mul_apply]
          have hs : ∑ k : Fin n, b₁ i k * Matrix.diagonal a.diag k l = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkl : k = l
            · subst hkl
              rw [hb₁ i k hij, zero_mul]
            · simp [Matrix.diagonal_apply_ne _ hkl]
          rw [hs, zero_mul]
        · rw [hb₂ l j hlj, mul_zero]
      simp [Matrix.diagonal_apply_ne _ hij, hr]

@[simp]
theorem diagConditionalExpectation_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (diagConditionalExpectation n).toLinearMap M = Matrix.diagonal M.diag := rfl

end CommutantAndConditionalExpectation

/-! ## Section 3: Crossed-Product Covariant Representations -/

section CovariantRepresentations

/-- A covariant representation `(π, u)` of a dynamical system `(A, G, α)` into a ring `B`. -/
structure CovariantRepresentation (G A B : Type*) [Group G] [Ring A] [Ring B]
    (α : G →* MulAut A) where
  rep : A →+* B
  unitary : G →* Bˣ
  covariant : ∀ (g : G) (a : A),
    (unitary g : B) * rep a * (((unitary g)⁻¹ : Bˣ) : B) = rep (α g a)

/-- `[kernel_verified]` Intertwining commutation form of covariance: `u_g π(a) = π(α_g(a)) u_g`. -/
theorem covariant_mul_commute_law {G A B : Type*} [Group G] [Ring A] [Ring B]
    {α : G →* MulAut A} (cr : CovariantRepresentation G A B α) (g : G) (a : A) :
    (cr.unitary g : B) * cr.rep a = cr.rep (α g a) * (cr.unitary g : B) := by
  calc
    (cr.unitary g : B) * cr.rep a
        = ((cr.unitary g : B) * cr.rep a) * ((((cr.unitary g)⁻¹ : Bˣ) : B) * (cr.unitary g : B)) := by
            rw [Units.inv_mul, mul_one]
    _ = ((cr.unitary g : B) * cr.rep a * (((cr.unitary g)⁻¹ : Bˣ) : B)) * (cr.unitary g : B) := by
            simp only [mul_assoc]
    _ = cr.rep (α g a) * (cr.unitary g : B) := by
            rw [cr.covariant g a]

/-- `[kernel_verified]` Group-composition compatibility of covariance. -/
theorem covariant_comp_law {G A B : Type*} [Group G] [Ring A] [Ring B]
    {α : G →* MulAut A} (cr : CovariantRepresentation G A B α) (g h : G) (a : A) :
    (cr.unitary (g * h) : B) * cr.rep a * (((cr.unitary (g * h))⁻¹ : Bˣ) : B) =
      cr.rep (α g (α h a)) := by
  rw [cr.covariant (g * h) a, map_mul, MulAut.mul_apply]

private theorem mult_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h x.toAdd with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

/-- `ℤ/2ℤ` action on `ℂ` by complex conjugation. -/
def complexConjAut : Multiplicative (ZMod 2) →* MulAut ℂ where
  toFun g := if g = 1 then MulEquiv.refl ℂ else Complex.conjAe.toRingEquiv.toMulEquiv
  map_one' := by
    change (if (1 : Multiplicative (ZMod 2)) = 1 then MulEquiv.refl ℂ
      else Complex.conjAe.toRingEquiv.toMulEquiv) = 1
    simp only [↓reduceIte]
    rfl
  map_mul' g h := by
    rcases mult_zmod2_cases g with rfl | rfl <;> rcases mult_zmod2_cases h with rfl | rfl
    · ext z; simp
    · ext z; simp
    · ext z; simp
    · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]
        decide
      ext z
      simp [h11]

/-- The swap/glide unit in `Matrix (Fin 2) (Fin 2) ℂ` built from
`QuadraticCrossedProduct.complexGlideMatrix`. -/
def complexGlideUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix
  inv := InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix,
        InfoGeometry.Algebra.QuadraticCrossedProduct.matrix,
        Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix,
        InfoGeometry.Algebra.QuadraticCrossedProduct.matrix,
        Matrix.mul_apply, Fin.sum_univ_two]

private theorem complexGlideUnit_sq : complexGlideUnit * complexGlideUnit = 1 := by
  apply Units.ext
  exact complexGlideUnit.val_inv

private def complexConjUnitaryHom : Multiplicative (ZMod 2) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun g := if g = 1 then 1 else complexGlideUnit
  map_one' := by simp
  map_mul' g h := by
    rcases mult_zmod2_cases g with rfl | rfl <;> rcases mult_zmod2_cases h with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]
        decide
      simp [h11, complexGlideUnit_sq]

private def complexConjRepHom : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  (Subring.subtype _).comp
    (InfoGeometry.Algebra.QuadraticCrossedProduct.coefficientEmbedding
      Complex.conjAe.toRingEquiv 1 (fun z => Complex.conj_conj z) (map_one _))

/-- `[kernel_verified]` Concrete noncommutative covariant representation of complex conjugation
inside `Matrix (Fin 2) (Fin 2) ℂ` reusing `QuadraticCrossedProduct`. -/
def complexConjCovariantRep :
    CovariantRepresentation (Multiplicative (ZMod 2)) ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      complexConjAut where
  rep := complexConjRepHom
  unitary := complexConjUnitaryHom
  covariant g a := by
    rcases mult_zmod2_cases g with rfl | rfl
    · simp [complexConjUnitaryHom, complexConjAut]
    · have hu : complexConjUnitaryHom (Multiplicative.ofAdd 1) = complexGlideUnit := by
        simp [complexConjUnitaryHom]
      have ha : complexConjAut (Multiplicative.ofAdd 1) =
          Complex.conjAe.toRingEquiv.toMulEquiv := by
        simp [complexConjAut]
      rw [hu, ha]
      have hinv : (complexGlideUnit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) = complexGlideUnit := rfl
      rw [hinv]
      have hglide := InfoGeometry.Algebra.QuadraticCrossedProduct.glide_mul_coefficient
        Complex.conjAe.toRingEquiv 1 (fun z => Complex.conj_conj z) (map_one _) a
      have hglide' :
          InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix *
            complexConjRepHom a =
          complexConjRepHom (Complex.conjAe a) *
            InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix :=
        congrArg Subtype.val hglide
      change InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix *
          complexConjRepHom a *
          InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix =
        complexConjRepHom (Complex.conjAe a)
      rw [hglide', mul_assoc]
      have hsq : InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix *
          InfoGeometry.Algebra.QuadraticCrossedProduct.complexGlideMatrix = 1 :=
        complexGlideUnit.val_inv
      rw [hsq, mul_one]

/-- `[kernel_verified]` Noncommutativity of the crossed-product representation `complexConjCovariantRep`,
witnessed via `QuadraticCrossedProduct.complex_glide_coefficient_noncommutative`. -/
theorem complexConjCovariantRep_noncommutative :
    (complexConjCovariantRep.unitary (Multiplicative.ofAdd (1 : ZMod 2)) :
        Matrix (Fin 2) (Fin 2) ℂ) *
        complexConjCovariantRep.rep Complex.I ≠
      complexConjCovariantRep.rep Complex.I *
        (complexConjCovariantRep.unitary (Multiplicative.ofAdd (1 : ZMod 2)) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  have hu : complexConjCovariantRep.unitary (Multiplicative.ofAdd (1 : ZMod 2)) =
      complexGlideUnit := by
    change complexConjUnitaryHom (Multiplicative.ofAdd (1 : ZMod 2)) = complexGlideUnit
    simp [complexConjUnitaryHom]
  have hrep : complexConjCovariantRep.rep Complex.I =
      InfoGeometry.Algebra.QuadraticCrossedProduct.complexCoefficientIMatrix := rfl
  rw [hu, hrep]
  exact InfoGeometry.Algebra.QuadraticCrossedProduct.complex_glide_coefficient_noncommutative

end CovariantRepresentations

/-! ## Section 4: Complete Positivity vs. Transpose Countermodel -/

section PositivityAndTransposeCountermodel

/-- A linear/nonlinear matrix map `T` is positive if it preserves `Matrix.PosSemidef`. -/
def IsMatrixPositive {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, M.PosSemidef → (T M).PosSemidef

/-- Block-wise action `(id₂ ⊗ T)` on `M₂(Mₙ(ℂ)) ≅ M_{Fin 2 × Fin n}(ℂ)`. -/
def blockMap2 {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.of fun p q => T (Matrix.of fun a b => M (p.1, a) (q.1, b)) p.2 q.2

/-- A map `T` is 2-positive if `(id₂ ⊗ T)` preserves `Matrix.PosSemidef`. -/
def IsMatrix2Positive {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ, M.PosSemidef → (blockMap2 T M).PosSemidef

/-- `[kernel_verified]` Matrix transposition is positive on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem transpose_isMatrixPositive (n : ℕ) :
    IsMatrixPositive (n := n) Matrix.transpose :=
  fun _ hM => hM.transpose

/-- Unnormalized Bell state Choi matrix `∑_{i,j} E_{i,j} ⊗ E_{i,j}` on `Fin 2 × Fin 2`. -/
def bellChoi : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- `[kernel_verified]` `bellChoi` is positive semidefinite. -/
theorem bellChoi_posSemidef : bellChoi.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, bellChoi, Matrix.of_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  · have hquad : star v ⬝ᵥ bellChoi *ᵥ v =
        star (v (0, 0) + v (1, 1)) * (v (0, 0) + v (1, 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type,
        bellChoi, Matrix.of_apply, Pi.star_apply]
      norm_num
      ring
    rw [hquad]
    exact star_mul_self_nonneg _

/-- The 4×4 swap matrix on `Fin 2 × Fin 2`, sending `|i, j⟩ ↦ |j, i⟩`. -/
def swapMatrix4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `[kernel_verified]` Partial transpose `(id₂ ⊗ T)` of `bellChoi` equals `swapMatrix4`. -/
theorem blockMap2_transpose_bellChoi :
    blockMap2 Matrix.transpose bellChoi = swapMatrix4 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [blockMap2, bellChoi, swapMatrix4, Matrix.transpose_apply, eq_comm]

/-- `[countermodel_found]` `swapMatrix4` is not positive semidefinite (singlet vector
`w = |0, 1⟩ - |1, 0⟩` gives quadratic form `-2 < 0`). -/
theorem swapMatrix4_not_posSemidef : ¬ swapMatrix4.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  rintro ⟨_, hnonneg⟩
  let w : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hw := hnonneg w
  have hval : star w ⬝ᵥ swapMatrix4 *ᵥ w = (-2 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      swapMatrix4, Matrix.of_apply, Pi.star_apply, w]
    norm_num
  rw [hval, Complex.le_def] at hw
  norm_num at hw

/-- `[countermodel_found]` Matrix transposition on 2×2 matrices is positive but NOT 2-positive. -/
theorem transpose_not_2_positive :
    ¬ IsMatrix2Positive (n := 2) Matrix.transpose := by
  intro h2
  have hswap := h2 bellChoi bellChoi_posSemidef
  rw [blockMap2_transpose_bellChoi] at hswap
  exact swapMatrix4_not_posSemidef hswap

end PositivityAndTransposeCountermodel

/-! ## Section 5: Fierz Idempotence, Defect / Linear Entropy, and 4-Point Recoupling -/

section FierzAndRecoupling

/-- Outer-product rank-1 operator `|ψ⟩⟨ψ|` on `Fin n → ℂ`. -/
def rankOneOp {n : ℕ} (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- `[kernel_verified]` Fierz rank-1 idempotence: `(|ψ⟩⟨ψ|)² = ⟨ψ, ψ⟩ |ψ⟩⟨ψ|`. -/
theorem fierz_rankOne_idem {n : ℕ} (ψ : Fin n → ℂ) :
    rankOneOp ψ * rankOneOp ψ = (star ψ ⬝ᵥ ψ) • rankOneOp ψ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [rankOneOp, Matrix.of_apply, dotProduct, Pi.star_apply]
  calc
    ∑ k : Fin n, ψ i * star (ψ k) * (ψ k * star (ψ j))
        = ∑ k : Fin n, (star (ψ k) * ψ k) * (ψ i * star (ψ j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    _ = (∑ k : Fin n, star (ψ k) * ψ k) * (ψ i * star (ψ j)) := by
            rw [← Finset.sum_mul]

/-- `[kernel_verified]` Unit-norm rank-1 operators are idempotents in the sense of
`IdempotentProjector`, yielding a 4-corner `PeirceLieJordanResolution`. -/
theorem rankOneOp_idem_of_unit {n : ℕ} {ψ : Fin n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsIdempotent (rankOneOp ψ) := by
  change rankOneOp ψ * rankOneOp ψ = rankOneOp ψ
  rw [fierz_rankOne_idem, hψ, one_smul]

theorem rankOneOp_peirce_resolution {n : ℕ} (ψ : Fin n → ℂ) :
    InfoGeometry.Algebra.PeirceLieJordanResolution.cornerOp (R := ℂ) (rankOneOp ψ) true true +
      InfoGeometry.Algebra.PeirceLieJordanResolution.cornerOp (R := ℂ) (rankOneOp ψ) true false +
      InfoGeometry.Algebra.PeirceLieJordanResolution.cornerOp (R := ℂ) (rankOneOp ψ) false true +
      InfoGeometry.Algebra.PeirceLieJordanResolution.cornerOp (R := ℂ) (rankOneOp ψ) false false = 1 :=
  InfoGeometry.Algebra.PeirceLieJordanResolution.cornerOp_resolution (rankOneOp ψ)

/-- Fierz idempotence defect `ρ² - ρ`. -/
def fierzDefect {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ρ * ρ - ρ

theorem fierzDefect_eq_zero_iff {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    fierzDefect ρ = 0 ↔ IsIdempotent ρ := by
  change ρ * ρ - ρ = 0 ↔ ρ * ρ = ρ
  exact sub_eq_zero

/-- Linear entropy `1 - Tr(ρ²)` measuring departure from purity. -/
def linearEntropy {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  1 - (ρ * ρ).trace

/-- `[kernel_verified]` Binary mixture of orthogonal rank-1 projectors `P₁, P₂`:
exact Fierz defect, exact linear entropy `2p(1-p)`, and strict positivity for `0 < p < 1`. -/
theorem fierzDefect_binary_mixture {n : ℕ}
    (P₁ P₂ : Matrix (Fin n) (Fin n) ℂ)
    (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂)
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (ht1 : P₁.trace = 1) (ht2 : P₂.trace = 1) (p : ℝ) :
    let ρ := (p : ℂ) • P₁ + ((1 - p : ℝ) : ℂ) • P₂
    fierzDefect ρ = ((p * (p - 1) : ℝ) : ℂ) • (P₁ + P₂) ∧
      (linearEntropy ρ).re = 2 * p * (1 - p) ∧
      (0 < p → p < 1 → 0 < (linearEntropy ρ).re ∧ fierzDefect ρ ≠ 0) := by
  intro ρ
  have hsq : ρ * ρ = ((p * p : ℝ) : ℂ) • P₁ + (((1 - p) * (1 - p) : ℝ) : ℂ) • P₂ := by
    dsimp [ρ]
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2, h12, h21, smul_zero,
      add_zero, zero_add]
  have hdef : fierzDefect ρ = ((p * (p - 1) : ℝ) : ℂ) • (P₁ + P₂) := by
    dsimp [fierzDefect]
    rw [hsq]
    dsimp [ρ]
    have hcoeff1 : ((p * p : ℝ) : ℂ) - (p : ℂ) = ((p * (p - 1) : ℝ) : ℂ) := by
      push_cast; ring
    have hcoeff2 : (((1 - p) * (1 - p) : ℝ) : ℂ) - ((1 - p : ℝ) : ℂ) =
        ((p * (p - 1) : ℝ) : ℂ) := by
      push_cast; ring
    calc
      ((p * p : ℝ) : ℂ) • P₁ + (((1 - p) * (1 - p) : ℝ) : ℂ) • P₂ -
          ((p : ℂ) • P₁ + ((1 - p : ℝ) : ℂ) • P₂)
          = (((p * p : ℝ) : ℂ) - (p : ℂ)) • P₁ +
              ((((1 - p) * (1 - p) : ℝ) : ℂ) - ((1 - p : ℝ) : ℂ)) • P₂ := by
            rw [sub_smul, sub_smul]
            abel
      _ = ((p * (p - 1) : ℝ) : ℂ) • P₁ + ((p * (p - 1) : ℝ) : ℂ) • P₂ := by
            rw [hcoeff1, hcoeff2]
      _ = ((p * (p - 1) : ℝ) : ℂ) • (P₁ + P₂) := by
            rw [smul_add]
  have hlin : (linearEntropy ρ).re = 2 * p * (1 - p) := by
    dsimp [linearEntropy]
    rw [hsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht1, ht2]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
    ring
  refine ⟨hdef, hlin, fun hp0 hp1 => ?_⟩
  have hpos_ent : 0 < (linearEntropy ρ).re := by
    rw [hlin]
    nlinarith
  have hne_def : fierzDefect ρ ≠ 0 := by
    rw [hdef]
    intro hzero
    have htr := congrArg Matrix.trace hzero
    rw [Matrix.trace_smul, Matrix.trace_add, ht1, ht2, Matrix.trace_zero, smul_eq_mul] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, Complex.zero_re] at hre
    nlinarith
  exact ⟨hpos_ent, hne_def⟩

/-- `[kernel_verified]` `swapMatrix4` is an involution (`P_swap² = 1`). -/
theorem swapMatrix4_sq : swapMatrix4 * swapMatrix4 = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapMatrix4, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Complex Pauli X matrix `σx`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := sigmaX.map Complex.ofReal

/-- Complex Pauli Y matrix `σy`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Complex Pauli Z matrix `σz`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := sigmaZ.map Complex.ofReal

/-- `[kernel_verified]` 2-qubit Pauli Fierz completeness identity:
`P_swap = (1/2) (1 ⊗ 1 + σx ⊗ σx + σy ⊗ σy + σz ⊗ σz)`. -/
theorem swapMatrix4_eq_pauli_fierz_completeness :
    swapMatrix4 = (1 / 2 : ℂ) •
      ((1 ⊗ₖ 1) + (pauliX ⊗ₖ pauliX) + (pauliY ⊗ₖ pauliY) + (pauliZ ⊗ₖ pauliZ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapMatrix4, pauliX, pauliY, pauliZ, sigmaX, sigmaZ, Matrix.kroneckerMap_apply] <;>
    norm_num

/-- The 9×9 swap matrix on `Fin 3 × Fin 3`. -/
def swapMatrix9 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `[kernel_verified]` Qutrit SU(3) Gell-Mann Fierz completeness in Kronecker form,
reusing `QutritGellMannFierz.standard_gellMann_fierz`. -/
theorem gellMann_fierz_swap_link :
    (∑ a : Fin 8,
        InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily a ⊗ₖ
          InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily a) =
      (2 : ℂ) • swapMatrix9 -
        (2 / 3 : ℂ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, swapMatrix9, Matrix.of_apply, Matrix.one_apply]
  rw [InfoGeometry.Canonical.QutritGellMannFierz.standard_gellMann_fierz i j k l]
  have hkj : (k = j) ↔ (j = k) := eq_comm
  have hlj : (l = j) ↔ (j = l) := eq_comm
  have hlk : (l = k) ↔ (k = l) := eq_comm
  by_cases hil : i = l <;> by_cases hjk : j = k <;>
    by_cases hij : i = j <;> by_cases hkl : k = l <;> by_cases hjl : j = l <;>
    simp [hil, hjk, hij, hkl, hjl, hkj, hlj, hlk]

/-- Parametric 2×2 symmetric fusion recoupling matrix `[[a, b], [b, -a]]`. -/
def recouplingF (a b : ℝ) : Mat2R := !![a, b; b, -a]

/-- `[kernel_verified]` Any unit-circle parameter `a² + b² = 1` gives an involutive
symmetric recoupling matrix `F² = 1, Fᵀ = F`. -/
theorem recoupling_F_involution (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    recouplingF a b * recouplingF a b = 1 ∧ (recouplingF a b)ᵀ = recouplingF a b := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [recouplingF, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [recouplingF, Matrix.transpose_apply]

/-- Concrete Ising anyon 2×2 fusion recoupling matrix `(1 / √2) [[1, 1], [1, -1]]`. -/
def isingRecouplingF : Mat2R := recouplingF (1 / Real.sqrt 2) (1 / Real.sqrt 2)

/-- `[kernel_verified]` The Ising fusion `F`-matrix is a symmetric involution `F² = 1`. -/
theorem isingRecouplingF_involution :
    isingRecouplingF * isingRecouplingF = 1 ∧ isingRecouplingFᵀ = isingRecouplingF := by
  apply recoupling_F_involution
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, hsq]
  norm_num

end FierzAndRecoupling

end InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling

end noncomputable section
