/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.KleinRealOperatorDescent
import InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge
import InfoGeometry.Algebra.KleinBottleParabolicEmbedding
import InfoGeometry.Algebraic.GeneralizedNarainLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Involutive Quotient Descent, Twisted Commutants, and Split Unimodular Lattices

Pure-mathematics formalization for Archetype 7, reusing and extending:
* `InfoGeometry.Topology.KleinRealOperatorDescent` (`invariantFields`, `fieldEquiv`,
  `glidePullback`, `quotientOperator`, `quotientOperator_unique`),
* `InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge` (`ordinaryCommutant`,
  `twistedCommutant`, `twisted_mul_twisted`, `square_mem_ordinary_of_mem_twisted`),
* `InfoGeometry.Algebra.KleinBottleParabolicEmbedding` (`KleinBottleGroup`),
* `InfoGeometry.Algebraic.GeneralizedNarainLattice` (`standardHyperbolicGram`,
  `IsEvenUnimodularGram`, `rank2rSuperGram_isEvenUnimodular`, `even_quadForm_of_evenDiag`).

Main results:
1. **Arithmetic split orthogonal group `SplitOrthogonalZ d`** (`O(d,d;ℤ)` preserving
   `standardHyperbolicGram d`): group structure with explicit inverse `J * Mᵀ * J`,
   determinant `±1`, isometric preservation of the even unimodular quadratic form on
   `Fin (d * 2) → ℤ`, nontrivial swap `hyperbolicSwapZ`, and non-commuting unipotent
   shear `hyperbolicShearZ` for `d ≥ 2`.
2. **Involutive `ℤ/2ℤ` quotient descent & sign-flipping twisted commutants**:
   `glidePullback² = 1`, direct-sum decomposition into `invariantFields` and
   `antiInvariantFields`, unique descent of even operators via `quotientOperator`,
   square descent `D * D` for sign-anticommuting operators (`D * σ = -σ * D`),
   and a concrete `2 × 2` real matrix witness for `twistedCommutant`.
3. **Explicit T16 non-commutativity witnesses** for `Matrix (Fin 2) (Fin 2) ℤ` and
   `Matrix (Fin 2) (Fin 2) ℝ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice

open scoped BigOperators
open Matrix
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge
open InfoGeometry.Topology.KleinRealOperatorDescent

section SplitOrthogonalGroup

private lemma sl21_odd_gram_one_sq :
    InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram 1 *
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Symmetry of the `d`-fold standard hyperbolic Gram matrix `J = U^{⊕ d}`. -/
theorem standard_hyperbolic_gram_symm (d : ℕ) :
    (standardHyperbolicGram d)ᵀ = standardHyperbolicGram d :=
  rank2rSuperGram_symm d (fun _ => 1)

/-- Involutivity `J² = I` of the `d`-fold standard hyperbolic Gram matrix. -/
theorem standard_hyperbolic_gram_sq (d : ℕ) :
    standardHyperbolicGram d * standardHyperbolicGram d = 1 := by
  unfold standardHyperbolicGram rank2rSuperGram
  rw [assembleBlockDiag_mul]
  simp_rw [sl21_odd_gram_one_sq]
  exact assembleBlockDiag_one

/-- Determinant `(-1)^d` and `det² = 1` for `standardHyperbolicGram d`. -/
theorem standard_hyperbolic_gram_det (d : ℕ) :
    (standardHyperbolicGram d).det = (-1 : ℤ) ^ d :=
  rank2rSuperGram_det d (fun _ => 1)

/-- Arithmetic split orthogonal group `O(d, d; ℤ)` preserving `standardHyperbolicGram d`. -/
def SplitOrthogonalZ (d : ℕ) : Type :=
  {M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ //
    Mᵀ * standardHyperbolicGram d * M = standardHyperbolicGram d}

namespace SplitOrthogonalZ

@[ext]
theorem ext {d : ℕ} {g₁ g₂ : SplitOrthogonalZ d} (h : g₁.1 = g₂.1) : g₁ = g₂ :=
  Subtype.ext h

private lemma inv_left_mul {d : ℕ} (M : SplitOrthogonalZ d) :
    (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d) * M.1 = 1 := by
  calc
    (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d) * M.1
        = standardHyperbolicGram d * (M.1ᵀ * standardHyperbolicGram d * M.1) := by
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGram d * standardHyperbolicGram d := by rw [M.2]
    _ = 1 := standard_hyperbolic_gram_sq d

private lemma mul_inv_right {d : ℕ} (M : SplitOrthogonalZ d) :
    M.1 * (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d) = 1 :=
  _root_.mul_eq_one_comm.mp (inv_left_mul M)

private lemma conjugate_gram_eq {d : ℕ} (M : SplitOrthogonalZ d) :
    M.1 * standardHyperbolicGram d * M.1ᵀ = standardHyperbolicGram d := by
  calc
    M.1 * standardHyperbolicGram d * M.1ᵀ
        = (M.1 * standardHyperbolicGram d * M.1ᵀ) *
            (standardHyperbolicGram d * standardHyperbolicGram d) := by
          rw [standard_hyperbolic_gram_sq d, Matrix.mul_one]
    _ = (M.1 * (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d)) *
          standardHyperbolicGram d := by
          simp only [Matrix.mul_assoc]
    _ = 1 * standardHyperbolicGram d := by rw [mul_inv_right M]
    _ = standardHyperbolicGram d := Matrix.one_mul _

private lemma inv_mem {d : ℕ} (M : SplitOrthogonalZ d) :
    (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d)ᵀ *
        standardHyperbolicGram d *
        (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d) =
      standardHyperbolicGram d := by
  calc
    (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d)ᵀ *
        standardHyperbolicGram d *
        (standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d)
        = standardHyperbolicGram d *
            (M.1 * (standardHyperbolicGram d * standardHyperbolicGram d) *
              standardHyperbolicGram d * M.1ᵀ) * standardHyperbolicGram d := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            standard_hyperbolic_gram_symm d]
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGram d *
          (M.1 * standardHyperbolicGram d * M.1ᵀ) * standardHyperbolicGram d := by
          rw [standard_hyperbolic_gram_sq d, Matrix.mul_one]
    _ = standardHyperbolicGram d * standardHyperbolicGram d * standardHyperbolicGram d := by
          rw [conjugate_gram_eq M]
    _ = standardHyperbolicGram d := by
          rw [standard_hyperbolic_gram_sq d, Matrix.one_mul]

instance (d : ℕ) : Group (SplitOrthogonalZ d) where
  one := ⟨1, by simp⟩
  mul M N := ⟨M.1 * N.1, by
    rw [Matrix.transpose_mul]
    calc
      N.1ᵀ * M.1ᵀ * standardHyperbolicGram d * (M.1 * N.1)
          = N.1ᵀ * (M.1ᵀ * standardHyperbolicGram d * M.1) * N.1 := by
            simp only [Matrix.mul_assoc]
      _ = N.1ᵀ * standardHyperbolicGram d * N.1 := by rw [M.2]
      _ = standardHyperbolicGram d := N.2⟩
  inv M := ⟨standardHyperbolicGram d * M.1ᵀ * standardHyperbolicGram d, inv_mem M⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel M := Subtype.ext (inv_left_mul M)

instance (d : ℕ) : Inhabited (SplitOrthogonalZ d) := ⟨1⟩

@[simp] theorem one_val (d : ℕ) : (1 : SplitOrthogonalZ d).1 = 1 := rfl
@[simp] theorem mul_val {d : ℕ} (g₁ g₂ : SplitOrthogonalZ d) : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
@[simp] theorem inv_val {d : ℕ} (g : SplitOrthogonalZ d) :
    (g⁻¹).1 = standardHyperbolicGram d * g.1ᵀ * standardHyperbolicGram d := rfl

end SplitOrthogonalZ

/-- Every element of `O(d, d; ℤ)` is unimodular (`det = ±1`). -/
theorem split_orthogonal_z_det (d : ℕ) (g : SplitOrthogonalZ d) :
    g.1.det = 1 ∨ g.1.det = -1 := by
  have hunit : IsUnit g.1.det := by
    refine ⟨⟨g.1.det, (g⁻¹).1.det, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.det_mul, ← SplitOrthogonalZ.mul_val, mul_inv_cancel,
        SplitOrthogonalZ.one_val, Matrix.det_one]
    · rw [← Matrix.det_mul, ← SplitOrthogonalZ.mul_val, inv_mul_cancel,
        SplitOrthogonalZ.one_val, Matrix.det_one]
  exact Int.isUnit_iff.mp hunit

/-- Every `g : SplitOrthogonalZ d` acts isometrically on the lattice `Fin (d * 2) → ℤ`
for the hyperbolic bilinear pairing `u ⬝ᵥ standardHyperbolicGram d *ᵥ v`. -/
theorem split_orthogonal_z_preserves_pairing (d : ℕ) (g : SplitOrthogonalZ d)
    (u v : Fin (d * 2) → ℤ) :
    dotProduct (g.1 *ᵥ u) (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v)) =
      dotProduct u (standardHyperbolicGram d *ᵥ v) := by
  calc
    dotProduct (g.1 *ᵥ u) (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v))
        = dotProduct (u ᵥ* g.1ᵀ) (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct u (g.1ᵀ *ᵥ (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v))) :=
          (Matrix.dotProduct_mulVec u g.1ᵀ (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v))).symm
    _ = dotProduct u ((g.1ᵀ * standardHyperbolicGram d * g.1) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (standardHyperbolicGram d *ᵥ v) := by rw [g.2]

/-- Every `g : SplitOrthogonalZ d` preserves the evenness of the quadratic form on `Γ^{d,d}`. -/
theorem split_orthogonal_z_preserves_even_quad_form (d : ℕ) (g : SplitOrthogonalZ d)
    (v : Fin (d * 2) → ℤ) :
    (2 : ℤ) ∣ dotProduct (g.1 *ᵥ v) (standardHyperbolicGram d *ᵥ (g.1 *ᵥ v)) := by
  rw [split_orthogonal_z_preserves_pairing]
  exact rank2rSuperGram_quadForm_even d (fun _ => 1) v

/-- Non-diagonal swap reflection in `O(d, d; ℤ)` given by `standardHyperbolicGram d`. -/
def hyperbolicSwapZ (d : ℕ) : SplitOrthogonalZ d :=
  ⟨standardHyperbolicGram d, by
    rw [standard_hyperbolic_gram_symm d, standard_hyperbolic_gram_sq d, Matrix.one_mul]⟩

theorem hyperbolic_swap_z_ne_one {d : ℕ} (hd : 1 ≤ d) : hyperbolicSwapZ d ≠ 1 := by
  intro h
  have hmat := congrArg Subtype.val h
  let i₀ : Fin (d * 2) := blockFinEquiv d 2 (0, ⟨0, hd⟩)
  let j₀ : Fin (d * 2) := blockFinEquiv d 2 (1, ⟨0, hd⟩)
  have hij : i₀ ≠ j₀ := by
    intro heq
    have hpair := (blockFinEquiv d 2).injective heq
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst hpair
    exact absurd h01 (by decide)
  have h01 := congrArg (fun M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ => M i₀ j₀) hmat
  have hJ : (hyperbolicSwapZ d).1 i₀ j₀ = 1 := by
    change standardHyperbolicGram d i₀ j₀ = 1
    unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_eq]
    simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
  have h1 : (1 : SplitOrthogonalZ d).1 i₀ j₀ = 0 :=
    Matrix.one_apply_ne hij
  rw [hJ, h1] at h01
  exact one_ne_zero h01

private def shearIdx {d : ℕ} (d_ge : 2 ≤ d) (a : Fin 2) (k : Fin 2) : Fin (d * 2) :=
  blockFinEquiv d 2 (a, ⟨k.val, by omega⟩)

private lemma shear_idx_inj {d : ℕ} {d_ge : 2 ≤ d} {a₁ a₂ k₁ k₂ : Fin 2}
    (h : shearIdx d_ge a₁ k₁ = shearIdx d_ge a₂ k₂) : a₁ = a₂ ∧ k₁ = k₂ := by
  have hp := (blockFinEquiv d 2).injective h
  refine ⟨congrArg Prod.fst hp, ?_⟩
  ext
  exact congrArg (Fin.val ∘ Prod.snd) hp

private lemma standard_hyperbolic_gram_mul_single {d : ℕ} (d_ge : 2 ≤ d)
    (a b : Fin 2) (k₁ k₂ : Fin 2) :
    standardHyperbolicGram d * Matrix.single (shearIdx d_ge a k₁) (shearIdx d_ge b k₂) (1 : ℤ) =
      Matrix.single (shearIdx d_ge (a + 1) k₁) (shearIdx d_ge b k₂) (1 : ℤ) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.single_apply]
  by_cases hv : shearIdx d_ge b k₂ = v
  · subst hv
    rw [Finset.sum_eq_single (shearIdx d_ge a k₁)]
    · simp only [Matrix.single_apply_same, mul_one]
      by_cases hu : shearIdx d_ge (a + 1) k₁ = u
      · subst hu
        simp only [and_self, ↓reduceIte]
        unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag shearIdx
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_eq]
        fin_cases a <;>
          simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
            InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
      · simp only [hu, false_and, ↓reduceIte]
        rcases hpu : (blockFinEquiv d 2).symm u with ⟨au, ku⟩
        have hu_eq : u = blockFinEquiv d 2 (au, ku) := by
          rw [← hpu, Equiv.apply_symm_apply]
        unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, hpu, shearIdx,
          Equiv.symm_apply_apply]
        by_cases hku : ku = ⟨k₁.val, by omega⟩
        · rw [hku, Matrix.blockDiagonal_apply_eq]
          have hau : au ≠ a + 1 := by
            intro h
            apply hu
            rw [hu_eq, h, hku]
            rfl
          fin_cases a <;> fin_cases au
          · simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
              InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2, *]
          · exfalso; apply hau; rfl
          · exfalso; apply hau; rfl
          · simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
              InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2, *]
        · rw [Matrix.blockDiagonal_apply_ne _ _ _ hku]
    · intro w _ hw
      simp [hw.symm]
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  · simp only [hv, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [hv]

private lemma single_mul_standard_hyperbolic_gram {d : ℕ} (d_ge : 2 ≤ d)
    (a b : Fin 2) (k₁ k₂ : Fin 2) :
    Matrix.single (shearIdx d_ge a k₁) (shearIdx d_ge b k₂) (1 : ℤ) * standardHyperbolicGram d =
      Matrix.single (shearIdx d_ge a k₁) (shearIdx d_ge (b + 1) k₂) (1 : ℤ) := by
  have h := congrArg Matrix.transpose (standard_hyperbolic_gram_mul_single d_ge b a k₂ k₁)
  rw [Matrix.transpose_mul, Matrix.transpose_single, Matrix.transpose_single,
    standard_hyperbolic_gram_symm d] at h
  exact h

/-- Unipotent block shear in `O(d, d; ℤ)` for `d ≥ 2`:
`x₀ ↦ x₀ + x₁`, `y₁ ↦ y₁ - y₀`, fixing all other coordinates. -/
def hyperbolicShearZ (d : ℕ) (hd : 2 ≤ d) : SplitOrthogonalZ d :=
  let E₁ := Matrix.single (shearIdx hd 0 0) (shearIdx hd 0 1) (1 : ℤ)
  let E₂ := Matrix.single (shearIdx hd 1 1) (shearIdx hd 1 0) (1 : ℤ)
  ⟨1 + E₁ - E₂, by
    have hE₁ : standardHyperbolicGram d * E₁ =
        Matrix.single (shearIdx hd 1 0) (shearIdx hd 0 1) (1 : ℤ) :=
      standard_hyperbolic_gram_mul_single hd 0 0 0 1
    have hE₂t : E₂ᵀ * standardHyperbolicGram d =
        Matrix.single (shearIdx hd 1 0) (shearIdx hd 0 1) (1 : ℤ) := by
      rw [Matrix.transpose_single]
      exact single_mul_standard_hyperbolic_gram hd 1 1 0 1
    have hE₂ : standardHyperbolicGram d * E₂ =
        Matrix.single (shearIdx hd 0 1) (shearIdx hd 1 0) (1 : ℤ) :=
      standard_hyperbolic_gram_mul_single hd 1 1 1 0
    have hE₁t : E₁ᵀ * standardHyperbolicGram d =
        Matrix.single (shearIdx hd 0 1) (shearIdx hd 1 0) (1 : ℤ) := by
      rw [Matrix.transpose_single]
      exact single_mul_standard_hyperbolic_gram hd 0 0 1 0
    have h11 : E₁ᵀ * standardHyperbolicGram d * E₁ = 0 := by
      rw [hE₁t]
      apply Matrix.single_mul_single_of_ne
      intro h
      exact absurd (shear_idx_inj h).1 (by decide)
    have h12 : E₁ᵀ * standardHyperbolicGram d * E₂ = 0 := by
      rw [hE₁t]
      apply Matrix.single_mul_single_of_ne
      intro h
      exact absurd (shear_idx_inj h).2 (by decide)
    have h21 : E₂ᵀ * standardHyperbolicGram d * E₁ = 0 := by
      rw [hE₂t]
      apply Matrix.single_mul_single_of_ne
      intro h
      exact absurd (shear_idx_inj h).2 (by decide)
    have h22 : E₂ᵀ * standardHyperbolicGram d * E₂ = 0 := by
      rw [hE₂t]
      apply Matrix.single_mul_single_of_ne
      intro h
      exact absurd (shear_idx_inj h).1 (by decide)
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    calc
      (1 + E₁ᵀ - E₂ᵀ) * standardHyperbolicGram d * (1 + E₁ - E₂)
          = standardHyperbolicGram d +
              (standardHyperbolicGram d * E₁ - E₂ᵀ * standardHyperbolicGram d) +
              (E₁ᵀ * standardHyperbolicGram d - standardHyperbolicGram d * E₂) +
              (E₁ᵀ * standardHyperbolicGram d * E₁ - E₁ᵀ * standardHyperbolicGram d * E₂ -
                E₂ᵀ * standardHyperbolicGram d * E₁ + E₂ᵀ * standardHyperbolicGram d * E₂) := by
            noncomm_ring
      _ = standardHyperbolicGram d := by
            rw [h11, h12, h21, h22, hE₁, hE₂t, sub_self, hE₁t, hE₂, sub_self]
            simp⟩

/-- Non-commutativity in `O(d, d; ℤ)` for all `d ≥ 2`: `hyperbolicShearZ` and
`hyperbolicSwapZ` do not commute. -/
theorem hyperbolic_shear_z_noncomm (d : ℕ) (hd : 2 ≤ d) :
    hyperbolicShearZ d hd * hyperbolicSwapZ d ≠
      hyperbolicSwapZ d * hyperbolicShearZ d hd := by
  intro h
  have hmat := congrArg Subtype.val h
  have h01 := congrArg (fun M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ =>
    M (shearIdx hd 0 0) (shearIdx hd 1 1)) hmat
  let E₁ := Matrix.single (shearIdx hd 0 0) (shearIdx hd 0 1) (1 : ℤ)
  let E₂ := Matrix.single (shearIdx hd 1 1) (shearIdx hd 1 0) (1 : ℤ)
  have hJE₁ : standardHyperbolicGram d * E₁ =
      Matrix.single (shearIdx hd 1 0) (shearIdx hd 0 1) (1 : ℤ) :=
    standard_hyperbolic_gram_mul_single hd 0 0 0 1
  have hJE₂ : standardHyperbolicGram d * E₂ =
      Matrix.single (shearIdx hd 0 1) (shearIdx hd 1 0) (1 : ℤ) :=
    standard_hyperbolic_gram_mul_single hd 1 1 1 0
  have hE₁J : E₁ * standardHyperbolicGram d =
      Matrix.single (shearIdx hd 0 0) (shearIdx hd 1 1) (1 : ℤ) :=
    single_mul_standard_hyperbolic_gram hd 0 0 0 1
  have hE₂J : E₂ * standardHyperbolicGram d =
      Matrix.single (shearIdx hd 1 1) (shearIdx hd 0 0) (1 : ℤ) :=
    single_mul_standard_hyperbolic_gram hd 1 1 1 0
  have hL : (hyperbolicShearZ d hd * hyperbolicSwapZ d).1 =
      standardHyperbolicGram d + E₁ * standardHyperbolicGram d - E₂ * standardHyperbolicGram d := by
    change (1 + E₁ - E₂) * standardHyperbolicGram d = _
    noncomm_ring
  have hR : (hyperbolicSwapZ d * hyperbolicShearZ d hd).1 =
      standardHyperbolicGram d + standardHyperbolicGram d * E₁ - standardHyperbolicGram d * E₂ := by
    change standardHyperbolicGram d * (1 + E₁ - E₂) = _
    noncomm_ring
  rw [hL, hR, hE₁J, hE₂J, hJE₁, hJE₂] at h01
  have hJ0 : standardHyperbolicGram d (shearIdx hd 0 0) (shearIdx hd 1 1) = 0 := by
    unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag shearIdx
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact Matrix.blockDiagonal_apply_ne _ _ _ (by
      intro hfin
      have hv := congrArg Fin.val hfin
      simp at hv)
  have hne1 : shearIdx hd 1 1 ≠ shearIdx hd 0 0 := fun heq =>
    absurd (shear_idx_inj heq).1 (by decide)
  have hne2 : shearIdx hd 1 0 ≠ shearIdx hd 0 0 := fun heq =>
    absurd (shear_idx_inj heq).1 (by decide)
  have hne3 : shearIdx hd 0 1 ≠ shearIdx hd 0 0 := fun heq =>
    absurd (shear_idx_inj heq).2 (by decide)
  simp only [Matrix.sub_apply, Matrix.add_apply, hJ0, zero_add, Matrix.single_apply] at h01
  simp [hne1, hne2, hne3] at h01

end SplitOrthogonalGroup

section InvolutiveQuotientDescent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open KleinBrillouinBase KleinBottleOrbitQuotient

/-- The glide pullback on `BrillouinTorus → V` is an involution (`σ² = 1`). -/
theorem glide_pullback_sq :
    (glidePullback (V := V)) * glidePullback = 1 := by
  ext f p
  change f (torusGlide (torusGlide p)) = f p
  rw [torusGlide_involutive p]

/-- Submodule of glide-anti-invariant fields `{f | ∀ p, f (torusGlide p) = -f p}`. -/
def antiInvariantFields (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ (BrillouinTorus → V) where
  carrier := {field | ∀ point, field (torusGlide point) = -field point}
  zero_mem' := fun _ => by simp
  add_mem' hf hg point := by simp [hf point, hg point]; abel
  smul_mem' c f hf point := by simp [hf point]

theorem inv_anti_inv_inter_bot :
    (invariantFields (V := V)) ⊓ (antiInvariantFields V) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rcases hf with ⟨hf_pos, hf_neg⟩
  rw [Submodule.mem_bot]
  funext point
  have h2 : (2 : ℝ) • f point = 0 := by
    have h1 := hf_pos point
    have h2' := hf_neg point
    have hsum : f point + f point = 0 := by
      calc f point + f point = f (torusGlide point) + f point := by rw [h1]
        _ = -f point + f point := by rw [h2']
        _ = 0 := neg_add_cancel _
    rwa [← two_smul ℝ] at hsum
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem inv_anti_inv_sup_top :
    (invariantFields (V := V)) ⊔ (antiInvariantFields V) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let fPlus : BrillouinTorus → V := fun p => (1 / 2 : ℝ) • (f p + f (torusGlide p))
  let fMinus : BrillouinTorus → V := fun p => (1 / 2 : ℝ) • (f p - f (torusGlide p))
  have hfPlus : fPlus ∈ invariantFields (V := V) := by
    intro p
    dsimp [fPlus]
    rw [torusGlide_involutive p, add_comm]
  have hfMinus : fMinus ∈ antiInvariantFields V := by
    intro p
    dsimp [fMinus]
    rw [torusGlide_involutive p, ← smul_neg, neg_sub]
  have hsum : fPlus + fMinus = f := by
    funext p
    dsimp [fPlus, fMinus]
    rw [← smul_add, show (f p + f (torusGlide p)) + (f p - f (torusGlide p)) =
      (2 : ℝ) • f p by rw [two_smul]; abel, smul_smul]
    norm_num
  rw [← hsum]
  exact Submodule.add_mem_sup hfPlus hfMinus

/-- Membership in `ordinaryCommutant {glidePullback}` is equivalent to commuting with
`glidePullback`, and every such operator descends uniquely to `KleinBrillouinQuotient → V`. -/
theorem even_operator_descends_uniquely
    (D : Module.End ℝ (BrillouinTorus → V))
    (hD : D ∈ ordinaryCommutant ({glidePullback} : Set (Module.End ℝ (BrillouinTorus → V)))) :
    (∀ field : invariantFields (V := V), D field ∈ invariantFields) ∧
    (∃! Q : Module.End ℝ (KleinBrillouinQuotient → V),
      ∀ field point, Q field (quotientMap point) =
        D (fun representative => field (quotientMap representative)) point) := by
  have hComm : Commute D glidePullback := hD glidePullback (Set.mem_singleton glidePullback)
  have hPres : ∀ field : invariantFields (V := V), D field ∈ invariantFields :=
    commuting_preserves_invariants D hComm
  refine ⟨hPres, quotientOperator D hPres, ?_, ?_⟩
  · intro field point
    exact quotientOperator_apply D hPres field point
  · intro Q hQ
    exact quotientOperator_unique D hPres Q hQ

/-- Any sign-flipping operator (`D * σ = -(σ * D)`) sends glide-invariant fields to
glide-anti-invariant fields and vice versa. -/
theorem odd_operator_swaps_invariant_anti_invariant
    (D : Module.End ℝ (BrillouinTorus → V))
    (hD : D * glidePullback = -(glidePullback * D)) :
    (∀ field : invariantFields (V := V), D field ∈ antiInvariantFields V) ∧
    (∀ field : antiInvariantFields V, D field ∈ invariantFields (V := V)) := by
  constructor
  · intro field point
    have hfix : glidePullback (field : BrillouinTorus → V) = field := funext field.2
    have happly := congrFun (LinearMap.congr_fun hD (field : BrillouinTorus → V)) point
    change D (glidePullback field) point = -((glidePullback (D field)) point) at happly
    rw [hfix] at happly
    change D field (torusGlide point) = -(D field point)
    have happly' : D field point = -D field (torusGlide point) := happly
    calc
      D field (torusGlide point) = -(-D field (torusGlide point)) := (neg_neg _).symm
      _ = -(D field point) := by rw [← happly']
  · intro field point
    have hanti : glidePullback (field : BrillouinTorus → V) = -field := funext field.2
    have happly := congrFun (LinearMap.congr_fun hD (field : BrillouinTorus → V)) point
    change D (glidePullback field) point = -((glidePullback (D field)) point) at happly
    rw [hanti, map_neg] at happly
    change -(D field point) = -(D field (torusGlide point)) at happly
    exact (neg_inj.mp happly).symm

/-- The square `D * D` of any sign-flipping operator (`D * σ = -(σ * D)`) belongs to
`ordinaryCommutant {glidePullback}`, preserves `invariantFields`, and descends uniquely to
`quotientOperator (D * D)` on `KleinBrillouinQuotient → V`. -/
theorem odd_operator_sq_descends_uniquely
    (D : Module.End ℝ (BrillouinTorus → V))
    (hD : D * glidePullback = -(glidePullback * D)) :
    D * D ∈ ordinaryCommutant ({glidePullback} : Set (Module.End ℝ (BrillouinTorus → V))) ∧
    (∀ field : invariantFields (V := V), (D * D) field ∈ invariantFields) ∧
    (∃! Q : Module.End ℝ (KleinBrillouinQuotient → V),
      ∀ field point, Q field (quotientMap point) =
        (D * D) (fun representative => field (quotientMap representative)) point) := by
  have hOrd : D * D ∈ ordinaryCommutant ({glidePullback} : Set _) := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    apply LinearMap.ext
    intro f
    have happly : ∀ g, D (glidePullback g) = -(glidePullback (D g)) :=
      fun g => LinearMap.congr_fun hD g
    change D (D (glidePullback f)) = glidePullback (D (D f))
    rw [happly f, map_neg, happly (D f), neg_neg]
  obtain ⟨hPres, hUniq⟩ := even_operator_descends_uniquely (D * D) hOrd
  exact ⟨hOrd, hPres, hUniq⟩

/-- General twisted-commutant square descent for any ring automorphism `α : R ≃+* R`
reversing a generator `a` (`α a = -a`):
every `x ∈ twistedCommutant {a} α` satisfies `x * a = -(a * x)` and `x * x ∈ ordinaryCommutant {a}`. -/
theorem twisted_commutant_sign_flip_sq_mem_ordinary
    {R : Type*} [Ring R] (α : R ≃+* R)
    (a : R) (ha : α a = -a) {x : R}
    (hx : x ∈ twistedCommutant ({a} : Set R) α) :
    x * a = -(a * x) ∧ x * x ∈ ordinaryCommutant ({a} : Set R) := by
  have hflip : x * a = -(a * x) := by
    have h := hx a (Set.mem_singleton a)
    rw [ha, neg_mul] at h
    exact h
  have hsq : x * x ∈ ordinaryCommutant ({a} : Set R) := by
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rw [hb]
    calc
      (x * x) * a = x * (x * a) := mul_assoc _ _ _
      _ = x * (-(a * x)) := by rw [hflip]
      _ = -((x * a) * x) := by rw [mul_neg, mul_assoc]
      _ = -((-(a * x)) * x) := by rw [hflip]
      _ = a * (x * x) := by rw [neg_mul, neg_neg, mul_assoc]
  exact ⟨hflip, hsq⟩

/-- Concrete `2 × 2` real matrix realization of `twistedCommutant` sign-flip descent:
`σ = !![0, 1; 1, 0]`, grading conjugation `α(X) = D * X * D` where `D = !![1, 0; 0, -1]`,
so `α σ = -σ`, `D ∈ twistedCommutant {σ} α`, and `D * D ∈ ordinaryCommutant {σ}`. -/
theorem mat2_twisted_sign_flip_witness :
    let σ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    D * D = 1 ∧ D * σ = -(σ * D) ∧ D * D ∈ ordinaryCommutant ({σ} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro σ D
  have hD2 : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hAnti : D * σ = -(σ * D) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, σ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hD2, hAnti, ?_⟩
  intro a ha
  rcases Set.mem_singleton_iff.mp ha with rfl
  rw [hD2, one_mul, mul_one]

end InvolutiveQuotientDescent

section T16MatrixWitnesses

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end T16MatrixWitnesses

#print axioms standard_hyperbolic_gram_sq
#print axioms SplitOrthogonalZ.ext
#print axioms split_orthogonal_z_det
#print axioms split_orthogonal_z_preserves_pairing
#print axioms split_orthogonal_z_preserves_even_quad_form
#print axioms hyperbolic_swap_z_ne_one
#print axioms hyperbolic_shear_z_noncomm
#print axioms glide_pullback_sq
#print axioms inv_anti_inv_inter_bot
#print axioms inv_anti_inv_sup_top
#print axioms even_operator_descends_uniquely
#print axioms odd_operator_swaps_invariant_anti_invariant
#print axioms odd_operator_sq_descends_uniquely
#print axioms twisted_commutant_sign_flip_sq_mem_ordinary
#print axioms mat2_twisted_sign_flip_witness
#print axioms mat2_int_noncomm
#print axioms mat2_real_noncomm

end InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
