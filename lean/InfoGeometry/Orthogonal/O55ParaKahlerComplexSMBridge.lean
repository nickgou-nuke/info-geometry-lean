/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Orthogonal.O55CartanClassification
import InfoGeometry.Orthogonal.O55RealWittForm
import InfoGeometry.Orthogonal.O55WittRootRepresentation
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
import InfoGeometry.Algebra.Clifford55GaugeSubalgebraBridge
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Para-Kähler 3-Grading of $\mathfrak{so}(5,5)$, Standard Model Complexification, and Cartan Split $\mathfrak{so}(5)\oplus\mathfrak{so}(5)$

This module formalizes three structural decompositions of $\mathfrak{so}(5,5)$:
1. **Para-Kähler / Witt 3-grading** $\mathfrak{so}(5,5) = \mathfrak{g}_{-1} \oplus \mathfrak{g}_0 \oplus \mathfrak{g}_{+1}$
   ($\mathbf{10}^* \oplus \mathbf{25} \oplus \mathbf{10}$), proving exact bracket grading
   `⁅g_i, g_j⁆ ⊆ g_{i+j}` (`g_{±2} = 0`), `Module.finrank ℝ` (`10 + 25 + 10 = 45`),
   and the Lie algebra isomorphism `g0EquivGl5 : g0LieSubalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ`
   together with `gl(5,ℝ) = sl(5,ℝ) ⊕ ℝ` (`24 + 1 = 25`), transported to `so55Mat55` and
   `BivectorLie Q55`.
2. **Exact Standard Model Complexification Theorem**:
   - Real-slice obstruction (bridged to `Clifford55GaugeSubalgebraBridge`): the `(1,1)` weak
     sector `e2 * so(5,5) * e2 ≃ so(1,1)` is abelian of real dimension `1`, obstructing any
     injective linear/Lie map from compact `su(2)` (`finrank = 3`, non-abelian).
   - Complexification embedding: `(sl(5,ℝ) ⊕ ℝ) ⊗[ℝ] ℂ ≃ gl(5,ℂ)` receives an explicit injective
     real Lie algebra embedding `smEmbedGl5C : su(3) × su(2) × ℝ →ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℂ`
     (landing in `su(5) ≤ sl(5,ℂ)`) via the Georgi–Glashow `3 + 2` block realization with
     traceless hypercharge `Y = diag(-1/3, -1/3, -1/3, 1/2, 1/2)`.
3. **Cartan Split** $\mathfrak{so}(5,5) = \mathfrak{k} \oplus \mathfrak{p}$ with
   $\mathfrak{k} = \mathfrak{so}(5) \oplus \mathfrak{so}(5)$ (`finrank = 20`, bridging
   `O55CartanClassification.so55EvenSubalgebra`) and $\dim \mathfrak{p} = 25$, proving
   `[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`, and `20 + 25 = 45`, plus T16 witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Orthogonal.O55ParaKahlerComplexSMBridge

open scoped BigOperators Matrix TensorProduct
open InfoGeometry.Orthogonal.O55D5
open InfoGeometry.Orthogonal.O55Witt
open InfoGeometry.Orthogonal.O55Real
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Algebra.Clifford55GaugeSubalgebra
open SplitOctonionTKK55Blocks

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Section 1: Witt 3-Grading `g_{-1} ⊕ g_0 ⊕ g_{+1}` (`10* ⊕ 25 ⊕ 10`) and `gl(5,ℝ)` -/

/-- Block constructor on `RealMat10` (`Matrix (Fin 2 × Fin 5) (Fin 2 × Fin 5) ℝ`)
from four `5 × 5` real blocks `(A, B, C, D)`. -/
def wittBlock (A B C D : Matrix (Fin 5) (Fin 5) ℝ) : RealMat10 :=
  fun p q =>
    match p.1, q.1 with
    | 0, 0 => A p.2 q.2
    | 0, 1 => B p.2 q.2
    | 1, 0 => C p.2 q.2
    | 1, 1 => D p.2 q.2

def wittBlk00 (X : RealMat10) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X (0, i) (0, j)
def wittBlk01 (X : RealMat10) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X (0, i) (1, j)
def wittBlk10 (X : RealMat10) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X (1, i) (0, j)
def wittBlk11 (X : RealMat10) : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X (1, i) (1, j)

lemma wittBlock_eta (X : RealMat10) :
    wittBlock (wittBlk00 X) (wittBlk01 X) (wittBlk10 X) (wittBlk11 X) = X := by
  ext ⟨s1, i⟩ ⟨s2, j⟩
  fin_cases s1 <;> fin_cases s2 <;> rfl

@[simp] lemma wittBlock_zero : wittBlock 0 0 0 0 = 0 := by
  ext ⟨s1, i⟩ ⟨s2, j⟩; fin_cases s1 <;> fin_cases s2 <;> rfl

lemma wittBlock_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 5) (Fin 5) ℝ) :
    wittBlock A₁ B₁ C₁ D₁ + wittBlock A₂ B₂ C₂ D₂ =
      wittBlock (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext ⟨s1, i⟩ ⟨s2, j⟩; fin_cases s1 <;> fin_cases s2 <;> rfl

lemma wittBlock_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 5) (Fin 5) ℝ) :
    wittBlock A₁ B₁ C₁ D₁ - wittBlock A₂ B₂ C₂ D₂ =
      wittBlock (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext ⟨s1, i⟩ ⟨s2, j⟩; fin_cases s1 <;> fin_cases s2 <;> rfl

lemma wittBlock_smul (r : ℝ) (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    r • wittBlock A B C D = wittBlock (r • A) (r • B) (r • C) (r • D) := by
  ext ⟨s1, i⟩ ⟨s2, j⟩; fin_cases s1 <;> fin_cases s2 <;> rfl

lemma wittBlock_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 5) (Fin 5) ℝ) :
    wittBlock A₁ B₁ C₁ D₁ * wittBlock A₂ B₂ C₂ D₂ =
      wittBlock (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
                (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext ⟨s1, i⟩ ⟨s2, j⟩
  fin_cases s1 <;> fin_cases s2 <;>
    simp [wittBlock, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma realWittAdjoint_wittBlock (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    realWittAdjoint (wittBlock A B C D) = wittBlock Dᵀ Bᵀ Cᵀ Aᵀ := by
  ext ⟨s1, i⟩ ⟨s2, j⟩
  fin_cases s1 <;> fin_cases s2 <;>
    simp [realWittAdjoint, wittBlock, flipIndex, flipSide]

theorem mem_realSplitO55Lie_iff_blocks (X : RealMat10) :
    X ∈ realSplitO55Lie ↔
      wittBlk11 X = -(wittBlk00 X)ᵀ ∧ (wittBlk01 X)ᵀ = -(wittBlk01 X) ∧
      (wittBlk10 X)ᵀ = -(wittBlk10 X) := by
  change realWittAdjoint X = -X ↔ _
  conv_lhs => rw [← wittBlock_eta X, realWittAdjoint_wittBlock]
  rw [show -wittBlock (wittBlk00 X) (wittBlk01 X) (wittBlk10 X) (wittBlk11 X) =
      wittBlock (-(wittBlk00 X)) (-(wittBlk01 X)) (-(wittBlk10 X)) (-(wittBlk11 X)) by
    ext ⟨s1, i⟩ ⟨s2, j⟩; fin_cases s1 <;> fin_cases s2 <;> rfl]
  constructor
  · intro h
    have h11 : (wittBlk11 X)ᵀ = -wittBlk00 X := by
      ext i j; exact congrFun (congrFun h (0, i)) (0, j)
    have h01 : (wittBlk01 X)ᵀ = -wittBlk01 X := by
      ext i j; exact congrFun (congrFun h (0, i)) (1, j)
    have h10 : (wittBlk10 X)ᵀ = -wittBlk10 X := by
      ext i j; exact congrFun (congrFun h (1, i)) (0, j)
    refine ⟨?_, h01, h10⟩
    have := congrArg Matrix.transpose h11
    simpa [Matrix.transpose_neg, Matrix.transpose_transpose] using this
  · rintro ⟨h11, h01, h10⟩
    ext ⟨s1, i⟩ ⟨s2, j⟩
    fin_cases s1 <;> fin_cases s2
    · have := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M j i) h11
      simpa [wittBlock, Matrix.transpose_apply] using this
    · exact congrFun (congrFun h01 i) j
    · exact congrFun (congrFun h10 i) j
    · have h := congrFun (congrFun h11 i) j
      simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
      simp only [wittBlock, Matrix.neg_apply, Matrix.transpose_apply]
      rw [h, neg_neg]

/-- The Witt Euler grading operator `H_witt = (1/2) * diag(1,...,1,-1,...,-1)` in `realSplitO55Lie`. -/
def wittGradingElem : realSplitO55Lie :=
  ⟨(1 / 2 : ℝ) • realCartanMatrix (fun _ => 1), by
    change realWittAdjoint ((1 / 2 : ℝ) • realCartanMatrix (fun _ => 1)) =
      -((1 / 2 : ℝ) • realCartanMatrix (fun _ => 1))
    rw [realWittAdjoint_smul, realWittAdjoint_cartanMatrix, smul_neg]⟩

lemma wittGradingElem_eq_wittBlock :
    (wittGradingElem : RealMat10) =
      wittBlock ((1 / 2 : ℝ) • 1) 0 0 (-(1 / 2 : ℝ) • 1) := by
  ext ⟨s1, i⟩ ⟨s2, j⟩
  fin_cases s1 <;> fin_cases s2 <;>
    by_cases hij : i = j <;>
    simp [wittGradingElem, wittBlock, realCartanMatrix, realIndexWeight, hij]

private lemma wittBlk00_add (A B : RealMat10) : wittBlk00 (A + B) = wittBlk00 A + wittBlk00 B := rfl
private lemma wittBlk00_smul (r : ℝ) (A : RealMat10) : wittBlk00 (r • A) = r • wittBlk00 A := rfl
private lemma wittBlk01_add (A B : RealMat10) : wittBlk01 (A + B) = wittBlk01 A + wittBlk01 B := rfl
private lemma wittBlk01_smul (r : ℝ) (A : RealMat10) : wittBlk01 (r • A) = r • wittBlk01 A := rfl
private lemma wittBlk10_add (A B : RealMat10) : wittBlk10 (A + B) = wittBlk10 A + wittBlk10 B := rfl
private lemma wittBlk10_smul (r : ℝ) (A : RealMat10) : wittBlk10 (r • A) = r • wittBlk10 A := rfl
private lemma wittBlk11_add (A B : RealMat10) : wittBlk11 (A + B) = wittBlk11 A + wittBlk11 B := rfl
private lemma wittBlk11_smul (r : ℝ) (A : RealMat10) : wittBlk11 (r • A) = r • wittBlk11 A := rfl
private lemma wittBlk00_wittBlock (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    wittBlk00 (wittBlock A B C D) = A := by ext i j; rfl

/-- Grade `-1` subspace `g_{-1} ⊂ realSplitO55Lie` (`10*`, lower-left `so(5)` block). -/
def gM1Submodule : Submodule ℝ realSplitO55Lie where
  carrier := { X | wittBlk00 X.1 = 0 ∧ wittBlk01 X.1 = 0 ∧ wittBlk11 X.1 = 0 }
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {X Y} hX hY :=
    ⟨by change wittBlk00 (X.1 + Y.1) = 0; rw [wittBlk00_add, hX.1, hY.1, add_zero],
     by change wittBlk01 (X.1 + Y.1) = 0; rw [wittBlk01_add, hX.2.1, hY.2.1, add_zero],
     by change wittBlk11 (X.1 + Y.1) = 0; rw [wittBlk11_add, hX.2.2, hY.2.2, add_zero]⟩
  smul_mem' r {X} hX :=
    ⟨by change wittBlk00 (r • X.1) = 0; rw [wittBlk00_smul, hX.1, smul_zero],
     by change wittBlk01 (r • X.1) = 0; rw [wittBlk01_smul, hX.2.1, smul_zero],
     by change wittBlk11 (r • X.1) = 0; rw [wittBlk11_smul, hX.2.2, smul_zero]⟩

/-- Grade `0` Levi Lie subalgebra `g_0 ≤ realSplitO55Lie` (`gl(5,ℝ)`). -/
def g0LieSubalgebra : LieSubalgebra ℝ realSplitO55Lie where
  carrier := { X | wittBlk01 X.1 = 0 ∧ wittBlk10 X.1 = 0 }
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {X Y} hX hY :=
    ⟨by change wittBlk01 (X.1 + Y.1) = 0; rw [wittBlk01_add, hX.1, hY.1, add_zero],
     by change wittBlk10 (X.1 + Y.1) = 0; rw [wittBlk10_add, hX.2, hY.2, add_zero]⟩
  smul_mem' r {X} hX :=
    ⟨by change wittBlk01 (r • X.1) = 0; rw [wittBlk01_smul, hX.1, smul_zero],
     by change wittBlk10 (r • X.1) = 0; rw [wittBlk10_smul, hX.2, smul_zero]⟩
  lie_mem' {X Y} hX hY := by
    have hXeta : X.1 = wittBlock (wittBlk00 X.1) 0 0 (wittBlk11 X.1) := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2]
    have hYeta : Y.1 = wittBlock (wittBlk00 Y.1) 0 0 (wittBlk11 Y.1) := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2]
    change wittBlk01 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧ wittBlk10 (X.1 * Y.1 - Y.1 * X.1) = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    constructor <;> ext i j <;> simp [wittBlk01, wittBlk10, wittBlock]

/-- Grade `+1` subspace `g_{+1} ⊂ realSplitO55Lie` (`10`, upper-right `so(5)` block). -/
def gP1Submodule : Submodule ℝ realSplitO55Lie where
  carrier := { X | wittBlk00 X.1 = 0 ∧ wittBlk10 X.1 = 0 ∧ wittBlk11 X.1 = 0 }
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {X Y} hX hY :=
    ⟨by change wittBlk00 (X.1 + Y.1) = 0; rw [wittBlk00_add, hX.1, hY.1, add_zero],
     by change wittBlk10 (X.1 + Y.1) = 0; rw [wittBlk10_add, hX.2.1, hY.2.1, add_zero],
     by change wittBlk11 (X.1 + Y.1) = 0; rw [wittBlk11_add, hX.2.2, hY.2.2, add_zero]⟩
  smul_mem' r {X} hX :=
    ⟨by change wittBlk00 (r • X.1) = 0; rw [wittBlk00_smul, hX.1, smul_zero],
     by change wittBlk10 (r • X.1) = 0; rw [wittBlk10_smul, hX.2.1, smul_zero],
     by change wittBlk11 (r • X.1) = 0; rw [wittBlk11_smul, hX.2.2, smul_zero]⟩

/-- Eigenvalue equations for `ad (wittGradingElem)` on `g_{-1}, g_0, g_{+1}`. -/
theorem wittGrading_eigenvalues :
    (∀ X ∈ gM1Submodule, ⁅wittGradingElem, X⁆ = -X) ∧
    (∀ X ∈ g0LieSubalgebra, ⁅wittGradingElem, X⁆ = 0) ∧
    (∀ X ∈ gP1Submodule, ⁅wittGradingElem, X⁆ = X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    apply Subtype.ext
    have hXeta : X.1 = wittBlock 0 0 (wittBlk10 X.1) 0 := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2.1, hX.2.2]
    change (wittGradingElem : RealMat10) * X.1 - X.1 * (wittGradingElem : RealMat10) = -X.1
    rw [wittGradingElem_eq_wittBlock, hXeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    ext ⟨s1, i⟩ ⟨s2, j⟩
    fin_cases s1 <;> fin_cases s2 <;>
      simp [wittBlock]; ring
  · intro X hX
    apply Subtype.ext
    have hXeta : X.1 = wittBlock (wittBlk00 X.1) 0 0 (wittBlk11 X.1) := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2]
    change (wittGradingElem : RealMat10) * X.1 - X.1 * (wittGradingElem : RealMat10) = 0
    rw [wittGradingElem_eq_wittBlock, hXeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    ext ⟨s1, i⟩ ⟨s2, j⟩
    fin_cases s1 <;> fin_cases s2 <;>
      simp [wittBlock]
  · intro X hX
    apply Subtype.ext
    have hXeta : X.1 = wittBlock 0 (wittBlk01 X.1) 0 0 := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2.1, hX.2.2]
    change (wittGradingElem : RealMat10) * X.1 - X.1 * (wittGradingElem : RealMat10) = X.1
    rw [wittGradingElem_eq_wittBlock, hXeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    ext ⟨s1, i⟩ ⟨s2, j⟩
    fin_cases s1 <;> fin_cases s2 <;>
      simp [wittBlock]; ring

/-- Exact 3-grading bracket relations `⁅g_i, g_j⁆ ⊆ g_{i+j}` (`g_{±2} = 0`). -/
theorem witt_three_grading_brackets :
    (∀ X ∈ gM1Submodule, ∀ Y ∈ gM1Submodule, ⁅X, Y⁆ = 0) ∧
    (∀ X ∈ gP1Submodule, ∀ Y ∈ gP1Submodule, ⁅X, Y⁆ = 0) ∧
    (∀ X ∈ g0LieSubalgebra, ∀ Y ∈ g0LieSubalgebra, ⁅X, Y⁆ ∈ g0LieSubalgebra) ∧
    (∀ X ∈ g0LieSubalgebra, ∀ Y ∈ gP1Submodule, ⁅X, Y⁆ ∈ gP1Submodule) ∧
    (∀ X ∈ g0LieSubalgebra, ∀ Y ∈ gM1Submodule, ⁅X, Y⁆ ∈ gM1Submodule) ∧
    (∀ X ∈ gM1Submodule, ∀ Y ∈ gP1Submodule, ⁅X, Y⁆ ∈ g0LieSubalgebra) := by
  refine ⟨?_, ?_, fun _ hX _ hY => g0LieSubalgebra.lie_mem hX hY, ?_, ?_, ?_⟩
  · intro X hX Y hY
    apply Subtype.ext
    have hXeta : X.1 = wittBlock 0 0 (wittBlk10 X.1) 0 := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2.1, hX.2.2]
    have hYeta : Y.1 = wittBlock 0 0 (wittBlk10 Y.1) 0 := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2.1, hY.2.2]
    change X.1 * Y.1 - Y.1 * X.1 = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    simp
  · intro X hX Y hY
    apply Subtype.ext
    have hXeta : X.1 = wittBlock 0 (wittBlk01 X.1) 0 0 := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2.1, hX.2.2]
    have hYeta : Y.1 = wittBlock 0 (wittBlk01 Y.1) 0 0 := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2.1, hY.2.2]
    change X.1 * Y.1 - Y.1 * X.1 = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    simp
  · intro X hX Y hY
    have hXeta : X.1 = wittBlock (wittBlk00 X.1) 0 0 (wittBlk11 X.1) := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2]
    have hYeta : Y.1 = wittBlock 0 (wittBlk01 Y.1) 0 0 := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2.1, hY.2.2]
    change wittBlk00 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧
      wittBlk10 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧ wittBlk11 (X.1 * Y.1 - Y.1 * X.1) = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [wittBlk00, wittBlk10, wittBlk11, wittBlock]
  · intro X hX Y hY
    have hXeta : X.1 = wittBlock (wittBlk00 X.1) 0 0 (wittBlk11 X.1) := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2]
    have hYeta : Y.1 = wittBlock 0 0 (wittBlk10 Y.1) 0 := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2.1, hY.2.2]
    change wittBlk00 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧
      wittBlk01 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧ wittBlk11 (X.1 * Y.1 - Y.1 * X.1) = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [wittBlk00, wittBlk01, wittBlk11, wittBlock]
  · intro X hX Y hY
    have hXeta : X.1 = wittBlock 0 0 (wittBlk10 X.1) 0 := by
      conv_lhs => rw [← wittBlock_eta X.1, hX.1, hX.2.1, hX.2.2]
    have hYeta : Y.1 = wittBlock 0 (wittBlk01 Y.1) 0 0 := by
      conv_lhs => rw [← wittBlock_eta Y.1, hY.1, hY.2.1, hY.2.2]
    change wittBlk01 (X.1 * Y.1 - Y.1 * X.1) = 0 ∧ wittBlk10 (X.1 * Y.1 - Y.1 * X.1) = 0
    rw [hXeta, hYeta, wittBlock_mul, wittBlock_mul, wittBlock_sub]
    constructor <;> ext i j <;> simp [wittBlk01, wittBlk10, wittBlock]

/-- Explicit Lie algebra isomorphism `g0LieSubalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ` (`gl(5,ℝ)`). -/
def g0EquivGl5 : g0LieSubalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ where
  toFun X := wittBlk00 X.1.1
  invFun A := ⟨⟨wittBlock A 0 0 (-Aᵀ), by
    rw [mem_realSplitO55Lie_iff_blocks]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [wittBlk00, wittBlk01, wittBlk10, wittBlk11, wittBlock]⟩,
    ⟨by ext i j; simp [wittBlk01, wittBlock], by ext i j; simp [wittBlk10, wittBlock]⟩⟩
  left_inv X := by
    apply Subtype.ext
    apply Subtype.ext
    have hblk := (mem_realSplitO55Lie_iff_blocks X.1.1).mp X.1.2
    conv_rhs => rw [← wittBlock_eta X.1.1, X.2.1, X.2.2, hblk.1]
  right_inv A := by
    ext i j; simp [wittBlk00, wittBlock]
  map_add' X Y := by
    ext i j; rfl
  map_smul' r X := by
    ext i j; rfl
  map_lie' {X Y} := by
    have hX : X.1.1 = wittBlock (wittBlk00 X.1.1) 0 0 (wittBlk11 X.1.1) := by
      conv_lhs => rw [← wittBlock_eta X.1.1, X.2.1, X.2.2]
    have hY : Y.1.1 = wittBlock (wittBlk00 Y.1.1) 0 0 (wittBlk11 Y.1.1) := by
      conv_lhs => rw [← wittBlock_eta Y.1.1, Y.2.1, Y.2.2]
    change wittBlk00 (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) =
      wittBlk00 X.1.1 * wittBlk00 Y.1.1 - wittBlk00 Y.1.1 * wittBlk00 X.1.1
    conv_lhs => rw [hX, hY, wittBlock_mul, wittBlock_mul, wittBlock_sub, wittBlk00_wittBlock]
    simp

/-- Linear equivalence `g_{-1} ≃ₗ[ℝ] so(5)` (`finrank = 10`). -/
def gM1EquivSo5 : gM1Submodule ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 5) ℝ where
  toFun X := ⟨wittBlk10 X.1.1, by
    rw [LieAlgebra.Orthogonal.mem_so]
    exact ((mem_realSplitO55Lie_iff_blocks X.1.1).mp X.1.2).2.2⟩
  invFun C := ⟨⟨wittBlock 0 0 C.1 0, by
    rw [mem_realSplitO55Lie_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [wittBlk11, wittBlk00, wittBlock]
    · ext i j; simp [wittBlk01, wittBlock]
    · exact (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ C.1).mp C.2⟩,
    ⟨by ext i j; simp [wittBlk00, wittBlock], by ext i j; simp [wittBlk01, wittBlock],
     by ext i j; simp [wittBlk11, wittBlock]⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    conv_rhs => rw [← wittBlock_eta X.1.1, X.2.1, X.2.2.1, X.2.2.2]
  right_inv C := by
    apply Subtype.ext; ext i j; simp [wittBlk10, wittBlock]
  map_add' _ _ := by apply Subtype.ext; ext i j; rfl
  map_smul' _ _ := by apply Subtype.ext; ext i j; rfl

/-- Linear equivalence `g_{+1} ≃ₗ[ℝ] so(5)` (`finrank = 10`). -/
def gP1EquivSo5 : gP1Submodule ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 5) ℝ where
  toFun X := ⟨wittBlk01 X.1.1, by
    rw [LieAlgebra.Orthogonal.mem_so]
    exact ((mem_realSplitO55Lie_iff_blocks X.1.1).mp X.1.2).2.1⟩
  invFun B := ⟨⟨wittBlock 0 B.1 0 0, by
    rw [mem_realSplitO55Lie_iff_blocks]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [wittBlk11, wittBlk00, wittBlock]
    · exact (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ B.1).mp B.2
    · ext i j; simp [wittBlk10, wittBlock]⟩,
    ⟨by ext i j; simp [wittBlk00, wittBlock], by ext i j; simp [wittBlk10, wittBlock],
     by ext i j; simp [wittBlk11, wittBlock]⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    conv_rhs => rw [← wittBlock_eta X.1.1, X.2.1, X.2.2.1, X.2.2.2]
  right_inv B := by
    apply Subtype.ext; ext i j; simp [wittBlk01, wittBlock]
  map_add' _ _ := by apply Subtype.ext; ext i j; rfl
  map_smul' _ _ := by apply Subtype.ext; ext i j; rfl

/-- Dimension of `so(n, ℝ)` (`n = 5` gives `10`). -/
def so5CoordEquiv :
    ({ p : Fin 5 × Fin 5 // p.1 < p.2 } → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 5) ℝ where
  toFun c := ⟨Matrix.of (fun i j =>
      if hij : i < j then c ⟨(i, j), hij⟩
      else if hji : j < i then -c ⟨(j, i), hji⟩
      else 0), by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt_of_gt hij
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hij, hnot, ↓reduceDIte]
    · simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, lt_self_iff_false,
        ↓reduceDIte, neg_zero]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hji, hnot,
        ↓reduceDIte, neg_neg]⟩
  invFun A p := A.1 p.1.1 p.1.2
  left_inv c := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Matrix.of_apply, hij, ↓reduceDIte]
  right_inv A := by
    apply Subtype.ext
    ext i j
    have hA : A.1ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ A.1).mp A.2
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [Matrix.of_apply, hij, ↓reduceDIte]
    · have hii := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
      have hi0 : A.1 i i = 0 := by linarith
      simp only [Matrix.of_apply, lt_self_iff_false, ↓reduceDIte, hi0]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      have hji' := congrFun (congrFun hA j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hji'
      simp only [Matrix.of_apply, hji, hnot, ↓reduceDIte]
      rw [← hji']
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · change (if hij' : i < j then (c₁ + c₂) ⟨(i, j), hij'⟩ else _) =
        (if hij' : i < j then c₁ ⟨(i, j), hij'⟩ else _) +
        (if hij' : i < j then c₂ ⟨(i, j), hij'⟩ else _)
      simp [hij]
    · change (if hij' : i < i then _ else if hji' : i < i then _ else (0 : ℝ)) =
        (if hij' : i < i then _ else if hji' : i < i then _ else (0 : ℝ)) +
        (if hij' : i < i then _ else if hji' : i < i then _ else (0 : ℝ))
      simp
    · have hnot : ¬ i < j := not_lt_of_gt hji
      change (if hij' : i < j then _ else if hji' : j < i then -(c₁ + c₂) ⟨(j, i), hji'⟩ else 0) =
        (if hij' : i < j then _ else if hji' : j < i then -c₁ ⟨(j, i), hji'⟩ else 0) +
        (if hij' : i < j then _ else if hji' : j < i then -c₂ ⟨(j, i), hji'⟩ else 0)
      simp [hji, hnot]; ring
  map_smul' r c := by
    apply Subtype.ext; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · change (if hij' : i < j then (r • c) ⟨(i, j), hij'⟩ else _) =
        r * (if hij' : i < j then c ⟨(i, j), hij'⟩ else _)
      simp [hij]
    · change (if hij' : i < i then _ else if hji' : i < i then _ else (0 : ℝ)) =
        r * (if hij' : i < i then _ else if hji' : i < i then _ else (0 : ℝ))
      simp
    · have hnot : ¬ i < j := not_lt_of_gt hji
      change (if hij' : i < j then _ else if hji' : j < i then -(r • c) ⟨(j, i), hji'⟩ else 0) =
        r * (if hij' : i < j then _ else if hji' : j < i then -c ⟨(j, i), hji'⟩ else 0)
      simp [hji, hnot]

theorem finrank_so5 : Module.finrank ℝ ↥(LieAlgebra.Orthogonal.so (Fin 5) ℝ) = 10 := by
  rw [← so5CoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide

theorem finrank_gM1 : Module.finrank ℝ gM1Submodule = 10 := by
  rw [gM1EquivSo5.finrank_eq, finrank_so5]

theorem finrank_gP1 : Module.finrank ℝ gP1Submodule = 10 := by
  rw [gP1EquivSo5.finrank_eq, finrank_so5]

theorem finrank_g0 : Module.finrank ℝ g0LieSubalgebra = 25 := by
  rw [g0EquivGl5.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one]

/-- Direct-sum resolution `realSplitO55Lie = g_{-1} ⊕ g_0 ⊕ g_{+1}`. -/
theorem witt_three_grading_directSum (X : realSplitO55Lie) :
    ∃ Xm ∈ gM1Submodule, ∃ X0 ∈ g0LieSubalgebra, ∃ Xp ∈ gP1Submodule,
      X = Xm + X0 + Xp := by
  have hmem := (mem_realSplitO55Lie_iff_blocks X.1).mp X.2
  let Xm := gM1EquivSo5.symm ⟨wittBlk10 X.1,
    (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ _).mpr hmem.2.2⟩
  let X0 := g0EquivGl5.symm (wittBlk00 X.1)
  let Xp := gP1EquivSo5.symm ⟨wittBlk01 X.1,
    (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ _).mpr hmem.2.1⟩
  refine ⟨Xm.1, Xm.2, X0.1, X0.2, Xp.1, Xp.2, ?_⟩
  apply Subtype.ext
  change X.1 = wittBlock 0 0 (wittBlk10 X.1) 0 +
    wittBlock (wittBlk00 X.1) 0 0 (-(wittBlk00 X.1)ᵀ) +
    wittBlock 0 (wittBlk01 X.1) 0 0
  rw [wittBlock_add, wittBlock_add]
  simp only [zero_add, add_zero]
  conv_lhs => rw [← wittBlock_eta X.1, hmem.1]

/-- Decomposition `gl(5,ℝ) = sl(5,ℝ) ⊕ ℝ•I₅` (`finrank = 24 + 1 = 25`). -/
def gl5Center : LieSubalgebra ℝ (Matrix (Fin 5) (Fin 5) ℝ) :=
  { Submodule.span ℝ {(1 : Matrix (Fin 5) (Fin 5) ℝ)} with
    lie_mem' := by
      intro X Y hX hY
      have hX' : X ∈ Submodule.span ℝ {(1 : Matrix (Fin 5) (Fin 5) ℝ)} := hX
      have hY' : Y ∈ Submodule.span ℝ {(1 : Matrix (Fin 5) (Fin 5) ℝ)} := hY
      rcases Submodule.mem_span_singleton.mp hX' with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hY' with ⟨b, rfl⟩
      have hcomm : ⁅a • (1 : Matrix (Fin 5) (Fin 5) ℝ), b • (1 : Matrix (Fin 5) (Fin 5) ℝ)⁆ = 0 := by
        change (a • 1) * (b • 1) - (b • 1) * (a • 1) = 0
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_comm a b, sub_self]
      rw [hcomm]
      exact Submodule.zero_mem _ }

private lemma scalar_trace_five_cancel (x : ℝ) : x - (1 / 5 : ℝ) * x * 5 = 0 := by ring

theorem gl5_sl5_compl_center :
    IsCompl (LieAlgebra.SpecialLinear.sl (Fin 5) ℝ).toSubmodule gl5Center.toSubmodule := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro X hXsl hXc
    change Matrix.trace X = 0 at hXsl
    have hXc' : X ∈ Submodule.span ℝ {(1 : Matrix (Fin 5) (Fin 5) ℝ)} := hXc
    rcases Submodule.mem_span_singleton.mp hXc' with ⟨c, rfl⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hXsl
    have hc : c = 0 := by
      rw [Nat.cast_ofNat] at hXsl
      exact (mul_eq_zero.mp hXsl).resolve_right (by norm_num)
    simp [hc]
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let t : ℝ := (1 / 5 : ℝ) * Matrix.trace X
    have htr : X - t • (1 : Matrix (Fin 5) (Fin 5) ℝ) ∈
        (LieAlgebra.SpecialLinear.sl (Fin 5) ℝ).toSubmodule := by
      change Matrix.trace (X - t • 1) = 0
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        Nat.cast_ofNat]
      exact scalar_trace_five_cancel (Matrix.trace X)
    have hc : t • (1 : Matrix (Fin 5) (Fin 5) ℝ) ∈ gl5Center.toSubmodule :=
      Submodule.subset_span (Set.mem_singleton _) |> fun h =>
        Submodule.smul_mem _ t h
    have hsum : X = (X - t • 1) + t • 1 := (sub_add_cancel X _).symm
    rw [hsum]
    exact Submodule.add_mem_sup htr hc

theorem finrank_gl5Center : Module.finrank ℝ gl5Center = 1 := by
  change Module.finrank ℝ (Submodule.span ℝ {(1 : Matrix (Fin 5) (Fin 5) ℝ)}) = 1
  exact finrank_span_singleton one_ne_zero

theorem finrank_sl5R : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 5) ℝ) = 24 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LieAlgebra.SpecialLinear.sl (Fin 5) ℝ).toSubmodule gl5Center.toSubmodule
  rw [gl5_sl5_compl_center.codisjoint.eq_top, gl5_sl5_compl_center.disjoint.eq_bot,
    finrank_top, finrank_bot, add_zero, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at h
  have h' : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 5) ℝ) + Module.finrank ℝ gl5Center = 25 :=
    h.symm
  rw [finrank_gl5Center] at h'
  omega

/-- Transport of `g_0` into `BivectorLie Q55`. -/
def g0InBivectorLie : LieSubalgebra ℝ (BivectorLie Q55) :=
  (g0LieSubalgebra.map wittLieToSo55Mat55.toLieHom).map spinLieEquivSo.symm.toLieHom

theorem finrank_g0InBivectorLie : Module.finrank ℝ g0InBivectorLie = 25 := by
  rw [g0InBivectorLie, InfoGeometry.Orthogonal.O55RelativisticSubalgebras.map_finrank_eq,
    InfoGeometry.Orthogonal.O55RelativisticSubalgebras.map_finrank_eq, finrank_g0]

/-! ## Section 2: Standard Model Complexification vs Real `(1,1)` Weak-Slice Obstruction -/

/-- The unitary Lie algebra `su(n)` as a real Lie subalgebra of `Matrix (Fin n) (Fin n) ℂ`:
skew-Hermitian (`Aᴴ = -A`) and traceless (`trace A = 0`). -/
def suN (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := { A | Aᴴ = -A ∧ Matrix.trace A = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add],
    by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA := ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.star_def, RingHom.map_mul, Complex.conj_ofReal]
    have h := congrFun (congrFun hA.1 i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h
    rw [h, mul_neg],
    by
    change Matrix.trace (r • A) = 0
    have htr : Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
      simp [Matrix.trace, Complex.real_smul, ← Finset.mul_sum]
    rw [htr, hA.2, mul_zero]⟩
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ = -(A * B - B * A)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hA.1, hB.1]
      noncomm_ring
    · change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Three `su(2)` Pauli generators `-(i/2) σ_k` inside `suN 2`. -/
def su2Gen (k : Fin 3) : suN 2 :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := match k with
    | 0 => !![0, -Complex.I / 2; -Complex.I / 2, 0]
    | 1 => !![0, -1 / 2; 1 / 2, 0]
    | 2 => !![-Complex.I / 2, 0; 0, Complex.I / 2]
  ⟨M, by
    fin_cases k
    · refine ⟨?_, ?_⟩
      · ext i j; dsimp [M]; (fin_cases i <;> fin_cases j <;>
          rw [Complex.ext_iff] <;> constructor <;> simp [map_ofNat]); all_goals norm_num
      · dsimp [M]; simp [Matrix.trace, Fin.sum_univ_two]
    · refine ⟨?_, ?_⟩
      · ext i j; dsimp [M]; (fin_cases i <;> fin_cases j <;>
          rw [Complex.ext_iff] <;> constructor <;> simp [map_ofNat]); all_goals norm_num
      · dsimp [M]; simp [Matrix.trace, Fin.sum_univ_two]
    · refine ⟨?_, ?_⟩
      · ext i j; dsimp [M]; (fin_cases i <;> fin_cases j <;>
          rw [Complex.ext_iff] <;> constructor <;> simp [map_ofNat]); all_goals norm_num
      · dsimp [M]; simp [Matrix.trace, Fin.sum_univ_two]; ring⟩

lemma su2Gen_linearIndependent : LinearIndependent ℝ su2Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc' : c 0 • (su2Gen 0).1 + c 1 • (su2Gen 1).1 + c 2 • (su2Gen 2).1 = 0 := by
    rw [Fin.sum_univ_three] at hc
    exact congrArg Subtype.val hc
  fin_cases k
  · have h01 := congrFun (congrFun hc' 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, su2Gen,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
      mul_zero, add_zero] at h01
    have him := congrArg Complex.im h01
    simp [Complex.mul_im, Complex.div_ofNat_im, Complex.div_ofNat_re] at him
    have hz : c 0 * (-(1 : ℝ) / 2) = 0 := by simpa using him
    exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
  · have h01 := congrFun (congrFun hc' 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, su2Gen,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
      mul_zero, add_zero] at h01
    have hre := congrArg Complex.re h01
    simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at hre
    have hz : c 1 * (-(1 : ℝ) / 2) = 0 := by simpa using hre
    exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
  · have h00 := congrFun (congrFun hc' 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, su2Gen,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply, mul_zero, zero_add] at h00
    have him := congrArg Complex.im h00
    simp [Complex.mul_im, Complex.div_ofNat_im, Complex.div_ofNat_re] at him
    have hz : c 2 * (-(1 : ℝ) / 2) = 0 := by simpa using him
    exact (mul_eq_zero.mp hz).resolve_right (by norm_num)

theorem finrank_su2_ge_three : 3 ≤ Module.finrank ℝ (suN 2) := by
  have hcard := su2Gen_linearIndependent.fintype_card_le_finrank
  simpa using hcard

theorem su2_nonabelian : ¬ IsLieAbelian (suN 2) := by
  intro hab
  have h := congrArg (fun X : suN 2 => X.1 0 0) (hab.trivial (su2Gen 0) (su2Gen 1))
  change ((su2Gen 0).1 * (su2Gen 1).1 - (su2Gen 1).1 * (su2Gen 0).1) 0 0 = 0 at h
  simp [su2Gen] at h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-- The `(1,1)` weak stabilizer subalgebra `e2 * so(5,5) * e2` from
`Clifford55GaugeSubalgebraBridge`, proved 1-dimensional and abelian. -/
def weakBlockLieSubalgebra : LieSubalgebra ℝ (Matrix HIndex HIndex ℝ) where
  carrier := { X | X ∈ smStabilizerLieSubalgebra ∧ embedWeak X = X }
  zero_mem' := ⟨smStabilizerLieSubalgebra.zero_mem, by simp [embedWeak]⟩
  add_mem' {X Y} hX hY := ⟨smStabilizerLieSubalgebra.add_mem hX.1 hY.1, by
    change e2 * (X + Y) * e2 = X + Y
    rw [mul_add, add_mul]; exact congrArg₂ (· + ·) hX.2 hY.2⟩
  smul_mem' r {X} hX := ⟨smStabilizerLieSubalgebra.smul_mem r hX.1, by
    change e2 * (r • X) * e2 = r • X
    have hx : e2 * X * e2 = X := hX.2
    rw [Matrix.mul_smul, Matrix.smul_mul, hx]⟩
  lie_mem' {X Y} hX hY := by
    refine ⟨smStabilizerLieSubalgebra.lie_mem hX.1 hY.1, ?_⟩
    change e2 * (X * Y - Y * X) * e2 = X * Y - Y * X
    rw [← hX.2, ← hY.2]
    dsimp only [embedWeak]
    have hmul : ∀ A B : Matrix HIndex HIndex ℝ,
        e2 * (e2 * A * e2 * (e2 * B * e2)) * e2 =
          e2 * A * e2 * (e2 * B * e2) := fun A B => by
      have h1 : e2 * (e2 * A * e2 * (e2 * B * e2)) * e2 =
          (e2 * e2) * A * e2 * (e2 * B * (e2 * e2)) := by noncomm_ring
      rw [h1, e2_mul_self]
    rw [mul_sub, sub_mul, hmul X Y, hmul Y X]

private lemma weakBlock_coord (X : weakBlockLieSubalgebra) :
    ∃ c : ℝ, X.1 = c • (Matrix.single (HIndex.middle (3 : Fin 8)) (HIndex.middle (7 : Fin 8)) (1 : ℝ) +
      Matrix.single (HIndex.middle (7 : Fin 8)) (HIndex.middle (3 : Fin 8)) (1 : ℝ)) := by
  have hXorth : hyperbolicOrthogonal X.1 := X.2.1.1
  have hXblk : e2 * X.1 * e2 = X.1 := X.2.2
  refine ⟨X.1 (HIndex.middle (3 : Fin 8)) (HIndex.middle (7 : Fin 8)), ?_⟩
  ext i j
  have h0 : ∀ a b : HIndex, (e2 * X.1 * e2) a b = e2Diag a * X.1 a b * e2Diag b := by
    intro a b
    dsimp [e2]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Matrix.diagonal_apply_ne _ hka.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro k _ hkb; simp [Matrix.diagonal_apply_ne _ hkb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  have hij := congrFun (congrFun hXblk i) j
  rw [h0] at hij
  cases i with
  | minus =>
    simp [e2Diag] at hij
    simp [← hij]
  | plus =>
    simp [e2Diag] at hij
    simp [← hij]
  | middle i =>
    cases j with
    | minus =>
      simp [e2Diag] at hij
      simp [← hij]
    | plus =>
      simp [e2Diag] at hij
      simp [← hij]
    | middle j =>
      have h37 : ∀ k : Fin 8, e2Diag (.middle k) ≠ 0 →
          k = (3 : Fin 8) ∨ k = (7 : Fin 8) := by
        intro k hk
        fin_cases k <;> simp [e2Diag, isWeakIndex] at hk ⊢
      by_cases hi : e2Diag (.middle i) = 0
      · simp [hi] at hij
        have hni3 : i ≠ (3 : Fin 8) := fun h => by subst h; simp [e2Diag, isWeakIndex] at hi
        have hni7 : i ≠ (7 : Fin 8) := fun h => by subst h; simp [e2Diag, isWeakIndex] at hi
        rw [← hij, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply, smul_eq_mul]
        simp [hni3.symm, hni7.symm]
      · by_cases hj : e2Diag (.middle j) = 0
        · simp [hj] at hij
          have hnj3 : j ≠ (3 : Fin 8) := fun h => by subst h; simp [e2Diag, isWeakIndex] at hj
          have hnj7 : j ≠ (7 : Fin 8) := fun h => by subst h; simp [e2Diag, isWeakIndex] at hj
          rw [← hij, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
            Matrix.single_apply, smul_eq_mul]
          simp [hnj3.symm, hnj7.symm]
        · rcases h37 i hi with rfl | rfl <;> rcases h37 j hj with rfl | rfl
          · have h33 := congrFun (congrFun hXorth (HIndex.middle (3 : Fin 8)))
              (HIndex.middle (3 : Fin 8))
            dsimp [hyperbolicOrthogonal] at h33
            simp [Matrix.mul_apply, metric55, sum_HIndex] at h33
            have h00 : X.1 (HIndex.middle (3 : Fin 8)) (HIndex.middle (3 : Fin 8)) = 0 := by
              linarith
            simp [h00]
          · simp
          · have h37o := congrFun (congrFun hXorth (HIndex.middle (3 : Fin 8)))
              (HIndex.middle (7 : Fin 8))
            dsimp [hyperbolicOrthogonal] at h37o
            simp [Matrix.mul_apply, metric55, sum_HIndex] at h37o
            have hsym : X.1 (HIndex.middle (7 : Fin 8)) (HIndex.middle (3 : Fin 8)) =
                X.1 (HIndex.middle (3 : Fin 8)) (HIndex.middle (7 : Fin 8)) := by
              linarith
            simp [hsym]
          · have h77 := congrFun (congrFun hXorth (HIndex.middle (7 : Fin 8)))
              (HIndex.middle (7 : Fin 8))
            dsimp [hyperbolicOrthogonal] at h77
            simp [Matrix.mul_apply, metric55, sum_HIndex] at h77
            have h00 : X.1 (HIndex.middle (7 : Fin 8)) (HIndex.middle (7 : Fin 8)) = 0 := by
              linarith
            simp [h00]

theorem weakBlockLieSubalgebra_abelian : IsLieAbelian weakBlockLieSubalgebra := by
  refine ⟨fun X Y => ?_⟩
  rcases weakBlock_coord X with ⟨a, ha⟩
  rcases weakBlock_coord Y with ⟨b, hb⟩
  apply Subtype.ext
  change X.1 * Y.1 - Y.1 * X.1 = 0
  rw [ha, hb, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b, sub_self]

theorem finrank_weakBlockLieSubalgebra_le_one :
    Module.finrank ℝ weakBlockLieSubalgebra ≤ 1 := by
  let g : weakBlockLieSubalgebra :=
    ⟨Matrix.single (HIndex.middle (3 : Fin 8)) (HIndex.middle (7 : Fin 8)) (1 : ℝ) +
      Matrix.single (HIndex.middle (7 : Fin 8)) (HIndex.middle (3 : Fin 8)) (1 : ℝ), by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · ext i j
        cases i <;> cases j <;> simp [Matrix.mul_apply, metric55,
          sum_HIndex, Matrix.single_apply]
        · rename_i i j
          fin_cases i <;> fin_cases j <;> simp
      · have hsum8 : ∀ f : Fin 8 → ℝ, (∑ x : Fin 8, f x) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
          simp [Fin.sum_univ_succ, add_assoc]
        have he1_3 : e1Diag (HIndex.middle (3 : Fin 8)) = 0 := by simp [e1Diag, isColorIndex]
        have he1_7 : e1Diag (HIndex.middle (7 : Fin 8)) = 0 := by simp [e1Diag, isColorIndex]
        have he2_3 : e2Diag (HIndex.middle (3 : Fin 8)) = 1 := by simp [e2Diag, isWeakIndex]
        have he2_7 : e2Diag (HIndex.middle (7 : Fin 8)) = 1 := by simp [e2Diag, isWeakIndex]
        refine stabilizes_of_comm_two canonicalHIdempotentSystem _ ?_ ?_
        · ext i j
          cases i <;> cases j <;> simp [canonicalHIdempotentSystem, e1, e1Diag,
            Matrix.mul_apply, sum_HIndex, Matrix.single_apply]
          · rename_i a b
            by_cases ha3 : a = 3
            · subst ha3; simp [hsum8, Matrix.diagonal_apply, he1_3, he1_7]
            · by_cases ha7 : a = 7
              · subst ha7; simp [hsum8, Matrix.diagonal_apply, he1_3, he1_7]
              · simp [hsum8, Matrix.diagonal_apply, ha3, ha7, Ne.symm ha3, Ne.symm ha7]
        · ext i j
          cases i <;> cases j <;> simp [canonicalHIdempotentSystem, e2, e2Diag,
            Matrix.mul_apply, sum_HIndex, Matrix.single_apply]
          · rename_i a b
            by_cases ha3 : a = 3
            · subst ha3; simp [hsum8, Matrix.diagonal_apply, he2_3, he2_7]
            · by_cases ha7 : a = 7
              · subst ha7; simp [hsum8, Matrix.diagonal_apply, he2_3, he2_7]
              · simp [hsum8, Matrix.diagonal_apply, ha3, ha7, Ne.symm ha3, Ne.symm ha7]
      · have hsum8 : ∀ f : Fin 8 → ℝ, (∑ x : Fin 8, f x) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
          simp [Fin.sum_univ_succ, add_assoc]
        have he2_3 : e2Diag (HIndex.middle (3 : Fin 8)) = 1 := by simp [e2Diag, isWeakIndex]
        have he2_7 : e2Diag (HIndex.middle (7 : Fin 8)) = 1 := by simp [e2Diag, isWeakIndex]
        ext i j
        cases i <;> cases j <;> simp [embedWeak, e2, e2Diag,
          Matrix.mul_apply, sum_HIndex, Matrix.single_apply]
        · rename_i a b
          by_cases ha3 : a = 3
          · subst ha3; simp [hsum8, Matrix.diagonal_apply, he2_3, he2_7]
          · by_cases ha7 : a = 7
            · subst ha7; simp [hsum8, Matrix.diagonal_apply, he2_3, he2_7]
            · simp [hsum8, Matrix.diagonal_apply, ha3, ha7, Ne.symm ha3, Ne.symm ha7]⟩
  let φ : ℝ →ₗ[ℝ] weakBlockLieSubalgebra := LinearMap.toSpanSingleton ℝ weakBlockLieSubalgebra g
  have hsurj : Function.Surjective φ := fun X => by
    rcases weakBlock_coord X with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc.symm⟩
  have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank ℝ (LinearMap.range φ) ≤ 1 :=
    (LinearMap.finrank_range_le φ).trans (by simp)
  rw [htop, finrank_top] at hfr
  exact hfr

/-- Real-slice obstruction theorem: compact `su(2)` cannot embed injectively into the
`(1,1)` weak stabilizer slice `weakBlockLieSubalgebra` of `Clifford55GaugeSubalgebraBridge`. -/
theorem no_su2_embed_weakBlock (f : suN 2 →ₗ[ℝ] weakBlockLieSubalgebra) :
    ¬ Function.Injective f := by
  intro hf
  have h3 : 3 ≤ Module.finrank ℝ (suN 2) := finrank_su2_ge_three
  have h1 : Module.finrank ℝ weakBlockLieSubalgebra ≤ 1 := finrank_weakBlockLieSubalgebra_le_one
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  omega

private def complexifyFwd :
    (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) →ₐ[ℝ] Matrix (Fin 5) (Fin 5) ℂ :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ (Matrix (Fin 5) (Fin 5) ℂ)).restrictScalars ℝ)
    { toFun := fun M => M.map (algebraMap ℝ ℂ)
      map_one' := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      map_mul' := fun A B => by ext i j; simp [Matrix.mul_apply]
      map_zero' := by ext i j; simp
      map_add' := fun A B => by ext i j; simp
      commutes' := fun r => by
        ext i j
        by_cases hij : i = j <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, hij] }
    (fun c M => by
      rw [Commute, SemiconjBy]
      ext i j
      simp only [AlgHom.coe_restrictScalars', Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Complex.coe_algebraMap]
      simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm c])

private def complexifyInv :
    Matrix (Fin 5) (Fin 5) ℂ →ₐ[ℝ] (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) where
  toFun Z := (1 : ℂ) ⊗ₜ[ℝ] (Z.map Complex.re) + Complex.I ⊗ₜ[ℝ] (Z.map Complex.im)
  map_one' := by
    have hre : (1 : Matrix (Fin 5) (Fin 5) ℂ).map Complex.re = 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have him : (1 : Matrix (Fin 5) (Fin 5) ℂ).map Complex.im = 0 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp
    rw [hre, him, TensorProduct.tmul_zero, add_zero]; rfl
  map_mul' A B := by
    have hre : (A * B).map Complex.re =
        A.map Complex.re * B.map Complex.re - A.map Complex.im * B.map Complex.im := by
      ext i j; simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]
    have him : (A * B).map Complex.im =
        A.map Complex.re * B.map Complex.im + A.map Complex.im * B.map Complex.re := by
      ext i j; simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]
    rw [hre, him, mul_add, add_mul, add_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Complex.I_mul_I]
    rw [show (-1 : ℂ) = -(1 : ℂ) from rfl, TensorProduct.neg_tmul,
      ← TensorProduct.tmul_neg, sub_eq_add_neg,
      TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  map_zero' := by
    have hz1 : (0 : Matrix (Fin 5) (Fin 5) ℂ).map Complex.re = 0 := by ext i j; simp
    have hz2 : (0 : Matrix (Fin 5) (Fin 5) ℂ).map Complex.im = 0 := by ext i j; simp
    simp [hz1, hz2]
  map_add' A B := by
    have ha1 : (A + B).map Complex.re = A.map Complex.re + B.map Complex.re := by ext i j; simp
    have ha2 : (A + B).map Complex.im = A.map Complex.im + B.map Complex.im := by ext i j; simp
    rw [ha1, ha2, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  commutes' r := by
    have hr1 : (algebraMap ℝ (Matrix (Fin 5) (Fin 5) ℂ) r).map Complex.re =
        algebraMap ℝ (Matrix (Fin 5) (Fin 5) ℝ) r := by
      ext i j; by_cases hij : i = j <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, hij]
    have hr2 : (algebraMap ℝ (Matrix (Fin 5) (Fin 5) ℂ) r).map Complex.im = 0 := by
      ext i j; by_cases hij : i = j <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, hij]
    rw [hr1, hr2, TensorProduct.tmul_zero, add_zero, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one]
    rfl

private lemma complexifyFwd_tmul (c : ℂ) (M : Matrix (Fin 5) (Fin 5) ℝ) :
    complexifyFwd (c ⊗ₜ[ℝ] M) = c • M.map (algebraMap ℝ ℂ) := by
  unfold complexifyFwd
  erw [Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.coe_restrictScalars', Algebra.ofId_apply, AlgHom.coe_mk,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- Complexification isomorphism `ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ ≃ₐ[ℝ] Matrix (Fin 5) (Fin 5) ℂ`. -/
def complexifyGl5R :
    (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) ≃ₐ[ℝ] Matrix (Fin 5) (Fin 5) ℂ :=
  AlgEquiv.ofAlgHom complexifyFwd complexifyInv
    (AlgHom.ext fun Z => by
      change complexifyFwd ((1 : ℂ) ⊗ₜ[ℝ] (Z.map Complex.re) + Complex.I ⊗ₜ[ℝ] (Z.map Complex.im)) = Z
      rw [map_add, complexifyFwd_tmul, complexifyFwd_tmul, one_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.coe_algebraMap]
      rw [mul_comm Complex.I, Complex.re_add_im])
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun c M => by
      change complexifyInv (complexifyFwd (c ⊗ₜ[ℝ] M)) = c ⊗ₜ[ℝ] M
      rw [complexifyFwd_tmul]
      have hre : (c • M.map (algebraMap ℝ ℂ)).map Complex.re = c.re • M := by
        ext i j; simp [Complex.mul_re]
      have him : (c • M.map (algebraMap ℝ ℂ)).map Complex.im = c.im • M := by
        ext i j; simp [Complex.mul_im]
      change (1 : ℂ) ⊗ₜ[ℝ] _ + Complex.I ⊗ₜ[ℝ] _ = c ⊗ₜ[ℝ] M
      rw [hre, him, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      change (c.re : ℂ) • (1 : ℂ) + (c.im : ℂ) • Complex.I = c
      simp only [smul_eq_mul, mul_one, Complex.re_add_im]))

/-- Traceless Georgi–Glashow hypercharge matrix `Y = diag(-1/3, -1/3, -1/3, 1/2, 1/2)`. -/
def smHyperchargeMat : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![(-1 / 3 : ℂ), -1 / 3, -1 / 3, 1 / 2, 1 / 2]

theorem smHyperchargeMat_trace : Matrix.trace smHyperchargeMat = 0 := by
  rw [smHyperchargeMat, Matrix.trace_diagonal, Fin.sum_univ_five]
  norm_num

/-- `i • Y` belongs to `suN 5`. -/
theorem i_smul_smHyperchargeMat_mem_su5 :
    (Complex.I • smHyperchargeMat) ∈ suN 5 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [smHyperchargeMat, Matrix.conjTranspose_apply]
  · rw [Matrix.trace_smul, smHyperchargeMat_trace, smul_zero]

private def fin3SumFin2EquivFin5 : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  finSumFinEquiv.trans (finCongr (by norm_num : 3 + 2 = 5))

private lemma reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β]
    [Semiring R] (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm
    (fun k => X (e.symm i) (e.symm k) * Y (e.symm k) (e.symm j))
    (fun a => X (e.symm i) a * Y a (e.symm j))
    fun _ => rfl

private lemma reindex_fromBlocks_diag_mul {α₁ α₂ β R : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] [Semiring R] (e : α₁ ⊕ α₂ ≃ β)
    (A₁ B₁ : Matrix α₁ α₁ R) (A₂ B₂ : Matrix α₂ α₂ R) :
    Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂) *
      Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂) =
    Matrix.reindex e e (Matrix.fromBlocks (A₁ * B₁) 0 0 (A₂ * B₂)) := by
  rw [reindex_mul_eq]
  congr 1
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]

private lemma smHyperchargeMat_eq_reindex :
    smHyperchargeMat =
      Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks ((-1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
          ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hdiag : ∀ s : Fin 3 ⊕ Fin 2,
      ![(-1 / 3 : ℂ), -1 / 3, -1 / 3, 1 / 2, 1 / 2] (fin3SumFin2EquivFin5 s) =
        match s with | Sum.inl _ => -1 / 3 | Sum.inr _ => 1 / 2 := by
    rintro (a | a) <;> fin_cases a <;> rfl
  ext i j
  obtain ⟨si, rfl⟩ := fin3SumFin2EquivFin5.surjective i
  obtain ⟨sj, rfl⟩ := fin3SumFin2EquivFin5.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  dsimp [smHyperchargeMat]
  simp only [Matrix.diagonal_apply, fin3SumFin2EquivFin5.apply_eq_iff_eq, hdiag]
  rcases si with a | a <;> rcases sj with b | b
  · simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.smul_apply]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.smul_apply]

private lemma smHyperchargeMat_comm_blocks (A₃ : Matrix (Fin 3) (Fin 3) ℂ)
    (A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5 (Matrix.fromBlocks A₃ 0 0 A₂) *
      smHyperchargeMat =
    smHyperchargeMat *
      Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5 (Matrix.fromBlocks A₃ 0 0 A₂) := by
  rw [smHyperchargeMat_eq_reindex, reindex_fromBlocks_diag_mul, reindex_fromBlocks_diag_mul]
  congr 1
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

private lemma fromBlocks_diag_sub {α₁ α₂ R : Type*} [Ring R]
    (A₁ B₁ : Matrix α₁ α₁ R) (A₂ B₂ : Matrix α₂ α₂ R) :
    Matrix.fromBlocks (A₁ - B₁) 0 0 (A₂ - B₂) =
      Matrix.fromBlocks A₁ 0 0 A₂ - Matrix.fromBlocks B₁ 0 0 B₂ := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

private def smEmbedSu5Mat (x : suN 3 × suN 2 × ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
    (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) +
    (x.2.2 : ℝ) • (Complex.I • smHyperchargeMat)

private lemma smEmbedSu5Mat_mem (x : suN 3 × suN 2 × ℝ) :
    smEmbedSu5Mat x ∈ suN 5 := by
  unfold smEmbedSu5Mat
  refine ⟨?_, ?_⟩
  · have hblkH : (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks x.1.1 0 0 x.2.1.1))ᴴ =
      -Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) := by
      have h1 : (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
          (Matrix.fromBlocks x.1.1 0 0 x.2.1.1))ᴴ =
          Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
            (Matrix.fromBlocks x.1.1 0 0 x.2.1.1)ᴴ := by
        ext a b; rfl
      have h2 : (Matrix.fromBlocks x.1.1 0 0 x.2.1.1)ᴴ =
          -Matrix.fromBlocks x.1.1 0 0 x.2.1.1 := by
        rw [Matrix.fromBlocks_conjTranspose, x.1.2.1, x.2.1.2.1]
        ext a b; rcases a with i | i <;> rcases b with j | j <;>
          simp [Matrix.fromBlocks]
      rw [h1, h2]
      ext a b; rfl
    rw [Matrix.conjTranspose_add, hblkH]
    have hY : (x.2.2 • (Complex.I • smHyperchargeMat))ᴴ =
        -(x.2.2 • (Complex.I • smHyperchargeMat)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [smHyperchargeMat, Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hY, neg_add]
  · have htrBlk : Matrix.trace (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks x.1.1 0 0 x.2.1.1)) = 0 := by
      change ∑ i : Fin 5, (Matrix.fromBlocks x.1.1 0 0 x.2.1.1)
        (fin3SumFin2EquivFin5.symm i) (fin3SumFin2EquivFin5.symm i) = 0
      rw [Fintype.sum_equiv fin3SumFin2EquivFin5.symm _
        (fun s => (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) s s) (fun _ => rfl)]
      change Matrix.trace (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) = 0
      have h1 : (∑ i : Fin 3, x.1.1 i i) = 0 := x.1.2.2
      have h2 : (∑ i : Fin 2, x.2.1.1 i i) = 0 := x.2.1.2.2
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      rw [h1, h2, add_zero]
    have htrY : Matrix.trace (x.2.2 • (Complex.I • smHyperchargeMat)) = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, ← Finset.mul_sum]
      have hs : (∑ i : Fin 5, smHyperchargeMat i i) = 0 := smHyperchargeMat_trace
      rw [hs, mul_zero, mul_zero]
    rw [Matrix.trace_add, htrBlk, htrY, zero_add]

private lemma smEmbedSu5Mat_lie (x y : suN 3 × suN 2 × ℝ) :
    smEmbedSu5Mat ⁅x, y⁆ = smEmbedSu5Mat x * smEmbedSu5Mat y - smEmbedSu5Mat y * smEmbedSu5Mat x := by
  dsimp [smEmbedSu5Mat]
  have ht0 : ⁅x.2.2, y.2.2⁆ = 0 := (inferInstance : IsLieAbelian ℝ).trivial x.2.2 y.2.2
  change Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
      (Matrix.fromBlocks (x.1.1 * y.1.1 - y.1.1 * x.1.1) 0 0
        (x.2.1.1 * y.2.1.1 - y.2.1.1 * x.2.1.1)) +
      ⁅x.2.2, y.2.2⁆ • (Complex.I • smHyperchargeMat) =
    (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) +
      x.2.2 • (Complex.I • smHyperchargeMat)) *
    (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks y.1.1 0 0 y.2.1.1) +
      y.2.2 • (Complex.I • smHyperchargeMat)) -
    (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks y.1.1 0 0 y.2.1.1) +
      y.2.2 • (Complex.I • smHyperchargeMat)) *
    (Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks x.1.1 0 0 x.2.1.1) +
      x.2.2 • (Complex.I • smHyperchargeMat))
  rw [ht0, zero_smul, add_zero]
  have hscomm : ∀ (a b : ℝ) (M : Matrix (Fin 5) (Fin 5) ℂ),
      a • Complex.I • b • Complex.I • M = b • Complex.I • a • Complex.I • M := fun a b M => by
    ext i j; simp [Complex.real_smul]; ring
  simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul]
  rw [reindex_fromBlocks_diag_mul, reindex_fromBlocks_diag_mul,
    smHyperchargeMat_comm_blocks x.1.1 x.2.1.1,
    smHyperchargeMat_comm_blocks y.1.1 y.2.1.1,
    hscomm y.2.2 x.2.2, fromBlocks_diag_sub]
  have hsub : Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
      (Matrix.fromBlocks (x.1.1 * y.1.1) 0 0 (x.2.1.1 * y.2.1.1) -
       Matrix.fromBlocks (y.1.1 * x.1.1) 0 0 (y.2.1.1 * x.2.1.1)) =
      Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks (x.1.1 * y.1.1) 0 0 (x.2.1.1 * y.2.1.1)) -
      Matrix.reindex fin3SumFin2EquivFin5 fin3SumFin2EquivFin5
        (Matrix.fromBlocks (y.1.1 * x.1.1) 0 0 (y.2.1.1 * x.2.1.1)) := rfl
  rw [hsub]
  abel

/-- Explicit injective real Lie algebra embedding
`su(3) × su(2) × ℝ →ₗ⁅ℝ⁆ su(5) ≤ gl(5,ℂ)` using the `3 + 2` block realization
and hypercharge `Y = diag(-1/3, -1/3, -1/3, 1/2, 1/2)`. -/
def smEmbedSu5 : (suN 3 × suN 2 × ℝ) →ₗ⁅ℝ⁆ suN 5 where
  toFun x := ⟨smEmbedSu5Mat x, smEmbedSu5Mat_mem x⟩
  map_add' x y := by
    apply Subtype.ext; ext i j
    obtain ⟨si, rfl⟩ := fin3SumFin2EquivFin5.surjective i
    obtain ⟨sj, rfl⟩ := fin3SumFin2EquivFin5.surjective j
    rcases si with i | i <;> rcases sj with j | j <;>
      simp [smEmbedSu5Mat, Matrix.reindex_apply, Matrix.fromBlocks, add_smul] <;> ring
  map_smul' r x := by
    apply Subtype.ext; ext i j
    obtain ⟨si, rfl⟩ := fin3SumFin2EquivFin5.surjective i
    obtain ⟨sj, rfl⟩ := fin3SumFin2EquivFin5.surjective j
    rcases si with i | i <;> rcases sj with j | j <;>
      simp [smEmbedSu5Mat, Matrix.reindex_apply, Matrix.fromBlocks, smul_smul]
  map_lie' {x y} := Subtype.ext (smEmbedSu5Mat_lie x y)

theorem smEmbedSu5_injective : Function.Injective smEmbedSu5 := by
  intro x y h
  rw [← sub_eq_zero, ← map_sub] at h
  set d := x - y
  have hd : (smEmbedSu5 d).1 = 0 := congrArg Subtype.val h
  have htr3 : (∑ i : Fin 3, (smEmbedSu5 d).1 (fin3SumFin2EquivFin5 (Sum.inl i))
      (fin3SumFin2EquivFin5 (Sum.inl i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hd]
  have hval : (∑ i : Fin 3, (smEmbedSu5 d).1 (fin3SumFin2EquivFin5 (Sum.inl i))
      (fin3SumFin2EquivFin5 (Sum.inl i))) =
      Matrix.trace d.1.1 + ((d.2.2 : ℂ) * (-Complex.I)) := by
    simp only [smEmbedSu5, smEmbedSu5Mat, LieHom.coe_mk, Matrix.add_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    have htr_d1 : ∑ x : Fin 3, d.1.1 x x = Matrix.trace d.1.1 := rfl
    rw [htr_d1]
    congr 1
    simp [fin3SumFin2EquivFin5, smHyperchargeMat, Fin.sum_univ_three]
    rw [show finSumFinEquiv (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 2) = (0 : Fin 5) from rfl,
      show finSumFinEquiv (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 2) = (1 : Fin 5) from rfl,
      show finSumFinEquiv (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin 2) = (2 : Fin 5) from rfl]
    norm_num; ring
  rw [hval, d.1.2.2, zero_add] at htr3
  have ht : d.2.2 = 0 := by
    have him := congrArg Complex.im htr3
    simp at him
    exact him
  have hd3 : d.1 = 0 := by
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun hd (fin3SumFin2EquivFin5 (Sum.inl i)))
      (fin3SumFin2EquivFin5 (Sum.inl j))
    simp [smEmbedSu5, smEmbedSu5Mat, ht] at hij
    exact hij
  have hd2 : d.2.1 = 0 := by
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun hd (fin3SumFin2EquivFin5 (Sum.inr i)))
      (fin3SumFin2EquivFin5 (Sum.inr j))
    simp [smEmbedSu5, smEmbedSu5Mat, ht] at hij
    exact hij
  have hd0 : d = 0 := Prod.ext hd3 (Prod.ext hd2 ht)
  exact sub_eq_zero.mp hd0

private lemma tensor_lie_eq_comm (u v : ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) :
    ⁅u, v⁆ = u * v - v * u := by
  let f : (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) →ₗ[ℝ]
      ((ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) →ₗ[ℝ] (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ)) :=
    (LieAlgebra.ad ℝ (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ)).toLinearMap
  let g : (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) →ₗ[ℝ]
      ((ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) →ₗ[ℝ] (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ)) :=
    { toFun := fun x => LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
      map_add' := fun x y => by ext v; simp [add_mul, mul_add]; abel
      map_smul' := fun r x => by ext v; simp [smul_mul_assoc, mul_smul_comm, smul_sub] }
  have hfg : f = g := TensorProduct.ext' fun z₁ A₁ => TensorProduct.ext' fun z₂ A₂ => by
    change (z₁ * z₂) ⊗ₜ[ℝ] (A₁ * A₂ - A₂ * A₁) =
      (z₁ ⊗ₜ[ℝ] A₁) * (z₂ ⊗ₜ[ℝ] A₂) - (z₂ ⊗ₜ[ℝ] A₂) * (z₁ ⊗ₜ[ℝ] A₁)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub, mul_comm z₂ z₁]
  exact congrArg (fun h => h u v) hfg

private def complexifyGl5RSymmLieHom :
    Matrix (Fin 5) (Fin 5) ℂ →ₗ⁅ℝ⁆ (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) where
  toFun := complexifyGl5R.symm
  map_add' := map_add complexifyGl5R.symm
  map_smul' := map_smul complexifyGl5R.symm
  map_lie' {A B} := by
    rw [tensor_lie_eq_comm]
    change complexifyGl5R.symm (A * B - B * A) =
      complexifyGl5R.symm A * complexifyGl5R.symm B -
        complexifyGl5R.symm B * complexifyGl5R.symm A
    rw [map_sub, map_mul, map_mul]

/-- Injective real Lie algebra embedding of `su(3) × su(2) × u(1)` into `(sl(5,ℝ) ⊕ ℝ) ⊗[ℝ] ℂ ≃ gl(5,ℂ)`. -/
def smEmbedComplexifiedLevi :
    (suN 3 × suN 2 × ℝ) →ₗ⁅ℝ⁆ (ℂ ⊗[ℝ] Matrix (Fin 5) (Fin 5) ℝ) :=
  complexifyGl5RSymmLieHom.comp ((suN 5).incl.comp smEmbedSu5)

theorem smEmbedComplexifiedLevi_injective : Function.Injective smEmbedComplexifiedLevi :=
  complexifyGl5R.symm.injective.comp (Subtype.val_injective.comp smEmbedSu5_injective)

/-! ## Section 3: Cartan Split `so(5) ⊕ so(5) ⊕ p` (`20 + 25 = 45`) inside `so(5,5)` -/

/-- Explicit Lie algebra isomorphism `so55EvenSubalgebra ≃ₗ⁅ℝ⁆ so(5) × so(5)` (`dim = 20`). -/
def so55EvenEquivSo5Prod :
    so55EvenSubalgebra ≃ₗ⁅ℝ⁆
      (LieAlgebra.Orthogonal.so (Fin 5) ℝ × LieAlgebra.Orthogonal.so (Fin 5) ℝ) where
  toFun X :=
    (⟨Matrix.of (fun i j => X.1.1 (Sum.inl i) (Sum.inl j)), by
      rw [LieAlgebra.Orthogonal.mem_so]
      have hT := isO55Even_transpose X.2
      ext i j
      exact congrFun (congrFun hT (Sum.inl i)) (Sum.inl j)⟩,
     ⟨Matrix.of (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)), by
      rw [LieAlgebra.Orthogonal.mem_so]
      have hT := isO55Even_transpose X.2
      ext i j
      exact congrFun (congrFun hT (Sum.inr i)) (Sum.inr j)⟩)
  invFun p :=
    ⟨⟨Matrix.fromBlocks p.1.1 0 0 p.2.1,
      (mem_so55Mat55_fromBlocks _ _ _ _).mpr
        ⟨by have hp := (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ p.1.1).mp p.1.2
            rw [hp, neg_add_cancel],
         by have hp := (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ p.2.1).mp p.2.2
            rw [hp, neg_add_cancel],
         by simp⟩⟩,
      by
        change IsO55Even (Matrix.fromBlocks p.1.1 0 0 p.2.1)
        rw [isO55Even_iff_fromBlocks]
        refine ⟨?_, ?_, rfl, rfl⟩
        · have hp := (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ p.1.1).mp p.1.2
          rw [hp, neg_add_cancel]
        · have hp := (LieAlgebra.Orthogonal.mem_so (Fin 5) ℝ p.2.1).mp p.2.2
          rw [hp, neg_add_cancel]⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    have hblk : Matrix.fromBlocks (Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
        (Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
        (Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
        (Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) = X.1.1 := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
    have he := (isO55Even_iff_fromBlocks _ _ _ _).mp (by rw [hblk]; exact X.2)
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · have h12 := congrFun (congrFun he.2.2.1 i) j; simpa [Matrix.fromBlocks] using h12.symm
    · have h21 := congrFun (congrFun he.2.2.2 i) j; simpa [Matrix.fromBlocks] using h21.symm
    · rfl
  right_inv p := by
    ext <;> simp [Matrix.fromBlocks]
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  map_lie' {X Y} := by
    have hblk : ∀ Z : so55EvenSubalgebra, Z.1.1 =
        Matrix.fromBlocks (Matrix.of fun i j => Z.1.1 (Sum.inl i) (Sum.inl j)) 0 0
          (Matrix.of fun i j => Z.1.1 (Sum.inr i) (Sum.inr j)) := fun Z => by
      have h0 : Matrix.fromBlocks (Matrix.of fun i j => Z.1.1 (Sum.inl i) (Sum.inl j))
          (Matrix.of fun i j => Z.1.1 (Sum.inl i) (Sum.inr j))
          (Matrix.of fun i j => Z.1.1 (Sum.inr i) (Sum.inl j))
          (Matrix.of fun i j => Z.1.1 (Sum.inr i) (Sum.inr j)) = Z.1.1 := by
        ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
      have he := (isO55Even_iff_fromBlocks _ _ _ _).mp (by rw [h0]; exact Z.2)
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · rfl
      · have h12 := congrFun (congrFun he.2.2.1 i) j; simpa [Matrix.fromBlocks] using h12
      · have h21 := congrFun (congrFun he.2.2.2 i) j; simpa [Matrix.fromBlocks] using h21
      · rfl
    ext
    · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl _) (Sum.inl _) =
        ((Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inl j)) *
         (Matrix.of fun i j => Y.1.1 (Sum.inl i) (Sum.inl j)) -
         (Matrix.of fun i j => Y.1.1 (Sum.inl i) (Sum.inl j)) *
         (Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inl j))) _ _
      conv_lhs => rw [hblk X, hblk Y, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_apply]
    · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inr _) (Sum.inr _) =
        ((Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) *
         (Matrix.of fun i j => Y.1.1 (Sum.inr i) (Sum.inr j)) -
         (Matrix.of fun i j => Y.1.1 (Sum.inr i) (Sum.inr j)) *
         (Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inr j))) _ _
      conv_lhs => rw [hblk X, hblk Y, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_apply]

theorem finrank_so55EvenSubalgebra :
    Module.finrank ℝ so55EvenSubalgebra = 20 := by
  rw [so55EvenEquivSo5Prod.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_so5]

/-- Symmetric Cartan complement `p ⊂ so55Mat55` (`IsO55Odd`, `finrank = 25`). -/
def cartanPSubmodule : Submodule ℝ so55Mat55 where
  carrier := { X | IsO55Odd X.1 }
  zero_mem' := ⟨by simp [IsO55Lie], by simp [IsOdd, cartanInvolution]⟩
  add_mem' {X Y} hX hY := ⟨(mem_so55Mat55_iff _).mp (so55Mat55.add_mem X.2 Y.2), by
    change cartanInvolution (X.1 + Y.1) = -(X.1 + Y.1)
    rw [cartanInvolution_add, hX.2, hY.2, neg_add]⟩
  smul_mem' r {X} hX := ⟨(mem_so55Mat55_iff _).mp (so55Mat55.smul_mem r X.2), by
    change splitMetric * (r • X.1) * splitMetric = -(r • X.1)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have hx : splitMetric * X.1 * splitMetric = -X.1 := hX.2
    rw [hx, smul_neg]⟩

/-- Linear equivalence `cartanPSubmodule ≃ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ` (`finrank = 25`). -/
def cartanPEquivMat5 : cartanPSubmodule ≃ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun X i j := X.1.1 (Sum.inl i) (Sum.inr j)
  invFun B :=
    ⟨⟨Matrix.fromBlocks 0 B Bᵀ 0,
      (mem_so55Mat55_fromBlocks _ _ _ _).mpr ⟨by simp, by simp, rfl⟩⟩,
      (isO55Odd_iff_fromBlocks _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    have h0 : Matrix.fromBlocks (Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
        (Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
        (Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
        (Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) = X.1.1 := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
    have ho := (isO55Odd_iff_fromBlocks _ _ _ _).mp (by rw [h0]; exact X.2)
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · have h11 := congrFun (congrFun ho.1 i) j; simpa [Matrix.fromBlocks] using h11.symm
    · rfl
    · have h21 := congrFun (congrFun ho.2.2 i) j
      dsimp [Matrix.fromBlocks, Matrix.transpose]
      exact h21.symm
    · have h22 := congrFun (congrFun ho.2.1 i) j; simpa [Matrix.fromBlocks] using h22.symm
  right_inv B := by ext i j; simp [Matrix.fromBlocks]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_cartanPSubmodule : Module.finrank ℝ cartanPSubmodule = 25 := by
  rw [cartanPEquivMat5.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one]

/-- Direct-sum Cartan decomposition `so(5,5) = k ⊕ p` (`20 + 25 = 45`). -/
theorem cartan_split_isCompl :
    IsCompl so55EvenSubalgebra.toSubmodule cartanPSubmodule := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro X hXk hXp
    have h1 : cartanInvolution X.1 = X.1 := hXk.2
    have h2 : cartanInvolution X.1 = -X.1 := hXp.2
    apply Subtype.ext
    have h2X : (2 : ℝ) • X.1 = 0 := by
      rw [two_smul]
      calc X.1 + X.1 = cartanInvolution X.1 - cartanInvolution X.1 := by
            conv_lhs => lhs; rw [← h1]
            conv_lhs => rhs; rw [← neg_neg X.1, ← h2]
            rfl
        _ = 0 := sub_self _
    have h0 := congrArg ((1 / 2 : ℝ) • ·) h2X
    simpa [smul_smul] using h0
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let A : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X.1 (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X.1 (Sum.inl i) (Sum.inr j)
    let C : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X.1 (Sum.inr i) (Sum.inl j)
    let D : Matrix (Fin 5) (Fin 5) ℝ := fun i j => X.1 (Sum.inr i) (Sum.inr j)
    have hXblk : Matrix.fromBlocks A B C D = X.1 := by
      ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
    have hmem := (mem_so55Mat55_fromBlocks A B C D).mp (by rw [hXblk]; exact X.2)
    let Xk : so55Mat55 :=
      ⟨Matrix.fromBlocks A 0 0 D, (mem_so55Mat55_fromBlocks A 0 0 D).mpr ⟨hmem.1, hmem.2.1, rfl⟩⟩
    let Xp : so55Mat55 :=
      ⟨Matrix.fromBlocks 0 B C 0, (mem_so55Mat55_fromBlocks 0 B C 0).mpr ⟨by simp, by simp, hmem.2.2⟩⟩
    have hXk : Xk ∈ so55EvenSubalgebra.toSubmodule :=
      (isO55Even_iff_fromBlocks A 0 0 D).mpr ⟨hmem.1, hmem.2.1, rfl, rfl⟩
    have hXp : Xp ∈ cartanPSubmodule :=
      (isO55Odd_iff_fromBlocks 0 B C 0).mpr ⟨rfl, rfl, hmem.2.2⟩
    have hsum : X = Xk + Xp := by
      apply Subtype.ext
      change X.1 = Matrix.fromBlocks A 0 0 D + Matrix.fromBlocks 0 B C 0
      rw [← hXblk]
      ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [Matrix.fromBlocks]
    rw [hsum]
    exact Submodule.add_mem_sup hXk hXp

theorem cartan_dim_sum :
    Module.finrank ℝ so55EvenSubalgebra + Module.finrank ℝ cartanPSubmodule =
      Module.finrank ℝ so55Mat55 := by
  rw [finrank_so55EvenSubalgebra, finrank_cartanPSubmodule, finrank_so55Mat55]

theorem cartan_bracket_kk {X Y : so55Mat55}
    (hX : X ∈ so55EvenSubalgebra) (hY : Y ∈ so55EvenSubalgebra) :
    ⁅X, Y⁆ ∈ so55EvenSubalgebra :=
  so55EvenSubalgebra.lie_mem hX hY

theorem cartan_bracket_kp {X Y : so55Mat55}
    (hX : X ∈ so55EvenSubalgebra) (hY : Y ∈ cartanPSubmodule) :
    ⁅X, Y⁆ ∈ cartanPSubmodule :=
  o55_even_odd hX hY

theorem cartan_bracket_pp {X Y : so55Mat55}
    (hX : X ∈ cartanPSubmodule) (hY : Y ∈ cartanPSubmodule) :
    ⁅X, Y⁆ ∈ so55EvenSubalgebra :=
  o55_odd_odd hX hY

/-! ## Section 4: T16 Non-Commutativity Witnesses -/

theorem so55Even_noncomm_witness :
    let X : so55EvenSubalgebra :=
      ⟨⟨rotPlus 0 1, rotPlus_mem_so55 0 1⟩, rotPlus_isO55Even 0 1⟩
    let Y : so55EvenSubalgebra :=
      ⟨⟨rotPlus 1 2, rotPlus_mem_so55 1 2⟩, rotPlus_isO55Even 1 2⟩
    ⁅X, Y⁆ ≠ 0 := by
  intro X Y h
  have hm := congrArg (fun Z : so55EvenSubalgebra => Z.1.1 (Sum.inl 0) (Sum.inl 2)) h
  change (rotPlus 0 1 * rotPlus 1 2 - rotPlus 1 2 * rotPlus 0 1) (Sum.inl 0) (Sum.inl 2) = 0 at hm
  simp [rotPlus, Matrix.fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply] at hm

theorem g0_noncomm_witness :
    ∃ A B : g0LieSubalgebra, ⁅A, B⁆ ≠ 0 := by
  refine ⟨g0EquivGl5.symm (Matrix.single 0 1 (1 : ℝ)),
    g0EquivGl5.symm (Matrix.single 1 0 (1 : ℝ)), ?_⟩
  intro h
  have h' := congrArg g0EquivGl5 h
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, map_zero] at h'
  have h00 := congrFun (congrFun h' 0) 0
  change ((Matrix.single 0 1 (1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
      (Matrix.single 1 0 (1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
      (Matrix.single 1 0 (1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
      (Matrix.single 0 1 (1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ)) 0 0 = 0 at h00
  simp at h00

theorem su5_sm_noncomm_witness :
    ⁅smEmbedSu5 ((0 : suN 3), su2Gen 0, (0 : ℝ)),
      smEmbedSu5 ((0 : suN 3), su2Gen 1, (0 : ℝ))⁆ ≠ 0 := by
  intro h
  have hbr : smEmbedSu5 ⁅((0 : suN 3), su2Gen 0, (0 : ℝ)),
      ((0 : suN 3), su2Gen 1, (0 : ℝ))⁆ = smEmbedSu5 0 := by
    rw [LieHom.map_lie, map_zero]
    exact h
  have h0 := smEmbedSu5_injective hbr
  have h1 := congrArg (fun x : suN 3 × suN 2 × ℝ => x.2.1.1 0 0) h0
  change ((su2Gen 0).1 * (su2Gen 1).1 - (su2Gen 1).1 * (su2Gen 0).1) 0 0 = 0 at h1
  simp [su2Gen] at h1
  have him := congrArg Complex.im h1
  simp at him
  norm_num at him

theorem mat5R_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat3C_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat5C_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

end InfoGeometry.Orthogonal.O55ParaKahlerComplexSMBridge

end noncomputable section
