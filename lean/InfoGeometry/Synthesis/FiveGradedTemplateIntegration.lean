/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.CuntzSupergradedSUSY
import InfoGeometry.Algebraic.PalevGreenSuperalgebra
import InfoGeometry.Superalgebra.StoilovaSuperPoincareBridge
import InfoGeometry.Superalgebra.StoilovaParityParaStats
import InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian
import InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
import InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison
import InfoGeometry.Synthesis.ErlangenModularGeometryCompatibility
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge
import InfoGeometry.Canonical.BerezinianSuperBarrierBridge
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 5-Graded Superalgebra Template Integration Bridge

Integrates the native Mathlib 5-graded superalgebra category (M1), the five
concrete 5-graded superalgebra families (M2), and the Part 2 invariants (M3)
with all existing repository owners:
- `FiveGradedSplit55TripotentAndSuperPoincare`: `SplitPeirceFrame ↔ TripotentFrame`
  equivalence and `LightconeCAR5.toModeTripotentFrame` on `Fock32` (`(8|16|8)`).
- `KantorTanakaSuperGrassmannian`: `3×3` Kantor–Tanaka embedding into
  `glThreeSectorObj 1 1 1`.
- `SuperPoincareSubalgebraObservables`: `lorentzBivectorOfSO13Matrix = lorentzBivectorOfMatrix`,
  `lorentzBasis`, `restFrame_pauliLubanski_sq`, `so55Obj`, `superPoincareObj`, and
  14-generator readout map.
- `CuntzSupergradedSUSY`: `cuntzMajoranaSupercharge`, `evenProj`, `oddProj`, and
  `{Q_i, Q_i} = 2 • P_i` connected to `SplitPeirceFrame` / `FiveGradedObj`.
- `PalevGreenSuperalgebra`, `StoilovaSuperPoincareBridge`, and `StoilovaParityParaStats`:
  `osp(3|2)` Green preoscillator generators (`scomm`), `osp32TripotentFrame`,
  `stoilovaLeftWing` / `stoilovaRightWing`, and `osp(2|2)` parity-parafermion/paraboson
  embedding alongside `osp14Obj` and `osp24Obj`.
- `AbstractSuperalgebraNoetherComparison`: exact identification of `noetherCharge`,
  `superNoetherCharge`, `momentumMapPairing`, `TripotentFrameParity.gamma`, and
  `cornerEmbed`.
- `BerezinianSuperBarrierBridge` & `ErlangenModularGeometryCompatibility`: Schur
  Berezinian `Φ₀` right `H`-invariance, specialization to `superBerezinianBarrier`,
  and full Erlangen compatibility.
- `SouriauPotentialMetricKKSFlowCompatibility` & `CoordinateFreeMetriplecticSouriauBridge`:
  `modularSurprisal`, `matrixKKS`, `gibbsFlowParaKahler`, `nambuToTripotentCore`,
  and `constructed_block_nambu_tripotent_metriplectic_dynamics`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FiveGradedTemplateIntegration

open scoped BigOperators Matrix
open CategoryTheory Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebraic
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.SupergradedSUSY
open InfoGeometry.Algebra.CuntzTensorQuotient
open InfoGeometry.Algebra.CuntzSuperalgebra
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian
open InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge
open InfoGeometry.Canonical.BerezinianSuperBarrierBridge
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.Thermo

/-! ## Section 1: `SplitPeirceFrame ↔ TripotentFrame` & `LightconeCAR5` (`Fock32`, `(8|16|8)`) -/

section TripotentBridge

variable {A : Type*} [Ring A]

/-- Convert a `SplitPeirceFrame A` into a `TripotentFrame A`. -/
def toTripotentFrame (F : SplitPeirceFrame A) : TripotentFrame A where
  Pp := F.Pp
  Pm := F.Pm
  hpp := F.hpp
  hmm := F.hmm
  hpm := F.hpm
  hmp := F.hmp

/-- Convert a `TripotentFrame A` into a `SplitPeirceFrame A`. -/
def ofTripotentFrame (F : TripotentFrame A) : SplitPeirceFrame A where
  Pp := F.Pp
  Pm := F.Pm
  hpp := F.hpp
  hmm := F.hmm
  hpm := F.hpm
  hmp := F.hmp

@[simp]
theorem ofTripotentFrame_toTripotentFrame (F : SplitPeirceFrame A) :
    ofTripotentFrame (toTripotentFrame F) = F := by
  cases F
  rfl

@[simp]
theorem toTripotentFrame_ofTripotentFrame (F : TripotentFrame A) :
    toTripotentFrame (ofTripotentFrame F) = F := by
  cases F
  rfl

/-- Bijective equivalence between `SplitPeirceFrame A` and `TripotentFrame A`. -/
def splitPeirceFrameEquivTripotentFrame (A : Type*) [Ring A] :
    SplitPeirceFrame A ≃ TripotentFrame A where
  toFun := toTripotentFrame
  invFun := ofTripotentFrame
  left_inv := ofTripotentFrame_toTripotentFrame
  right_inv := toTripotentFrame_ofTripotentFrame

theorem toTripotentFrame_P0_eq (F : SplitPeirceFrame A) :
    (toTripotentFrame F).P0 = F.P0 := rfl

theorem toTripotentFrame_J_eq (F : SplitPeirceFrame A) :
    (toTripotentFrame F).J = F.Z_grade := rfl

theorem toTripotentFrame_grades_eq (F : SplitPeirceFrame A) (X : A) :
    (toTripotentFrame F).gradeP2 X = F.gradeP2 X ∧
    (toTripotentFrame F).gradeP1 X = F.gradeP1 X ∧
    (toTripotentFrame F).grade0 X = F.grade0 X ∧
    (toTripotentFrame F).gradeM1 X = F.gradeM1 X ∧
    (toTripotentFrame F).gradeM2 X = F.gradeM2 X :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ofTripotentFrame_P0_eq (F : TripotentFrame A) :
    (ofTripotentFrame F).P0 = F.P0 := rfl

theorem ofTripotentFrame_Z_grade_eq (F : TripotentFrame A) :
    (ofTripotentFrame F).Z_grade = F.J := rfl

theorem ofTripotentFrame_grades_eq (F : TripotentFrame A) (X : A) :
    (ofTripotentFrame F).gradeP2 X = F.gradeP2 X ∧
    (ofTripotentFrame F).gradeP1 X = F.gradeP1 X ∧
    (ofTripotentFrame F).grade0 X = F.grade0 X ∧
    (ofTripotentFrame F).gradeM1 X = F.gradeM1 X ∧
    (ofTripotentFrame F).gradeM2 X = F.gradeM2 X :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wrap any `LightconeCAR5.toModeTripotentFrame` over an `R`-algebra `A` as a `FiveGradedObj R`. -/
@[reducible] def lightconeModeFiveGradedObj {R : Type*} [CommRing R] [Algebra R A]
    {sign : Fin 5 → ℤ} (L : LightconeCAR5 A sign) (μ ν : Fin 5)
    (isSuper : Bool := true) : FiveGradedObj R where
  A := A
  frame := ofTripotentFrame (L.toModeTripotentFrame μ ν)
  sub := ⊤
  isSuperalgebra := isSuper
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Concrete `Fock32` (`ℤ^32`) wrapping of `concreteLightconeCAR5.toModeTripotentFrame μ ν`
as a `FiveGradedObj ℤ`. -/
@[reducible] def fock32ModeFiveGradedObj (μ ν : Fin 5) (isSuper : Bool := true) : FiveGradedObj ℤ :=
  lightconeModeFiveGradedObj concreteLightconeCAR5 μ ν isSuper

theorem fock32ModeFiveGradedObj_projections (μ ν : Fin 5) (isSuper : Bool)
    (X : Module.End ℤ Fock32) :
    (fock32ModeFiveGradedObj μ ν isSuper).frame.gradeP2 X =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).gradeP2 X ∧
    (fock32ModeFiveGradedObj μ ν isSuper).frame.gradeP1 X =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).gradeP1 X ∧
    (fock32ModeFiveGradedObj μ ν isSuper).frame.grade0 X =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).grade0 X ∧
    (fock32ModeFiveGradedObj μ ν isSuper).frame.gradeM1 X =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).gradeM1 X ∧
    (fock32ModeFiveGradedObj μ ν isSuper).frame.gradeM2 X =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).gradeM2 X ∧
    (fock32ModeFiveGradedObj μ ν isSuper).frame.Z_grade =
      (concreteLightconeCAR5.toModeTripotentFrame μ ν).J :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-commutativity witness inside `fock32ModeFiveGradedObj`. -/
theorem fock32ModeFiveGradedObj_noncomm :
    concreteLightconeCAR5.plusGen 0 * concreteLightconeCAR5.minusGen 0 ≠
      concreteLightconeCAR5.minusGen 0 * concreteLightconeCAR5.plusGen 0 :=
  concreteLightconeCAR5_nontrivial.2.2.2

private lemma exists_perm_zero_one {μ ν : Fin 5} (hμν : μ ≠ ν) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = μ ∧ σ 1 = ν := by
  let τ := Equiv.swap (0 : Fin 5) μ
  by_cases h1 : τ 1 = ν
  · exact ⟨τ, by simp [τ], h1⟩
  · let σ := τ.trans (Equiv.swap (τ 1) ν)
    have hτ10 : τ 1 ≠ τ 0 := fun h => by
      have := τ.injective h
      exact absurd this (by decide)
    have hτ0 : τ 0 = μ := by simp [τ]
    have hτ1neμ : τ 1 ≠ μ := hτ0 ▸ hτ10
    refine ⟨σ, ?_, ?_⟩
    · simp only [σ, Equiv.trans_apply, hτ0]
      exact Equiv.swap_apply_of_ne_of_ne hτ1neμ.symm hμν
    · simp [σ]

private lemma filter_card_eq_of_perm (σ : Equiv.Perm (Fin 5))
    (p q : (Fin 5 → Bool) → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ b : Fin 5 → Bool, q (b ∘ σ) ↔ p b) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  let e : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
    { toFun := fun b => b ∘ σ
      invFun := fun b => b ∘ σ.symm
      left_inv := fun b => by funext i; simp
      right_inv := fun b => by funext i; simp }
  refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hpq b).mpr hb
  · intro b₁ _ b₂ _ h
    exact e.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : e.symm b ∘ σ = b := by funext i; simp [e]
    rw [← hpq (e.symm b), he]
    exact hb

/-- Exact `(8 | 16 | 8)` basis-state partition on the 32-state `Fin 5 → Bool` Fock basis
for ANY two distinct lightcone modes `μ ≠ ν` (`8` states in `P₊`, `16` in `P₀`, `8` in `P₋`). -/
theorem fock32_mode_sector_counts (μ ν : Fin 5) (hμν : μ ≠ ν) :
    (Finset.univ.filter fun b : Fin 5 → Bool => b μ = true ∧ b ν = false).card = 8 ∧
    (Finset.univ.filter fun b : Fin 5 → Bool => b μ = b ν).card = 16 ∧
    (Finset.univ.filter fun b : Fin 5 → Bool => b μ = false ∧ b ν = true).card = 8 := by
  rcases exists_perm_zero_one hμν with ⟨σ, h0, h1⟩
  have c01 :
      (Finset.univ.filter fun b : Fin 5 → Bool => b (0 : Fin 5) = true ∧ b (1 : Fin 5) = false).card = 8 ∧
      (Finset.univ.filter fun b : Fin 5 → Bool => b (0 : Fin 5) = b (1 : Fin 5)).card = 16 ∧
      (Finset.univ.filter fun b : Fin 5 → Bool => b (0 : Fin 5) = false ∧ b (1 : Fin 5) = true).card = 8 := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [filter_card_eq_of_perm σ (fun b => b μ = true ∧ b ν = false)
      (fun b => b (0 : Fin 5) = true ∧ b (1 : Fin 5) = false)
      (fun b => by simp [Function.comp_apply, h0, h1])]
    exact c01.1
  · rw [filter_card_eq_of_perm σ (fun b => b μ = b ν)
      (fun b => b (0 : Fin 5) = b (1 : Fin 5))
      (fun b => by simp [Function.comp_apply, h0, h1])]
    exact c01.2.1
  · rw [filter_card_eq_of_perm σ (fun b => b μ = false ∧ b ν = true)
      (fun b => b (0 : Fin 5) = false ∧ b (1 : Fin 5) = true)
      (fun b => by simp [Function.comp_apply, h0, h1])]
    exact c01.2.2

end TripotentBridge

/-! ## Section 2: `KantorTanakaSuperGrassmannian` `3×3` Embedding into `glThreeSectorObj 1 1 1` -/

section KantorTanakaEmbedding

/-- Index equivalence between `ThreeSectorIdx 1 1 1` and `Fin 3`. -/
def threeSector111EquivFin3 : ThreeSectorIdx 1 1 1 ≃ Fin 3 where
  toFun i := match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 2
  invFun j := match j with
    | 0 => Sum.inl 0
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inr 0)
  left_inv i := by
    rcases i with i | (i | i) <;> fin_cases i <;> rfl
  right_inv j := by
    fin_cases j <;> rfl

/-- Canonical `R`-algebra isomorphism `Matrix (Fin 3) (Fin 3) R ≃ₐ[R] GLThreeSector 1 1 1 R`. -/
def ktToGL111AlgEquiv (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) R ≃ₐ[R] GLThreeSector 1 1 1 R :=
  Matrix.reindexAlgEquiv R R threeSector111EquivFin3.symm

/-- Canonical 5-grading `SplitPeirceFrame` on `Matrix (Fin 3) (Fin 3) R` (`Pp = E 0 0`, `Pm = E 2 2`). -/
def ktSplitFrame (R : Type*) [CommRing R] : SplitPeirceFrame (Matrix (Fin 3) (Fin 3) R) where
  Pp := E 0 0
  Pm := E 2 2
  hpp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  hmm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  hpm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  hmp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]

lemma ktSplitFrame_P0 (R : Type*) [CommRing R] :
    (ktSplitFrame R).P0 = (E 1 1 : Matrix (Fin 3) (Fin 3) R) := by
  unfold SplitPeirceFrame.P0 ktSplitFrame
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E]

lemma ktSplitFrame_Z_grade (R : Type*) [CommRing R] :
    (ktSplitFrame R).Z_grade = H R := by
  unfold SplitPeirceFrame.Z_grade ktSplitFrame
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, H]

lemma ktSplitFrame_Gamma5 (R : Type*) [CommRing R] :
    (ktSplitFrame R).Gamma5 =
      (InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison.parityKT :
        Matrix (Fin 3) (Fin 3) R) := by
  unfold SplitPeirceFrame.Gamma5
  rw [ktSplitFrame_P0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ktSplitFrame, E, InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison.parityKT]

/-- The `3×3` Kantor–Tanaka algebra as an object of `FiveGradedObj R`. -/
@[reducible] def ktFiveGradedObj (R : Type*) [CommRing R] : FiveGradedObj R where
  A := Matrix (Fin 3) (Fin 3) R
  frame := ktSplitFrame R
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

theorem ktToGL111AlgEquiv_Pp (R : Type*) [CommRing R] :
    ktToGL111AlgEquiv R (ktSplitFrame R).Pp = sectorPp 1 1 1 R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [ktToGL111AlgEquiv, ktSplitFrame, E, sectorPp, threeSector111EquivFin3]

theorem ktToGL111AlgEquiv_Pm (R : Type*) [CommRing R] :
    ktToGL111AlgEquiv R (ktSplitFrame R).Pm = sectorPm 1 1 1 R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [ktToGL111AlgEquiv, ktSplitFrame, E, sectorPm, threeSector111EquivFin3]

theorem ktToGL111AlgEquiv_P0 (R : Type*) [CommRing R] :
    ktToGL111AlgEquiv R (ktSplitFrame R).P0 = sectorP0 1 1 1 R := by
  rw [← threeSectorFrame_P0 1 1 1 R]
  unfold SplitPeirceFrame.P0
  rw [map_sub, map_sub, map_one (ktToGL111AlgEquiv R), ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_Pm]
  rfl

theorem ktToGL111AlgEquiv_Z_grade (R : Type*) [CommRing R] :
    ktToGL111AlgEquiv R (H R) = Z_grade 1 1 1 R := by
  rw [← ktSplitFrame_Z_grade]
  unfold Z_grade SplitPeirceFrame.Z_grade
  rw [map_sub, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_Pm]
  rfl

theorem ktToGL111AlgEquiv_Gamma5 (R : Type*) [CommRing R] :
    ktToGL111AlgEquiv R
        (InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison.parityKT :
          Matrix (Fin 3) (Fin 3) R) =
      Gamma5 1 1 1 R := by
  rw [← ktSplitFrame_Gamma5]
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [map_add, map_sub, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_P0, ktToGL111AlgEquiv_Pm,
    threeSectorFrame_P0 1 1 1 R]
  rfl

/-- Explicit `FiveGradedHom` embedding `ktFiveGradedObj R` into `glThreeSectorObj 1 1 1 R true`,
preserving all 5 Peirce projections, `Z_grade`, `Γ₅`, and `ktSuperBracket`. -/
def ktToGL111Hom (R : Type*) [CommRing R] :
    ktFiveGradedObj R ⟶ glThreeSectorObj 1 1 1 R true where
  toNonUnitalAlgHom := (ktToGL111AlgEquiv R).toAlgHom.toNonUnitalAlgHom
  map_sub := fun _ => Submodule.mem_top
  map_gradeP2 := fun {X} _ => by
    change ktToGL111AlgEquiv R ((ktSplitFrame R).Pp * X * (ktSplitFrame R).Pm) =
      (threeSectorFrame 1 1 1 R).Pp * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pm
    rw [map_mul, map_mul, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_Pm]
    rfl
  map_gradeP1 := fun {X} _ => by
    change ktToGL111AlgEquiv R ((ktSplitFrame R).Pp * X * (ktSplitFrame R).P0 +
        (ktSplitFrame R).P0 * X * (ktSplitFrame R).Pm) =
      (threeSectorFrame 1 1 1 R).Pp * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).P0 +
      (threeSectorFrame 1 1 1 R).P0 * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pm
    rw [map_add, map_mul, map_mul, map_mul, map_mul, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_P0,
      ktToGL111AlgEquiv_Pm, threeSectorFrame_P0 1 1 1 R]
    rfl
  map_grade0 := fun {X} _ => by
    change ktToGL111AlgEquiv R ((ktSplitFrame R).Pp * X * (ktSplitFrame R).Pp +
        (ktSplitFrame R).P0 * X * (ktSplitFrame R).P0 +
        (ktSplitFrame R).Pm * X * (ktSplitFrame R).Pm) =
      (threeSectorFrame 1 1 1 R).Pp * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pp +
      (threeSectorFrame 1 1 1 R).P0 * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).P0 +
      (threeSectorFrame 1 1 1 R).Pm * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pm
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_P0, ktToGL111AlgEquiv_Pm,
      threeSectorFrame_P0 1 1 1 R]
    rfl
  map_gradeM1 := fun {X} _ => by
    change ktToGL111AlgEquiv R ((ktSplitFrame R).P0 * X * (ktSplitFrame R).Pp +
        (ktSplitFrame R).Pm * X * (ktSplitFrame R).P0) =
      (threeSectorFrame 1 1 1 R).P0 * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pp +
      (threeSectorFrame 1 1 1 R).Pm * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).P0
    rw [map_add, map_mul, map_mul, map_mul, map_mul, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_P0,
      ktToGL111AlgEquiv_Pm, threeSectorFrame_P0 1 1 1 R]
    rfl
  map_gradeM2 := fun {X} _ => by
    change ktToGL111AlgEquiv R ((ktSplitFrame R).Pm * X * (ktSplitFrame R).Pp) =
      (threeSectorFrame 1 1 1 R).Pm * ktToGL111AlgEquiv R X * (threeSectorFrame 1 1 1 R).Pp
    rw [map_mul, map_mul, ktToGL111AlgEquiv_Pp, ktToGL111AlgEquiv_Pm]
    rfl
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (ktToGL111AlgEquiv R).toAlgHom.toNonUnitalAlgHom rfl p q _ _

/-- Canonical `ThreeSectorRealization` of `ktFiveGradedObj R` inside `gl(1|1|1)`. -/
def ktThreeSectorRealization (R : Type*) [CommRing R] :
    ThreeSectorRealization (ktFiveGradedObj R) 1 1 1 where
  hom := ktToGL111Hom R
  injective := (ktToGL111AlgEquiv R).injective

theorem ktToGL111_supertrace_and_bracket (R : Type*) [CommRing R]
    (p q : Bool) (X Y : Matrix (Fin 3) (Fin 3) R) :
    supertraceThreeSector (ktToGL111AlgEquiv R X) = KantorTanakaSuperGrassmannian.supertrace X ∧
    ktToGL111AlgEquiv R (ktSuperBracket p q X Y) =
      gradedBracket true p q (ktToGL111AlgEquiv R X) (ktToGL111AlgEquiv R Y) ∧
    (X ∈ gradeSubmodule R 2 →
      (threeSectorFrame 1 1 1 R).gradeP2 (ktToGL111AlgEquiv R X) = ktToGL111AlgEquiv R X) ∧
    (X ∈ gradeSubmodule R 1 →
      (threeSectorFrame 1 1 1 R).gradeP1 (ktToGL111AlgEquiv R X) = ktToGL111AlgEquiv R X) ∧
    (X ∈ gradeSubmodule R 0 →
      (threeSectorFrame 1 1 1 R).grade0 (ktToGL111AlgEquiv R X) = ktToGL111AlgEquiv R X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [supertraceThreeSector_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ktToGL111AlgEquiv, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, threeSector111EquivFin3]
    rfl
  · cases p <;> cases q <;>
      simp [ktSuperBracket, gradedBracket, SupergradedBracket.superBracket,
        SupergradedBracket.commutator, SupergradedBracket.anticommutator,
        map_add, map_sub, map_mul]
  · intro hX
    have hP2 : (ktSplitFrame R).gradeP2 X = X := by
      ext i j
      have hsub : ∀ a b : Fin 3, matrixWeight a b ≠ 2 → X a b = 0 := hX
      fin_cases i <;> fin_cases j <;>
        simp [SplitPeirceFrame.gradeP2, ktSplitFrame, E, Matrix.mul_apply,
          hsub 0 0 (by simp [matrixWeight]), hsub 0 1 (by simp [matrixWeight]), hsub 1 0 (by simp [matrixWeight]),
          hsub 1 1 (by simp [matrixWeight]), hsub 1 2 (by simp [matrixWeight]), hsub 2 0 (by simp [matrixWeight]),
          hsub 2 1 (by decide), hsub 2 2 (by decide)]
    have hmap := (ktToGL111Hom R).map_gradeP2 (X := X) Submodule.mem_top
    change ktToGL111AlgEquiv R ((ktSplitFrame R).gradeP2 X) =
      (threeSectorFrame 1 1 1 R).gradeP2 (ktToGL111AlgEquiv R X) at hmap
    rw [← hmap, hP2]
  · intro hX
    have hP1 : (ktSplitFrame R).gradeP1 X = X := by
      rw [SplitPeirceFrame.gradeP1, ktSplitFrame_P0]
      ext i j
      have hsub : ∀ a b : Fin 3, matrixWeight a b ≠ 1 → X a b = 0 := hX
      fin_cases i <;> fin_cases j <;>
        simp [ktSplitFrame, E, Matrix.mul_apply,
          hsub 0 0 (by simp [matrixWeight]), hsub 0 2 (by simp [matrixWeight]), hsub 1 0 (by simp [matrixWeight]),
          hsub 1 1 (by simp [matrixWeight]), hsub 2 0 (by simp [matrixWeight]), hsub 2 1 (by simp [matrixWeight]),
          hsub 2 2 (by decide)]
    have hmap := (ktToGL111Hom R).map_gradeP1 (X := X) Submodule.mem_top
    change ktToGL111AlgEquiv R ((ktSplitFrame R).gradeP1 X) =
      (threeSectorFrame 1 1 1 R).gradeP1 (ktToGL111AlgEquiv R X) at hmap
    rw [← hmap, hP1]
  · intro hX
    have h0 : (ktSplitFrame R).grade0 X = X := by
      rw [SplitPeirceFrame.grade0, ktSplitFrame_P0]
      ext i j
      have hsub : ∀ a b : Fin 3, matrixWeight a b ≠ 0 → X a b = 0 := hX
      fin_cases i <;> fin_cases j <;>
        simp [ktSplitFrame, E, Matrix.mul_apply,
          hsub 0 1 (by simp [matrixWeight]), hsub 0 2 (by simp [matrixWeight]), hsub 1 0 (by simp [matrixWeight]),
          hsub 1 2 (by simp [matrixWeight]), hsub 2 0 (by simp [matrixWeight]), hsub 2 1 (by simp [matrixWeight])]
    have hmap := (ktToGL111Hom R).map_grade0 (X := X) Submodule.mem_top
    change ktToGL111AlgEquiv R ((ktSplitFrame R).grade0 X) =
      (threeSectorFrame 1 1 1 R).grade0 (ktToGL111AlgEquiv R X) at hmap
    rw [← hmap, h0]

theorem ktFiveGradedObj_noncomm (R : Type*) [CommRing R] [Nontrivial R] :
    (E 0 1 : Matrix (Fin 3) (Fin 3) R) * E 1 0 ≠ E 1 0 * E 0 1 :=
  kt_matrix_noncomm

end KantorTanakaEmbedding

/-! ## Section 3: `SuperPoincareSubalgebraObservables` ↔ `so55Obj`, `superPoincareObj`, & M3 Casimirs -/

section SuperPoincareObservablesBridge

/-- Exact equality between M3's `lorentzBivectorOfSO13Matrix` and
`SuperPoincareSubalgebraObservables.lorentzBivectorOfMatrix`. -/
theorem lorentzBivectorOfSO13Matrix_eq_lorentzBivectorOfMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) :
    lorentzBivectorOfSO13Matrix M =
      SuperPoincareSubalgebraObservables.lorentzBivectorOfMatrix M := by
  unfold lorentzBivectorOfSO13Matrix SuperPoincareSubalgebraObservables.lorentzBivectorOfMatrix
    SuperPoincareSubalgebraObservables.etaSign
  simp

theorem isInSO13_iff_isInSO13Mat (X : Matrix (Fin 4) (Fin 4) ℝ) :
    SuperPoincareSubalgebraObservables.IsInSO13 X ↔ IsInSO13Mat X := Iff.rfl

theorem minkowskiSq_eq_firstCasimir (v : Fin 4 → ℝ) :
    SuperPoincareSubalgebraObservables.minkowskiSq v = firstCasimir v := by
  unfold SuperPoincareSubalgebraObservables.minkowskiSq firstCasimir pairDot minkowskiLower
  simp [SuperPoincareSubalgebraObservables.etaSign, Fin.sum_univ_four]
  ring

theorem sp_pauliLubanski_eq_part2 (M : Matrix (Fin 4) (Fin 4) ℝ) (P : Fin 4 → ℝ) :
    SuperPoincareSubalgebraObservables.pauliLubanski M P =
      InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski
        P (lorentzBivectorOfSO13Matrix M) := by
  unfold SuperPoincareSubalgebraObservables.pauliLubanski
  rw [lorentzBivectorOfSO13Matrix_eq_lorentzBivectorOfMatrix]

/-- Connects `lorentzBasis` (`Fin 6`) to `so55Obj` (`g₀ ∩ so(5,5)`), `restFrame_pauliLubanski_sq`,
and M3's `so13_infinitesimal_preserves_secondCasimir`. -/
theorem lorentzBasis_so55_and_casimir_bridge
    (i j : Fin 6) (P : FourVector) (M0 : ℝ) :
    so55LorentzEmbed (SuperPoincareSubalgebraObservables.lorentzBasis i) ∈ so55Obj.sub ∧
    so55LorentzEmbed (SuperPoincareSubalgebraObservables.lorentzBasis i) ∈ grade0Submodule 4 2 4 ℝ ∧
    IsInSO13Mat (SuperPoincareSubalgebraObservables.lorentzBasis i) ∧
    so55LorentzEmbed (SuperPoincareSubalgebraObservables.lorentzBasis i *
        SuperPoincareSubalgebraObservables.lorentzBasis j -
        SuperPoincareSubalgebraObservables.lorentzBasis j *
        SuperPoincareSubalgebraObservables.lorentzBasis i) =
      SupergradedBracket.commutator
        (so55LorentzEmbed (SuperPoincareSubalgebraObservables.lorentzBasis i))
        (so55LorentzEmbed (SuperPoincareSubalgebraObservables.lorentzBasis j)) ∧
    secondCasimir ![M0, 0, 0, 0]
        (lorentzBivectorOfSO13Matrix (SuperPoincareSubalgebraObservables.lorentzBasis i)) =
      -(M0 ^ 2 * (SuperPoincareSubalgebraObservables.lorentzBasis i 2 3 ^ 2 +
        SuperPoincareSubalgebraObservables.lorentzBasis i 3 1 ^ 2 +
        SuperPoincareSubalgebraObservables.lorentzBasis i 1 2 ^ 2)) ∧
    pairDot
        (minkowskiLower
          (InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski P
            (lorentzBivectorOfSO13Matrix (SuperPoincareSubalgebraObservables.lorentzBasis j))))
        (InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski
            (SuperPoincareSubalgebraObservables.lorentzBasis i *ᵥ P)
            (lorentzBivectorOfSO13Matrix (SuperPoincareSubalgebraObservables.lorentzBasis j)) +
          InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski P
            (lorentzBivectorOfSO13Matrix
              (SuperPoincareSubalgebraObservables.lorentzBasis i *
                SuperPoincareSubalgebraObservables.lorentzBasis j -
               SuperPoincareSubalgebraObservables.lorentzBasis j *
                SuperPoincareSubalgebraObservables.lorentzBasis i))) = 0 := by
  have hi : IsInSO13Mat (SuperPoincareSubalgebraObservables.lorentzBasis i) :=
    (isInSO13_iff_isInSO13Mat _).mp (SuperPoincareSubalgebraObservables.lorentzBasis_mem_so13 i)
  have hj : IsInSO13Mat (SuperPoincareSubalgebraObservables.lorentzBasis j) :=
    (isInSO13_iff_isInSO13Mat _).mp (SuperPoincareSubalgebraObservables.lorentzBasis_mem_so13 j)
  have hrest := SuperPoincareSubalgebraObservables.restFrame_pauliLubanski_sq
    (SuperPoincareSubalgebraObservables.lorentzBasis i) M0
  have hsec : secondCasimir ![M0, 0, 0, 0]
      (lorentzBivectorOfSO13Matrix (SuperPoincareSubalgebraObservables.lorentzBasis i)) =
      SuperPoincareSubalgebraObservables.minkowskiSq
        (SuperPoincareSubalgebraObservables.pauliLubanski
          (SuperPoincareSubalgebraObservables.lorentzBasis i) ![M0, 0, 0, 0]) := by
    rw [minkowskiSq_eq_firstCasimir, sp_pauliLubanski_eq_part2]
    rfl
  refine ⟨so55LorentzEmbed_mem _, so55LorentzEmbed_mem_grade0 _, hi,
    (so55LorentzEmbed_commutator _ _).symm, ?_, ?_⟩
  · rw [hsec]
    exact hrest.2
  · exact so13_infinitesimal_preserves_secondCasimir
      (SuperPoincareSubalgebraObservables.lorentzBasis i)
      (SuperPoincareSubalgebraObservables.lorentzBasis j) hi hj P

/-- Realization of all 14 `SuperPoincareGenerator` labels inside `superPoincareObj.sub` (`(2|1|2)`). -/
def superPoincareGeneratorMat :
    SuperPoincareSubalgebraObservables.SuperPoincareGenerator → GLThreeSector 2 1 2 ℂ
  | .P0 => sl41P 0
  | .P1 => sl41P 1
  | .P2 => sl41P 2
  | .P3 => sl41P 3
  | .M01 => weylK 0
  | .M02 => weylK 1
  | .M03 => weylK 2
  | .M23 => weylJ 0
  | .M13 => -weylJ 1
  | .M12 => weylJ 2
  | .Q1 => sl41Q 0
  | .Q2 => sl41Q 1
  | .Qbar1 => sl41Qb 0
  | .Qbar2 => sl41Qb 1

theorem superPoincareGeneratorMat_mem
    (g : SuperPoincareSubalgebraObservables.SuperPoincareGenerator) :
    superPoincareGeneratorMat g ∈ superPoincareObj.sub := by
  cases g with
  | P0 => exact sl41P_mem_superPoincare 0
  | P1 => exact sl41P_mem_superPoincare 1
  | P2 => exact sl41P_mem_superPoincare 2
  | P3 => exact sl41P_mem_superPoincare 3
  | M01 => exact weylK_mem_superPoincare 0
  | M02 => exact weylK_mem_superPoincare 1
  | M03 => exact weylK_mem_superPoincare 2
  | M23 => exact weylJ_mem_superPoincare 0
  | M13 => exact superPoincareSubmodule.neg_mem (weylJ_mem_superPoincare 1)
  | M12 => exact weylJ_mem_superPoincare 2
  | Q1 => exact sl41Q_mem_superPoincare 0
  | Q2 => exact sl41Q_mem_superPoincare 1
  | Qbar1 => exact sl41Qb_mem_superPoincare 0
  | Qbar2 => exact sl41Qb_mem_superPoincare 1

theorem superPoincareGeneratorMat_parity_and_readout
    (ρ : GLThreeSector 2 1 2 ℂ)
    (g : SuperPoincareSubalgebraObservables.SuperPoincareGenerator) :
    parityCond superPoincareObj.frame (SuperPoincareSubalgebraObservables.generatorIsOdd g)
        (superPoincareGeneratorMat g) ∧
    SuperPoincareSubalgebraObservables.operatorReadout (n := Fintype.card (ThreeSectorIdx 2 1 2))
        (Matrix.reindex (Fintype.equivFin (ThreeSectorIdx 2 1 2))
          (Fintype.equivFin (ThreeSectorIdx 2 1 2)) ρ)
        (fun h => some (Matrix.reindex (Fintype.equivFin (ThreeSectorIdx 2 1 2))
          (Fintype.equivFin (ThreeSectorIdx 2 1 2)) (superPoincareGeneratorMat h))) g =
      some (FiveGradedPart2Invariants.noetherCharge ρ (superPoincareGeneratorMat g)) := by
  have hpar : parityCond superPoincareObj.frame
      (SuperPoincareSubalgebraObservables.generatorIsOdd g)
      (superPoincareGeneratorMat g) := by
    have heven_P : ∀ μ : Fin 4, parityCond (threeSectorFrame 2 1 2 ℂ) false (sl41P μ) := by
      intro μ
      rw [← sl41P_mem_gradeP2 μ]
      exact parityCond_gradeP2 _ _
    have heven_J : ∀ k : Fin 3, parityCond (threeSectorFrame 2 1 2 ℂ) false (weylJ k) := by
      intro k
      have hk : weylJ k ∈ grade0Submodule 2 1 2 ℂ := by
        rw [weylJ, mem_grade0Submodule_iff]; simp
      change (threeSectorFrame 2 1 2 ℂ).grade0 (weylJ k) = weylJ k at hk
      rw [← hk]
      exact parityCond_grade0 _ _
    have heven_K : ∀ k : Fin 3, parityCond (threeSectorFrame 2 1 2 ℂ) false (weylK k) := by
      intro k
      have hk : weylK k ∈ grade0Submodule 2 1 2 ℂ := by
        rw [weylK, mem_grade0Submodule_iff]; simp
      change (threeSectorFrame 2 1 2 ℂ).grade0 (weylK k) = weylK k at hk
      rw [← hk]
      exact parityCond_grade0 _ _
    have hodd_Q : ∀ a : Fin 2, parityCond (threeSectorFrame 2 1 2 ℂ) true (sl41Q a) := by
      intro a
      rw [← sl41Q_mem_gradeP1 a]
      exact parityCond_gradeP1 _ _
    have hodd_Qb : ∀ b : Fin 2, parityCond (threeSectorFrame 2 1 2 ℂ) true (sl41Qb b) := by
      intro b
      rw [← sl41Qb_mem_gradeP1 b]
      exact parityCond_gradeP1 _ _
    cases g with
    | P0 => exact heven_P 0
    | P1 => exact heven_P 1
    | P2 => exact heven_P 2
    | P3 => exact heven_P 3
    | M01 => exact heven_K 0
    | M02 => exact heven_K 1
    | M03 => exact heven_K 2
    | M23 => exact heven_J 0
    | M13 =>
      have h1 := heven_J 1
      change parityCond (threeSectorFrame 2 1 2 ℂ) false (weylJ 1) at h1
      unfold parityCond at h1 ⊢
      simp only [SuperPoincareSubalgebraObservables.generatorIsOdd, Bool.false_eq_true,
        ↓reduceIte, superPoincareGeneratorMat] at h1 ⊢
      change (threeSectorFrame 2 1 2 ℂ).Gamma5 * (-weylJ 1) *
          (threeSectorFrame 2 1 2 ℂ).Gamma5 = -weylJ 1
      rw [mul_neg, neg_mul, h1]
    | M12 => exact heven_J 2
    | Q1 => exact hodd_Q 0
    | Q2 => exact hodd_Q 1
    | Qbar1 => exact hodd_Qb 0
    | Qbar2 => exact hodd_Qb 1
  refine ⟨hpar, ?_⟩
  rw [SuperPoincareSubalgebraObservables.operatorReadout_of_operator _ _ _ g rfl]
  congr 1
  let e := Fintype.equivFin (ThreeSectorIdx 2 1 2)
  change Matrix.trace (Matrix.reindex e e ρ * Matrix.reindex e e (superPoincareGeneratorMat g)) =
    Matrix.trace (ρ * superPoincareGeneratorMat g)
  have hmul : Matrix.reindex e e ρ * Matrix.reindex e e (superPoincareGeneratorMat g) =
      Matrix.reindex e e (ρ * superPoincareGeneratorMat g) := by
    simp
  rw [hmul]
  simp only [Matrix.reindex_apply, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => (ρ * superPoincareGeneratorMat g) i i)

theorem superPoincareObservables_noncomm :
    SuperPoincareSubalgebraObservables.lorRot12 * SuperPoincareSubalgebraObservables.lorRot23 ≠
      SuperPoincareSubalgebraObservables.lorRot23 * SuperPoincareSubalgebraObservables.lorRot12 :=
  SuperPoincareSubalgebraObservables.lorRot12_lorRot23_noncomm

end SuperPoincareObservablesBridge

/-! ## Section 4: `CuntzSupergradedSUSY` Integration -/

section CuntzSUSYBridge

/-- Linear projector `evenProj n` on `CuntzAlg n`. -/
def cuntzEvenProjLinear (n : ℕ) : Module.End ℂ (CuntzAlg n) where
  toFun x := evenProj n x
  map_add' x y := by
    unfold evenProj
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' c x := by
    unfold evenProj
    rw [map_smul, ← smul_add, smul_comm]
    rfl

/-- Linear projector `oddProj n` on `CuntzAlg n`. -/
def cuntzOddProjLinear (n : ℕ) : Module.End ℂ (CuntzAlg n) where
  toFun x := oddProj n x
  map_add' x y := by
    unfold oddProj
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' c x := by
    unfold oddProj
    rw [map_smul, ← smul_sub, smul_comm]
    rfl

private lemma cuntzEvenProj_idem (n : ℕ) (x : CuntzAlg n) :
    evenProj n (evenProj n x) = evenProj n x := by
  have hp := parity_evenProj n x
  have hdef : evenProj n (evenProj n x) =
      (1 / 2 : ℂ) • (evenProj n x + parity n (evenProj n x)) := rfl
  rw [hdef, hp, ← two_smul ℂ (evenProj n x), smul_smul]
  norm_num

/-- `SplitPeirceFrame` on `Module.End ℂ (CuntzAlg n)` induced by `evenProj` (`Pp`) and
`oddProj` (`P0 = 1 - Pp`, `Pm = 0`), whose `Gamma5 = evenProj - oddProj` is `parity n`. -/
def cuntzParitySplitFrame (n : ℕ) :
    SplitPeirceFrame (Module.End ℂ (CuntzAlg n)) where
  Pp := cuntzEvenProjLinear n
  Pm := 0
  hpp := LinearMap.ext (cuntzEvenProj_idem n)
  hmm := zero_mul 0
  hpm := mul_zero _
  hmp := zero_mul _

lemma cuntzParitySplitFrame_P0 (n : ℕ) :
    (cuntzParitySplitFrame n).P0 = cuntzOddProjLinear n := by
  apply LinearMap.ext
  intro x
  change x - evenProj n x - 0 = oddProj n x
  rw [sub_zero]
  exact (eq_sub_of_add_eq' (evenProj_add_oddProj n x)).symm

lemma cuntzParitySplitFrame_Gamma5_apply (n : ℕ) (x : CuntzAlg n) :
    (cuntzParitySplitFrame n).Gamma5 x = parity n x := by
  unfold SplitPeirceFrame.Gamma5
  rw [cuntzParitySplitFrame_P0]
  change evenProj n x - oddProj n x + 0 = parity n x
  unfold evenProj oddProj
  rw [add_zero, smul_add, smul_sub]
  have h1 : (1 / 2 : ℂ) • x - (1 / 2 : ℂ) • x = 0 := sub_self _
  calc (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • parity n x - ((1 / 2 : ℂ) • x - (1 / 2 : ℂ) • parity n x)
      = ((1 / 2 : ℂ) • x - (1 / 2 : ℂ) • x) + ((1 / 2 : ℂ) • parity n x + (1 / 2 : ℂ) • parity n x) := by
          abel
    _ = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • parity n x := by rw [h1, zero_add, ← add_smul]
    _ = parity n x := by rw [show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, one_smul]

/-- `Module.End ℂ (CuntzAlg n)` equipped with `cuntzParitySplitFrame n` as a `FiveGradedObj ℂ`. -/
@[reducible] def cuntzEndFiveGradedObj (n : ℕ) : FiveGradedObj ℂ where
  A := Module.End ℂ (CuntzAlg n)
  frame := cuntzParitySplitFrame n
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Left regular representation `x ↦ (y ↦ x * y)` of `CuntzAlg n` in `Module.End ℂ (CuntzAlg n)`. -/
def cuntzLeftMul (n : ℕ) : CuntzAlg n →ₐ[ℂ] Module.End ℂ (CuntzAlg n) :=
  Algebra.lmul ℂ (CuntzAlg n)

theorem cuntzLeftMul_Gamma5_conj (n : ℕ) (x : CuntzAlg n) :
    (cuntzParitySplitFrame n).Gamma5 * cuntzLeftMul n x * (cuntzParitySplitFrame n).Gamma5 =
      cuntzLeftMul n (parity n x) := by
  apply LinearMap.ext
  intro y
  change (cuntzParitySplitFrame n).Gamma5 (cuntzLeftMul n x ((cuntzParitySplitFrame n).Gamma5 y)) =
    cuntzLeftMul n (parity n x) y
  rw [cuntzParitySplitFrame_Gamma5_apply, cuntzParitySplitFrame_Gamma5_apply]
  change parity n (x * parity n y) = parity n x * y
  rw [map_mul, parity_sq]

private lemma cuntz_evenProj_add (n : ℕ) (a b : CuntzAlg n) :
    evenProj n (a + b) = evenProj n a + evenProj n b :=
  (cuntzEvenProjLinear n).map_add a b

private lemma cuntz_oddProj_add (n : ℕ) (a b : CuntzAlg n) :
    oddProj n (a + b) = oddProj n a + oddProj n b :=
  (cuntzOddProjLinear n).map_add a b

private lemma evenProj_eq_self_of_parity {n : ℕ} {z : CuntzAlg n} (hz : parity n z = z) :
    evenProj n z = z := by
  have hdef : evenProj n z = (1 / 2 : ℂ) • (z + parity n z) := rfl
  rw [hdef, hz, ← two_smul ℂ z, smul_smul]
  norm_num

private lemma evenProj_eq_zero_of_parity {n : ℕ} {z : CuntzAlg n} (hz : parity n z = -z) :
    evenProj n z = 0 := by
  have hdef : evenProj n z = (1 / 2 : ℂ) • (z + parity n z) := rfl
  rw [hdef, hz, add_neg_cancel, smul_zero]

private lemma oddProj_eq_self_of_parity {n : ℕ} {z : CuntzAlg n} (hz : parity n z = -z) :
    oddProj n z = z := by
  have hdef : oddProj n z = (1 / 2 : ℂ) • (z - parity n z) := rfl
  rw [hdef, hz, sub_neg_eq_add, ← two_smul ℂ z, smul_smul]
  norm_num

private lemma oddProj_eq_zero_of_parity {n : ℕ} {z : CuntzAlg n} (hz : parity n z = z) :
    oddProj n z = 0 := by
  have hdef : oddProj n z = (1 / 2 : ℂ) • (z - parity n z) := rfl
  rw [hdef, hz, sub_self, smul_zero]

theorem cuntzLeftMul_evenProj_and_oddProj (n : ℕ) (x : CuntzAlg n) :
    cuntzLeftMul n (evenProj n x) =
      (cuntzParitySplitFrame n).grade0 (cuntzLeftMul n x) ∧
    cuntzLeftMul n (oddProj n x) =
      (cuntzParitySplitFrame n).gradeP1 (cuntzLeftMul n x) +
      (cuntzParitySplitFrame n).gradeM1 (cuntzLeftMul n x) := by
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro y
    have hy := evenProj_add_oddProj n y
    have he := parity_evenProj n y
    have ho := parity_oddProj n y
    have hx_e := parity_evenProj n x
    have hx_o := parity_oddProj n x
    simp only [SplitPeirceFrame.grade0, LinearMap.add_apply, cuntzParitySplitFrame_P0]
    change evenProj n x * y =
      evenProj n (x * evenProj n y) + oddProj n (x * oddProj n y) +
        (0 : Module.End ℂ (CuntzAlg n)) (x * (0 : Module.End ℂ (CuntzAlg n)) y)
    simp only [LinearMap.zero_apply, add_zero]
    have hsplit : x = evenProj n x + oddProj n x := (evenProj_add_oddProj n x).symm
    have h1 : evenProj n (x * evenProj n y) = evenProj n x * evenProj n y := by
      conv_lhs => rw [hsplit, add_mul, cuntz_evenProj_add]
      have ha : parity n (evenProj n x * evenProj n y) = evenProj n x * evenProj n y := by
        rw [map_mul, hx_e, he]
      have hb : parity n (oddProj n x * evenProj n y) = -(oddProj n x * evenProj n y) := by
        rw [map_mul, hx_o, he]
        exact neg_mul (oddProj n x) (evenProj n y)
      rw [evenProj_eq_self_of_parity ha, evenProj_eq_zero_of_parity hb, add_zero]
    have h2 : oddProj n (x * oddProj n y) = evenProj n x * oddProj n y := by
      conv_lhs => rw [hsplit, add_mul, cuntz_oddProj_add]
      have ha : parity n (evenProj n x * oddProj n y) = -(evenProj n x * oddProj n y) := by
        rw [map_mul, hx_e, ho]
        exact mul_neg (evenProj n x) (oddProj n y)
      have hb : parity n (oddProj n x * oddProj n y) = oddProj n x * oddProj n y := by
        rw [map_mul, hx_o, ho]
        exact neg_mul_neg (oddProj n x) (oddProj n y)
      rw [oddProj_eq_self_of_parity ha, oddProj_eq_zero_of_parity hb, add_zero]
    rw [h1, h2, ← mul_add, hy]
  · apply LinearMap.ext
    intro y
    have hy := evenProj_add_oddProj n y
    have he := parity_evenProj n y
    have ho := parity_oddProj n y
    have hx_e := parity_evenProj n x
    have hx_o := parity_oddProj n x
    simp only [SplitPeirceFrame.gradeP1, SplitPeirceFrame.gradeM1, LinearMap.add_apply,
      cuntzParitySplitFrame_P0]
    change oddProj n x * y =
      (evenProj n (x * oddProj n y) + oddProj n (x * (0 : Module.End ℂ (CuntzAlg n)) y)) +
      (oddProj n (x * evenProj n y) + (0 : Module.End ℂ (CuntzAlg n)) (x * oddProj n y))
    simp only [LinearMap.zero_apply, mul_zero, add_zero]
    have hzero : oddProj n 0 = 0 := (cuntzOddProjLinear n).map_zero
    rw [hzero, add_zero]
    have hsplit : x = evenProj n x + oddProj n x := (evenProj_add_oddProj n x).symm
    have h1 : evenProj n (x * oddProj n y) = oddProj n x * oddProj n y := by
      conv_lhs => rw [hsplit, add_mul, cuntz_evenProj_add]
      have ha : parity n (evenProj n x * oddProj n y) = -(evenProj n x * oddProj n y) := by
        rw [map_mul, hx_e, ho]
        exact mul_neg (evenProj n x) (oddProj n y)
      have hb : parity n (oddProj n x * oddProj n y) = oddProj n x * oddProj n y := by
        rw [map_mul, hx_o, ho]
        exact neg_mul_neg (oddProj n x) (oddProj n y)
      rw [evenProj_eq_zero_of_parity ha, evenProj_eq_self_of_parity hb, zero_add]
    have h2 : oddProj n (x * evenProj n y) = oddProj n x * evenProj n y := by
      conv_lhs => rw [hsplit, add_mul, cuntz_oddProj_add]
      have ha : parity n (evenProj n x * evenProj n y) = evenProj n x * evenProj n y := by
        rw [map_mul, hx_e, he]
      have hb : parity n (oddProj n x * evenProj n y) = -(oddProj n x * evenProj n y) := by
        rw [map_mul, hx_o, he]
        exact neg_mul (oddProj n x) (evenProj n y)
      rw [oddProj_eq_zero_of_parity ha, oddProj_eq_self_of_parity hb, zero_add]
    rw [h1, h2, add_comm, ← mul_add, hy]

theorem cuntzMajorana_supercharge_fiveGraded (n : ℕ) (i : Fin n) :
    let Q := cuntzMajoranaSupercharge n i
    let P := cuntzSuperMomentum n i
    parityCond (cuntzParitySplitFrame n) true (cuntzLeftMul n Q) ∧
    gradedBracket true true true (cuntzLeftMul n Q) (cuntzLeftMul n Q) =
      cuntzLeftMul n ((2 : ℂ) • P) ∧
    (cuntzParitySplitFrame n).grade0 (cuntzLeftMul n ((2 : ℂ) • P)) =
      cuntzLeftMul n ((2 : ℂ) • P) := by
  intro Q P
  have hparQ : parityCond (cuntzParitySplitFrame n) true (cuntzLeftMul n Q) := by
    unfold parityCond
    simp only [↓reduceIte]
    rw [cuntzLeftMul_Gamma5_conj, parity_cuntzMajoranaSupercharge, map_neg]
  have hanticomm := cuntz_anticommutator_generates_momentum n i
  have hbr : gradedBracket true true true (cuntzLeftMul n Q) (cuntzLeftMul n Q) =
      cuntzLeftMul n ((2 : ℂ) • P) := by
    unfold gradedBracket SupergradedBracket.superBracket SupergradedBracket.anticommutator
    dsimp
    rw [← map_mul, ← map_add]
    exact congrArg (cuntzLeftMul n) hanticomm
  have hsec := cuntz_anticommutator_parity_sector n i
  have h0 : (cuntzParitySplitFrame n).grade0 (cuntzLeftMul n ((2 : ℂ) • P)) =
      cuntzLeftMul n ((2 : ℂ) • P) := by
    have hev : evenProj n ((2 : ℂ) • P) = (2 : ℂ) • P := by
      dsimp [P]
      rw [← hanticomm]
      exact hsec.1
    rw [← (cuntzLeftMul_evenProj_and_oddProj n ((2 : ℂ) • P)).1, hev]
  exact ⟨hparQ, hbr, h0⟩

/-- Direct `SplitPeirceFrame (CuntzAlg n)` built from orthogonal Cuntz range projectors
`P_i = S_i S_i†` and `P_j = S_j S_j†` for distinct `i ≠ j : Fin n`. -/
def cuntzRangeSplitFrame (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    SplitPeirceFrame (CuntzAlg n) where
  Pp := cuntzS n i * cuntzSdag n i
  Pm := cuntzS n j * cuntzSdag n j
  hpp := by
    calc (cuntzS n i * cuntzSdag n i) * (cuntzS n i * cuntzSdag n i)
        = cuntzS n i * (cuntzSdag n i * cuntzS n i) * cuntzSdag n i := by noncomm_ring
      _ = cuntzS n i * 1 * cuntzSdag n i := by rw [cuntz_isometry]
      _ = cuntzS n i * cuntzSdag n i := by rw [mul_one]
  hmm := by
    calc (cuntzS n j * cuntzSdag n j) * (cuntzS n j * cuntzSdag n j)
        = cuntzS n j * (cuntzSdag n j * cuntzS n j) * cuntzSdag n j := by noncomm_ring
      _ = cuntzS n j * 1 * cuntzSdag n j := by rw [cuntz_isometry]
      _ = cuntzS n j * cuntzSdag n j := by rw [mul_one]
  hpm := by
    have h1 : (cuntzS n i * cuntzSdag n i) * (cuntzS n j * cuntzSdag n j) = 0 := by
      calc (cuntzS n i * cuntzSdag n i) * (cuntzS n j * cuntzSdag n j)
          = cuntzS n i * (cuntzSdag n i * cuntzS n j) * cuntzSdag n j := by noncomm_ring
        _ = cuntzS n i * 0 * cuntzSdag n j := by
              rw [cuntz_distinct_orthogonal n hij]
        _ = 0 := by simp
    exact h1
  hmp := by
    have h2 : (cuntzS n j * cuntzSdag n j) * (cuntzS n i * cuntzSdag n i) = 0 := by
      calc (cuntzS n j * cuntzSdag n j) * (cuntzS n i * cuntzSdag n i)
          = cuntzS n j * (cuntzSdag n j * cuntzS n i) * cuntzSdag n i := by noncomm_ring
        _ = cuntzS n j * 0 * cuntzSdag n i := by
              rw [cuntz_distinct_orthogonal n hij.symm]
        _ = 0 := by simp
    exact h2

/-- Wallpaper `3×3` SUSY shadow `(Q, P_x)` embedded into `glThreeSectorObj 1 1 1 ℝ true`. -/
theorem cuntz_wallpaper_susy_in_gl111 :
    let φ := (ktToGL111Hom ℝ).toNonUnitalAlgHom
    gradedBracket true true true (φ SupergradedSUSY.Q) (φ SupergradedSUSY.Q) =
      (2 : ℝ) • φ SupergradedSUSY.P_x ∧
    φ SupergradedSUSY.Q * φ SupergradedSUSY.P_x = φ SupergradedSUSY.P_x * φ SupergradedSUSY.Q := by
  intro φ
  refine ⟨?_, ?_⟩
  · unfold gradedBracket SupergradedBracket.superBracket SupergradedBracket.anticommutator
    dsimp
    rw [← map_mul, ← map_add,
      show SupergradedSUSY.Q * SupergradedSUSY.Q + SupergradedSUSY.Q * SupergradedSUSY.Q =
          (2 : ℝ) • SupergradedSUSY.P_x
        from susy_anticommutator_generates_two_smul_momentum, map_smul]
  · rw [← map_mul, ← map_mul, supercharge_commutes_with_momentum_matrix]

end CuntzSUSYBridge

/-! ## Section 5: `PalevGreenSuperalgebra`, `StoilovaSuperPoincareBridge`, & `StoilovaParityParaStats` -/

section PalevStoilovaBridge

/-- Exact equality between `PalevGreenSuperalgebra.scomm` and `FiveGradedSuperalgebraCategory.gradedBracket true`. -/
theorem palev_scomm_eq_gradedBracket {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (da db : Bool) (x y : A) :
    scomm (R := R) da db x y = gradedBracket true da db x y := by
  cases da <;> cases db <;>
    simp [scomm, scommq, gradedBracket, SupergradedBracket.superBracket,
      SupergradedBracket.commutator, SupergradedBracket.anticommutator]

/-- Index equivalence between `ThreeSectorIdx 2 1 2` and `Fin 5`. -/
def threeSector212EquivFin5 : ThreeSectorIdx 2 1 2 ≃ Fin 5 where
  toFun i := match i with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inr 0) => 3
    | Sum.inr (Sum.inr 1) => 4
  invFun j := match j with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr (Sum.inl 0)
    | 3 => Sum.inr (Sum.inr 0)
    | 4 => Sum.inr (Sum.inr 1)
  left_inv i := by
    rcases i with i | (i | i) <;> fin_cases i <;> rfl
  right_inv j := by
    fin_cases j <;> rfl

/-- `R`-algebra isomorphism `Matrix (Fin 5) (Fin 5) R ≃ₐ[R] GLThreeSector 2 1 2 R`. -/
def osp32ToGL212AlgEquiv (R : Type*) [CommRing R] :
    Matrix (Fin 5) (Fin 5) R ≃ₐ[R] GLThreeSector 2 1 2 R :=
  Matrix.reindexAlgEquiv R R threeSector212EquivFin5.symm

/-- `SplitPeirceFrame` on `Matrix (Fin 5) (Fin 5) R` converted from `osp32TripotentFrame`. -/
def osp32SplitFrame (R : Type*) [CommRing R] :
    SplitPeirceFrame (Matrix (Fin 5) (Fin 5) R) :=
  ofTripotentFrame (osp32TripotentFrame (R := R))

/-- `osp(3|2)` Green preoscillator matrix carrier as a `FiveGradedObj R`. -/
@[reducible] def osp32FiveGradedObj (R : Type*) [CommRing R] : FiveGradedObj R where
  A := Matrix (Fin 5) (Fin 5) R
  frame := osp32SplitFrame R
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

lemma osp32ToGL212AlgEquiv_Pp (R : Type*) [CommRing R] :
    osp32ToGL212AlgEquiv R (osp32SplitFrame R).Pp = sectorPp 2 1 2 R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [osp32ToGL212AlgEquiv, osp32SplitFrame, ofTripotentFrame,
      osp32TripotentFrame, mat5E, sectorPp, threeSector212EquivFin5]

lemma osp32ToGL212AlgEquiv_Pm (R : Type*) [CommRing R] :
    osp32ToGL212AlgEquiv R (osp32SplitFrame R).Pm = sectorPm 2 1 2 R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    simp [osp32ToGL212AlgEquiv, osp32SplitFrame, ofTripotentFrame,
      osp32TripotentFrame, mat5E, sectorPm, threeSector212EquivFin5]

lemma osp32ToGL212AlgEquiv_P0 (R : Type*) [CommRing R] :
    osp32ToGL212AlgEquiv R (osp32SplitFrame R).P0 = sectorP0 2 1 2 R := by
  rw [← threeSectorFrame_P0 2 1 2 R]
  unfold SplitPeirceFrame.P0
  rw [map_sub, map_sub, map_one (osp32ToGL212AlgEquiv R),
    osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_Pm]
  rfl

/-- Explicit `FiveGradedHom` isomorphism `osp32FiveGradedObj R ⟶ glThreeSectorObj 2 1 2 R true`
on the exact same `(2 | 1 | 2)` index split as Family 3 `osp14Obj`. -/
def osp32ToGL212Hom (R : Type*) [CommRing R] :
    osp32FiveGradedObj R ⟶ glThreeSectorObj 2 1 2 R true where
  toNonUnitalAlgHom := (osp32ToGL212AlgEquiv R).toAlgHom.toNonUnitalAlgHom
  map_sub := fun _ => Submodule.mem_top
  map_gradeP2 := fun {X} _ => by
    change osp32ToGL212AlgEquiv R ((osp32SplitFrame R).Pp * X * (osp32SplitFrame R).Pm) =
      (threeSectorFrame 2 1 2 R).Pp * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pm
    rw [map_mul, map_mul, osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_Pm]
    rfl
  map_gradeP1 := fun {X} _ => by
    change osp32ToGL212AlgEquiv R ((osp32SplitFrame R).Pp * X * (osp32SplitFrame R).P0 +
        (osp32SplitFrame R).P0 * X * (osp32SplitFrame R).Pm) =
      (threeSectorFrame 2 1 2 R).Pp * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).P0 +
      (threeSectorFrame 2 1 2 R).P0 * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pm
    rw [map_add, map_mul, map_mul, map_mul, map_mul, osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_P0,
      osp32ToGL212AlgEquiv_Pm, threeSectorFrame_P0 2 1 2 R]
    rfl
  map_grade0 := fun {X} _ => by
    change osp32ToGL212AlgEquiv R ((osp32SplitFrame R).Pp * X * (osp32SplitFrame R).Pp +
        (osp32SplitFrame R).P0 * X * (osp32SplitFrame R).P0 +
        (osp32SplitFrame R).Pm * X * (osp32SplitFrame R).Pm) =
      (threeSectorFrame 2 1 2 R).Pp * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pp +
      (threeSectorFrame 2 1 2 R).P0 * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).P0 +
      (threeSectorFrame 2 1 2 R).Pm * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pm
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_P0, osp32ToGL212AlgEquiv_Pm,
      threeSectorFrame_P0 2 1 2 R]
    rfl
  map_gradeM1 := fun {X} _ => by
    change osp32ToGL212AlgEquiv R ((osp32SplitFrame R).P0 * X * (osp32SplitFrame R).Pp +
        (osp32SplitFrame R).Pm * X * (osp32SplitFrame R).P0) =
      (threeSectorFrame 2 1 2 R).P0 * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pp +
      (threeSectorFrame 2 1 2 R).Pm * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).P0
    rw [map_add, map_mul, map_mul, map_mul, map_mul, osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_P0,
      osp32ToGL212AlgEquiv_Pm, threeSectorFrame_P0 2 1 2 R]
    rfl
  map_gradeM2 := fun {X} _ => by
    change osp32ToGL212AlgEquiv R ((osp32SplitFrame R).Pm * X * (osp32SplitFrame R).Pp) =
      (threeSectorFrame 2 1 2 R).Pm * osp32ToGL212AlgEquiv R X * (threeSectorFrame 2 1 2 R).Pp
    rw [map_mul, map_mul, osp32ToGL212AlgEquiv_Pp, osp32ToGL212AlgEquiv_Pm]
    rfl
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq
      (osp32ToGL212AlgEquiv R).toAlgHom.toNonUnitalAlgHom rfl p q _ _

/-- Canonical `ThreeSectorRealization` of `osp32FiveGradedObj R` inside `gl(2|1|2)`. -/
def osp32ThreeSectorRealization (R : Type*) [CommRing R] :
    ThreeSectorRealization (osp32FiveGradedObj R) 2 1 2 where
  hom := osp32ToGL212Hom R
  injective := (osp32ToGL212AlgEquiv R).injective

/-- Connects Palev–Green `osp(3|2)` generators (`osp32BMinus`, `osp32BPlus`, `osp32FMinus`,
`osp32FPlus`, `scomm`) and `Stoilova` `gradeP1` wings to `osp32SplitFrame` / `glThreeSectorObj 2 1 2`,
alongside Family 3 `osp14ToSl41 : osp14Obj ⟶ sl41Obj`. -/
theorem palev_osp32_fiveGraded_and_osp14_bridge (s2 : ℂ) (hs2 : s2 * s2 = 2) :
    let φ := osp32ToGL212AlgEquiv ℂ
    (threeSectorFrame 2 1 2 ℂ).gradeP1 (φ (osp32FMinus s2)) = φ (s2 • mat5E 1 2) ∧
    (threeSectorFrame 2 1 2 ℂ).gradeP1 (φ (osp32BMinus s2)) = φ (s2 • mat5E 2 3) ∧
    parityCond (osp32SplitFrame ℂ) true (osp32BPlus s2) ∧
    parityCond (osp32SplitFrame ℂ) true (osp32BMinus s2) ∧
    parityCond (osp32SplitFrame ℂ) true (osp32FPlus s2) ∧
    parityCond (osp32SplitFrame ℂ) true (osp32FMinus s2) ∧
    scomm (R := ℂ) true false (scomm (R := ℂ) true true (osp32BPlus s2) (osp32BMinus s2)) (osp32BPlus s2) =
      (2 : ℂ) • osp32BPlus s2 ∧
    scomm (R := ℂ) false false (scomm (R := ℂ) false false (osp32FPlus s2) (osp32FMinus s2)) (osp32FPlus s2) =
      (2 : ℂ) • osp32FPlus s2 ∧
    Function.Injective osp14ToSl41.toNonUnitalAlgHom := by
  intro φ
  have hw := osp32_green_gradeP1_wings (R := ℂ) s2
  have hGamma5 : (osp32SplitFrame ℂ).Gamma5 = Matrix.diagonal (![1, 1, -1, 1, 1] : Fin 5 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [osp32SplitFrame, ofTripotentFrame, osp32TripotentFrame, SplitPeirceFrame.Gamma5,
        SplitPeirceFrame.P0, mat5E]
  have hpar : ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
      (∀ i j : Fin 5, (![1, 1, -1, 1, 1] : Fin 5 → ℂ) i * X i j *
        (![1, 1, -1, 1, 1] : Fin 5 → ℂ) j = -X i j) →
      parityCond (osp32SplitFrame ℂ) true X := by
    intro X hX
    unfold parityCond
    simp only [↓reduceIte]
    rw [hGamma5]
    ext i j
    simpa [Matrix.mul_assoc] using hX i j
  have h_bp : parityCond (osp32SplitFrame ℂ) true (osp32BPlus s2) := by
    refine hpar _ (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [osp32BPlus, mat5E]
  have h_bm : parityCond (osp32SplitFrame ℂ) true (osp32BMinus s2) := by
    refine hpar _ (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [osp32BMinus, mat5E]
  have h_fp : parityCond (osp32SplitFrame ℂ) true (osp32FPlus s2) := by
    refine hpar _ (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [osp32FPlus, mat5E]
  have h_fm : parityCond (osp32SplitFrame ℂ) true (osp32FMinus s2) := by
    refine hpar _ (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [osp32FMinus, mat5E]
  refine ⟨?_, ?_, h_bp, h_bm, h_fp, h_fm, ?_, ?_, osp14ToSl41_injective⟩
  · have hmap1 := (osp32ToGL212Hom ℂ).map_gradeP1 (X := osp32FMinus s2) Submodule.mem_top
    change φ ((osp32SplitFrame ℂ).gradeP1 (osp32FMinus s2)) =
      (threeSectorFrame 2 1 2 ℂ).gradeP1 (φ (osp32FMinus s2)) at hmap1
    rw [← hmap1]
    exact congrArg φ hw.1
  · have hmap2 := (osp32ToGL212Hom ℂ).map_gradeP1 (X := osp32BMinus s2) Submodule.mem_top
    change φ ((osp32SplitFrame ℂ).gradeP1 (osp32BMinus s2)) =
      (threeSectorFrame 2 1 2 ℂ).gradeP1 (φ (osp32BMinus s2)) at hmap2
    rw [← hmap2]
    exact congrArg φ hw.2
  · rw [palev_scomm_eq_gradedBracket, palev_scomm_eq_gradedBracket]
    simp only [gradedBracket, ↓reduceIte, SupergradedBracket.superBracket, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, SupergradedBracket.anticommutator,
      SupergradedBracket.commutator]
    exact osp32_paraBose_triple_plus s2 hs2
  · rw [palev_scomm_eq_gradedBracket, palev_scomm_eq_gradedBracket]
    simp only [gradedBracket, ↓reduceIte, SupergradedBracket.superBracket, Bool.and_false,
      Bool.false_eq_true, SupergradedBracket.commutator]
    exact osp32_paraFermi_triple_plus s2 hs2

theorem palev_osp32_noncomm :
    (osp32BPlus1 : Matrix (Fin 5) (Fin 5) ℂ) * osp32BMinus1 ≠
      osp32BMinus1 * osp32BPlus1 :=
  osp32_noncomm_witness

/-- Stoilova wing decomposition on any `SplitPeirceFrame A`. -/
theorem splitPeirceFrame_gradeP1_eq_stoilova_wings {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    stoilovaLeftWing (toTripotentFrame F) X = F.Pp * X * F.P0 ∧
    stoilovaRightWing (toTripotentFrame F) X = F.P0 * X * F.Pm ∧
    F.gradeP1 X =
      stoilovaLeftWing (toTripotentFrame F) X + stoilovaRightWing (toTripotentFrame F) X :=
  ⟨rfl, rfl, rfl⟩

/-- Index equivalence between `ThreeSectorIdx 2 2 0` and `Fin 4` (`osp(2|2)`). -/
def threeSector220EquivFin4 : ThreeSectorIdx 2 2 0 ≃ Fin 4 where
  toFun i := match i with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 3
    | Sum.inr (Sum.inr k) => Fin.elim0 k
  invFun j := match j with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr (Sum.inl 0)
    | 3 => Sum.inr (Sum.inl 1)
  left_inv i := by
    rcases i with i | (i | i)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · exact Fin.elim0 i
  right_inv j := by
    fin_cases j <;> rfl

/-- `R`-algebra isomorphism `Matrix (Fin 4) (Fin 4) R ≃ₐ[R] GLThreeSector 2 2 0 R`. -/
def osp22ToGL220AlgEquiv (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) R ≃ₐ[R] GLThreeSector 2 2 0 R :=
  Matrix.reindexAlgEquiv R R threeSector220EquivFin4.symm

/-- Non-unital corner inclusion `gl(2|2|0) →ₙₐ[R] gl(2|2|2)` preserving all 5 Peirce projections
alongside Family 4 `osp24Obj`. -/
def osp22ToGL222AlgHom (R : Type*) [CommRing R] :
    GLThreeSector 2 2 0 R →ₙₐ[R] GLThreeSector 2 2 2 R where
  toFun M := block3 (blkpp M) (blkp0 M) 0 (blk0p M) (blk00 M) 0 0 0 0
  map_zero' := by simp
  map_add' X Y := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [block3, blkpp, blkp0, blk0p, blk00]
  map_smul' c X := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [block3, blkpp, blkp0, blk0p, blk00]
  map_mul' X Y := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [block3, Matrix.mul_apply, Fintype.sum_sum_type, blkpp, blkp0, blk0p, blk00]

/-- `FiveGradedHom` embedding `glThreeSectorObj 2 2 0 R true` into `glThreeSectorObj 2 2 2 R true`. -/
def osp22ToGL222Hom (R : Type*) [CommRing R] :
    glThreeSectorObj 2 2 0 R true ⟶ glThreeSectorObj 2 2 2 R true where
  toNonUnitalAlgHom := osp22ToGL222AlgHom R
  map_sub := fun _ => Submodule.mem_top
  map_gradeP2 := fun {X} _ => by
    rw [gradeP2_block3, gradeP2_block3]
    change osp22ToGL222AlgHom R (block3 0 0 (blkpm X) 0 0 0 0 0 0) = _
    simp only [osp22ToGL222AlgHom, NonUnitalAlgHom.coe_mk, blkpp_block3, blkp0_block3,
      blk0p_block3, blk00_block3, blkpm_block3, block3_zero]
  map_gradeP1 := fun {X} _ => by
    rw [gradeP1_block3, gradeP1_block3]
    simp [osp22ToGL222AlgHom]
  map_grade0 := fun {X} _ => by
    rw [grade0_block3, grade0_block3]
    simp [osp22ToGL222AlgHom]
  map_gradeM1 := fun {X} _ => by
    rw [gradeM1_block3, gradeM1_block3]
    simp [osp22ToGL222AlgHom]
  map_gradeM2 := fun {X} _ => by
    rw [gradeM2_block3, gradeM2_block3]
    change osp22ToGL222AlgHom R (block3 0 0 0 0 0 0 (blkmp X) 0 0) = _
    simp only [osp22ToGL222AlgHom, NonUnitalAlgHom.coe_mk, blkpp_block3, blkp0_block3,
      blk0p_block3, blk00_block3, blkmp_block3, block3_zero]
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (osp22ToGL222AlgHom R) rfl p q _ _

/-- `osp(2|2)` parity-parafermion/paraboson generators embedded into `glThreeSectorObj 2 2 2 ℂ true`
(same `(2|2|2)` ambient carrier as Family 4 `osp24Obj`). -/
theorem stoilova_osp22_embedded_in_gl222 :
    let emb := (osp22ToGL222Hom ℂ).toNonUnitalAlgHom.comp
      (osp22ToGL220AlgEquiv ℂ).toAlgHom.toNonUnitalAlgHom
    parityCond (threeSectorFrame 2 2 2 ℂ) true (emb osp22APlus) ∧
    parityCond (threeSectorFrame 2 2 2 ℂ) true (emb osp22AMinus) ∧
    parityCond (threeSectorFrame 2 2 2 ℂ) false (emb osp22Parity) ∧
    (threeSectorFrame 2 2 2 ℂ).grade0 (emb osp22Parity) = emb osp22Parity ∧
    emb osp22APlus * emb osp22AMinus ≠ emb osp22AMinus * emb osp22APlus ∧
    (osp24Z_grade ∈ osp24Obj.sub ∧
     osp24R_chiral ∈ osp24Obj.sub ∧
     J3_osp24 ∈ osp24Obj.sub ∧
     K3_osp24 ∈ osp24Obj.sub) := by
  intro emb
  have hemb : ∀ X : Matrix (Fin 4) (Fin 4) ℂ,
      emb X = osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ X) := fun _ => rfl
  have hemb_inj : Function.Injective emb := by
    intro X Y hXY
    apply (osp22ToGL220AlgEquiv ℂ).injective
    rw [hemb, hemb] at hXY
    have h1 := congrArg blkpp hXY
    have h2 := congrArg blkp0 hXY
    have h3 := congrArg blk0p hXY
    have h4 := congrArg blk00 hXY
    simp only [osp22ToGL222AlgHom, NonUnitalAlgHom.coe_mk, blkpp_block3, blkp0_block3,
      blk0p_block3, blk00_block3] at h1 h2 h3 h4
    rw [← block3_eta (osp22ToGL220AlgEquiv ℂ X), ← block3_eta (osp22ToGL220AlgEquiv ℂ Y)]
    rw [h1, h2, h3, h4,
      Subsingleton.elim (blkpm (osp22ToGL220AlgEquiv ℂ X)) (blkpm (osp22ToGL220AlgEquiv ℂ Y)),
      Subsingleton.elim (blk0m (osp22ToGL220AlgEquiv ℂ X)) (blk0m (osp22ToGL220AlgEquiv ℂ Y)),
      Subsingleton.elim (blkmp (osp22ToGL220AlgEquiv ℂ X)) (blkmp (osp22ToGL220AlgEquiv ℂ Y)),
      Subsingleton.elim (blkm0 (osp22ToGL220AlgEquiv ℂ X)) (blkm0 (osp22ToGL220AlgEquiv ℂ Y)),
      Subsingleton.elim (blkmm (osp22ToGL220AlgEquiv ℂ X)) (blkmm (osp22ToGL220AlgEquiv ℂ Y))]
  have hAp_odd : parityCond (threeSectorFrame 2 2 2 ℂ) true (emb osp22APlus) := by
    rw [parityCond_true_iff_of_two_ne_zero two_ne_zero, hemb]
    have h0 : ∀ i j : Fin 2,
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22APlus)) (Sum.inl i) (Sum.inl j) = 0 ∧
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22APlus)) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [osp22ToGL222AlgHom, osp22ToGL220AlgEquiv, threeSector220EquivFin4,
          osp22APlus, mat4E, block3, blkpp, blk00]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; exact (h0 i j).1
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; exact (h0 i j).2
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; simp [osp22ToGL222AlgHom]
  have hAm_odd : parityCond (threeSectorFrame 2 2 2 ℂ) true (emb osp22AMinus) := by
    rw [parityCond_true_iff_of_two_ne_zero two_ne_zero, hemb]
    have h0 : ∀ i j : Fin 2,
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22AMinus)) (Sum.inl i) (Sum.inl j) = 0 ∧
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22AMinus)) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [osp22ToGL222AlgHom, osp22ToGL220AlgEquiv, threeSector220EquivFin4,
          osp22AMinus, mat4E, block3, blkpp, blk00]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; exact (h0 i j).1
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; exact (h0 i j).2
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; simp [osp22ToGL222AlgHom]
  have hP_grade0 : (threeSectorFrame 2 2 2 ℂ).grade0 (emb osp22Parity) = emb osp22Parity := by
    change emb osp22Parity ∈ grade0Submodule 2 2 2 ℂ
    rw [mem_grade0Submodule_iff, hemb]
    have h0 : ∀ i j : Fin 2,
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22Parity)) (Sum.inl i) (Sum.inr (Sum.inl j)) = 0 ∧
        (osp22ToGL222AlgHom ℂ (osp22ToGL220AlgEquiv ℂ osp22Parity)) (Sum.inr (Sum.inl i)) (Sum.inl j) = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [osp22ToGL222AlgHom, osp22ToGL220AlgEquiv, threeSector220EquivFin4,
          osp22Parity, mat4E, block3, blkp0, blk0p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; exact (h0 i j).1
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; exact (h0 i j).2
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; simp [osp22ToGL222AlgHom]
    · ext i j; simp [osp22ToGL222AlgHom]
  have hP_even : parityCond (threeSectorFrame 2 2 2 ℂ) false (emb osp22Parity) := by
    rw [← hP_grade0]
    exact parityCond_grade0 _ _
  have hne : emb osp22APlus * emb osp22AMinus ≠ emb osp22AMinus * emb osp22APlus := by
    intro hEq
    rw [← map_mul, ← map_mul] at hEq
    exact osp22_noncomm_witness (R := ℂ) (hemb_inj hEq)
  exact ⟨hAp_odd, hAm_odd, hP_even, hP_grade0, hne,
    osp24Z_grade_mem, osp24R_chiral_mem, J3_osp24_mem, K3_osp24_mem⟩

end PalevStoilovaBridge

/-! ## Section 6: `AbstractSuperalgebraNoetherComparison` Integration -/

section NoetherComparisonBridge

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Exact equality between M3's `noetherCharge` / `noetherDual` and
`AbstractSuperalgebraNoetherComparison.noetherCharge` / `traceDualFunctional`. -/
theorem part2_noetherCharge_eq_comparison (ρ X : Matrix ι ι R) :
    FiveGradedPart2Invariants.noetherCharge ρ X =
      AbstractSuperalgebraNoetherComparison.noetherCharge ρ X ∧
    noetherDual ρ X = AbstractSuperalgebraNoetherComparison.traceDualFunctional ρ X :=
  ⟨rfl, rfl⟩

/-- Exact equality between M3's `superNoetherCharge` / `superNoetherDual` and
`AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional`. -/
theorem part2_superNoetherCharge_eq_comparison (Γ₅ ρ X : Matrix ι ι R) :
    superNoetherCharge Γ₅ ρ X =
      AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional Γ₅ ρ X ∧
    superNoetherDual Γ₅ ρ X =
      AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional Γ₅ ρ X := by
  have h1 : superNoetherCharge Γ₅ ρ X =
      AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional Γ₅ ρ X := by
    unfold superNoetherCharge AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional
      AbstractSuperalgebraNoetherComparison.traceDualFunctional
    rfl
  refine ⟨h1, ?_⟩
  change superNoetherCharge Γ₅ ρ X = _
  exact h1

theorem part2_momentumMapPairing_eq_comparison {k : ℕ}
    (Γ₅ ρ : Matrix ι ι R) (c : Fin k → R) (X : Fin k → Matrix ι ι R) :
    momentumMapPairing ρ c X =
      AbstractSuperalgebraNoetherComparison.traceDualFunctional ρ (∑ a : Fin k, c a • X a) ∧
    superMomentumMapPairing Γ₅ ρ c X =
      AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional Γ₅ ρ
        (∑ a : Fin k, c a • X a) := by
  refine ⟨?_, ?_⟩
  · rw [momentumMapPairing_eq_noetherCharge_sum]
    exact (part2_noetherCharge_eq_comparison ρ _).1
  · rw [superMomentumMapPairing_eq_superNoetherCharge_sum]
    exact (part2_superNoetherCharge_eq_comparison Γ₅ ρ _).1

/-- `TripotentFrameParity.gamma F` coincides identically with `(ofTripotentFrame F).Gamma5`. -/
theorem tripotentFrameParity_gamma_eq_Gamma5 {A : Type*} [Ring A] (F : TripotentFrame A) :
    AbstractSuperalgebraNoetherComparison.TripotentFrameParity.gamma F =
      (ofTripotentFrame F).Gamma5 := rfl

/-- Compatibility of `AbstractSuperalgebraNoetherComparison.cornerEmbed` with `ktFiveGradedObj`,
`noetherCharge`, `superNoetherCharge`, and all 5 family Noether conservation laws. -/
theorem noetherComparison_cornerEmbed_and_five_families
    (ρ₃ X₃ : Matrix (Fin 3) (Fin 3) R)
    (ρ_sl : GLThreeSector 2 1 2 ℂ) (μ_sl : Fin 4)
    (a_osp : Fin 2) (μ_24 : Fin 3) (k_55 : Fin 6)
    (ρ_55 : GLThreeSector 4 2 4 ℝ) :
    FiveGradedPart2Invariants.noetherCharge
        (AbstractSuperalgebraNoetherComparison.cornerEmbed ρ₃)
        (AbstractSuperalgebraNoetherComparison.cornerEmbed X₃) =
      FiveGradedPart2Invariants.noetherCharge ρ₃ X₃ ∧
    superNoetherCharge AbstractSuperalgebraNoetherComparison.parityT5
        (AbstractSuperalgebraNoetherComparison.cornerEmbed ρ₃)
        (AbstractSuperalgebraNoetherComparison.cornerEmbed X₃) =
      supertraceThreeSector (ktToGL111AlgEquiv R (ρ₃ * X₃)) ∧
    (superNoetherCharge sl41Gamma5
        (sl41Z_grade * ρ_sl - ρ_sl * sl41Z_grade) sl41J3 = 0 ∧
     FiveGradedPart2Invariants.noetherCharge
        (J3_weyl * ρ_sl - ρ_sl * J3_weyl) K3_weyl = 0 ∧
     superNoetherCharge sl41Gamma5 (J3_osp * ρ_sl - ρ_sl * J3_osp) sl41K3 = 0 ∧
     superNoetherCharge (Gamma5 2 2 2 ℂ)
        (osp24R_chiral * (0 : GLThreeSector 2 2 2 ℂ) -
          (0 : GLThreeSector 2 2 2 ℂ) * osp24R_chiral) (osp24P μ_24) = 0 ∧
     FiveGradedPart2Invariants.noetherCharge
        (so55R_chiral * ρ_55 - ρ_55 * so55R_chiral) (so55P k_55) = 0) := by
  have h1 : FiveGradedPart2Invariants.noetherCharge
      (AbstractSuperalgebraNoetherComparison.cornerEmbed ρ₃)
      (AbstractSuperalgebraNoetherComparison.cornerEmbed X₃) =
      FiveGradedPart2Invariants.noetherCharge ρ₃ X₃ :=
    AbstractSuperalgebraNoetherComparison.traceDualFunctional_cornerEmbed ρ₃ X₃
  have h2 : superNoetherCharge AbstractSuperalgebraNoetherComparison.parityT5
      (AbstractSuperalgebraNoetherComparison.cornerEmbed ρ₃)
      (AbstractSuperalgebraNoetherComparison.cornerEmbed X₃) =
      supertraceThreeSector (ktToGL111AlgEquiv R (ρ₃ * X₃)) := by
    rw [(part2_superNoetherCharge_eq_comparison AbstractSuperalgebraNoetherComparison.parityT5
      (AbstractSuperalgebraNoetherComparison.cornerEmbed ρ₃)
      (AbstractSuperalgebraNoetherComparison.cornerEmbed X₃)).1]
    rw [AbstractSuperalgebraNoetherComparison.gradedTraceDualFunctional_cornerEmbed]
    exact (ktToGL111_supertrace_and_bracket R false false (ρ₃ * X₃) 1).1.symm
  have hsl := sl41_noetherCharge_conserved ρ_sl μ_sl
  have hsp := superPoincare_noetherCharge_conserved ρ_sl μ_sl μ_sl
  have hosp14 := osp14_noetherCharge_conserved ρ_sl a_osp
  have hosp24 := osp24_noetherCharge_conserved 0 μ_24
  have hso55 := so55_noetherCharge_conserved ρ_55 k_55
  exact ⟨h1, h2, ⟨hsl.1, hsp.1, hosp14.2.1, hosp24.2.2.2, hso55.2.2.2.1⟩⟩

end NoetherComparisonBridge

/-! ## Section 7: `BerezinianSuperBarrierBridge` & `ErlangenModularGeometryCompatibility` -/

section BerezinianErlangenBridge

/-- Connects M3's `{ι κ}`-parameterized `schurBerezinian` and `berezinianPotential0`
(including off-diagonal Schur complements `B, C` and right `H`-invariance) with
`BerezinianSuperBarrierBridge` and `ErlangenModularGeometryCompatibility`. -/
theorem berezinian_erlangen_full_compatibility
    {ι κ L : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [LieRing L] [Module ℝ L]
    (A₁ A₂ D₁ D₂ : Block ι)
    (hA₁ : Matrix.det A₁ ≠ 0) (hA₂ : Matrix.det A₂ ≠ 0)
    (hD₁ : Matrix.det D₁ ≠ 0) (hD₂ : Matrix.det D₂ ≠ 0)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (h_A : Matrix ι ι ℝ) (h_D : Matrix κ κ ℝ)
    (hD : Matrix.det D ≠ 0) (hhD : Matrix.det h_D ≠ 0)
    (hBer : Matrix.det h_A / Matrix.det h_D = 1)
    (D_pk : ParaKahlerDatum ℝ L) (μ : Module.Dual ℝ L)
    (h_compat : ∀ X Y : L, SouriauKKS.kksForm μ X Y = D_pk.paraBerryTwoForm X Y)
    (s : ℝ) (X Y Z : L)
    {n ν : ℕ} (h Δ Jx : Matrix (Fin n) (Fin n) ℝ)
    (hh : hᵀ = h) (hΔ : Δᵀ = -Δ) (ω : ℝ)
    (R gradS F : NambuMat n)
    (hcomm : R * gradS = gradS * R)
    (M_psd : SymmetricPsdMetric n) :
    berezinianPotential0 A₁ 0 0 D₁ = superBerezinianBarrier A₁ D₁ ∧
    berezinianPotential0 A₁ 0 0 D₁ = bosonicDetBarrier A₁ - bosonicDetBarrier D₁ ∧
    berezinianPotential0 (A₁ * A₂) 0 0 (D₁ * D₂) =
      berezinianPotential0 A₁ 0 0 D₁ + berezinianPotential0 A₂ 0 0 D₂ ∧
    berezinianPotential0 (A * h_A) (B * h_D) (C * h_A) (D * h_D) =
      berezinianPotential0 A B C D ∧
    (SouriauKKS.kksForm μ X ⁅Y, Z⁆ + SouriauKKS.kksForm μ Y ⁅Z, X⁆ +
      SouriauKKS.kksForm μ Z ⁅X, Y⁆ = 0) ∧
    (D_pk.paraBerryTwoForm
        (Real.cosh s • X + Real.sinh s • D_pk.para.K X)
        (Real.cosh s • Y + Real.sinh s • D_pk.para.K Y) = D_pk.paraBerryTwoForm X Y) ∧
    (InfoGeometry.Physics.HfbOrthogonalGrassmannian.IsHfbHamiltonian
        (CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks h Δ) ∧
      CoordinateFreeMetriplecticSouriauBridge.nambuToTripotentCore (ν := ν)
          (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian
            (CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks h Δ) Jx ω) ∈
        Set.range (fun W => CoordinateFreeMetriplecticSouriauBridge.coreProjector n ν * W *
          CoordinateFreeMetriplecticSouriauBridge.coreProjector n ν)) ∧
    (H ℝ ≠ E 0 2) := by
  have h0 : berezinianPotential0 A₁ 0 0 D₁ = superBerezinianBarrier A₁ D₁ :=
    berezinianPotential0_eq_superBerezinianBarrier A₁ D₁ 0 0 (Or.inl rfl)
  have h02 : berezinianPotential0 A₂ 0 0 D₂ = superBerezinianBarrier A₂ D₂ :=
    berezinianPotential0_eq_superBerezinianBarrier A₂ D₂ 0 0 (Or.inl rfl)
  have h012 : berezinianPotential0 (A₁ * A₂) 0 0 (D₁ * D₂) =
      superBerezinianBarrier (A₁ * A₂) (D₁ * D₂) :=
    berezinianPotential0_eq_superBerezinianBarrier (A₁ * A₂) (D₁ * D₂) 0 0 (Or.inl rfl)
  have hErl := ErlangenModularGeometryCompatibility.erlangen_modular_geometry_full_compatibility
    (ν := ν) A₁ A₂ D₁ D₂ hA₁ hA₂ hD₁ hD₂ D_pk μ h_compat s X Y Z h Δ Jx hh hΔ ω R gradS F hcomm M_psd
  have hBerC := ErlangenModularGeometryCompatibility.erlangenBerezinianPotential_compat
    A₁ A₂ D₁ D₂ hA₁ hA₂ hD₁ hD₂
  refine ⟨h0, ?_, ?_, ?_, hErl.2.1, ?_, hErl.2.2.2.2.1, hErl.2.2.2.2.2⟩
  · rw [h0]; exact hBerC.1
  · rw [h012, h0, h02]; exact hErl.1
  · exact berezinianPotential0_right_H_invariant A B C D h_A h_D hD hhD hBer
  · exact ErlangenModularGeometryCompatibility.paraBerry_hyperbolic_flow_preserved D_pk s X Y

end BerezinianErlangenBridge

/-! ## Section 8: `SouriauPotentialMetricKKSFlowCompatibility` & `CoordinateFreeMetriplecticSouriauBridge` -/

section SouriauMetriplecticBridge

/-- Connects M3's `modularSurprisal` and `matrixKKS` directly to `SouriauPotentialMetricKKSFlowCompatibility`
(`gibbsFlowParaKahler`, `solder`, `gibbsFlow_kks_pullback`, `gibbsFlow_readout_eq_paraQGT`,
`surprisal_force_eq_massieu_shift`, and `massieu_and_flow_compatibility`). -/
theorem souriau_kks_modularSurprisal_compatibility
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {α : Type*} [Fintype α]
    (K_curve : ℝ → Matrix n n ℝ) (J : Matrix n n ℝ) (hJ : star J = -J) (L : α → Matrix n n ℝ)
    (A H O : InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket.observables J)
    (hA : HasDerivAt K_curve (A : Matrix n n ℝ) 0)
    (hZ : RealMatrixGibbs.partition (K_curve 0) ≠ 0)
    (hK : IsSelfAdjoint (K_curve 0)) (hJK : Commute J (K_curve 0))
    (hR : HasDerivAt (fun s => RealMatrixGibbs.density (K_curve s))
      (RealMatrixGibbs.gibbsMetriplecticField (K_curve 0)
        (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (H : Matrix n n ℝ)) L) 0) :
    let K₀ := K_curve 0
    (RealMatrixGibbs.surprisalObservable K₀ J hK hJK : Matrix n n ℝ) =
      -modularSurprisal K₀ (RealMatrixGibbs.massieu K₀) ∧
    (SouriauPotentialMetricKKSFlowCompatibility.gibbsFlowParaKahler K₀ J hJ L).paraBerryTwoForm
        (SouriauPotentialMetricKKSFlowCompatibility.solder
          (RealMatrixGibbs.surprisalObservable K₀ J hK hJK))
        (SouriauPotentialMetricKKSFlowCompatibility.solder A) =
      matrixKKS (noetherDual (RealMatrixGibbs.density K₀))
        (-modularSurprisal K₀ (RealMatrixGibbs.massieu K₀))
        (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ)) ∧
    (SouriauPotentialMetricKKSFlowCompatibility.gibbsFlowParaKahler K₀ J hJ L).paraBerryTwoForm
        (SouriauPotentialMetricKKSFlowCompatibility.solder
          (RealMatrixGibbs.surprisalObservable K₀ J hK hJK))
        (SouriauPotentialMetricKKSFlowCompatibility.solder A) = 0 ∧
    HasDerivAt (fun s => RealMatrixGibbs.massieu (K_curve s))
        (RealMatrixGibbs.gibbsObservableState K₀ J A) 0 ∧
    HasDerivAt (fun s => RealMatrixGibbs.expectation (K_curve s) (O : Matrix n n ℝ))
        ((paraQGT (SouriauPotentialMetricKKSFlowCompatibility.gibbsFlowParaKahler K₀ J hJ L)
            (SouriauPotentialMetricKKSFlowCompatibility.solder O)
            (SouriauPotentialMetricKKSFlowCompatibility.solder H)).ep +
          (paraQGT (SouriauPotentialMetricKKSFlowCompatibility.gibbsFlowParaKahler K₀ J hJ L)
            (SouriauPotentialMetricKKSFlowCompatibility.solder O)
            (SouriauPotentialMetricKKSFlowCompatibility.solder
              (RealMatrixGibbs.surprisalObservable K₀ J hK hJK))).re) 0 := by
  intro K₀
  have hshift : (RealMatrixGibbs.surprisalObservable K₀ J hK hJK : Matrix n n ℝ) =
      -modularSurprisal K₀ (RealMatrixGibbs.massieu K₀) := by
    rw [SouriauPotentialMetricKKSFlowCompatibility.surprisal_force_eq_massieu_shift K₀ J hK hJK,
      modularSurprisal, neg_sub]
  have hpb := SouriauPotentialMetricKKSFlowCompatibility.gibbsFlow_kks_pullback K₀ J hJ L hK
    (RealMatrixGibbs.surprisalObservable K₀ J hK hJK) A
  have hm := realMatrixGibbs_gibbsSouriauForm_eq_matrixKKS_modularSurprisal
    K₀ J hJ hK hJK A
  have hflow := SouriauPotentialMetricKKSFlowCompatibility.massieu_and_flow_compatibility
    K_curve J hJ L A hA hZ hK hJK H O hR
  refine ⟨hshift, hpb.trans hm.1, ?_, hflow.1, hflow.2⟩
  rw [hpb, hm.1, hm.2]

/-- Connects `CoordinateFreeMetriplecticSouriauBridge` (`nambuToTripotentCore`, `glpqParityTripotentFrame`,
`constructed_block_nambu_tripotent_metriplectic_dynamics`, and `kantor_tanaka_H_distinct_from_P2`)
with `SplitPeirceFrame`, `ktFiveGradedObj`, and `matrixKKS`. -/
theorem coordinateFree_metriplectic_fiveGraded_bridge
    {n ν : ℕ}
    (h Δ Jx : Matrix (Fin n) (Fin n) ℝ)
    (hh : hᵀ = h) (hΔ : Δᵀ = -Δ) (ω : ℝ)
    (R gradS F : NambuMat n)
    (hcomm : R * gradS = gradS * R)
    (M_psd : SymmetricPsdMetric n) :
    let H_nambu := CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks h Δ
    let H' := InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_nambu Jx ω
    let ι := CoordinateFreeMetriplecticSouriauBridge.nambuToTripotentCore (n := n) (ν := ν)
    let splitParity := ofTripotentFrame (glpqParityTripotentFrame (n + n) ν ℝ)
    splitParity.grade0 (ι H') = ι H' ∧
    matrixKKS (noetherDual (ι R)) (ι F) (ι H') =
      liePoisson R F H' ∧
    matrixKKS (noetherDual (ι R)) (modularSurprisal (ι R) (1 : ℝ)) (ι H') = 0 ∧
    (ktSplitFrame ℝ).grade0 (H ℝ) = H ℝ ∧
    (ktSplitFrame ℝ).gradeP2 (E 0 2) = E 0 2 ∧
    H ℝ ≠ E 0 2 := by
  intro H_nambu H' ι splitParity
  have hdyn := CoordinateFreeMetriplecticSouriauBridge.constructed_block_nambu_tripotent_metriplectic_dynamics
    (ν := ν) h Δ Jx hh hΔ ω R gradS F hcomm M_psd
  have hkt := CoordinateFreeMetriplecticSouriauBridge.kantor_tanaka_H_distinct_from_P2
  have hg0 : splitParity.grade0 (ι H') = ι H' := by
    change (glpqParityTripotentFrame (n + n) ν ℝ).grade0 (ι H') = ι H'
    rw [glpqParityTripotentFrame_grade0_eq_evenPart,
      CoordinateFreeMetriplecticSouriauBridge.nambuToTripotentCore_mem_glpqEvenPart]
  have hkks_lp : matrixKKS (noetherDual (ι R)) (ι F) (ι H') =
      liePoisson R F H' :=
    hdyn.2.2.2.2.2.1
  have hkks_mod : matrixKKS (noetherDual (ι R)) (modularSurprisal (ι R) (1 : ℝ)) (ι H') = 0 :=
    kks_modularSurprisal_eq_zero_of_commute (ι R) (ι R) (ι H') 1 (Commute.refl (ι R))
  have hkt0 : (ktSplitFrame ℝ).grade0 (H ℝ) = H ℝ := by
    rw [SplitPeirceFrame.grade0, ktSplitFrame_P0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ktSplitFrame, E, H, Matrix.mul_apply]
  have hkt2 : (ktSplitFrame ℝ).gradeP2 (E 0 2) = E 0 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SplitPeirceFrame.gradeP2, ktSplitFrame, E, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hg0, hkks_lp, hkks_mod, hkt0, hkt2, hkt.2.2.2.2.2⟩

/-- Explicit Trap T16 non-commutativity witnesses covering all matrix/operator carriers
referenced in this integration module. -/
theorem templateIntegration_noncomm_witnesses :
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A) ∧
    (∃ A B : GLThreeSector 2 2 2 ℂ, A * B ≠ B * A) := by
  refine ⟨⟨E 0 1, E 1 0, kt_matrix_noncomm⟩,
    ⟨SuperPoincareSubalgebraObservables.lorRot12, SuperPoincareSubalgebraObservables.lorRot23,
      SuperPoincareSubalgebraObservables.lorRot12_lorRot23_noncomm⟩,
    ⟨osp32BPlus1, osp32BMinus1, osp32_noncomm_witness⟩, ?_⟩
  rcases osp24_noncommutative with ⟨A, B, _, _, hne⟩
  exact ⟨A, B, hne⟩

end SouriauMetriplecticBridge

end InfoGeometry.Synthesis.FiveGradedTemplateIntegration

end noncomputable section
