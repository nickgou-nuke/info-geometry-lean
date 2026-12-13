/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Algebra.Order.Chebyshev
import InfoGeometry.Cocycle.GroupoidCocycle
import InfoGeometry.Categorical.FinitePairGroupoidConvolution
import InfoGeometry.OperatorAlgebra.TwistedCrossedProduct
import InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier

/-!
# Measured Equivalence Relations, Groupoid 2-Cocycles, and `W*(R, σ)` (`G3a`)

This module formalizes the Feldman–Moore II measured equivalence relation and
2-cocycle von Neumann algebra construction:
1. `CountableMeasuredEquivRelation` and `DiscreteMeasuredGroupoid` (with explicit
   separation between principal equivalence-relation groupoids and genuine
   measured groupoids with nontrivial isotropy).
2. `RadonNikodymOneCocycle` (`D = dν_l / dν_r`) bridged to
   `InfoGeometry.Cocycle.GroupoidMultiplicativeCocycle` and
   `InfoGeometry.Cocycle.CategoryMultiplicativeCocycle`, plus the concrete
   non-unimodular `Fin 2` witness (`D(0, 1) = 1 / 2`).
3. `NormalizedGroupoidTwoCocycle` valued in `Circle` (`U(1)`), with pure
   2-cocycle algebraic identities proved without requiring skew-symmetry and
   both trivial and nontrivial (`Fin 2 × Fin 2`) witnesses.
4. `TwistedRelationKernel` and `TwistedConvolutionAlgebra` (`Ring`, `StarRing`,
   `Algebra ℂ`, `StarModule ℂ`), plus the right-regular involution `rightInvolution`
   using the exact Radon–Nikodym weight `D(x, y)` (not the FM II p. 328 swap
   `D(y, x)`), and the diagonal conditional expectation `condExpKernel`.
5. Left & right regular representations on `L^2(R, ν_r)` (`MeasureTheory.Lp ℂ 2 R.νR`),
   general graph-shift operators via `Lp.compMeasurePreservingₗᵢ` + `L2Multiplier.mulOp`,
   and weak closure `feldmanMooreVonNeumannAlgebra : VonNeumannAlgebra (L2R R)`.
6. Diagonal Cartan MASA `diagonalCartanSubalgebra`, center/ergodicity (`twoPointNonUnimodular_isFactor`),
   faithful normal conditional expectation `diagCondExp`, modular `(Δ, J)` & unitary
   transports `U` (`D^{-1/4}`) and `V` (`D^{-1/2}`), `FeldmanMooreClassificationPackage`,
   and explicit separations from `FinitePairGroupoidConvolution` and `TwistedCrossedProduct`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle

open scoped ENNReal NNReal ComplexConjugate InnerProductSpace MeasureTheory Pointwise
open MeasureTheory CategoryTheory

universe u

/-! =========================================================================
    1. Equivalence Relation Carrier, Groupoid, and Measured Data
    ========================================================================= -/

/-- Ordered pairs `(x, y)` belonging to an equivalence relation `rel` on `X`. -/
@[reducible] def RelPair {X : Type u} (rel : X → X → Prop) : Type u :=
  {p : X × X // rel p.1 p.2}

/-- Composable triples `(x, y, z)` with `rel x y` and `rel y z`. -/
@[reducible] def RelTriple {X : Type u} (rel : X → X → Prop) : Type u :=
  {t : X × X × X // rel t.1 t.2.1 ∧ rel t.2.1 t.2.2}

/-- A countable measured Borel equivalence relation `(X, μ, R)` equipped with
left and right fiber-counting measures `νL` and `νR` satisfying mutual absolute
continuity (quasi-invariance). -/
def CountableMeasuredEquivRelation : Type (u + 1) :=
  Σ (X : Type u) (mX : MeasurableSpace X),
    letI := mX
    Σ (μ : Measure X) (rel : X → X → Prop) (νL : Measure (RelPair rel)),
      { νR : Measure (RelPair rel) //
        SigmaFinite μ ∧
        Equivalence rel ∧
        MeasurableSet {p : X × X | rel p.1 p.2} ∧
        (∀ x : X, {y : X | rel x y}.Countable) ∧
        SigmaFinite νL ∧
        SigmaFinite νR ∧
        (∀ s : Set (RelPair rel), MeasurableSet s →
          νL s = ∫⁻ x : X, ∑' y : {y : X // rel x y}, s.indicator 1 ⟨(x, y.1), y.2⟩ ∂μ) ∧
        (∀ s : Set (RelPair rel), MeasurableSet s →
          νR s = ∫⁻ y : X, ∑' x : {x : X // rel x y}, s.indicator 1 ⟨(x.1, y), x.2⟩ ∂μ) ∧
        νL ≪ νR ∧
        νR ≪ νL }

namespace CountableMeasuredEquivRelation

def X (R : CountableMeasuredEquivRelation.{u}) : Type u := R.1

@[instance_reducible, instance]
def mX (R : CountableMeasuredEquivRelation.{u}) : MeasurableSpace R.X := R.2.1

def μ (R : CountableMeasuredEquivRelation.{u}) : Measure R.X := R.2.2.1

def rel (R : CountableMeasuredEquivRelation.{u}) : R.X → R.X → Prop := R.2.2.2.1

def νL (R : CountableMeasuredEquivRelation.{u}) : Measure (RelPair R.rel) := R.2.2.2.2.1

def νR (R : CountableMeasuredEquivRelation.{u}) : Measure (RelPair R.rel) := R.2.2.2.2.2.1

instance sigmaFinite_μ (R : CountableMeasuredEquivRelation.{u}) : SigmaFinite R.μ :=
  R.2.2.2.2.2.2.1

theorem equiv (R : CountableMeasuredEquivRelation.{u}) : Equivalence R.rel :=
  R.2.2.2.2.2.2.2.1

theorem measurable_rel (R : CountableMeasuredEquivRelation.{u}) :
    MeasurableSet {p : R.X × R.X | R.rel p.1 p.2} :=
  R.2.2.2.2.2.2.2.2.1

theorem countable_fiber (R : CountableMeasuredEquivRelation.{u}) :
    ∀ x : R.X, {y : R.X | R.rel x y}.Countable :=
  R.2.2.2.2.2.2.2.2.2.1

instance sigmaFinite_νL (R : CountableMeasuredEquivRelation.{u}) : SigmaFinite R.νL :=
  R.2.2.2.2.2.2.2.2.2.2.1

instance sigmaFinite_νR (R : CountableMeasuredEquivRelation.{u}) : SigmaFinite R.νR :=
  R.2.2.2.2.2.2.2.2.2.2.2.1

theorem νL_apply (R : CountableMeasuredEquivRelation.{u}) :
    ∀ s : Set (RelPair R.rel), MeasurableSet s →
      R.νL s = ∫⁻ x : R.X, ∑' y : {y : R.X // R.rel x y}, s.indicator 1 ⟨(x, y.1), y.2⟩ ∂ R.μ :=
  R.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem νR_apply (R : CountableMeasuredEquivRelation.{u}) :
    ∀ s : Set (RelPair R.rel), MeasurableSet s →
      R.νR s = ∫⁻ y : R.X, ∑' x : {x : R.X // R.rel x y}, s.indicator 1 ⟨(x.1, y), x.2⟩ ∂ R.μ :=
  R.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem quasiInvariant_LR (R : CountableMeasuredEquivRelation.{u}) : R.νL ≪ R.νR :=
  R.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem quasiInvariant_RL (R : CountableMeasuredEquivRelation.{u}) : R.νR ≪ R.νL :=
  R.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def mk (X : Type u) [mX : MeasurableSpace X] (μ : Measure X) (sigmaFinite_μ : SigmaFinite μ)
    (rel : X → X → Prop) (equiv : Equivalence rel)
    (measurable_rel : MeasurableSet {p : X × X | rel p.1 p.2})
    (countable_fiber : ∀ x : X, {y : X | rel x y}.Countable)
    (νL : Measure (RelPair rel)) (νR : Measure (RelPair rel))
    (sigmaFinite_νL : SigmaFinite νL) (sigmaFinite_νR : SigmaFinite νR)
    (νL_apply :
      ∀ s : Set (RelPair rel), MeasurableSet s →
        νL s = ∫⁻ x : X, ∑' y : {y : X // rel x y}, s.indicator 1 ⟨(x, y.1), y.2⟩ ∂μ)
    (νR_apply :
      ∀ s : Set (RelPair rel), MeasurableSet s →
        νR s = ∫⁻ y : X, ∑' x : {x : X // rel x y}, s.indicator 1 ⟨(x.1, y), x.2⟩ ∂μ)
    (quasiInvariant_LR : νL ≪ νR) (quasiInvariant_RL : νR ≪ νL) :
    CountableMeasuredEquivRelation.{u} :=
  ⟨X, mX, μ, rel, νL, ⟨νR, sigmaFinite_μ, equiv, measurable_rel, countable_fiber,
    sigmaFinite_νL, sigmaFinite_νR, νL_apply, νR_apply, quasiInvariant_LR, quasiInvariant_RL⟩⟩

end CountableMeasuredEquivRelation

section WeightedFiniteBuilder

open Classical in
/-- Constructive builder for a `CountableMeasuredEquivRelation` from a finite
type `X` with positive weights `w : X → ℝ≥0` and an equivalence relation `rel`. -/
def CountableMeasuredEquivRelation.ofWeightedFiniteRelation
    (X : Type u) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X → ℝ≥0) (hw : ∀ x, 0 < w x)
    (rel : X → X → Prop) (heq : Equivalence rel)
    (hmeas : MeasurableSet {p : X × X | rel p.1 p.2}) :
    CountableMeasuredEquivRelation.{u} :=
  CountableMeasuredEquivRelation.mk X
    (Measure.sum (fun x : X => (w x : ℝ≥0∞) • Measure.dirac x))
    (by
      refine ⟨⟨⟨fun _ => Set.univ, fun _ => Set.mem_univ _, ?_, Set.iUnion_const _⟩⟩⟩
      intro _
      simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.coe_lt_top)
    rel
    heq
    hmeas
    (fun _ => (Set.finite_univ.subset (Set.subset_univ _)).countable)
    (Measure.sum (fun p : RelPair rel => (w p.1.1 : ℝ≥0∞) • Measure.dirac p))
    (Measure.sum (fun p : RelPair rel => (w p.1.2 : ℝ≥0∞) • Measure.dirac p))
    (by
      refine ⟨⟨⟨fun _ => Set.univ, fun _ => Set.mem_univ _, ?_, Set.iUnion_const _⟩⟩⟩
      intro _
      simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun p _ => ENNReal.coe_lt_top)
    (by
      refine ⟨⟨⟨fun _ => Set.univ, fun _ => Set.mem_univ _, ?_, Set.iUnion_const _⟩⟩⟩
      intro _
      simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun p _ => ENNReal.coe_lt_top)
    (by
      intro s hs
      rw [Measure.sum_apply _ hs, lintegral_sum_measure]
      simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
        lintegral_smul_measure, lintegral_dirac]
      rw [tsum_fintype, tsum_fintype]
      let eL : (x : X) × {y : X // rel x y} ≃ RelPair rel :=
        { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      calc
        (∑ p : RelPair rel, (w p.1.1 : ℝ≥0∞) * s.indicator 1 p)
          = ∑ q : (x : X) × {y : X // rel x y}, (w q.1 : ℝ≥0∞) * s.indicator 1 (eL q) :=
            (Equiv.sum_comp eL (fun p => (w p.1.1 : ℝ≥0∞) * s.indicator 1 p)).symm
        _ = ∑ x : X, ∑ y : {y : X // rel x y}, (w x : ℝ≥0∞) * s.indicator 1 ⟨(x, y.1), y.2⟩ :=
            Fintype.sum_sigma _
        _ = ∑ x : X, (w x : ℝ≥0∞) * ∑' y : {y : X // rel x y}, s.indicator 1 ⟨(x, y.1), y.2⟩ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [tsum_fintype, Finset.mul_sum])
    (by
      intro s hs
      rw [Measure.sum_apply _ hs, lintegral_sum_measure]
      simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
        lintegral_smul_measure, lintegral_dirac]
      rw [tsum_fintype, tsum_fintype]
      let eR : (y : X) × {x : X // rel x y} ≃ RelPair rel :=
        { toFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
          invFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      calc
        (∑ p : RelPair rel, (w p.1.2 : ℝ≥0∞) * s.indicator 1 p)
          = ∑ q : (y : X) × {x : X // rel x y}, (w q.1 : ℝ≥0∞) * s.indicator 1 (eR q) :=
            (Equiv.sum_comp eR (fun p => (w p.1.2 : ℝ≥0∞) * s.indicator 1 p)).symm
        _ = ∑ y : X, ∑ x : {x : X // rel x y}, (w y : ℝ≥0∞) * s.indicator 1 ⟨(x.1, y), x.2⟩ :=
            Fintype.sum_sigma _
        _ = ∑ y : X, (w y : ℝ≥0∞) * ∑' x : {x : X // rel x y}, s.indicator 1 ⟨(x.1, y), x.2⟩ := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [tsum_fintype, Finset.mul_sum])
    (by
      refine Measure.AbsolutelyContinuous.mk fun s hs hR => ?_
      rw [Measure.sum_apply _ hs] at hR ⊢
      rw [ENNReal.tsum_eq_zero] at hR ⊢
      intro p
      have hp := hR p
      simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul] at hp ⊢
      by_cases hps : p ∈ s
      · exfalso
        have hwpos : (w p.1.2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hw p.1.2).ne'
        simp [hps, hwpos] at hp
      · simp [hps])
    (by
      refine Measure.AbsolutelyContinuous.mk fun s hs hL => ?_
      rw [Measure.sum_apply _ hs] at hL ⊢
      rw [ENNReal.tsum_eq_zero] at hL ⊢
      intro p
      have hp := hL p
      simp only [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul] at hp ⊢
      by_cases hps : p ∈ s
      · exfalso
        have hwpos : (w p.1.1 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hw p.1.1).ne'
        simp [hps, hwpos] at hp
      · simp [hps])

end WeightedFiniteBuilder

/-- Concrete two-point non-unimodular measured equivalence relation on `Fin 2`
with weights `w = ![1, 2]` and full relation `rel _ _ = True`. -/
def twoPointNonUnimodularRelation : CountableMeasuredEquivRelation.{0} :=
  letI : MeasurableSpace (Fin 2) := ⊤
  CountableMeasuredEquivRelation.ofWeightedFiniteRelation (Fin 2)
    ![1, 2] (fun i => by fin_cases i <;> norm_num)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ

/-- Point coercion helper into `twoPointNonUnimodularRelation.X`. -/
def twoPointPt (i : Fin 2) : twoPointNonUnimodularRelation.X := i

/-- Concrete two-point unweighted ergodic measured equivalence relation on `Fin 2`
with uniform weights `w = ![1, 1]`. -/
def twoPointErgodicUnweightedRelation : CountableMeasuredEquivRelation.{0} :=
  letI : MeasurableSpace (Fin 2) := ⊤
  CountableMeasuredEquivRelation.ofWeightedFiniteRelation (Fin 2)
    ![1, 1] (fun i => by fin_cases i <;> norm_num)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ

/-- Concrete four-point unweighted measured equivalence relation on `Fin 2 × Fin 2`
supporting a nontrivial normalized 2-cocycle. -/
def kleinFourRelation : CountableMeasuredEquivRelation.{0} :=
  letI : MeasurableSpace (Fin 2 × Fin 2) := ⊤
  CountableMeasuredEquivRelation.ofWeightedFiniteRelation (Fin 2 × Fin 2)
    (fun _ => 1) (fun _ => zero_lt_one)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ

/-- A discrete measured groupoid `(G, μ, νL, νR)` allowing arbitrary measurable
isotropy bundles `x ⟶ x`, strictly generalizing `CountableMeasuredEquivRelation`
(Chakraborty 2410.15147). -/
def DiscreteMeasuredGroupoid : Type (u + 1) :=
  Σ (Obj : Type u) (mObj : MeasurableSpace Obj) (instGroupoid : CategoryTheory.Groupoid.{0, u} Obj),
    letI := mObj
    letI := instGroupoid
    Σ (mMor : MeasurableSpace (Σ p : Obj × Obj, p.1 ⟶ p.2)),
      letI := mMor
      Σ (μ : Measure Obj) (νL : Measure (Σ p : Obj × Obj, p.1 ⟶ p.2)),
        { νR : Measure (Σ p : Obj × Obj, p.1 ⟶ p.2) //
          SigmaFinite μ ∧
          (∀ x : Obj, Countable (Σ y : Obj, x ⟶ y)) ∧
          (∀ y : Obj, Countable (Σ x : Obj, x ⟶ y)) ∧
          SigmaFinite νL ∧
          SigmaFinite νR ∧
          νL ≪ νR ∧
          νR ≪ νL }

namespace DiscreteMeasuredGroupoid

def Obj (G : DiscreteMeasuredGroupoid.{u}) : Type u := G.1

@[instance_reducible, instance]
def mObj (G : DiscreteMeasuredGroupoid.{u}) : MeasurableSpace G.Obj := G.2.1

@[instance_reducible, instance]
def instGroupoid (G : DiscreteMeasuredGroupoid.{u}) :
    CategoryTheory.Groupoid.{0, u} G.Obj := G.2.2.1

@[instance_reducible, instance]
def mMor (G : DiscreteMeasuredGroupoid.{u}) :
    MeasurableSpace (Σ p : G.Obj × G.Obj, p.1 ⟶ p.2) :=
  G.2.2.2.1

def μ (G : DiscreteMeasuredGroupoid.{u}) : Measure G.Obj := G.2.2.2.2.1

def νL (G : DiscreteMeasuredGroupoid.{u}) : Measure (Σ p : G.Obj × G.Obj, p.1 ⟶ p.2) :=
  G.2.2.2.2.2.1

def νR (G : DiscreteMeasuredGroupoid.{u}) : Measure (Σ p : G.Obj × G.Obj, p.1 ⟶ p.2) :=
  G.2.2.2.2.2.2.1

instance sigmaFinite_μ (G : DiscreteMeasuredGroupoid.{u}) : SigmaFinite G.μ :=
  G.2.2.2.2.2.2.2.1

theorem countable_source_fiber (G : DiscreteMeasuredGroupoid.{u}) :
    ∀ x : G.Obj, Countable (Σ y : G.Obj, x ⟶ y) :=
  G.2.2.2.2.2.2.2.2.1

theorem countable_target_fiber (G : DiscreteMeasuredGroupoid.{u}) :
    ∀ y : G.Obj, Countable (Σ x : G.Obj, x ⟶ y) :=
  G.2.2.2.2.2.2.2.2.2.1

instance sigmaFinite_νL (G : DiscreteMeasuredGroupoid.{u}) : SigmaFinite G.νL :=
  G.2.2.2.2.2.2.2.2.2.2.1

instance sigmaFinite_νR (G : DiscreteMeasuredGroupoid.{u}) : SigmaFinite G.νR :=
  G.2.2.2.2.2.2.2.2.2.2.2.1

theorem quasiInvariant_LR (G : DiscreteMeasuredGroupoid.{u}) : G.νL ≪ G.νR :=
  G.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem quasiInvariant_RL (G : DiscreteMeasuredGroupoid.{u}) : G.νR ≪ G.νL :=
  G.2.2.2.2.2.2.2.2.2.2.2.2.2

def mk (Obj : Type u) [mObj : MeasurableSpace Obj] [instGroupoid : CategoryTheory.Groupoid.{0, u} Obj]
    [mMor : MeasurableSpace (Σ p : Obj × Obj, p.1 ⟶ p.2)]
    (μ : Measure Obj) (sigmaFinite_μ : SigmaFinite μ)
    (countable_source_fiber : ∀ x : Obj, Countable (Σ y : Obj, x ⟶ y))
    (countable_target_fiber : ∀ y : Obj, Countable (Σ x : Obj, x ⟶ y))
    (νL : Measure (Σ p : Obj × Obj, p.1 ⟶ p.2))
    (νR : Measure (Σ p : Obj × Obj, p.1 ⟶ p.2))
    (sigmaFinite_νL : SigmaFinite νL) (sigmaFinite_νR : SigmaFinite νR)
    (quasiInvariant_LR : νL ≪ νR) (quasiInvariant_RL : νR ≪ νL) :
    DiscreteMeasuredGroupoid.{u} :=
  ⟨Obj, mObj, instGroupoid, mMor, μ, νL, ⟨νR, sigmaFinite_μ, countable_source_fiber,
    countable_target_fiber, sigmaFinite_νL, sigmaFinite_νR, quasiInvariant_LR, quasiInvariant_RL⟩⟩

end DiscreteMeasuredGroupoid

/-- Distinct object wrapper for the pair groupoid of a `CountableMeasuredEquivRelation`,
preventing `CategoryTheory.Groupoid` instance clashes on `R.X`. -/
def PairRelObj (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  { _val : R.X // True }

namespace PairRelObj

def mk {R : CountableMeasuredEquivRelation.{u}} (point : R.X) : PairRelObj R :=
  ⟨point, trivial⟩

def point {R : CountableMeasuredEquivRelation.{u}} (x : PairRelObj R) : R.X :=
  x.1

end PairRelObj

instance (R : CountableMeasuredEquivRelation.{u}) : Category.{0, u} (PairRelObj R) where
  Hom x y := PLift (R.rel x.point y.point)
  id x := ⟨R.equiv.refl x.point⟩
  comp f g := ⟨R.equiv.trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance (R : CountableMeasuredEquivRelation.{u}) : Groupoid.{0, u} (PairRelObj R) where
  inv f := ⟨R.equiv.symm f.down⟩
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Equivalence sending `(x, y)` in `RelPair R.rel` to the groupoid morphism bundle
`Σ p : PairRelObj R × PairRelObj R, p.1 ⟶ p.2`. -/
def relPairEquivMor (R : CountableMeasuredEquivRelation.{u}) :
    RelPair R.rel ≃ (Σ p : PairRelObj R × PairRelObj R, p.1 ⟶ p.2) where
  toFun q := ⟨(PairRelObj.mk q.1.1, PairRelObj.mk q.1.2), ⟨q.2⟩⟩
  invFun m := ⟨(m.1.1.point, m.1.2.point), m.2.down⟩
  left_inv q := by rcases q with ⟨⟨x, y⟩, h⟩; rfl
  right_inv m := by rcases m with ⟨⟨⟨x, _⟩, ⟨y, _⟩⟩, ⟨h⟩⟩; rfl

/-- Any `CountableMeasuredEquivRelation` canonically yields a principal
`DiscreteMeasuredGroupoid` (trivial isotropy `Subsingleton (x ⟶ x)`). -/
def toDiscreteMeasuredGroupoid (R : CountableMeasuredEquivRelation.{u})
    [Countable R.X] : DiscreteMeasuredGroupoid.{u} :=
  letI mObj : MeasurableSpace (PairRelObj R) := MeasurableSpace.comap PairRelObj.point R.mX
  letI mMor : MeasurableSpace (Σ p : PairRelObj R × PairRelObj R, p.1 ⟶ p.2) :=
    MeasurableSpace.comap (relPairEquivMor R).symm inferInstance
  let eObj : R.X ≃ᵐ PairRelObj R :=
    { toFun := PairRelObj.mk
      invFun := PairRelObj.point
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := fun s hs => by
        rcases hs with ⟨t, ht, hst⟩
        have heq : PairRelObj.mk ⁻¹' s = t := by
          ext x
          have hx := congrArg (fun u : Set (PairRelObj R) => PairRelObj.mk x ∈ u) hst
          exact hx.symm.to_iff
        change MeasurableSet (PairRelObj.mk ⁻¹' s)
        rw [heq]
        exact ht
      measurable_invFun := fun _ hs => ⟨_, hs, rfl⟩ }
  let eMor : RelPair R.rel ≃ᵐ (Σ p : PairRelObj R × PairRelObj R, p.1 ⟶ p.2) :=
    { toEquiv := relPairEquivMor R
      measurable_toFun := fun s hs => by
        rcases hs with ⟨t, ht, hst⟩
        have heq : (relPairEquivMor R) ⁻¹' s = t := by
          ext p
          have hp := congrArg (fun u => relPairEquivMor R p ∈ u) hst
          exact hp.symm.to_iff
        change MeasurableSet ((relPairEquivMor R) ⁻¹' s)
        rw [heq]
        exact ht
      measurable_invFun := fun _ hs => ⟨_, hs, rfl⟩ }
  DiscreteMeasuredGroupoid.mk (PairRelObj R)
    (Measure.map eObj R.μ)
    eObj.sigmaFinite_map
    (fun x =>
      Function.Injective.countable (f := fun s : (Σ y : PairRelObj R, x ⟶ y) => s.1.point)
        (fun a b hab => by
          rcases a with ⟨⟨y₁, _⟩, ⟨h₁⟩⟩
          rcases b with ⟨⟨y₂, _⟩, ⟨h₂⟩⟩
          dsimp at hab
          subst hab
          rfl))
    (fun y =>
      Function.Injective.countable (f := fun s : (Σ x : PairRelObj R, x ⟶ y) => s.1.point)
        (fun a b hab => by
          rcases a with ⟨⟨x₁, _⟩, ⟨h₁⟩⟩
          rcases b with ⟨⟨x₂, _⟩, ⟨h₂⟩⟩
          dsimp at hab
          subst hab
          rfl))
    (Measure.map eMor R.νL)
    (Measure.map eMor R.νR)
    eMor.sigmaFinite_map
    eMor.sigmaFinite_map
    (Measure.AbsolutelyContinuous.map R.quasiInvariant_LR eMor.measurable)
    (Measure.AbsolutelyContinuous.map R.quasiInvariant_RL eMor.measurable)

/-- Every equivalence-relation groupoid is principal: isotropy at every object is
trivial (`Subsingleton (x ⟶ x)`). -/
theorem toDiscreteMeasuredGroupoid_principal (R : CountableMeasuredEquivRelation.{u})
    [Countable R.X] (x : (toDiscreteMeasuredGroupoid R).Obj) :
    Subsingleton (x ⟶ x) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- Concrete discrete measured groupoid on a single point with `ZMod 2` isotropy,
witnessing a genuine measured groupoid beyond equivalence relations. -/
def zmod2SingleObjGroupoid : DiscreteMeasuredGroupoid.{0} :=
  letI _mObj : MeasurableSpace (CategoryTheory.SingleObj (Multiplicative (ZMod 2))) := ⊤
  letI _mMor : MeasurableSpace
      (Σ p : CategoryTheory.SingleObj (Multiplicative (ZMod 2)) ×
        CategoryTheory.SingleObj (Multiplicative (ZMod 2)), p.1 ⟶ p.2) := ⊤
  haveI : MeasurableSingletonClass
      (Σ p : CategoryTheory.SingleObj (Multiplicative (ZMod 2)) ×
        CategoryTheory.SingleObj (Multiplicative (ZMod 2)), p.1 ⟶ p.2) := ⟨fun _ => trivial⟩
  haveI : Finite
      (Σ p : CategoryTheory.SingleObj (Multiplicative (ZMod 2)) ×
        CategoryTheory.SingleObj (Multiplicative (ZMod 2)), p.1 ⟶ p.2) :=
    Finite.of_equiv (Multiplicative (ZMod 2))
      { toFun := fun g => ⟨(CategoryTheory.SingleObj.star _, CategoryTheory.SingleObj.star _), g⟩
        invFun := fun s => s.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨(), ()⟩, _⟩ => rfl }
  DiscreteMeasuredGroupoid.mk (CategoryTheory.SingleObj (Multiplicative (ZMod 2)))
    (Measure.dirac (CategoryTheory.SingleObj.star _))
    inferInstance
    (fun _ => inferInstance)
    (fun _ => inferInstance)
    Measure.count
    Measure.count
    inferInstance
    inferInstance
    Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl

/-- `zmod2SingleObjGroupoid` is NOT principal: it has nontrivial isotropy `ZMod 2`,
strictly separating discrete measured groupoids from equivalence relations. -/
theorem zmod2SingleObjGroupoid_not_principal :
    ¬ ∀ x : zmod2SingleObjGroupoid.Obj, Subsingleton (x ⟶ x) := by
  intro hsub
  have h := hsub (CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)))
  let g1 : CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)) ⟶
      CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)) :=
    Multiplicative.ofAdd (1 : ZMod 2)
  let g0 : CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)) ⟶
      CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)) :=
    Multiplicative.ofAdd (0 : ZMod 2)
  have h10 : g1 = g0 := @Subsingleton.elim _ h g1 g0
  have hval : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h10
  norm_num at hval

/-! =========================================================================
    2. Radon–Nikodym 1-Cocycle & `GroupoidCocycle` Bridge
    ========================================================================= -/

/-- The raw `ℝ≥0∞`-valued Radon–Nikodym derivative `dνL / dνR` on `RelPair R.rel`. -/
def rawRNDeriv (R : CountableMeasuredEquivRelation.{u}) : RelPair R.rel → ℝ≥0∞ :=
  R.νL.rnDeriv R.νR

theorem withDensity_rawRNDeriv (R : CountableMeasuredEquivRelation.{u}) :
    R.νR.withDensity (rawRNDeriv R) = R.νL :=
  Measure.withDensity_rnDeriv_eq R.νL R.νR R.quasiInvariant_LR

theorem rawRNDeriv_pos_ae (R : CountableMeasuredEquivRelation.{u}) :
    ∀ᵐ p ∂ R.νL, 0 < rawRNDeriv R p :=
  Measure.rnDeriv_pos R.quasiInvariant_LR

/-- A strictly positive real-valued multiplicative 1-cocycle `D : RelPair R.rel → ℝ`
representing the Radon–Nikodym derivative `dνL / dνR`. -/
def RadonNikodymOneCocycle (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  { toFun : RelPair R.rel → ℝ //
    Measurable toFun ∧
    (∀ p : RelPair R.rel, 0 < toFun p) ∧
    (∀ (x y z : R.X) (hxy : R.rel x y) (hyz : R.rel y z),
      toFun ⟨(x, z), R.equiv.trans hxy hyz⟩ =
        toFun ⟨(x, y), hxy⟩ * toFun ⟨(y, z), hyz⟩) ∧
    ((fun p => ENNReal.ofReal (toFun p)) =ᵐ[R.νR] rawRNDeriv R) }

namespace RadonNikodymOneCocycle

def toFun {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    RelPair R.rel → ℝ := D.1

theorem measurable_toFun {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    Measurable D.toFun := D.2.1

theorem pos {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    ∀ p : RelPair R.rel, 0 < D.toFun p := D.2.2.1

theorem mul_cocycle {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    ∀ (x y z : R.X) (hxy : R.rel x y) (hyz : R.rel y z),
      D.toFun ⟨(x, z), R.equiv.trans hxy hyz⟩ =
        D.toFun ⟨(x, y), hxy⟩ * D.toFun ⟨(y, z), hyz⟩ := D.2.2.2.1

theorem ae_eq_rnDeriv {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    (fun p => ENNReal.ofReal (D.toFun p)) =ᵐ[R.νR] rawRNDeriv R := D.2.2.2.2

def mk {R : CountableMeasuredEquivRelation.{u}}
    (toFun : RelPair R.rel → ℝ)
    (measurable_toFun : Measurable toFun)
    (pos : ∀ p : RelPair R.rel, 0 < toFun p)
    (mul_cocycle :
      ∀ (x y z : R.X) (hxy : R.rel x y) (hyz : R.rel y z),
        toFun ⟨(x, z), R.equiv.trans hxy hyz⟩ =
          toFun ⟨(x, y), hxy⟩ * toFun ⟨(y, z), hyz⟩)
    (ae_eq_rnDeriv : (fun p => ENNReal.ofReal (toFun p)) =ᵐ[R.νR] rawRNDeriv R) :
    RadonNikodymOneCocycle R :=
  ⟨toFun, measurable_toFun, pos, mul_cocycle, ae_eq_rnDeriv⟩

end RadonNikodymOneCocycle

section WeightedRN

open Classical in
/-- Constructive Radon–Nikodym 1-cocycle `D(x, y) = w(x) / w(y)` for a weighted
finite measured equivalence relation. -/
def weightedRNDeriv
    (X : Type u) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X → ℝ≥0) (hw : ∀ x, 0 < w x)
    (rel : X → X → Prop) (heq : Equivalence rel)
    (hmeas : MeasurableSet {p : X × X | rel p.1 p.2}) :
    RadonNikodymOneCocycle
      (CountableMeasuredEquivRelation.ofWeightedFiniteRelation X w hw rel heq hmeas) :=
  letI : Countable X := Finite.to_countable
  letI : Countable (RelPair rel) := Subtype.countable
  RadonNikodymOneCocycle.mk
    (fun p => (w p.1.1 : ℝ) / (w p.1.2 : ℝ))
    (by
      change Measurable (fun p : RelPair rel => (w p.1.1 : ℝ) / (w p.1.2 : ℝ))
      exact measurable_of_countable _)
    (fun p => div_pos (NNReal.coe_pos.mpr (hw p.1.1)) (NNReal.coe_pos.mpr (hw p.1.2)))
    (fun x y z _ _ => by
      have hwy : (w y : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hw y)).ne'
      field_simp [hwy])
    (by
      let f : RelPair rel → ℝ≥0∞ :=
        fun p => ENNReal.ofReal ((w p.1.1 : ℝ) / (w p.1.2 : ℝ))
      let νR0 : Measure (RelPair rel) :=
        Measure.sum (fun p : RelPair rel => (w p.1.2 : ℝ≥0∞) • Measure.dirac p)
      let νL0 : Measure (RelPair rel) :=
        Measure.sum (fun p : RelPair rel => (w p.1.1 : ℝ≥0∞) • Measure.dirac p)
      have : SigmaFinite νR0 := by
        refine ⟨⟨⟨fun _ => Set.univ, fun _ => Set.mem_univ _, ?_, Set.iUnion_const _⟩⟩⟩
        intro _
        simp only [νR0, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
          Pi.one_apply, smul_eq_mul, mul_one]
        rw [tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun p _ => ENNReal.coe_lt_top
      have hf_meas : Measurable f := measurable_of_countable _
      have hwd : νR0.withDensity f = νL0 := by
        ext s hs
        rw [withDensity_apply _ hs]
        change (∫⁻ p in s, f p ∂ νR0) = νL0 s
        rw [Measure.restrict_sum _ hs, lintegral_sum_measure, Measure.sum_apply _ hs]
        refine tsum_congr fun p => ?_
        rw [Measure.restrict_smul, lintegral_smul_measure]
        rw [← lintegral_indicator hs, lintegral_dirac' _ (hf_meas.indicator hs)]
        by_cases hps : p ∈ s
        · simp only [Set.indicator_of_mem hps, Measure.smul_apply,
            Measure.dirac_apply' _ hs, smul_eq_mul, Pi.one_apply, mul_one, f]
          have hw2 : (0 : ℝ≥0) < w p.1.2 := hw p.1.2
          rw [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hw2)]
          have hc1 : ENNReal.ofReal (w p.1.1 : ℝ) = (w p.1.1 : ℝ≥0∞) := by simp
          have hc2 : ENNReal.ofReal (w p.1.2 : ℝ) = (w p.1.2 : ℝ≥0∞) := by simp
          rw [hc1, hc2, ENNReal.mul_div_cancel]
          · exact ENNReal.coe_ne_zero.mpr hw2.ne'
          · exact ENNReal.coe_ne_top
        · simp [hps, Measure.dirac_apply' _ hs]
      have hrn : (νR0.withDensity f).rnDeriv νR0 =ᵐ[νR0] f :=
        Measure.rnDeriv_withDensity νR0 hf_meas
      rw [hwd] at hrn
      exact hrn.symm)

end WeightedRN

/-- Constructive Radon–Nikodym 1-cocycle on `twoPointNonUnimodularRelation`. -/
def twoPointNonUnimodularRNDeriv :
    RadonNikodymOneCocycle twoPointNonUnimodularRelation :=
  letI : MeasurableSpace (Fin 2) := ⊤
  weightedRNDeriv (Fin 2) ![1, 2] (fun i => by fin_cases i <;> norm_num)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ

/-- Concrete non-unimodular witness: `D(0, 1) = 1 / 2 ≠ 1`. -/
theorem twoPointNonUnimodular_rnDeriv_ne_one :
    twoPointNonUnimodularRNDeriv.toFun ⟨(twoPointPt 0, twoPointPt 1), trivial⟩ = (1 : ℝ) / 2 := by
  change ((![1, 2] : Fin 2 → ℝ≥0) 0 : ℝ) / ((![1, 2] : Fin 2 → ℝ≥0) 1 : ℝ) = 1 / 2
  norm_num

/-- Diagonal normalization `D(x, x) = 1` of any `RadonNikodymOneCocycle`. -/
theorem RadonNikodymOneCocycle.diag_eq_one {R : CountableMeasuredEquivRelation.{u}}
    (D : RadonNikodymOneCocycle R) (x : R.X) :
    D.toFun ⟨(x, x), R.equiv.refl x⟩ = 1 := by
  have hmul := D.mul_cocycle x x x (R.equiv.refl x) (R.equiv.refl x)
  have hpos := D.pos ⟨(x, x), R.equiv.refl x⟩
  exact mul_left_cancel₀ hpos.ne' (hmul.symm.trans (mul_one _).symm)

/-- Inverse symmetry `D(x, y) * D(y, x) = 1`. -/
theorem RadonNikodymOneCocycle.mul_symm {R : CountableMeasuredEquivRelation.{u}}
    (D : RadonNikodymOneCocycle R) {x y : R.X} (hxy : R.rel x y) :
    D.toFun ⟨(x, y), hxy⟩ * D.toFun ⟨(y, x), R.equiv.symm hxy⟩ = 1 := by
  rw [← D.mul_cocycle x y x hxy (R.equiv.symm hxy)]
  exact D.diag_eq_one x

/-- Reciprocal symmetry `D(x, y) = (D(y, x))⁻¹`. -/
theorem RadonNikodymOneCocycle.symm_inv {R : CountableMeasuredEquivRelation.{u}}
    (D : RadonNikodymOneCocycle R) {x y : R.X} (hxy : R.rel x y) :
    D.toFun ⟨(x, y), hxy⟩ = (D.toFun ⟨(y, x), R.equiv.symm hxy⟩)⁻¹ :=
  eq_inv_of_mul_eq_one_left (D.mul_symm hxy)

/-- Constant `ℝˣ` coefficient system over `PairRelObj R`, bridging to
`InfoGeometry.Cocycle.GroupoidMultiplicativeCoefficientSystem`. -/
def trivialUnitsCoeffSystem (R : CountableMeasuredEquivRelation.{u}) :
    InfoGeometry.Cocycle.GroupoidMultiplicativeCoefficientSystem.{u, 0} (PairRelObj R) where
  coeff _ := ℝˣ
  instGroup _ := inferInstance
  transport _ := MonoidHom.id ℝˣ
  transport_id _ := rfl
  transport_comp _ _ := rfl

/-- Bridge packaging any `RadonNikodymOneCocycle` as a repository
`InfoGeometry.Cocycle.GroupoidMultiplicativeCocycle`. -/
def radonNikodym_bridges_to_groupoidMultiplicativeCocycle
    {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    InfoGeometry.Cocycle.GroupoidMultiplicativeCocycle (trivialUnitsCoeffSystem R) where
  toFun {x y} f := Units.mk0 (D.toFun ⟨(x.point, y.point), f.down⟩) (D.pos _).ne'
  map_id x := by
    apply Units.ext
    exact D.diag_eq_one x.point
  map_comp {x y z} f g := by
    apply Units.ext
    exact D.mul_cocycle x.point y.point z.point f.down g.down

/-- Bridge packaging any `RadonNikodymOneCocycle` as a
`InfoGeometry.Cocycle.CategoryMultiplicativeCocycle` into `SingleObj ℝˣ`. -/
def radonNikodym_toCategoryMultiplicativeCocycle
    {R : CountableMeasuredEquivRelation.{u}} (D : RadonNikodymOneCocycle R) :
    InfoGeometry.Cocycle.CategoryMultiplicativeCocycle (PairRelObj R) ℝˣ where
  obj _ := ()
  map {x y} f := Units.mk0 (D.toFun ⟨(x.point, y.point), f.down⟩) (D.pos _).ne'
  map_id x := by
    change Units.mk0 (D.toFun ⟨(x.point, x.point), _⟩) _ = (1 : ℝˣ)
    apply Units.ext
    exact D.diag_eq_one x.point
  map_comp {x y z} f g := by
    apply Units.ext
    change D.toFun ⟨(x.point, z.point), _⟩ =
      D.toFun ⟨(y.point, z.point), g.down⟩ * D.toFun ⟨(x.point, y.point), f.down⟩
    rw [mul_comm]
    exact D.mul_cocycle x.point y.point z.point f.down g.down

/-- The bridged cocycle matches the underlying Radon–Nikodym function on every pair. -/
theorem radonNikodym_bridge_chain_rule {R : CountableMeasuredEquivRelation.{u}}
    (D : RadonNikodymOneCocycle R) {x y z : R.X}
    (hxy : R.rel x y) (hyz : R.rel y z) :
    (Units.val (α := ℝ) ((radonNikodym_bridges_to_groupoidMultiplicativeCocycle D).toFun
      (X := PairRelObj.mk x) (Y := PairRelObj.mk z) ⟨R.equiv.trans hxy hyz⟩)) =
      (Units.val (α := ℝ) ((radonNikodym_bridges_to_groupoidMultiplicativeCocycle D).toFun
        (X := PairRelObj.mk x) (Y := PairRelObj.mk y) ⟨hxy⟩)) *
      (Units.val (α := ℝ) ((radonNikodym_bridges_to_groupoidMultiplicativeCocycle D).toFun
        (X := PairRelObj.mk y) (Y := PairRelObj.mk z) ⟨hyz⟩)) := by
  exact D.mul_cocycle x y z hxy hyz

/-! =========================================================================
    3. Normalized Borel 2-Cocycles (`NormalizedGroupoidTwoCocycle`)
    ========================================================================= -/

/-- A normalized Borel 2-cocycle `σ : R^(2) → Circle` (`U(1)`), without
assuming skew-symmetry (`σ(x, y, x) = 1` is NOT forced). -/
def NormalizedGroupoidTwoCocycle (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  { toFun : RelTriple R.rel → Circle //
    Measurable toFun ∧
    (∀ (x y z w : R.X) (hxy : R.rel x y) (hyz : R.rel y z) (hzw : R.rel z w),
      toFun ⟨(x, y, z), hxy, hyz⟩ *
        toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ =
      toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ *
        toFun ⟨(y, z, w), hyz, hzw⟩) ∧
    (∀ (x y : R.X) (hxy : R.rel x y),
      toFun ⟨(x, x, y), R.equiv.refl x, hxy⟩ = 1) ∧
    (∀ (x y : R.X) (hxy : R.rel x y),
      toFun ⟨(x, y, y), hxy, R.equiv.refl y⟩ = 1) }

namespace NormalizedGroupoidTwoCocycle

def toFun {R : CountableMeasuredEquivRelation.{u}} (σ : NormalizedGroupoidTwoCocycle R) :
    RelTriple R.rel → Circle := σ.1

theorem measurable_toFun {R : CountableMeasuredEquivRelation.{u}}
    (σ : NormalizedGroupoidTwoCocycle R) : Measurable σ.toFun := σ.2.1

theorem cocycle_identity {R : CountableMeasuredEquivRelation.{u}}
    (σ : NormalizedGroupoidTwoCocycle R) :
    ∀ (x y z w : R.X) (hxy : R.rel x y) (hyz : R.rel y z) (hzw : R.rel z w),
      σ.toFun ⟨(x, y, z), hxy, hyz⟩ *
        σ.toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ =
      σ.toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ *
        σ.toFun ⟨(y, z, w), hyz, hzw⟩ := σ.2.2.1

theorem norm_left {R : CountableMeasuredEquivRelation.{u}} (σ : NormalizedGroupoidTwoCocycle R) :
    ∀ (x y : R.X) (hxy : R.rel x y),
      σ.toFun ⟨(x, x, y), R.equiv.refl x, hxy⟩ = 1 := σ.2.2.2.1

theorem norm_right {R : CountableMeasuredEquivRelation.{u}} (σ : NormalizedGroupoidTwoCocycle R) :
    ∀ (x y : R.X) (hxy : R.rel x y),
      σ.toFun ⟨(x, y, y), hxy, R.equiv.refl y⟩ = 1 := σ.2.2.2.2

def mk {R : CountableMeasuredEquivRelation.{u}}
    (toFun : RelTriple R.rel → Circle)
    (measurable_toFun : Measurable toFun)
    (cocycle_identity :
      ∀ (x y z w : R.X) (hxy : R.rel x y) (hyz : R.rel y z) (hzw : R.rel z w),
        toFun ⟨(x, y, z), hxy, hyz⟩ *
          toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ =
        toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ *
          toFun ⟨(y, z, w), hyz, hzw⟩)
    (norm_left :
      ∀ (x y : R.X) (hxy : R.rel x y),
        toFun ⟨(x, x, y), R.equiv.refl x, hxy⟩ = 1)
    (norm_right :
      ∀ (x y : R.X) (hxy : R.rel x y),
        toFun ⟨(x, y, y), hxy, R.equiv.refl y⟩ = 1) :
    NormalizedGroupoidTwoCocycle R :=
  ⟨toFun, measurable_toFun, cocycle_identity, norm_left, norm_right⟩

end NormalizedGroupoidTwoCocycle

/-- The trivial normalized 2-cocycle `σ ≡ 1`. -/
def trivialTwoCocycle (R : CountableMeasuredEquivRelation.{u}) :
    NormalizedGroupoidTwoCocycle R :=
  NormalizedGroupoidTwoCocycle.mk
    (fun _ => 1)
    measurable_const
    (fun _ _ _ _ _ _ _ => by simp)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- Bicharacter on `Fin 2 × Fin 2` taking values in `{1, -1} ⊂ Circle`,
producing a nontrivial normalized 2-cocycle on `kleinFourRelation`. -/
def kleinFourBicharacter (u v : Fin 2 × Fin 2) : Circle :=
  if (u.1.val * v.2.val) % 2 = 1 then (-1 : Circle) else 1

private theorem kleinFourBicharacter_add_left (u₁ u₂ v : Fin 2 × Fin 2) :
    kleinFourBicharacter (u₁ + u₂) v =
      kleinFourBicharacter u₁ v * kleinFourBicharacter u₂ v := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;>
    simp [kleinFourBicharacter]

private theorem kleinFourBicharacter_add_right (u v₁ v₂ : Fin 2 × Fin 2) :
    kleinFourBicharacter u (v₁ + v₂) =
      kleinFourBicharacter u v₁ * kleinFourBicharacter u v₂ := by
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;>
    simp [kleinFourBicharacter]

/-- Point coercion helper into `kleinFourRelation.X`. -/
def kleinFourPt (p : Fin 2 × Fin 2) : kleinFourRelation.X := p

/-- A nontrivial normalized 2-cocycle on `kleinFourRelation`. -/
def kleinFourTwoCocycle : NormalizedGroupoidTwoCocycle kleinFourRelation :=
  letI : MeasurableSpace (Fin 2 × Fin 2) := ⊤
  letI : MeasurableSingletonClass (Fin 2 × Fin 2) := ⟨fun _ => trivial⟩
  letI : Countable (Fin 2 × Fin 2) := Finite.to_countable
  NormalizedGroupoidTwoCocycle.mk
    (fun t =>
      let x : Fin 2 × Fin 2 := t.1.1
      let y : Fin 2 × Fin 2 := t.1.2.1
      let z : Fin 2 × Fin 2 := t.1.2.2
      kleinFourBicharacter (x - y) (y - z))
    (by
      change Measurable (fun t : RelTriple (fun _ _ : Fin 2 × Fin 2 => True) =>
        kleinFourBicharacter (t.1.1 - t.1.2.1) (t.1.2.1 - t.1.2.2))
      exact measurable_of_countable _)
    (fun x y z w _ _ _ => by
      let x0 : Fin 2 × Fin 2 := x
      let y0 : Fin 2 × Fin 2 := y
      let z0 : Fin 2 × Fin 2 := z
      let w0 : Fin 2 × Fin 2 := w
      change kleinFourBicharacter (x0 - y0) (y0 - z0) * kleinFourBicharacter (x0 - z0) (z0 - w0) =
        kleinFourBicharacter (x0 - y0) (y0 - w0) * kleinFourBicharacter (y0 - z0) (z0 - w0)
      have hxz : x0 - z0 = (x0 - y0) + (y0 - z0) := by abel
      have hyw : y0 - w0 = (y0 - z0) + (z0 - w0) := by abel
      rw [hxz, hyw, kleinFourBicharacter_add_left, kleinFourBicharacter_add_right]
      ac_rfl)
    (fun x y _ => by
      let x0 : Fin 2 × Fin 2 := x
      let y0 : Fin 2 × Fin 2 := y
      change kleinFourBicharacter (x0 - x0) (x0 - y0) = 1
      simp [kleinFourBicharacter])
    (fun x y _ => by
      let x0 : Fin 2 × Fin 2 := x
      let y0 : Fin 2 × Fin 2 := y
      change kleinFourBicharacter (x0 - y0) (y0 - y0) = 1
      simp [kleinFourBicharacter])

/-- Witness that `kleinFourTwoCocycle` is genuinely nontrivial (`≠ 1`). -/
theorem kleinFourTwoCocycle_nontrivial :
    kleinFourTwoCocycle.toFun
      ⟨(kleinFourPt (0, 0), kleinFourPt (1, 1), kleinFourPt (1, 0)), trivial, trivial⟩ ≠ 1 := by
  change kleinFourBicharacter ((0, 0) - (1, 1)) ((1, 1) - (1, 0)) ≠ 1
  have h : kleinFourBicharacter ((0, 0) - (1, 1)) ((1, 1) - (1, 0)) = (-1 : Circle) := by
    simp [kleinFourBicharacter]
  rw [h]
  intro heq
  have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg (fun c : Circle => (c : ℂ)) heq
  norm_num at hc

namespace NormalizedGroupoidTwoCocycle

variable {R : CountableMeasuredEquivRelation.{u}} (σ : NormalizedGroupoidTwoCocycle R)

theorem diag_diag (x : R.X) :
    σ.toFun ⟨(x, x, x), R.equiv.refl x, R.equiv.refl x⟩ = 1 :=
  σ.norm_left x x (R.equiv.refl x)

/-- Pure 2-cocycle symmetry `σ(x, y, x) = σ(y, x, y)` without skew-symmetry. -/
theorem back_forth_eq_symm {x y : R.X} (hxy : R.rel x y) :
    σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ =
      σ.toFun ⟨(y, x, y), R.equiv.symm hxy, hxy⟩ := by
  have hc := σ.cocycle_identity x y x y hxy (R.equiv.symm hxy) hxy
  rw [σ.norm_left x y hxy, σ.norm_right x y hxy, mul_one, one_mul] at hc
  exact hc

/-- Pure 2-cocycle identity supporting `(a * b)* = b* * a*`. -/
theorem mul_star_cocycle {x y z : R.X} (hxy : R.rel x y) (hyz : R.rel y z) :
    σ.toFun ⟨(x, y, z), hxy, hyz⟩ *
      σ.toFun ⟨(x, z, x), R.equiv.trans hxy hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
      σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩ =
    σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ *
      σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ := by
  have h1 := σ.cocycle_identity x y z x hxy hyz (R.equiv.symm (R.equiv.trans hxy hyz))
  have h2 := σ.cocycle_identity y z x y hyz (R.equiv.symm (R.equiv.trans hxy hyz)) hxy
  have h3 := σ.cocycle_identity z x y x (R.equiv.symm (R.equiv.trans hxy hyz)) hxy (R.equiv.symm hxy)
  rw [σ.norm_right z x (R.equiv.symm (R.equiv.trans hxy hyz)), one_mul] at h3
  have h4 := σ.back_forth_eq_symm hxy
  have hmid :
      σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
        σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩ =
      σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ := by
    have hmul :
        (σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
          σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩) *
          σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ =
        σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ *
          σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ := by
      calc
        (σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
            σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩) *
            σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩
          = (σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
              σ.toFun ⟨(y, x, y), R.equiv.symm hxy, hxy⟩) *
              σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩ := by
            rw [← h4]; ac_rfl
        _ = (σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ *
              σ.toFun ⟨(z, x, y), R.equiv.symm (R.equiv.trans hxy hyz), hxy⟩) *
              σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩ := by
            rw [h2]
        _ = σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ *
              (σ.toFun ⟨(z, x, y), R.equiv.symm (R.equiv.trans hxy hyz), hxy⟩ *
              σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩) := by ac_rfl
        _ = σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ *
              σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ := by
            rw [h3]
    exact mul_right_cancel hmul
  calc
    σ.toFun ⟨(x, y, z), hxy, hyz⟩ *
        σ.toFun ⟨(x, z, x), R.equiv.trans hxy hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
        σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩
      = (σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ *
          σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩) *
          σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩ := by
        rw [h1]
    _ = σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ *
          (σ.toFun ⟨(y, z, x), hyz, R.equiv.symm (R.equiv.trans hxy hyz)⟩ *
          σ.toFun ⟨(z, y, x), R.equiv.symm hyz, R.equiv.symm hxy⟩) := by ac_rfl
    _ = σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ *
          σ.toFun ⟨(y, z, y), hyz, R.equiv.symm hyz⟩ := by rw [hmid]

/-- Pure 2-cocycle identity supporting `(L_a)^* = L_{a^*}`. -/
theorem left_adjoint_cocycle {x y z : R.X} (hxy : R.rel x y) (hyz : R.rel y z) :
    σ.toFun ⟨(x, y, z), hxy, hyz⟩ *
      σ.toFun ⟨(y, x, z), R.equiv.symm hxy, R.equiv.trans hxy hyz⟩ =
    σ.toFun ⟨(y, x, y), R.equiv.symm hxy, hxy⟩ := by
  have hc := σ.cocycle_identity y x y z (R.equiv.symm hxy) hxy hyz
  rw [σ.norm_left y z hyz, mul_one] at hc
  rw [mul_comm, hc]

/-- Pure 2-cocycle identity supporting `(R_a)^* = R_{a^+}` with `D(x, y)`. -/
theorem right_adjoint_cocycle {x y z : R.X} (hxy : R.rel x y) (hyz : R.rel y z) :
    σ.toFun ⟨(x, y, z), hxy, hyz⟩ *
      σ.toFun ⟨(x, z, y), R.equiv.trans hxy hyz, R.equiv.symm hyz⟩ =
    σ.toFun ⟨(z, y, z), R.equiv.symm hyz, hyz⟩ := by
  have hc := σ.cocycle_identity x z y z (R.equiv.trans hxy hyz) (R.equiv.symm hyz) hyz
  rw [σ.norm_right x z (R.equiv.trans hxy hyz), one_mul] at hc
  rw [mul_comm, hc]

end NormalizedGroupoidTwoCocycle

/-! =========================================================================
    4. Twisted Convolution `*`-Algebra (`TwistedRelationKernel`)
    ========================================================================= -/

/-- Bounded band-limited (left- and right-finite) kernel on `RelPair R.rel`,
matching Feldman–Moore II Defn. 2.1. -/
def TwistedRelationKernel (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  { toFun : RelPair R.rel → ℂ //
    (∃ B : ℝ, 0 ≤ B ∧ ∀ p : RelPair R.rel, ‖toFun p‖ ≤ B) ∧
    ∃ (finite_left_fiber :
        ∀ x : R.X, {y : R.X | ∃ h : R.rel x y, toFun ⟨(x, y), h⟩ ≠ 0}.Finite)
      (finite_right_fiber :
        ∀ y : R.X, {x : R.X | ∃ h : R.rel x y, toFun ⟨(x, y), h⟩ ≠ 0}.Finite),
      (∃ N : ℕ, ∀ x : R.X, (finite_left_fiber x).toFinset.card ≤ N) ∧
      (∃ N : ℕ, ∀ y : R.X, (finite_right_fiber y).toFinset.card ≤ N) }

namespace TwistedRelationKernel

section
open Classical

variable {R : CountableMeasuredEquivRelation.{u}}

def toFun (a : TwistedRelationKernel R) : RelPair R.rel → ℂ := a.1

theorem bounded (a : TwistedRelationKernel R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : RelPair R.rel, ‖a.toFun p‖ ≤ B :=
  a.2.1

theorem finite_left_fiber (a : TwistedRelationKernel R) :
    ∀ x : R.X, {y : R.X | ∃ h : R.rel x y, a.toFun ⟨(x, y), h⟩ ≠ 0}.Finite :=
  let ⟨hl, _, _⟩ := a.2.2
  hl

theorem finite_right_fiber (a : TwistedRelationKernel R) :
    ∀ y : R.X, {x : R.X | ∃ h : R.rel x y, a.toFun ⟨(x, y), h⟩ ≠ 0}.Finite :=
  let ⟨_, hr, _⟩ := a.2.2
  hr

theorem left_card_bounded (a : TwistedRelationKernel R) :
    ∃ N : ℕ, ∀ x : R.X, (a.finite_left_fiber x).toFinset.card ≤ N :=
  let ⟨_, _, hlc, _⟩ := a.2.2
  hlc

theorem right_card_bounded (a : TwistedRelationKernel R) :
    ∃ N : ℕ, ∀ y : R.X, (a.finite_right_fiber y).toFinset.card ≤ N :=
  let ⟨_, _, _, hrc⟩ := a.2.2
  hrc

def mk (toFun : RelPair R.rel → ℂ)
    (bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : RelPair R.rel, ‖toFun p‖ ≤ B)
    (finite_left_fiber :
      ∀ x : R.X, {y : R.X | ∃ h : R.rel x y, toFun ⟨(x, y), h⟩ ≠ 0}.Finite)
    (finite_right_fiber :
      ∀ y : R.X, {x : R.X | ∃ h : R.rel x y, toFun ⟨(x, y), h⟩ ≠ 0}.Finite)
    (left_card_bounded : ∃ N : ℕ, ∀ x : R.X, (finite_left_fiber x).toFinset.card ≤ N)
    (right_card_bounded : ∃ N : ℕ, ∀ y : R.X, (finite_right_fiber y).toFinset.card ≤ N) :
    TwistedRelationKernel R :=
  ⟨toFun, bounded, finite_left_fiber, finite_right_fiber, left_card_bounded, right_card_bounded⟩

@[ext]
theorem ext {a b : TwistedRelationKernel R} (h : a.toFun = b.toFun) : a = b :=
  Subtype.ext h

/-- Uniform sup-norm bound extracted from `a.bounded`. -/
def supBound (a : TwistedRelationKernel R) : ℝ :=
  Classical.choose a.bounded

theorem supBound_nonneg (a : TwistedRelationKernel R) : 0 ≤ a.supBound :=
  (Classical.choose_spec a.bounded).1

theorem norm_le_supBound (a : TwistedRelationKernel R) (p : RelPair R.rel) :
    ‖a.toFun p‖ ≤ a.supBound :=
  (Classical.choose_spec a.bounded).2 p

/-- Uniform left-fiber degree bound extracted from `a.left_card_bounded`. -/
def leftDegreeBound (a : TwistedRelationKernel R) : ℕ :=
  Classical.choose a.left_card_bounded

theorem left_card_le (a : TwistedRelationKernel R) (x : R.X) :
    (a.finite_left_fiber x).toFinset.card ≤ a.leftDegreeBound :=
  Classical.choose_spec a.left_card_bounded x

/-- Uniform right-fiber degree bound extracted from `a.right_card_bounded`. -/
def rightDegreeBound (a : TwistedRelationKernel R) : ℕ :=
  Classical.choose a.right_card_bounded

theorem right_card_le (a : TwistedRelationKernel R) (y : R.X) :
    (a.finite_right_fiber y).toFinset.card ≤ a.rightDegreeBound :=
  Classical.choose_spec a.right_card_bounded y

instance : Zero (TwistedRelationKernel R) where
  zero :=
    mk (fun _ => 0)
      ⟨0, le_rfl, fun _ => by simp⟩
      (fun _ => by simp)
      (fun _ => by simp)
      ⟨0, fun _ => by simp⟩
      ⟨0, fun _ => by simp⟩

instance : One (TwistedRelationKernel R) where
  one :=
    mk (fun p => if p.1.1 = p.1.2 then 1 else 0)
      ⟨1, zero_le_one, fun p => by split_ifs <;> norm_num⟩
      (fun x =>
        (Set.finite_singleton x).subset fun y ⟨_, hy⟩ => by
          simp only [Set.mem_singleton_iff]
          by_contra hne
          exact hy (ite_eq_right_iff.mpr fun h => absurd h.symm hne))
      (fun y =>
        (Set.finite_singleton y).subset fun x ⟨_, hx⟩ => by
          simp only [Set.mem_singleton_iff]
          by_contra hne
          exact hx (ite_eq_right_iff.mpr fun h => absurd h hne))
      ⟨1, fun x => by
        refine (Finset.card_le_card (t := {x}) fun y hy => ?_).trans (by simp)
        rw [Set.Finite.mem_toFinset] at hy
        rcases hy with ⟨_, hy⟩
        by_contra hne
        simp only [Finset.mem_singleton] at hne
        exact hy (ite_eq_right_iff.mpr fun h => absurd h.symm hne)⟩
      ⟨1, fun y => by
        refine (Finset.card_le_card (t := {y}) fun x hx => ?_).trans (by simp)
        rw [Set.Finite.mem_toFinset] at hx
        rcases hx with ⟨_, hx⟩
        by_contra hne
        simp only [Finset.mem_singleton] at hne
        exact hx (ite_eq_right_iff.mpr fun h => absurd h hne)⟩

instance : Add (TwistedRelationKernel R) where
  add a b :=
    mk (fun p => a.toFun p + b.toFun p)
      ⟨a.supBound + b.supBound, add_nonneg a.supBound_nonneg b.supBound_nonneg,
        fun p => (norm_add_le _ _).trans (add_le_add (a.norm_le_supBound p) (b.norm_le_supBound p))⟩
      (fun x =>
        ((a.finite_left_fiber x).union (b.finite_left_fiber x)).subset fun y ⟨h, hy⟩ => by
          by_cases ha : a.toFun ⟨(x, y), h⟩ = 0
          · exact Or.inr ⟨h, fun hb => hy (by simp [ha, hb])⟩
          · exact Or.inl ⟨h, ha⟩)
      (fun y =>
        ((a.finite_right_fiber y).union (b.finite_right_fiber y)).subset fun x ⟨h, hx⟩ => by
          by_cases ha : a.toFun ⟨(x, y), h⟩ = 0
          · exact Or.inr ⟨h, fun hb => hx (by simp [ha, hb])⟩
          · exact Or.inl ⟨h, ha⟩)
      ⟨a.leftDegreeBound + b.leftDegreeBound, fun x => by
        refine (Finset.card_le_card (t := (a.finite_left_fiber x).toFinset ∪
          (b.finite_left_fiber x).toFinset) fun y hy => ?_).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a.left_card_le x) (b.left_card_le x)))
        rw [Set.Finite.mem_toFinset] at hy
        rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        rcases hy with ⟨h, hy⟩
        by_cases ha : a.toFun ⟨(x, y), h⟩ = 0
        · exact Or.inr ⟨h, fun hb => hy (by simp [ha, hb])⟩
        · exact Or.inl ⟨h, ha⟩⟩
      ⟨a.rightDegreeBound + b.rightDegreeBound, fun y => by
        refine (Finset.card_le_card (t := (a.finite_right_fiber y).toFinset ∪
          (b.finite_right_fiber y).toFinset) fun x hx => ?_).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a.right_card_le y) (b.right_card_le y)))
        rw [Set.Finite.mem_toFinset] at hx
        rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        rcases hx with ⟨h, hx⟩
        by_cases ha : a.toFun ⟨(x, y), h⟩ = 0
        · exact Or.inr ⟨h, fun hb => hx (by simp [ha, hb])⟩
        · exact Or.inl ⟨h, ha⟩⟩

instance : Neg (TwistedRelationKernel R) where
  neg a :=
    mk (fun p => -a.toFun p)
      ⟨a.supBound, a.supBound_nonneg, fun p => by simpa using a.norm_le_supBound p⟩
      (fun x => by simpa using a.finite_left_fiber x)
      (fun y => by simpa using a.finite_right_fiber y)
      ⟨a.leftDegreeBound, fun x => by simpa using a.left_card_le x⟩
      ⟨a.rightDegreeBound, fun y => by simpa using a.right_card_le y⟩

instance : Sub (TwistedRelationKernel R) where
  sub a b := a + -b

instance : SMul ℂ (TwistedRelationKernel R) where
  smul c a :=
    mk (fun p => c * a.toFun p)
      ⟨‖c‖ * a.supBound, mul_nonneg (norm_nonneg c) a.supBound_nonneg,
        fun p => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (a.norm_le_supBound p) (norm_nonneg c)⟩
      (fun x => (a.finite_left_fiber x).subset fun y ⟨h, hy⟩ =>
        ⟨h, fun ha => hy (by simp [ha])⟩)
      (fun y => (a.finite_right_fiber y).subset fun x ⟨h, hx⟩ =>
        ⟨h, fun ha => hx (by simp [ha])⟩)
      ⟨a.leftDegreeBound, fun x => by
        refine (Finset.card_le_card (t := (a.finite_left_fiber x).toFinset) fun y hy => ?_).trans
          (a.left_card_le x)
        rw [Set.Finite.mem_toFinset] at hy ⊢
        rcases hy with ⟨h, hy⟩
        exact ⟨h, fun ha => hy (by simp [ha])⟩⟩
      ⟨a.rightDegreeBound, fun y => by
        refine (Finset.card_le_card (t := (a.finite_right_fiber y).toFinset) fun x hx => ?_).trans
          (a.right_card_le y)
        rw [Set.Finite.mem_toFinset] at hx ⊢
        rcases hx with ⟨h, hx⟩
        exact ⟨h, fun ha => hx (by simp [ha])⟩⟩

@[simp] theorem zero_toFun (p : RelPair R.rel) : (0 : TwistedRelationKernel R).toFun p = 0 := rfl
@[simp] theorem one_toFun (p : RelPair R.rel) :
    (1 : TwistedRelationKernel R).toFun p = if p.1.1 = p.1.2 then 1 else 0 := rfl
@[simp] theorem add_toFun (a b : TwistedRelationKernel R) (p : RelPair R.rel) :
    (a + b).toFun p = a.toFun p + b.toFun p := rfl
@[simp] theorem neg_toFun (a : TwistedRelationKernel R) (p : RelPair R.rel) :
    (-a).toFun p = -a.toFun p := rfl
@[simp] theorem sub_toFun (a b : TwistedRelationKernel R) (p : RelPair R.rel) :
    (a - b).toFun p = a.toFun p - b.toFun p := sub_eq_add_neg _ _
@[simp] theorem smul_toFun (c : ℂ) (a : TwistedRelationKernel R) (p : RelPair R.rel) :
    (c • a).toFun p = c * a.toFun p := rfl

instance : AddCommGroup (TwistedRelationKernel R) where
  add_assoc a b c := by ext p; exact add_assoc _ _ _
  zero_add a := by ext p; exact zero_add _
  add_zero a := by ext p; exact add_zero _
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg_add_cancel a := by ext p; exact neg_add_cancel _
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_comm a b := by ext p; exact add_comm _ _
  sub_eq_add_neg a b := by ext p; exact sub_eq_add_neg _ _

instance : Module ℂ (TwistedRelationKernel R) where
  one_smul a := by ext p; exact one_mul _
  mul_smul c d a := by ext p; exact mul_assoc _ _ _
  smul_zero c := by ext p; exact mul_zero _
  smul_add c a b := by ext p; exact mul_add _ _ _
  add_smul c d a := by ext p; exact add_mul _ _ _
  zero_smul a := by ext p; exact zero_mul _

/-- Identity diagonal kernel `δ_{x = y}`. -/
def identityKernel (R : CountableMeasuredEquivRelation.{u}) : TwistedRelationKernel R := 1

/-- Constructive finite-rank single-pair kernel `δ_{(x₀, y₀)}` for `h₀ : R.rel x₀ y₀`. -/
def singlePairKernel {R : CountableMeasuredEquivRelation.{u}} (x₀ y₀ : R.X) (_h₀ : R.rel x₀ y₀)
    (c : ℂ := 1) : TwistedRelationKernel R :=
  mk (fun p => if p.1 = (x₀, y₀) then c else 0)
    ⟨‖c‖, norm_nonneg c, fun p => by split_ifs <;> simp⟩
    (fun x => (Set.finite_singleton y₀).subset fun y ⟨_, hy⟩ => by
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact hy (ite_eq_right_iff.mpr fun hpair => absurd (congrArg Prod.snd hpair) hne))
    (fun y => (Set.finite_singleton x₀).subset fun x ⟨_, hx⟩ => by
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact hx (ite_eq_right_iff.mpr fun hpair => absurd (congrArg Prod.fst hpair) hne))
    ⟨1, fun x => by
      refine (Finset.card_le_card (t := {y₀}) fun y hy => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hy
      rcases hy with ⟨_, hy⟩
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact hy (ite_eq_right_iff.mpr fun hpair => absurd (congrArg Prod.snd hpair) hne)⟩
    ⟨1, fun y => by
      refine (Finset.card_le_card (t := {x₀}) fun x hx => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hx
      rcases hx with ⟨_, hx⟩
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact hx (ite_eq_right_iff.mpr fun hpair => absurd (congrArg Prod.fst hpair) hne)⟩

@[simp]
theorem singlePairKernel_apply {x₀ y₀ : R.X} (h₀ : R.rel x₀ y₀) (c : ℂ)
    (p : RelPair R.rel) :
    (singlePairKernel x₀ y₀ h₀ c).toFun p = if p.1 = (x₀, y₀) then c else 0 := rfl

section ConvolutionAndInvolution

/-- Fiberwise twisted convolution term for `(a *σ b)(x, z)` at middle vertex `y`. -/
def convTerm (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (x z y : R.X) : ℂ :=
  if hxy : R.rel x y then
    if hyz : R.rel y z then
      a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ)
    else 0
  else 0

theorem convTerm_support_subset_left (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (x z : R.X) :
    Function.support (convTerm σ a b x z) ⊆
      {y : R.X | ∃ h : R.rel x y, a.toFun ⟨(x, y), h⟩ ≠ 0} := by
  intro y hy
  simp only [Function.mem_support, convTerm] at hy
  by_cases hxy : R.rel x y
  · refine ⟨hxy, fun ha => hy ?_⟩
    simp [hxy, ha]
  · exfalso; exact hy (dite_eq_right_iff.mpr fun h => absurd h hxy)

theorem convTerm_support_subset_right (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (x z : R.X) :
    Function.support (convTerm σ a b x z) ⊆
      {y : R.X | ∃ h : R.rel y z, b.toFun ⟨(y, z), h⟩ ≠ 0} := by
  intro y hy
  simp only [Function.mem_support, convTerm] at hy
  by_cases hxy : R.rel x y
  · by_cases hyz : R.rel y z
    · refine ⟨hyz, fun hb => hy ?_⟩
      simp [hxy, hyz, hb]
    · exfalso; exact hy (by simp [hxy, hyz])
  · exfalso; exact hy (dite_eq_right_iff.mpr fun h => absurd h hxy)

theorem convTerm_finite_support (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (x z : R.X) :
    (Function.support (convTerm σ a b x z)).Finite :=
  (a.finite_left_fiber x).subset (convTerm_support_subset_left σ a b x z)

theorem convTerm_summable (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (x z : R.X) :
    Summable (convTerm σ a b x z) :=
  summable_of_hasFiniteSupport (convTerm_finite_support σ a b x z)

/-- Twisted convolution `(a *σ b)(x, z) = ∑' y ~ x, a(x,y) b(y,z) σ(x,y,z)`. -/
def twistedConvolution (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) : TwistedRelationKernel R :=
  let hleft : ∀ x : R.X, {z : R.X | ∃ _ : R.rel x z,
      (∑' y : R.X, convTerm σ a b x z y) ≠ 0}.Finite := fun x =>
    ((a.finite_left_fiber x).biUnion fun y _ => b.finite_left_fiber y).subset fun z ⟨_, hz⟩ => by
      by_contra hmem
      apply hz
      have hzero : (fun y => convTerm σ a b x z y) = 0 := by
        funext y
        by_contra hne
        have hy : y ∈ {y : R.X | ∃ h : R.rel x y, a.toFun ⟨(x, y), h⟩ ≠ 0} :=
          convTerm_support_subset_left σ a b x z hne
        have hz' : z ∈ {z : R.X | ∃ h : R.rel y z, b.toFun ⟨(y, z), h⟩ ≠ 0} :=
          convTerm_support_subset_right σ a b x z hne
        exact hmem (Set.mem_biUnion hy hz')
      rw [hzero]
      exact tsum_zero
  let hright : ∀ z : R.X, {x : R.X | ∃ _ : R.rel x z,
      (∑' y : R.X, convTerm σ a b x z y) ≠ 0}.Finite := fun z =>
    ((b.finite_right_fiber z).biUnion fun y _ => a.finite_right_fiber y).subset fun x ⟨_, hx⟩ => by
      by_contra hmem
      apply hx
      have hzero : (fun y => convTerm σ a b x z y) = 0 := by
        funext y
        by_contra hne
        have hy : y ∈ {x : R.X | ∃ h : R.rel x z, b.toFun ⟨(x, z), h⟩ ≠ 0} :=
          convTerm_support_subset_right σ a b x z hne
        have hx' : x ∈ {x : R.X | ∃ h : R.rel x y, a.toFun ⟨(x, y), h⟩ ≠ 0} :=
          convTerm_support_subset_left σ a b x z hne
        exact hmem (Set.mem_biUnion hy hx')
      rw [hzero]
      exact tsum_zero
  mk (fun p => ∑' y : R.X, convTerm σ a b p.1.1 p.1.2 y)
    (by
      refine ⟨(a.leftDegreeBound : ℝ) * (a.supBound * b.supBound),
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg a.supBound_nonneg b.supBound_nonneg), ?_⟩
      intro p
      let s : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
      have htsum :
          (∑' y : R.X, convTerm σ a b p.1.1 p.1.2 y) = ∑ y ∈ s, convTerm σ a b p.1.1 p.1.2 y :=
        tsum_eq_sum fun y hy => by
          by_contra hne
          have hmem : y ∈ Function.support (convTerm σ a b p.1.1 p.1.2) := hne
          have hsub := convTerm_support_subset_left σ a b p.1.1 p.1.2 hmem
          exact hy ((Set.Finite.mem_toFinset _).mpr hsub)
      rw [htsum]
      calc
        ‖∑ y ∈ s, convTerm σ a b p.1.1 p.1.2 y‖
          ≤ ∑ y ∈ s, ‖convTerm σ a b p.1.1 p.1.2 y‖ := norm_sum_le _ _
        _ ≤ ∑ _y ∈ s, a.supBound * b.supBound := by
          refine Finset.sum_le_sum fun y _ => ?_
          dsimp only [convTerm]
          split_ifs with hxy hyz
          · rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
            exact mul_le_mul (a.norm_le_supBound _) (b.norm_le_supBound _)
              (norm_nonneg _) a.supBound_nonneg
          · simpa using mul_nonneg a.supBound_nonneg b.supBound_nonneg
          · simpa using mul_nonneg a.supBound_nonneg b.supBound_nonneg
        _ = (s.card : ℝ) * (a.supBound * b.supBound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a.leftDegreeBound : ℝ) * (a.supBound * b.supBound) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.left_card_le p.1.1))
            (mul_nonneg a.supBound_nonneg b.supBound_nonneg))
    hleft
    hright
    (by
      refine ⟨a.leftDegreeBound * b.leftDegreeBound, fun x => ?_⟩
      let U : Finset R.X := (a.finite_left_fiber x).toFinset.biUnion fun y =>
        (b.finite_left_fiber y).toFinset
      have hsub : ∀ z ∈ (hleft x).toFinset, z ∈ U := by
        intro z hz
        rw [Set.Finite.mem_toFinset] at hz
        rcases hz with ⟨_, hz⟩
        by_contra hmem
        apply hz
        have hzero : (fun y => convTerm σ a b x z y) = 0 := by
          funext y
          by_contra hne
          have hy : y ∈ (a.finite_left_fiber x).toFinset :=
            (Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_left σ a b x z hne)
          have hz' : z ∈ (b.finite_left_fiber y).toFinset :=
            (Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_right σ a b x z hne)
          exact hmem (Finset.mem_biUnion.mpr ⟨y, hy, hz'⟩)
        rw [hzero]
        exact tsum_zero
      calc
        (hleft x).toFinset.card
          ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ (a.finite_left_fiber x).toFinset, (b.finite_left_fiber y).toFinset.card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ (a.finite_left_fiber x).toFinset, b.leftDegreeBound :=
          Finset.sum_le_sum fun y _ => b.left_card_le y
        _ = (a.finite_left_fiber x).toFinset.card * b.leftDegreeBound := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ a.leftDegreeBound * b.leftDegreeBound :=
          Nat.mul_le_mul_right _ (a.left_card_le x))
    (by
      refine ⟨b.rightDegreeBound * a.rightDegreeBound, fun z => ?_⟩
      let U : Finset R.X := (b.finite_right_fiber z).toFinset.biUnion fun y =>
        (a.finite_right_fiber y).toFinset
      have hsub : ∀ x ∈ (hright z).toFinset, x ∈ U := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rcases hx with ⟨_, hx⟩
        by_contra hmem
        apply hx
        have hzero : (fun y => convTerm σ a b x z y) = 0 := by
          funext y
          by_contra hne
          have hy : y ∈ (b.finite_right_fiber z).toFinset :=
            (Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_right σ a b x z hne)
          have hx' : x ∈ (a.finite_right_fiber y).toFinset :=
            (Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_left σ a b x z hne)
          exact hmem (Finset.mem_biUnion.mpr ⟨y, hy, hx'⟩)
        rw [hzero]
        exact tsum_zero
      calc
        (hright z).toFinset.card
          ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ (b.finite_right_fiber z).toFinset, (a.finite_right_fiber y).toFinset.card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ (b.finite_right_fiber z).toFinset, a.rightDegreeBound :=
          Finset.sum_le_sum fun y _ => a.right_card_le y
        _ = (b.finite_right_fiber z).toFinset.card * a.rightDegreeBound := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ b.rightDegreeBound * a.rightDegreeBound :=
          Nat.mul_le_mul_right _ (b.right_card_le z))

theorem twistedConvolution_apply (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) (p : RelPair R.rel) :
    (twistedConvolution σ a b).toFun p = ∑' y : R.X, convTerm σ a b p.1.1 p.1.2 y :=
  rfl

/-- Twisted involution `a*(x, y) = conj(σ(x, y, x) * a(y, x))`. -/
def twistedInvolution (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) : TwistedRelationKernel R :=
  mk (fun p => conj ((σ.toFun ⟨(p.1.1, p.1.2, p.1.1), p.2, R.equiv.symm p.2⟩ : ℂ) *
      a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩))
    ⟨a.supBound, a.supBound_nonneg, fun p => by
      rw [RCLike.norm_conj, norm_mul, Circle.norm_coe, one_mul]
      exact a.norm_le_supBound _⟩
    (fun x => (a.finite_right_fiber x).subset fun y ⟨h, hy⟩ =>
      ⟨R.equiv.symm h, fun ha => hy (by simp [ha])⟩)
    (fun y => (a.finite_left_fiber y).subset fun x ⟨h, hx⟩ =>
      ⟨R.equiv.symm h, fun ha => hx (by simp [ha])⟩)
    ⟨a.rightDegreeBound, fun x => by
      refine (Finset.card_le_card (t := (a.finite_right_fiber x).toFinset) fun y hy => ?_).trans
        (a.right_card_le x)
      rw [Set.Finite.mem_toFinset] at hy ⊢
      rcases hy with ⟨h, hy⟩
      exact ⟨R.equiv.symm h, fun ha => hy (by simp [ha])⟩⟩
    ⟨a.leftDegreeBound, fun y => by
      refine (Finset.card_le_card (t := (a.finite_left_fiber y).toFinset) fun x hx => ?_).trans
        (a.left_card_le y)
      rw [Set.Finite.mem_toFinset] at hx ⊢
      rcases hx with ⟨h, hx⟩
      exact ⟨R.equiv.symm h, fun ha => hx (by simp [ha])⟩⟩

theorem twistedInvolution_apply (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (p : RelPair R.rel) :
    (twistedInvolution σ a).toFun p =
      conj ((σ.toFun ⟨(p.1.1, p.1.2, p.1.1), p.2, R.equiv.symm p.2⟩ : ℂ) *
        a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩) :=
  rfl

/-- Right-regular adjoint kernel `a^+(x, y) = conj(σ(x, y, x) * a(y, x)) * D(x, y)`.
Notice this uses the exact Radon–Nikodym weight `D(x, y)` (NOT the FM II p. 328
typographical swap `D(y, x)`), which is required for `(R_a)† = R_{a^+}` on `L^2(R, ν_r)`. -/
def rightInvolution (σ : NormalizedGroupoidTwoCocycle R) (D : RadonNikodymOneCocycle R)
    (a : TwistedRelationKernel R)
    (hDbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : RelPair R.rel,
      a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C) :
    TwistedRelationKernel R :=
  mk (fun p =>
      conj ((σ.toFun ⟨(p.1.1, p.1.2, p.1.1), p.2, R.equiv.symm p.2⟩ : ℂ) *
        a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩) * (D.toFun p : ℂ))
    (by
      rcases hDbound with ⟨C, hC0, hCD⟩
      refine ⟨a.supBound * C, mul_nonneg a.supBound_nonneg hC0, fun p => ?_⟩
      by_cases ha : a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ = 0
      · simp [ha, mul_nonneg a.supBound_nonneg hC0]
      · rw [norm_mul, RCLike.norm_conj, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (D.pos p).le]
        exact mul_le_mul (a.norm_le_supBound _) (hCD p ha) (D.pos p).le a.supBound_nonneg)
    (fun x => (a.finite_right_fiber x).subset fun y ⟨h, hy⟩ =>
      ⟨R.equiv.symm h, fun ha => hy (by simp [ha])⟩)
    (fun y => (a.finite_left_fiber y).subset fun x ⟨h, hx⟩ =>
      ⟨R.equiv.symm h, fun ha => hx (by simp [ha])⟩)
    ⟨a.rightDegreeBound, fun x => by
      refine (Finset.card_le_card (t := (a.finite_right_fiber x).toFinset) fun y hy => ?_).trans
        (a.right_card_le x)
      rw [Set.Finite.mem_toFinset] at hy ⊢
      rcases hy with ⟨h, hy⟩
      exact ⟨R.equiv.symm h, fun ha => hy (by simp [ha])⟩⟩
    ⟨a.leftDegreeBound, fun y => by
      refine (Finset.card_le_card (t := (a.finite_left_fiber y).toFinset) fun x hx => ?_).trans
        (a.left_card_le y)
      rw [Set.Finite.mem_toFinset] at hx ⊢
      rcases hx with ⟨h, hx⟩
      exact ⟨R.equiv.symm h, fun ha => hx (by simp [ha])⟩⟩

theorem rightInvolution_apply (σ : NormalizedGroupoidTwoCocycle R) (D : RadonNikodymOneCocycle R)
    (a : TwistedRelationKernel R)
    (hDbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : RelPair R.rel,
      a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C)
    (p : RelPair R.rel) :
    (rightInvolution σ D a hDbound).toFun p =
      conj ((σ.toFun ⟨(p.1.1, p.1.2, p.1.1), p.2, R.equiv.symm p.2⟩ : ℂ) *
        a.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩) * (D.toFun p : ℂ) :=
  rfl

theorem twistedConvolution_zero_left (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ 0 a = 0 := by
  ext p
  simp [twistedConvolution_apply, convTerm]

theorem twistedConvolution_zero_right (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ a 0 = 0 := by
  ext p
  simp [twistedConvolution_apply, convTerm]

theorem twistedConvolution_add_left (σ : NormalizedGroupoidTwoCocycle R)
    (a₁ a₂ b : TwistedRelationKernel R) :
    twistedConvolution σ (a₁ + a₂) b =
      twistedConvolution σ a₁ b + twistedConvolution σ a₂ b := by
  ext p
  simp only [twistedConvolution_apply, add_toFun]
  rw [← (convTerm_summable σ a₁ b p.1.1 p.1.2).tsum_add (convTerm_summable σ a₂ b p.1.1 p.1.2)]
  refine tsum_congr fun y => ?_
  dsimp only [convTerm]
  split_ifs <;> simp [add_mul]

theorem twistedConvolution_add_right (σ : NormalizedGroupoidTwoCocycle R)
    (a b₁ b₂ : TwistedRelationKernel R) :
    twistedConvolution σ a (b₁ + b₂) =
      twistedConvolution σ a b₁ + twistedConvolution σ a b₂ := by
  ext p
  simp only [twistedConvolution_apply, add_toFun]
  rw [← (convTerm_summable σ a b₁ p.1.1 p.1.2).tsum_add (convTerm_summable σ a b₂ p.1.1 p.1.2)]
  refine tsum_congr fun y => ?_
  dsimp only [convTerm]
  split_ifs <;> simp [mul_add, add_mul]

theorem twistedConvolution_smul_left (σ : NormalizedGroupoidTwoCocycle R)
    (c : ℂ) (a b : TwistedRelationKernel R) :
    twistedConvolution σ (c • a) b = c • twistedConvolution σ a b := by
  ext p
  simp only [twistedConvolution_apply, smul_toFun]
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  dsimp only [convTerm]
  split_ifs <;> simp [mul_assoc]

theorem twistedConvolution_smul_right (σ : NormalizedGroupoidTwoCocycle R)
    (c : ℂ) (a b : TwistedRelationKernel R) :
    twistedConvolution σ a (c • b) = c • twistedConvolution σ a b := by
  ext p
  simp only [twistedConvolution_apply, smul_toFun]
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  dsimp only [convTerm]
  split_ifs <;> simp [mul_left_comm, mul_assoc]

theorem one_twistedConvolution (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ 1 a = a := by
  ext p
  rw [twistedConvolution_apply]
  have hsingle : ∀ y : R.X, y ≠ p.1.1 → convTerm σ 1 a p.1.1 p.1.2 y = 0 := by
    intro y hy
    simp [convTerm, Ne.symm hy]
  rw [tsum_eq_single p.1.1 hsingle]
  have hnorm : σ.toFun ⟨(p.1.1, p.1.1, p.1.2), R.equiv.refl p.1.1, p.2⟩ = 1 :=
    σ.norm_left p.1.1 p.1.2 p.2
  simp [convTerm, R.equiv.refl p.1.1, p.2, hnorm]

theorem twistedConvolution_one (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ a 1 = a := by
  ext p
  rw [twistedConvolution_apply]
  have hsingle : ∀ y : R.X, y ≠ p.1.2 → convTerm σ a 1 p.1.1 p.1.2 y = 0 := by
    intro y hy
    simp [convTerm, hy]
  rw [tsum_eq_single p.1.2 hsingle]
  have hnorm : σ.toFun ⟨(p.1.1, p.1.2, p.1.2), p.2, R.equiv.refl p.1.2⟩ = 1 :=
    σ.norm_right p.1.1 p.1.2 p.2
  simp [convTerm, R.equiv.refl p.1.2, p.2, hnorm]

theorem identityKernel_twistedConvolution (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ (identityKernel R) a = a :=
  one_twistedConvolution σ a

theorem twistedConvolution_identityKernel (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedConvolution σ a (identityKernel R) = a :=
  twistedConvolution_one σ a

private theorem convTerm_mul_right_term (σ : NormalizedGroupoidTwoCocycle R)
    (a b c : TwistedRelationKernel R) (x w y z : R.X) :
    convTerm σ a b x z y * (if hzw : R.rel z w then
        c.toFun ⟨(z, w), hzw⟩ * (if hxz : R.rel x z then
          (σ.toFun ⟨(x, z, w), hxz, hzw⟩ : ℂ) else 0)
      else 0) =
    (if hxy : R.rel x y then if hyz : R.rel y z then if hzw : R.rel z w then
      a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
        (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
        (σ.toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ : ℂ)
    else 0 else 0 else 0) := by
  by_cases hxy : R.rel x y
  · by_cases hyz : R.rel y z
    · by_cases hzw : R.rel z w
      · have hxz : R.rel x z := R.equiv.trans hxy hyz
        simp only [convTerm, hxy, hyz, hzw, hxz, ↓reduceDIte]
        ring
      · simp [convTerm, hxy, hyz, hzw]
    · simp [convTerm, hxy, hyz]
  · simp only [convTerm, hxy, ↓reduceDIte, zero_mul]

private theorem convTerm_mul_left_term (σ : NormalizedGroupoidTwoCocycle R)
    (a b c : TwistedRelationKernel R) (x w y z : R.X) :
    (if hxy : R.rel x y then if hyw : R.rel y w then
        a.toFun ⟨(x, y), hxy⟩ * (σ.toFun ⟨(x, y, w), hxy, hyw⟩ : ℂ) * convTerm σ b c y w z
      else 0 else 0) =
    (if hxy : R.rel x y then if hyz : R.rel y z then if hzw : R.rel z w then
      a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
        (σ.toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ : ℂ) *
        (σ.toFun ⟨(y, z, w), hyz, hzw⟩ : ℂ)
    else 0 else 0 else 0) := by
  by_cases hxy : R.rel x y
  · by_cases hyz : R.rel y z
    · by_cases hzw : R.rel z w
      · have hyw : R.rel y w := R.equiv.trans hyz hzw
        simp only [convTerm, hxy, hyw, hyz, hzw, ↓reduceDIte]
        ring
      · simp [convTerm, hxy, hyz, hzw]
    · simp [convTerm, hxy, hyz]
  · simp only [hxy, ↓reduceDIte]

/-- Associativity of twisted convolution `(a *σ b) *σ c = a *σ (b *σ c)`. -/
theorem twistedConvolution_assoc (σ : NormalizedGroupoidTwoCocycle R)
    (a b c : TwistedRelationKernel R) :
    twistedConvolution σ (twistedConvolution σ a b) c =
      twistedConvolution σ a (twistedConvolution σ b c) := by
  ext p
  rcases p with ⟨⟨x, w⟩, hxw⟩
  simp only [twistedConvolution_apply]
  let S_y : Finset R.X := (a.finite_left_fiber x).toFinset
  let S_z : Finset R.X := (c.finite_right_fiber w).toFinset
  have hL :
      (∑' z : R.X, convTerm σ (twistedConvolution σ a b) c x w z) =
        ∑ z ∈ S_z, ∑ y ∈ S_y,
          (if hxy : R.rel x y then if hyz : R.rel y z then if hzw : R.rel z w then
            a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
            (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
            (σ.toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ : ℂ)
          else 0 else 0 else 0) := by
    rw [tsum_eq_sum (s := S_z)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hxz : R.rel x z
      · by_cases hzw : R.rel z w
        · simp only [convTerm, hxz, hzw, ↓reduceDIte, twistedConvolution_apply]
          rw [tsum_eq_sum (s := S_y)]
          · rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            have ht := convTerm_mul_right_term σ a b c x w y z
            simp only [hzw, hxz, ↓reduceDIte] at ht
            calc
              convTerm σ a b x z y * c.toFun ⟨(z, w), hzw⟩ * (σ.toFun ⟨(x, z, w), hxz, hzw⟩ : ℂ)
                = convTerm σ a b x z y * (c.toFun ⟨(z, w), hzw⟩ * (σ.toFun ⟨(x, z, w), hxz, hzw⟩ : ℂ)) := by
                  ring
              _ = _ := ht
          · intro y hy
            by_contra hne
            exact hy ((Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_left σ a b x z hne))
        · simp only [convTerm, hxz, hzw, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hxy : R.rel x y <;> by_cases hyz : R.rel y z <;> simp [hxy, hyz]
      · simp only [convTerm, hxz, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hxy : R.rel x y
        · by_cases hyz : R.rel y z
          · exact absurd (R.equiv.trans hxy hyz) hxz
          · simp [hyz]
        · simp [hxy]
    · intro z hz
      by_contra hne
      exact hz ((Set.Finite.mem_toFinset _).mpr
        (convTerm_support_subset_right σ (twistedConvolution σ a b) c x w hne))
  have hR :
      (∑' y : R.X, convTerm σ a (twistedConvolution σ b c) x w y) =
        ∑ y ∈ S_y, ∑ z ∈ S_z,
          (if hxy : R.rel x y then if hyz : R.rel y z then if hzw : R.rel z w then
            a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
            (σ.toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ : ℂ) *
            (σ.toFun ⟨(y, z, w), hyz, hzw⟩ : ℂ)
          else 0 else 0 else 0) := by
    rw [tsum_eq_sum (s := S_y)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : R.rel x y
      · by_cases hyw : R.rel y w
        · simp only [convTerm, hxy, hyw, ↓reduceDIte, twistedConvolution_apply]
          rw [tsum_eq_sum (s := S_z)]
          · rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => ?_
            have ht := convTerm_mul_left_term σ a b c x w y z
            simp only [hxy, hyw, ↓reduceDIte] at ht
            calc
              a.toFun ⟨(x, y), hxy⟩ * convTerm σ b c y w z *
                  (σ.toFun ⟨(x, y, w), hxy, hyw⟩ : ℂ)
                = a.toFun ⟨(x, y), hxy⟩ * (σ.toFun ⟨(x, y, w), hxy, hyw⟩ : ℂ) *
                    convTerm σ b c y w z := by ring
              _ = _ := ht
          · intro z hz
            by_contra hne
            exact hz ((Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_right σ b c y w hne))
        · simp only [convTerm, hxy, hyw, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hyz : R.rel y z
          · by_cases hzw : R.rel z w
            · exact absurd (R.equiv.trans hyz hzw) hyw
            · simp [hyz, hzw]
          · simp [hyz]
      · simp only [convTerm, hxy, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun z _ => rfl
    · intro y hy
      by_contra hne
      exact hy ((Set.Finite.mem_toFinset _).mpr
        (convTerm_support_subset_left σ a (twistedConvolution σ b c) x w hne))
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hxy : R.rel x y
  · by_cases hyz : R.rel y z
    · by_cases hzw : R.rel z w
      · simp only [hxy, hyz, hzw, ↓reduceDIte]
        have hc := congrArg (fun u : Circle => (u : ℂ)) (σ.cocycle_identity x y z w hxy hyz hzw)
        simp only [Circle.coe_mul] at hc
        calc
          a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
              (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
              (σ.toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ : ℂ)
            = a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
                ((σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
                  (σ.toFun ⟨(x, z, w), R.equiv.trans hxy hyz, hzw⟩ : ℂ)) := by ring
          _ = a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
                ((σ.toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ : ℂ) *
                  (σ.toFun ⟨(y, z, w), hyz, hzw⟩ : ℂ)) := by rw [hc]
          _ = a.toFun ⟨(x, y), hxy⟩ * b.toFun ⟨(y, z), hyz⟩ * c.toFun ⟨(z, w), hzw⟩ *
                (σ.toFun ⟨(x, y, w), hxy, R.equiv.trans hyz hzw⟩ : ℂ) *
                (σ.toFun ⟨(y, z, w), hyz, hzw⟩ : ℂ) := by ring
      · simp [hzw]
    · simp [hyz]
  · simp [hxy]

theorem twistedInvolution_involutive (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    twistedInvolution σ (twistedInvolution σ a) = a := by
  ext p
  rcases p with ⟨⟨x, y⟩, hxy⟩
  simp only [twistedInvolution_apply]
  have hsym := σ.back_forth_eq_symm hxy
  simp only [map_mul, starRingEnd_self_apply]
  have hconj :
      conj (σ.toFun ⟨(x, y, x), hxy, R.equiv.symm hxy⟩ : ℂ) *
        (σ.toFun ⟨(y, x, y), R.equiv.symm hxy, hxy⟩ : ℂ) = 1 := by
    rw [hsym, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [← mul_assoc, hconj, one_mul]

theorem twistedInvolution_add (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) :
    twistedInvolution σ (a + b) = twistedInvolution σ a + twistedInvolution σ b := by
  ext p
  simp [twistedInvolution_apply, mul_add]

theorem twistedInvolution_smul (σ : NormalizedGroupoidTwoCocycle R)
    (c : ℂ) (a : TwistedRelationKernel R) :
    twistedInvolution σ (c • a) = star c • twistedInvolution σ a := by
  ext p
  rw [twistedInvolution_apply, smul_toFun, smul_toFun, twistedInvolution_apply]
  simp only [map_mul, RCLike.star_def]
  ring

/-- Anti-multiplicativity `(a *σ b)* = b* *σ a*` proved from pure 2-cocycle
identities without requiring skew-symmetry. -/
theorem twistedInvolution_mul (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) :
    twistedInvolution σ (twistedConvolution σ a b) =
      twistedConvolution σ (twistedInvolution σ b) (twistedInvolution σ a) := by
  ext p
  rcases p with ⟨⟨x, z⟩, hxz⟩
  rw [twistedInvolution_apply, twistedConvolution_apply, twistedConvolution_apply]
  let S : Finset R.X := (b.finite_right_fiber x).toFinset ∪ (a.finite_left_fiber z).toFinset
  have hL :
      conj ((σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
        ∑' y : R.X, convTerm σ a b z x y) =
      ∑ y ∈ S, if hyx : R.rel y x then if hzy : R.rel z y then
        conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
        conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
        conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩)
      else 0 else 0 := by
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hzy : R.rel z y
      · by_cases hyx : R.rel y x
        · simp only [convTerm, hzy, hyx, ↓reduceDIte, map_mul]
          ring
        · simp [convTerm, hzy, hyx]
      · simp [convTerm, hzy]
    · intro y hy
      by_contra hne
      have hmem : y ∈ (b.finite_right_fiber x).toFinset :=
        (Set.Finite.mem_toFinset _).mpr (convTerm_support_subset_right σ a b z x hne)
      exact hy (Finset.mem_union_left _ hmem)
  have hR :
      (∑' y : R.X, convTerm σ (twistedInvolution σ b) (twistedInvolution σ a) x z y) =
      ∑ y ∈ S, if hyx : R.rel y x then if hzy : R.rel z y then
        (σ.toFun ⟨(x, y, z), R.equiv.symm hyx, R.equiv.symm hzy⟩ : ℂ) *
        conj (σ.toFun ⟨(x, y, x), R.equiv.symm hyx, hyx⟩ : ℂ) *
        conj (σ.toFun ⟨(y, z, y), R.equiv.symm hzy, hzy⟩ : ℂ) *
        conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩)
      else 0 else 0 := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyx : R.rel y x
      · by_cases hzy : R.rel z y
        · have hxy : R.rel x y := R.equiv.symm hyx
          have hyz : R.rel y z := R.equiv.symm hzy
          simp only [convTerm, twistedInvolution_apply, hxy, hyz, hyx, hzy, ↓reduceDIte, map_mul]
          ring
        · have hyz_n : ¬ R.rel y z := fun h => hzy (R.equiv.symm h)
          by_cases hxy : R.rel x y
          · simp [convTerm, hxy, hyz_n, hyx, hzy]
          · simp [convTerm, hxy, hzy]
      · have hxy_n : ¬ R.rel x y := fun h => hyx (R.equiv.symm h)
        simp [convTerm, hxy_n, hyx]
    · intro y hy
      by_contra hne
      have hsub :=
        convTerm_support_subset_left σ (twistedInvolution σ b) (twistedInvolution σ a) x z hne
      rcases hsub with ⟨hxy, hbne⟩
      have hmem : y ∈ (b.finite_right_fiber x).toFinset := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨R.equiv.symm hxy, fun hb => hbne ?_⟩
        simp [twistedInvolution_apply, hb]
      exact hy (Finset.mem_union_left _ hmem)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyx : R.rel y x
  · by_cases hzy : R.rel z y
    · simp only [hyx, hzy, ↓reduceDIte]
      have hxy : R.rel x y := R.equiv.symm hyx
      have hyz : R.rel y z := R.equiv.symm hzy
      have hc := congrArg (fun u : Circle => (u : ℂ)) (σ.mul_star_cocycle hxy hyz)
      simp only [Circle.coe_mul] at hc
      have hc_inv :
          conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
            conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) =
          (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
            conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
            conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) := by
        have h1 :
            (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
              (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
              (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) =
            (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
              (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) := hc
        have hu1 :
            conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
              (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        have hu2 :
            conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
              (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        have hu3 :
            conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
              (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        have hu4 :
            conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) *
              (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        calc
          conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
              conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ)
            = (conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
                conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ)) *
                ((σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) * conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ)) *
                ((σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) * conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ)) := by
              rw [mul_comm (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ), hu3,
                mul_comm (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ), hu4, mul_one, mul_one]
          _ = conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
                conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
                ((σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) * (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ)) *
                (conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
                  conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ)) := by ring
          _ = conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
                conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
                ((σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
                  (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
                  (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ)) *
                (conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
                  conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ)) := by rw [h1]
          _ = (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
                (conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
                  (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ)) *
                (conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
                  (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ)) *
                conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
                conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) := by ring
          _ = (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
                conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
                conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) := by
              rw [hu1, hu2]; ring
      calc
        conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
            conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ) *
            conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩)
          = (conj (σ.toFun ⟨(x, z, x), hxz, R.equiv.symm hxz⟩ : ℂ) *
              conj (σ.toFun ⟨(z, y, x), hzy, hyx⟩ : ℂ)) *
              conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩) := by ring
        _ = ((σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
              conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
              conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ)) *
              conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩) := by rw [hc_inv]
        _ = (σ.toFun ⟨(x, y, z), hxy, hyz⟩ : ℂ) *
              conj (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) *
              conj (σ.toFun ⟨(y, z, y), hyz, hzy⟩ : ℂ) *
              conj (b.toFun ⟨(y, x), hyx⟩) * conj (a.toFun ⟨(z, y), hzy⟩) := by ring
    · simp [hyx, hzy]
  · simp [hyx]

end ConvolutionAndInvolution

end
end TwistedRelationKernel

/-- Bundled `ℂ`-`*`-algebra carrier `TwistedConvolutionAlgebra R σ` equipping
`TwistedRelationKernel R` with multiplication `*σ` and involution `a*` for a
fixed 2-cocycle `σ`. -/
def TwistedConvolutionAlgebra (R : CountableMeasuredEquivRelation.{u})
    (_σ : NormalizedGroupoidTwoCocycle R) : Type u :=
  { _kernel : TwistedRelationKernel R // True }

namespace TwistedConvolutionAlgebra

variable {R : CountableMeasuredEquivRelation.{u}} {σ : NormalizedGroupoidTwoCocycle R}

def mk (kernel : TwistedRelationKernel R) : TwistedConvolutionAlgebra R σ :=
  ⟨kernel, trivial⟩

def kernel (a : TwistedConvolutionAlgebra R σ) : TwistedRelationKernel R :=
  a.1

@[ext]
theorem ext {a b : TwistedConvolutionAlgebra R σ} (h : a.kernel = b.kernel) : a = b :=
  Subtype.ext h

instance : Zero (TwistedConvolutionAlgebra R σ) := ⟨mk 0⟩
instance : One (TwistedConvolutionAlgebra R σ) := ⟨mk 1⟩
instance : Add (TwistedConvolutionAlgebra R σ) := ⟨fun a b => mk (a.kernel + b.kernel)⟩
instance : Neg (TwistedConvolutionAlgebra R σ) := ⟨fun a => mk (-a.kernel)⟩
instance : Sub (TwistedConvolutionAlgebra R σ) := ⟨fun a b => mk (a.kernel - b.kernel)⟩
instance : SMul ℂ (TwistedConvolutionAlgebra R σ) := ⟨fun c a => mk (c • a.kernel)⟩
instance : Mul (TwistedConvolutionAlgebra R σ) :=
  ⟨fun a b => mk (TwistedRelationKernel.twistedConvolution σ a.kernel b.kernel)⟩
instance : Star (TwistedConvolutionAlgebra R σ) :=
  ⟨fun a => mk (TwistedRelationKernel.twistedInvolution σ a.kernel)⟩

instance : AddCommGroup (TwistedConvolutionAlgebra R σ) where
  add_assoc a b c := by ext p; exact add_assoc _ _ _
  zero_add a := by ext p; exact zero_add _
  add_zero a := by ext p; exact add_zero _
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg_add_cancel a := by ext p; exact neg_add_cancel _
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_comm a b := by ext p; exact add_comm _ _
  sub_eq_add_neg a b := by ext p; exact sub_eq_add_neg _ _

instance : Ring (TwistedConvolutionAlgebra R σ) where
  mul_assoc a b c := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_assoc σ a.kernel b.kernel c.kernel
  one_mul a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.one_twistedConvolution σ a.kernel
  mul_one a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_one σ a.kernel
  left_distrib a b c := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_add_right σ a.kernel b.kernel c.kernel
  right_distrib a b c := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_add_left σ a.kernel b.kernel c.kernel
  zero_mul a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_zero_left σ a.kernel
  mul_zero a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedConvolution_zero_right σ a.kernel

instance : StarRing (TwistedConvolutionAlgebra R σ) where
  star_involutive a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedInvolution_involutive σ a.kernel
  star_mul a b := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedInvolution_mul σ a.kernel b.kernel
  star_add a b := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedInvolution_add σ a.kernel b.kernel

instance : Algebra ℂ (TwistedConvolutionAlgebra R σ) where
  algebraMap :=
    { toFun := fun c => mk (c • (1 : TwistedRelationKernel R))
      map_one' := by
        apply TwistedConvolutionAlgebra.ext
        exact one_smul ℂ (1 : TwistedRelationKernel R)
      map_mul' := fun c d => by
        apply TwistedConvolutionAlgebra.ext
        calc
          ((c * d) • (1 : TwistedRelationKernel R)) =
              c • (d • (1 : TwistedRelationKernel R)) := by rw [mul_smul]
          _ = TwistedRelationKernel.twistedConvolution σ
                (c • (1 : TwistedRelationKernel R)) (d • (1 : TwistedRelationKernel R)) := by
            rw [TwistedRelationKernel.twistedConvolution_smul_left,
              TwistedRelationKernel.twistedConvolution_smul_right,
              TwistedRelationKernel.one_twistedConvolution, smul_smul, mul_comm]
      map_zero' := by
        apply TwistedConvolutionAlgebra.ext
        exact zero_smul ℂ (1 : TwistedRelationKernel R)
      map_add' := fun c d => by
        apply TwistedConvolutionAlgebra.ext
        exact add_smul c d (1 : TwistedRelationKernel R) }
  commutes' c a := by
    apply TwistedConvolutionAlgebra.ext
    change TwistedRelationKernel.twistedConvolution σ
        (c • (1 : TwistedRelationKernel R)) a.kernel =
      TwistedRelationKernel.twistedConvolution σ
        a.kernel (c • (1 : TwistedRelationKernel R))
    rw [TwistedRelationKernel.twistedConvolution_smul_left,
      TwistedRelationKernel.twistedConvolution_smul_right,
      TwistedRelationKernel.one_twistedConvolution,
      TwistedRelationKernel.twistedConvolution_one]
  smul_def' c a := by
    apply TwistedConvolutionAlgebra.ext
    change c • a.kernel =
      TwistedRelationKernel.twistedConvolution σ (c • (1 : TwistedRelationKernel R)) a.kernel
    rw [TwistedRelationKernel.twistedConvolution_smul_left,
      TwistedRelationKernel.one_twistedConvolution]

instance : StarModule ℂ (TwistedConvolutionAlgebra R σ) where
  star_smul c a := by
    apply TwistedConvolutionAlgebra.ext
    exact TwistedRelationKernel.twistedInvolution_smul σ c a.kernel

/-- Constructive T17 inhabitant for `TwistedConvolutionAlgebra`. -/
def unitElement (R : CountableMeasuredEquivRelation.{u}) (σ : NormalizedGroupoidTwoCocycle R) :
    TwistedConvolutionAlgebra R σ := 1

/-- Conditional expectation on `TwistedConvolutionAlgebra` restricting a kernel
to the diagonal `Δ_X`. -/
def condExpKernel : TwistedConvolutionAlgebra R σ →ₗ[ℂ] (R.X → ℂ) where
  toFun a x := a.kernel.toFun ⟨(x, x), R.equiv.refl x⟩
  map_add' a b := by funext x; rfl
  map_smul' c a := by funext x; rfl

theorem condExpKernel_star (a : TwistedConvolutionAlgebra R σ) (x : R.X) :
    condExpKernel (star a) x = conj (condExpKernel a x) := by
  simp only [condExpKernel, LinearMap.coe_mk, AddHom.coe_mk]
  change (TwistedRelationKernel.twistedInvolution σ a.kernel).toFun ⟨(x, x), R.equiv.refl x⟩ = _
  rw [TwistedRelationKernel.twistedInvolution_apply, σ.diag_diag]
  simp

open Classical in
theorem condExpKernel_mul_star_self (a : TwistedConvolutionAlgebra R σ) (x : R.X) :
    condExpKernel (a * star a) x =
      ∑' y : R.X, if h : R.rel x y then
        (Complex.normSq (a.kernel.toFun ⟨(x, y), h⟩) : ℂ) else 0 := by
  simp only [condExpKernel, LinearMap.coe_mk, AddHom.coe_mk]
  change (TwistedRelationKernel.twistedConvolution σ a.kernel
    (TwistedRelationKernel.twistedInvolution σ a.kernel)).toFun ⟨(x, x), R.equiv.refl x⟩ = _
  rw [TwistedRelationKernel.twistedConvolution_apply]
  refine tsum_congr fun y => ?_
  by_cases hxy : R.rel x y
  · have hyx : R.rel y x := R.equiv.symm hxy
    simp only [TwistedRelationKernel.convTerm, hxy, hyx, ↓reduceDIte,
      TwistedRelationKernel.twistedInvolution_apply, map_mul]
    have hconj :
        conj (σ.toFun ⟨(y, x, y), hyx, hxy⟩ : ℂ) *
          (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ) = 1 := by
      rw [← σ.back_forth_eq_symm hxy, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
        inv_mul_cancel, Circle.coe_one]
    calc
      a.kernel.toFun ⟨(x, y), hxy⟩ *
          (conj (σ.toFun ⟨(y, x, y), hyx, R.equiv.symm hyx⟩ : ℂ) *
            conj (a.kernel.toFun ⟨(x, y), R.equiv.symm hyx⟩)) *
          (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ)
        = (conj (σ.toFun ⟨(y, x, y), hyx, hxy⟩ : ℂ) *
            (σ.toFun ⟨(x, y, x), hxy, hyx⟩ : ℂ)) *
            (a.kernel.toFun ⟨(x, y), hxy⟩ * conj (a.kernel.toFun ⟨(x, y), hxy⟩)) := by ring
      _ = 1 * (Complex.normSq (a.kernel.toFun ⟨(x, y), hxy⟩) : ℂ) := by
          rw [hconj, Complex.mul_conj]
      _ = (Complex.normSq (a.kernel.toFun ⟨(x, y), hxy⟩) : ℂ) := one_mul _
  · simp [TwistedRelationKernel.convTerm, hxy]

end TwistedConvolutionAlgebra

/-! =========================================================================
    5. Left & Right Regular Representations on `L^2(R, ν_r)` & `W*(R, σ)`
    ========================================================================= -/

/-- Canonical Hilbert space `L^2(R, ν_r)` of Feldman–Moore II. -/
@[reducible] def L2R (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  MeasureTheory.Lp ℂ 2 R.νR

/-- Constructive T17 inhabitant of `L2R R`. -/
def l2rZero (R : CountableMeasuredEquivRelation.{u}) : L2R R := 0

/-- Double commutant von Neumann algebra generated by an operator set `S ⊆ B(H)`
via `StarSubalgebra.centralizer`. -/
def doubleCommutantVNA (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra :=
    StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) =
      ((StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.centralizer_centralizer_centralizer]

theorem subset_doubleCommutantVNA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (H →L[ℂ] H)) :
    S ⊆ (doubleCommutantVNA H S : Set (H →L[ℂ] H)) := by
  intro T hT
  have hmem : T ∈ Set.centralizer (Set.centralizer (S ∪ star S)) :=
    Set.subset_centralizer_centralizer (Set.mem_union_left _ hT)
  change T ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer]
  exact hmem

theorem mem_doubleCommutantVNA_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Set (H →L[ℂ] H)} {T : H →L[ℂ] H} (hT : T ∈ S) :
    T ∈ doubleCommutantVNA H S :=
  subset_doubleCommutantVNA S hT

section GeneralRepresentation

/-- Measurable equivalence `(x, z) ↦ (γ x, z)` on `RelPair R.rel` induced by an
`R`-preserving Borel automorphism `γ : R.X ≃ᵐ R.X`. -/
def relShiftMeasurableEquiv (R : CountableMeasuredEquivRelation.{u})
    (γ : R.X ≃ᵐ R.X) (hrel : ∀ x : R.X, R.rel x (γ x)) :
    RelPair R.rel ≃ᵐ RelPair R.rel where
  toFun p := ⟨(γ p.1.1, p.1.2), R.equiv.trans (R.equiv.symm (hrel p.1.1)) p.2⟩
  invFun p := ⟨(γ.symm p.1.1, p.1.2), by
    have h1 : R.rel (γ.symm p.1.1) p.1.1 := by
      simpa using hrel (γ.symm p.1.1)
    exact R.equiv.trans h1 p.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, z⟩, hxz⟩
    apply Subtype.ext
    simp
  right_inv p := by
    rcases p with ⟨⟨x, z⟩, hxz⟩
    apply Subtype.ext
    simp
  measurable_toFun :=
    ((γ.measurable.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe)).subtype_mk
  measurable_invFun :=
    ((γ.symm.measurable.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe)).subtype_mk

/-- Every `R`-preserving automorphism acts measure-preservingly on `(RelPair R.rel, ν_r)`
because it bijects each right-fiber `{x | R.rel x y}` onto itself — explaining why
`L_a` on `L^2(R, ν_r)` requires no `D^{-1/2}` factor. -/
theorem relShift_measurePreserving (R : CountableMeasuredEquivRelation.{u})
    (γ : R.X ≃ᵐ R.X) (hrel : ∀ x : R.X, R.rel x (γ x)) :
    MeasurePreserving (relShiftMeasurableEquiv R γ hrel) R.νR R.νR := by
  let e := relShiftMeasurableEquiv R γ hrel
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs]
  rw [R.νR_apply _ (e.measurable hs), R.νR_apply _ hs]
  refine lintegral_congr fun y => ?_
  let φ : {x : R.X // R.rel x y} ≃ {x : R.X // R.rel x y} :=
    { toFun := fun x => ⟨γ x.1, R.equiv.trans (R.equiv.symm (hrel x.1)) x.2⟩
      invFun := fun x => ⟨γ.symm x.1, by
        have h1 : R.rel (γ.symm x.1) x.1 := by simpa using hrel (γ.symm x.1)
        exact R.equiv.trans h1 x.2⟩
      left_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; simp
      right_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; simp }
  conv_rhs => rw [← Equiv.tsum_eq φ]
  refine tsum_congr fun x => ?_
  dsimp only [φ]
  by_cases hmem : (⟨(γ x.1, y), R.equiv.trans (R.equiv.symm (hrel x.1)) x.2⟩ : RelPair R.rel) ∈ s
  · have hm : ⟨(x.1, y), x.2⟩ ∈ e ⁻¹' s := hmem
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show (⟨((φ x).1, y), (φ x).2⟩ : RelPair R.rel) ∈ s from hmem),
      Pi.one_apply, Pi.one_apply]
  · have hm : ⟨(x.1, y), x.2⟩ ∉ e ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show (⟨((φ x).1, y), (φ x).2⟩ : RelPair R.rel) ∉ s from hmem)]

/-- First-coordinate projection `RelPair R.rel → R.X` is quasi-measure-preserving
from `R.νR` to `R.μ` by `R.νL_apply` and `R.quasiInvariant_RL`. -/
theorem fstQuasiMeasurePreserving (R : CountableMeasuredEquivRelation.{u}) :
    QuasiMeasurePreserving (fun p : RelPair R.rel => p.1.1) R.νR R.μ where
  aemeasurable := (measurable_fst.comp measurable_subtype_coe).aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
    rw [Measure.map_apply _ hs]
    · refine R.quasiInvariant_RL ?_
      rw [R.νL_apply ((fun p : RelPair R.rel => p.1.1) ⁻¹' s)
        (hs.preimage (measurable_fst.comp measurable_subtype_coe))]
      have hzero : (fun x : R.X => ∑' y : {y : R.X // R.rel x y},
          ((fun p : RelPair R.rel => p.1.1) ⁻¹' s).indicator (1 : RelPair R.rel → ℝ≥0∞)
            ⟨(x, y.1), y.2⟩) =ᵐ[R.μ] 0 := by
        have hae : ∀ᵐ x ∂ R.μ, x ∉ s := (ae_iff.mpr (by simpa using hμs))
        filter_upwards [hae] with x hx
        have h1 : ∀ y : {y : R.X // R.rel x y},
            ((fun p : RelPair R.rel => p.1.1) ⁻¹' s).indicator (1 : RelPair R.rel → ℝ≥0∞)
              ⟨(x, y.1), y.2⟩ = 0 := by
          intro y
          exact Set.indicator_of_notMem (by simpa using hx) _
        simp [h1]
      simp [lintegral_congr_ae hzero]
    · exact measurable_fst.comp measurable_subtype_coe

/-- Pullback of `f ∈ L^∞(R.X, R.μ)` along `(x, y) ↦ x` into `L^∞(RelPair R.rel, R.νR)`. -/
def pullbackFstLinfty (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc
      (RelPair R.rel) R.νR :=
  let g : RelPair R.rel →ₘ[R.νR] ℂ :=
    (f : R.X →ₘ[R.μ] ℂ).compQuasiMeasurePreserving
      (fun p : RelPair R.rel => p.1.1) (fstQuasiMeasurePreserving R)
  ⟨g, by
    change eLpNorm g ∞ R.νR < ∞
    rw [eLpNorm_exponent_top g.aestronglyMeasurable]
    have hf_ae : ∀ᵐ x ∂ R.μ, ‖(f : R.X → ℂ) x‖ₑ ≤ eLpNorm (f : R.X → ℂ) ∞ R.μ :=
      (enorm_ae_le_eLpNormEssSup (f : R.X → ℂ) R.μ).mono fun _ hx =>
        hx.trans eLpNormEssSup_le_eLpNorm_top
    have hcomp_ae := (fstQuasiMeasurePreserving R).tendsto_ae.eventually hf_ae
    refine (eLpNormEssSup_le_of_ae_enorm_bound ?_).trans_lt (Lp.eLpNorm_lt_top f)
    filter_upwards [AEEqFun.coeFn_compQuasiMeasurePreserving (f : R.X →ₘ[R.μ] ℂ)
      (fstQuasiMeasurePreserving R), hcomp_ae] with p hp1 hp2
    change ‖g p‖ₑ ≤ eLpNorm (f : R.X → ℂ) ∞ R.μ
    rw [hp1]
    exact hp2⟩

theorem pullbackFstLinfty_coeFn (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    (pullbackFstLinfty R f : RelPair R.rel → ℂ) =ᵐ[R.νR] fun p => f p.1.1 :=
  AEEqFun.coeFn_compQuasiMeasurePreserving (f : R.X →ₘ[R.μ] ℂ) (fstQuasiMeasurePreserving R)

theorem pullbackFstLinfty_add (R : CountableMeasuredEquivRelation.{u})
    (f g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    pullbackFstLinfty R (f + g) = pullbackFstLinfty R f + pullbackFstLinfty R g := by
  apply Lp.ext
  have hadd := (fstQuasiMeasurePreserving R).tendsto_ae.eventually (Lp.coeFn_add f g)
  filter_upwards [pullbackFstLinfty_coeFn R (f + g), pullbackFstLinfty_coeFn R f,
    pullbackFstLinfty_coeFn R g, hadd,
    Lp.coeFn_add (pullbackFstLinfty R f) (pullbackFstLinfty R g)] with p h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]

theorem pullbackFstLinfty_smul (R : CountableMeasuredEquivRelation.{u}) (c : ℂ)
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    pullbackFstLinfty R (c • f) = c • pullbackFstLinfty R f := by
  apply Lp.ext
  have hsm := (fstQuasiMeasurePreserving R).tendsto_ae.eventually (Lp.coeFn_smul c f)
  filter_upwards [pullbackFstLinfty_coeFn R (c • f), pullbackFstLinfty_coeFn R f,
    hsm, Lp.coeFn_smul c (pullbackFstLinfty R f)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]

theorem pullbackFstLinfty_star (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    pullbackFstLinfty R (star f) = star (pullbackFstLinfty R f) := by
  apply Lp.ext
  have hst := (fstQuasiMeasurePreserving R).tendsto_ae.eventually (Lp.coeFn_star f)
  filter_upwards [pullbackFstLinfty_coeFn R (star f), pullbackFstLinfty_coeFn R f,
    hst, Lp.coeFn_star (pullbackFstLinfty R f)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.star_apply, h2, h3, Pi.star_apply]

/-- Diagonal multiplication operator `M_f` on `L^2(R, ν_r)` for `f ∈ L^∞(X, μ)`. -/
def diagMulOp (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    L2R R →L[ℂ] L2R R :=
  InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp (pullbackFstLinfty R f)

theorem diagMulOp_apply (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
    (ξ : L2R R) :
    diagMulOp R f ξ = pullbackFstLinfty R f • ξ := rfl

theorem diagMulOp_apply_ae (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
    (ξ : L2R R) :
    (diagMulOp R f ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] fun p => f p.1.1 * ξ p := by
  filter_upwards [InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp_apply_ae
    (pullbackFstLinfty R f) ξ, pullbackFstLinfty_coeFn R f] with p hp1 hp2
  change ((InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp
    (pullbackFstLinfty R f)) ξ) p = f p.1.1 * ξ p
  rw [hp1, hp2]

theorem diagMulOp_add (R : CountableMeasuredEquivRelation.{u})
    (f g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagMulOp R (f + g) = diagMulOp R f + diagMulOp R g := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [diagMulOp_apply, add_apply, pullbackFstLinfty_add, Lp.smul_add]

theorem diagMulOp_smul (R : CountableMeasuredEquivRelation.{u}) (c : ℂ)
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagMulOp R (c • f) = c • diagMulOp R f := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [diagMulOp_apply, smul_apply, pullbackFstLinfty_smul, Lp.smul_assoc]

theorem diagMulOp_star (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    star (diagMulOp R f) = diagMulOp R (star f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [L2.inner_def]
  refine integral_congr_ae ?_
  have hst := (fstQuasiMeasurePreserving R).tendsto_ae.eventually (Lp.coeFn_star f)
  filter_upwards [diagMulOp_apply_ae R (star f) η, diagMulOp_apply_ae R f ξ,
    hst] with p h1 h2 h3
  rw [h1, h2, h3, Pi.star_apply]
  simp only [RCLike.inner_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]
  ring

theorem diagMulOp_comm (R : CountableMeasuredEquivRelation.{u})
    (f g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagMulOp R f * diagMulOp R g = diagMulOp R g * diagMulOp R f := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [diagMulOp_apply_ae R f (diagMulOp R g ξ),
    diagMulOp_apply_ae R g (diagMulOp R f ξ),
    diagMulOp_apply_ae R g ξ, diagMulOp_apply_ae R f ξ] with p hfg hgf hg hf
  change (diagMulOp R f (diagMulOp R g ξ)) p = (diagMulOp R g (diagMulOp R f ξ)) p
  rw [hfg, hgf, hg, hf]
  ring

/-- Faithfulness of the diagonal embedding `diagMulOp : L^∞(X, μ) → B(L^2(R, ν_r))`
for an arbitrary `CountableMeasuredEquivRelation` (using `R.νL ≪ R.νR` and `SigmaFinite`). -/
theorem diagMulOp_injective (R : CountableMeasuredEquivRelation.{u}) :
    Function.Injective (diagMulOp R) := by
  intro f g hfg
  have hdiff : diagMulOp R (f - g) = 0 := by
    have hneg : diagMulOp R (-g) = -diagMulOp R g := by
      calc
        diagMulOp R (-g) = diagMulOp R ((-1 : ℂ) • g) := by rw [neg_one_smul]
        _ = (-1 : ℂ) • diagMulOp R g := diagMulOp_smul R (-1) g
        _ = -diagMulOp R g := neg_one_smul ℂ (diagMulOp R g)
    rw [sub_eq_add_neg, diagMulOp_add, hneg, hfg, add_neg_cancel]
  by_contra hne
  have hnz : f - g ≠ 0 := sub_ne_zero.mpr hne
  let r : R.X → ℂ := (Lp.aestronglyMeasurable (f - g)).mk (↑↑(f - g))
  have hr_ae : ((f - g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) =ᵐ[R.μ] r :=
    (Lp.aestronglyMeasurable (f - g)).ae_eq_mk
  have hr_meas : Measurable r :=
    (Lp.aestronglyMeasurable (f - g)).stronglyMeasurable_mk.measurable
  let s : Set R.X := Function.support r
  have hs_meas : MeasurableSet s := hr_meas (measurableSet_singleton 0).compl
  have hs_pos : 0 < R.μ s := by
    by_contra hle
    have hzero : R.μ s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    apply hnz
    apply Lp.ext
    have hae_r0 : ∀ᵐ x ∂ R.μ, r x = 0 := by
      simp only [s, Function.support] at hzero
      exact ae_iff.mpr (by simpa using hzero)
    filter_upwards [hr_ae, hae_r0, Lp.coeFn_zero ℂ ∞ R.μ] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  let fst : RelPair R.rel → R.X := fun p => p.1.1
  have hfst_meas : Measurable fst := measurable_fst.comp measurable_subtype_coe
  have hνL_pos : 0 < R.νL (fst ⁻¹' s) := by
    rw [R.νL_apply _ (hs_meas.preimage hfst_meas)]
    have hle : R.μ s ≤ ∫⁻ x : R.X, ∑' y : {y : R.X // R.rel x y},
        (fst ⁻¹' s).indicator 1 ⟨(x, y.1), y.2⟩ ∂ R.μ := by
      rw [← setLIntegral_one, ← lintegral_indicator hs_meas]
      refine lintegral_mono fun x => ?_
      · by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          have hmem : (⟨(x, x), R.equiv.refl x⟩ : RelPair R.rel) ∈ fst ⁻¹' s := hx
          calc
            (1 : ℝ≥0∞) = (fst ⁻¹' s).indicator 1 ⟨(x, x), R.equiv.refl x⟩ :=
              (Set.indicator_of_mem hmem 1).symm
            _ ≤ ∑' y : {y : R.X // R.rel x y},
                (fst ⁻¹' s).indicator 1 ⟨(x, y.1), y.2⟩ :=
              ENNReal.le_tsum
                (f := fun y : {y : R.X // R.rel x y} =>
                  (fst ⁻¹' s).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x, y.1), y.2⟩)
                ⟨x, R.equiv.refl x⟩
        · simp [hx]
    exact lt_of_lt_of_le hs_pos hle
  have hνR_pos : 0 < R.νR (fst ⁻¹' s) := by
    by_contra hle
    have h0 : R.νR (fst ⁻¹' s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    exact hνL_pos.ne' (R.quasiInvariant_LR h0)
  have hunion : (⋃ n : ℕ, (fst ⁻¹' s) ∩ spanningSets R.νR n) = fst ⁻¹' s := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  have hex : ∃ n : ℕ, 0 < R.νR ((fst ⁻¹' s) ∩ spanningSets R.νR n) := by
    by_contra hall
    push Not at hall
    have h0 : R.νR (fst ⁻¹' s) = 0 := by
      rw [← hunion]
      exact measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hall n)
    exact hνR_pos.ne' h0
  obtain ⟨n, hn_pos⟩ := hex
  let t : Set (RelPair R.rel) := (fst ⁻¹' s) ∩ spanningSets R.νR n
  have ht_meas : MeasurableSet t :=
    (hs_meas.preimage hfst_meas).inter (measurableSet_spanningSets R.νR n)
  have ht_fin : R.νR t ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top R.νR n)).ne
  let ξ : L2R R := indicatorConstLp 2 ht_meas ht_fin (1 : ℂ)
  have hξ_zero : diagMulOp R (f - g) ξ = 0 := by rw [hdiff]; rfl
  have hhr_ae : ∀ᵐ p ∂ R.νR,
      ((f - g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) p.1.1 = r p.1.1 :=
    (fstQuasiMeasurePreserving R).tendsto_ae.eventually hr_ae
  have hae_zero : ∀ᵐ p ∂ R.νR, p ∈ t →
      ((f - g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) p.1.1 = 0 := by
    filter_upwards [diagMulOp_apply_ae R (f - g) ξ, Lp.coeFn_zero ℂ 2 R.νR,
      (indicatorConstLp_coeFn : (ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] t.indicator fun _ => (1 : ℂ))] with
      p hp1 hp2 hp3 hpt
    have hlhs : (diagMulOp R (f - g) ξ) p = 0 := by
      rw [hξ_zero] at *
      exact hp2
    rw [hp1, hp3, Set.indicator_of_mem hpt, mul_one] at hlhs
    exact hlhs
  have hae_not : ∀ᵐ p ∂ R.νR, p ∉ t := by
    filter_upwards [hae_zero, hhr_ae] with p hp hpr hpt
    have hr0 : r p.1.1 = 0 := by rw [← hpr]; exact hp hpt
    exact hpt.1 hr0
  exact hn_pos.ne' (by simpa [not_not] using ae_iff.mp hae_not)

/-- General graph-shift operator `L_{f, γ} ξ (x, z) = f(x) ξ(γ x, z)` on `L^2(R, ν_r)`
for an arbitrary `CountableMeasuredEquivRelation` (no Lusin–Novikov needed). -/
def leftShiftOp (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
    (γ : R.X ≃ᵐ R.X) (hrel : ∀ x : R.X, R.rel x (γ x)) : L2R R →L[ℂ] L2R R :=
  (diagMulOp R f).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (relShiftMeasurableEquiv R γ hrel)
      (relShift_measurePreserving R γ hrel)).toContinuousLinearMap

/-- General von Neumann algebra generated by all diagonal multipliers and
graph-shift operators on `L^2(R, ν_r)`. -/
def feldmanMooreVonNeumannAlgebraOfShifts (R : CountableMeasuredEquivRelation.{u}) :
    VonNeumannAlgebra (L2R R) :=
  doubleCommutantVNA (L2R R)
    {T : L2R R →L[ℂ] L2R R |
      ∃ (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
        (γ : R.X ≃ᵐ R.X) (hrel : ∀ x : R.X, R.rel x (γ x)),
        T = leftShiftOp R f γ hrel}

end GeneralRepresentation

section CountableDiscreteRepresentation

variable (R : CountableMeasuredEquivRelation.{u})
variable [Countable R.X] [MeasurableSingletonClass R.X]

private lemma countable_relPair (R : CountableMeasuredEquivRelation.{u}) [Countable R.X] :
    Countable (RelPair R.rel) :=
  Subtype.countable

omit [Countable R.X] in
private lemma nuR_singleton (p : RelPair R.rel) :
    R.νR {p} = R.μ {p.1.2} := by
  rw [R.νR_apply _ (measurableSet_singleton p)]
  have hcond : (fun y : R.X => ∑' x : {x : R.X // R.rel x y},
      ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x.1, y), x.2⟩) =
      ({p.1.2} : Set R.X).indicator 1 := by
    funext y
    by_cases hy : y = p.1.2
    · subst hy
      rw [Set.indicator_of_mem (Set.mem_singleton p.1.2), Pi.one_apply]
      have hx0 : ∀ x : {x : R.X // R.rel x p.1.2}, x ≠ ⟨p.1.1, p.2⟩ →
          ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞)
            ⟨(x.1, p.1.2), x.2⟩ = 0 := by
        intro x hx
        apply Set.indicator_of_notMem
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        apply hx
        apply Subtype.ext
        exact congrArg (fun q : RelPair R.rel => q.1.1) hmem
      rw [tsum_eq_single ⟨p.1.1, p.2⟩ hx0]
      simp
    · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hy)]
      have hzero : (fun x : {x : R.X // R.rel x y} =>
          ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x.1, y), x.2⟩) = 0 := by
        funext x
        apply Set.indicator_of_notMem
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        exact hy (congrArg (fun q : RelPair R.rel => q.1.2) hmem)
      rw [hzero]
      simp
  rw [hcond, lintegral_indicator_one (measurableSet_singleton p.1.2)]

omit [Countable R.X] in
private lemma nuL_singleton (p : RelPair R.rel) :
    R.νL {p} = R.μ {p.1.1} := by
  rw [R.νL_apply _ (measurableSet_singleton p)]
  have hcond : (fun x : R.X => ∑' y : {y : R.X // R.rel x y},
      ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x, y.1), y.2⟩) =
      ({p.1.1} : Set R.X).indicator 1 := by
    funext x
    by_cases hx : x = p.1.1
    · subst hx
      rw [Set.indicator_of_mem (Set.mem_singleton p.1.1), Pi.one_apply]
      have hy0 : ∀ y : {y : R.X // R.rel p.1.1 y}, y ≠ ⟨p.1.2, p.2⟩ →
          ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞)
            ⟨(p.1.1, y.1), y.2⟩ = 0 := by
        intro y hy
        apply Set.indicator_of_notMem
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        apply hy
        apply Subtype.ext
        exact congrArg (fun q : RelPair R.rel => q.1.2) hmem
      rw [tsum_eq_single ⟨p.1.2, p.2⟩ hy0]
      simp
    · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hx)]
      have hzero : (fun y : {y : R.X // R.rel x y} =>
          ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x, y.1), y.2⟩) = 0 := by
        funext y
        apply Set.indicator_of_notMem
        intro hmem
        simp only [Set.mem_singleton_iff] at hmem
        exact hx (congrArg (fun q : RelPair R.rel => q.1.1) hmem)
      rw [hzero]
      simp
  rw [hcond, lintegral_indicator_one (measurableSet_singleton p.1.1)]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma mu_singleton_lt_top (x : R.X) : R.μ {x} < ∞ := by
  have hx : x ∈ ⋃ n : ℕ, spanningSets R.μ n := by
    rw [iUnion_spanningSets]; exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact (measure_mono (Set.singleton_subset_iff.mpr hn)).trans_lt (measure_spanningSets_lt_top R.μ n)

omit [Countable R.X] in
private lemma nuR_singleton_lt_top (p : RelPair R.rel) : R.νR {p} < ∞ := by
  rw [nuR_singleton]
  exact mu_singleton_lt_top R p.1.2

/-- Orthonormal-up-to-weight basis vector `1_{(x, z)}` in `L^2(R, ν_r)`. -/
def basisVec (p : RelPair R.rel) : L2R R :=
  indicatorConstLp 2 (measurableSet_singleton p) (nuR_singleton_lt_top R p).ne (1 : ℂ)

omit [Countable R.X] in
theorem inner_basisVec (p : RelPair R.rel) (ξ : L2R R) :
    ⟪basisVec R p, ξ⟫_ℂ = (R.μ.real {p.1.2} : ℂ) * ξ p := by
  rw [basisVec, L2.inner_indicatorConstLp_one (measurableSet_singleton p)
    (nuR_singleton_lt_top R p).ne ξ]
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, nuR_singleton,
    measureReal_def]
  simp

/-- Pointwise inner product with `basisVec R p` separates elements of `L^2(R, ν_r)`
whenever `R.μ {x} > 0` for all `x`. -/
theorem eq_of_forall_inner_basisVec (hμ_pos : ∀ x : R.X, 0 < R.μ {x})
    {ξ η : L2R R} (h : ∀ p : RelPair R.rel, ⟪basisVec R p, ξ⟫_ℂ = ⟪basisVec R p, η⟫_ℂ) :
    ξ = η := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  apply Lp.ext
  rw [Filter.EventuallyEq, ae_iff]
  have hnull : {p : RelPair R.rel | ¬ ξ p = η p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    have hp := h p
    rw [inner_basisVec, inner_basisVec] at hp
    have hpos : (R.μ.real {p.1.2} : ℂ) ≠ 0 := by
      have hr : 0 < R.μ.real {p.1.2} :=
        ENNReal.toReal_pos (hμ_pos p.1.2).ne' (mu_singleton_lt_top R p.1.2).ne
      exact Complex.ofReal_ne_zero.mpr hr.ne'
    exact mul_left_cancel₀ hpos hp
  simp [hnull]

section LeftRegular

open Classical

/-- Raw pointwise formula for the Feldman–Moore II left regular action on `L^2(R, ν_r)`:
`(L_a ξ)(x, z) = ∑' y ~ x, a(x, y) ξ(y, z) σ(x, y, z)`, with NO `D(x, y)^{-1/2}` factor. -/
def leftActionFun (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) : ℂ :=
  ∑' y : R.X, if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
    a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
      (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
  else 0 else 0

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma leftActionFun_enorm_sq_le (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) :
    ‖leftActionFun R σ a ξ p‖ₑ ^ 2 ≤
      ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2) *
        ∑' y : R.X,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ₑ ^ 2 else 0
          else 0 else 0) := by
  let S : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
  have htsum : leftActionFun R σ a ξ p = ∑ y ∈ S,
      if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
          (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
      else 0 else 0 := by
    refine tsum_eq_sum fun y hy => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have ha0 : a.toFun ⟨(p.1.1, y), hxy⟩ = 0 := by
          by_contra ha
          exact hy ((Set.Finite.mem_toFinset _).mpr ⟨hxy, ha⟩)
        simp [hxy, hyz, ha0]
      · simp [hxy, hyz]
    · simp [hxy]
  have hreal :
      ‖leftActionFun R σ a ξ p‖ ^ 2 ≤
        (a.leftDegreeBound : ℝ) * a.supBound ^ 2 *
          ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ ^ 2 else 0
          else 0 else 0) := by
    rw [htsum]
    have hnorm :
        ‖∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
          else 0 else 0)‖ ≤
        a.supBound * ∑ y ∈ S,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ else 0
          else 0 else 0) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : R.rel p.1.1 y
      · by_cases hyz : R.rel y p.1.2
        · by_cases ha : a.toFun ⟨(p.1.1, y), hxy⟩ = 0
          · simp [hxy, hyz, ha]
          · simp only [hxy, hyz, ↓reduceDIte]
            split_ifs with hha
            · rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
              exact mul_le_mul_of_nonneg_right (a.norm_le_supBound ⟨(p.1.1, y), hxy⟩) (norm_nonneg _)
            · exact absurd ha hha
        · simp [hxy, hyz]
      · simp [hxy]
    have hsq1 :
        ‖∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
          else 0 else 0)‖ ^ 2 ≤
        a.supBound ^ 2 * (∑ y ∈ S,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ else 0
          else 0 else 0)) ^ 2 := by
      calc
        _ ≤ (a.supBound * ∑ y ∈ S, _) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = _ := mul_pow _ _ 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun y =>
      if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ else 0
      else 0 else 0)
    have hsq_term :
        (∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ else 0
          else 0 else 0) ^ 2) =
        ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ ^ 2 else 0
          else 0 else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hsq_term] at hcs
    calc
      _ ≤ a.supBound ^ 2 * ((S.card : ℝ) * ∑ y ∈ S, _) :=
        hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = (S.card : ℝ) * a.supBound ^ 2 * ∑ y ∈ S, _ := by ring
      _ ≤ (a.leftDegreeBound : ℝ) * a.supBound ^ 2 * ∑ y ∈ S, _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.left_card_le p.1.1)) (sq_nonneg _)
  have hen := ENNReal.ofReal_le_ofReal hreal
  have hlhs : ENNReal.ofReal (‖leftActionFun R σ a ξ p‖ ^ 2) = ‖leftActionFun R σ a ξ p‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlhs, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))] at hen
  refine hen.trans ?_
  gcongr
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => by split_ifs <;> positivity]
  calc
    (∑ y ∈ S, ENNReal.ofReal (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ ^ 2 else 0
      else 0 else 0))
      = ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ₑ ^ 2 else 0
        else 0 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        · simp
        · simp
        · simp
    _ ≤ ∑' y : R.X, _ := ENNReal.sum_le_tsum S

private lemma leftActionFun_memLp (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : L2R R) :
    MemLp (leftActionFun R σ a ξ) 2 R.νR ∧
      eLpNorm (leftActionFun R σ a ξ) 2 R.νR ≤
        ENNReal.ofReal (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) * a.supBound) *
          eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  have haes : AEStronglyMeasurable (leftActionFun R σ a ξ) R.νR :=
    (measurable_of_countable _).aestronglyMeasurable
  have h2_eq : ∀ g : RelPair R.rel → ℂ, AEStronglyMeasurable g R.νR →
      eLpNorm g 2 R.νR ^ 2 = ∫⁻ p : RelPair R.rel, ‖g p‖ₑ ^ 2 ∂ R.νR := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
    have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    congr 1 with p
    rw [← ENNReal.rpow_natCast]
    rfl
  have hsum_nuR : ∀ F : RelPair R.rel → ℝ≥0∞,
      ∫⁻ p : RelPair R.rel, F p ∂ R.νR = ∑' p : RelPair R.rel, R.νR {p} * F p := by
    intro F
    conv_lhs => rw [← Measure.sum_smul_dirac R.νR]
    rw [lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hbound_int :
      ∫⁻ p : RelPair R.rel, ‖leftActionFun R σ a ξ p‖ₑ ^ 2 ∂ R.νR ≤
        ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.rightDegreeBound * a.supBound ^ 2) *
          ∫⁻ q : RelPair R.rel, ‖ξ q‖ₑ ^ 2 ∂ R.νR := by
    rw [hsum_nuR, hsum_nuR]
    calc
      (∑' p : RelPair R.rel, R.νR {p} * ‖leftActionFun R σ a ξ p‖ₑ ^ 2)
        ≤ ∑' p : RelPair R.rel, R.νR {p} *
            (ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2) *
              ∑' y : R.X,
                (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
                  if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ₑ ^ 2 else 0
                else 0 else 0)) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          gcongr
          exact leftActionFun_enorm_sq_le R σ a ξ p
      _ = ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2) *
            ∑' p : RelPair R.rel, ∑' y : R.X,
              R.νR {p} *
                (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
                  if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ₑ ^ 2 else 0
                else 0 else 0) := by
          rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2))]
          refine tsum_congr fun p => ?_
          conv_lhs => rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          conv_rhs => rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [← mul_assoc, mul_comm (R.νR {p}), mul_assoc]
      _ = ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2) *
            ∑' t : RelTriple R.rel,
              R.μ {t.1.2.2} *
                (if a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ ≠ 0 then
                  ‖ξ ⟨(t.1.2.1, t.1.2.2), t.2.2⟩‖ₑ ^ 2 else 0) := by
          congr 1
          let eL : (p : RelPair R.rel) × {y : R.X // R.rel p.1.1 y} ≃ RelTriple R.rel :=
            { toFun := fun s => ⟨(s.1.1.1, s.2.1, s.1.1.2), s.2.2,
                R.equiv.trans (R.equiv.symm s.2.2) s.1.2⟩
              invFun := fun t => ⟨⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩,
                ⟨t.1.2.1, t.2.1⟩⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
          rw [← Equiv.tsum_eq eL, ENNReal.tsum_sigma']
          refine tsum_congr fun p => ?_
          let f : R.X → ℝ≥0∞ := fun y =>
            R.νR {p} * (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
              if a.toFun ⟨(p.1.1, y), hxy⟩ ≠ 0 then ‖ξ ⟨(y, p.1.2), hyz⟩‖ₑ ^ 2 else 0
            else 0 else 0)
          have hsub : (∑' y : R.X, f y) = ∑' y : {y : R.X // R.rel p.1.1 y}, f y.1 := by
            have hcompl : ∀ y : R.X, y ∉ {y : R.X | R.rel p.1.1 y} → f y = 0 := fun y hy => by
              simp only [Set.mem_ofPred_eq] at hy
              simp [f, hy]
            exact (tsum_subtype_eq_of_support_subset (s := {y : R.X | R.rel p.1.1 y})
              fun y hy => by
                by_contra hmem
                exact hy (hcompl y hmem)).symm
          rw [hsub]
          refine tsum_congr fun y => ?_
          have hyz : R.rel y.1 p.1.2 := R.equiv.trans (R.equiv.symm y.2) p.2
          dsimp only [f, eL]
          simp only [Equiv.coe_fn_mk, nuR_singleton R p, y.2, hyz, ↓reduceDIte]
      _ ≤ ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.supBound ^ 2) *
            ((a.rightDegreeBound : ℝ≥0∞) *
              ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
          gcongr
          let eR : (q : RelPair R.rel) × {x : R.X // R.rel x q.1.1} ≃ RelTriple R.rel :=
            { toFun := fun s => ⟨(s.2.1, s.1.1.1, s.1.1.2), s.2.2, s.1.2⟩
              invFun := fun t => ⟨⟨(t.1.2.1, t.1.2.2), t.2.2⟩, ⟨t.1.1, t.2.1⟩⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
          rw [← Equiv.tsum_eq eR, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun q => ?_
          dsimp only [eR]
          simp only [Equiv.coe_fn_mk]
          have hfact :
              (∑' x : {x : R.X // R.rel x q.1.1}, R.μ {q.1.2} *
                (if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then ‖ξ q‖ₑ ^ 2 else 0)) =
              (R.νR {q} * ‖ξ q‖ₑ ^ 2) *
                ∑' x : {x : R.X // R.rel x q.1.1},
                  (if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0) := by
            rw [← ENNReal.tsum_mul_left, nuR_singleton R q]
            refine tsum_congr fun x => ?_
            split_ifs
            · rw [mul_one]
            · simp
          rw [hfact, mul_comm (a.rightDegreeBound : ℝ≥0∞)]
          gcongr
          let S : Finset R.X := (a.finite_right_fiber q.1.1).toFinset
          have htsum_eq :
              (∑' x : {x : R.X // R.rel x q.1.1},
                if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0) =
              ∑ x ∈ S.attach,
                (if h : R.rel x.1 q.1.1 then
                  if a.toFun ⟨(x.1, q.1.1), h⟩ ≠ 0 then (1 : ℝ≥0∞) else 0
                else 0) := by
            let f : {x : R.X // R.rel x q.1.1} → ℝ≥0∞ :=
              fun x => if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then 1 else 0
            let Ssub : Finset {x : R.X // R.rel x q.1.1} :=
              S.attach.map ⟨fun x => ⟨x.1, ((a.finite_right_fiber q.1.1).mem_toFinset.mp x.2).1⟩,
                fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                  have h1 : a = b := congrArg Subtype.val hab
                  subst h1; rfl⟩
            have hts : (∑' x : {x : R.X // R.rel x q.1.1}, f x) = ∑ x ∈ Ssub, f x :=
              tsum_eq_sum fun x hx => by
                by_contra hne
                have hxmem : x.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨x.2, by
                  intro ha; apply hne; simp [f, ha]⟩
                exact hx (Finset.mem_map.mpr ⟨⟨x.1, hxmem⟩, Finset.mem_attach _ _, rfl⟩)
            rw [hts, Finset.sum_map]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hrel : R.rel x.1 q.1.1 := ((Set.Finite.mem_toFinset _).mp x.2).1
            dsimp only [f]
            simp only [hrel, ↓reduceDIte]
            rfl
          rw [htsum_eq]
          calc
            ∑ x ∈ S.attach, (if h : R.rel x.1 q.1.1 then
                if a.toFun ⟨(x.1, q.1.1), h⟩ ≠ 0 then (1 : ℝ≥0∞) else 0 else 0)
              ≤ ∑ _x ∈ S.attach, (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun x _ => by split_ifs <;> simp
            _ = (S.card : ℝ≥0∞) := by simp
            _ ≤ (a.rightDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (a.right_card_le q.1.1)
      _ = ENNReal.ofReal ((a.leftDegreeBound : ℝ) * a.rightDegreeBound * a.supBound ^ 2) *
            ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2 := by
          have hrc : (a.rightDegreeBound : ℝ≥0∞) = ENNReal.ofReal (a.rightDegreeBound : ℝ) := by simp
          rw [← mul_assoc, hrc, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
          congr 2
          ring
  rw [← h2_eq _ haes, ← h2_eq _ (Lp.aestronglyMeasurable ξ)] at hbound_int
  have hlt : eLpNorm (leftActionFun R σ a ξ) 2 R.νR ^ 2 < ∞ := by
    refine hbound_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top ξ)
  have hmem : MemLp (leftActionFun R σ a ξ) 2 R.νR :=
    lt_top_iff_ne_top.mpr fun htop => by
      rw [htop] at hlt
      simp at hlt
  refine ⟨hmem, ?_⟩
  have hsq : eLpNorm (leftActionFun R σ a ξ) 2 R.νR ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) * a.supBound) *
        eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) a.supBound_nonneg),
      mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    simpa [mul_assoc] using hbound_int
  have hsqrt := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hsqrt

omit [Countable R.X] in
private lemma ae_nuR_of_pos {f g : RelPair R.rel → ℂ} (h : f =ᵐ[R.νR] g)
    {p : RelPair R.rel} (hp : R.μ {p.1.2} ≠ 0) : f p = g p := by
  by_contra hne
  have h0 : R.νR {q : RelPair R.rel | f q ≠ g q} = 0 := ae_iff.mp h
  have hle : R.νR {p} ≤ R.νR {q : RelPair R.rel | f q ≠ g q} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [h0, nuR_singleton R p] at hle
  exact hp (le_antisymm hle zero_le)

private lemma ae_nuR_pos_second : ∀ᵐ p : RelPair R.rel ∂ R.νR, R.μ {p.1.2} ≠ 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  rw [ae_iff]
  have hsum :
      R.νR {p : RelPair R.rel | ¬ R.μ {p.1.2} ≠ 0} =
        ∑' p : RelPair R.rel,
          ({p : RelPair R.rel | ¬ R.μ {p.1.2} ≠ 0}).indicator (fun _ => (1 : ℝ≥0∞)) p *
            R.νR {p} := by
    conv_lhs => rw [← Measure.sum_smul_dirac R.νR]
    rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
    refine tsum_congr fun p => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
      mul_comm]
    rfl
  rw [hsum]
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  by_cases hp : R.μ {p.1.2} = 0
  · simp [hp, nuR_singleton R p]
  · simp [hp]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma leftActionFun_eq_sum (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) :
    leftActionFun R σ a ξ p =
      ∑ y ∈ (a.finite_left_fiber p.1.1).toFinset,
        if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
            (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
        else 0 else 0 := by
  refine tsum_eq_sum fun y hy => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyz : R.rel y p.1.2
    · have ha0 : a.toFun ⟨(p.1.1, y), hxy⟩ = 0 := by
        by_contra ha
        exact hy ((Set.Finite.mem_toFinset _).mpr ⟨hxy, ha⟩)
      simp [hxy, hyz, ha0]
    · simp [hxy, hyz]
  · simp [hxy]

/-- Linear map underlying `leftRegularOp` on `L^2(R, ν_r)`. -/
noncomputable def leftRegularLinearMap (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) : L2R R →ₗ[ℂ] L2R R where
  toFun ξ := (leftActionFun_memLp R σ a ξ).1.toLp (leftActionFun R σ a ξ)
  map_add' ξ η := by
    have _ : Countable (RelPair R.rel) := countable_relPair R
    apply Lp.ext
    have hae_pos := ae_nuR_pos_second R
    filter_upwards [MemLp.coeFn_toLp (leftActionFun_memLp R σ a (ξ + η)).1,
      Lp.coeFn_add ((leftActionFun_memLp R σ a ξ).1.toLp (leftActionFun R σ a ξ))
        ((leftActionFun_memLp R σ a η).1.toLp (leftActionFun R σ a η)),
      MemLp.coeFn_toLp (leftActionFun_memLp R σ a ξ).1,
      MemLp.coeFn_toLp (leftActionFun_memLp R σ a η).1, hae_pos] with p hp1 hp2 hp3 hp4 hpos
    rw [hp1, hp2, Pi.add_apply, hp3, hp4]
    rw [leftActionFun_eq_sum, leftActionFun_eq_sum, leftActionFun_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hq : ((ξ + η : L2R R) : RelPair R.rel → ℂ) ⟨(y, p.1.2), hyz⟩ =
            ξ ⟨(y, p.1.2), hyz⟩ + η ⟨(y, p.1.2), hyz⟩ := by
          simpa [Pi.add_apply] using
            (ae_nuR_of_pos R (Lp.coeFn_add ξ η) hpos (p := ⟨(y, p.1.2), hyz⟩))
        simp only [hxy, hyz, ↓reduceDIte, hq]
        ring
      · simp [hxy, hyz]
    · simp [hxy]
  map_smul' c ξ := by
    have _ : Countable (RelPair R.rel) := countable_relPair R
    apply Lp.ext
    have hae_pos := ae_nuR_pos_second R
    filter_upwards [MemLp.coeFn_toLp (leftActionFun_memLp R σ a (c • ξ)).1,
      Lp.coeFn_smul c ((leftActionFun_memLp R σ a ξ).1.toLp (leftActionFun R σ a ξ)),
      MemLp.coeFn_toLp (leftActionFun_memLp R σ a ξ).1, hae_pos] with p hp1 hp2 hp3 hpos
    rw [hp1, RingHom.id_apply, hp2, Pi.smul_apply, hp3, smul_eq_mul]
    rw [leftActionFun_eq_sum, leftActionFun_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hq : ((c • ξ : L2R R) : RelPair R.rel → ℂ) ⟨(y, p.1.2), hyz⟩ =
            c * ξ ⟨(y, p.1.2), hyz⟩ := by
          simpa [Pi.smul_apply, smul_eq_mul] using
            (ae_nuR_of_pos R (Lp.coeFn_smul c ξ) hpos (p := ⟨(y, p.1.2), hyz⟩))
        simp only [hxy, hyz, ↓reduceDIte, hq]
        ring
      · simp [hxy, hyz]
    · simp [hxy]

/-- Left regular representation operator `L_a` on `L^2(R, ν_r)` (Feldman–Moore II Prop. 2.2),
with NO `D^{-1/2}` factor. -/
noncomputable def leftRegularOp (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) : L2R R →L[ℂ] L2R R :=
  (leftRegularLinearMap R σ a).mkContinuous
    (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) * a.supBound) fun ξ => by
      have hbound := (leftActionFun_memLp R σ a ξ).2
      have hC : 0 ≤ Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) * a.supBound :=
        mul_nonneg (Real.sqrt_nonneg _) a.supBound_nonneg
      have hL : ‖leftRegularLinearMap R σ a ξ‖ =
          (eLpNorm (leftActionFun R σ a ξ) 2 R.νR).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal
          (eLpNorm_congr_ae (MemLp.coeFn_toLp (leftActionFun_memLp R σ a ξ).1))
      rw [hL, Lp.norm_def]
      have hne : ENNReal.ofReal (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) *
          a.supBound) * eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top ξ).ne
      calc
        (eLpNorm (leftActionFun R σ a ξ) 2 R.νR).toReal
          ≤ (ENNReal.ofReal (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) *
              a.supBound) * eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR).toReal :=
            ENNReal.toReal_mono hne hbound
        _ = (Real.sqrt ((a.leftDegreeBound : ℝ) * a.rightDegreeBound) * a.supBound) *
              (eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

theorem leftRegularOp_apply_ae (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : L2R R) :
    (leftRegularOp R σ a ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] leftActionFun R σ a ξ :=
  MemLp.coeFn_toLp (leftActionFun_memLp R σ a ξ).1

theorem leftRegularOp_apply_of_pos (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) (ξ : L2R R) {p : RelPair R.rel} (hp : R.μ {p.1.2} ≠ 0) :
    (leftRegularOp R σ a ξ : RelPair R.rel → ℂ) p = leftActionFun R σ a ξ p :=
  ae_nuR_of_pos R (leftRegularOp_apply_ae R σ a ξ) hp

theorem leftRegularOp_zero (σ : NormalizedGroupoidTwoCocycle R) :
    leftRegularOp R σ 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [leftRegularOp_apply_ae R σ 0 ξ, Lp.coeFn_zero ℂ 2 R.νR] with p hp1 hp2
  change ((leftRegularOp R σ 0 ξ : L2R R) : RelPair R.rel → ℂ) p = ((0 : L2R R) : RelPair R.rel → ℂ) p
  rw [hp1, hp2, leftActionFun_eq_sum]
  simp [TwistedRelationKernel.zero_toFun]

theorem leftRegularOp_one (σ : NormalizedGroupoidTwoCocycle R) :
    leftRegularOp R σ 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [leftRegularOp_apply_ae R σ 1 ξ] with p hp
  rw [hp, leftActionFun, one_apply_eq_self]
  have hsing : ∀ y : R.X, y ≠ p.1.1 →
      (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        (1 : TwistedRelationKernel R).toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
          (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
      else 0 else 0) = 0 := by
    intro y hy
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · simp [hxy, hyz, TwistedRelationKernel.one_toFun, hy.symm]
      · simp [hxy, hyz]
    · simp [hxy]
  rw [tsum_eq_single p.1.1 hsing]
  have hnorm := congrArg (fun u : Circle => (u : ℂ)) (σ.norm_left p.1.1 p.1.2 p.2)
  simp [R.equiv.refl p.1.1, p.2, TwistedRelationKernel.one_toFun, hnorm]

theorem leftRegularOp_add (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) :
    leftRegularOp R σ (a + b) = leftRegularOp R σ a + leftRegularOp R σ b := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [leftRegularOp_apply_ae R σ (a + b) ξ,
    Lp.coeFn_add (leftRegularOp R σ a ξ) (leftRegularOp R σ b ξ),
    leftRegularOp_apply_ae R σ a ξ, leftRegularOp_apply_ae R σ b ξ] with p hp1 hp2 hp3 hp4
  simp only [add_apply]
  rw [hp1, hp2, Pi.add_apply, hp3, hp4]
  let S : Finset R.X :=
    ((a + b).finite_left_fiber p.1.1).toFinset ∪
      (a.finite_left_fiber p.1.1).toFinset ∪
      (b.finite_left_fiber p.1.1).toFinset
  have hsum_ab : ∀ (c : TwistedRelationKernel R),
      ((c.finite_left_fiber p.1.1).toFinset ⊆ S) →
      leftActionFun R σ c ξ p = ∑ y ∈ S,
        if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          c.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
            (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
        else 0 else 0 := by
    intro c hcS
    rw [leftActionFun_eq_sum (R := R) σ c ξ p]
    refine Finset.sum_subset hcS fun y _ hyc => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hc0 : c.toFun ⟨(p.1.1, y), hxy⟩ = 0 := by
          by_contra hcne
          exact hyc ((Set.Finite.mem_toFinset _).mpr ⟨hxy, hcne⟩)
        simp [hxy, hyz, hc0]
      · simp [hxy, hyz]
    · simp [hxy]
  rw [hsum_ab (a + b) (Finset.subset_union_left.trans Finset.subset_union_left),
    hsum_ab a (Finset.subset_union_right.trans Finset.subset_union_left),
    hsum_ab b Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyz : R.rel y p.1.2
    · simp only [hxy, hyz, ↓reduceDIte, TwistedRelationKernel.add_toFun]
      ring
    · simp [hxy, hyz]
  · simp [hxy]

theorem leftRegularOp_smul (σ : NormalizedGroupoidTwoCocycle R)
    (c : ℂ) (a : TwistedRelationKernel R) :
    leftRegularOp R σ (c • a) = c • leftRegularOp R σ a := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [leftRegularOp_apply_ae R σ (c • a) ξ,
    Lp.coeFn_smul c (leftRegularOp R σ a ξ),
    leftRegularOp_apply_ae R σ a ξ] with p hp1 hp2 hp3
  simp only [smul_apply]
  rw [hp1, hp2, Pi.smul_apply, hp3, smul_eq_mul]
  let S : Finset R.X :=
    ((c • a).finite_left_fiber p.1.1).toFinset ∪ (a.finite_left_fiber p.1.1).toFinset
  have hsum : ∀ (d : TwistedRelationKernel R), ((d.finite_left_fiber p.1.1).toFinset ⊆ S) →
      leftActionFun R σ d ξ p = ∑ y ∈ S,
        if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          d.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, p.1.2), hyz⟩ *
            (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
        else 0 else 0 := by
    intro d hdS
    rw [leftActionFun_eq_sum (R := R) σ d ξ p]
    refine Finset.sum_subset hdS fun y _ hyd => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hd0 : d.toFun ⟨(p.1.1, y), hxy⟩ = 0 := by
          by_contra hdne
          exact hyd ((Set.Finite.mem_toFinset _).mpr ⟨hxy, hdne⟩)
        simp [hxy, hyz, hd0]
      · simp [hxy, hyz]
    · simp [hxy]
  rw [hsum (c • a) Finset.subset_union_left, hsum a Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyz : R.rel y p.1.2
    · simp only [hxy, hyz, ↓reduceDIte, TwistedRelationKernel.smul_toFun]
      ring
    · simp [hxy, hyz]
  · simp [hxy]

theorem leftRegularOp_mul (σ : NormalizedGroupoidTwoCocycle R)
    (a b : TwistedRelationKernel R) :
    leftRegularOp R σ (TwistedRelationKernel.twistedConvolution σ a b) =
      leftRegularOp R σ a * leftRegularOp R σ b := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  have hae_pos := ae_nuR_pos_second R
  filter_upwards [leftRegularOp_apply_ae R σ (TwistedRelationKernel.twistedConvolution σ a b) ξ,
    leftRegularOp_apply_ae R σ a (leftRegularOp R σ b ξ), hae_pos] with p hpL hpR hpos
  change (leftRegularOp R σ (TwistedRelationKernel.twistedConvolution σ a b) ξ : RelPair R.rel → ℂ) p =
    (leftRegularOp R σ a (leftRegularOp R σ b ξ) : RelPair R.rel → ℂ) p
  rw [hpL, hpR]
  let Sa : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
  let Sb : Finset R.X := Sa.biUnion fun y => (b.finite_left_fiber y).toFinset
  let Sab : Finset R.X :=
    ((TwistedRelationKernel.twistedConvolution σ a b).finite_left_fiber p.1.1).toFinset ∪ Sb
  have hLHS :
      leftActionFun R σ (TwistedRelationKernel.twistedConvolution σ a b) ξ p =
        ∑ w ∈ Sab, ∑ y ∈ Sa,
          if hxy : R.rel p.1.1 y then if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, w), hyw⟩ *
              ξ ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(p.1.1, y, w), hxy, hyw⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, w, p.1.2), R.equiv.trans hxy hyw, hwz⟩ : ℂ)
          else 0 else 0 else 0 := by
    rw [leftActionFun_eq_sum]
    have hsub :
        (∑ w ∈ ((TwistedRelationKernel.twistedConvolution σ a b).finite_left_fiber p.1.1).toFinset,
          if hxw : R.rel p.1.1 w then if hwz : R.rel w p.1.2 then
            (TwistedRelationKernel.twistedConvolution σ a b).toFun ⟨(p.1.1, w), hxw⟩ *
              ξ ⟨(w, p.1.2), hwz⟩ * (σ.toFun ⟨(p.1.1, w, p.1.2), hxw, hwz⟩ : ℂ)
          else 0 else 0) =
        ∑ w ∈ Sab,
          if hxw : R.rel p.1.1 w then if hwz : R.rel w p.1.2 then
            (TwistedRelationKernel.twistedConvolution σ a b).toFun ⟨(p.1.1, w), hxw⟩ *
              ξ ⟨(w, p.1.2), hwz⟩ * (σ.toFun ⟨(p.1.1, w, p.1.2), hxw, hwz⟩ : ℂ)
          else 0 else 0 := by
      refine Finset.sum_subset Finset.subset_union_left fun w _ hwn => ?_
      by_cases hxw : R.rel p.1.1 w
      · by_cases hwz : R.rel w p.1.2
        · have hc0 : (TwistedRelationKernel.twistedConvolution σ a b).toFun ⟨(p.1.1, w), hxw⟩ = 0 := by
            by_contra hne
            exact hwn ((Set.Finite.mem_toFinset _).mpr ⟨hxw, hne⟩)
          simp [hxw, hwz, hc0]
        · simp [hxw, hwz]
      · simp [hxw]
    rw [hsub]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hxw : R.rel p.1.1 w
    · by_cases hwz : R.rel w p.1.2
      · simp only [hxw, hwz, ↓reduceDIte, TwistedRelationKernel.twistedConvolution_apply]
        have hts :
            (∑' y : R.X, TwistedRelationKernel.convTerm σ a b p.1.1 w y) =
              ∑ y ∈ Sa, TwistedRelationKernel.convTerm σ a b p.1.1 w y :=
          tsum_eq_sum fun y hy => by
            by_contra hne
            exact hy ((Set.Finite.mem_toFinset _).mpr
              (TwistedRelationKernel.convTerm_support_subset_left σ a b p.1.1 w hne))
        rw [hts, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : R.rel p.1.1 y
        · by_cases hyw : R.rel y w
          · simp only [TwistedRelationKernel.convTerm, hxy, hyw, ↓reduceDIte]
            ring
          · simp [TwistedRelationKernel.convTerm, hxy, hyw]
        · simp [TwistedRelationKernel.convTerm, hxy]
      · simp only [hxw, hwz, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun y _ => by simp
    · simp only [hxw, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun y _ => by
        by_cases hxy : R.rel p.1.1 y
        · by_cases hyw : R.rel y w
          · exact absurd (R.equiv.trans hxy hyw) hxw
          · simp [hxy, hyw]
        · simp [hxy]
  have hRHS :
      leftActionFun R σ a (leftActionFun R σ b ξ) p =
        ∑ y ∈ Sa, ∑ w ∈ Sab,
          if hxy : R.rel p.1.1 y then if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, w), hyw⟩ *
              ξ ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, R.equiv.trans hyw hwz⟩ : ℂ)
          else 0 else 0 else 0 := by
    rw [leftActionFun_eq_sum]
    refine Finset.sum_congr rfl fun y hySa => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · simp only [hxy, hyz, ↓reduceDIte, leftActionFun_eq_sum]
        have hsub :
            (∑ w ∈ (b.finite_left_fiber y).toFinset,
              if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
                b.toFun ⟨(y, w), hyw⟩ * ξ ⟨(w, p.1.2), hwz⟩ *
                  (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ)
              else 0 else 0) =
            ∑ w ∈ Sab,
              if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
                b.toFun ⟨(y, w), hyw⟩ * ξ ⟨(w, p.1.2), hwz⟩ *
                  (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ)
              else 0 else 0 := by
          refine Finset.sum_subset ?_ fun w _ hwn => ?_
          · exact (Finset.subset_biUnion_of_mem
              (fun y => (b.finite_left_fiber y).toFinset) hySa).trans Finset.subset_union_right
          · by_cases hyw : R.rel y w
            · by_cases hwz : R.rel w p.1.2
              · have hb0 : b.toFun ⟨(y, w), hyw⟩ = 0 := by
                  by_contra hne
                  exact hwn ((Set.Finite.mem_toFinset _).mpr ⟨hyw, hne⟩)
                simp [hyw, hwz, hb0]
              · simp [hyw, hwz]
            · simp [hyw]
        rw [hsub, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hyw : R.rel y w
        · by_cases hwz : R.rel w p.1.2
          · simp only [hyw, hwz, ↓reduceDIte]
            ring
          · simp [hyw, hwz]
        · simp [hyw]
      · simp only [hxy, hyz, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun w _ => by
          by_cases hyw : R.rel y w
          · by_cases hwz : R.rel w p.1.2
            · exact absurd (R.equiv.trans hyw hwz) hyz
            · simp [hyw, hwz]
          · simp [hyw]
    · simp [hxy]
  have hpt :
      leftActionFun R σ a (leftRegularOp R σ b ξ) p =
        leftActionFun R σ a (leftActionFun R σ b ξ) p := by
    rw [leftActionFun_eq_sum, leftActionFun_eq_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · simp only [hxy, hyz, ↓reduceDIte]
        rw [leftRegularOp_apply_of_pos R σ b ξ (p := ⟨(y, p.1.2), hyz⟩) hpos]
      · simp [hxy, hyz]
    · simp [hxy]
  rw [hpt, hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyw : R.rel y w
    · by_cases hwz : R.rel w p.1.2
      · simp only [hxy, hyw, hwz, ↓reduceDIte]
        have hc := congrArg (fun u : Circle => (u : ℂ))
          (σ.cocycle_identity p.1.1 y w p.1.2 hxy hyw hwz)
        simp only [Circle.coe_mul] at hc
        calc
          a.toFun ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, w), hyw⟩ * ξ ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(p.1.1, y, w), hxy, hyw⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, w, p.1.2), R.equiv.trans hxy hyw, hwz⟩ : ℂ)
            = a.toFun ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, w), hyw⟩ * ξ ⟨(w, p.1.2), hwz⟩ *
                ((σ.toFun ⟨(p.1.1, y, w), hxy, hyw⟩ : ℂ) *
                  (σ.toFun ⟨(p.1.1, w, p.1.2), R.equiv.trans hxy hyw, hwz⟩ : ℂ)) := by ring
          _ = a.toFun ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, w), hyw⟩ * ξ ⟨(w, p.1.2), hwz⟩ *
                ((σ.toFun ⟨(p.1.1, y, p.1.2), hxy, R.equiv.trans hyw hwz⟩ : ℂ) *
                  (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ)) := by rw [← hc]
          _ = _ := by ring
      · simp [hxy, hyw, hwz]
    · simp [hxy, hyw]
  · simp [hxy]

theorem leftRegularOp_star (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    star (leftRegularOp R σ a) = leftRegularOp R σ (TwistedRelationKernel.twistedInvolution σ a) := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [L2.inner_def]
  have hsum_int : ∀ F : RelPair R.rel → ℂ, Integrable F R.νR →
      ∫ p : RelPair R.rel, F p ∂ R.νR = ∑' p : RelPair R.rel, R.μ.real {p.1.2} * F p := by
    intro F hF
    rw [integral_countable hF]
    refine tsum_congr fun p => ?_
    rw [measureReal_def, nuR_singleton R p, ← measureReal_def, Complex.real_smul]
  have hae1 : (fun p : RelPair R.rel =>
      ⟪(leftRegularOp R σ (TwistedRelationKernel.twistedInvolution σ a) η :
        RelPair R.rel → ℂ) p, ξ p⟫_ℂ) =ᵐ[R.νR]
      fun p : RelPair R.rel =>
        star (leftActionFun R σ (TwistedRelationKernel.twistedInvolution σ a) η p) * ξ p := by
    filter_upwards [leftRegularOp_apply_ae R σ (TwistedRelationKernel.twistedInvolution σ a) η] with
      p hp
    simp only [RCLike.inner_apply, RCLike.star_def, hp, mul_comm]
  have hae2 : (fun p : RelPair R.rel =>
      ⟪η p, (leftRegularOp R σ a ξ : RelPair R.rel → ℂ) p⟫_ℂ) =ᵐ[R.νR]
      fun p : RelPair R.rel =>
        star (η p) * leftActionFun R σ a ξ p := by
    filter_upwards [leftRegularOp_apply_ae R σ a ξ] with p hp
    simp only [RCLike.inner_apply, RCLike.star_def, hp, mul_comm]
  have hInt1 : Integrable (fun p : RelPair R.rel =>
      ⟪(leftRegularOp R σ (TwistedRelationKernel.twistedInvolution σ a) η :
        RelPair R.rel → ℂ) p, ξ p⟫_ℂ) R.νR :=
    L2.integrable_inner _ _
  have hInt2 : Integrable (fun p : RelPair R.rel =>
      ⟪η p, (leftRegularOp R σ a ξ : RelPair R.rel → ℂ) p⟫_ℂ) R.νR :=
    L2.integrable_inner _ _
  have hInt1' : Integrable (fun p : RelPair R.rel =>
      star (leftActionFun R σ (TwistedRelationKernel.twistedInvolution σ a) η p) * ξ p) R.νR :=
    hInt1.congr hae1
  have hInt2' : Integrable (fun p : RelPair R.rel =>
      star (η p) * leftActionFun R σ a ξ p) R.νR :=
    hInt2.congr hae2
  rw [integral_congr_ae hae1, integral_congr_ae hae2, hsum_int _ hInt1', hsum_int _ hInt2']
  let F : RelTriple R.rel → ℂ := fun t =>
    R.μ.real {t.1.2.2} *
      (star (η ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩) *
        (a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
          ξ ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ *
          (σ.toFun ⟨(t.1.1, t.1.2.1, t.1.2.2), t.2.1, t.2.2⟩ : ℂ)))
  let eL : (p : RelPair R.rel) × {y : R.X // R.rel p.1.1 y} ≃ RelTriple R.rel :=
    { toFun := fun s => ⟨(s.1.1.1, s.2.1, s.1.1.2), s.2.2,
        R.equiv.trans (R.equiv.symm s.2.2) s.1.2⟩
      invFun := fun t => ⟨⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩, ⟨t.1.2.1, t.2.1⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let eR : (q : RelPair R.rel) × {x : R.X // R.rel x q.1.1} ≃ RelTriple R.rel :=
    { toFun := fun s => ⟨(s.2.1, s.1.1.1, s.1.1.2), s.2.2, s.1.2⟩
      invFun := fun t => ⟨⟨(t.1.2.1, t.1.2.2), t.2.2⟩, ⟨t.1.1, t.2.1⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  have hF_summable : Summable F := by
    have hsum_nuR_fn : ∀ G : RelPair R.rel → ℝ≥0∞,
        ∫⁻ p : RelPair R.rel, G p ∂ R.νR = ∑' p : RelPair R.rel, R.νR {p} * G p := by
      intro G
      conv_lhs => rw [← Measure.sum_smul_dirac R.νR]
      rw [lintegral_sum_measure]
      refine tsum_congr fun p => ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hL2_sum : ∀ ζ : L2R R, ∑' p : RelPair R.rel, R.νR {p} * ‖ζ p‖ₑ ^ 2 < ∞ := by
      intro ζ
      rw [← hsum_nuR_fn (fun p => ‖ζ p‖ₑ ^ 2)]
      have h2 : eLpNorm (ζ : RelPair R.rel → ℂ) 2 R.νR ^ 2 =
          ∫⁻ p : RelPair R.rel, ‖ζ p‖ₑ ^ 2 ∂ R.νR := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable ζ)]
        have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        rw [h2r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one]
        congr 1 with p
        rw [← ENNReal.rpow_natCast]
        rfl
      rw [← h2]
      exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top ζ)
    let C : ℝ≥0∞ := ENNReal.ofReal (a.supBound / 2 + 1) *
      ((a.leftDegreeBound : ℝ≥0∞) * (∑' p : RelPair R.rel, R.νR {p} * ‖η p‖ₑ ^ 2) +
       (a.rightDegreeBound : ℝ≥0∞) * (∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2))
    have hC_lt : C < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (hL2_sum η),
          ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (hL2_sum ξ)⟩)
    have hnorm_sum : Summable fun t : RelTriple R.rel => ‖F t‖ := by
      refine summable_of_sum_le (fun _ => norm_nonneg _) (c := C.toReal) fun u => ?_
      have hle_enn : ENNReal.ofReal (∑ t ∈ u, ‖F t‖) ≤ C := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        refine (ENNReal.sum_le_tsum u).trans ?_
        have hterm : ∀ t : RelTriple R.rel,
            ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal (a.supBound / 2 + 1) *
              ((if a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ ≠ 0 then
                  R.μ {t.1.2.2} * ‖η ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩‖ₑ ^ 2
                else 0) +
               (if a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ ≠ 0 then
                  R.μ {t.1.2.2} * ‖ξ ⟨(t.1.2.1, t.1.2.2), t.2.2⟩‖ₑ ^ 2
                else 0)) := by
          intro t
          let p1 : RelPair R.rel := ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩
          let p2 : RelPair R.rel := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
          by_cases ha : a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ = 0
          · simp [F, ha]
          · have hreal_t : ‖F t‖ ≤ (a.supBound / 2 + 1) *
                (R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2) := by
              have h2ab : 2 * ‖η p1‖ * ‖ξ p2‖ ≤ ‖η p1‖ ^ 2 + ‖ξ p2‖ ^ 2 :=
                two_mul_le_add_sq _ _
              simp only [F, p1, p2, norm_mul, norm_star, Circle.norm_coe, mul_one,
                Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
              have hnn1 : 0 ≤ (a.supBound / 2) * R.μ.real {t.1.2.2} :=
                mul_nonneg (div_nonneg a.supBound_nonneg (by norm_num)) measureReal_nonneg
              calc
                R.μ.real {t.1.2.2} * (‖η p1‖ * (‖a.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩‖ * ‖ξ p2‖))
                  ≤ R.μ.real {t.1.2.2} * (‖η p1‖ * (a.supBound * ‖ξ p2‖)) := by
                    gcongr
                    exact a.norm_le_supBound ⟨(t.1.1, t.1.2.1), t.2.1⟩
                _ = (a.supBound / 2) * R.μ.real {t.1.2.2} * (2 * ‖η p1‖ * ‖ξ p2‖) := by ring
                _ ≤ (a.supBound / 2) * R.μ.real {t.1.2.2} * (‖η p1‖ ^ 2 + ‖ξ p2‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left h2ab hnn1
                _ ≤ (a.supBound / 2 + 1) *
                      (R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2) := by
                    have hnn : 0 ≤ R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2 :=
                      by positivity
                    nlinarith
            refine (ENNReal.ofReal_le_ofReal hreal_t).trans ?_
            have hSB : 0 ≤ a.supBound / 2 + 1 := by linarith [a.supBound_nonneg]
            simp only [measureReal_def]
            rw [ENNReal.ofReal_mul hSB,
              ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
                (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
            simp only [p1, p2]
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm,
              ENNReal.ofReal_toReal (mu_singleton_lt_top R t.1.2.2).ne]
            simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
            exact le_rfl
        refine (ENNReal.tsum_le_tsum hterm).trans ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        dsimp only [C]
        gcongr
        · rw [← Equiv.tsum_eq eL, ENNReal.tsum_sigma']
          have hL_le : ∀ p : RelPair R.rel,
              (∑' y : {y : R.X // R.rel p.1.1 y},
                if a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0) ≤
              (a.leftDegreeBound : ℝ≥0∞) * (R.νR {p} * ‖η p‖ₑ ^ 2) := by
            intro p
            rw [nuR_singleton R p]
            have hfact :
                (∑' y : {y : R.X // R.rel p.1.1 y},
                  if a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0) =
                (R.μ {p.1.2} * ‖η p‖ₑ ^ 2) *
                  ∑' y : {y : R.X // R.rel p.1.1 y},
                    if a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0 := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun y => by split_ifs <;> simp
            rw [hfact, mul_comm (a.leftDegreeBound : ℝ≥0∞)]
            gcongr
            let S : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
            let f : {y : R.X // R.rel p.1.1 y} → ℝ≥0∞ :=
              fun y => if a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 then 1 else 0
            let Ssub : Finset {y : R.X // R.rel p.1.1 y} :=
              S.attach.map ⟨fun y => ⟨y.1, ((a.finite_left_fiber p.1.1).mem_toFinset.mp y.2).1⟩,
                fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                  have h1 : a = b := congrArg Subtype.val hab; subst h1; rfl⟩
            have hts : (∑' y : {y : R.X // R.rel p.1.1 y}, f y) = ∑ y ∈ Ssub, f y :=
              tsum_eq_sum fun y hy => by
                by_contra hne
                have hymem : y.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨y.2, by
                  intro ha; apply hne; simp [f, ha]⟩
                exact hy (Finset.mem_map.mpr ⟨⟨y.1, hymem⟩, Finset.mem_attach _ _, rfl⟩)
            calc
              (∑' y : {y : R.X // R.rel p.1.1 y}, f y) = ∑ y ∈ Ssub, f y := hts
              _ ≤ ∑ _y ∈ Ssub, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ => by dsimp [f]; split_ifs <;> simp
              _ = (S.card : ℝ≥0∞) := by simp [Ssub]
              _ ≤ (a.leftDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (a.left_card_le p.1.1)
          calc
            (∑' p : RelPair R.rel, ∑' y : {y : R.X // R.rel p.1.1 y},
                if a.toFun ⟨((eL ⟨p, y⟩).1.1, (eL ⟨p, y⟩).1.2.1), (eL ⟨p, y⟩).2.1⟩ ≠ 0 then
                  R.μ {(eL ⟨p, y⟩).1.2.2} *
                    ‖η ⟨((eL ⟨p, y⟩).1.1, (eL ⟨p, y⟩).1.2.2),
                      R.equiv.trans (eL ⟨p, y⟩).2.1 (eL ⟨p, y⟩).2.2⟩‖ₑ ^ 2
                else 0)
            = ∑' p : RelPair R.rel, ∑' y : {y : R.X // R.rel p.1.1 y},
                if a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0 :=
                tsum_congr fun p => tsum_congr fun y => rfl
            _ ≤ ∑' p : RelPair R.rel, (a.leftDegreeBound : ℝ≥0∞) * (R.νR {p} * ‖η p‖ₑ ^ 2) :=
                ENNReal.tsum_le_tsum hL_le
            _ = (a.leftDegreeBound : ℝ≥0∞) * ∑' p : RelPair R.rel, R.νR {p} * ‖η p‖ₑ ^ 2 :=
                ENNReal.tsum_mul_left
        · rw [← Equiv.tsum_eq eR, ENNReal.tsum_sigma']
          have hR_le : ∀ q : RelPair R.rel,
              (∑' x : {x : R.X // R.rel x q.1.1},
                if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then R.μ {q.1.2} * ‖ξ q‖ₑ ^ 2 else 0) ≤
              (a.rightDegreeBound : ℝ≥0∞) * (R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
            intro q
            rw [nuR_singleton R q]
            have hfact :
                (∑' x : {x : R.X // R.rel x q.1.1},
                  if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then R.μ {q.1.2} * ‖ξ q‖ₑ ^ 2 else 0) =
                (R.μ {q.1.2} * ‖ξ q‖ₑ ^ 2) *
                  ∑' x : {x : R.X // R.rel x q.1.1},
                    if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0 := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun x => by split_ifs <;> simp
            rw [hfact, mul_comm (a.rightDegreeBound : ℝ≥0∞)]
            gcongr
            let S : Finset R.X := (a.finite_right_fiber q.1.1).toFinset
            let f : {x : R.X // R.rel x q.1.1} → ℝ≥0∞ :=
              fun x => if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then 1 else 0
            let Ssub : Finset {x : R.X // R.rel x q.1.1} :=
              S.attach.map ⟨fun x => ⟨x.1, ((a.finite_right_fiber q.1.1).mem_toFinset.mp x.2).1⟩,
                fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                  have h1 : a = b := congrArg Subtype.val hab; subst h1; rfl⟩
            have hts : (∑' x : {x : R.X // R.rel x q.1.1}, f x) = ∑ x ∈ Ssub, f x :=
              tsum_eq_sum fun x hx => by
                by_contra hne
                have hxmem : x.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨x.2, by
                  intro ha; apply hne; simp [f, ha]⟩
                exact hx (Finset.mem_map.mpr ⟨⟨x.1, hxmem⟩, Finset.mem_attach _ _, rfl⟩)
            calc
              (∑' x : {x : R.X // R.rel x q.1.1}, f x) = ∑ x ∈ Ssub, f x := hts
              _ ≤ ∑ _x ∈ Ssub, (1 : ℝ≥0∞) := Finset.sum_le_sum fun x _ => by dsimp [f]; split_ifs <;> simp
              _ = (S.card : ℝ≥0∞) := by simp [Ssub]
              _ ≤ (a.rightDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (a.right_card_le q.1.1)
          calc
            (∑' q : RelPair R.rel, ∑' x : {x : R.X // R.rel x q.1.1},
                if a.toFun ⟨((eR ⟨q, x⟩).1.1, (eR ⟨q, x⟩).1.2.1), (eR ⟨q, x⟩).2.1⟩ ≠ 0 then
                  R.μ {(eR ⟨q, x⟩).1.2.2} * ‖ξ ⟨((eR ⟨q, x⟩).1.2.1, (eR ⟨q, x⟩).1.2.2), (eR ⟨q, x⟩).2.2⟩‖ₑ ^ 2
                else 0)
            = ∑' q : RelPair R.rel, ∑' x : {x : R.X // R.rel x q.1.1},
                if a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 then R.μ {q.1.2} * ‖ξ q‖ₑ ^ 2 else 0 :=
                tsum_congr fun q => tsum_congr fun x => rfl
            _ ≤ ∑' q : RelPair R.rel, (a.rightDegreeBound : ℝ≥0∞) * (R.νR {q} * ‖ξ q‖ₑ ^ 2) :=
                ENNReal.tsum_le_tsum hR_le
            _ = (a.rightDegreeBound : ℝ≥0∞) * ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2 :=
                ENNReal.tsum_mul_left
      have htoR := ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
        (hle_enn.trans (ENNReal.ofReal_toReal hC_lt.ne).ge)
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at htoR
    exact Summable.of_norm hnorm_sum
  have hLHS_eq :
      (∑' q : RelPair R.rel,
        R.μ.real {q.1.2} *
          (star (leftActionFun R σ (TwistedRelationKernel.twistedInvolution σ a) η q) * ξ q)) =
      ∑' t : RelTriple R.rel, F t := by
    have hsig := (hF_summable.comp_injective eR.injective).tsum_sigma' fun q =>
      (hF_summable.comp_injective eR.injective).sigma_factor q
    dsimp only [Function.comp_def] at hsig
    rw [← Equiv.tsum_eq eR, hsig]
    refine tsum_congr fun q => ?_
    rw [leftActionFun_eq_sum]
    have hfin_sum :
        (∑' x : {x : R.X // R.rel x q.1.1}, F (eR ⟨q, x⟩)) =
        ∑ x ∈ (a.finite_right_fiber q.1.1).toFinset,
          if h : R.rel x q.1.1 then F (eR ⟨q, ⟨x, h⟩⟩) else 0 := by
      let S : Finset R.X := (a.finite_right_fiber q.1.1).toFinset
      let emb : ↥S ↪ {x : R.X // R.rel x q.1.1} :=
        ⟨fun x => ⟨x.1, ((Set.Finite.mem_toFinset _).mp x.2).1⟩,
          fun a1 b1 hab => by
            rcases a1 with ⟨x1, hx1⟩; rcases b1 with ⟨x2, hx2⟩
            simp only [Subtype.mk.injEq] at hab ⊢; exact hab⟩
      let Ssub : Finset {x : R.X // R.rel x q.1.1} := S.attach.map emb
      rw [tsum_eq_sum (s := Ssub) fun x hx => by
        by_contra hne
        have ha0 : a.toFun ⟨(x.1, q.1.1), x.2⟩ ≠ 0 := fun h0 => hne (by simp [F, eR, h0])
        have hxmem : x.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨x.2, ha0⟩
        exact hx (Finset.mem_map.mpr ⟨⟨x.1, hxmem⟩, Finset.mem_attach _ _, rfl⟩)]
      rw [Finset.sum_map]
      have hcon :
          (∑ x ∈ S.attach, F (eR ⟨q, ⟨x.1, ((Set.Finite.mem_toFinset _).mp x.2).1⟩⟩)) =
          ∑ x ∈ S.attach, (fun z : R.X => if h : R.rel z q.1.1 then F (eR ⟨q, ⟨z, h⟩⟩) else 0) x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hrel : R.rel x.1 q.1.1 := ((Set.Finite.mem_toFinset _).mp x.2).1
        simp [hrel]
      exact hcon.trans (Finset.sum_attach S (fun z : R.X =>
        if h : R.rel z q.1.1 then F (eR ⟨q, ⟨z, h⟩⟩) else 0))
    rw [hfin_sum]
    have hsub_star :
        (∑ x ∈ ((TwistedRelationKernel.twistedInvolution σ a).finite_left_fiber q.1.1).toFinset,
          if hyx : R.rel q.1.1 x then if hxz : R.rel x q.1.2 then
            (TwistedRelationKernel.twistedInvolution σ a).toFun ⟨(q.1.1, x), hyx⟩ *
              η ⟨(x, q.1.2), hxz⟩ * (σ.toFun ⟨(q.1.1, x, q.1.2), hyx, hxz⟩ : ℂ)
          else 0 else 0) =
        ∑ x ∈ (a.finite_right_fiber q.1.1).toFinset,
          if hyx : R.rel q.1.1 x then if hxz : R.rel x q.1.2 then
            (TwistedRelationKernel.twistedInvolution σ a).toFun ⟨(q.1.1, x), hyx⟩ *
              η ⟨(x, q.1.2), hxz⟩ * (σ.toFun ⟨(q.1.1, x, q.1.2), hyx, hxz⟩ : ℂ)
          else 0 else 0 := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hne⟩
        refine ⟨R.equiv.symm h, fun h0 => hne ?_⟩
        simp [TwistedRelationKernel.twistedInvolution_apply, h0]
      · rintro ⟨h, hne⟩
        refine ⟨R.equiv.symm h, fun h0 => hne ?_⟩
        simp only [TwistedRelationKernel.twistedInvolution_apply, map_mul, mul_eq_zero,
          map_eq_zero] at h0
        rcases h0 with hc | ha0
        · exact absurd hc (Circle.coe_ne_zero _)
        · exact ha0
    rw [hsub_star, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxq : R.rel x q.1.1
    · have hqx : R.rel q.1.1 x := R.equiv.symm hxq
      have hxz : R.rel x q.1.2 := R.equiv.trans hxq q.2
      simp only [hxq, hqx, hxz, ↓reduceDIte, TwistedRelationKernel.twistedInvolution_apply,
        F, eR]
      simp only [Complex.star_def, star_mul, map_mul]
      have hcoc := congrArg (fun u : Circle => (u : ℂ))
        (σ.left_adjoint_cocycle hxq q.2)
      simp only [Circle.coe_mul] at hcoc
      have hc_id :
          (σ.toFun ⟨(q.1.1, x, q.1.1), hqx, hxq⟩ : ℂ) *
            star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ) =
          (σ.toFun ⟨(x, q.1.1, q.1.2), hxq, q.2⟩ : ℂ) := by
        have hunit :
            (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ) *
              star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ) = 1 := by
          rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
            Circle.coe_one]
        calc
          (σ.toFun ⟨(q.1.1, x, q.1.1), hqx, hxq⟩ : ℂ) *
              star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ)
            = ((σ.toFun ⟨(x, q.1.1, q.1.2), hxq, q.2⟩ : ℂ) *
                (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ)) *
                star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ) := by rw [← hcoc]
          _ = (σ.toFun ⟨(x, q.1.1, q.1.2), hxq, q.2⟩ : ℂ) *
                ((σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ) *
                  star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ)) := by ring
          _ = (σ.toFun ⟨(x, q.1.1, q.1.2), hxq, q.2⟩ : ℂ) := by rw [hunit, mul_one]
      calc
        _ = R.μ.real {q.1.2} * (star (η ⟨(x, q.1.2), hxz⟩) * (a.toFun ⟨(x, q.1.1), hxq⟩ *
              ξ q * ((σ.toFun ⟨(q.1.1, x, q.1.1), hqx, hxq⟩ : ℂ) *
                star (σ.toFun ⟨(q.1.1, x, q.1.2), hqx, hxz⟩ : ℂ)))) := by
              simp only [Complex.star_def, starRingEnd_self_apply]
              ring
        _ = R.μ.real {q.1.2} * (star (η ⟨(x, q.1.2), hxz⟩) * (a.toFun ⟨(x, q.1.1), hxq⟩ *
              ξ q * (σ.toFun ⟨(x, q.1.1, q.1.2), hxq, q.2⟩ : ℂ))) := by rw [hc_id]
    · have hqx : ¬ R.rel q.1.1 x := fun h => hxq (R.equiv.symm h)
      simp [hxq, hqx]
  have hRHS_eq :
      (∑' p : RelPair R.rel, R.μ.real {p.1.2} * (star (η p) * leftActionFun R σ a ξ p)) =
      ∑' t : RelTriple R.rel, F t := by
    have hsig := (hF_summable.comp_injective eL.injective).tsum_sigma' fun p =>
      (hF_summable.comp_injective eL.injective).sigma_factor p
    dsimp only [Function.comp_def] at hsig
    rw [← Equiv.tsum_eq eL, hsig]
    refine tsum_congr fun p => ?_
    rw [leftActionFun_eq_sum]
    have hfin_sum :
        (∑' y : {y : R.X // R.rel p.1.1 y}, F (eL ⟨p, y⟩)) =
        ∑ y ∈ (a.finite_left_fiber p.1.1).toFinset,
          if h : R.rel p.1.1 y then F (eL ⟨p, ⟨y, h⟩⟩) else 0 := by
      let S : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
      let emb : ↥S ↪ {y : R.X // R.rel p.1.1 y} :=
        ⟨fun y => ⟨y.1, ((Set.Finite.mem_toFinset _).mp y.2).1⟩,
          fun a1 b1 hab => by
            rcases a1 with ⟨x1, hx1⟩; rcases b1 with ⟨x2, hx2⟩
            simp only [Subtype.mk.injEq] at hab ⊢; exact hab⟩
      let Ssub : Finset {y : R.X // R.rel p.1.1 y} := S.attach.map emb
      rw [tsum_eq_sum (s := Ssub) fun y hy => by
        by_contra hne
        have ha0 : a.toFun ⟨(p.1.1, y.1), y.2⟩ ≠ 0 := fun h0 => hne (by simp [F, eL, h0])
        have hymem : y.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨y.2, ha0⟩
        exact hy (Finset.mem_map.mpr ⟨⟨y.1, hymem⟩, Finset.mem_attach _ _, rfl⟩)]
      rw [Finset.sum_map]
      have hcon :
          (∑ y ∈ S.attach, F (eL ⟨p, ⟨y.1, ((Set.Finite.mem_toFinset _).mp y.2).1⟩⟩)) =
          ∑ y ∈ S.attach, (fun z : R.X => if h : R.rel p.1.1 z then F (eL ⟨p, ⟨z, h⟩⟩) else 0) y.1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrel : R.rel p.1.1 y.1 := ((Set.Finite.mem_toFinset _).mp y.2).1
        simp [hrel]
      exact hcon.trans (Finset.sum_attach S (fun z : R.X =>
        if h : R.rel p.1.1 z then F (eL ⟨p, ⟨z, h⟩⟩) else 0))
    rw [hfin_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · have hyz : R.rel y p.1.2 := R.equiv.trans (R.equiv.symm hxy) p.2
      simp only [hxy, hyz, ↓reduceDIte, F, eL, Equiv.coe_fn_mk]
    · simp [hxy]
  rw [hLHS_eq, hRHS_eq]

/-- Feldman–Moore II Prop. 2.2 `ℂ`-`*`-algebra representation
`L : TwistedConvolutionAlgebra R σ →⋆ₐ[ℂ] B(L^2(R, ν_r))`. -/
noncomputable def leftRegularRep (σ : NormalizedGroupoidTwoCocycle R) :
    TwistedConvolutionAlgebra R σ →⋆ₐ[ℂ] (L2R R →L[ℂ] L2R R) where
  toFun a := leftRegularOp R σ a.kernel
  map_one' := leftRegularOp_one R σ
  map_mul' a b := leftRegularOp_mul R σ a.kernel b.kernel
  map_zero' := leftRegularOp_zero R σ
  map_add' a b := leftRegularOp_add R σ a.kernel b.kernel
  commutes' c := by
    change leftRegularOp R σ (algebraMap ℂ (TwistedConvolutionAlgebra R σ) c).kernel =
      algebraMap ℂ (L2R R →L[ℂ] L2R R) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change leftRegularOp R σ (c • (1 : TwistedRelationKernel R)) = c • (1 : L2R R →L[ℂ] L2R R)
    rw [leftRegularOp_smul, leftRegularOp_one]
  map_star' a := (leftRegularOp_star R σ a.kernel).symm

end LeftRegular

section RightRegular

open Classical

omit [Countable R.X] in
theorem RadonNikodymOneCocycle.eq_ratio_ennreal (D : RadonNikodymOneCocycle R)
    (p : RelPair R.rel) :
    R.μ {p.1.1} = ENNReal.ofReal (D.toFun p) * R.μ {p.1.2} := by
  have hrn : R.νL = R.νR.withDensity (fun q => ENNReal.ofReal (D.toFun q)) := by
    rw [← withDensity_rawRNDeriv R]
    exact (withDensity_congr_ae D.ae_eq_rnDeriv).symm
  have h1 : R.νL {p} = (R.νR.withDensity (fun q => ENNReal.ofReal (D.toFun q))) {p} :=
    congrArg (fun ν : Measure (RelPair R.rel) => ν {p}) hrn
  rw [nuL_singleton R p, withDensity_apply _ (measurableSet_singleton p),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, nuR_singleton R p, mul_comm (R.μ {p.1.2})] at h1
  exact h1

omit [Countable R.X] in
theorem RadonNikodymOneCocycle.eq_ratio_of_discrete (D : RadonNikodymOneCocycle R)
    (p : RelPair R.rel) :
    R.μ.real {p.1.1} = D.toFun p * R.μ.real {p.1.2} := by
  have h2 := congrArg ENNReal.toReal (D.eq_ratio_ennreal R p)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.pos p).le] at h2
  simpa only [measureReal_def] using h2

/-- Raw pointwise formula for the Feldman–Moore II right regular action on `L^2(R, ν_r)`:
`(R_b ξ)(x, z) = ∑' y ~ z, ξ(x, y) b(y, z) σ(x, y, z)`. -/
def rightActionFun (σ : NormalizedGroupoidTwoCocycle R)
    (b : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) : ℂ :=
  ∑' y : R.X, if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
    ξ ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, p.1.2), hyz⟩ *
      (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
  else 0 else 0

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma rightActionFun_eq_sum (σ : NormalizedGroupoidTwoCocycle R)
    (b : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) :
    rightActionFun R σ b ξ p =
      ∑ y ∈ (b.finite_right_fiber p.1.2).toFinset,
        if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          ξ ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, p.1.2), hyz⟩ *
            (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
        else 0 else 0 := by
  refine tsum_eq_sum fun y hy => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyz : R.rel y p.1.2
    · have hb0 : b.toFun ⟨(y, p.1.2), hyz⟩ = 0 := by
        by_contra hb
        exact hy ((Set.Finite.mem_toFinset _).mpr ⟨hyz, hb⟩)
      simp [hxy, hyz, hb0]
    · simp [hxy, hyz]
  · simp [hxy]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma rightActionFun_enorm_sq_le (σ : NormalizedGroupoidTwoCocycle R)
    (b : TwistedRelationKernel R) (ξ : RelPair R.rel → ℂ) (p : RelPair R.rel) :
    ‖rightActionFun R σ b ξ p‖ₑ ^ 2 ≤
      ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2) *
        ∑' y : R.X,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ₑ ^ 2 else 0
          else 0 else 0) := by
  let S : Finset R.X := (b.finite_right_fiber p.1.2).toFinset
  have htsum : rightActionFun R σ b ξ p = ∑ y ∈ S,
      if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        ξ ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, p.1.2), hyz⟩ *
          (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
      else 0 else 0 := rightActionFun_eq_sum R σ b ξ p
  have hreal :
      ‖rightActionFun R σ b ξ p‖ ^ 2 ≤
        (b.rightDegreeBound : ℝ) * b.supBound ^ 2 *
          ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ ^ 2 else 0
          else 0 else 0) := by
    rw [htsum]
    have hnorm :
        ‖∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            ξ ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, p.1.2), hyz⟩ *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
          else 0 else 0)‖ ≤
        b.supBound * ∑ y ∈ S,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ else 0
          else 0 else 0) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : R.rel p.1.1 y
      · by_cases hyz : R.rel y p.1.2
        · by_cases hb : b.toFun ⟨(y, p.1.2), hyz⟩ = 0
          · simp [hxy, hyz, hb]
          · simp only [hxy, hyz, ↓reduceDIte]
            split_ifs with hhb
            · rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, mul_comm b.supBound]
              exact mul_le_mul_of_nonneg_left (b.norm_le_supBound ⟨(y, p.1.2), hyz⟩) (norm_nonneg _)
            · exact absurd hb hhb
        · simp [hxy, hyz]
      · simp [hxy]
    have hsq1 :
        ‖∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            ξ ⟨(p.1.1, y), hxy⟩ * b.toFun ⟨(y, p.1.2), hyz⟩ *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, hyz⟩ : ℂ)
          else 0 else 0)‖ ^ 2 ≤
        b.supBound ^ 2 * (∑ y ∈ S,
          (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ else 0
          else 0 else 0)) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ 2)
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun y =>
      if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ else 0
      else 0 else 0)
    have hsq_term :
        (∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ else 0
          else 0 else 0) ^ 2) =
        ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
            if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ ^ 2 else 0
          else 0 else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hsq_term] at hcs
    calc
      _ ≤ b.supBound ^ 2 * ((S.card : ℝ) * ∑ y ∈ S, _) :=
        hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = (S.card : ℝ) * b.supBound ^ 2 * ∑ y ∈ S, _ := by ring
      _ ≤ (b.rightDegreeBound : ℝ) * b.supBound ^ 2 * ∑ y ∈ S, _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.right_card_le p.1.2)) (sq_nonneg _)
  have hen := ENNReal.ofReal_le_ofReal hreal
  have hlhs : ENNReal.ofReal (‖rightActionFun R σ b ξ p‖ ^ 2) = ‖rightActionFun R σ b ξ p‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlhs, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))] at hen
  refine hen.trans ?_
  gcongr
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => by split_ifs <;> positivity]
  calc
    (∑ y ∈ S, ENNReal.ofReal (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
        if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ ^ 2 else 0
      else 0 else 0))
      = ∑ y ∈ S, (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
          if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ₑ ^ 2 else 0
        else 0 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        · simp
        · simp
        · simp
    _ ≤ ∑' y : R.X, _ := ENNReal.sum_le_tsum S

private lemma rightActionFun_memLp (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C)
    (ξ : L2R R) :
    MemLp (rightActionFun R σ b ξ) 2 R.νR ∧
      eLpNorm (rightActionFun R σ b ξ) 2 R.νR ≤
        ENNReal.ofReal (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) * b.supBound) *
          eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  have haes : AEStronglyMeasurable (rightActionFun R σ b ξ) R.νR :=
    (measurable_of_countable _).aestronglyMeasurable
  have h2_eq : ∀ g : RelPair R.rel → ℂ, AEStronglyMeasurable g R.νR →
      eLpNorm g 2 R.νR ^ 2 = ∫⁻ p : RelPair R.rel, ‖g p‖ₑ ^ 2 ∂ R.νR := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
    have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    congr 1 with p
    rw [← ENNReal.rpow_natCast]
    rfl
  have hsum_nuR : ∀ F : RelPair R.rel → ℝ≥0∞,
      ∫⁻ p : RelPair R.rel, F p ∂ R.νR = ∑' p : RelPair R.rel, R.νR {p} * F p := by
    intro F
    conv_lhs => rw [← Measure.sum_smul_dirac R.νR]
    rw [lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hbound_int :
      ∫⁻ p : RelPair R.rel, ‖rightActionFun R σ b ξ p‖ₑ ^ 2 ∂ R.νR ≤
        ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C * b.supBound ^ 2) *
          ∫⁻ q : RelPair R.rel, ‖ξ q‖ₑ ^ 2 ∂ R.νR := by
    rw [hsum_nuR, hsum_nuR]
    calc
      (∑' p : RelPair R.rel, R.νR {p} * ‖rightActionFun R σ b ξ p‖ₑ ^ 2)
        ≤ ∑' p : RelPair R.rel, R.νR {p} *
            (ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2) *
              ∑' y : R.X,
                (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
                  if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ₑ ^ 2 else 0
                else 0 else 0)) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          gcongr
          exact rightActionFun_enorm_sq_le R σ b ξ p
      _ = ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2) *
            ∑' p : RelPair R.rel, ∑' y : R.X,
              R.νR {p} *
                (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
                  if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ₑ ^ 2 else 0
                else 0 else 0) := by
          rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2))]
          refine tsum_congr fun p => ?_
          conv_lhs => rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          conv_rhs => rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [← mul_assoc, mul_comm (R.νR {p}), mul_assoc]
      _ = ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2) *
            ∑' t : RelTriple R.rel,
              R.μ {t.1.2.2} *
                (if b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ ≠ 0 then
                  ‖ξ ⟨(t.1.1, t.1.2.1), t.2.1⟩‖ₑ ^ 2 else 0) := by
          congr 1
          let eR : (p : RelPair R.rel) × {y : R.X // R.rel y p.1.2} ≃ RelTriple R.rel :=
            { toFun := fun s => ⟨(s.1.1.1, s.2.1, s.1.1.2),
                R.equiv.trans s.1.2 (R.equiv.symm s.2.2), s.2.2⟩
              invFun := fun t => ⟨⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩,
                ⟨t.1.2.1, t.2.2⟩⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
          rw [← Equiv.tsum_eq eR, ENNReal.tsum_sigma']
          refine tsum_congr fun p => ?_
          let f : R.X → ℝ≥0∞ := fun y =>
            R.νR {p} * (if hxy : R.rel p.1.1 y then if hyz : R.rel y p.1.2 then
              if b.toFun ⟨(y, p.1.2), hyz⟩ ≠ 0 then ‖ξ ⟨(p.1.1, y), hxy⟩‖ₑ ^ 2 else 0
            else 0 else 0)
          have hsub : (∑' y : R.X, f y) = ∑' y : {y : R.X // R.rel y p.1.2}, f y.1 := by
            have hcompl : ∀ y : R.X, y ∉ {y : R.X | R.rel y p.1.2} → f y = 0 := fun y hy => by
              simp only [Set.mem_ofPred_eq] at hy
              simp [f, hy]
            exact (tsum_subtype_eq_of_support_subset (s := {y : R.X | R.rel y p.1.2})
              fun y hy => by
                by_contra hmem
                exact hy (hcompl y hmem)).symm
          rw [hsub]
          refine tsum_congr fun y => ?_
          have hxy : R.rel p.1.1 y.1 := R.equiv.trans p.2 (R.equiv.symm y.2)
          dsimp only [f, eR]
          simp only [Equiv.coe_fn_mk, nuR_singleton R p, hxy, y.2, ↓reduceDIte]
      _ ≤ ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.supBound ^ 2) *
            (((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) *
              ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
          gcongr
          let eQ : (q : RelPair R.rel) × {z : R.X // R.rel q.1.2 z} ≃ RelTriple R.rel :=
            { toFun := fun s => ⟨(s.1.1.1, s.1.1.2, s.2.1), s.1.2, s.2.2⟩
              invFun := fun t => ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, ⟨t.1.2.2, t.2.2⟩⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
          rw [← Equiv.tsum_eq eQ, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun q => ?_
          dsimp only [eQ]
          simp only [Equiv.coe_fn_mk]
          calc
            (∑' z : {z : R.X // R.rel q.1.2 z},
                R.μ {z.1} * (if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then ‖ξ q‖ₑ ^ 2 else 0))
              ≤ ∑' z : {z : R.X // R.rel q.1.2 z},
                  (ENNReal.ofReal C * R.νR {q}) *
                    (if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then ‖ξ q‖ₑ ^ 2 else 0) := by
                  refine ENNReal.tsum_le_tsum fun z => ?_
                  split_ifs with hb
                  · rw [nuR_singleton R q, D.eq_ratio_ennreal R ⟨(z.1, q.1.2), R.equiv.symm z.2⟩]
                    have hleD : D.toFun ⟨(z.1, q.1.2), R.equiv.symm z.2⟩ ≤ C := hDbound _ hb
                    gcongr
                  · simp
            _ = (ENNReal.ofReal C * (R.νR {q} * ‖ξ q‖ₑ ^ 2)) *
                  ∑' z : {z : R.X // R.rel q.1.2 z},
                    (if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0) := by
                  rw [← ENNReal.tsum_mul_left]
                  refine tsum_congr fun z => ?_
                  split_ifs <;> simp [mul_assoc]
            _ ≤ (ENNReal.ofReal C * (R.νR {q} * ‖ξ q‖ₑ ^ 2)) * (b.leftDegreeBound : ℝ≥0∞) := by
                  gcongr
                  let S : Finset R.X := (b.finite_left_fiber q.1.2).toFinset
                  let f : {z : R.X // R.rel q.1.2 z} → ℝ≥0∞ :=
                    fun z => if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then 1 else 0
                  let Ssub : Finset {z : R.X // R.rel q.1.2 z} :=
                    S.attach.map ⟨fun z => ⟨z.1, ((b.finite_left_fiber q.1.2).mem_toFinset.mp z.2).1⟩,
                      fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                        have h1 : a = b := congrArg Subtype.val hab; subst h1; rfl⟩
                  have hts : (∑' z : {z : R.X // R.rel q.1.2 z}, f z) = ∑ z ∈ Ssub, f z :=
                    tsum_eq_sum fun z hz => by
                      by_contra hne
                      have hzmem : z.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨z.2, by
                        intro hb; apply hne; simp [f, hb]⟩
                      exact hz (Finset.mem_map.mpr ⟨⟨z.1, hzmem⟩, Finset.mem_attach _ _, rfl⟩)
                  calc
                    (∑' z : {z : R.X // R.rel q.1.2 z}, f z) = ∑ z ∈ Ssub, f z := hts
                    _ ≤ ∑ _z ∈ Ssub, (1 : ℝ≥0∞) :=
                        Finset.sum_le_sum fun z _ => by dsimp [f]; split_ifs <;> simp
                    _ = (S.card : ℝ≥0∞) := by simp [Ssub]
                    _ ≤ (b.leftDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (b.left_card_le q.1.2)
            _ = (b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C * (R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
                  ring
      _ = ENNReal.ofReal ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C * b.supBound ^ 2) *
            ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2 := by
          have hlc : (b.leftDegreeBound : ℝ≥0∞) = ENNReal.ofReal (b.leftDegreeBound : ℝ) := by simp
          rw [hlc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
          congr 2
          ring
  rw [← h2_eq _ haes, ← h2_eq _ (Lp.aestronglyMeasurable ξ)] at hbound_int
  have hlt : eLpNorm (rightActionFun R σ b ξ) 2 R.νR ^ 2 < ∞ := by
    refine hbound_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top ξ)
  have hmem : MemLp (rightActionFun R σ b ξ) 2 R.νR :=
    lt_top_iff_ne_top.mpr fun htop => by
      rw [htop] at hlt
      simp at hlt
  refine ⟨hmem, ?_⟩
  have hsq : eLpNorm (rightActionFun R σ b ξ) 2 R.νR ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) * b.supBound) *
        eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) b.supBound_nonneg),
      mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC0)]
    simpa [mul_assoc] using hbound_int
  have hsqrt := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hsqrt

/-- Right regular representation operator `R_b` on `L^2(R, ν_r)` whenever `D` is bounded
on the reversed support of `b`. -/
noncomputable def rightRegularLinearMap (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C) :
    L2R R →ₗ[ℂ] L2R R where
  toFun ξ := (rightActionFun_memLp R σ D b hC0 hDbound ξ).1.toLp (rightActionFun R σ b ξ)
  map_add' ξ η := by
    have _ : Countable (RelPair R.rel) := countable_relPair R
    apply Lp.ext
    have hae_pos := ae_nuR_pos_second R
    filter_upwards [MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound (ξ + η)).1,
      Lp.coeFn_add
        ((rightActionFun_memLp R σ D b hC0 hDbound ξ).1.toLp (rightActionFun R σ b ξ))
        ((rightActionFun_memLp R σ D b hC0 hDbound η).1.toLp (rightActionFun R σ b η)),
      MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound ξ).1,
      MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound η).1, hae_pos] with
      p hp1 hp2 hp3 hp4 hpos
    rw [hp1, hp2, Pi.add_apply, hp3, hp4]
    rw [rightActionFun_eq_sum, rightActionFun_eq_sum, rightActionFun_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hypos : R.μ {y} ≠ 0 := by
          intro hy0
          have hratio := D.eq_ratio_ennreal R ⟨(y, p.1.2), hyz⟩
          rw [hy0] at hratio
          have hmul0 : ENNReal.ofReal (D.toFun ⟨(y, p.1.2), hyz⟩) * R.μ {p.1.2} = 0 := hratio.symm
          rcases mul_eq_zero.mp hmul0 with hd0 | hp0
          · have hposD : 0 < ENNReal.ofReal (D.toFun ⟨(y, p.1.2), hyz⟩) :=
              ENNReal.ofReal_pos.mpr (D.pos _)
            exact hposD.ne' hd0
          · exact hpos hp0
        have hq : ((ξ + η : L2R R) : RelPair R.rel → ℂ) ⟨(p.1.1, y), hxy⟩ =
            ξ ⟨(p.1.1, y), hxy⟩ + η ⟨(p.1.1, y), hxy⟩ := by
          simpa [Pi.add_apply] using
            (ae_nuR_of_pos R (Lp.coeFn_add ξ η) hypos (p := ⟨(p.1.1, y), hxy⟩))
        simp only [hxy, hyz, ↓reduceDIte, hq]
        ring
      · simp [hxy, hyz]
    · simp [hxy]
  map_smul' c ξ := by
    have _ : Countable (RelPair R.rel) := countable_relPair R
    apply Lp.ext
    have hae_pos := ae_nuR_pos_second R
    filter_upwards [MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound (c • ξ)).1,
      Lp.coeFn_smul c
        ((rightActionFun_memLp R σ D b hC0 hDbound ξ).1.toLp (rightActionFun R σ b ξ)),
      MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound ξ).1, hae_pos] with
      p hp1 hp2 hp3 hpos
    rw [hp1, RingHom.id_apply, hp2, Pi.smul_apply, hp3, smul_eq_mul]
    rw [rightActionFun_eq_sum, rightActionFun_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · have hypos : R.μ {y} ≠ 0 := by
          intro hy0
          have hratio := D.eq_ratio_ennreal R ⟨(y, p.1.2), hyz⟩
          rw [hy0] at hratio
          rcases mul_eq_zero.mp hratio.symm with hd0 | hp0
          · exact (ENNReal.ofReal_pos.mpr (D.pos _)).ne' hd0
          · exact hpos hp0
        have hq : ((c • ξ : L2R R) : RelPair R.rel → ℂ) ⟨(p.1.1, y), hxy⟩ =
            c * ξ ⟨(p.1.1, y), hxy⟩ := by
          simpa [Pi.smul_apply, smul_eq_mul] using
            (ae_nuR_of_pos R (Lp.coeFn_smul c ξ) hypos (p := ⟨(p.1.1, y), hxy⟩))
        simp only [hxy, hyz, ↓reduceDIte, hq]
        ring
      · simp [hxy, hyz]
    · simp [hxy]

/-- Bounded right regular representation operator `R_b` on `L^2(R, ν_r)`. -/
noncomputable def rightRegularOp (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C) :
    L2R R →L[ℂ] L2R R :=
  (rightRegularLinearMap R σ D b hC0 hDbound).mkContinuous
    (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) * b.supBound) fun ξ => by
      have hbound := (rightActionFun_memLp R σ D b hC0 hDbound ξ).2
      have hB : 0 ≤ Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) * b.supBound :=
        mul_nonneg (Real.sqrt_nonneg _) b.supBound_nonneg
      have hL : ‖rightRegularLinearMap R σ D b hC0 hDbound ξ‖ =
          (eLpNorm (rightActionFun R σ b ξ) 2 R.νR).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal
          (eLpNorm_congr_ae (MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound ξ).1))
      rw [hL, Lp.norm_def]
      have hne : ENNReal.ofReal (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) *
          b.supBound) * eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top ξ).ne
      calc
        (eLpNorm (rightActionFun R σ b ξ) 2 R.νR).toReal
          ≤ (ENNReal.ofReal (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) *
              b.supBound) * eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR).toReal :=
            ENNReal.toReal_mono hne hbound
        _ = (Real.sqrt ((b.rightDegreeBound : ℝ) * b.leftDegreeBound * C) * b.supBound) *
              (eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

theorem rightRegularOp_apply_ae (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C)
    (ξ : L2R R) :
    (rightRegularOp R σ D b hC0 hDbound ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] rightActionFun R σ b ξ :=
  MemLp.coeFn_toLp (rightActionFun_memLp R σ D b hC0 hDbound ξ).1

theorem rightRegularOp_apply_of_pos (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C)
    (ξ : L2R R) {p : RelPair R.rel} (hp : R.μ {p.1.2} ≠ 0) :
    (rightRegularOp R σ D b hC0 hDbound ξ : RelPair R.rel → ℂ) p = rightActionFun R σ b ξ p :=
  ae_nuR_of_pos R (rightRegularOp_apply_ae R σ D b hC0 hDbound ξ) hp

/-- Adjoint of `rightRegularOp` using `rightInvolution σ D b` (`D(x, y)`, corrected
from the FM II p.328 typo `D(y, x)`). -/
theorem rightRegularOp_adjoint (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (b : TwistedRelationKernel R)
    {C C' : ℝ} (hC0 : 0 ≤ C) (hC'0 : 0 ≤ C')
    (hD_right : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C)
    (hD_left : ∀ p : RelPair R.rel, b.toFun p ≠ 0 → D.toFun p ≤ C') :
    star (rightRegularOp R σ D b hC0 hD_right) =
      rightRegularOp R σ D
        (TwistedRelationKernel.rightInvolution σ D b ⟨C, hC0, hD_right⟩) hC'0
        (fun p hp => by
          apply hD_left
          intro hb0
          apply hp
          simp [TwistedRelationKernel.rightInvolution_apply, hb0]) := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  let bPlus := TwistedRelationKernel.rightInvolution σ D b ⟨C, hC0, hD_right⟩
  have hD_plus : ∀ p : RelPair R.rel,
      bPlus.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C' := fun p hp => by
    apply hD_left
    intro hb0
    apply hp
    simp [bPlus, TwistedRelationKernel.rightInvolution_apply, hb0]
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [L2.inner_def]
  have hsum_int : ∀ F : RelPair R.rel → ℂ, Integrable F R.νR →
      ∫ p : RelPair R.rel, F p ∂ R.νR = ∑' p : RelPair R.rel, R.μ.real {p.1.2} * F p := by
    intro F hF
    rw [integral_countable hF]
    refine tsum_congr fun p => ?_
    rw [measureReal_def, nuR_singleton R p, ← measureReal_def, Complex.real_smul]
  have hae1 : (fun p : RelPair R.rel =>
      ⟪(rightRegularOp R σ D bPlus hC'0 hD_plus η : RelPair R.rel → ℂ) p, ξ p⟫_ℂ) =ᵐ[R.νR]
      fun p : RelPair R.rel => star (rightActionFun R σ bPlus η p) * ξ p := by
    filter_upwards [rightRegularOp_apply_ae R σ D bPlus hC'0 hD_plus η] with p hp
    simp only [RCLike.inner_apply, RCLike.star_def, hp, mul_comm]
  have hae2 : (fun p : RelPair R.rel =>
      ⟪η p, (rightRegularOp R σ D b hC0 hD_right ξ : RelPair R.rel → ℂ) p⟫_ℂ) =ᵐ[R.νR]
      fun p : RelPair R.rel => star (η p) * rightActionFun R σ b ξ p := by
    filter_upwards [rightRegularOp_apply_ae R σ D b hC0 hD_right ξ] with p hp
    simp only [RCLike.inner_apply, RCLike.star_def, hp, mul_comm]
  have hInt1' : Integrable (fun p : RelPair R.rel =>
      star (rightActionFun R σ bPlus η p) * ξ p) R.νR :=
    (L2.integrable_inner _ _).congr hae1
  have hInt2' : Integrable (fun p : RelPair R.rel =>
      star (η p) * rightActionFun R σ b ξ p) R.νR :=
    (L2.integrable_inner _ _).congr hae2
  rw [integral_congr_ae hae1, integral_congr_ae hae2, hsum_int _ hInt1', hsum_int _ hInt2']
  let F : RelTriple R.rel → ℂ := fun t =>
    R.μ.real {t.1.2.2} *
      (star (η ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩) *
        (ξ ⟨(t.1.1, t.1.2.1), t.2.1⟩ * b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ *
          (σ.toFun ⟨(t.1.1, t.1.2.1, t.1.2.2), t.2.1, t.2.2⟩ : ℂ)))
  let eR : (p : RelPair R.rel) × {y : R.X // R.rel y p.1.2} ≃ RelTriple R.rel :=
    { toFun := fun s => ⟨(s.1.1.1, s.2.1, s.1.1.2),
        R.equiv.trans s.1.2 (R.equiv.symm s.2.2), s.2.2⟩
      invFun := fun t => ⟨⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩, ⟨t.1.2.1, t.2.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  let eQ : (q : RelPair R.rel) × {z : R.X // R.rel q.1.2 z} ≃ RelTriple R.rel :=
    { toFun := fun s => ⟨(s.1.1.1, s.1.1.2, s.2.1), s.1.2, s.2.2⟩
      invFun := fun t => ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, ⟨t.1.2.2, t.2.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
  have hF_summable : Summable F := by
    have hsum_nuR_fn : ∀ G : RelPair R.rel → ℝ≥0∞,
        ∫⁻ p : RelPair R.rel, G p ∂ R.νR = ∑' p : RelPair R.rel, R.νR {p} * G p := by
      intro G
      conv_lhs => rw [← Measure.sum_smul_dirac R.νR]
      rw [lintegral_sum_measure]
      refine tsum_congr fun p => ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hL2_sum : ∀ ζ : L2R R, ∑' p : RelPair R.rel, R.νR {p} * ‖ζ p‖ₑ ^ 2 < ∞ := by
      intro ζ
      rw [← hsum_nuR_fn (fun p => ‖ζ p‖ₑ ^ 2)]
      have h2 : eLpNorm (ζ : RelPair R.rel → ℂ) 2 R.νR ^ 2 =
          ∫⁻ p : RelPair R.rel, ‖ζ p‖ₑ ^ 2 ∂ R.νR := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable ζ)]
        have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        rw [h2r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one]
        congr 1 with p
        rw [← ENNReal.rpow_natCast]
        rfl
      rw [← h2]
      exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top ζ)
    let M0 : ℝ≥0∞ := ENNReal.ofReal (b.supBound / 2 + 1) *
      ((b.rightDegreeBound : ℝ≥0∞) * (∑' p : RelPair R.rel, R.νR {p} * ‖η p‖ₑ ^ 2) +
       ((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) *
         (∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2))
    have hM0_lt : M0 < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (hL2_sum η),
          ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top ENNReal.ofReal_lt_top)
            (hL2_sum ξ)⟩)
    have hnorm_sum : Summable fun t : RelTriple R.rel => ‖F t‖ := by
      refine summable_of_sum_le (fun _ => norm_nonneg _) (c := M0.toReal) fun u => ?_
      have hle_enn : ENNReal.ofReal (∑ t ∈ u, ‖F t‖) ≤ M0 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        refine (ENNReal.sum_le_tsum u).trans ?_
        have hterm : ∀ t : RelTriple R.rel,
            ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal (b.supBound / 2 + 1) *
              ((if b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ ≠ 0 then
                  R.μ {t.1.2.2} * ‖η ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩‖ₑ ^ 2
                else 0) +
               (if b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ ≠ 0 then
                  R.μ {t.1.2.2} * ‖ξ ⟨(t.1.1, t.1.2.1), t.2.1⟩‖ₑ ^ 2
                else 0)) := by
          intro t
          let p1 : RelPair R.rel := ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩
          let p2 : RelPair R.rel := ⟨(t.1.1, t.1.2.1), t.2.1⟩
          by_cases hb : b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ = 0
          · simp [F, hb]
          · have hreal_t : ‖F t‖ ≤ (b.supBound / 2 + 1) *
                (R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2) := by
              have h2ab : 2 * ‖η p1‖ * ‖ξ p2‖ ≤ ‖η p1‖ ^ 2 + ‖ξ p2‖ ^ 2 :=
                two_mul_le_add_sq _ _
              simp only [F, p1, p2, norm_mul, norm_star, Circle.norm_coe, mul_one,
                Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
              have hnn1 : 0 ≤ (b.supBound / 2) * R.μ.real {t.1.2.2} :=
                mul_nonneg (div_nonneg b.supBound_nonneg (by norm_num)) measureReal_nonneg
              calc
                R.μ.real {t.1.2.2} * (‖η p1‖ * (‖ξ p2‖ * ‖b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩‖))
                  ≤ R.μ.real {t.1.2.2} * (‖η p1‖ * (‖ξ p2‖ * b.supBound)) := by
                    gcongr
                    exact b.norm_le_supBound ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
                _ = (b.supBound / 2) * R.μ.real {t.1.2.2} * (2 * ‖η p1‖ * ‖ξ p2‖) := by ring
                _ ≤ (b.supBound / 2) * R.μ.real {t.1.2.2} * (‖η p1‖ ^ 2 + ‖ξ p2‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left h2ab hnn1
                _ ≤ (b.supBound / 2 + 1) *
                      (R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2) := by
                    have hnn : 0 ≤ R.μ.real {t.1.2.2} * ‖η p1‖ ^ 2 + R.μ.real {t.1.2.2} * ‖ξ p2‖ ^ 2 :=
                      by positivity
                    nlinarith
            refine (ENNReal.ofReal_le_ofReal hreal_t).trans ?_
            have hSB : 0 ≤ b.supBound / 2 + 1 := by linarith [b.supBound_nonneg]
            simp only [measureReal_def]
            rw [ENNReal.ofReal_mul hSB,
              ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
                (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
            simp only [p1, p2]
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm,
              ENNReal.ofReal_toReal (mu_singleton_lt_top R t.1.2.2).ne]
            simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte]
            exact le_rfl
        refine (ENNReal.tsum_le_tsum hterm).trans ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        dsimp only [M0]
        gcongr
        · rw [← Equiv.tsum_eq eR, ENNReal.tsum_sigma']
          have hR_le : ∀ p : RelPair R.rel,
              (∑' y : {y : R.X // R.rel y p.1.2},
                if b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0) ≤
              (b.rightDegreeBound : ℝ≥0∞) * (R.νR {p} * ‖η p‖ₑ ^ 2) := by
            intro p
            rw [nuR_singleton R p]
            have hfact :
                (∑' y : {y : R.X // R.rel y p.1.2},
                  if b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0) =
                (R.μ {p.1.2} * ‖η p‖ₑ ^ 2) *
                  ∑' y : {y : R.X // R.rel y p.1.2},
                    if b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0 := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun y => by split_ifs <;> simp
            rw [hfact, mul_comm (b.rightDegreeBound : ℝ≥0∞)]
            gcongr
            let S : Finset R.X := (b.finite_right_fiber p.1.2).toFinset
            let f : {y : R.X // R.rel y p.1.2} → ℝ≥0∞ :=
              fun y => if b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 then 1 else 0
            let Ssub : Finset {y : R.X // R.rel y p.1.2} :=
              S.attach.map ⟨fun y => ⟨y.1, ((b.finite_right_fiber p.1.2).mem_toFinset.mp y.2).1⟩,
                fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                  have h1 : a = b := congrArg Subtype.val hab; subst h1; rfl⟩
            have hts : (∑' y : {y : R.X // R.rel y p.1.2}, f y) = ∑ y ∈ Ssub, f y :=
              tsum_eq_sum fun y hy => by
                by_contra hne
                have hymem : y.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨y.2, by
                  intro ha; apply hne; simp [f, ha]⟩
                exact hy (Finset.mem_map.mpr ⟨⟨y.1, hymem⟩, Finset.mem_attach _ _, rfl⟩)
            calc
              (∑' y : {y : R.X // R.rel y p.1.2}, f y) = ∑ y ∈ Ssub, f y := hts
              _ ≤ ∑ _y ∈ Ssub, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ => by dsimp [f]; split_ifs <;> simp
              _ = (S.card : ℝ≥0∞) := by simp [Ssub]
              _ ≤ (b.rightDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (b.right_card_le p.1.2)
          calc
            (∑' p : RelPair R.rel, ∑' y : {y : R.X // R.rel y p.1.2},
                if b.toFun ⟨((eR ⟨p, y⟩).1.2.1, (eR ⟨p, y⟩).1.2.2), (eR ⟨p, y⟩).2.2⟩ ≠ 0 then
                  R.μ {(eR ⟨p, y⟩).1.2.2} *
                    ‖η ⟨((eR ⟨p, y⟩).1.1, (eR ⟨p, y⟩).1.2.2),
                      R.equiv.trans (eR ⟨p, y⟩).2.1 (eR ⟨p, y⟩).2.2⟩‖ₑ ^ 2
                else 0)
            = ∑' p : RelPair R.rel, ∑' y : {y : R.X // R.rel y p.1.2},
                if b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 then R.μ {p.1.2} * ‖η p‖ₑ ^ 2 else 0 :=
                tsum_congr fun p => tsum_congr fun y => rfl
            _ ≤ ∑' p : RelPair R.rel, (b.rightDegreeBound : ℝ≥0∞) * (R.νR {p} * ‖η p‖ₑ ^ 2) :=
                ENNReal.tsum_le_tsum hR_le
            _ = (b.rightDegreeBound : ℝ≥0∞) * ∑' p : RelPair R.rel, R.νR {p} * ‖η p‖ₑ ^ 2 :=
                ENNReal.tsum_mul_left
        · rw [← Equiv.tsum_eq eQ, ENNReal.tsum_sigma']
          have hQ_le : ∀ q : RelPair R.rel,
              (∑' z : {z : R.X // R.rel q.1.2 z},
                if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then R.μ {z.1} * ‖ξ q‖ₑ ^ 2 else 0) ≤
              ((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) * (R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
            intro q
            calc
              (∑' z : {z : R.X // R.rel q.1.2 z},
                  if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then R.μ {z.1} * ‖ξ q‖ₑ ^ 2 else 0)
                ≤ ∑' z : {z : R.X // R.rel q.1.2 z},
                    (ENNReal.ofReal C * R.νR {q}) *
                      (if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then ‖ξ q‖ₑ ^ 2 else 0) := by
                    refine ENNReal.tsum_le_tsum fun z => ?_
                    split_ifs with hb
                    · rw [nuR_singleton R q, D.eq_ratio_ennreal R ⟨(z.1, q.1.2), R.equiv.symm z.2⟩]
                      have hleD : D.toFun ⟨(z.1, q.1.2), R.equiv.symm z.2⟩ ≤ C := hD_right _ hb
                      gcongr
                    · simp
              _ = (ENNReal.ofReal C * (R.νR {q} * ‖ξ q‖ₑ ^ 2)) *
                    ∑' z : {z : R.X // R.rel q.1.2 z},
                      if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then (1 : ℝ≥0∞) else 0 := by
                    rw [← ENNReal.tsum_mul_left]
                    refine tsum_congr fun z => by split_ifs <;> simp [mul_assoc]
              _ ≤ (ENNReal.ofReal C * (R.νR {q} * ‖ξ q‖ₑ ^ 2)) * (b.leftDegreeBound : ℝ≥0∞) := by
                    gcongr
                    let S : Finset R.X := (b.finite_left_fiber q.1.2).toFinset
                    let f : {z : R.X // R.rel q.1.2 z} → ℝ≥0∞ :=
                      fun z => if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then 1 else 0
                    let Ssub : Finset {z : R.X // R.rel q.1.2 z} :=
                      S.attach.map ⟨fun z => ⟨z.1, ((b.finite_left_fiber q.1.2).mem_toFinset.mp z.2).1⟩,
                        fun ⟨a, _⟩ ⟨b, _⟩ hab => by
                          have h1 : a = b := congrArg Subtype.val hab; subst h1; rfl⟩
                    have hts : (∑' z : {z : R.X // R.rel q.1.2 z}, f z) = ∑ z ∈ Ssub, f z :=
                      tsum_eq_sum fun z hz => by
                        by_contra hne
                        have hzmem : z.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨z.2, by
                          intro ha; apply hne; simp [f, ha]⟩
                        exact hz (Finset.mem_map.mpr ⟨⟨z.1, hzmem⟩, Finset.mem_attach _ _, rfl⟩)
                    calc
                      (∑' z : {z : R.X // R.rel q.1.2 z}, f z) = ∑ z ∈ Ssub, f z := hts
                      _ ≤ ∑ _z ∈ Ssub, (1 : ℝ≥0∞) :=
                          Finset.sum_le_sum fun z _ => by dsimp [f]; split_ifs <;> simp
                      _ = (S.card : ℝ≥0∞) := by simp [Ssub]
                      _ ≤ (b.leftDegreeBound : ℝ≥0∞) := Nat.cast_le.mpr (b.left_card_le q.1.2)
              _ = ((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) * (R.νR {q} * ‖ξ q‖ₑ ^ 2) := by
                    ring
          calc
            (∑' q : RelPair R.rel, ∑' z : {z : R.X // R.rel q.1.2 z},
                if b.toFun ⟨((eQ ⟨q, z⟩).1.2.1, (eQ ⟨q, z⟩).1.2.2), (eQ ⟨q, z⟩).2.2⟩ ≠ 0 then
                  R.μ {(eQ ⟨q, z⟩).1.2.2} * ‖ξ ⟨((eQ ⟨q, z⟩).1.1, (eQ ⟨q, z⟩).1.2.1), (eQ ⟨q, z⟩).2.1⟩‖ₑ ^ 2
                else 0)
            = ∑' q : RelPair R.rel, ∑' z : {z : R.X // R.rel q.1.2 z},
                if b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 then R.μ {z.1} * ‖ξ q‖ₑ ^ 2 else 0 :=
                tsum_congr fun q => tsum_congr fun z => rfl
            _ ≤ ∑' q : RelPair R.rel,
                  ((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) * (R.νR {q} * ‖ξ q‖ₑ ^ 2) :=
                ENNReal.tsum_le_tsum hQ_le
            _ = ((b.leftDegreeBound : ℝ≥0∞) * ENNReal.ofReal C) *
                  ∑' q : RelPair R.rel, R.νR {q} * ‖ξ q‖ₑ ^ 2 :=
                ENNReal.tsum_mul_left
      have htoR := ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
        (hle_enn.trans (ENNReal.ofReal_toReal hM0_lt.ne).ge)
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at htoR
    exact Summable.of_norm hnorm_sum
  have hLHS_eq :
      (∑' q : RelPair R.rel, R.μ.real {q.1.2} * (star (rightActionFun R σ bPlus η q) * ξ q)) =
      ∑' t : RelTriple R.rel, F t := by
    have hsig := (hF_summable.comp_injective eQ.injective).tsum_sigma' fun q =>
      (hF_summable.comp_injective eQ.injective).sigma_factor q
    dsimp only [Function.comp_def] at hsig
    rw [← Equiv.tsum_eq eQ, hsig]
    refine tsum_congr fun q => ?_
    rw [rightActionFun_eq_sum]
    have hfin_sum :
        (∑' z : {z : R.X // R.rel q.1.2 z}, F (eQ ⟨q, z⟩)) =
        ∑ z ∈ (b.finite_left_fiber q.1.2).toFinset,
          if h : R.rel q.1.2 z then F (eQ ⟨q, ⟨z, h⟩⟩) else 0 := by
      let S : Finset R.X := (b.finite_left_fiber q.1.2).toFinset
      let emb : ↥S ↪ {z : R.X // R.rel q.1.2 z} :=
        ⟨fun z => ⟨z.1, ((Set.Finite.mem_toFinset _).mp z.2).1⟩,
          fun a1 b1 hab => by
            rcases a1 with ⟨x1, hx1⟩; rcases b1 with ⟨x2, hx2⟩
            simp only [Subtype.mk.injEq] at hab ⊢; exact hab⟩
      let Ssub : Finset {z : R.X // R.rel q.1.2 z} := S.attach.map emb
      rw [tsum_eq_sum (s := Ssub) fun z hz => by
        by_contra hne
        have hb0 : b.toFun ⟨(q.1.2, z.1), z.2⟩ ≠ 0 := fun h0 => hne (by simp [F, eQ, h0])
        have hzmem : z.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨z.2, hb0⟩
        exact hz (Finset.mem_map.mpr ⟨⟨z.1, hzmem⟩, Finset.mem_attach _ _, rfl⟩)]
      rw [Finset.sum_map]
      have hcon :
          (∑ z ∈ S.attach, F (eQ ⟨q, ⟨z.1, ((Set.Finite.mem_toFinset _).mp z.2).1⟩⟩)) =
          ∑ z ∈ S.attach, (fun w : R.X => if h : R.rel q.1.2 w then F (eQ ⟨q, ⟨w, h⟩⟩) else 0) z.1 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hrel : R.rel q.1.2 z.1 := ((Set.Finite.mem_toFinset _).mp z.2).1
        simp [hrel]
      exact hcon.trans (Finset.sum_attach S (fun w : R.X =>
        if h : R.rel q.1.2 w then F (eQ ⟨q, ⟨w, h⟩⟩) else 0))
    rw [hfin_sum]
    have hsub_star :
        (∑ z ∈ (bPlus.finite_right_fiber q.1.2).toFinset,
          if hxz : R.rel q.1.1 z then if hzy : R.rel z q.1.2 then
            η ⟨(q.1.1, z), hxz⟩ * bPlus.toFun ⟨(z, q.1.2), hzy⟩ *
              (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzy⟩ : ℂ)
          else 0 else 0) =
        ∑ z ∈ (b.finite_left_fiber q.1.2).toFinset,
          if hxz : R.rel q.1.1 z then if hzy : R.rel z q.1.2 then
            η ⟨(q.1.1, z), hxz⟩ * bPlus.toFun ⟨(z, q.1.2), hzy⟩ *
              (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzy⟩ : ℂ)
          else 0 else 0 := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hne⟩
        refine ⟨R.equiv.symm h, fun h0 => hne ?_⟩
        simp [bPlus, TwistedRelationKernel.rightInvolution_apply, h0]
      · rintro ⟨h, hne⟩
        refine ⟨R.equiv.symm h, fun h0 => hne ?_⟩
        simp only [bPlus, TwistedRelationKernel.rightInvolution_apply, mul_eq_zero,
          map_eq_zero, Complex.ofReal_eq_zero] at h0
        rcases h0 with (hc | hb0) | hd0
        · exact absurd hc (Circle.coe_ne_zero _)
        · exact hb0
        · exact absurd hd0 (D.pos _).ne'
    rw [hsub_star, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hqz : R.rel q.1.2 z
    · have hzq : R.rel z q.1.2 := R.equiv.symm hqz
      have hxz : R.rel q.1.1 z := R.equiv.trans q.2 hqz
      simp only [hqz, hzq, hxz, ↓reduceDIte, bPlus, TwistedRelationKernel.rightInvolution_apply,
        F, eQ]
      simp only [Complex.star_def, star_mul, map_mul, Complex.conj_ofReal]
      have hrat : R.μ.real {q.1.2} * D.toFun ⟨(z, q.1.2), hzq⟩ = R.μ.real {z} := by
        rw [mul_comm, ← D.eq_ratio_of_discrete R ⟨(z, q.1.2), hzq⟩]
      have hcoc := congrArg (fun u : Circle => (u : ℂ))
        (σ.right_adjoint_cocycle q.2 hqz)
      simp only [Circle.coe_mul] at hcoc
      have hc_id :
          (σ.toFun ⟨(z, q.1.2, z), hzq, hqz⟩ : ℂ) *
            star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ) =
          (σ.toFun ⟨(q.1.1, q.1.2, z), q.2, hqz⟩ : ℂ) := by
        have hunit :
            (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ) *
              star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ) = 1 := by
          rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
            Circle.coe_one]
        calc
          (σ.toFun ⟨(z, q.1.2, z), hzq, hqz⟩ : ℂ) *
              star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ)
            = ((σ.toFun ⟨(q.1.1, q.1.2, z), q.2, hqz⟩ : ℂ) *
                (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ)) *
                star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ) := by rw [← hcoc]
          _ = (σ.toFun ⟨(q.1.1, q.1.2, z), q.2, hqz⟩ : ℂ) *
                ((σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ) *
                  star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ)) := by ring
          _ = (σ.toFun ⟨(q.1.1, q.1.2, z), q.2, hqz⟩ : ℂ) := by rw [hunit, mul_one]
      calc
        _ = (R.μ.real {q.1.2} * (D.toFun ⟨(z, q.1.2), hzq⟩ : ℂ)) *
              (star (η ⟨(q.1.1, z), hxz⟩) * (ξ q * b.toFun ⟨(q.1.2, z), hqz⟩ *
                ((σ.toFun ⟨(z, q.1.2, z), hzq, hqz⟩ : ℂ) *
                  star (σ.toFun ⟨(q.1.1, z, q.1.2), hxz, hzq⟩ : ℂ)))) := by
              simp only [Complex.star_def, starRingEnd_self_apply]
              ring
        _ = (R.μ.real {z} : ℂ) *
              (star (η ⟨(q.1.1, z), hxz⟩) * (ξ q * b.toFun ⟨(q.1.2, z), hqz⟩ *
                (σ.toFun ⟨(q.1.1, q.1.2, z), q.2, hqz⟩ : ℂ))) := by
              have hratC : (R.μ.real {q.1.2} : ℂ) * (D.toFun ⟨(z, q.1.2), hzq⟩ : ℂ) =
                  (R.μ.real {z} : ℂ) := by exact_mod_cast hrat
              rw [hratC, hc_id]
    · have hzq : ¬ R.rel z q.1.2 := fun h => hqz (R.equiv.symm h)
      simp [hqz, hzq]
  have hRHS_eq :
      (∑' p : RelPair R.rel, R.μ.real {p.1.2} * (star (η p) * rightActionFun R σ b ξ p)) =
      ∑' t : RelTriple R.rel, F t := by
    have hsig := (hF_summable.comp_injective eR.injective).tsum_sigma' fun p =>
      (hF_summable.comp_injective eR.injective).sigma_factor p
    dsimp only [Function.comp_def] at hsig
    rw [← Equiv.tsum_eq eR, hsig]
    refine tsum_congr fun p => ?_
    rw [rightActionFun_eq_sum]
    have hfin_sum :
        (∑' y : {y : R.X // R.rel y p.1.2}, F (eR ⟨p, y⟩)) =
        ∑ y ∈ (b.finite_right_fiber p.1.2).toFinset,
          if h : R.rel y p.1.2 then F (eR ⟨p, ⟨y, h⟩⟩) else 0 := by
      let S : Finset R.X := (b.finite_right_fiber p.1.2).toFinset
      let emb : ↥S ↪ {y : R.X // R.rel y p.1.2} :=
        ⟨fun y => ⟨y.1, ((Set.Finite.mem_toFinset _).mp y.2).1⟩,
          fun a1 b1 hab => by
            rcases a1 with ⟨x1, hx1⟩; rcases b1 with ⟨x2, hx2⟩
            simp only [Subtype.mk.injEq] at hab ⊢; exact hab⟩
      let Ssub : Finset {y : R.X // R.rel y p.1.2} := S.attach.map emb
      rw [tsum_eq_sum (s := Ssub) fun y hy => by
        by_contra hne
        have hb0 : b.toFun ⟨(y.1, p.1.2), y.2⟩ ≠ 0 := fun h0 => hne (by simp [F, eR, h0])
        have hymem : y.1 ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨y.2, hb0⟩
        exact hy (Finset.mem_map.mpr ⟨⟨y.1, hymem⟩, Finset.mem_attach _ _, rfl⟩)]
      rw [Finset.sum_map]
      have hcon :
          (∑ y ∈ S.attach, F (eR ⟨p, ⟨y.1, ((Set.Finite.mem_toFinset _).mp y.2).1⟩⟩)) =
          ∑ y ∈ S.attach, (fun z : R.X => if h : R.rel z p.1.2 then F (eR ⟨p, ⟨z, h⟩⟩) else 0) y.1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrel : R.rel y.1 p.1.2 := ((Set.Finite.mem_toFinset _).mp y.2).1
        simp [hrel]
      exact hcon.trans (Finset.sum_attach S (fun z : R.X =>
        if h : R.rel z p.1.2 then F (eR ⟨p, ⟨z, h⟩⟩) else 0))
    rw [hfin_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyz : R.rel y p.1.2
    · have hxy : R.rel p.1.1 y := R.equiv.trans p.2 (R.equiv.symm hyz)
      simp only [hxy, hyz, ↓reduceDIte, F, eR, Equiv.coe_fn_mk]
    · simp [hyz]
  rw [hLHS_eq, hRHS_eq]

/-- Commutativity `L_a R_b = R_b L_a` of the Feldman–Moore II left and right regular
representations on `L^2(R, ν_r)` from the 2-cocycle identity. -/
theorem leftRegularOp_comm_rightRegularOp (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (a b : TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C) :
    leftRegularOp R σ a * rightRegularOp R σ D b hC0 hDbound =
      rightRegularOp R σ D b hC0 hDbound * leftRegularOp R σ a := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  have hae_pos := ae_nuR_pos_second R
  filter_upwards [leftRegularOp_apply_ae R σ a (rightRegularOp R σ D b hC0 hDbound ξ),
    rightRegularOp_apply_ae R σ D b hC0 hDbound (leftRegularOp R σ a ξ), hae_pos] with
    p hpL hpR hpos
  change (leftRegularOp R σ a (rightRegularOp R σ D b hC0 hDbound ξ) : RelPair R.rel → ℂ) p =
    (rightRegularOp R σ D b hC0 hDbound (leftRegularOp R σ a ξ) : RelPair R.rel → ℂ) p
  rw [hpL, hpR]
  let Sa : Finset R.X := (a.finite_left_fiber p.1.1).toFinset
  let Sb : Finset R.X := (b.finite_right_fiber p.1.2).toFinset
  have hL :
      leftActionFun R σ a (rightRegularOp R σ D b hC0 hDbound ξ) p =
        ∑ y ∈ Sa, ∑ w ∈ Sb,
          if hxy : R.rel p.1.1 y then if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, w), hyw⟩ * b.toFun ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, R.equiv.trans hyw hwz⟩ : ℂ)
          else 0 else 0 else 0 := by
    rw [leftActionFun_eq_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · simp only [hxy, hyz, ↓reduceDIte]
        rw [rightRegularOp_apply_of_pos R σ D b hC0 hDbound ξ (p := ⟨(y, p.1.2), hyz⟩) hpos,
          rightActionFun_eq_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hyw : R.rel y w
        · by_cases hwz : R.rel w p.1.2
          · simp only [hyw, hwz, ↓reduceDIte]
            ring
          · simp [hyw, hwz]
        · simp [hyw]
      · simp only [hxy, hyz, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun w _ => by
          by_cases hyw : R.rel y w
          · by_cases hwz : R.rel w p.1.2
            · exact absurd (R.equiv.trans hyw hwz) hyz
            · simp [hyw, hwz]
          · simp [hyw]
    · simp [hxy]
  have hR :
      rightActionFun R σ b (leftRegularOp R σ a ξ) p =
        ∑ w ∈ Sb, ∑ y ∈ Sa,
          if hxy : R.rel p.1.1 y then if hyw : R.rel y w then if hwz : R.rel w p.1.2 then
            a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, w), hyw⟩ * b.toFun ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(p.1.1, y, w), hxy, hyw⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, w, p.1.2), R.equiv.trans hxy hyw, hwz⟩ : ℂ)
          else 0 else 0 else 0 := by
    rw [rightActionFun_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hxw : R.rel p.1.1 w
    · by_cases hwz : R.rel w p.1.2
      · have hwpos : R.μ {w} ≠ 0 := by
          intro hw0
          have hratio := D.eq_ratio_ennreal R ⟨(w, p.1.2), hwz⟩
          rw [hw0] at hratio
          rcases mul_eq_zero.mp hratio.symm with hd0 | hp0
          · exact (ENNReal.ofReal_pos.mpr (D.pos _)).ne' hd0
          · exact hpos hp0
        simp only [hxw, hwz, ↓reduceDIte]
        rw [leftRegularOp_apply_of_pos R σ a ξ (p := ⟨(p.1.1, w), hxw⟩) hwpos,
          leftActionFun_eq_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : R.rel p.1.1 y
        · by_cases hyw : R.rel y w
          · simp only [hxy, hyw, ↓reduceDIte]
            ring
          · simp [hxy, hyw]
        · simp [hxy]
      · simp only [hxw, hwz, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun y _ => by simp
    · simp only [hxw, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun y _ => by
        by_cases hxy : R.rel p.1.1 y
        · by_cases hyw : R.rel y w
          · exact absurd (R.equiv.trans hxy hyw) hxw
          · simp [hxy, hyw]
        · simp [hxy]
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyw : R.rel y w
    · by_cases hwz : R.rel w p.1.2
      · simp only [hxy, hyw, hwz, ↓reduceDIte]
        have hc := congrArg (fun u : Circle => (u : ℂ))
          (σ.cocycle_identity p.1.1 y w p.1.2 hxy hyw hwz)
        simp only [Circle.coe_mul] at hc
        calc
          a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, w), hyw⟩ * b.toFun ⟨(w, p.1.2), hwz⟩ *
              (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ) *
              (σ.toFun ⟨(p.1.1, y, p.1.2), hxy, R.equiv.trans hyw hwz⟩ : ℂ)
            = a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, w), hyw⟩ * b.toFun ⟨(w, p.1.2), hwz⟩ *
                ((σ.toFun ⟨(p.1.1, y, p.1.2), hxy, R.equiv.trans hyw hwz⟩ : ℂ) *
                  (σ.toFun ⟨(y, w, p.1.2), hyw, hwz⟩ : ℂ)) := by ring
          _ = a.toFun ⟨(p.1.1, y), hxy⟩ * ξ ⟨(y, w), hyw⟩ * b.toFun ⟨(w, p.1.2), hwz⟩ *
                ((σ.toFun ⟨(p.1.1, y, w), hxy, hyw⟩ : ℂ) *
                  (σ.toFun ⟨(p.1.1, w, p.1.2), R.equiv.trans hxy hyw, hwz⟩ : ℂ)) := by rw [hc]
          _ = _ := by ring
      · simp [hxy, hyw, hwz]
    · simp [hxy, hyw]
  · simp [hxy]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
/-- Second-coordinate projection `(x, z) ↦ z` is quasi-measure-preserving from `R.νR` to `R.μ`. -/
theorem sndQuasiMeasurePreserving :
    QuasiMeasurePreserving (fun p : RelPair R.rel => p.1.2) R.νR R.μ where
  aemeasurable := (measurable_snd.comp measurable_subtype_coe).aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
    rw [Measure.map_apply (by fun_prop : Measurable (fun p : RelPair R.rel => p.1.2)) hs]
    rw [R.νR_apply ((fun p : RelPair R.rel => p.1.2) ⁻¹' s)
      (by exact hs.preimage (by fun_prop : Measurable (fun p : RelPair R.rel => p.1.2)))]
    have hzero : (fun z : R.X => ∑' x : {x : R.X // R.rel x z},
        ((fun p : RelPair R.rel => p.1.2) ⁻¹' s).indicator (1 : RelPair R.rel → ℝ≥0∞)
          ⟨(x.1, z), x.2⟩) =ᵐ[R.μ] 0 := by
      have hae : ∀ᵐ z ∂ R.μ, z ∉ s := ae_iff.mpr (by simpa using hμs)
      filter_upwards [hae] with z hz
      have h1 : ∀ x : {x : R.X // R.rel x z},
          ((fun p : RelPair R.rel => p.1.2) ⁻¹' s).indicator (1 : RelPair R.rel → ℝ≥0∞)
            ⟨(x.1, z), x.2⟩ = 0 := fun x => Set.indicator_of_notMem (by simpa using hz) _
      simp [h1]
    simp [lintegral_congr_ae hzero]

/-- Pullback of `g ∈ L^∞(R.X, R.μ)` along `(x, z) ↦ z`. -/
def pullbackSndLinfty
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc
      (RelPair R.rel) R.νR :=
  let h : RelPair R.rel →ₘ[R.νR] ℂ :=
    (g : R.X →ₘ[R.μ] ℂ).compQuasiMeasurePreserving
      (fun p : RelPair R.rel => p.1.2) (sndQuasiMeasurePreserving R)
  ⟨h, by
    change eLpNorm h ∞ R.νR < ∞
    rw [eLpNorm_exponent_top h.aestronglyMeasurable]
    have hg_ae : ∀ᵐ z ∂ R.μ, ‖(g : R.X → ℂ) z‖ₑ ≤ eLpNorm (g : R.X → ℂ) ∞ R.μ :=
      (enorm_ae_le_eLpNormEssSup (g : R.X → ℂ) R.μ).mono fun _ hz =>
        hz.trans eLpNormEssSup_le_eLpNorm_top
    have hcomp_ae := (sndQuasiMeasurePreserving R).tendsto_ae.eventually hg_ae
    refine (eLpNormEssSup_le_of_ae_enorm_bound ?_).trans_lt (Lp.eLpNorm_lt_top g)
    filter_upwards [AEEqFun.coeFn_compQuasiMeasurePreserving (g : R.X →ₘ[R.μ] ℂ)
      (sndQuasiMeasurePreserving R), hcomp_ae] with p hp1 hp2
    change ‖h p‖ₑ ≤ eLpNorm (g : R.X → ℂ) ∞ R.μ
    rw [hp1]
    exact hp2⟩

omit [Countable R.X] [MeasurableSingletonClass R.X] in
theorem pullbackSndLinfty_coeFn
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    (pullbackSndLinfty R g : RelPair R.rel → ℂ) =ᵐ[R.νR] fun p => g p.1.2 :=
  AEEqFun.coeFn_compQuasiMeasurePreserving (g : R.X →ₘ[R.μ] ℂ) (sndQuasiMeasurePreserving R)

/-- Right diagonal multiplication operator `(R_g ξ)(x, z) = g(z) ξ(x, z)` on `L^2(R, ν_r)`. -/
def rightDiagMulOp
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    L2R R →L[ℂ] L2R R :=
  InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp (pullbackSndLinfty R g)

omit [Countable R.X] [MeasurableSingletonClass R.X] in
theorem rightDiagMulOp_apply_ae
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
    (ξ : L2R R) :
    (rightDiagMulOp R g ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] fun p => g p.1.2 * ξ p := by
  filter_upwards [InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp_apply_ae
    (pullbackSndLinfty R g) ξ, pullbackSndLinfty_coeFn R g] with p hp1 hp2
  change ((InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.mulOp
    (pullbackSndLinfty R g)) ξ) p = g p.1.2 * ξ p
  rw [hp1, hp2]

theorem leftRegularOp_comm_rightDiagMulOp (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R)
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    leftRegularOp R σ a * rightDiagMulOp R g =
      rightDiagMulOp R g * leftRegularOp R σ a := by
  have _ : Countable (RelPair R.rel) := countable_relPair R
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  have hae_pos := ae_nuR_pos_second R
  filter_upwards [leftRegularOp_apply_ae R σ a (rightDiagMulOp R g ξ),
    rightDiagMulOp_apply_ae R g (leftRegularOp R σ a ξ), hae_pos] with p hpL hpR hpos
  change (leftRegularOp R σ a (rightDiagMulOp R g ξ) : RelPair R.rel → ℂ) p =
    (rightDiagMulOp R g (leftRegularOp R σ a ξ) : RelPair R.rel → ℂ) p
  rw [hpL, hpR, leftRegularOp_apply_of_pos R σ a ξ hpos, leftActionFun_eq_sum,
    leftActionFun_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : R.rel p.1.1 y
  · by_cases hyz : R.rel y p.1.2
    · have hqg : (rightDiagMulOp R g ξ : RelPair R.rel → ℂ) ⟨(y, p.1.2), hyz⟩ =
          g p.1.2 * ξ ⟨(y, p.1.2), hyz⟩ :=
        ae_nuR_of_pos R (rightDiagMulOp_apply_ae R g ξ) hpos
      simp only [hxy, hyz, ↓reduceDIte, hqg]
      ring
    · simp [hxy, hyz]
  · simp [hxy]

/-- Single-pair elementary kernel `e_{(x, y)}` supported on `{⟨(x, y), hxy⟩}`. -/
def singlePairKernel (x y : R.X) (_hxy : R.rel x y) : TwistedRelationKernel R :=
  TwistedRelationKernel.mk
    (fun p => if p.1 = (x, y) then 1 else 0)
    ⟨1, zero_le_one, fun p => by split_ifs <;> norm_num⟩
    (fun _u => by
      refine (Set.finite_singleton y).subset fun v ⟨_, hv⟩ => ?_
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply hv
      simp [hne])
    (fun _v => by
      refine (Set.finite_singleton x).subset fun u ⟨_, hu⟩ => ?_
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply hu
      simp [hne])
    ⟨1, fun _u => by
      refine (Finset.card_le_card (t := {y}) fun v hv => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hv
      rcases hv with ⟨_, hv⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hv (by simp [hne])⟩
    ⟨1, fun _v => by
      refine (Finset.card_le_card (t := {x}) fun u hu => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hu
      rcases hu with ⟨_, hu⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hu (by simp [hne])⟩

omit [Countable R.X] [MeasurableSingletonClass R.X] in
theorem singlePairKernel_apply (x y : R.X) (hxy : R.rel x y) (p : RelPair R.rel) :
    (singlePairKernel R x y hxy).toFun p = if p.1 = (x, y) then 1 else 0 := rfl

/-- Elementary right-shift operator `R_{e_{w, z}}` for `(w, z) ∈ R`. -/
noncomputable def rightElementaryOp (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (w z : R.X) (hwz : R.rel w z) :
    L2R R →L[ℂ] L2R R :=
  rightRegularOp R σ D (singlePairKernel R w z hwz)
    (C := D.toFun ⟨(z, w), R.equiv.symm hwz⟩) (D.pos _).le fun p hp => by
      simp only [singlePairKernel_apply] at hp
      have hp1 : p.1.2 = w ∧ p.1.1 = z := by
        by_contra hne
        exact hp (by simp [Prod.ext_iff, hne])
      have hp_eq : p = ⟨(z, w), R.equiv.symm hwz⟩ := by
        apply Subtype.ext
        exact Prod.ext hp1.2 hp1.1
      rw [hp_eq]

/-- Elementary left-shift operator `L_{e_{x, y}}` for `(x, y) ∈ R`. -/
noncomputable def leftElementaryOp (σ : NormalizedGroupoidTwoCocycle R)
    (x y : R.X) (hxy : R.rel x y) : L2R R →L[ℂ] L2R R :=
  leftRegularOp R σ (singlePairKernel R x y hxy)

theorem leftRegularOp_comm_rightElementaryOp (σ : NormalizedGroupoidTwoCocycle R)
    (D : RadonNikodymOneCocycle R) (a : TwistedRelationKernel R) (w z : R.X) (hwz : R.rel w z) :
    leftRegularOp R σ a * rightElementaryOp R σ D w z hwz =
      rightElementaryOp R σ D w z hwz * leftRegularOp R σ a :=
  leftRegularOp_comm_rightRegularOp R σ D a (singlePairKernel R w z hwz) (D.pos _).le _

/-- Feldman–Moore von Neumann algebra `M = L(R, σ)''` generated by the left regular
representation `leftRegularRep R σ` on `L^2(R, ν_r)`. -/
noncomputable def feldmanMooreVonNeumannAlgebra
    (σ : NormalizedGroupoidTwoCocycle R) : VonNeumannAlgebra (L2R R) :=
  doubleCommutantVNA (L2R R) (Set.range (leftRegularRep R σ))

theorem leftRegularRep_mem_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedConvolutionAlgebra R σ) :
    leftRegularRep R σ a ∈ feldmanMooreVonNeumannAlgebra R σ :=
  mem_doubleCommutantVNA_of_mem ⟨a, rfl⟩

theorem leftRegularOp_mem_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R)
    (a : TwistedRelationKernel R) :
    leftRegularOp R σ a ∈ feldmanMooreVonNeumannAlgebra R σ :=
  leftRegularRep_mem_feldmanMoore R σ (TwistedConvolutionAlgebra.mk a)

end RightRegular

end CountableDiscreteRepresentation

/-! =========================================================================
    6. Diagonal Cartan MASA, Ergodicity/Factors, Conditional Expectation,
       Modular Theory, Classification Package, and Gate Separations
    ========================================================================= -/

section CartanAndModular

open scoped ComplexInnerProductSpace ENNReal

/-- If every generator in `S` belongs to a von Neumann algebra `V`, then `S'' ≤ V`. -/
theorem doubleCommutantVNA_le_of_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Set (H →L[ℂ] H)) (V : VonNeumannAlgebra H)
    (hSV : S ⊆ (V : Set (H →L[ℂ] H))) :
    doubleCommutantVNA H S ≤ V := by
  intro T hT
  have hmem : T ∈ V.commutant.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro z hz
    have hz_S : z ∈ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) := by
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      intro s hs
      rw [VonNeumannAlgebra.mem_commutant_iff] at hz
      exact ⟨hz s (hSV hs), hz (star s) (star_mem (hSV hs))⟩
    have hT' : T ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) := hT
    rw [StarSubalgebra.mem_centralizer_iff] at hT'
    exact (hT' z hz_S).1
  rwa [VonNeumannAlgebra.commutant_commutant] at hmem

/-- The diagonal Cartan subalgebra `A = { M_f : f ∈ L^∞(X, μ) }''` inside `B(L^2(R, ν_r))`. -/
noncomputable def diagonalCartanSubalgebra (R : CountableMeasuredEquivRelation.{u}) :
    VonNeumannAlgebra (L2R R) :=
  doubleCommutantVNA (L2R R) (Set.range (diagMulOp R))

theorem diagMulOp_mem_diagonalCartan (R : CountableMeasuredEquivRelation.{u})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagMulOp R f ∈ diagonalCartanSubalgebra R :=
  mem_doubleCommutantVNA_of_mem ⟨f, rfl⟩

/-- `diagonalCartanSubalgebra R` is abelian (`A * B = B * A` for all `A, B ∈ A`). -/
theorem diagonalCartanSubalgebra_abelian (R : CountableMeasuredEquivRelation.{u}) :
    ∀ A ∈ diagonalCartanSubalgebra R, ∀ B ∈ diagonalCartanSubalgebra R, A * B = B * A := by
  have hle : diagonalCartanSubalgebra R ≤ (diagonalCartanSubalgebra R).commutant := by
    refine doubleCommutantVNA_le_of_subset (Set.range (diagMulOp R))
      (diagonalCartanSubalgebra R).commutant ?_
    rintro _ ⟨f, rfl⟩
    rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
    intro B hB
    have hdiag_in_cent : diagMulOp R f ∈
        (StarSubalgebra.centralizer ℂ (Set.range (diagMulOp R)) : Set (L2R R →L[ℂ] L2R R)) := by
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨g, rfl⟩
      refine ⟨diagMulOp_comm R g f, ?_⟩
      rw [diagMulOp_star]
      exact diagMulOp_comm R (star g) f
    have hB' : B ∈ StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range (diagMulOp R)) : Set (L2R R →L[ℂ] L2R R)) := hB
    rw [StarSubalgebra.mem_centralizer_iff] at hB'
    exact (hB' (diagMulOp R f) hdiag_in_cent).1.symm
  intro A hA B hB
  have hBc := hle hB
  rw [VonNeumannAlgebra.mem_commutant_iff] at hBc
  exact hBc A hA

section DiscreteCartanTheory

open scoped Classical

variable (R : CountableMeasuredEquivRelation.{u})
variable [Countable R.X] [MeasurableSingletonClass R.X]

omit [MeasurableSingletonClass R.X] in
private lemma countable_relPair_cartan : Countable (RelPair R.rel) := Subtype.countable

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma mu_singleton_lt_top_cartan (x : R.X) : R.μ {x} < ∞ := by
  have hx : x ∈ ⋃ n : ℕ, spanningSets R.μ n := by
    rw [iUnion_spanningSets]; exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact (measure_mono (Set.singleton_subset_iff.mpr hn)).trans_lt (measure_spanningSets_lt_top R.μ n)

private lemma ae_nuR_pos_first : ∀ᵐ p : RelPair R.rel ∂ R.νR, R.μ {p.1.1} ≠ 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [ae_iff]
  have hset : {p : RelPair R.rel | ¬ R.μ {p.1.1} ≠ 0} =
      (fun p : RelPair R.rel => p.1.1) ⁻¹' {x : R.X | R.μ {x} = 0} := by
    ext p
    simp
  rw [hset]
  have hμ0 : R.μ {x : R.X | R.μ {x} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {x : R.X | R.μ {x} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun x hx => hx
  have hmap := (fstQuasiMeasurePreserving R).absolutelyContinuous hμ0
  rw [Measure.map_apply (by fun_prop : Measurable (fun p : RelPair R.rel => p.1.1))
    MeasurableSet.of_discrete] at hmap
  exact hmap

private lemma ae_nuR_pos_second_cartan : ∀ᵐ p : RelPair R.rel ∂ R.νR, R.μ {p.1.2} ≠ 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [ae_iff]
  have hset : {p : RelPair R.rel | ¬ R.μ {p.1.2} ≠ 0} =
      (fun p : RelPair R.rel => p.1.2) ⁻¹' {z : R.X | R.μ {z} = 0} := by
    ext p
    simp
  rw [hset]
  have hμ0 : R.μ {z : R.X | R.μ {z} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {z : R.X | R.μ {z} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun z hz => hz
  have hmap := (sndQuasiMeasurePreserving R).absolutelyContinuous hμ0
  rw [Measure.map_apply (by fun_prop : Measurable (fun p : RelPair R.rel => p.1.2))
    MeasurableSet.of_discrete] at hmap
  exact hmap

/-- Construct an `L^∞(R.X, R.μ)` element from a pointwise bounded function on discrete `R.X`. -/
noncomputable def linftyOfBound (g : R.X → ℂ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ :=
  (memLp_top_of_bound (measurable_of_countable g).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).toLp g

theorem linftyOfBound_ae (g : R.X → ℂ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (linftyOfBound R g C hC : R.X → ℂ) =ᵐ[R.μ] g :=
  MemLp.coeFn_toLp (memLp_top_of_bound (measurable_of_countable g).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC))

theorem linftyOfBound_apply_of_pos (hμ_pos : ∀ x : R.X, 0 < R.μ {x})
    (g : R.X → ℂ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (x : R.X) :
    (linftyOfBound R g C hC : R.X → ℂ) x = g x := by
  by_contra hne
  have hbad : R.μ {y : R.X | ¬ (linftyOfBound R g C hC : R.X → ℂ) y = g y} = 0 :=
    ae_iff.mp (linftyOfBound_ae R g C hC)
  exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)

/-- Diagonal indicator in `L^∞(R.X, R.μ)` supported on `{x}`. -/
noncomputable def indLinfty (x : R.X) :
    InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ :=
  linftyOfBound R (fun y => if y = x then (1 : ℂ) else 0) 1 fun y => by
    split_ifs <;> norm_num

theorem indLinfty_apply_of_pos (hμ_pos : ∀ y : R.X, 0 < R.μ {y}) (x y : R.X) :
    (indLinfty R x : R.X → ℂ) y = if y = x then 1 else 0 :=
  linftyOfBound_apply_of_pos R hμ_pos _ 1 _ y

/-- Diagonal relation kernel representing `f ∈ L^∞(X, μ)` in `TwistedRelationKernel R`. -/
noncomputable def diagKernel
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    TwistedRelationKernel R :=
  TwistedRelationKernel.mk
    (fun p => if p.1.1 = p.1.2 then if R.μ {p.1.1} = 0 then 0 else f p.1.1 else 0)
    (by
      refine ⟨(eLpNorm (f : R.X → ℂ) ∞ R.μ).toReal, ENNReal.toReal_nonneg, fun p => ?_⟩
      split_ifs with heq hμ0
      · simp [ENNReal.toReal_nonneg]
      · have hae : ∀ᵐ x ∂ R.μ, ‖(f : R.X → ℂ) x‖ₑ ≤ eLpNorm (f : R.X → ℂ) ∞ R.μ :=
          (enorm_ae_le_eLpNormEssSup (f : R.X → ℂ) R.μ).mono fun _ hz =>
            hz.trans eLpNormEssSup_le_eLpNorm_top
        have hbad0 : R.μ {x : R.X | ¬ ‖(f : R.X → ℂ) x‖ₑ ≤ eLpNorm (f : R.X → ℂ) ∞ R.μ} = 0 :=
          ae_iff.mp hae
        have hx : ‖(f : R.X → ℂ) p.1.1‖ₑ ≤ eLpNorm (f : R.X → ℂ) ∞ R.μ := by
          by_contra hnot
          exact hμ0 (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hbad0)
        have hlt : eLpNorm (f : R.X → ℂ) ∞ R.μ ≠ ∞ := (Lp.eLpNorm_lt_top f).ne
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
          ENNReal.ofReal_toReal hlt]
        exact hx
      · simp [ENNReal.toReal_nonneg])
    (fun x => by
      refine (Set.finite_singleton x).subset fun y ⟨_, hy⟩ => ?_
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact hy (by simp [Ne.symm hne]))
    (fun y => by
      refine (Set.finite_singleton y).subset fun x ⟨_, hx⟩ => ?_
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact hx (by simp [hne]))
    ⟨1, fun x => by
      refine (Finset.card_le_card (t := {x}) fun y hy => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hy
      rcases hy with ⟨_, hy⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hy (by simp [Ne.symm hne])⟩
    ⟨1, fun y => by
      refine (Finset.card_le_card (t := {y}) fun x hx => ?_).trans (by simp)
      rw [Set.Finite.mem_toFinset] at hx
      rcases hx with ⟨_, hx⟩
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hx (by simp [hne])⟩

/-- Every `diagMulOp R f` equals `leftRegularOp R σ (diagKernel R f)` in `B(L^2(R, ν_r))`. -/
theorem leftRegularOp_diagKernel_eq_diagMulOp (σ : NormalizedGroupoidTwoCocycle R)
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    leftRegularOp R σ (diagKernel R f) = diagMulOp R f := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [leftRegularOp_apply_ae R σ (diagKernel R f) ξ,
    diagMulOp_apply_ae R f ξ, ae_nuR_pos_first R] with p hpL hpD hpos1
  change (leftRegularOp R σ (diagKernel R f) ξ : RelPair R.rel → ℂ) p =
    (diagMulOp R f ξ : RelPair R.rel → ℂ) p
  rw [hpL, hpD]
  dsimp only [leftActionFun]
  rw [tsum_eq_single p.1.1]
  · simp only [R.equiv.refl p.1.1, p.2, ↓reduceDIte, diagKernel, TwistedRelationKernel.toFun,
      TwistedRelationKernel.mk, hpos1, ↓reduceIte, σ.norm_left p.1.1 p.1.2 p.2, Circle.coe_one,
      mul_one]
  · intro y hy
    by_cases hxy : R.rel p.1.1 y
    · by_cases hyz : R.rel y p.1.2
      · simp [hxy, hyz, diagKernel, TwistedRelationKernel.toFun, TwistedRelationKernel.mk, hy.symm]
      · simp [hxy, hyz]
    · simp [hxy]

theorem diagMulOp_mem_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R)
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagMulOp R f ∈ feldmanMooreVonNeumannAlgebra R σ := by
  rw [← leftRegularOp_diagKernel_eq_diagMulOp R σ f]
  exact leftRegularOp_mem_feldmanMoore R σ (diagKernel R f)

/-- Fundamental inclusion `A ≤ W*(R, σ)` of the diagonal Cartan algebra into the
Feldman–Moore von Neumann algebra. -/
theorem diagonalCartanSubalgebra_le_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R) :
    diagonalCartanSubalgebra R ≤ feldmanMooreVonNeumannAlgebra R σ := by
  refine doubleCommutantVNA_le_of_subset (Set.range (diagMulOp R))
    (feldmanMooreVonNeumannAlgebra R σ) ?_
  rintro _ ⟨f, rfl⟩
  exact diagMulOp_mem_feldmanMoore R σ f

private lemma eq_of_ae_nuR_of_pos (hμ_pos : ∀ x : R.X, 0 < R.μ {x})
    {f g : RelPair R.rel → ℂ} (h : f =ᵐ[R.νR] g) (p : RelPair R.rel) : f p = g p := by
  by_contra hne
  have hbad : R.νR {q : RelPair R.rel | ¬ f q = g q} = 0 := ae_iff.mp h
  have hp_pos : 0 < R.νR {p} := by
    have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
    rw [R.νR_apply {p} (measurableSet_singleton p)]
    have hfun : (fun z : R.X => ∑' x : {x : R.X // R.rel x z},
        ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x.1, z), x.2⟩) =
        ({p.1.2} : Set R.X).indicator 1 := by
      ext z
      by_cases hz : z = p.1.2
      · subst hz
        simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
        rw [tsum_eq_single (⟨p.1.1, p.2⟩ : {x : R.X // R.rel x p.1.2})]
        · simp
        · intro x hx
          have hne_x : (⟨(x.1, p.1.2), x.2⟩ : RelPair R.rel) ≠ p := by
            intro heq
            exact hx (Subtype.ext (congrArg (fun q : RelPair R.rel => q.1.1) heq))
          simp [hne_x]
      · simp only [Set.indicator_of_notMem (by simp [hz] : z ∉ ({p.1.2} : Set R.X))]
        exact ENNReal.tsum_eq_zero.mpr fun x => by
          have hne_z : (⟨(x.1, z), x.2⟩ : RelPair R.rel) ≠ p := by
            intro heq
            exact hz (congrArg (fun q : RelPair R.rel => q.1.2) heq)
          simp [hne_z]
    rw [hfun, lintegral_indicator_one (measurableSet_singleton _)]
    exact hμ_pos p.1.2
  exact hp_pos.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)

private lemma nuR_singleton_cartan (p : RelPair R.rel) : R.νR {p} = R.μ {p.1.2} := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [R.νR_apply {p} (measurableSet_singleton p)]
  have hfun : (fun z : R.X => ∑' x : {x : R.X // R.rel x z},
      ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x.1, z), x.2⟩) =
      ({p.1.2} : Set R.X).indicator 1 := by
    ext z
    by_cases hz : z = p.1.2
    · subst hz
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      rw [tsum_eq_single (⟨p.1.1, p.2⟩ : {x : R.X // R.rel x p.1.2})]
      · simp
      · intro x hx
        have hne : (⟨(x.1, p.1.2), x.2⟩ : RelPair R.rel) ≠ p := by
          intro heq
          exact hx (Subtype.ext (congrArg (fun q : RelPair R.rel => q.1.1) heq))
        simp [hne]
    · simp only [Set.indicator_of_notMem (by simp [hz] : z ∉ ({p.1.2} : Set R.X))]
      exact ENNReal.tsum_eq_zero.mpr fun x => by
        have hne : (⟨(x.1, z), x.2⟩ : RelPair R.rel) ≠ p := by
          intro heq
          exact hz (congrArg (fun q : RelPair R.rel => q.1.2) heq)
        simp [hne]
  rw [hfun, lintegral_indicator_one (measurableSet_singleton _)]

private lemma nuL_singleton_cartan (p : RelPair R.rel) : R.νL {p} = R.μ {p.1.1} := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [R.νL_apply {p} (measurableSet_singleton p)]
  have hfun : (fun x : R.X => ∑' y : {y : R.X // R.rel x y},
      ({p} : Set (RelPair R.rel)).indicator (1 : RelPair R.rel → ℝ≥0∞) ⟨(x, y.1), y.2⟩) =
      ({p.1.1} : Set R.X).indicator 1 := by
    ext x
    by_cases hx : x = p.1.1
    · subst hx
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      rw [tsum_eq_single (⟨p.1.2, p.2⟩ : {y : R.X // R.rel p.1.1 y})]
      · simp
      · intro y hy
        have hne : (⟨(p.1.1, y.1), y.2⟩ : RelPair R.rel) ≠ p := by
          intro heq
          exact hy (Subtype.ext (congrArg (fun q : RelPair R.rel => q.1.2) heq))
        simp [hne]
    · simp only [Set.indicator_of_notMem (by simp [hx] : x ∉ ({p.1.1} : Set R.X))]
      exact ENNReal.tsum_eq_zero.mpr fun y => by
        have hne : (⟨(x, y.1), y.2⟩ : RelPair R.rel) ≠ p := by
          intro heq
          exact hx (congrArg (fun q : RelPair R.rel => q.1.1) heq)
        simp [hne]
  rw [hfun, lintegral_indicator_one (measurableSet_singleton _)]

/-- Explicit Radon–Nikodym 1-cocycle on any countable discrete `CountableMeasuredEquivRelation`
with positive singleton masses `∀ x, 0 < R.μ {x}`. -/
noncomputable def discreteRadonNikodymOneCocycle (hμ_pos : ∀ x : R.X, 0 < R.μ {x}) :
    RadonNikodymOneCocycle R :=
  RadonNikodymOneCocycle.mk
    (fun p => R.μ.real {p.1.1} / R.μ.real {p.1.2})
    (by
      have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
      exact measurable_of_countable _)
    (fun p => div_pos
      (ENNReal.toReal_pos (hμ_pos _).ne' (mu_singleton_lt_top_cartan R _).ne)
      (ENNReal.toReal_pos (hμ_pos _).ne' (mu_singleton_lt_top_cartan R _).ne))
    (fun x y z _ _ => by
      have hy : R.μ.real {y} ≠ 0 :=
        (ENNReal.toReal_pos (hμ_pos y).ne' (mu_singleton_lt_top_cartan R y).ne).ne'
      field_simp [hy])
    (by
      have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
      let f : RelPair R.rel → ℝ≥0∞ := fun p => ENNReal.ofReal (R.μ.real {p.1.1} / R.μ.real {p.1.2})
      have hf_meas : Measurable f := measurable_of_countable f
      have hwd : R.νR.withDensity f = R.νL := by
        ext s hs
        rw [withDensity_apply _ hs]
        have hsum_nuR :
            (∫⁻ p in s, f p ∂ R.νR) =
            ∑' p : RelPair R.rel, R.νR {p} * s.indicator f p := by
          have h1 : (∫⁻ p in s, f p ∂ R.νR) = ∫⁻ p : RelPair R.rel, s.indicator f p ∂ R.νR :=
            (lintegral_indicator hs f).symm
          rw [h1]
          have hsum_measure : R.νR = Measure.sum fun p : RelPair R.rel => R.νR {p} • Measure.dirac p := by
            ext t ht
            rw [Measure.sum_apply _ ht]
            have hsum_t : R.νR t = ∑' p : RelPair R.rel, R.νR {p} * t.indicator 1 p := by
              have hbi : t = ⋃ p ∈ t, ({p} : Set (RelPair R.rel)) := (Set.biUnion_of_singleton t).symm
              conv_lhs => rw [hbi]
              rw [measure_biUnion (Set.to_countable t) (fun a _ b _ hab => by simp [hab])
                (fun b _ => measurableSet_singleton b)]
              rw [tsum_subtype t fun p => R.νR {p}]
              refine tsum_congr fun p => ?_
              by_cases hp : p ∈ t <;> simp [hp]
            rw [hsum_t]
            refine tsum_congr fun p => ?_
            by_cases hp : p ∈ t <;> simp [hp, Measure.dirac_apply' _ ht]
          conv_lhs => rw [hsum_measure]
          rw [lintegral_sum_measure]
          refine tsum_congr fun p => ?_
          rw [lintegral_smul_measure, lintegral_dirac' _ (hf_meas.indicator hs), smul_eq_mul]
        have hsum_nuL :
            R.νL s = ∑' p : RelPair R.rel, R.νL {p} * s.indicator (1 : RelPair R.rel → ℝ≥0∞) p := by
          have hbi : s = ⋃ p ∈ s, ({p} : Set (RelPair R.rel)) := (Set.biUnion_of_singleton s).symm
          conv_lhs => rw [hbi]
          rw [measure_biUnion (Set.to_countable s) (fun a _ b _ hab => by simp [hab])
            (fun b _ => measurableSet_singleton b)]
          rw [tsum_subtype s fun p => R.νL {p}]
          refine tsum_congr fun p => ?_
          by_cases hp : p ∈ s <;> simp [hp]
        rw [hsum_nuR, hsum_nuL]
        refine tsum_congr fun p => ?_
        by_cases hp : p ∈ s
        · simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one, nuR_singleton_cartan,
            nuL_singleton_cartan, f, measureReal_def]
          have hp2_pos : 0 < (R.μ {p.1.2}).toReal :=
            ENNReal.toReal_pos (hμ_pos _).ne' (mu_singleton_lt_top_cartan R _).ne
          rw [ENNReal.ofReal_div_of_pos hp2_pos,
            ENNReal.ofReal_toReal (mu_singleton_lt_top_cartan R p.1.1).ne,
            ENNReal.ofReal_toReal (mu_singleton_lt_top_cartan R p.1.2).ne,
            mul_comm, ENNReal.div_mul_cancel (hμ_pos _).ne' (mu_singleton_lt_top_cartan R _).ne]
        · simp [hp]
      have hsf : SigmaFinite R.νR := by
        let _ : Encodable (RelPair R.rel) := Encodable.ofCountable _
        refine ⟨⟨⟨fun n => {p | Encodable.encode p = n}, fun _ => Set.mem_univ _, fun n => ?_, ?_⟩⟩⟩
        · by_cases hne : ({p : RelPair R.rel | Encodable.encode p = n}).Nonempty
          · rcases hne with ⟨p0, hp0⟩
            have hsub : {p : RelPair R.rel | Encodable.encode p = n} ⊆ {p0} := fun q hq =>
              Set.mem_singleton_iff.mpr (Encodable.encode_injective (hq.trans hp0.symm))
            refine (measure_mono hsub).trans_lt ?_
            rw [nuR_singleton_cartan]
            exact mu_singleton_lt_top_cartan R _
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
            exact ENNReal.zero_lt_top
        · ext p
          simp
      have hrn := @Measure.rnDeriv_withDensity _ _ R.νR hsf f hf_meas
      rw [hwd] at hrn
      filter_upwards [hrn] with p hp
      exact hp.symm)

private lemma basisVec_ae (p : RelPair R.rel) :
    (basisVec R p : RelPair R.rel → ℂ) =ᵐ[R.νR] fun q => if q = p then 1 else 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton p)
    (hμs := (nuR_singleton_lt_top R p).ne) (c := (1 : ℂ))] with q hq
  change (indicatorConstLp 2 (measurableSet_singleton p) (nuR_singleton_lt_top R p).ne (1 : ℂ) :
      RelPair R.rel → ℂ) q = if q = p then 1 else 0
  rw [hq]
  simp [Set.indicator_apply]

theorem diagMulOp_indLinfty_basisVec (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (x : R.X) (p : RelPair R.rel) :
    diagMulOp R (indLinfty R x) (basisVec R p) =
      if p.1.1 = x then basisVec R p else 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  have h1 := diagMulOp_apply_ae R (indLinfty R x) (basisVec R p)
  have h0 : ((0 : L2R R) : RelPair R.rel → ℂ) =ᵐ[R.νR] fun _ => 0 := Lp.coeFn_zero _ _ _
  filter_upwards [h1, basisVec_ae R p, h0] with q hq hbq h0q
  rw [hq, indLinfty_apply_of_pos R hμ_pos x q.1.1]
  by_cases hpx : p.1.1 = x
  · simp only [hpx, ↓reduceIte]
    by_cases hqp : q = p
    · subst hqp; simp [hpx]
    · rw [hbq]
      simp [hqp]
  · simp only [hpx, ↓reduceIte, h0q]
    by_cases hqp : q = p
    · subst hqp; simp [hpx]
    · rw [hbq]
      simp [hqp]

theorem rightDiagMulOp_indLinfty_basisVec (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (z : R.X) (p : RelPair R.rel) :
    rightDiagMulOp R (indLinfty R z) (basisVec R p) =
      if p.1.2 = z then basisVec R p else 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  have h1 := rightDiagMulOp_apply_ae R (indLinfty R z) (basisVec R p)
  have h0 : ((0 : L2R R) : RelPair R.rel → ℂ) =ᵐ[R.νR] fun _ => 0 := Lp.coeFn_zero _ _ _
  filter_upwards [h1, basisVec_ae R p, h0] with q hq hbq h0q
  rw [hq, indLinfty_apply_of_pos R hμ_pos z q.1.2]
  by_cases hpz : p.1.2 = z
  · simp only [hpz, ↓reduceIte]
    by_cases hqp : q = p
    · subst hqp; simp [hpz]
    · rw [hbq]
      simp [hqp]
  · simp only [hpz, ↓reduceIte, h0q]
    by_cases hqp : q = p
    · subst hqp; simp [hpz]
    · rw [hbq]
      simp [hqp]

theorem rightElementaryOp_basisVec_diag (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R) (D : RadonNikodymOneCocycle R)
    (x z : R.X) (hxz : R.rel x z) :
    rightElementaryOp R σ D x z hxz (basisVec R ⟨(x, x), R.equiv.refl x⟩) =
      basisVec R ⟨(x, z), hxz⟩ := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  have hDbound : ∀ p : RelPair R.rel,
      (singlePairKernel R x z hxz).toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 →
      D.toFun p ≤ D.toFun ⟨(z, x), R.equiv.symm hxz⟩ := by
    intro p hp
    simp only [singlePairKernel_apply] at hp
    have hp1 : p.1.2 = x ∧ p.1.1 = z := by
      by_contra hne
      exact hp (by simp [Prod.ext_iff, hne])
    have hp_eq : p = ⟨(z, x), R.equiv.symm hxz⟩ := Subtype.ext (Prod.ext hp1.2 hp1.1)
    rw [hp_eq]
  have hae := rightRegularOp_apply_ae R σ D (singlePairKernel R x z hxz)
    (C := D.toFun ⟨(z, x), R.equiv.symm hxz⟩) (D.pos _).le hDbound
    (basisVec R ⟨(x, x), R.equiv.refl x⟩)
  have hsingle0 : ∀ q : RelPair R.rel,
      (basisVec R ⟨(x, x), R.equiv.refl x⟩ : RelPair R.rel → ℂ) q =
        if q = ⟨(x, x), R.equiv.refl x⟩ then 1 else 0 :=
    fun q => eq_of_ae_nuR_of_pos R hμ_pos (basisVec_ae R ⟨(x, x), R.equiv.refl x⟩) q
  filter_upwards [hae, basisVec_ae R ⟨(x, z), hxz⟩] with q hq hbq
  dsimp only [rightElementaryOp]
  rw [hq, hbq]
  dsimp only [rightActionFun]
  by_cases hqx : q.1.1 = x
  · by_cases hqz : q.1.2 = z
    · have hqeq : q = ⟨(x, z), hxz⟩ := Subtype.ext (Prod.ext hqx hqz)
      subst hqeq
      simp only [↓reduceIte]
      rw [tsum_eq_single x]
      · simp only [R.equiv.refl x, hxz, ↓reduceDIte, hsingle0, ↓reduceIte,
          singlePairKernel_apply, σ.norm_left x z hxz, Circle.coe_one, mul_one]
      · intro w hw
        by_cases hxw : R.rel x w
        · by_cases hwz : R.rel w z
          · have hne_b : (⟨(x, w), hxw⟩ : RelPair R.rel) ≠ ⟨(x, x), R.equiv.refl x⟩ := by
              intro heq
              exact hw (congrArg (fun p : RelPair R.rel => p.1.2) heq)
            simp [hxw, hwz, hsingle0, hne_b]
          · simp [hxw, hwz]
        · simp [hxw]
    · have hqne : q ≠ ⟨(x, z), hxz⟩ := fun heq => hqz (congrArg (fun p : RelPair R.rel => p.1.2) heq)
      simp only [hqne, ↓reduceIte]
      have hterm0 : ∀ w : R.X,
          (if hqw : R.rel q.1.1 w then if hwq : R.rel w q.1.2 then
            (basisVec R ⟨(x, x), R.equiv.refl x⟩ : RelPair R.rel → ℂ) ⟨(q.1.1, w), hqw⟩ *
              (singlePairKernel R x z hxz).toFun ⟨(w, q.1.2), hwq⟩ *
              (σ.toFun ⟨(q.1.1, w, q.1.2), hqw, hwq⟩ : ℂ)
          else 0 else 0) = 0 := by
        intro w
        by_cases hqw : R.rel q.1.1 w
        · by_cases hwq : R.rel w q.1.2
          · simp [hqw, hwq, singlePairKernel_apply, hqz]
          · simp [hqw, hwq]
        · simp [hqw]
      simp_rw [hterm0]
      exact tsum_zero
  · have hqne : q ≠ ⟨(x, z), hxz⟩ := fun heq => hqx (congrArg (fun p : RelPair R.rel => p.1.1) heq)
    simp only [hqne, ↓reduceIte]
    have hterm0 : ∀ w : R.X,
        (if hqw : R.rel q.1.1 w then if hwq : R.rel w q.1.2 then
          (basisVec R ⟨(x, x), R.equiv.refl x⟩ : RelPair R.rel → ℂ) ⟨(q.1.1, w), hqw⟩ *
            (singlePairKernel R x z hxz).toFun ⟨(w, q.1.2), hwq⟩ *
            (σ.toFun ⟨(q.1.1, w, q.1.2), hqw, hwq⟩ : ℂ)
        else 0 else 0) = 0 := by
      intro w
      by_cases hqw : R.rel q.1.1 w
      · have hne_b : (⟨(q.1.1, w), hqw⟩ : RelPair R.rel) ≠ ⟨(x, x), R.equiv.refl x⟩ := by
          intro heq
          exact hqx (congrArg (fun p : RelPair R.rel => p.1.1) heq)
        simp [hqw, hsingle0, hne_b]
      · simp [hqw]
    simp_rw [hterm0]
    exact tsum_zero

private lemma basisVec_inner_self (hμ_pos : ∀ y : R.X, 0 < R.μ {y}) (p : RelPair R.rel) :
    ⟪basisVec R p, basisVec R p⟫_ℂ = (R.μ.real {p.1.2} : ℂ) := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [inner_basisVec, eq_of_ae_nuR_of_pos R hμ_pos (basisVec_ae R p) p]
  simp

private lemma basisVec_inner_ne (hμ_pos : ∀ y : R.X, 0 < R.μ {y}) {p q : RelPair R.rel}
    (hne : p ≠ q) : ⟪basisVec R p, basisVec R q⟫_ℂ = 0 := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  rw [inner_basisVec, eq_of_ae_nuR_of_pos R hμ_pos (basisVec_ae R q) p]
  simp [hne]

private lemma comm_of_mem_feldmanMoore {σ : NormalizedGroupoidTwoCocycle R}
    {T z : L2R R →L[ℂ] L2R R}
    (hT : T ∈ feldmanMooreVonNeumannAlgebra R σ)
    (hz : ∀ a : TwistedRelationKernel R, leftRegularOp R σ a * z = z * leftRegularOp R σ a) :
    T * z = z * T := by
  have hz_cent : z ∈ (StarSubalgebra.centralizer ℂ (Set.range (leftRegularRep R σ)) :
      Set (L2R R →L[ℂ] L2R R)) := by
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    refine ⟨hz a.kernel, ?_⟩
    change star (leftRegularRep R σ a) * z = z * star (leftRegularRep R σ a)
    rw [← map_star]
    exact hz (star a).kernel
  have hT' : T ∈ StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range (leftRegularRep R σ)) :
        Set (L2R R →L[ℂ] L2R R)) := hT
  rw [StarSubalgebra.mem_centralizer_iff] at hT'
  exact (hT' z hz_cent).1.symm

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma rightDiagMulOp_adjoint
    (g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    ContinuousLinearMap.adjoint (rightDiagMulOp R g) = rightDiagMulOp R (star g) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [L2.inner_def]
  refine integral_congr_ae ?_
  have hst := (sndQuasiMeasurePreserving R).tendsto_ae.eventually (Lp.coeFn_star g)
  filter_upwards [rightDiagMulOp_apply_ae R (star g) η, rightDiagMulOp_apply_ae R g ξ,
    hst] with p h1 h2 h3
  rw [h1, h2, h3, Pi.star_apply]
  simp only [RCLike.inner_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]
  ring

private lemma eq_diagMulOp_of_comm (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R) (T : L2R R →L[ℂ] L2R R)
    (hTM : T ∈ feldmanMooreVonNeumannAlgebra R σ)
    (hTA : T ∈ (diagonalCartanSubalgebra R).commutant) :
    ∃ f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ,
      T = diagMulOp R f := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  let D : RadonNikodymOneCocycle R := discreteRadonNikodymOneCocycle R hμ_pos
  let fFun : R.X → ℂ := fun x =>
    ⟪basisVec R ⟨(x, x), R.equiv.refl x⟩, T (basisVec R ⟨(x, x), R.equiv.refl x⟩)⟫_ℂ /
      (R.μ.real {x} : ℂ)
  have hfFun_bound : ∀ x : R.X, ‖fFun x‖ ≤ ‖T‖ := by
    intro x
    have hμr_pos : 0 < R.μ.real {x} :=
      ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne
    let bx : L2R R := basisVec R ⟨(x, x), R.equiv.refl x⟩
    have hnorm_sq : ‖bx‖ ^ 2 = R.μ.real {x} := by
      have hre : ⟪bx, bx⟫_ℂ = (R.μ.real {x} : ℂ) :=
        basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) bx, hre]
      simp
    have hcs : ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖bx‖ * ‖T bx‖ := norm_inner_le_norm bx (T bx)
    have hTb : ‖T bx‖ ≤ ‖T‖ * ‖bx‖ := T.le_opNorm bx
    have hnum : ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖T‖ * R.μ.real {x} := by
      calc
        ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖bx‖ * (‖T‖ * ‖bx‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hTb (norm_nonneg _))
        _ = ‖T‖ * (‖bx‖ ^ 2) := by ring
        _ = ‖T‖ * R.μ.real {x} := by rw [hnorm_sq]
    simp only [fFun, norm_div, Complex.norm_real, Real.norm_of_nonneg hμr_pos.le]
    exact (div_le_iff₀ hμr_pos).mpr hnum
  let f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ :=
    linftyOfBound R fFun ‖T‖ hfFun_bound
  have hcomm_leftDiag : ∀ x : R.X, T * diagMulOp R (indLinfty R x) = diagMulOp R (indLinfty R x) * T := by
    intro x
    rw [VonNeumannAlgebra.mem_commutant_iff] at hTA
    exact (hTA (diagMulOp R (indLinfty R x)) (diagMulOp_mem_diagonalCartan R (indLinfty R x))).symm
  have hcomm_rightDiag : ∀ z : R.X, T * rightDiagMulOp R (indLinfty R z) =
      rightDiagMulOp R (indLinfty R z) * T :=
    fun z => comm_of_mem_feldmanMoore R hTM fun a => leftRegularOp_comm_rightDiagMulOp R σ a (indLinfty R z)
  have hcomm_rightElem : ∀ (x z : R.X) (hxz : R.rel x z),
      T * rightElementaryOp R σ D x z hxz = rightElementaryOp R σ D x z hxz * T :=
    fun x z hxz => comm_of_mem_feldmanMoore R hTM fun a => leftRegularOp_comm_rightElementaryOp R σ D a x z hxz
  have hT_diag : ∀ x : R.X,
      T (basisVec R ⟨(x, x), R.equiv.refl x⟩) = fFun x • basisVec R ⟨(x, x), R.equiv.refl x⟩ := by
    intro x
    let bx : L2R R := basisVec R ⟨(x, x), R.equiv.refl x⟩
    refine eq_of_forall_inner_basisVec R hμ_pos fun q => ?_
    by_cases hq : q = ⟨(x, x), R.equiv.refl x⟩
    · subst hq
      rw [inner_smul_right, basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩]
      have hμne : (R.μ.real {x} : ℂ) ≠ 0 := by
        exact_mod_cast (ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne).ne'
      simp only [fFun]
      field_simp [hμne]
    · rw [inner_smul_right, basisVec_inner_ne R hμ_pos hq, mul_zero]
      have hqne : q.1.1 ≠ x ∨ q.1.2 ≠ x := by
        by_contra hboth
        push Not at hboth
        exact hq (Subtype.ext (Prod.ext hboth.1 hboth.2))
      have hstar : star (indLinfty R x) = indLinfty R x := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_star (indLinfty R x)] with y hy
        rw [hy, Pi.star_apply, indLinfty_apply_of_pos R hμ_pos x y]
        split_ifs <;> simp
      rcases hqne with hqx | hqz
      · have h1 : diagMulOp R (indLinfty R x) (basisVec R q) = 0 := by
          rw [diagMulOp_indLinfty_basisVec R hμ_pos]
          simp [hqx]
        have h2 : diagMulOp R (indLinfty R x) bx = bx := by
          rw [diagMulOp_indLinfty_basisVec R hμ_pos]
          simp
          rfl
        have hself : ContinuousLinearMap.adjoint (diagMulOp R (indLinfty R x)) =
            diagMulOp R (indLinfty R x) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, diagMulOp_star, hstar]
        calc
          ⟪basisVec R q, T bx⟫_ℂ = ⟪basisVec R q, (T * diagMulOp R (indLinfty R x)) bx⟫_ℂ := by
                change ⟪basisVec R q, T bx⟫_ℂ = ⟪basisVec R q, T (diagMulOp R (indLinfty R x) bx)⟫_ℂ
                rw [h2]
          _ = ⟪basisVec R q, (diagMulOp R (indLinfty R x) * T) bx⟫_ℂ := by rw [hcomm_leftDiag x]
          _ = ⟪basisVec R q, ContinuousLinearMap.adjoint (diagMulOp R (indLinfty R x)) (T bx)⟫_ℂ := by
                rw [hself]; rfl
          _ = ⟪diagMulOp R (indLinfty R x) (basisVec R q), T bx⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_right (diagMulOp R (indLinfty R x)) (basisVec R q) (T bx)
          _ = 0 := by rw [h1, inner_zero_left]
      · have h1 : rightDiagMulOp R (indLinfty R x) (basisVec R q) = 0 := by
          rw [rightDiagMulOp_indLinfty_basisVec R hμ_pos]
          simp [hqz]
        have h2 : rightDiagMulOp R (indLinfty R x) bx = bx := by
          rw [rightDiagMulOp_indLinfty_basisVec R hμ_pos]
          simp
          rfl
        have hself : ContinuousLinearMap.adjoint (rightDiagMulOp R (indLinfty R x)) =
            rightDiagMulOp R (indLinfty R x) := by
          rw [rightDiagMulOp_adjoint, hstar]
        calc
          ⟪basisVec R q, T bx⟫_ℂ = ⟪basisVec R q, (T * rightDiagMulOp R (indLinfty R x)) bx⟫_ℂ := by
                change ⟪basisVec R q, T bx⟫_ℂ = ⟪basisVec R q, T (rightDiagMulOp R (indLinfty R x) bx)⟫_ℂ
                rw [h2]
          _ = ⟪basisVec R q, (rightDiagMulOp R (indLinfty R x) * T) bx⟫_ℂ := by rw [hcomm_rightDiag x]
          _ = ⟪basisVec R q, ContinuousLinearMap.adjoint (rightDiagMulOp R (indLinfty R x)) (T bx)⟫_ℂ := by
                rw [hself]; rfl
          _ = ⟪rightDiagMulOp R (indLinfty R x) (basisVec R q), T bx⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_right (rightDiagMulOp R (indLinfty R x)) (basisVec R q) (T bx)
          _ = 0 := by rw [h1, inner_zero_left]
  have hT_basis : ∀ p : RelPair R.rel, T (basisVec R p) = fFun p.1.1 • basisVec R p := by
    intro p
    have hstep := rightElementaryOp_basisVec_diag R hμ_pos σ D p.1.1 p.1.2 p.2
    calc
      T (basisVec R p)
        = (T * rightElementaryOp R σ D p.1.1 p.1.2 p.2)
            (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) := by
              change T (basisVec R p) = T (rightElementaryOp R σ D p.1.1 p.1.2 p.2
                (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩))
              rw [hstep]
      _ = (rightElementaryOp R σ D p.1.1 p.1.2 p.2 * T)
            (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) := by rw [hcomm_rightElem p.1.1 p.1.2 p.2]
      _ = rightElementaryOp R σ D p.1.1 p.1.2 p.2
            (fFun p.1.1 • basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) := by
              change rightElementaryOp R σ D p.1.1 p.1.2 p.2
                (T (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩)) = _
              rw [hT_diag p.1.1]
      _ = fFun p.1.1 • basisVec R p := by rw [map_smul, hstep]
  have hdiag_basis : ∀ p : RelPair R.rel, diagMulOp R f (basisVec R p) = fFun p.1.1 • basisVec R p := by
    intro p
    apply Lp.ext
    have h1 := diagMulOp_apply_ae R f (basisVec R p)
    filter_upwards [h1, basisVec_ae R p, Lp.coeFn_smul (fFun p.1.1) (basisVec R p)] with q hq hbq hsm
    rw [hq, hsm, Pi.smul_apply, smul_eq_mul, linftyOfBound_apply_of_pos R hμ_pos fFun ‖T‖ hfFun_bound q.1.1]
    by_cases hqp : q = p
    · subst hqp; rfl
    · rw [hbq]; simp [hqp]
  refine ⟨f, ?_⟩
  apply ContinuousLinearMap.ext
  intro η
  refine eq_of_forall_inner_basisVec R hμ_pos fun p => ?_
  have hTstar_basis : ContinuousLinearMap.adjoint T (basisVec R p) = star (fFun p.1.1) • basisVec R p := by
    refine eq_of_forall_inner_basisVec R hμ_pos fun q => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hT_basis q, inner_smul_left, inner_smul_right]
    by_cases hqp : q = p
    · subst hqp; rfl
    · rw [basisVec_inner_ne R hμ_pos hqp, mul_zero, mul_zero]
  have hdiag_adj : ContinuousLinearMap.adjoint (diagMulOp R f) (basisVec R p) =
      star (fFun p.1.1) • basisVec R p := by
    refine eq_of_forall_inner_basisVec R hμ_pos fun q => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hdiag_basis q, inner_smul_left, inner_smul_right]
    by_cases hqp : q = p
    · subst hqp; rfl
    · rw [basisVec_inner_ne R hμ_pos hqp, mul_zero, mul_zero]
  have hinner1 : ⟪basisVec R p, T η⟫_ℂ = ⟪ContinuousLinearMap.adjoint T (basisVec R p), η⟫_ℂ := by
    have h1 := ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.adjoint T) (basisVec R p) η
    rw [ContinuousLinearMap.adjoint_adjoint] at h1
    exact h1
  have hinner2 : ⟪basisVec R p, diagMulOp R f η⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (diagMulOp R f) (basisVec R p), η⟫_ℂ := by
    have h2 := ContinuousLinearMap.adjoint_inner_right
      (ContinuousLinearMap.adjoint (diagMulOp R f)) (basisVec R p) η
    rw [ContinuousLinearMap.adjoint_adjoint] at h2
    exact h2
  rw [hinner1, hTstar_basis, ← hdiag_adj, ← hinner2]

/-- Maximal abelianness (MASA property) of `diagonalCartanSubalgebra R` inside
`feldmanMooreVonNeumannAlgebra R σ` (`M ∩ A' = A`). -/
theorem diagonalCartanSubalgebra_masa (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R)
    (T : L2R R →L[ℂ] L2R R)
    (hTM : T ∈ feldmanMooreVonNeumannAlgebra R σ)
    (hTA : T ∈ (diagonalCartanSubalgebra R).commutant) :
    T ∈ diagonalCartanSubalgebra R := by
  obtain ⟨f, rfl⟩ := eq_diagMulOp_of_comm R hμ_pos σ T hTM hTA
  exact diagMulOp_mem_diagonalCartan R f

/-- Exact characterization of `diagonalCartanSubalgebra R` on positive discrete spaces. -/
theorem mem_diagonalCartanSubalgebra_iff_exists_diagMulOp (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) :
    T ∈ diagonalCartanSubalgebra R ↔
      ∃ f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ,
        T = diagMulOp R f := by
  constructor
  · intro hT
    have hTM : T ∈ feldmanMooreVonNeumannAlgebra R (trivialTwoCocycle R) :=
      diagonalCartanSubalgebra_le_feldmanMoore R (trivialTwoCocycle R) hT
    have hTA : T ∈ (diagonalCartanSubalgebra R).commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro A hA
      exact diagonalCartanSubalgebra_abelian R A hA T hT
    exact eq_diagMulOp_of_comm R hμ_pos (trivialTwoCocycle R) T hTM hTA
  · rintro ⟨f, rfl⟩
    exact diagMulOp_mem_diagonalCartan R f

/-! ### Ergodicity and the Feldman–Moore II Prop. 2.9 Factor Theorem -/

omit [Countable R.X] [MeasurableSingletonClass R.X] in
/-- A subset `E ⊆ R.X` is `R`-saturated if it is a union of equivalence classes. -/
def IsSaturated (E : Set R.X) : Prop :=
  ∀ x y : R.X, R.rel x y → (x ∈ E ↔ y ∈ E)

omit [Countable R.X] [MeasurableSingletonClass R.X] in
/-- A measured equivalence relation `R` is ergodic if every measurable `R`-saturated
set is either null or conull. -/
def IsErgodic : Prop :=
  ∀ E : Set R.X, MeasurableSet E → IsSaturated R E → R.μ E = 0 ∨ R.μ Eᶜ = 0

/-- A von Neumann algebra `M ⊆ B(H)` is a factor if its center `M ∩ M'` consists
solely of scalar multiples of the identity. -/
def IsFactorVNA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ T : H →L[ℂ] H, T ∈ M → T ∈ M.commutant → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)

theorem leftElementaryOp_basisVec_diag (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R) (x y : R.X) (hxy : R.rel x y) :
    leftElementaryOp R σ x y hxy (basisVec R ⟨(y, y), R.equiv.refl y⟩) =
      basisVec R ⟨(x, y), hxy⟩ := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  have hae := leftRegularOp_apply_ae R σ (singlePairKernel R x y hxy)
    (basisVec R ⟨(y, y), R.equiv.refl y⟩)
  have hsingle0 : ∀ q : RelPair R.rel,
      (basisVec R ⟨(y, y), R.equiv.refl y⟩ : RelPair R.rel → ℂ) q =
        if q = ⟨(y, y), R.equiv.refl y⟩ then 1 else 0 :=
    fun q => eq_of_ae_nuR_of_pos R hμ_pos (basisVec_ae R ⟨(y, y), R.equiv.refl y⟩) q
  filter_upwards [hae, basisVec_ae R ⟨(x, y), hxy⟩] with q hq hbq
  dsimp only [leftElementaryOp]
  rw [hq, hbq]
  dsimp only [leftActionFun]
  by_cases hqx : q.1.1 = x
  · by_cases hqy : q.1.2 = y
    · have hqeq : q = ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext hqx hqy)
      subst hqeq
      simp only [↓reduceIte]
      rw [tsum_eq_single y]
      · simp only [hxy, R.equiv.refl y, ↓reduceDIte, singlePairKernel_apply, hsingle0,
          ↓reduceIte, σ.norm_right x y hxy, Circle.coe_one, mul_one]
      · intro w hw
        by_cases hxw : R.rel x w
        · by_cases hwy : R.rel w y
          · have hne_k : (⟨(x, w), hxw⟩ : RelPair R.rel).1 ≠ (x, y) := by simp [hw]
            simp [hxw, hwy, singlePairKernel_apply, hne_k]
          · simp [hxw, hwy]
        · simp [hxw]
    · have hqne : q ≠ ⟨(x, y), hxy⟩ := fun heq => hqy (congrArg (fun p : RelPair R.rel => p.1.2) heq)
      simp only [hqne, ↓reduceIte]
      have hterm0 : ∀ w : R.X,
          (if hqw : R.rel q.1.1 w then if hwq : R.rel w q.1.2 then
            (singlePairKernel R x y hxy).toFun ⟨(q.1.1, w), hqw⟩ *
              (basisVec R ⟨(y, y), R.equiv.refl y⟩ : RelPair R.rel → ℂ) ⟨(w, q.1.2), hwq⟩ *
              (σ.toFun ⟨(q.1.1, w, q.1.2), hqw, hwq⟩ : ℂ)
          else 0 else 0) = 0 := by
        intro w
        by_cases hqw : R.rel q.1.1 w
        · by_cases hwq : R.rel w q.1.2
          · have hne_b : (⟨(w, q.1.2), hwq⟩ : RelPair R.rel) ≠ ⟨(y, y), R.equiv.refl y⟩ := by
              intro heq
              exact hqy (congrArg (fun p : RelPair R.rel => p.1.2) heq)
            simp [hqw, hwq, hsingle0, hne_b]
          · simp [hqw, hwq]
        · simp [hqw]
      simp_rw [hterm0]
      exact tsum_zero
  · have hqne : q ≠ ⟨(x, y), hxy⟩ := fun heq => hqx (congrArg (fun p : RelPair R.rel => p.1.1) heq)
    simp only [hqne, ↓reduceIte]
    have hterm0 : ∀ w : R.X,
        (if hqw : R.rel q.1.1 w then if hwq : R.rel w q.1.2 then
          (singlePairKernel R x y hxy).toFun ⟨(q.1.1, w), hqw⟩ *
            (basisVec R ⟨(y, y), R.equiv.refl y⟩ : RelPair R.rel → ℂ) ⟨(w, q.1.2), hwq⟩ *
            (σ.toFun ⟨(q.1.1, w, q.1.2), hqw, hwq⟩ : ℂ)
        else 0 else 0) = 0 := by
      intro w
      by_cases hqw : R.rel q.1.1 w
      · simp [hqw, singlePairKernel_apply, hqx]
      · simp [hqw]
    simp_rw [hterm0]
    exact tsum_zero

private lemma diagMulOp_basisVec_eval
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ)
    (p : RelPair R.rel) :
    diagMulOp R f (basisVec R p) = (f : R.X → ℂ) p.1.1 • basisVec R p := by
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  filter_upwards [diagMulOp_apply_ae R f (basisVec R p), basisVec_ae R p,
    Lp.coeFn_smul ((f : R.X → ℂ) p.1.1) (basisVec R p)] with q hq hbq hsm
  rw [hq, hsm, Pi.smul_apply, smul_eq_mul]
  by_cases hqp : q = p
  · subst hqp; rfl
  · rw [hbq]; simp [hqp]

/-- Any central element `T ∈ Z(W*(R, σ))` equals `diagMulOp R f` for an
`R`-invariant diagonal symbol `f : L^∞(X, μ)`. -/
theorem feldmanMoore_center_diag_invariant (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R)
    (T : L2R R →L[ℂ] L2R R)
    (hTM : T ∈ feldmanMooreVonNeumannAlgebra R σ)
    (hTZ : T ∈ (feldmanMooreVonNeumannAlgebra R σ).commutant) :
    ∃ f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ,
      T = diagMulOp R f ∧ ∀ x y : R.X, R.rel x y → (f : R.X → ℂ) x = (f : R.X → ℂ) y := by
  have hTA : T ∈ (diagonalCartanSubalgebra R).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro A hA
    rw [VonNeumannAlgebra.mem_commutant_iff] at hTZ
    exact hTZ A (diagonalCartanSubalgebra_le_feldmanMoore R σ hA)
  obtain ⟨f, rfl⟩ := eq_diagMulOp_of_comm R hμ_pos σ T hTM hTA
  refine ⟨f, rfl, fun x y hxy => ?_⟩
  rw [VonNeumannAlgebra.mem_commutant_iff] at hTZ
  have hcomm := hTZ (leftElementaryOp R σ x y hxy)
    (leftRegularOp_mem_feldmanMoore R σ (singlePairKernel R x y hxy))
  have happ := congrArg (fun S : L2R R →L[ℂ] L2R R =>
    ⟪basisVec R ⟨(x, y), hxy⟩, S (basisVec R ⟨(y, y), R.equiv.refl y⟩)⟫_ℂ) hcomm
  have hLHS : ⟪basisVec R ⟨(x, y), hxy⟩,
      (leftElementaryOp R σ x y hxy * diagMulOp R f) (basisVec R ⟨(y, y), R.equiv.refl y⟩)⟫_ℂ =
      (f : R.X → ℂ) y * (R.μ.real {y} : ℂ) := by
    change ⟪basisVec R ⟨(x, y), hxy⟩,
      leftElementaryOp R σ x y hxy (diagMulOp R f (basisVec R ⟨(y, y), R.equiv.refl y⟩))⟫_ℂ = _
    rw [diagMulOp_basisVec_eval R f ⟨(y, y), R.equiv.refl y⟩, map_smul,
      leftElementaryOp_basisVec_diag R hμ_pos σ x y hxy, inner_smul_right,
      basisVec_inner_self R hμ_pos ⟨(x, y), hxy⟩, mul_comm]
  have hRHS : ⟪basisVec R ⟨(x, y), hxy⟩,
      (diagMulOp R f * leftElementaryOp R σ x y hxy) (basisVec R ⟨(y, y), R.equiv.refl y⟩)⟫_ℂ =
      (f : R.X → ℂ) x * (R.μ.real {y} : ℂ) := by
    change ⟪basisVec R ⟨(x, y), hxy⟩,
      diagMulOp R f (leftElementaryOp R σ x y hxy (basisVec R ⟨(y, y), R.equiv.refl y⟩))⟫_ℂ = _
    rw [leftElementaryOp_basisVec_diag R hμ_pos σ x y hxy,
      diagMulOp_basisVec_eval R f ⟨(x, y), hxy⟩, inner_smul_right,
      basisVec_inner_self R hμ_pos ⟨(x, y), hxy⟩, mul_comm]
  rw [hLHS, hRHS] at happ
  have hμne : (R.μ.real {y} : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (hμ_pos y).ne' (mu_singleton_lt_top_cartan R y).ne).ne'
  exact (mul_right_cancel₀ hμne happ).symm

/-- Feldman–Moore II Prop. 2.9 factor criterion: if `R` is ergodic on a nonempty positive
discrete space, then `W*(R, σ)` is a factor. -/
theorem feldmanMoore_isFactor_of_ergodic [Nonempty R.X] (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (herg : IsErgodic R) (σ : NormalizedGroupoidTwoCocycle R) :
    IsFactorVNA (feldmanMooreVonNeumannAlgebra R σ) := by
  intro T hTM hTZ
  obtain ⟨f, rfl, hinv⟩ := feldmanMoore_center_diag_invariant R hμ_pos σ T hTM hTZ
  obtain ⟨x0⟩ := ‹Nonempty R.X›
  let c : ℂ := (f : R.X → ℂ) x0
  let E : Set R.X := {y : R.X | (f : R.X → ℂ) y = c}
  have hsat : IsSaturated R E := by
    intro x y hxy
    simp only [E, Set.mem_ofPred_eq, hinv x y hxy]
  have hE_ne0 : R.μ E ≠ 0 := by
    have hx0E : {x0} ⊆ E := Set.singleton_subset_iff.mpr rfl
    exact ne_of_gt ((hμ_pos x0).trans_le (measure_mono hx0E))
  have hEc0 : R.μ Eᶜ = 0 := by
    rcases herg E MeasurableSet.of_discrete hsat with h0 | h0
    · exact absurd h0 hE_ne0
    · exact h0
  have hconst : ∀ y : R.X, (f : R.X → ℂ) y = c := by
    intro y
    by_contra hne
    have hy : {y} ⊆ Eᶜ := Set.singleton_subset_iff.mpr hne
    exact (hμ_pos y).ne' (measure_mono_null hy hEc0)
  refine ⟨c, ?_⟩
  apply ContinuousLinearMap.ext
  intro ξ
  have h1 : (c • (1 : L2R R →L[ℂ] L2R R)) ξ = c • ξ := rfl
  rw [h1]
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  filter_upwards [diagMulOp_apply_ae R f ξ, Lp.coeFn_smul c ξ] with p hp hsm
  rw [hp, hsm, Pi.smul_apply, smul_eq_mul, hconst p.1.1]

/-- `twoPointNonUnimodularRelation` is ergodic. -/
theorem twoPointNonUnimodular_isErgodic : IsErgodic twoPointNonUnimodularRelation := by
  intro E _ hsat
  by_cases h0 : (0 : Fin 2) ∈ E
  · right
    have h1 : (1 : Fin 2) ∈ E := (hsat (twoPointPt 0) (twoPointPt 1) trivial).mp h0
    have hEc : Eᶜ = ∅ := by
      ext (i : Fin 2)
      fin_cases i
      · exact ⟨fun h => h h0, False.elim⟩
      · exact ⟨fun h => h h1, False.elim⟩
    rw [hEc, measure_empty]
  · left
    have h1 : (1 : Fin 2) ∉ E := fun hi => h0 ((hsat (twoPointPt 0) (twoPointPt 1) trivial).mpr hi)
    have hE : E = ∅ := by
      ext (i : Fin 2)
      fin_cases i
      · exact ⟨fun h => h0 h, False.elim⟩
      · exact ⟨fun h => h1 h, False.elim⟩
    rw [hE, measure_empty]

private lemma ofWeightedFiniteRelation_mu_pos
    (X : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X → ℝ≥0) (hw : ∀ x, 0 < w x) (rel : X → X → Prop) (heq : Equivalence rel)
    (hmeas : MeasurableSet {p : X × X | rel p.1 p.2}) (x : X) :
    0 < (CountableMeasuredEquivRelation.ofWeightedFiniteRelation X w hw rel heq hmeas).μ {x} := by
  have hm : MeasurableSet ({x} : Set X) := measurableSet_singleton x
  change 0 < (Measure.sum fun y : X => (w y : ℝ≥0∞) • Measure.dirac y) {x}
  rw [Measure.sum_apply _ hm]
  have hx : 0 < (w x : ℝ≥0∞) := ENNReal.coe_pos.mpr (hw x)
  have hdir : ((w x : ℝ≥0∞) • Measure.dirac x) {x} = (w x : ℝ≥0∞) := by
    simp [Measure.dirac_apply' _ hm]
  exact (hx.trans_eq hdir.symm).trans_le
    (ENNReal.le_tsum (f := fun y : X => ((w y : ℝ≥0∞) • Measure.dirac y) {x}) x)

private lemma twoPointNonUnimodular_mu_pos (i : twoPointNonUnimodularRelation.X) :
    0 < twoPointNonUnimodularRelation.μ {i} :=
  @ofWeightedFiniteRelation_mu_pos (Fin 2) _ (⊤ : MeasurableSpace (Fin 2)) ⟨fun _ => trivial⟩
    ![1, 2] (fun j => by fin_cases j <;> norm_num)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ i

/-- Concrete factor witness: the non-unimodular Feldman–Moore algebra
`W*(twoPointNonUnimodularRelation, 1)` is a factor. -/
theorem twoPointNonUnimodular_isFactor :
    IsFactorVNA (@feldmanMooreVonNeumannAlgebra twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
      (trivialTwoCocycle twoPointNonUnimodularRelation)) := by
  let hms : MeasurableSingletonClass twoPointNonUnimodularRelation.X := ⟨fun _ => trivial⟩
  refine @feldmanMoore_isFactor_of_ergodic twoPointNonUnimodularRelation
    (inferInstanceAs (Countable (Fin 2))) hms ⟨(0 : Fin 2)⟩
    twoPointNonUnimodular_mu_pos twoPointNonUnimodular_isErgodic _

/-- `twoPointErgodicUnweightedRelation` is ergodic. -/
theorem twoPointErgodicUnweightedRelation_isErgodic :
    IsErgodic twoPointErgodicUnweightedRelation := by
  intro E _ hsat
  by_cases h0 : (0 : Fin 2) ∈ E
  · right
    have h1 : (1 : Fin 2) ∈ E := (hsat (0 : Fin 2) (1 : Fin 2) trivial).mp h0
    have hEc : Eᶜ = ∅ := by
      ext (i : Fin 2)
      fin_cases i
      · exact ⟨fun h => h h0, False.elim⟩
      · exact ⟨fun h => h h1, False.elim⟩
    rw [hEc, measure_empty]
  · left
    have h1 : (1 : Fin 2) ∉ E := fun hi => h0 ((hsat (0 : Fin 2) (1 : Fin 2) trivial).mpr hi)
    have hE : E = ∅ := by
      ext (i : Fin 2)
      fin_cases i
      · exact ⟨fun h => h0 h, False.elim⟩
      · exact ⟨fun h => h1 h, False.elim⟩
    rw [hE, measure_empty]

theorem twoPointErgodicUnweightedRelation_isFactor :
    IsFactorVNA (@feldmanMooreVonNeumannAlgebra twoPointErgodicUnweightedRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
      (trivialTwoCocycle twoPointErgodicUnweightedRelation)) := by
  let hms : MeasurableSingletonClass twoPointErgodicUnweightedRelation.X := ⟨fun _ => trivial⟩
  refine @feldmanMoore_isFactor_of_ergodic twoPointErgodicUnweightedRelation
    (inferInstanceAs (Countable (Fin 2))) hms ⟨(0 : Fin 2)⟩ ?_
    twoPointErgodicUnweightedRelation_isErgodic _
  intro (i : Fin 2)
  exact @ofWeightedFiniteRelation_mu_pos (Fin 2) _ (⊤ : MeasurableSpace (Fin 2)) ⟨fun _ => trivial⟩
    ![1, 1] (fun j => by fin_cases j <;> norm_num)
    (fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    MeasurableSet.univ i

/-! ### Faithful Normal Conditional Expectation `E : M → A` -/

/-- Pointwise diagonal symbol of the canonical conditional expectation onto `A`:
`E(T)(x) = ⟨b_{(x,x)}, T b_{(x,x)}⟩ / μ({x})`. -/
noncomputable def diagCondExpFun (T : L2R R →L[ℂ] L2R R) (x : R.X) : ℂ :=
  ⟪basisVec R ⟨(x, x), R.equiv.refl x⟩, T (basisVec R ⟨(x, x), R.equiv.refl x⟩)⟫_ℂ /
    (R.μ.real {x} : ℂ)

theorem diagCondExpFun_bound (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) (x : R.X) :
    ‖diagCondExpFun R T x‖ ≤ ‖T‖ := by
  have hμr_pos : 0 < R.μ.real {x} :=
    ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne
  let bx : L2R R := basisVec R ⟨(x, x), R.equiv.refl x⟩
  have hnorm_sq : ‖bx‖ ^ 2 = R.μ.real {x} := by
    have hre : ⟪bx, bx⟫_ℂ = (R.μ.real {x} : ℂ) :=
      basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) bx, hre]
    simp
  have hcs : ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖bx‖ * ‖T bx‖ := norm_inner_le_norm bx (T bx)
  have hTb : ‖T bx‖ ≤ ‖T‖ * ‖bx‖ := T.le_opNorm bx
  have hnum : ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖T‖ * R.μ.real {x} := by
    calc
      ‖⟪bx, T bx⟫_ℂ‖ ≤ ‖bx‖ * (‖T‖ * ‖bx‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hTb (norm_nonneg _))
      _ = ‖T‖ * (‖bx‖ ^ 2) := by ring
      _ = ‖T‖ * R.μ.real {x} := by rw [hnorm_sq]
  simp only [diagCondExpFun, norm_div, Complex.norm_real, Real.norm_of_nonneg hμr_pos.le]
  exact (div_le_iff₀ hμr_pos).mpr hnum

/-- `L^∞(X, μ)` symbol of the canonical conditional expectation `E(T)`. -/
noncomputable def diagCondExpLinfty (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) :
    InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ :=
  linftyOfBound R (diagCondExpFun R T) ‖T‖ (diagCondExpFun_bound R hμ_pos T)

theorem diagCondExpLinfty_apply (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) (x : R.X) :
    (diagCondExpLinfty R hμ_pos T : R.X → ℂ) x = diagCondExpFun R T x :=
  linftyOfBound_apply_of_pos R hμ_pos (diagCondExpFun R T) ‖T‖ (diagCondExpFun_bound R hμ_pos T) x

/-- Canonical conditional expectation `E(T) = M_{diagCondExpFun T} ∈ A` on `B(L^2(R, ν_r))`. -/
noncomputable def diagCondExpOp (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) : L2R R →L[ℂ] L2R R :=
  diagMulOp R (diagCondExpLinfty R hμ_pos T)

theorem diagCondExpOp_mem_diagonal (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos T ∈ diagonalCartanSubalgebra R :=
  diagMulOp_mem_diagonalCartan R (diagCondExpLinfty R hμ_pos T)

theorem diagCondExpOp_apply_basisVec (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) (p : RelPair R.rel) :
    diagCondExpOp R hμ_pos T (basisVec R p) = diagCondExpFun R T p.1.1 • basisVec R p := by
  dsimp only [diagCondExpOp]
  rw [diagMulOp_basisVec_eval R, diagCondExpLinfty_apply R hμ_pos T p.1.1]

omit [MeasurableSingletonClass R.X] in
private lemma diagMulOp_eq_diagMulOp_of_forall
    {f g : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ}
    (hfg : ∀ x : R.X, (f : R.X → ℂ) x = (g : R.X → ℂ) x) :
    diagMulOp R f = diagMulOp R g := by
  apply ContinuousLinearMap.ext
  intro ξ
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  filter_upwards [diagMulOp_apply_ae R f ξ, diagMulOp_apply_ae R g ξ] with p hf hg
  rw [hf, hg, hfg p.1.1]

theorem diagCondExpOp_one (hμ_pos : ∀ y : R.X, 0 < R.μ {y}) :
    diagCondExpOp R hμ_pos 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
  apply Lp.ext
  filter_upwards [diagMulOp_apply_ae R (diagCondExpLinfty R hμ_pos 1) ξ] with p hp
  change (diagMulOp R (diagCondExpLinfty R hμ_pos 1) ξ : RelPair R.rel → ℂ) p = (ξ : RelPair R.rel → ℂ) p
  rw [hp, diagCondExpLinfty_apply R hμ_pos 1 p.1.1]
  have hfun1 : diagCondExpFun R 1 p.1.1 = 1 := by
    have h1x : (1 : L2R R →L[ℂ] L2R R) (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) =
        basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩ := rfl
    dsimp only [diagCondExpFun]
    rw [h1x, basisVec_inner_self R hμ_pos ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩]
    have hμne : (R.μ.real {p.1.1} : ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_pos (hμ_pos p.1.1).ne' (mu_singleton_lt_top_cartan R p.1.1).ne).ne'
    exact div_self hμne
  rw [hfun1, one_mul]

theorem diagCondExpOp_add (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (S T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos (S + T) = diagCondExpOp R hμ_pos S + diagCondExpOp R hμ_pos T := by
  dsimp only [diagCondExpOp]
  rw [← diagMulOp_add]
  refine diagMulOp_eq_diagMulOp_of_forall R fun x => ?_
  have h1 : (diagCondExpLinfty R hμ_pos (S + T) : R.X → ℂ) x = diagCondExpFun R (S + T) x :=
    diagCondExpLinfty_apply R hμ_pos (S + T) x
  have h2 : ((diagCondExpLinfty R hμ_pos S + diagCondExpLinfty R hμ_pos T :
      InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
      diagCondExpFun R S x + diagCondExpFun R T x := by
    have hadd := Lp.coeFn_add (diagCondExpLinfty R hμ_pos S) (diagCondExpLinfty R hμ_pos T)
    have hbad : R.μ {y : R.X | ¬ ((diagCondExpLinfty R hμ_pos S + diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) y =
        ((diagCondExpLinfty R hμ_pos S : R.X → ℂ) y + (diagCondExpLinfty R hμ_pos T : R.X → ℂ) y)} = 0 :=
      ae_iff.mp hadd
    have hx : ((diagCondExpLinfty R hμ_pos S + diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
        (diagCondExpLinfty R hμ_pos S : R.X → ℂ) x + (diagCondExpLinfty R hμ_pos T : R.X → ℂ) x := by
      by_contra hne
      exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)
    rw [hx, diagCondExpLinfty_apply R hμ_pos S x, diagCondExpLinfty_apply R hμ_pos T x]
  rw [h1, h2]
  simp only [diagCondExpFun, add_apply, inner_add_right, add_div]

theorem diagCondExpOp_smul (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (c : ℂ) (T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos (c • T) = c • diagCondExpOp R hμ_pos T := by
  dsimp only [diagCondExpOp]
  rw [← diagMulOp_smul]
  refine diagMulOp_eq_diagMulOp_of_forall R fun x => ?_
  have h1 : (diagCondExpLinfty R hμ_pos (c • T) : R.X → ℂ) x = diagCondExpFun R (c • T) x :=
    diagCondExpLinfty_apply R hμ_pos (c • T) x
  have h2 : ((c • diagCondExpLinfty R hμ_pos T :
      InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
      c * diagCondExpFun R T x := by
    have hsm := Lp.coeFn_smul c (diagCondExpLinfty R hμ_pos T)
    have hbad : R.μ {y : R.X | ¬ ((c • diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) y =
        c * (diagCondExpLinfty R hμ_pos T : R.X → ℂ) y} = 0 := ae_iff.mp hsm
    have hx : ((c • diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
        c * (diagCondExpLinfty R hμ_pos T : R.X → ℂ) x := by
      by_contra hne
      exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)
    rw [hx, diagCondExpLinfty_apply R hμ_pos T x]
  rw [h1, h2]
  simp only [diagCondExpFun, smul_apply, inner_smul_right, mul_div_assoc]

theorem diagCondExpOp_diag (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    diagCondExpOp R hμ_pos (diagMulOp R f) = diagMulOp R f := by
  refine diagMulOp_eq_diagMulOp_of_forall R fun x => ?_
  rw [diagCondExpLinfty_apply R hμ_pos (diagMulOp R f) x]
  simp only [diagCondExpFun, diagMulOp_basisVec_eval R f ⟨(x, x), R.equiv.refl x⟩,
    inner_smul_right, basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩]
  have hμne : (R.μ.real {x} : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne).ne'
  field_simp [hμne]

theorem diagCondExpOp_idempotent (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos (diagCondExpOp R hμ_pos T) = diagCondExpOp R hμ_pos T :=
  diagCondExpOp_diag R hμ_pos (diagCondExpLinfty R hμ_pos T)

theorem diagCondExpOp_star (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos (star T) = star (diagCondExpOp R hμ_pos T) := by
  dsimp only [diagCondExpOp]
  rw [diagMulOp_star]
  refine diagMulOp_eq_diagMulOp_of_forall R fun x => ?_
  have h1 : (diagCondExpLinfty R hμ_pos (star T) : R.X → ℂ) x = diagCondExpFun R (star T) x :=
    diagCondExpLinfty_apply R hμ_pos (star T) x
  have h2 : ((star (diagCondExpLinfty R hμ_pos T) :
      InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
      star (diagCondExpFun R T x) := by
    have hst := Lp.coeFn_star (diagCondExpLinfty R hμ_pos T)
    have hbad : R.μ {y : R.X | ¬ ((star (diagCondExpLinfty R hμ_pos T) :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) y =
        star ((diagCondExpLinfty R hμ_pos T : R.X → ℂ) y)} = 0 := ae_iff.mp hst
    have hx : ((star (diagCondExpLinfty R hμ_pos T) :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
        star ((diagCondExpLinfty R hμ_pos T : R.X → ℂ) x) := by
      by_contra hne
      exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)
    rw [hx, diagCondExpLinfty_apply R hμ_pos T x]
  rw [h1, h2]
  simp only [diagCondExpFun, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, map_div₀, Complex.star_def, Complex.conj_ofReal,
    inner_conj_symm]

theorem diagCondExpOp_isPositive (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    {T : L2R R →L[ℂ] L2R R} (hT : T.IsPositive) :
    (diagCondExpOp R hμ_pos T).IsPositive := by
  have hsa : IsSelfAdjoint (diagCondExpOp R hμ_pos T) := by
    change star (diagCondExpOp R hμ_pos T) = diagCondExpOp R hμ_pos T
    rw [← diagCondExpOp_star, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT.isSymmetric]
  rw [ContinuousLinearMap.isPositive_def' (𝕜 := ℂ)]
  refine ⟨hsa, fun η => ?_⟩
  change 0 ≤ Complex.re ⟪diagCondExpOp R hμ_pos T η, η⟫_ℂ
  have hreal : ∀ x : R.X, 0 ≤ Complex.re (diagCondExpFun R T x) ∧
      Complex.im (diagCondExpFun R T x) = 0 := by
    intro x
    have hμr_pos : 0 < R.μ.real {x} :=
      ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne
    let bx := basisVec R ⟨(x, x), R.equiv.refl x⟩
    have hre : 0 ≤ Complex.re ⟪bx, T bx⟫_ℂ := hT.re_inner_nonneg_right bx
    have him : Complex.im ⟪bx, T bx⟫_ℂ = 0 := by
      have hss : ⟪T bx, bx⟫_ℂ = ⟪bx, T bx⟫_ℂ := hT.isSymmetric bx bx
      have hconj := inner_conj_symm (𝕜 := ℂ) (T bx) bx
      exact Complex.conj_eq_iff_im.mp (hconj.trans hss)
    simp only [diagCondExpFun]
    rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_nonneg hre hμr_pos.le, div_eq_zero_iff.mpr (Or.inl him)⟩
  change 0 ≤ Complex.re ⟪diagMulOp R (diagCondExpLinfty R hμ_pos T) η, η⟫_ℂ
  rw [L2.inner_def]
  have hint_eq : (fun p : RelPair R.rel =>
      ⟪(diagMulOp R (diagCondExpLinfty R hμ_pos T) η : RelPair R.rel → ℂ) p,
        (η : RelPair R.rel → ℂ) p⟫_ℂ) =ᵐ[R.νR]
      fun p : RelPair R.rel => ((Complex.re (diagCondExpFun R T p.1.1) : ℂ) *
        (Complex.normSq ((η : RelPair R.rel → ℂ) p) : ℂ)) := by
    filter_upwards [diagMulOp_apply_ae R (diagCondExpLinfty R hμ_pos T) η] with p hp
    rw [hp, diagCondExpLinfty_apply R hμ_pos T p.1.1]
    have hfc : diagCondExpFun R T p.1.1 = (Complex.re (diagCondExpFun R T p.1.1) : ℂ) := by
      apply Complex.ext <;> simp [(hreal p.1.1).2]
    rw [hfc, RCLike.inner_apply]
    calc
      (η p : ℂ) * (starRingEnd ℂ) ((Complex.re (diagCondExpFun R T p.1.1) : ℂ) * η p)
        = (Complex.re (diagCondExpFun R T p.1.1) : ℂ) * (η p * (starRingEnd ℂ) (η p)) := by
            rw [map_mul, Complex.conj_ofReal]; ring
      _ = (Complex.re (diagCondExpFun R T p.1.1) : ℂ) * (Complex.normSq (η p) : ℂ) := by
            rw [Complex.mul_conj]
  rw [integral_congr_ae hint_eq]
  have hre_int : Complex.re (∫ p : RelPair R.rel,
      ((Complex.re (diagCondExpFun R T p.1.1) : ℂ) * (Complex.normSq (η p) : ℂ)) ∂ R.νR) =
      ∫ p : RelPair R.rel, Complex.re (diagCondExpFun R T p.1.1) * Complex.normSq (η p) ∂ R.νR := by
    have hofReal : (fun p : RelPair R.rel =>
        ((Complex.re (diagCondExpFun R T p.1.1) : ℂ) * (Complex.normSq (η p) : ℂ))) =
        fun p => RCLike.ofReal (Complex.re (diagCondExpFun R T p.1.1) * Complex.normSq (η p)) := by
      ext p; simp [Complex.ofReal_mul]
    rw [hofReal, integral_ofReal (𝕜 := ℂ)]
    simp
  rw [hre_int]
  exact integral_nonneg fun p => mul_nonneg (hreal p.1.1).1 (Complex.normSq_nonneg _)

theorem diagCondExpOp_bimodule_left (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    {A : L2R R →L[ℂ] L2R R} (hA : A ∈ diagonalCartanSubalgebra R)
    (T : L2R R →L[ℂ] L2R R) :
    diagCondExpOp R hμ_pos (A * T) = A * diagCondExpOp R hμ_pos T := by
  obtain ⟨g, rfl⟩ := (mem_diagonalCartanSubalgebra_iff_exists_diagMulOp R hμ_pos A).mp hA
  dsimp only [diagCondExpOp]
  have hmul : diagMulOp R g * diagMulOp R (diagCondExpLinfty R hμ_pos T) =
      diagMulOp R (g • diagCondExpLinfty R hμ_pos T) := by
    apply ContinuousLinearMap.ext
    intro ξ
    have _ : Countable (RelPair R.rel) := countable_relPair_cartan R
    apply Lp.ext
    have hprod := (fstQuasiMeasurePreserving R).tendsto_ae.eventually
      (Lp.coeFn_lpSMul (r := ∞) g (diagCondExpLinfty R hμ_pos T))
    filter_upwards [diagMulOp_apply_ae R g (diagMulOp R (diagCondExpLinfty R hμ_pos T) ξ),
      diagMulOp_apply_ae R (diagCondExpLinfty R hμ_pos T) ξ,
      diagMulOp_apply_ae R (g • diagCondExpLinfty R hμ_pos T) ξ, hprod] with p hp1 hp2 hp3 hp4
    change (diagMulOp R g (diagMulOp R (diagCondExpLinfty R hμ_pos T) ξ) : RelPair R.rel → ℂ) p =
      (diagMulOp R (g • diagCondExpLinfty R hμ_pos T) ξ : RelPair R.rel → ℂ) p
    simp only [smul_eq_mul, Pi.mul_apply] at hp4
    rw [hp1, hp2, hp3, hp4]
    ring
  rw [hmul]
  refine diagMulOp_eq_diagMulOp_of_forall R fun x => ?_
  have hg_star : ContinuousLinearMap.adjoint (diagMulOp R g) = diagMulOp R (star g) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, diagMulOp_star]
  have hL : (diagCondExpLinfty R hμ_pos (diagMulOp R g * T) : R.X → ℂ) x =
      diagCondExpFun R (diagMulOp R g * T) x := diagCondExpLinfty_apply R hμ_pos _ x
  have hR : ((g • diagCondExpLinfty R hμ_pos T :
      InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
      (g : R.X → ℂ) x * diagCondExpFun R T x := by
    have hmul_ae := Lp.coeFn_lpSMul (r := ∞) g (diagCondExpLinfty R hμ_pos T)
    have hbad : R.μ {y : R.X | ¬ ((g • diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) y =
        (g : R.X → ℂ) y * (diagCondExpLinfty R hμ_pos T : R.X → ℂ) y} = 0 := by
      simpa only [smul_eq_mul, Pi.mul_apply] using ae_iff.mp hmul_ae
    have hx : ((g • diagCondExpLinfty R hμ_pos T :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
        (g : R.X → ℂ) x * (diagCondExpLinfty R hμ_pos T : R.X → ℂ) x := by
      by_contra hne
      exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)
    rw [hx, diagCondExpLinfty_apply R hμ_pos T x]
  rw [hL, hR]
  simp only [diagCondExpFun]
  let bx := basisVec R ⟨(x, x), R.equiv.refl x⟩
  have hstar_val : ((star g :
      InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) x =
      star ((g : R.X → ℂ) x) := by
    have hst := Lp.coeFn_star g
    have hbad : R.μ {y : R.X | ¬ ((star g :
        InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) : R.X → ℂ) y =
        star ((g : R.X → ℂ) y)} = 0 := ae_iff.mp hst
    by_contra hne
    exact (hμ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hbad)
  have hinner : ⟪bx, (diagMulOp R g * T) bx⟫_ℂ = (g : R.X → ℂ) x * ⟪bx, T bx⟫_ℂ := by
    have hadj := ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.adjoint (diagMulOp R g)) bx (T bx)
    rw [ContinuousLinearMap.adjoint_adjoint] at hadj
    change ⟪bx, diagMulOp R g (T bx)⟫_ℂ = _
    rw [hadj, hg_star, diagMulOp_basisVec_eval R (star g) ⟨(x, x), R.equiv.refl x⟩,
      hstar_val, inner_smul_left, Complex.star_def, starRingEnd_self_apply]
  rw [hinner, mul_div_assoc]

theorem diagCondExpOp_bimodule_right (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) {B : L2R R →L[ℂ] L2R R} (hB : B ∈ diagonalCartanSubalgebra R) :
    diagCondExpOp R hμ_pos (T * B) = diagCondExpOp R hμ_pos T * B := by
  calc
    diagCondExpOp R hμ_pos (T * B)
      = star (star (diagCondExpOp R hμ_pos (T * B))) := (star_star _).symm
    _ = star (diagCondExpOp R hμ_pos (star (T * B))) := by rw [diagCondExpOp_star]
    _ = star (diagCondExpOp R hμ_pos (star B * star T)) := by rw [star_mul]
    _ = star (star B * diagCondExpOp R hμ_pos (star T)) :=
          congrArg star (diagCondExpOp_bimodule_left R hμ_pos (star_mem hB) (star T))
    _ = star (diagCondExpOp R hμ_pos (star T)) * star (star B) := star_mul _ _
    _ = diagCondExpOp R hμ_pos T * B := by rw [← diagCondExpOp_star, star_star, star_star]

/-- Faithfulness of `diagCondExpOp` on `feldmanMooreVonNeumannAlgebra R σ`:
if `T ∈ M` is positive and `E(T) = 0`, then `T = 0`. -/
theorem diagCondExpOp_faithful (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : NormalizedGroupoidTwoCocycle R) {T : L2R R →L[ℂ] L2R R}
    (hTM : T ∈ feldmanMooreVonNeumannAlgebra R σ)
    (hT_pos : T.IsPositive)
    (hE0 : diagCondExpOp R hμ_pos T = 0) :
    T = 0 := by
  have hdiag_zero : ∀ x : R.X, T (basisVec R ⟨(x, x), R.equiv.refl x⟩) = 0 := by
    intro x
    let bx := basisVec R ⟨(x, x), R.equiv.refl x⟩
    have hE_bx : diagCondExpOp R hμ_pos T bx = 0 := by rw [hE0]; rfl
    rw [diagCondExpOp_apply_basisVec R hμ_pos T ⟨(x, x), R.equiv.refl x⟩] at hE_bx
    have hbx_ne0 : bx ≠ 0 := by
      intro h0
      have hre := basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩
      change ⟪bx, bx⟫_ℂ = (R.μ.real {x} : ℂ) at hre
      rw [h0, inner_zero_left] at hre
      have hμne : (R.μ.real {x} : ℂ) ≠ 0 := by
        exact_mod_cast (ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne).ne'
      exact hμne hre.symm
    have hfun0 : diagCondExpFun R T x = 0 := (smul_eq_zero.mp hE_bx).resolve_right hbx_ne0
    have hμne : (R.μ.real {x} : ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne).ne'
    have hinner0 : ⟪bx, T bx⟫_ℂ = 0 := by
      dsimp only [diagCondExpFun] at hfun0
      exact (div_eq_zero_iff.mp hfun0).resolve_right hμne
    -- Cauchy–Schwarz for positive operator: `⟪bx, T bx⟫ = 0` ⇒ `T bx = 0`
    let b : ℝ := ‖T bx‖ ^ 2
    let a : ℝ := Complex.re ⟪T bx, T (T bx)⟫_ℂ
    have ha : 0 ≤ a := hT_pos.re_inner_nonneg_right (T bx)
    let t : ℝ := -b / (a + 1)
    have hquad : 0 ≤ a * (t * t) + 2 * b * t := by
      have hpos_v := hT_pos.re_inner_nonneg_right (bx + (t : ℂ) • T bx)
      have hexp : ⟪bx + (t : ℂ) • T bx, T (bx + (t : ℂ) • T bx)⟫_ℂ =
          ⟪bx, T bx⟫_ℂ + (t : ℂ) * ⟪bx, T (T bx)⟫_ℂ +
            (t : ℂ) * ⟪T bx, T bx⟫_ℂ + (t * t : ℝ) • ⟪T bx, T (T bx)⟫_ℂ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]
        ring
      have hre_exp := congrArg Complex.re hexp
      have hsym : ⟪bx, T (T bx)⟫_ℂ = ⟪T bx, T bx⟫_ℂ := (hT_pos.isSymmetric bx (T bx)).symm
      have hnorm_sq : Complex.re ⟪T bx, T bx⟫_ℂ = b := inner_self_eq_norm_sq (𝕜 := ℂ) (T bx)
      change 0 ≤ Complex.re ⟪bx + (t : ℂ) • T bx, T (bx + (t : ℂ) • T bx)⟫_ℂ at hpos_v
      rw [hre_exp, hinner0, hsym] at hpos_v
      simp only [Complex.add_re, zero_add, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sq, Complex.real_smul] at hpos_v
      change 0 ≤ t * b + t * b + t * t * a at hpos_v
      linarith
    have hval : a * (t * t) + 2 * b * t = - (b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      have ha1 : a + 1 ≠ 0 := by linarith
      dsimp only [t]
      field_simp [ha1]
      ring
    rw [hval] at hquad
    have hden : 0 < (a + 1) ^ 2 := by positivity
    have hnum_nonpos : b ^ 2 * (a + 2) ≤ 0 := by
      have := mul_nonneg hquad hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at this
      linarith
    have hb2_zero : b ^ 2 = 0 := by
      have ha2 : 0 < a + 2 := by linarith
      nlinarith [sq_nonneg b]
    have hb_zero : b = 0 := sq_eq_zero_iff.mp hb2_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb_zero)
  let D : RadonNikodymOneCocycle R := discreteRadonNikodymOneCocycle R hμ_pos
  have hall_zero : ∀ p : RelPair R.rel, T (basisVec R p) = 0 := by
    intro p
    have hcomm := comm_of_mem_feldmanMoore R hTM fun a =>
      leftRegularOp_comm_rightElementaryOp R σ D a p.1.1 p.1.2 p.2
    have hstep := rightElementaryOp_basisVec_diag R hμ_pos σ D p.1.1 p.1.2 p.2
    calc
      T (basisVec R p)
        = (T * rightElementaryOp R σ D p.1.1 p.1.2 p.2)
            (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) := by
              change T (basisVec R p) = T (rightElementaryOp R σ D p.1.1 p.1.2 p.2
                (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩))
              rw [hstep]
      _ = (rightElementaryOp R σ D p.1.1 p.1.2 p.2 * T)
            (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩) := by rw [hcomm]
      _ = rightElementaryOp R σ D p.1.1 p.1.2 p.2
            (T (basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩)) := rfl
      _ = 0 := by rw [hdiag_zero p.1.1, map_zero]
  apply ContinuousLinearMap.ext
  intro η
  refine eq_of_forall_inner_basisVec R hμ_pos fun p => ?_
  have h1 := ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.adjoint T) (basisVec R p) η
  rw [ContinuousLinearMap.adjoint_adjoint] at h1
  have hself : ContinuousLinearMap.adjoint T = T :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT_pos.isSymmetric
  rw [h1, hself, hall_zero p, inner_zero_left, zero_apply, inner_zero_right]

/-- Vector-state preservation (normality on diagonal vector states `b_{(x,x)}`)
of `diagCondExpOp`. -/
theorem diagCondExpOp_vector_state (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (T : L2R R →L[ℂ] L2R R) (x : R.X) :
    ⟪basisVec R ⟨(x, x), R.equiv.refl x⟩,
      diagCondExpOp R hμ_pos T (basisVec R ⟨(x, x), R.equiv.refl x⟩)⟫_ℂ =
    ⟪basisVec R ⟨(x, x), R.equiv.refl x⟩,
      T (basisVec R ⟨(x, x), R.equiv.refl x⟩)⟫_ℂ := by
  rw [diagCondExpOp_apply_basisVec R hμ_pos T ⟨(x, x), R.equiv.refl x⟩, inner_smul_right,
    basisVec_inner_self R hμ_pos ⟨(x, x), R.equiv.refl x⟩]
  have hμne : (R.μ.real {x} : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (hμ_pos x).ne' (mu_singleton_lt_top_cartan R x).ne).ne'
  simp only [diagCondExpFun]
  field_simp [hμne]

end DiscreteCartanTheory

/-! ### Modular Theory `(Δ, J)` & Unitary Transports `U` (`D^{-1/2}`) and `V` (`D^{-1/4}`) -/

section ModularTheory

open scoped ComplexInnerProductSpace ENNReal

/-- Left-measure Hilbert space `L^2(R, ν_l)`. -/
@[reducible] def L2L (R : CountableMeasuredEquivRelation.{u}) : Type u :=
  MeasureTheory.Lp ℂ 2 R.νL

/-- Symmetrized measure `ν_sym = D^{1/2} ν_r` on `RelPair R.rel` (midpoint of `ν_r` and `ν_l`). -/
noncomputable def symMeasure (R : CountableMeasuredEquivRelation.{u})
    (D : RadonNikodymOneCocycle R) : Measure (RelPair R.rel) :=
  R.νR.withDensity fun p => ENNReal.ofReal (Real.sqrt (D.toFun p))

/-- Symmetrized Hilbert space `L^2(R, ν_sym)`. -/
@[reducible] def L2Sym (R : CountableMeasuredEquivRelation.{u})
    (D : RadonNikodymOneCocycle R) : Type u :=
  MeasureTheory.Lp ℂ 2 (symMeasure R D)

section DiscreteModular

variable (R : CountableMeasuredEquivRelation.{u})
variable [Countable R.X] [MeasurableSingletonClass R.X]

omit [MeasurableSingletonClass R.X] in
private lemma countable_relPair_mod : Countable (RelPair R.rel) := Subtype.countable

private lemma lintegral_countable_eq_tsum (μ : Measure (RelPair R.rel))
    (F : RelPair R.rel → ℝ≥0∞) :
    ∫⁻ p : RelPair R.rel, F p ∂ μ = ∑' p : RelPair R.rel, μ {p} * F p := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [lintegral_sum_measure]
  refine tsum_congr fun p => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma eLpNorm_two_sq_eq (μ : Measure (RelPair R.rel))
    {g : RelPair R.rel → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ p : RelPair R.rel, ‖g p‖ₑ ^ 2 ∂ μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2r, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]
  congr 1 with p
  rw [← ENNReal.rpow_natCast]
  rfl

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma ennreal_eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  have hr : a ^ (2 : ℝ) = b ^ (2 : ℝ) := by
    simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using h
  exact ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) hr

private lemma symMeasure_singleton (D : RadonNikodymOneCocycle R) (p : RelPair R.rel) :
    symMeasure R D {p} = R.νR {p} * ENNReal.ofReal (Real.sqrt (D.toFun p)) := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  dsimp only [symMeasure]
  rw [withDensity_apply _ (measurableSet_singleton p), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

private lemma nuR_mul_rn_eq_nuL (D : RadonNikodymOneCocycle R) (p : RelPair R.rel) :
    R.νR {p} * ENNReal.ofReal (D.toFun p) = R.νL {p} := by
  rw [nuR_singleton_cartan, nuL_singleton_cartan, mul_comm]
  exact (D.eq_ratio_ennreal R p).symm

private lemma sqrt_enorm_sq (r : ℝ) (hr : 0 ≤ r) :
    ‖(Real.sqrt r : ℂ)‖ₑ ^ 2 = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr]

private lemma inv_sqrt_enorm_sq (r : ℝ) (hr : 0 < r) :
    ‖((Real.sqrt r)⁻¹ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal r⁻¹ := by
  rw [← ofReal_norm, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r)),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg r)), inv_pow,
    Real.sq_sqrt hr.le]

/-- Canonical unitary transport `U : L^2(R, ν_l) ≃ₗᵢ[ℂ] L^2(R, ν_r)` given by
multiplication by `D^{1/2}` (with inverse `D^{-1/2}`). -/
noncomputable def unitaryLToR (D : RadonNikodymOneCocycle R) : L2L R ≃ₗᵢ[ℂ] L2R R := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  let fwdFun : L2L R → RelPair R.rel → ℂ := fun η p => (Real.sqrt (D.toFun p) : ℂ) * η p
  let invFun : L2R R → RelPair R.rel → ℂ := fun ξ p => ((Real.sqrt (D.toFun p))⁻¹ : ℂ) * ξ p
  have hfwd_norm : ∀ η : L2L R, eLpNorm (fwdFun η) 2 R.νR = eLpNorm (η : RelPair R.rel → ℂ) 2 R.νL := by
    intro η
    have hsq : eLpNorm (fwdFun η) 2 R.νR ^ 2 = eLpNorm (η : RelPair R.rel → ℂ) 2 R.νL ^ 2 := by
      rw [eLpNorm_two_sq_eq R R.νR (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_two_sq_eq R R.νL (Lp.aestronglyMeasurable η),
        lintegral_countable_eq_tsum R R.νR, lintegral_countable_eq_tsum R R.νL]
      refine tsum_congr fun p => ?_
      simp only [fwdFun, enorm_mul, mul_pow, sqrt_enorm_sq (D.toFun p) (D.pos p).le]
      rw [← mul_assoc, nuR_mul_rn_eq_nuL R D p]
    exact ennreal_eq_of_sq_eq hsq
  have hfwd_mem : ∀ η : L2L R, MemLp (fwdFun η) 2 R.νR := fun η => by
    rw [MemLp, hfwd_norm η]
    exact Lp.memLp η |>.eLpNorm_lt_top
  have hinv_norm : ∀ ξ : L2R R, eLpNorm (invFun ξ) 2 R.νL = eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
    intro ξ
    have hsq : eLpNorm (invFun ξ) 2 R.νL ^ 2 = eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ^ 2 := by
      rw [eLpNorm_two_sq_eq R R.νL (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_two_sq_eq R R.νR (Lp.aestronglyMeasurable ξ),
        lintegral_countable_eq_tsum R R.νL, lintegral_countable_eq_tsum R R.νR]
      refine tsum_congr fun p => ?_
      simp only [invFun, enorm_mul, mul_pow, inv_sqrt_enorm_sq (D.toFun p) (D.pos p)]
      rw [← nuR_mul_rn_eq_nuL R D p, mul_assoc, ← mul_assoc (ENNReal.ofReal (D.toFun p)),
        ← ENNReal.ofReal_mul (D.pos p).le,
        mul_inv_cancel₀ (D.pos p).ne', ENNReal.ofReal_one, one_mul]
    exact ennreal_eq_of_sq_eq hsq
  have hinv_mem : ∀ ξ : L2R R, MemLp (invFun ξ) 2 R.νL := fun ξ => by
    rw [MemLp, hinv_norm ξ]
    exact Lp.memLp ξ |>.eLpNorm_lt_top
  let toL : L2L R →ₗ[ℂ] L2R R :=
    { toFun := fun η => (hfwd_mem η).toLp (fwdFun η)
      map_add' := fun η₁ η₂ => by
        apply Lp.ext
        filter_upwards [(hfwd_mem (η₁ + η₂)).coeFn_toLp, (hfwd_mem η₁).coeFn_toLp,
          (hfwd_mem η₂).coeFn_toLp, R.quasiInvariant_RL.ae_le (Lp.coeFn_add η₁ η₂),
          Lp.coeFn_add ((hfwd_mem η₁).toLp (fwdFun η₁)) ((hfwd_mem η₂).toLp (fwdFun η₂))]
          with p h0 h1 h2 ha hb
        rw [h0, hb, Pi.add_apply, h1, h2]
        dsimp only [fwdFun]
        rw [ha, Pi.add_apply]
        ring
      map_smul' := fun c η => by
        apply Lp.ext
        filter_upwards [(hfwd_mem (c • η)).coeFn_toLp, (hfwd_mem η).coeFn_toLp,
          R.quasiInvariant_RL.ae_le (Lp.coeFn_smul c η),
          Lp.coeFn_smul c ((hfwd_mem η).toLp (fwdFun η))] with p h0 h1 hsm1 hsm2
        dsimp only [RingHom.id_apply]
        rw [h0, hsm2, Pi.smul_apply, smul_eq_mul, h1]
        dsimp only [fwdFun]
        rw [hsm1, Pi.smul_apply, smul_eq_mul]
        ring }
  let invL : L2R R → L2L R := fun ξ => (hinv_mem ξ).toLp (invFun ξ)
  refine
    { toFun := toL
      invFun := invL
      map_add' := toL.map_add'
      map_smul' := toL.map_smul'
      left_inv := fun η => by
        apply Lp.ext
        have hae : ((hfwd_mem η).toLp (fwdFun η) : RelPair R.rel → ℂ) =ᵐ[R.νL] fwdFun η :=
          R.quasiInvariant_LR.ae_le ((hfwd_mem η).coeFn_toLp)
        filter_upwards [(hinv_mem _).coeFn_toLp, hae] with p h1 h2
        change ((hinv_mem (toL η)).toLp (invFun (toL η)) : RelPair R.rel → ℂ) p =
          (η : RelPair R.rel → ℂ) p
        rw [h1]
        dsimp only [invFun, toL, LinearMap.coe_mk, AddHom.coe_mk] at h2 ⊢
        rw [h2]
        dsimp only [fwdFun]
        have hs : Real.sqrt (D.toFun p) ≠ 0 := (Real.sqrt_pos.mpr (D.pos p)).ne'
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hs,
          Complex.ofReal_one, one_mul]
      right_inv := fun ξ => by
        apply Lp.ext
        have hae : (invL ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] invFun ξ :=
          R.quasiInvariant_RL.ae_le ((hinv_mem ξ).coeFn_toLp)
        filter_upwards [(hfwd_mem (invL ξ)).coeFn_toLp, hae] with p h1 h2
        change ((hfwd_mem (invL ξ)).toLp (fwdFun (invL ξ)) : RelPair R.rel → ℂ) p =
          (ξ : RelPair R.rel → ℂ) p
        rw [h1]
        dsimp only [fwdFun]
        rw [h2]
        dsimp only [invFun]
        have hs : Real.sqrt (D.toFun p) ≠ 0 := (Real.sqrt_pos.mpr (D.pos p)).ne'
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs,
          Complex.ofReal_one, one_mul]
      norm_map' := fun η => by
        change ‖(hfwd_mem η).toLp (fwdFun η)‖ = ‖η‖
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hfwd_mem η).coeFn_toLp, hfwd_norm η] }

/-- Canonical unitary transport `V : L^2(R, ν_sym) ≃ₗᵢ[ℂ] L^2(R, ν_r)` given by
multiplication by `D^{1/4}` (with inverse `D^{-1/4}`). -/
noncomputable def unitarySymToR (D : RadonNikodymOneCocycle R) :
    L2Sym R D ≃ₗᵢ[ℂ] L2R R := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  let fwdFun : L2Sym R D → RelPair R.rel → ℂ :=
    fun η p => (Real.sqrt (Real.sqrt (D.toFun p)) : ℂ) * η p
  let invFun : L2R R → RelPair R.rel → ℂ :=
    fun ξ p => ((Real.sqrt (Real.sqrt (D.toFun p)))⁻¹ : ℂ) * ξ p
  have hsym_ac1 : symMeasure R D ≪ R.νR := withDensity_absolutelyContinuous _ _
  have hsym_ac2 : R.νR ≪ symMeasure R D := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [symMeasure, withDensity_apply _ hs] at hs0
    have hpos : ∀ p : RelPair R.rel, ENNReal.ofReal (Real.sqrt (D.toFun p)) ≠ 0 := fun p =>
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (D.pos p))).ne'
    have hsum : ∑' p : RelPair R.rel, R.νR {p} * s.indicator
        (fun q => ENNReal.ofReal (Real.sqrt (D.toFun q))) p = 0 := by
      have h1 := lintegral_countable_eq_tsum R R.νR
        (s.indicator fun q => ENNReal.ofReal (Real.sqrt (D.toFun q)))
      rw [lintegral_indicator hs] at h1
      rw [← h1]
      exact hs0
    have hnuR : R.νR s = ∑' p : RelPair R.rel, R.νR {p} * s.indicator 1 p := by
      have h1 := lintegral_countable_eq_tsum R R.νR (s.indicator 1)
      rw [lintegral_indicator_one hs] at h1
      exact h1
    rw [hnuR]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    have hp0 := ENNReal.tsum_eq_zero.mp hsum p
    by_cases hps : p ∈ s
    · simp only [Set.indicator_of_mem hps, mul_eq_zero, Pi.one_apply, mul_one] at hp0 ⊢
      exact hp0.resolve_right (hpos p)
    · simp [hps]
  have hfwd_norm : ∀ η : L2Sym R D,
      eLpNorm (fwdFun η) 2 R.νR = eLpNorm (η : RelPair R.rel → ℂ) 2 (symMeasure R D) := by
    intro η
    have hsq : eLpNorm (fwdFun η) 2 R.νR ^ 2 =
        eLpNorm (η : RelPair R.rel → ℂ) 2 (symMeasure R D) ^ 2 := by
      rw [eLpNorm_two_sq_eq R R.νR (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_two_sq_eq R (symMeasure R D) (Lp.aestronglyMeasurable η),
        lintegral_countable_eq_tsum R R.νR, lintegral_countable_eq_tsum R (symMeasure R D)]
      refine tsum_congr fun p => ?_
      simp only [fwdFun, enorm_mul, mul_pow,
        sqrt_enorm_sq (Real.sqrt (D.toFun p)) (Real.sqrt_nonneg _), symMeasure_singleton R D p]
      rw [mul_assoc]
    exact ennreal_eq_of_sq_eq hsq
  have hfwd_mem : ∀ η : L2Sym R D, MemLp (fwdFun η) 2 R.νR := fun η => by
    rw [MemLp, hfwd_norm η]
    exact Lp.memLp η |>.eLpNorm_lt_top
  have hinv_norm : ∀ ξ : L2R R,
      eLpNorm (invFun ξ) 2 (symMeasure R D) = eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
    intro ξ
    have hsq : eLpNorm (invFun ξ) 2 (symMeasure R D) ^ 2 =
        eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ^ 2 := by
      rw [eLpNorm_two_sq_eq R (symMeasure R D) (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_two_sq_eq R R.νR (Lp.aestronglyMeasurable ξ),
        lintegral_countable_eq_tsum R (symMeasure R D), lintegral_countable_eq_tsum R R.νR]
      refine tsum_congr fun p => ?_
      simp only [invFun, enorm_mul, mul_pow,
        inv_sqrt_enorm_sq (Real.sqrt (D.toFun p)) (Real.sqrt_pos.mpr (D.pos p)),
        symMeasure_singleton R D p]
      rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (Real.sqrt (D.toFun p))),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (D.pos p)).ne', ENNReal.ofReal_one, one_mul]
    exact ennreal_eq_of_sq_eq hsq
  have hinv_mem : ∀ ξ : L2R R, MemLp (invFun ξ) 2 (symMeasure R D) := fun ξ => by
    rw [MemLp, hinv_norm ξ]
    exact Lp.memLp ξ |>.eLpNorm_lt_top
  let toL : L2Sym R D →ₗ[ℂ] L2R R :=
    { toFun := fun η => (hfwd_mem η).toLp (fwdFun η)
      map_add' := fun η₁ η₂ => by
        apply Lp.ext
        filter_upwards [(hfwd_mem (η₁ + η₂)).coeFn_toLp, (hfwd_mem η₁).coeFn_toLp,
          (hfwd_mem η₂).coeFn_toLp, hsym_ac2.ae_le (Lp.coeFn_add η₁ η₂),
          Lp.coeFn_add ((hfwd_mem η₁).toLp (fwdFun η₁)) ((hfwd_mem η₂).toLp (fwdFun η₂))]
          with p h0 h1 h2 ha hb
        rw [h0, hb, Pi.add_apply, h1, h2]
        dsimp only [fwdFun]
        rw [ha, Pi.add_apply]
        ring
      map_smul' := fun c η => by
        apply Lp.ext
        filter_upwards [(hfwd_mem (c • η)).coeFn_toLp, (hfwd_mem η).coeFn_toLp,
          hsym_ac2.ae_le (Lp.coeFn_smul c η),
          Lp.coeFn_smul c ((hfwd_mem η).toLp (fwdFun η))] with p h0 h1 hsm1 hsm2
        dsimp only [RingHom.id_apply]
        rw [h0, hsm2, Pi.smul_apply, smul_eq_mul, h1]
        dsimp only [fwdFun]
        rw [hsm1, Pi.smul_apply, smul_eq_mul]
        ring }
  let invL : L2R R → L2Sym R D := fun ξ => (hinv_mem ξ).toLp (invFun ξ)
  refine
    { toFun := toL
      invFun := invL
      map_add' := toL.map_add'
      map_smul' := toL.map_smul'
      left_inv := fun η => by
        apply Lp.ext
        have hae : ((hfwd_mem η).toLp (fwdFun η) : RelPair R.rel → ℂ) =ᵐ[symMeasure R D] fwdFun η :=
          hsym_ac1.ae_le ((hfwd_mem η).coeFn_toLp)
        filter_upwards [(hinv_mem _).coeFn_toLp, hae] with p h1 h2
        change ((hinv_mem (toL η)).toLp (invFun (toL η)) : RelPair R.rel → ℂ) p =
          (η : RelPair R.rel → ℂ) p
        rw [h1]
        dsimp only [invFun, toL, LinearMap.coe_mk, AddHom.coe_mk] at h2 ⊢
        rw [h2]
        dsimp only [fwdFun]
        have hs : Real.sqrt (Real.sqrt (D.toFun p)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (D.pos p))).ne'
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hs,
          Complex.ofReal_one, one_mul]
      right_inv := fun ξ => by
        apply Lp.ext
        have hae : (invL ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] invFun ξ :=
          hsym_ac2.ae_le ((hinv_mem ξ).coeFn_toLp)
        filter_upwards [(hfwd_mem (invL ξ)).coeFn_toLp, hae] with p h1 h2
        change ((hfwd_mem (invL ξ)).toLp (fwdFun (invL ξ)) : RelPair R.rel → ℂ) p =
          (ξ : RelPair R.rel → ℂ) p
        rw [h1]
        dsimp only [fwdFun]
        rw [h2]
        dsimp only [invFun]
        have hs : Real.sqrt (Real.sqrt (D.toFun p)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (D.pos p))).ne'
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs,
          Complex.ofReal_one, one_mul]
      norm_map' := fun η => by
        change ‖(hfwd_mem η).toLp (fwdFun η)‖ = ‖η‖
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hfwd_mem η).coeFn_toLp, hfwd_norm η] }

/-- Pointwise formula for the Tomita–Takesaki modular conjugation `J` on `L^2(R, ν_r)`:
`(J ξ)(x, y) = √(D(x, y)) * conj(ξ(y, x))`. -/
def modularFlipFun (D : RadonNikodymOneCocycle R) (ξ : RelPair R.rel → ℂ)
    (p : RelPair R.rel) : ℂ :=
  (Real.sqrt (D.toFun p) : ℂ) * star (ξ ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩)

private lemma modularFlip_eLpNorm (D : RadonNikodymOneCocycle R) (ξ : L2R R) :
    eLpNorm (modularFlipFun R D ξ) 2 R.νR = eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  let swap : RelPair R.rel ≃ RelPair R.rel :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hsq : eLpNorm (modularFlipFun R D ξ) 2 R.νR ^ 2 =
      eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ^ 2 := by
    rw [eLpNorm_two_sq_eq R R.νR (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_two_sq_eq R R.νR (Lp.aestronglyMeasurable ξ),
      lintegral_countable_eq_tsum R R.νR, lintegral_countable_eq_tsum R R.νR]
    calc
      (∑' p : RelPair R.rel, R.νR {p} * ‖modularFlipFun R D ξ p‖ₑ ^ 2)
        = ∑' p : RelPair R.rel, R.νR {swap p} * ‖(ξ : RelPair R.rel → ℂ) (swap p)‖ₑ ^ 2 := by
            refine tsum_congr fun p => ?_
            have hstar_enorm : ‖star ((ξ : RelPair R.rel → ℂ) (swap p))‖ₑ =
                ‖(ξ : RelPair R.rel → ℂ) (swap p)‖ₑ := by
              simp [enorm_eq_nnnorm]
            simp only [modularFlipFun, enorm_mul, mul_pow]
            change R.νR {p} * (‖(Real.sqrt (D.toFun p) : ℂ)‖ₑ ^ 2 *
                ‖star ((ξ : RelPair R.rel → ℂ) (swap p))‖ₑ ^ 2) =
              R.νR {swap p} * ‖(ξ : RelPair R.rel → ℂ) (swap p)‖ₑ ^ 2
            rw [sqrt_enorm_sq (D.toFun p) (D.pos p).le, hstar_enorm, ← mul_assoc,
              nuR_mul_rn_eq_nuL R D p]
            have hnu : R.νL {p} = R.νR {swap p} := by
              rw [nuL_singleton_cartan, nuR_singleton_cartan]
              rfl
            rw [hnu]
      _ = ∑' q : RelPair R.rel, R.νR {q} * ‖(ξ : RelPair R.rel → ℂ) q‖ₑ ^ 2 :=
            Equiv.tsum_eq swap (fun q => R.νR {q} * ‖(ξ : RelPair R.rel → ℂ) q‖ₑ ^ 2)
  exact ennreal_eq_of_sq_eq hsq

/-- Tomita–Takesaki modular conjugation `J : L^2(R, ν_r) →ₛₗᵢ[starRingEnd ℂ] L^2(R, ν_r)`
(`(J ξ)(x, y) = √(D(x, y)) * conj(ξ(y, x))`). -/
noncomputable def modularFlipSemilinear (D : RadonNikodymOneCocycle R) :
    L2R R →ₛₗᵢ[starRingEnd ℂ] L2R R :=
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  let swap : RelPair R.rel → RelPair R.rel := fun p => ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩
  have hswap_qmp : QuasiMeasurePreserving swap R.νR R.νR := by
    refine ⟨(measurable_of_countable swap).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply (measurable_of_countable swap) hs]
    have hL0 : R.νL s = 0 := R.quasiInvariant_LR hs0
    have hnuR : R.νR (swap ⁻¹' s) = ∑' p : RelPair R.rel, R.νR {p} * (swap ⁻¹' s).indicator 1 p := by
      have h1 := lintegral_countable_eq_tsum R R.νR ((swap ⁻¹' s).indicator 1)
      rw [lintegral_indicator_one (hs.preimage (measurable_of_countable swap))] at h1
      exact h1
    have hnuL : R.νL s = ∑' p : RelPair R.rel, R.νL {p} * s.indicator 1 p := by
      have h1 := lintegral_countable_eq_tsum R R.νL (s.indicator 1)
      rw [lintegral_indicator_one hs] at h1
      exact h1
    rw [hnuR]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    have hp0 := ENNReal.tsum_eq_zero.mp (hnuL ▸ hL0) (swap p)
    by_cases hps : swap p ∈ s
    · have hnu : R.νR {p} = R.νL {swap p} := by
        rw [nuR_singleton_cartan, nuL_singleton_cartan]
      simp only [Set.mem_preimage, hps, Set.indicator_of_mem, Pi.one_apply, mul_one, hnu] at hp0 ⊢
      exact hp0
    · simp [hps]
  have hmem : ∀ ξ : L2R R, MemLp (modularFlipFun R D ξ) 2 R.νR := fun ξ => by
    rw [MemLp, modularFlip_eLpNorm R D ξ]
    exact (Lp.memLp ξ).eLpNorm_lt_top
  { toFun := fun ξ => (hmem ξ).toLp (modularFlipFun R D ξ)
    map_add' := fun ξ η => by
      apply Lp.ext
      filter_upwards [(hmem (ξ + η)).coeFn_toLp, (hmem ξ).coeFn_toLp, (hmem η).coeFn_toLp,
        hswap_qmp.tendsto_ae.eventually (Lp.coeFn_add ξ η),
        Lp.coeFn_add ((hmem ξ).toLp (modularFlipFun R D ξ)) ((hmem η).toLp (modularFlipFun R D η))]
        with p h0 h1 h2 ha hb
      rw [h0, hb, Pi.add_apply, h1, h2]
      dsimp only [modularFlipFun]
      rw [ha, Pi.add_apply, star_add, mul_add]
    map_smul' := fun c ξ => by
      apply Lp.ext
      filter_upwards [(hmem (c • ξ)).coeFn_toLp, (hmem ξ).coeFn_toLp,
        hswap_qmp.tendsto_ae.eventually (Lp.coeFn_smul c ξ),
        Lp.coeFn_smul (starRingEnd ℂ c) ((hmem ξ).toLp (modularFlipFun R D ξ))]
        with p h0 h1 hsm1 hsm2
      rw [h0, hsm2, Pi.smul_apply, smul_eq_mul, h1]
      dsimp only [modularFlipFun]
      rw [hsm1, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def]
      ring
    norm_map' := fun ξ => by
      change ‖(hmem ξ).toLp (modularFlipFun R D ξ)‖ = ‖ξ‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem ξ).coeFn_toLp,
        modularFlip_eLpNorm R D ξ] }

/-- `J ∘ J = id` for the Tomita–Takesaki modular conjugation on `L^2(R, ν_r)`. -/
theorem modularFlip_involutive (D : RadonNikodymOneCocycle R) (ξ : L2R R) :
    modularFlipSemilinear R D (modularFlipSemilinear R D ξ) = ξ := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  let swap : RelPair R.rel → RelPair R.rel := fun p => ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩
  have hswap_qmp : QuasiMeasurePreserving swap R.νR R.νR := by
    refine ⟨(measurable_of_countable swap).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply (measurable_of_countable swap) hs]
    have hL0 : R.νL s = 0 := R.quasiInvariant_LR hs0
    have hnuR : R.νR (swap ⁻¹' s) = ∑' p : RelPair R.rel, R.νR {p} * (swap ⁻¹' s).indicator 1 p := by
      have h1 := lintegral_countable_eq_tsum R R.νR ((swap ⁻¹' s).indicator 1)
      rw [lintegral_indicator_one (hs.preimage (measurable_of_countable swap))] at h1
      exact h1
    have hnuL : R.νL s = ∑' p : RelPair R.rel, R.νL {p} * s.indicator 1 p := by
      have h1 := lintegral_countable_eq_tsum R R.νL (s.indicator 1)
      rw [lintegral_indicator_one hs] at h1
      exact h1
    rw [hnuR]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    have hp0 := ENNReal.tsum_eq_zero.mp (hnuL ▸ hL0) (swap p)
    by_cases hps : swap p ∈ s
    · have hnu : R.νR {p} = R.νL {swap p} := by
        rw [nuR_singleton_cartan, nuL_singleton_cartan]
      simp only [Set.mem_preimage, hps, Set.indicator_of_mem, Pi.one_apply, mul_one, hnu] at hp0 ⊢
      exact hp0
    · simp [hps]
  have hmem : ∀ ζ : L2R R, MemLp (modularFlipFun R D ζ) 2 R.νR := fun ζ => by
    rw [MemLp, modularFlip_eLpNorm R D ζ]
    exact (Lp.memLp ζ).eLpNorm_lt_top
  apply Lp.ext
  have hae1 : (modularFlipSemilinear R D (modularFlipSemilinear R D ξ) : RelPair R.rel → ℂ) =ᵐ[R.νR]
      modularFlipFun R D (modularFlipSemilinear R D ξ) :=
    (hmem (modularFlipSemilinear R D ξ)).coeFn_toLp
  have hae2 : (fun p => (modularFlipSemilinear R D ξ : RelPair R.rel → ℂ) (swap p)) =ᵐ[R.νR]
      fun p => modularFlipFun R D ξ (swap p) := by
    have hcoe : (modularFlipSemilinear R D ξ : RelPair R.rel → ℂ) =ᵐ[R.νR]
        modularFlipFun R D ξ := (hmem ξ).coeFn_toLp
    exact hswap_qmp.tendsto_ae.eventually hcoe
  filter_upwards [hae1, hae2] with p h1 h2
  rw [h1]
  dsimp only [modularFlipFun]
  change (Real.sqrt (D.toFun p) : ℂ) *
      star ((modularFlipSemilinear R D ξ : RelPair R.rel → ℂ) (swap p)) = (ξ : RelPair R.rel → ℂ) p
  rw [h2]
  dsimp only [modularFlipFun]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have hswap_sq : (⟨((swap p).1.2, (swap p).1.1), R.equiv.symm (swap p).2⟩ : RelPair R.rel) = p := rfl
  rw [hswap_sq, mul_comm ((ξ : RelPair R.rel → ℂ) p), ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (D.pos p).le, D.mul_symm p.2, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- Modular unitary group `Δ^{it}` on `L^2(R, ν_r)`:
`(Δ^{it} ξ)(x, y) = D(x, y)^{it} * ξ(x, y)`. -/
def modularUnitaryFun (D : RadonNikodymOneCocycle R) (t : ℝ) (ξ : RelPair R.rel → ℂ)
    (p : RelPair R.rel) : ℂ :=
  Complex.exp (Complex.I * t * Real.log (D.toFun p)) * ξ p

private lemma modularUnitary_eLpNorm (D : RadonNikodymOneCocycle R) (t : ℝ) (ξ : L2R R) :
    eLpNorm (modularUnitaryFun R D t ξ) 2 R.νR = eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  have hsq : eLpNorm (modularUnitaryFun R D t ξ) 2 R.νR ^ 2 =
      eLpNorm (ξ : RelPair R.rel → ℂ) 2 R.νR ^ 2 := by
    rw [eLpNorm_two_sq_eq R R.νR (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_two_sq_eq R R.νR (Lp.aestronglyMeasurable ξ),
      lintegral_countable_eq_tsum R R.νR, lintegral_countable_eq_tsum R R.νR]
    refine tsum_congr fun p => ?_
    have hunit : ‖Complex.exp (Complex.I * t * Real.log (D.toFun p))‖ₑ = 1 := by
      have hre : Complex.exp (Complex.I * t * Real.log (D.toFun p)) =
          Complex.exp (((t * Real.log (D.toFun p) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hre, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    simp only [modularUnitaryFun, enorm_mul, hunit, one_mul]
  exact ennreal_eq_of_sq_eq hsq

/-- Modular unitary operator `Δ^{it} : L^2(R, ν_r) →ₗᵢ[ℂ] L^2(R, ν_r)` (`t : ℝ`). -/
noncomputable def modularUnitaryOp (D : RadonNikodymOneCocycle R) (t : ℝ) :
    L2R R →ₗᵢ[ℂ] L2R R :=
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  have hmem : ∀ ξ : L2R R, MemLp (modularUnitaryFun R D t ξ) 2 R.νR := fun ξ => by
    rw [MemLp, modularUnitary_eLpNorm R D t ξ]
    exact (Lp.memLp ξ).eLpNorm_lt_top
  { toFun := fun ξ => (hmem ξ).toLp (modularUnitaryFun R D t ξ)
    map_add' := fun ξ η => by
      apply Lp.ext
      filter_upwards [(hmem (ξ + η)).coeFn_toLp, (hmem ξ).coeFn_toLp, (hmem η).coeFn_toLp,
        Lp.coeFn_add ξ η,
        Lp.coeFn_add ((hmem ξ).toLp (modularUnitaryFun R D t ξ))
          ((hmem η).toLp (modularUnitaryFun R D t η))] with p h0 h1 h2 ha hb
      rw [h0, hb, Pi.add_apply, h1, h2]
      dsimp only [modularUnitaryFun]
      rw [ha, Pi.add_apply, mul_add]
    map_smul' := fun c ξ => by
      apply Lp.ext
      filter_upwards [(hmem (c • ξ)).coeFn_toLp, (hmem ξ).coeFn_toLp,
        Lp.coeFn_smul c ξ,
        Lp.coeFn_smul c ((hmem ξ).toLp (modularUnitaryFun R D t ξ))] with p h0 h1 hsm1 hsm2
      dsimp only [RingHom.id_apply]
      rw [h0, hsm2, Pi.smul_apply, smul_eq_mul, h1]
      dsimp only [modularUnitaryFun]
      rw [hsm1, Pi.smul_apply, smul_eq_mul]
      ring
    norm_map' := fun ξ => by
      change ‖(hmem ξ).toLp (modularUnitaryFun R D t ξ)‖ = ‖ξ‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem ξ).coeFn_toLp,
        modularUnitary_eLpNorm R D t ξ] }

theorem modularUnitaryOp_zero (D : RadonNikodymOneCocycle R) (ξ : L2R R) :
    modularUnitaryOp R D 0 ξ = ξ := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  have hmem : MemLp (modularUnitaryFun R D 0 ξ) 2 R.νR := by
    rw [MemLp, modularUnitary_eLpNorm R D 0 ξ]
    exact (Lp.memLp ξ).eLpNorm_lt_top
  apply Lp.ext
  filter_upwards [hmem.coeFn_toLp] with p hp
  change ((modularUnitaryOp R D 0 ξ : L2R R) : RelPair R.rel → ℂ) p = (ξ : RelPair R.rel → ℂ) p
  rw [show (modularUnitaryOp R D 0 ξ : L2R R) = hmem.toLp (modularUnitaryFun R D 0 ξ) from rfl, hp]
  simp [modularUnitaryFun]

theorem modularUnitaryOp_add (D : RadonNikodymOneCocycle R) (s t : ℝ) (ξ : L2R R) :
    modularUnitaryOp R D (s + t) ξ = modularUnitaryOp R D s (modularUnitaryOp R D t ξ) := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  have hmem : ∀ (u : ℝ) (ζ : L2R R), MemLp (modularUnitaryFun R D u ζ) 2 R.νR := fun u ζ => by
    rw [MemLp, modularUnitary_eLpNorm R D u ζ]
    exact (Lp.memLp ζ).eLpNorm_lt_top
  apply Lp.ext
  filter_upwards [(hmem (s + t) ξ).coeFn_toLp,
    (hmem s (modularUnitaryOp R D t ξ)).coeFn_toLp, (hmem t ξ).coeFn_toLp] with p h1 h2 h3
  change ((modularUnitaryOp R D (s + t) ξ : L2R R) : RelPair R.rel → ℂ) p =
    ((modularUnitaryOp R D s (modularUnitaryOp R D t ξ) : L2R R) : RelPair R.rel → ℂ) p
  rw [show (modularUnitaryOp R D (s + t) ξ : L2R R) = (hmem (s + t) ξ).toLp _ from rfl,
    show (modularUnitaryOp R D s (modularUnitaryOp R D t ξ) : L2R R) =
      (hmem s (modularUnitaryOp R D t ξ)).toLp _ from rfl, h1, h2]
  dsimp only [modularUnitaryFun]
  rw [show (modularUnitaryOp R D t ξ : RelPair R.rel → ℂ) p = _ from h3]
  dsimp only [modularUnitaryFun]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem modularUnitaryOp_comm_diagMulOp (D : RadonNikodymOneCocycle R) (t : ℝ)
    (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc R.X R.μ) :
    (modularUnitaryOp R D t).toContinuousLinearMap * diagMulOp R f =
      diagMulOp R f * (modularUnitaryOp R D t).toContinuousLinearMap := by
  have _ : Countable (RelPair R.rel) := countable_relPair_mod R
  have hmem : ∀ ζ : L2R R, MemLp (modularUnitaryFun R D t ζ) 2 R.νR := fun ζ => by
    rw [MemLp, modularUnitary_eLpNorm R D t ζ]
    exact (Lp.memLp ζ).eLpNorm_lt_top
  apply ContinuousLinearMap.ext
  intro ξ
  apply Lp.ext
  filter_upwards [(hmem (diagMulOp R f ξ)).coeFn_toLp, diagMulOp_apply_ae R f ξ,
    diagMulOp_apply_ae R f (modularUnitaryOp R D t ξ), (hmem ξ).coeFn_toLp] with p h1 h2 h3 h4
  change ((modularUnitaryOp R D t (diagMulOp R f ξ) : L2R R) : RelPair R.rel → ℂ) p =
    ((diagMulOp R f (modularUnitaryOp R D t ξ) : L2R R) : RelPair R.rel → ℂ) p
  rw [show (modularUnitaryOp R D t (diagMulOp R f ξ) : L2R R) = (hmem (diagMulOp R f ξ)).toLp _ from rfl,
    h1, h3]
  dsimp only [modularUnitaryFun]
  rw [h2, show (modularUnitaryOp R D t ξ : RelPair R.rel → ℂ) p = _ from h4]
  dsimp only [modularUnitaryFun]
  ring

end DiscreteModular

end ModularTheory

/-! ### Feldman–Moore Classification Package (`BUCKET 2/3`) & Separations -/

section ClassificationAndSeparations

/-- Structured Feldman–Moore II classification package (`BUCKET 2/3`) recording a
measured equivalence relation `R`, its Radon–Nikodym 1-cocycle `D`, normalized 2-cocycle `σ`,
von Neumann algebra `M = W*(R, σ)`, diagonal Cartan MASA `A ≤ M`, faithful normal conditional
expectation, and modular automorphism flow. -/
def FeldmanMooreClassificationPackage : Type 1 :=
  Σ (R : CountableMeasuredEquivRelation.{0})
    (_D : RadonNikodymOneCocycle R)
    (σ : NormalizedGroupoidTwoCocycle R)
    (M : VonNeumannAlgebra (L2R R))
    (A : VonNeumannAlgebra (L2R R))
    (condExp : (L2R R →L[ℂ] L2R R) → (L2R R →L[ℂ] L2R R))
    (modularUnitary : ℝ → (L2R R →ₗᵢ[ℂ] L2R R)),
    Σ' (instCountable : Countable R.X) (instMeasSingleton : MeasurableSingletonClass R.X),
      { _h : Nonempty R.X //
        (∀ x : R.X, 0 < R.μ {x}) ∧
        M = @feldmanMooreVonNeumannAlgebra R instCountable instMeasSingleton σ ∧
        A = diagonalCartanSubalgebra R ∧
        A ≤ M ∧
        (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        (∀ T ∈ M, T ∈ A.commutant → T ∈ A) ∧
        (∀ T, condExp T ∈ A) ∧
        (∀ T ∈ M, T.IsPositive → condExp T = 0 → T = 0) ∧
        (∀ s t ξ, modularUnitary (s + t) ξ = modularUnitary s (modularUnitary t ξ)) }

namespace FeldmanMooreClassificationPackage

def R (P : FeldmanMooreClassificationPackage) : CountableMeasuredEquivRelation.{0} := P.1

def D (P : FeldmanMooreClassificationPackage) : RadonNikodymOneCocycle P.R := P.2.1

def σ (P : FeldmanMooreClassificationPackage) : NormalizedGroupoidTwoCocycle P.R := P.2.2.1

def M (P : FeldmanMooreClassificationPackage) : VonNeumannAlgebra (L2R P.R) := P.2.2.2.1

def A (P : FeldmanMooreClassificationPackage) : VonNeumannAlgebra (L2R P.R) := P.2.2.2.2.1

def condExp (P : FeldmanMooreClassificationPackage) :
    (L2R P.R →L[ℂ] L2R P.R) → (L2R P.R →L[ℂ] L2R P.R) :=
  P.2.2.2.2.2.1

def modularUnitary (P : FeldmanMooreClassificationPackage) :
    ℝ → (L2R P.R →ₗᵢ[ℂ] L2R P.R) :=
  P.2.2.2.2.2.2.1

theorem instCountable (P : FeldmanMooreClassificationPackage) : Countable P.R.X :=
  P.2.2.2.2.2.2.2.1

theorem instMeasSingleton (P : FeldmanMooreClassificationPackage) :
    MeasurableSingletonClass P.R.X :=
  P.2.2.2.2.2.2.2.2.1

theorem instNonempty (P : FeldmanMooreClassificationPackage) : Nonempty P.R.X :=
  P.2.2.2.2.2.2.2.2.2.1

theorem muPos (P : FeldmanMooreClassificationPackage) : ∀ x : P.R.X, 0 < P.R.μ {x} :=
  P.2.2.2.2.2.2.2.2.2.2.1

theorem hM_def (P : FeldmanMooreClassificationPackage) :
    P.M = @feldmanMooreVonNeumannAlgebra P.R P.instCountable P.instMeasSingleton P.σ :=
  P.2.2.2.2.2.2.2.2.2.2.2.1

theorem hA_def (P : FeldmanMooreClassificationPackage) :
    P.A = diagonalCartanSubalgebra P.R :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem le (P : FeldmanMooreClassificationPackage) : P.A ≤ P.M :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem abelian (P : FeldmanMooreClassificationPackage) :
    ∀ x ∈ P.A, ∀ y ∈ P.A, x * y = y * x :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem masa (P : FeldmanMooreClassificationPackage) :
    ∀ T ∈ P.M, T ∈ P.A.commutant → T ∈ P.A :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem condExp_mem (P : FeldmanMooreClassificationPackage) :
    ∀ T, P.condExp T ∈ P.A :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem condExp_faithful (P : FeldmanMooreClassificationPackage) :
    ∀ T ∈ P.M, T.IsPositive → P.condExp T = 0 → T = 0 :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem modularUnitary_add (P : FeldmanMooreClassificationPackage) :
    ∀ s t ξ, P.modularUnitary (s + t) ξ = P.modularUnitary s (P.modularUnitary t ξ) :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def mk (R : CountableMeasuredEquivRelation.{0})
    [instCountable : Countable R.X]
    [instMeasSingleton : MeasurableSingletonClass R.X]
    (instNonempty : Nonempty R.X)
    (muPos : ∀ x : R.X, 0 < R.μ {x})
    (D : RadonNikodymOneCocycle R)
    (σ : NormalizedGroupoidTwoCocycle R)
    (M : VonNeumannAlgebra (L2R R))
    (A : VonNeumannAlgebra (L2R R))
    (hM_def : M = feldmanMooreVonNeumannAlgebra R σ)
    (hA_def : A = diagonalCartanSubalgebra R)
    (le : A ≤ M)
    (abelian : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (masa : ∀ T ∈ M, T ∈ A.commutant → T ∈ A)
    (condExp : (L2R R →L[ℂ] L2R R) → (L2R R →L[ℂ] L2R R))
    (condExp_mem : ∀ T, condExp T ∈ A)
    (condExp_faithful : ∀ T ∈ M, T.IsPositive → condExp T = 0 → T = 0)
    (modularUnitary : ℝ → (L2R R →ₗᵢ[ℂ] L2R R))
    (modularUnitary_add : ∀ s t ξ, modularUnitary (s + t) ξ = modularUnitary s (modularUnitary t ξ)) :
    FeldmanMooreClassificationPackage :=
  ⟨R, D, σ, M, A, condExp, modularUnitary, ⟨instCountable, instMeasSingleton, ⟨instNonempty,
    muPos, hM_def, hA_def, le, abelian, masa, condExp_mem, condExp_faithful, modularUnitary_add⟩⟩⟩

end FeldmanMooreClassificationPackage

/-- Constructive `FeldmanMooreClassificationPackage` witness built from
`twoPointNonUnimodularRelation`, `twoPointNonUnimodularRNDeriv`, and `trivialTwoCocycle`
(OpenGauss T17 witness). -/
noncomputable def twoPointNonUnimodular_classificationPackage :
    FeldmanMooreClassificationPackage :=
  @FeldmanMooreClassificationPackage.mk
    twoPointNonUnimodularRelation
    (inferInstanceAs (Countable (Fin 2)))
    ⟨fun _ => trivial⟩
    ⟨(0 : Fin 2)⟩
    twoPointNonUnimodular_mu_pos
    twoPointNonUnimodularRNDeriv
    (trivialTwoCocycle twoPointNonUnimodularRelation)
    (@feldmanMooreVonNeumannAlgebra twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
      (trivialTwoCocycle twoPointNonUnimodularRelation))
    (diagonalCartanSubalgebra twoPointNonUnimodularRelation)
    rfl
    rfl
    (@diagonalCartanSubalgebra_le_feldmanMoore twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
      (trivialTwoCocycle twoPointNonUnimodularRelation))
    (diagonalCartanSubalgebra_abelian twoPointNonUnimodularRelation)
    (fun T hTM hTA =>
      @diagonalCartanSubalgebra_masa twoPointNonUnimodularRelation
        (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
        twoPointNonUnimodular_mu_pos
        (trivialTwoCocycle twoPointNonUnimodularRelation) T hTM hTA)
    (@diagCondExpOp twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩ twoPointNonUnimodular_mu_pos)
    (@diagCondExpOp_mem_diagonal twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩ _)
    (fun T hTM hPos hE0 =>
      @diagCondExpOp_faithful twoPointNonUnimodularRelation
        (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩ _
        (trivialTwoCocycle twoPointNonUnimodularRelation) T hTM hPos hE0)
    (@modularUnitaryOp twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩ twoPointNonUnimodularRNDeriv)
    (@modularUnitaryOp_add twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩ twoPointNonUnimodularRNDeriv)

/-- Separation from `InfoGeometry.Categorical.FinitePairGroupoidConvolution`:
unlike unweighted finite pair-groupoid matrix convolution (`toMatrix`, uniform counting
weight and `σ = 1`), `MeasuredGroupoidCocycle` carries genuinely non-unimodular
Radon–Nikodym 1-cocycles (`D(0, 1) = 1 / 2 ≠ 1`) and nontrivial `Circle`-valued 2-cocycles. -/
theorem separation_from_finitePairGroupoidConvolution :
    twoPointNonUnimodularRNDeriv.toFun ⟨(twoPointPt 0, twoPointPt 1), trivial⟩ ≠ 1 ∧
      ∃ (t₁ t₂ t₃ t₄ : RelTriple kleinFourRelation.rel),
        kleinFourTwoCocycle.toFun t₁ ≠ 1 ∨
          kleinFourTwoCocycle.toFun t₂ ≠ 1 ∨
          kleinFourTwoCocycle.toFun t₃ ≠ 1 ∨
          kleinFourTwoCocycle.toFun t₄ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [twoPointNonUnimodular_rnDeriv_ne_one]
    norm_num
  · let t0 : RelTriple kleinFourRelation.rel :=
      ⟨(kleinFourPt (0, 0), kleinFourPt (1, 1), kleinFourPt (1, 0)), trivial, trivial⟩
    exact ⟨t0, t0, t0, t0, Or.inl kleinFourTwoCocycle_nontrivial⟩

/-- Separation from `InfoGeometry.OperatorAlgebra.TwistedCrossedProduct`:
any `CountableMeasuredEquivRelation` produces a principal discrete measured groupoid
(`toDiscreteMeasuredGroupoid_principal`), whereas nontrivial-isotropy groupoids
(`zmod2SingleObjGroupoid`) violate principality (`zmod2SingleObjGroupoid_not_principal`),
and `TwistedCrossedProduct` only encodes single-group actions `A ⋊_α G`. -/
theorem separation_from_twistedCrossedProduct :
    (∀ x : (@toDiscreteMeasuredGroupoid twoPointNonUnimodularRelation
        (inferInstanceAs (Countable (Fin 2)))).Obj,
        Subsingleton (x ⟶ x)) ∧
      ¬ (∀ x : zmod2SingleObjGroupoid.Obj, Subsingleton (x ⟶ x)) :=
  ⟨@toDiscreteMeasuredGroupoid_principal twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))),
    zmod2SingleObjGroupoid_not_principal⟩

end ClassificationAndSeparations

end CartanAndModular

section Gate25Witnesses

/-- Zero-binder constructive witness for `CountableMeasuredEquivRelation` (OpenGauss T17). -/
def twoPointNonUnimodular_witness : CountableMeasuredEquivRelation :=
  twoPointNonUnimodularRelation

/-- Zero-binder constructive witness for `DiscreteMeasuredGroupoid` (OpenGauss T17). -/
def zmod2SingleObjGroupoid_witness : DiscreteMeasuredGroupoid :=
  zmod2SingleObjGroupoid

/-- Zero-binder constructive witness for `PairRelObj` (OpenGauss T17). -/
def twoPointPairRelObj_witness : PairRelObj twoPointNonUnimodularRelation :=
  PairRelObj.mk (twoPointPt 0)

/-- Zero-binder constructive witness for `TwistedRelationKernel` (OpenGauss T17). -/
noncomputable def twoPointKernel_witness : TwistedRelationKernel twoPointNonUnimodularRelation :=
  singlePairKernel twoPointNonUnimodularRelation (twoPointPt 0) (twoPointPt 1) trivial

/-- Zero-binder constructive witness for `TwistedConvolutionAlgebra` (OpenGauss T17). -/
noncomputable def twoPointAlgebra_witness :
    TwistedConvolutionAlgebra twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) :=
  TwistedConvolutionAlgebra.mk
    (singlePairKernel twoPointNonUnimodularRelation (twoPointPt 0) (twoPointPt 1) trivial)

end Gate25Witnesses

end InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
