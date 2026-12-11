/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteActionVariation
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Order

set_option autoImplicit false

namespace InfoGeometry.CausalFermion

open scoped BigOperators ENNReal Topology

/-- The finite atomic measure associated to weights accompanied by an explicit
nonnegativity certificate. The integral theorems below do not require unit
total mass. -/
noncomputable def finiteAtomicWeightMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) : MeasureTheory.Measure M :=
  MeasureTheory.Measure.sum
    (fun x : M =>
      ((NNReal.mk (w x) (hw x) : NNReal) : ENNReal) • MeasureTheory.Measure.dirac x)

private theorem finiteAtomicWeight_coe {M : Type*} (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (x : M) :
    ((NNReal.mk (w x) (hw x) : NNReal) : ENNReal) = ENNReal.ofReal (w x) := by
  rw [ENNReal.coe_nnreal_eq]
  simp

/-- Total mass of the finite atomic weight measure. -/
theorem finiteAtomicWeightMeasure_univ {M : Type*} [Fintype M]
    [MeasurableSpace M] (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    finiteAtomicWeightMeasure w hw Set.univ = ENNReal.ofReal (∑ x : M, w x) := by
  rw [finiteAtomicWeightMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  rw [tsum_fintype]
  simp only [MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  calc
    (∑ x : M, ((NNReal.mk (w x) (hw x) : NNReal) : ENNReal)) =
        ∑ x : M, ENNReal.ofReal (w x) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact finiteAtomicWeight_coe w hw x
    _ = ENNReal.ofReal (∑ x : M, w x) := by
      symm
      simpa using (ENNReal.ofReal_sum_of_nonneg
        (s := Finset.univ) (f := w) (by intro x hx; exact hw x))

/-- The mass of a singleton is exactly its certified nonnegative site weight. -/
theorem finiteAtomicWeightMeasure_singleton {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) (x : M) :
    finiteAtomicWeightMeasure w hw {x} = ENNReal.ofReal (w x) := by
  rw [finiteAtomicWeightMeasure, MeasureTheory.Measure.sum_smul_dirac_singleton]
  exact finiteAtomicWeight_coe w hw x

/-- On an explicitly discrete finite site space, the support of the atomic
measure consists exactly of the sites with positive weight. Finiteness alone
does not choose a topology, so discreteness is an explicit hypothesis. -/
theorem finiteAtomicWeightMeasure_support_eq_positive {M : Type*} [Fintype M]
    [TopologicalSpace M] [DiscreteTopology M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (finiteAtomicWeightMeasure w hw).support = {x | 0 < w x} := by
  ext x
  rw [MeasureTheory.Measure.mem_support_iff_forall]
  constructor
  · intro hx
    have hsingle : ({x} : Set M) ∈ 𝓝 x := by simp [nhds_discrete]
    have hpos := hx {x} hsingle
    rw [finiteAtomicWeightMeasure_singleton w hw x] at hpos
    exact ENNReal.ofReal_pos.mp hpos
  · intro hx U hU
    have hxU : x ∈ U := by simpa [nhds_discrete] using hU
    have hsub : ({x} : Set M) ⊆ U := by
      intro y hy
      simpa only [Set.mem_singleton_iff] using hy ▸ hxU
    have hmono : finiteAtomicWeightMeasure w hw {x} ≤
        finiteAtomicWeightMeasure w hw U := MeasureTheory.measure_mono hsub
    rw [finiteAtomicWeightMeasure_singleton w hw x] at hmono
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hx) hmono

/-- Push a finite atomic site measure into a target space. Keeping the source
indexed sum makes collisions in `φ` aggregate their masses automatically. -/
noncomputable def finiteAtomicImageMeasure {M X : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSpace X] [MeasurableSingletonClass M]
    (φ : M → X) (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) : MeasureTheory.Measure X :=
  MeasureTheory.Measure.map φ (finiteAtomicWeightMeasure w hw)

/-- The pushforward of a finite atomic measure is the corresponding finite
source-indexed sum of target Dirac masses. -/
theorem finiteAtomicImageMeasure_eq_sum_dirac {M X : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSpace X] [MeasurableSingletonClass M]
    [MeasurableSingletonClass X]
    (φ : M → X) (hφ : Measurable φ) (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    finiteAtomicImageMeasure φ w hw =
      MeasureTheory.Measure.sum (fun x : M =>
        ENNReal.ofReal (w x) • MeasureTheory.Measure.dirac (φ x)) := by
  rw [finiteAtomicImageMeasure, finiteAtomicWeightMeasure]
  rw [MeasureTheory.Measure.map_sum hφ.aemeasurable]
  congr 1
  funext x
  rw [MeasureTheory.Measure.map_smul _ hφ.aemeasurable,
    MeasureTheory.Measure.map_dirac' hφ]
  congr 1
  rw [ENNReal.coe_nnreal_eq]
  simp

/-- Bochner integration against a finite atomic image measure reduces to the
source-indexed weighted sum. This identity remains valid when `φ` is not
injective: the Dirac masses aggregate on fibers, while the right-hand side
retains each source contribution. Measurable singletons on the target suffice
for the finite Dirac integral formula; no global measurability assumption on
`f` is needed. -/
theorem integral_finiteAtomicImageMeasure {M X : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : M → X) (hφ : Measurable φ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    ∫ x, f x ∂finiteAtomicImageMeasure φ w hw =
      ∑ x : M, w x * f (φ x) := by
  rw [finiteAtomicImageMeasure_eq_sum_dirac φ hφ w hw]
  rw [MeasureTheory.integral_sum_dirac]
  · rw [tsum_fintype]
    simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  · intro x
    exact ENNReal.ofReal_ne_top

/-- The support of the pushforward consists exactly of images of positive
weight sites. No injectivity assumption is needed: positive weights on any
fiber contribute to the same target atom. The target is T1, and its open sets
are assumed measurable so that topological support agrees with pushforward
measure on the neighborhoods used in the proof. -/
theorem finiteAtomicImageMeasure_support_eq_positive_image
    {M X : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSingletonClass M]
    [MeasurableSingletonClass X] [TopologicalSpace X] [T1Space X]
    [OpensMeasurableSpace X]
    (φ : M → X) (hφ : Measurable φ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (finiteAtomicImageMeasure φ w hw).support = φ '' {x | 0 < w x} := by
  rw [finiteAtomicImageMeasure_eq_sum_dirac φ hφ w hw]
  classical
  let P : Set M := {x | 0 < w x}
  let S : Set X := φ '' P
  have hPfin : P.Finite := Set.toFinite P
  have hSfin : S.Finite := hPfin.image φ
  have hSclosed : IsClosed S := hSfin.isClosed
  ext y
  rw [MeasureTheory.Measure.mem_support_iff_forall]
  constructor
  · intro hy
    by_contra hyS
    have hUopen : IsOpen Sᶜ := hSclosed.isOpen_compl
    have hUy : Sᶜ ∈ 𝓝 y := hUopen.mem_nhds hyS
    have hzero :
        MeasureTheory.Measure.sum (fun x : M =>
          ENNReal.ofReal (w x) • MeasureTheory.Measure.dirac (φ x)) Sᶜ = 0 := by
      rw [MeasureTheory.Measure.sum_apply _ hUopen.measurableSet, tsum_fintype]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hpos : 0 < w x
      · have him : φ x ∈ S := ⟨x, hpos, rfl⟩
        simp [MeasureTheory.Measure.smul_apply, him]
      · have hzeroW : w x = 0 := le_antisymm (not_lt.mp hpos) (hw x)
        simp [hzeroW]
    exact (hy Sᶜ hUy).ne' hzero
  · rintro ⟨x, hxpos, rfl⟩ U hU
    have hxin : φ x ∈ U := mem_of_mem_nhds hU
    have hsingleton : ({φ x} : Set X) ⊆ U := by
      intro z hz
      simpa only [Set.mem_singleton_iff] using hz ▸ hxin
    have hmono :
        MeasureTheory.Measure.sum (fun x : M =>
          ENNReal.ofReal (w x) • MeasureTheory.Measure.dirac (φ x)) {φ x} ≤
        MeasureTheory.Measure.sum (fun x : M =>
          ENNReal.ofReal (w x) • MeasureTheory.Measure.dirac (φ x)) U :=
      MeasureTheory.measure_mono hsingleton
    have hterm : 0 < ENNReal.ofReal (w x) := ENNReal.ofReal_pos.mpr hxpos
    let atomMass : M → ENNReal := fun z =>
      ENNReal.ofReal (w z) * MeasureTheory.Measure.dirac (φ z) {φ x}
    have hle : ENNReal.ofReal (w x) ≤
        MeasureTheory.Measure.sum (fun x : M =>
          ENNReal.ofReal (w x) • MeasureTheory.Measure.dirac (φ x)) {φ x} := by
      rw [MeasureTheory.Measure.sum_apply _ (measurableSet_singleton (φ x)), tsum_fintype]
      have hmem : x ∈ Finset.univ := Finset.mem_univ x
      calc
        ENNReal.ofReal (w x) =
            ENNReal.ofReal (w x) *
              MeasureTheory.Measure.dirac (φ x) {φ x} := by simp
        _ ≤ ∑ z : M, atomMass z := by
          change atomMass x ≤ ∑ z : M, atomMass z
          exact Finset.single_le_sum_of_canonicallyOrdered hmem
        _ = _ := by
          simp [atomMass, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    exact lt_of_lt_of_le hterm (le_trans hle hmono)

/-- Normalized nonnegative finite weights determine a native probability
measure by the atomic construction above. -/
noncomputable def finiteAtomicProbabilityMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] (w : M → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x : M, w x = 1) : MeasureTheory.ProbabilityMeasure M :=
  ⟨finiteAtomicWeightMeasure w hw,
    (MeasureTheory.isProbabilityMeasure_iff).2 (by
      rw [finiteAtomicWeightMeasure_univ w hw, hwsum]
      simp)⟩

/-- Bochner integral against the finite atomic weight measure is the weighted
finite sum. The carrier is assumed to have measurable singletons; finite
support makes every real-valued integrand integrable. -/
theorem integral_finiteAtomicWeightMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (w f : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∫ x, f x ∂finiteAtomicWeightMeasure w hw = ∑ x : M, w x * f x := by
  rw [finiteAtomicWeightMeasure, MeasureTheory.integral_sum_dirac]
  · rw [tsum_fintype]
    simp_rw [finiteAtomicWeight_coe w hw, ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  · intro x
    exact ENNReal.coe_ne_top

/-- The iterated Bochner integral of the point-pair kernel against the finite
atomic measure is exactly the finite discrete CFS action. No positivity of
the kernel is needed; nonnegative weights ensure the real atomic masses have
the intended values. -/
theorem iterated_integral_finiteAtomicWeightMeasure_eq_action
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] [MeasurableSpace M]
    [MeasurableSingletonClass M] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    ∫ x, (∫ y, finiteDiscreteCausalKernel n κ η E x y
      ∂finiteAtomicWeightMeasure w hw) ∂finiteAtomicWeightMeasure w hw =
      finiteDiscreteCausalAction n κ η E w := by
  calc
    ∫ x, (∫ y, finiteDiscreteCausalKernel n κ η E x y
        ∂finiteAtomicWeightMeasure w hw) ∂finiteAtomicWeightMeasure w hw =
      ∑ x : M, w x *
        (∫ y, finiteDiscreteCausalKernel n κ η E x y
          ∂finiteAtomicWeightMeasure w hw) :=
      integral_finiteAtomicWeightMeasure w _ hw
    _ = ∑ x : M, w x *
        (∑ y : M, w y * finiteDiscreteCausalKernel n κ η E x y) := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact integral_finiteAtomicWeightMeasure w _ hw
    _ = finiteDiscreteCausalAction n κ η E w := by
      unfold finiteDiscreteCausalAction
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [finiteDiscreteCausalKernel]
      simp only [mul_assoc]

end InfoGeometry.CausalFermion
