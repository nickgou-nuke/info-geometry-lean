/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.FiniteParityHomotopySupertrace
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.LinearAlgebra.TraceKernelRangeTransport

noncomputable section

namespace InfoGeometry.OperatorAlgebra.FiniteParityComplex

namespace TwoPeriodicComplex

open InfoGeometry.LinearAlgebra

variable {Vplus Vminus : Type*}
variable [AddCommGroup Vplus] [Module ℝ Vplus]
variable [AddCommGroup Vminus] [Module ℝ Vminus]

namespace Hom

variable {C : TwoPeriodicComplex Vplus Vminus}

theorem positiveCarrierTrace_eq_cycle_add_range
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ Vplus f.positive =
      LinearMap.trace ℝ (LinearMap.ker C.dPlus) f.positiveCycleMap +
        LinearMap.trace ℝ (LinearMap.range C.dPlus)
          (TraceKernelRangeTransport.rangeRestriction
            C.dPlus f.positive f.negative f.commutes_dPlus) := by
  calc
    LinearMap.trace ℝ Vplus f.positive =
        LinearMap.trace ℝ (LinearMap.ker C.dPlus) f.positiveCycleMap +
          LinearMap.trace ℝ (Vplus ⧸ LinearMap.ker C.dPlus)
            (TraceKernelRangeTransport.quotientByKernelMap
              C.dPlus f.positive f.negative f.commutes_dPlus) := by
      have hcycle : f.positiveCycleMap =
          TraceInvariantSubmodule.invariantRestriction f.positive
            (LinearMap.ker C.dPlus)
            (TraceKernelRangeTransport.kernel_invariant
              C.dPlus f.positive f.negative f.commutes_dPlus) := by
        ext x
        rfl
      rw [hcycle]
      simpa [TraceInvariantSubmodule.invariantQuotientMap,
        TraceKernelRangeTransport.quotientByKernelMap] using
        (TraceInvariantSubmodule.trace_eq_trace_restriction_add_trace_quotient
          f.positive (LinearMap.ker C.dPlus)
          (TraceKernelRangeTransport.kernel_invariant
            C.dPlus f.positive f.negative f.commutes_dPlus))
    _ = _ := by
      rw [TraceKernelRangeTransport.trace_quotientByKernel_eq_trace_rangeRestriction
        C.dPlus f.positive f.negative f.commutes_dPlus]

theorem negativeCarrierTrace_eq_cycle_add_range
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ Vminus f.negative =
      LinearMap.trace ℝ (LinearMap.ker C.dMinus) f.negativeCycleMap +
        LinearMap.trace ℝ (LinearMap.range C.dMinus)
          (TraceKernelRangeTransport.rangeRestriction
            C.dMinus f.negative f.positive f.commutes_dMinus) := by
  calc
    LinearMap.trace ℝ Vminus f.negative =
        LinearMap.trace ℝ (LinearMap.ker C.dMinus) f.negativeCycleMap +
          LinearMap.trace ℝ (Vminus ⧸ LinearMap.ker C.dMinus)
            (TraceKernelRangeTransport.quotientByKernelMap
              C.dMinus f.negative f.positive f.commutes_dMinus) := by
      have hcycle : f.negativeCycleMap =
          TraceInvariantSubmodule.invariantRestriction f.negative
            (LinearMap.ker C.dMinus)
            (TraceKernelRangeTransport.kernel_invariant
              C.dMinus f.negative f.positive f.commutes_dMinus) := by
        ext x
        rfl
      rw [hcycle]
      simpa [TraceInvariantSubmodule.invariantQuotientMap,
        TraceKernelRangeTransport.quotientByKernelMap] using
        (TraceInvariantSubmodule.trace_eq_trace_restriction_add_trace_quotient
          f.negative (LinearMap.ker C.dMinus)
          (TraceKernelRangeTransport.kernel_invariant
            C.dMinus f.negative f.positive f.commutes_dMinus))
    _ = _ := by
      rw [TraceKernelRangeTransport.trace_quotientByKernel_eq_trace_rangeRestriction
        C.dMinus f.negative f.positive f.commutes_dMinus]

theorem positiveCycleTrace_eq_boundary_add_cohomology
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ (LinearMap.ker C.dPlus) f.positiveCycleMap =
      LinearMap.trace ℝ C.positiveBoundaries
          (TraceInvariantSubmodule.invariantRestriction
            f.positiveCycleMap C.positiveBoundaries
            f.maps_positiveBoundaries) +
        LinearMap.trace ℝ C.PositiveCohomology
          f.positiveCohomologyMap := by
  change LinearMap.trace ℝ (LinearMap.ker C.dPlus) f.positiveCycleMap =
    LinearMap.trace ℝ C.positiveBoundaries
      (TraceInvariantSubmodule.invariantRestriction f.positiveCycleMap
        C.positiveBoundaries f.maps_positiveBoundaries) +
    LinearMap.trace ℝ (LinearMap.ker C.dPlus ⧸ C.positiveBoundaries)
      (C.positiveBoundaries.mapQ C.positiveBoundaries f.positiveCycleMap
        f.maps_positiveBoundaries)
  exact TraceInvariantSubmodule.trace_eq_trace_restriction_add_trace_quotient
    f.positiveCycleMap C.positiveBoundaries f.maps_positiveBoundaries

theorem negativeCycleTrace_eq_boundary_add_cohomology
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ (LinearMap.ker C.dMinus) f.negativeCycleMap =
      LinearMap.trace ℝ C.negativeBoundaries
          (TraceInvariantSubmodule.invariantRestriction
            f.negativeCycleMap C.negativeBoundaries
            f.maps_negativeBoundaries) +
        LinearMap.trace ℝ C.NegativeCohomology
          f.negativeCohomologyMap := by
  change LinearMap.trace ℝ (LinearMap.ker C.dMinus) f.negativeCycleMap =
    LinearMap.trace ℝ C.negativeBoundaries
      (TraceInvariantSubmodule.invariantRestriction f.negativeCycleMap
        C.negativeBoundaries f.maps_negativeBoundaries) +
    LinearMap.trace ℝ (LinearMap.ker C.dMinus ⧸ C.negativeBoundaries)
      (C.negativeBoundaries.mapQ C.negativeBoundaries f.negativeCycleMap
        f.maps_negativeBoundaries)
  exact TraceInvariantSubmodule.trace_eq_trace_restriction_add_trace_quotient
    f.negativeCycleMap C.negativeBoundaries f.maps_negativeBoundaries

theorem positiveBoundaryTrace_eq_range
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ C.positiveBoundaries
        (TraceInvariantSubmodule.invariantRestriction
          f.positiveCycleMap C.positiveBoundaries
          f.maps_positiveBoundaries) =
      LinearMap.trace ℝ (LinearMap.range C.dMinus)
        (TraceKernelRangeTransport.rangeRestriction
          C.dMinus f.negative f.positive f.commutes_dMinus) := by
  let T : Module.End ℝ C.positiveBoundaries :=
    TraceInvariantSubmodule.invariantRestriction
      f.positiveCycleMap C.positiveBoundaries f.maps_positiveBoundaries
  have hconj :
      C.positiveBoundaryEquivRange.conj T =
        TraceKernelRangeTransport.rangeRestriction
          C.dMinus f.negative f.positive f.commutes_dMinus := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [← hconj]
  exact (LinearMap.trace_conj' T C.positiveBoundaryEquivRange).symm

theorem negativeBoundaryTrace_eq_range
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ C.negativeBoundaries
        (TraceInvariantSubmodule.invariantRestriction
          f.negativeCycleMap C.negativeBoundaries
          f.maps_negativeBoundaries) =
      LinearMap.trace ℝ (LinearMap.range C.dPlus)
        (TraceKernelRangeTransport.rangeRestriction
          C.dPlus f.positive f.negative f.commutes_dPlus) := by
  let T : Module.End ℝ C.negativeBoundaries :=
    TraceInvariantSubmodule.invariantRestriction
      f.negativeCycleMap C.negativeBoundaries f.maps_negativeBoundaries
  have hconj :
      C.negativeBoundaryEquivRange.conj T =
        TraceKernelRangeTransport.rangeRestriction
          C.dPlus f.positive f.negative f.commutes_dPlus := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [← hconj]
  exact (LinearMap.trace_conj' T C.negativeBoundaryEquivRange).symm

theorem hopfTrace
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    f.carrierSupertrace = f.cohomologySupertrace := by
  rw [carrierSupertrace, cohomologySupertrace,
    positiveCarrierTrace_eq_cycle_add_range,
    negativeCarrierTrace_eq_cycle_add_range,
    positiveCycleTrace_eq_boundary_add_cohomology,
    negativeCycleTrace_eq_boundary_add_cohomology,
    positiveBoundaryTrace_eq_range,
    negativeBoundaryTrace_eq_range]
  ring

/-- A nonzero supertrace of a chain endomorphism is detected by an actual
cohomology class. At least one of the induced maps on the two native cycle
quotients has a nonzero value. -/
theorem exists_cohomology_image_ne_zero_of_carrierSupertrace_ne_zero
    (f : Hom C C)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus]
    (htrace : f.carrierSupertrace ≠ 0) :
    (∃ x : C.PositiveCohomology, f.positiveCohomologyMap x ≠ 0) ∨
      (∃ x : C.NegativeCohomology, f.negativeCohomologyMap x ≠ 0) := by
  classical
  by_contra h
  push_neg at h
  have hplus : f.positiveCohomologyMap = 0 := by
    ext x
    exact h.1 x
  have hminus : f.negativeCohomologyMap = 0 := by
    ext x
    exact h.2 x
  apply htrace
  rw [hopfTrace, cohomologySupertrace, hplus, hminus, map_zero, map_zero, sub_self]

/-- The finite Hopf trace identity applies to every iterate of a chain
endomorphism. Its terms are the actual traces of the iterated carrier and
induced cohomology maps. -/
theorem hopfTrace_iterate
    (f : Hom C C) (n : ℕ)
    [FiniteDimensional ℝ Vplus]
    [FiniteDimensional ℝ Vminus] :
    LinearMap.trace ℝ Vplus (f.positive ^ n) -
        LinearMap.trace ℝ Vminus (f.negative ^ n) =
      LinearMap.trace ℝ C.PositiveCohomology
          (f.positiveCohomologyMap ^ n) -
        LinearMap.trace ℝ C.NegativeCohomology
          (f.negativeCohomologyMap ^ n) := by
  simpa [carrierSupertrace, cohomologySupertrace] using
    (hopfTrace (Hom.iterate f n))

end Hom

end TwoPeriodicComplex

end InfoGeometry.OperatorAlgebra.FiniteParityComplex
