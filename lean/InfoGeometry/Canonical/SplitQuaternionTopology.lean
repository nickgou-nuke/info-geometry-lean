/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitQuaternionNorm
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
set_option autoImplicit false

/-!
# The ordinary real topology on the native split quaternion algebra

The topology is transported from its four real coordinates. This is independent
of the indefinite reduced norm: the reduced norm is not a metric norm. The star
operation used here is quaternion conjugation, not real matrix transpose.
-/

noncomputable section

namespace InfoGeometry.Canonical.SplitCayleyDicksonEquiv

open Topology

instance splitQuaternionTopologicalSpace : TopologicalSpace SplitQuaternion :=
  TopologicalSpace.induced (QuaternionAlgebra.equivProd (-1 : ℝ) 0 1) inferInstance

/-- The native split quaternion carrier has its ordinary four-coordinate topology. -/
def coordinatesHomeomorph : SplitQuaternion ≃ₜ ℝ × ℝ × ℝ × ℝ :=
  (QuaternionAlgebra.equivProd (-1 : ℝ) 0 1).toHomeomorphOfIsInducing ⟨rfl⟩

@[fun_prop]
theorem continuous_re : Continuous (fun q : SplitQuaternion => q.re) :=
  continuous_fst.comp coordinatesHomeomorph.continuous

@[fun_prop]
theorem continuous_imI : Continuous (fun q : SplitQuaternion => q.imI) :=
  continuous_fst.comp (continuous_snd.comp coordinatesHomeomorph.continuous)

@[fun_prop]
theorem continuous_imJ : Continuous (fun q : SplitQuaternion => q.imJ) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp coordinatesHomeomorph.continuous))

@[fun_prop]
theorem continuous_imK : Continuous (fun q : SplitQuaternion => q.imK) :=
  continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp coordinatesHomeomorph.continuous))

theorem continuous_iff_coordinates {X : Type*} [TopologicalSpace X]
    {f : X → SplitQuaternion} :
    Continuous f ↔ Continuous (fun x => (f x).re) ∧
      Continuous (fun x => (f x).imI) ∧ Continuous (fun x => (f x).imJ) ∧
      Continuous (fun x => (f x).imK) := by
  constructor
  · intro h
    exact ⟨continuous_re.comp h, continuous_imI.comp h,
      continuous_imJ.comp h, continuous_imK.comp h⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact coordinatesHomeomorph.isInducing.continuous_iff.mpr
      (h₀.prodMk (h₁.prodMk (h₂.prodMk h₃)))

instance splitQuaternionContinuousAdd : ContinuousAdd SplitQuaternion where
  continuous_add := by
    apply continuous_iff_coordinates.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion => p.1.re + p.2.re)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion => p.1.imI + p.2.imI)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion => p.1.imJ + p.2.imJ)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion => p.1.imK + p.2.imK)
      fun_prop

instance splitQuaternionContinuousNeg : ContinuousNeg SplitQuaternion where
  continuous_neg := by
    apply continuous_iff_coordinates.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun q : SplitQuaternion => -q.re)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imI)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imJ)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imK)
      fun_prop

instance splitQuaternionContinuousMul : ContinuousMul SplitQuaternion where
  continuous_mul := by
    apply continuous_iff_coordinates.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion =>
        p.1.re * p.2.re + (-1) * p.1.imI * p.2.imI + 1 * p.1.imJ * p.2.imJ +
        0 * 1 * p.1.imJ * p.2.imK - (-1) * 1 * p.1.imK * p.2.imK)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion =>
        p.1.re * p.2.imI + p.1.imI * p.2.re + 0 * p.1.imI * p.2.imI -
        1 * p.1.imJ * p.2.imK + 1 * p.1.imK * p.2.imJ)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion =>
        p.1.re * p.2.imJ + (-1) * p.1.imI * p.2.imK + p.1.imJ * p.2.re +
        0 * p.1.imJ * p.2.imI - (-1) * p.1.imK * p.2.imI)
      fun_prop
    · change Continuous (fun p : SplitQuaternion × SplitQuaternion =>
        p.1.re * p.2.imK + p.1.imI * p.2.imJ + 0 * p.1.imI * p.2.imK -
        p.1.imJ * p.2.imI + p.1.imK * p.2.re)
      fun_prop

instance splitQuaternionContinuousSMul : ContinuousSMul ℝ SplitQuaternion where
  continuous_smul := by
    apply continuous_iff_coordinates.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun p : ℝ × SplitQuaternion => p.1 * p.2.re)
      fun_prop
    · change Continuous (fun p : ℝ × SplitQuaternion => p.1 * p.2.imI)
      fun_prop
    · change Continuous (fun p : ℝ × SplitQuaternion => p.1 * p.2.imJ)
      fun_prop
    · change Continuous (fun p : ℝ × SplitQuaternion => p.1 * p.2.imK)
      fun_prop

instance splitQuaternionContinuousStar : ContinuousStar SplitQuaternion where
  continuous_star := by
    apply continuous_iff_coordinates.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun q : SplitQuaternion => q.re + 0 * q.imI)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imI)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imJ)
      fun_prop
    · change Continuous (fun q : SplitQuaternion => -q.imK)
      fun_prop

@[fun_prop]
theorem continuous_reducedNorm : Continuous reducedNorm := by
  have h : reducedNorm = fun q : SplitQuaternion =>
      q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 :=
    funext reducedNorm_def
  rw [h]
  fun_prop

@[fun_prop]
theorem continuous_normSection : Continuous normSection := by
  apply continuous_iff_coordinates.mpr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> change Continuous (fun a : ℝ => _) <;>
    dsimp [normSection] <;> fun_prop

@[fun_prop]
theorem continuous_splitQuaternionEquivMatrix : Continuous splitQuaternionEquivMatrix := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · change Continuous (fun q : SplitQuaternion => q.re + q.imJ)
    fun_prop
  · change Continuous (fun q : SplitQuaternion => q.imI - q.imK)
    fun_prop
  · change Continuous (fun q : SplitQuaternion => -q.imI - q.imK)
    fun_prop
  · change Continuous (fun q : SplitQuaternion => q.re - q.imJ)
    fun_prop

@[fun_prop]
theorem continuous_splitQuaternionEquivMatrix_symm : Continuous splitQuaternionEquivMatrix.symm := by
  apply continuous_iff_coordinates.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => (1 / 2) * (M 0 0 + M 1 1))
    fun_prop
  · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => (1 / 2) * (M 0 1 - M 1 0))
    fun_prop
  · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => (1 / 2) * (M 0 0 - M 1 1))
    fun_prop
  · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => (1 / 2) * (-M 0 1 - M 1 0))
    fun_prop

/-- The norm-one gauge group has exactly the standard topology of `SL(2, ℝ)`. -/
def unitaryHomeomorphSL2 :
    unitary SplitQuaternion ≃ₜ Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toEquiv := unitaryEquivSL2.toEquiv
  continuous_toFun :=
    (continuous_splitQuaternionEquivMatrix.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_splitQuaternionEquivMatrix_symm.comp continuous_subtype_val).subtype_mk _

end InfoGeometry.Canonical.SplitCayleyDicksonEquiv
