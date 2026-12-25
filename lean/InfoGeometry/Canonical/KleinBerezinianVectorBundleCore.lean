/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinGlobalBerezinianDescent
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
namespace InfoGeometry.Canonical.KleinBerezinianVectorBundleCore

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinBerezinianCocycle
open StrictFactor

variable {X ι : Type*} [TopologicalSpace X] [MulAction KleinGroup X]

/-- Covering chart data on the actual orbit quotient. Local lifts and their
deck comparisons are geometric input; identity and cocycle laws are derived
from freeness. No trivialization or bundle is assumed. -/
structure Atlas (X ι : Type*) [TopologicalSpace X] [MulAction KleinGroup X] where
  baseSet : ι → Set (BaseQuot (X := X))
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : BaseQuot (X := X) → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  lift : ι → BaseQuot (X := X) → X
  lift_class : ∀ i x, x ∈ baseSet i → Quotient.mk _ (lift i x) = x
  deck : ι → ι → BaseQuot (X := X) → KleinGroup
  deck_lift : ∀ i j x, x ∈ baseSet i → x ∈ baseSet j →
    deck i j x • lift i x = lift j x
  free : ∀ (g : KleinGroup) (p : X), g • p = p → g = 1

namespace Atlas
variable (A : Atlas X ι)

include A in
theorem deck_unique (p : X) (g h : KleinGroup) (he : g • p = h • p) : g = h := by
  have hh : (h⁻¹ * g) • p = p := by
    rw [mul_smul, he, ← mul_smul, inv_mul_cancel, one_smul]
  have hg := A.free _ p hh
  calc
    g = h * (h⁻¹ * g) := by simp
    _ = h := by rw [hg, mul_one]

theorem deck_self (i : ι) (x : BaseQuot (X := X)) (hx : x ∈ A.baseSet i) :
    A.deck i i x = 1 := by
  apply A.free _ (A.lift i x)
  exact A.deck_lift i i x hx hx

theorem deck_comp (i j k : ι) (x : BaseQuot (X := X))
    (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j) (hk : x ∈ A.baseSet k) :
    A.deck j k x * A.deck i j x = A.deck i k x := by
  apply A.deck_unique (A.lift i x)
  rw [mul_smul, A.deck_lift i j x hi hj, A.deck_lift j k x hj hk,
    A.deck_lift i k x hi hk]

variable (T : StrictFactor X)

/-- Honest Berezinian transition scalar between genuine local lifts. -/
def transition (i j : ι) (x : BaseQuot (X := X)) : ℝ :=
  T.factor (A.deck i j x) (A.lift i x)

theorem transition_self (i : ι) (x : BaseQuot (X := X)) (hi : x ∈ A.baseSet i) :
    A.transition T i i x = 1 := by
  rw [transition, A.deck_self i x hi, T.identity]

theorem transition_comp (i j k : ι) (x : BaseQuot (X := X))
    (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j) (hk : x ∈ A.baseSet k) :
    A.transition T j k x * A.transition T i j x = A.transition T i k x := by
  unfold transition
  rw [← A.deck_lift i j x hi hj, T.product, A.deck_comp i j k x hi hj hk]

/-- The transition chart representatives belong to the same actual orbit. -/
theorem transition_orbit (i j : ι) (x : BaseQuot (X := X)) (r : ℝ)
    (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j) :
    (Quotient.mk _ (⟨A.lift j x, A.transition T i j x * r⟩ : T.Total) : T.LineQuot) =
      Quotient.mk _ (⟨A.lift i x, r⟩ : T.Total) := by
  apply Quotient.sound
  refine MulAction.mem_orbit_iff.mpr ⟨A.deck i j x, ?_⟩
  apply Total.ext
  · exact A.deck_lift i j x hi hj
  · rfl

/-- A genuine native topological real rank-one VectorBundleCore.
Continuity of honest transitions is explicit geometric input. -/
def vectorBundleCore
    (hc : ∀ i j, ContinuousOn (A.transition T i j) (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (BaseQuot (X := X)) ℝ ι where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_baseSet_at
  coordChange i j x := A.transition T i j x • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x hx r := by
    simp [A.transition_self T i x hx]
  continuousOn_coordChange i j := (hc i j).smul continuousOn_const
  coordChange_comp i j k x hx r := by
    change A.transition T j k x * (A.transition T i j x * r) =
      A.transition T i k x * r
    rw [← mul_assoc, A.transition_comp T i j k x hx.1.1 hx.1.2 hx.2]

/-- The constructed core carries Mathlib's native global vector bundle instance. -/
theorem vectorBundle_instance
    (hc : ∀ i j, ContinuousOn (A.transition T i j) (A.baseSet i ∩ A.baseSet j)) :
    VectorBundle ℝ ℝ (A.vectorBundleCore T hc).Fiber := inferInstance

/-- The correcting cochain is extracted from the split central extension. -/
def correction (u v : Multiplier) (h : defect u = defect v) : KleinGroup → F₂ :=
  Classical.choose (primitive_of_defect_zero (subtract u v)
    (by rw [defect_subtract, h, sub_self]))

theorem correction_spec (u v : Multiplier) (h : defect u = defect v) :
    ∀ g j, correction u v h j - correction u v h (g * j) + correction u v h g =
      (subtract u v).c g j :=
  Classical.choose_spec (primitive_of_defect_zero (subtract u v)
    (by rw [defect_subtract, h, sub_self]))

def strictBerezinian {u v : Multiplier} (E : ProjectiveFactor X u)
    (O : ProjectiveFactor X v) (h : defect u = defect v) : StrictFactor X :=
  strictOfPrimitive (berFactor E O) (correction u v h) (correction_spec u v h)

/-- Topological global Berezinian descent from equality of full-relator signs.
The two projective factors are continuous on each chart overlap; local
constancy of deck comparisons is expressed by continuity of their real
readouts. The returned bundle is the corrected ratio, not a trivial substitute. -/
def globalBerezinianCore {u v : Multiplier}
    (E : ProjectiveFactor X u) (O : ProjectiveFactor X v)
    (h : defect u = defect v)
    (hdeck : ∀ (f : KleinGroup → ℝ) i j,
      ContinuousOn (fun x => f (A.deck i j x)) (A.baseSet i ∩ A.baseSet j))
    (hE : ∀ i j, ContinuousOn (fun x => E.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hO : ∀ i j, ContinuousOn (fun x => O.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (BaseQuot (X := X)) ℝ ι :=
  A.vectorBundleCore (strictBerezinian E O h) (by
    intro i j
    change ContinuousOn (fun x => sign (-correction u v h (A.deck i j x)) *
      (E.factor (A.deck i j x) (A.lift i x) /
        O.factor (A.deck i j x) (A.lift i x))) (A.baseSet i ∩ A.baseSet j)
    exact (hdeck (fun g => sign (-correction u v h g)) i j).mul
      ((hE i j).div (hO i j) (fun x _ => O.nonzero _ _)))

theorem globalBerezinianCore_coordChange {u v : Multiplier}
    (E : ProjectiveFactor X u) (O : ProjectiveFactor X v)
    (h : defect u = defect v)
    (hdeck : ∀ (f : KleinGroup → ℝ) i j,
      ContinuousOn (fun x => f (A.deck i j x)) (A.baseSet i ∩ A.baseSet j))
    (hE : ∀ i j, ContinuousOn (fun x => E.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hO : ∀ i j, ContinuousOn (fun x => O.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (i j : ι) (x : BaseQuot (X := X)) (r : ℝ) :
    (A.globalBerezinianCore E O h hdeck hE hO).coordChange i j x r =
      (sign (-correction u v h (A.deck i j x)) *
        Berezinian.ber (E.factor (A.deck i j x) (A.lift i x))
          (O.factor (A.deck i j x) (A.lift i x)) (O.nonzero _ _)) * r := by
  rfl

end Atlas
end InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
