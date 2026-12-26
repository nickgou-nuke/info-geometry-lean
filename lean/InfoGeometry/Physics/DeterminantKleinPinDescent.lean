/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BerezinianBraidCharacter
import InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore

/-!
# Determinant Klein–Pin Descent

Tensor products of strict line factors, deck characters, continuous `VectorBundleCore`
on the supplied free Klein atlas, and cyclic `H²` anomaly descent.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.DeterminantKleinPinDescent
open InfoGeometry.Canonical
open CyclicEquivariantBerezinian
open KleinPresentedGroup KleinGlobalBerezinianDescent
open KleinPinProjectiveLift KleinPinMultiplierComparison KleinBerezinianCocycle
open KleinBerezinianVectorBundleCore
open ChiralCyclicSpectralSchemeBridge

variable {X J : Type*} [TopologicalSpace X] [MulAction KleinGroup X]

/-- Tensor product of two honest line factors. This allows adding an
already strict scale or monodromy line on the SAME base/group action. -/
def tensorFactor (T U : StrictFactor X) : StrictFactor X where
  factor g x := T.factor g x * U.factor g x
  nonzero g x := mul_ne_zero (T.nonzero g x) (U.nonzero g x)
  identity x := by rw [T.identity, U.identity, one_mul]
  product g h x := by
    calc
      _ = (T.factor g (h • x)*T.factor h x)*
          (U.factor g (h • x)*U.factor h x) := by ring
      _ = _ := by rw [T.product, U.product]

/-- A character pulled back to the deck group gives a strict factor.
No braid-group-to-Klein-group map is automatic. -/
def characterFactor (chi : KleinGroup →* ℝˣ) : StrictFactor X where
  factor g _ := (chi g : ℝ)
  nonzero g _ := Units.ne_zero (chi g)
  identity _ := by simp
  product g h _ := by simp

theorem tensor_transition (A : Atlas X J) (T U : StrictFactor X)
    (i j : J) (x : StrictFactor.BaseQuot (X := X)) :
    A.transition (tensorFactor T U) i j x =
      A.transition T i j x * A.transition U i j x := rfl

/-- Native Mathlib line bundle core, after strict descent and continuous
transitions have been supplied on the free Klein atlas. -/
def tensorBundleCore (A : Atlas X J) (T U : StrictFactor X)
    (hT : ∀ i j, ContinuousOn (A.transition T i j) (A.baseSet i ∩ A.baseSet j))
    (hU : ∀ i j, ContinuousOn (A.transition U i j) (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ J :=
  A.vectorBundleCore (tensorFactor T U) (fun i j => by
    have hfun : A.transition (tensorFactor T U) i j =
        fun x => A.transition T i j x * A.transition U i j x :=
      funext (tensor_transition A T U i j)
    rw [hfun]
    exact (hT i j).mul (hU i j))

/-- The prior native Klein H² parity reduction supplies the honest
Berezinian factor. Tensoring by strict factors cannot require another
projective correction. -/
def cyclicTwistedFactor (r : ℕ)
    (E : ProjectiveLift (Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)ˣ)
    (O : ProjectiveLift (Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier)
    (hc : (r : F₂)*defect E.multiplier=0)
    (U : StrictFactor X) : StrictFactor X :=
  tensorFactor (cyclicStrictFactor r E O hE hO h hc) U

end InfoGeometry.Physics.DeterminantKleinPinDescent
