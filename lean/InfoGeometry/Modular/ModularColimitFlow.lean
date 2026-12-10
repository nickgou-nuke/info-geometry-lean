/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.ModularColimitFlowStructures
import InfoGeometry.Clifford.Cl11ColimitDimension

/-!
# Concrete modular-colimit witnesses for the Cl(1,1) tower

The generic structures and interface lemmas are isolated in
`ModularColimitFlowStructures`.  This owner supplies concrete kernel-checked
instances: a star-directed system, a non-vacuous local flow, a colimit cocone,
and the induced flow on the infinite carrier.  No field is assumed here.
-/

namespace InfoGeometry.Modular.Colimit

/-- Concrete star-directed system of the shifted Cl(1,1) tensor tower. -/
noncomputable abbrev cl11ConcreteSystem :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11StarSystemS

/-- Concrete nontrivial local flow; every field is proved in the owner. -/
noncomputable abbrev cl11ConcreteLocalFlow :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11NontrivialLocalFlow

/-- Concrete colimit cocone; every field is proved in the owner. -/
noncomputable abbrev cl11ConcreteCocone :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11ColimitCoconeS

/-- Concrete induced flow on `Cl11TensorTowerLimit.Limit`. -/
noncomputable abbrev cl11ConcreteLimitFlow :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11NontrivialLimitFlow

theorem cl11ConcreteFlow_zero (x : InfoGeometry.Clifford.Cl11TensorTowerLimit.Limit) :
    cl11ConcreteLimitFlow 0 x = x :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11NontrivialLimitFlow_zero x

theorem cl11ConcreteFlow_add (s t : ℝ)
    (x : InfoGeometry.Clifford.Cl11TensorTowerLimit.Limit) :
    cl11ConcreteLimitFlow (s + t) x =
      cl11ConcreteLimitFlow s (cl11ConcreteLimitFlow t x) :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11NontrivialLimitFlow_add s t x

theorem cl11ConcreteFlow_star (t : ℝ)
    (x : InfoGeometry.Clifford.Cl11TensorTowerLimit.Limit) :
    cl11ConcreteLimitFlow t (star x) = star (cl11ConcreteLimitFlow t x) :=
  InfoGeometry.Clifford.Cl11ColimitDimension.cl11NontrivialLimitFlow_star t x

end InfoGeometry.Modular.Colimit
