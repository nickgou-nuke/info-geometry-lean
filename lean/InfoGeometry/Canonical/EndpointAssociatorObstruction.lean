/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Group
set_option autoImplicit false

/-!
# What a global operator factor set cannot realize

The exact multiplication defect of a family of invertible elements in an
associative group has identically trivial associator. In particular it cannot
realize the nonzero cubic `Z₂` phase as its associator phase.
This gives a concrete obstruction to interpreting global associative operators
alone as the missing spatial endpoint construction.

The actual nonzero `H³(Z₂,U(1))` class and its explicit `Z₄` trivialization
remain owned by `WittenBoundaryExtension16`. A spatially localized endpoint
model, or an outer action with separate implementers, requires additional data
and proofs; it is not inferred from the global factor set below.
-/

namespace InfoGeometry.Canonical.EndpointAssociatorObstruction

section Groups

variable {G H : Type*} [Group G] [Group H]

/-- The exact multiplicative defect of a family of actual group elements. -/
def globalFactorSet (U : G → H) (a b : G) : H :=
  U a * U b * (U (a * b))⁻¹

/-- The ordered endpoint-associator expression from the proposed bridge. -/
def associatorExpression (U : G → H) (Ω : G → G → H) (a b c : G) : H :=
  (U a * Ω b c * (U a)⁻¹) * Ω a (b * c) *
    (Ω (a * b) c)⁻¹ * (Ω a b)⁻¹

/-- Associativity forces the global factor-set expression to be trivial. -/
theorem globalFactorSet_associator_eq_one (U : G → H) (a b c : G) :
    associatorExpression U (globalFactorSet U) a b c = 1 := by
  simp [associatorExpression, globalFactorSet, mul_assoc]

/-- An injectively represented nonidentity phase cannot equal this expression. -/
theorem no_nontrivial_phase {C : Type*} [Group C] (ι : C →* H)
    (hι : Function.Injective ι) (U : G → H) (a b c : G) (ω : C)
    (hω : ω ≠ 1) : associatorExpression U (globalFactorSet U) a b c ≠ ι ω := by
  rw [globalFactorSet_associator_eq_one]
  intro h
  exact hω (hι (h.symm.trans (map_one ι).symm))

end Groups

/-- The value of the cubic phase on three nonidentity `Z₂` elements is nonzero. -/
theorem cubic_phase_nonzero :
    (ZMod.toAddCircle (1 : ZMod 2) : UnitAddCircle) ≠ 0 := by
  rw [ne_eq, ZMod.toAddCircle_eq_zero]
  decide

/-- The explicit cubic phase `abc/2 mod 1` cannot arise from global phase operators.
The formula uses native `ZMod.toAddCircle`, without requiring the separate
cohomology construction to state this obstruction. -/
theorem cubic_phase_not_global_factorSet :
    ¬ ∃ U : Multiplicative (ZMod 2) → Multiplicative UnitAddCircle,
      ∀ a b c : Multiplicative (ZMod 2),
        associatorExpression U (globalFactorSet U) a b c =
          Multiplicative.ofAdd (ZMod.toAddCircle (a.toAdd * b.toAdd * c.toAdd)) := by
  rintro ⟨U, hU⟩
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h := hU a a a
  rw [globalFactorSet_associator_eq_one] at h
  have hz := congrArg Multiplicative.toAdd h
  exact cubic_phase_nonzero (by simpa [a] using hz.symm)

end InfoGeometry.Canonical.EndpointAssociatorObstruction
