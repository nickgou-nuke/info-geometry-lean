/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.SupergradedBracket

/-!
# Operator Erlangen fixed points

This owner formalizes the symmetry-reduction axis independently of the
supergraded product split.  It proves only the universal fixed-point and
orbit facts; no arbitrary operator-algebra Galois anti-equivalence is claimed.
-/

namespace InfoGeometry.Canonical.OperatorErlangenFixedPoints

set_option linter.unusedSectionVars false

variable {G A : Type*} [Group G] [Semiring A] [MulSemiringAction G A]

/-- Elements fixed by every element of a subgroup. -/
def fixedPointSet (H : Subgroup G) : Set A :=
  {a | ∀ h : H, (h : G) • a = a}

/-- The fixed points form a native subsemiring. -/
def fixedPointSubsemiring (H : Subgroup G) : Subsemiring A where
  carrier := fixedPointSet H
  zero_mem' := by
    intro h
    simp
  add_mem' := by
    intro x y hx hy h
    rw [smul_add, hx h, hy h]
  one_mem' := by
    intro h
    simp
  mul_mem' := by
    intro x y hx hy h
    calc
      (h : G) • (x * y) = ((h : G) • x) * ((h : G) • y) :=
        MulSemiringAction.smul_mul (M := G) (R := A) (h : G) x y
      _ = x * y := by rw [hx h, hy h]

theorem mem_fixedPointSubsemiring_iff (H : Subgroup G) (a : A) :
    a ∈ fixedPointSubsemiring H ↔ ∀ h : H, (h : G) • a = a :=
  Iff.rfl

/-- More symmetry gives fewer invariant elements. -/
theorem fixedPointSet_antitone {H K : Subgroup G} (h : H ≤ K) :
    fixedPointSet (A := A) K ⊆ fixedPointSet (A := A) H := by
  intro a ha g
  exact ha ⟨g, h g.property⟩

theorem fixedPointSubsemiring_antitone {H K : Subgroup G} (h : H ≤ K) :
    fixedPointSubsemiring (A := A) K ≤ fixedPointSubsemiring (A := A) H := by
  intro a ha
  exact fixedPointSet_antitone (A := A) h ha

/-- Fixing more observables shrinks the symmetry subgroup. -/
theorem fixingSubgroup_iUnion {ι : Sort*} (S : ι → Set A) :
    _root_.fixingSubgroup G (⋃ i, S i) =
      ⨅ i, _root_.fixingSubgroup G (S i) :=
  _root_.fixingSubgroup_iUnion (M := G) (s := S)

/-- The observables fixed by a generated subgroup are exactly those fixed by
each generator. -/
theorem fixedPointSet_closure_eq (S : Set G) :
    fixedPointSet (G := G) (A := A) (Subgroup.closure S) =
      {a | ∀ g ∈ S, g • a = a} := by
  ext a
  constructor
  · intro ha g hg
    exact ha ⟨g, Subgroup.subset_closure hg⟩
  · intro ha g
    exact Subgroup.closure_induction
      (p := fun h _ => h • a = a)
      (fun h hh => ha h hh)
      (by simp)
      (by
        intro x y _hx _hy ihx ihy
        rw [mul_smul, ihy, ihx])
      (by
        intro h _hh ih
        rw [inv_smul_eq_iff]
        exact ih.symm)
      g.property

section SupergradedCompatibility

variable {B : Type*} [Ring B]
  [DistribMulAction G B]

def ringFixedPointSet (H : Subgroup G) : Set B :=
  {b | ∀ h : H, (h : G) • b = b}

theorem smul_superBracket
    (hmul : ∀ (g : G) (x y : B), g • (x * y) = (g • x) * (g • y))
    (g : G) (p q : Bool) (x y : B) :
    g • InfoGeometry.Algebra.SupergradedBracket.superBracket p q x y =
      InfoGeometry.Algebra.SupergradedBracket.superBracket p q (g • x) (g • y) := by
  have hxy : g • (x * y) = (g • x) * (g • y) :=
    hmul g x y
  have hyx : g • (y * x) = (g • y) * (g • x) :=
    hmul g y x
  cases p <;> cases q <;>
      simp [InfoGeometry.Algebra.SupergradedBracket.superBracket,
        InfoGeometry.Algebra.SupergradedBracket.commutator,
        InfoGeometry.Algebra.SupergradedBracket.anticommutator,
        InfoGeometry.Algebra.InvariantTransport.commutator,
        InfoGeometry.Algebra.InvariantTransport.anticommutator,
        smul_sub, smul_add, hxy, hyx]

theorem fixedPointSet_superBracket_mem
    (hmul : ∀ (g : G) (x y : B), g • (x * y) = (g • x) * (g • y))
    (H : Subgroup G) (p q : Bool) {x y : B}
    (hx : x ∈ ringFixedPointSet (G := G) H)
    (hy : y ∈ ringFixedPointSet (G := G) H) :
    InfoGeometry.Algebra.SupergradedBracket.superBracket p q x y ∈
      ringFixedPointSet (G := G) H := by
  intro h
  calc
    (h : G) • InfoGeometry.Algebra.SupergradedBracket.superBracket p q x y =
        InfoGeometry.Algebra.SupergradedBracket.superBracket p q
          ((h : G) • x) ((h : G) • y) :=
      smul_superBracket hmul (g := (h : G)) p q x y
    _ = InfoGeometry.Algebra.SupergradedBracket.superBracket p q x y := by
      rw [hx h, hy h]

end SupergradedCompatibility

section Orbits

variable {X : Type*} [MulAction G X] [Semiring X]

/-- The orbit of an observable under the group action. -/
def orbit (a : X) : Set X := MulAction.orbit G a

/-- The stabilizer of an observable under the group action. -/
def stabilizer (a : X) : Subgroup G := MulAction.stabilizer G a

theorem orbit_eq_range (a : X) :
    orbit (G := G) (X := X) a = Set.range (fun g : G => g • a) := by
  rfl

/-- The standard orbit--quotient-by-stabilizer equivalence. -/
noncomputable def orbit_quotient_stabilizer_equiv (a : X) :
    ↥(orbit (G := G) (X := X) a) ≃ G ⧸ stabilizer (G := G) (X := X) a :=
  MulAction.orbitEquivQuotientStabilizer G a

/-- The subgroup fixing a singleton is the point stabilizer. -/
def singletonFixingSubgroup (a : X) : Subgroup G :=
  { carrier := {g : G | g • a = a}
    one_mem' := one_smul G a
    mul_mem' := by
      intro g h hg hh
      change (g * h) • a = a
      rw [mul_smul, hh, hg]
    inv_mem' := by
      intro g hg
      change g⁻¹ • a = a
      calc
        g⁻¹ • a = g⁻¹ • (g • a) := congrArg (fun z : X => g⁻¹ • z) hg.symm
        _ = a := inv_smul_smul g a }

/-- The stabilizer of a point is exactly the subgroup fixing that singleton. -/
theorem stabilizer_eq_fixingSubgroup_singleton (a : X) :
    stabilizer (G := G) (X := X) a = singletonFixingSubgroup (G := G) a := by
  ext g
  rfl

/-- Klein's orbit--quotient law restated with the fixing subgroup of the
singleton invariant. -/
noncomputable def orbit_quotient_fixingSubgroup_singleton_equiv (a : X) :
    ↥(orbit (G := G) (X := X) a) ≃ G ⧸ singletonFixingSubgroup (G := G) a := by
  rw [← stabilizer_eq_fixingSubgroup_singleton (G := G) a]
  exact orbit_quotient_stabilizer_equiv (G := G) a

end Orbits

end InfoGeometry.Canonical.OperatorErlangenFixedPoints
