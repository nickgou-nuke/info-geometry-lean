/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumAlgebra.FreedFiniteTransgression
import Mathlib.CategoryTheory.Groupoid

set_option autoImplicit false

/-!
# The phase extension of the conjugation groupoid

A normalized three-cocycle supplies the two-cocycle for the right conjugation
action. Its central extension is a groupoid with phases in an additive abelian
group. This is the cochain-level algebraic model of the cylinder composition
in Freed §9, with a right-action convention.
-/

namespace InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

open CategoryTheory

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- An arrow with specified source and target, and a central phase. -/
structure PhaseArrow (x y : G) (A : Type*) where
  label : G
  target_eq : rightConj x label = y
  phase : A

namespace PhaseArrow

variable {x y : G}

@[ext] theorem ext {f g : PhaseArrow x y A}
    (hl : f.label = g.label) (hp : f.phase = g.phase) : f = g := by
  cases f
  cases g
  cases hl
  cases hp
  rfl

end PhaseArrow

def concretePhaseArrowWitness :
    PhaseArrow (1 : Multiplicative ℤ) (1 : Multiplicative ℤ) ℤ :=
  ⟨1, rfl, 0⟩

/-- Objects are fluxes, tagged by the cocycle specifying the extension. -/
structure Flux (w : G → G → G → A) where
  val : G

def concreteFluxWitness :
    Flux (fun _ _ _ : Multiplicative ℤ => (0 : ℤ)) :=
  ⟨1⟩

private theorem transgress_inverse (w : G → G → G → A)
    (hw : IsThreeCocycle w) (hn : IsNormalizedThree w) (x g : G) :
    transgress w (rightConj x g) g⁻¹ g = transgress w x g g⁻¹ := by
  have h := transgress_cocycle w hw x g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, transgress_one_left w hn,
    transgress_one_right w hn] at h
  simpa using h.symm

/-- Central extension of the conjugation groupoid by the coefficient group. -/
instance phaseGroupoid (w : G → G → G → A)
    [hw : Fact (IsThreeCocycle w)] [hn : Fact (IsNormalizedThree w)] :
    Groupoid (Flux w) where
  Hom x y := PhaseArrow x.val y.val A
  id x := ⟨1, rightConj_one _, 0⟩
  comp f g := ⟨f.label * g.label, by
    rw [← rightConj_mul, f.target_eq, g.target_eq],
    f.phase + g.phase + transgress w _ f.label g.label⟩
  id_comp f := by
    apply PhaseArrow.ext
    · exact one_mul _
    · change 0 + f.phase + transgress w _ 1 f.label = f.phase
      rw [transgress_one_left w hn.out, zero_add, add_zero]
  comp_id f := by
    apply PhaseArrow.ext
    · exact mul_one _
    · change f.phase + 0 + transgress w _ f.label 1 = f.phase
      rw [transgress_one_right w hn.out, add_zero, add_zero]
  assoc {W X Y Z} f g h := by
    apply PhaseArrow.ext
    · exact mul_assoc _ _ _
    · change (f.phase + g.phase + transgress w W.val f.label g.label) + h.phase +
          transgress w W.val (f.label * g.label) h.label =
        f.phase + (g.phase + h.phase + transgress w X.val g.label h.label) +
          transgress w W.val f.label (g.label * h.label)
      have ht := transgress_cocycle w hw.out W.val f.label g.label h.label
      rw [f.target_eq] at ht
      calc
        _ = (f.phase + g.phase + h.phase) +
            (transgress w W.val f.label g.label +
              transgress w W.val (f.label * g.label) h.label) := by abel
        _ = _ := by rw [ht]; abel
  inv {X Y} f := ⟨f.label⁻¹, by
    calc
      rightConj Y.val f.label⁻¹ = rightConj (rightConj X.val f.label) f.label⁻¹ :=
        congrArg (fun z => rightConj z f.label⁻¹) f.target_eq.symm
      _ = X.val := by rw [rightConj_mul, mul_inv_cancel, rightConj_one],
    -f.phase - transgress w X.val f.label f.label⁻¹⟩
  inv_comp {X Y} f := by
    apply PhaseArrow.ext
    · exact inv_mul_cancel _
    · change (-f.phase - transgress w X.val f.label f.label⁻¹) + f.phase +
          transgress w Y.val f.label⁻¹ f.label = 0
      have ht := transgress_inverse w hw.out hn.out X.val f.label
      rw [f.target_eq] at ht
      rw [ht]
      abel
  comp_inv f := by
    apply PhaseArrow.ext
    · exact mul_inv_cancel _
    · change f.phase + (-f.phase - transgress w _ f.label f.label⁻¹) +
          transgress w _ f.label f.label⁻¹ = 0
      abel

end InfoGeometry.QuantumAlgebra.FreedFiniteTransgression
