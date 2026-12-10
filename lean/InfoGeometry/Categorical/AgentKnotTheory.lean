/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.UniversalArtinBraidRepresentation

set_option autoImplicit false

/-!
# Braid exponent sum and knot-theory boundary

The exponent sum of a braid word descends through the Artin presentation to a
group homomorphism from the braid group to `ℤ`.  This is a braid invariant; it
is not, by itself, an invariant of the braid closure under Markov
stabilization.
-/

namespace InfoGeometry.Categorical.AgentKnotTheory

open InfoGeometry.Categorical.UniversalArtinBraidRepresentation
open Braid

/-- The Artin generators all have exponent sum one. -/
def exponentSystem (m : ℕ) : ArtinBraidSystem (Multiplicative ℤ) m where
  gen _ := Multiplicative.ofAdd 1
  adjacent _ _ _ := by simp
  farCommute _ _ _ := by simp

/-- Exponent sum as a homomorphism on the repository's presented braid group. -/
def exponentSum (m : ℕ) : Braid.braid_group (m + 1) →* Multiplicative ℤ :=
  (exponentSystem m).toGroupHom

/-- Every standard braid generator has exponent sum one. -/
@[simp] theorem exponentSum_generator (m : ℕ) (i : Fin m) :
    exponentSum m (σ' m i) = Multiplicative.ofAdd 1 := by
  exact (exponentSystem m).toGroupHom_generator i

/-- Inverting a braid negates its exponent sum. -/
@[simp] theorem exponentSum_inv (m : ℕ) (b : Braid.braid_group (m + 1)) :
    exponentSum m b⁻¹ = (exponentSum m b)⁻¹ := by
  simp

end InfoGeometry.Categorical.AgentKnotTheory
