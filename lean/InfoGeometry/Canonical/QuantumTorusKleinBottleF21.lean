/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false

/-!
# Quantum-torus orientation reversal obstruction

This file isolates the algebraic relation behind the proposed Klein-bottle
flip. It proves a relation-level equivalence in an associative ring; it does
not construct a quantum-torus presentation or a topological quotient.
-/

namespace InfoGeometry.Canonical.QuantumTorusKleinBottleF21

variable {A : Type*} [Ring A]

/-- From `g h = ζ h g`, centrality of `ζ` gives the inverse-generator relation. -/
theorem weyl_inv_right {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    ((h⁻¹ : Aˣ) : A) * (g : A) = (ζ : A) * (g : A) * ((h⁻¹ : Aˣ) : A) := by
  have hconj := congr_arg (fun t => ((h⁻¹ : Aˣ) : A) * t * ((h⁻¹ : Aˣ) : A)) hweyl
  have hl : ((h⁻¹ : Aˣ) : A) * ((g : A) * (h : A)) * ((h⁻¹ : Aˣ) : A) =
      ((h⁻¹ : Aˣ) : A) * (g : A) := by simp [mul_assoc]
  have hr : ((h⁻¹ : Aˣ) : A) * ((ζ : A) * (h : A) * (g : A)) * ((h⁻¹ : Aˣ) : A) =
      (ζ : A) * (g : A) * ((h⁻¹ : Aˣ) : A) := by
    calc
      ((h⁻¹ : Aˣ) : A) * ((ζ : A) * (h : A) * (g : A)) * ((h⁻¹ : Aˣ) : A)
          = (((h⁻¹ : Aˣ) : A) * (ζ : A)) * (h : A) * (g : A) * ((h⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = ((ζ : A) * ((h⁻¹ : Aˣ) : A)) * (h : A) * (g : A) * ((h⁻¹ : Aˣ) : A) := by
        rw [← hζ ((h⁻¹ : Aˣ) : A)]
      _ = (ζ : A) * (((h⁻¹ : Aˣ) : A) * (h : A)) * (g : A) * ((h⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = (ζ : A) * (g : A) * ((h⁻¹ : Aˣ) : A) := by rw [Units.inv_mul, mul_one]
  rw [hl, hr] at hconj
  exact hconj

/-- F21: the proposed untwisted flip `g ↦ -g`, `h ↦ h⁻¹` respects the same
Weyl relation exactly when the phase squares to one. This is a relation test,
not by itself a construction of an automorphism of a presented algebra. -/
theorem kleinBottle_relation_iff_phase_sq_one {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (-(g : A)) * ((h⁻¹ : Aˣ) : A) = (ζ : A) * ((h⁻¹ : Aˣ) : A) * (-(g : A)) ↔
      (ζ : A) * (ζ : A) = 1 := by
  have hS := weyl_inv_right hζ hweyl
  have hrhs : (ζ : A) * ((h⁻¹ : Aˣ) : A) * (-(g : A)) =
      -(((ζ : A) * (ζ : A)) * ((g : A) * ((h⁻¹ : Aˣ) : A))) := by
    calc
      (ζ : A) * ((h⁻¹ : Aˣ) : A) * (-(g : A))
          = -((ζ : A) * (((h⁻¹ : Aˣ) : A) * (g : A))) := by noncomm_ring
      _ = -((ζ : A) * ((ζ : A) * (g : A) * ((h⁻¹ : Aˣ) : A))) := by rw [hS]
      _ = -(((ζ : A) * (ζ : A)) * ((g : A) * ((h⁻¹ : Aˣ) : A))) := by noncomm_ring
  rw [hrhs, neg_mul]
  constructor
  · intro hEq
    have hpos : (g : A) * ((h⁻¹ : Aˣ) : A) =
        ((ζ : A) * (ζ : A)) * ((g : A) * ((h⁻¹ : Aˣ) : A)) := neg_inj.mp hEq
    have hmul := congr_arg (· * ((h : A) * ((g⁻¹ : Aˣ) : A))) hpos
    have hcancel : ((g : A) * ((h⁻¹ : Aˣ) : A)) * ((h : A) * ((g⁻¹ : Aˣ) : A)) = 1 := by
      calc
        ((g : A) * ((h⁻¹ : Aˣ) : A)) * ((h : A) * ((g⁻¹ : Aˣ) : A))
            = (g : A) * (((h⁻¹ : Aˣ) : A) * (h : A)) * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
        _ = 1 := by rw [Units.inv_mul, mul_one, Units.mul_inv]
    rw [hcancel, mul_assoc, hcancel, mul_one] at hmul
    exact hmul.symm
  · intro hζ2
    rw [hζ2, one_mul]

/-- An exact alternative form when the target phase is inverted. -/
theorem kleinBottle_phase_conjugate_resolution {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (-(g : A)) * ((h⁻¹ : Aˣ) : A) = ((ζ⁻¹ : Aˣ) : A) * ((h⁻¹ : Aˣ) : A) * (-(g : A)) := by
  have hS := weyl_inv_right hζ hweyl
  calc
    (-(g : A)) * ((h⁻¹ : Aˣ) : A) =
        -(((ζ⁻¹ : Aˣ) : A) * ((ζ : A) * (g : A) * ((h⁻¹ : Aˣ) : A))) := by simp [mul_assoc]
    _ = -(((ζ⁻¹ : Aˣ) : A) * (((h⁻¹ : Aˣ) : A) * (g : A))) := by rw [← hS]
    _ = ((ζ⁻¹ : Aˣ) : A) * ((h⁻¹ : Aˣ) : A) * (-(g : A)) := by noncomm_ring

end InfoGeometry.Canonical.QuantumTorusKleinBottleF21
