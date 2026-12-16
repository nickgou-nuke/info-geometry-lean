/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.MixedPeirceProjectors
import Mathlib.Algebra.Group.Units.Basic

set_option autoImplicit false

/-!
# Algebraic polarized evolution

An arbitrary unit frame constructs an actual two-parameter cocycle. Its
transported cuts and split kernels satisfy the identities below in a general
noncommutative ring. No continuity, generator or differential equation is
assumed or constructed by these definitions.
-/

namespace InfoGeometry.Algebraic.PolarizedEvolution

variable {T A : Type*} [Ring A]

/-- Evolution constructed from a frame of native units. -/
def evolution (u : T → Aˣ) (t s : T) : A := (u t : A) * ↑((u s)⁻¹)

/-- Conjugate transport by a unit frame at a single time. -/
def transport (u : T → Aˣ) (t : T) (P : A) : A :=
  (u t : A) * P * ↑((u t)⁻¹)

/-- A split kernel with its reference cut inserted between two frames. -/
def splitKernel (u : T → Aˣ) (P : A) (t s : T) : A :=
  (u t : A) * P * ↑((u s)⁻¹)

variable (u : T → Aˣ) (t s r : T) (P Q : A)

@[simp] theorem evolution_self : evolution u t t = 1 := by
  simp [evolution]

theorem evolution_comp : evolution u t s * evolution u s r = evolution u t r := by
  simp [evolution, mul_assoc]

theorem evolution_reverse_left : evolution u t s * evolution u s t = 1 := by
  rw [evolution_comp, evolution_self]

theorem evolution_reverse_right : evolution u s t * evolution u t s = 1 := by
  rw [evolution_comp, evolution_self]

theorem evolution_isUnit : IsUnit (evolution u t s) :=
  ⟨u t * (u s)⁻¹, rfl⟩

@[simp] theorem transport_zero : transport u t (0 : A) = 0 := by
  simp [transport]

@[simp] theorem transport_one : transport u t (1 : A) = 1 := by
  simp [transport]

theorem transport_add : transport u t (P + Q) = transport u t P + transport u t Q := by
  simp [transport, mul_add, add_mul]

theorem transport_sub : transport u t (P - Q) = transport u t P - transport u t Q := by
  simp [transport, mul_sub, sub_mul]

theorem transport_neg : transport u t (-P) = -transport u t P := by
  simp [transport]

theorem transport_mul : transport u t (P * Q) = transport u t P * transport u t Q := by
  simp [transport, mul_assoc]

theorem transport_injective : Function.Injective (transport u t) := by
  intro X Y h
  have h' := congrArg (fun Z : A => (↑((u t)⁻¹) : A) * Z * (u t : A)) h
  simpa [transport, mul_assoc] using h'

theorem transport_idempotent (hP : P * P = P) :
    transport u t P * transport u t P = transport u t P := by
  rw [← transport_mul, hP]

theorem transport_idempotent_iff :
    transport u t P * transport u t P = transport u t P ↔ P * P = P := by
  rw [← transport_mul]
  exact (transport_injective u t).eq_iff

theorem transport_complement : transport u t (1 - P) = 1 - transport u t P := by
  rw [transport_sub, transport_one]

theorem transport_denominator {D : A} (hD : D = 1 - (P - Q) * (P - Q)) :
    transport u t D =
      1 - (transport u t P - transport u t Q) * (transport u t P - transport u t Q) := by
  rw [hD, transport_sub, transport_one, transport_mul, transport_sub]

theorem transport_inverse_left {D H : A} (hHD : H * D = 1) :
    transport u t H * transport u t D = 1 := by
  rw [← transport_mul, hHD, transport_one]

theorem transport_inverse_right {D H : A} (hDH : D * H = 1) :
    transport u t D * transport u t H = 1 := by
  rw [← transport_mul, hDH, transport_one]

theorem transport_mixedProjector (H : A) :
    transport u t (MixedPeirceProjectors.mixedProjector P Q H) =
      MixedPeirceProjectors.mixedProjector (transport u t P) (transport u t Q)
        (transport u t H) := by
  simp only [MixedPeirceProjectors.mixedProjector, transport_mul]

theorem transport_mixedComplement (H : A) :
    transport u t (MixedPeirceProjectors.mixedComplement P Q H) =
      MixedPeirceProjectors.mixedComplement (transport u t P) (transport u t Q)
        (transport u t H) := by
  simp only [MixedPeirceProjectors.mixedComplement, transport_mul, transport_complement]

@[simp] theorem splitKernel_self : splitKernel u P t t = transport u t P := rfl

@[simp] theorem splitKernel_zero : splitKernel u (0 : A) t s = 0 := by
  simp [splitKernel]

theorem splitKernel_one : splitKernel u (1 : A) t s = evolution u t s := by
  simp [splitKernel, evolution]

theorem splitKernel_add :
    splitKernel u (P + Q) t s = splitKernel u P t s + splitKernel u Q t s := by
  simp [splitKernel, mul_add, add_mul]

theorem splitKernel_sub :
    splitKernel u (P - Q) t s = splitKernel u P t s - splitKernel u Q t s := by
  simp [splitKernel, mul_sub, sub_mul]

/-- The two middle cuts multiply in their original noncommutative order. -/
theorem splitKernel_comp :
    splitKernel u P t s * splitKernel u Q s r = splitKernel u (P * Q) t r := by
  simp [splitKernel, mul_assoc]

theorem splitKernel_left_insertion :
    splitKernel u P t s = transport u t P * evolution u t s := by
  simp [splitKernel, transport, evolution, mul_assoc]

theorem splitKernel_right_insertion :
    splitKernel u P t s = evolution u t s * transport u s P := by
  simp [splitKernel, transport, evolution, mul_assoc]

theorem splitKernel_cocycle (hP : P * P = P) :
    splitKernel u P t s * splitKernel u P s r = splitKernel u P t r := by
  rw [splitKernel_comp, hP]

theorem splitKernel_complement_sum :
    splitKernel u P t s + splitKernel u (1 - P) t s = evolution u t s := by
  rw [← splitKernel_add]
  have h : P + (1 - P) = (1 : A) := by abel
  rw [h, splitKernel_one]

theorem splitKernel_cross_left_zero (hP : P * P = P) :
    splitKernel u P t s * splitKernel u (1 - P) s r = 0 := by
  rw [splitKernel_comp]
  have h : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  rw [h, splitKernel_zero]

theorem splitKernel_cross_right_zero (hP : P * P = P) :
    splitKernel u (1 - P) t s * splitKernel u P s r = 0 := by
  rw [splitKernel_comp]
  have h : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  rw [h, splitKernel_zero]

theorem transport_covariant :
    transport u t P * evolution u t s = evolution u t s * transport u s P := by
  rw [← splitKernel_left_insertion, ← splitKernel_right_insertion]

end InfoGeometry.Algebraic.PolarizedEvolution
