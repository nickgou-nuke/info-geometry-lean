/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing

/-!
# Redheffer feedback elimination over an arbitrary ring

The two scattering matrices use transmission-first output order. For external
inputs `x, y`, internal waves `p, q`, and external outputs `r, l`, their equations
are

* `p = A₀₀ x + A₀₁ q`, `l = A₁₀ x + A₁₁ q`;
* `r = B₀₀ p + B₀₁ y`, `q = B₁₀ p + B₁₁ y`.

A supplied unit `u` must equal `1 - A₀₁ B₁₀`. Its inverse constructs the unique
internal solution and the four coefficients of the combined scattering matrix.
The order of every product is retained. The lower-right coefficient uses the
expanded opposite resolvent `1 + B₁₀ u⁻¹ A₀₁`, so no second inverse is assumed.

This module treats matrices over an arbitrary associative ring, with amplitudes
in its regular module. It proves algebraic elimination, not positivity,
analyticity, physical realizability, or convergence of infinite cascades.
-/

namespace InfoGeometry.OperatorAlgebra.RedhefferFeedback

variable {R : Type*} [Ring R]

/-- The forward internal wave, using only the certified feedback inverse. -/
def forwardWave (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) (x y : R) : R :=
  (↑u⁻¹ : R) * (A 0 0 * x + A 0 1 * B 1 1 * y)

/-- The backward internal wave, reconstructed from the second scatterer. -/
def backwardWave (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) (x y : R) : R :=
  B 1 0 * forwardWave A B u x y + B 1 1 * y

/-- The scattering matrix of `A` followed by `B`. Its rows are ordered as
the outgoing wave on the right, then the outgoing wave on the left. -/
def redheffer (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) :
    Matrix (Fin 2) (Fin 2) R :=
  !![B 0 0 * (↑u⁻¹ : R) * A 0 0,
      B 0 1 + B 0 0 * (↑u⁻¹ : R) * A 0 1 * B 1 1;
     A 1 0 + A 1 1 * B 1 0 * (↑u⁻¹ : R) * A 0 0,
      A 1 1 * (1 + B 1 0 * (↑u⁻¹ : R) * A 0 1) * B 1 1]

/-- The four ordered Redheffer coefficients, stated together. -/
theorem redheffer_coefficients (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) :
    redheffer A B u 0 0 = B 0 0 * (↑u⁻¹ : R) * A 0 0 ∧
    redheffer A B u 0 1 =
      B 0 1 + B 0 0 * (↑u⁻¹ : R) * A 0 1 * B 1 1 ∧
    redheffer A B u 1 0 =
      A 1 0 + A 1 1 * B 1 0 * (↑u⁻¹ : R) * A 0 0 ∧
    redheffer A B u 1 1 =
      A 1 1 * (1 + B 1 0 * (↑u⁻¹ : R) * A 0 1) * B 1 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The constructed internal waves satisfy both feedback equations. -/
theorem internal_solution (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) (x y : R) :
    forwardWave A B u x y =
      A 0 0 * x + A 0 1 * backwardWave A B u x y ∧
    backwardWave A B u x y =
      B 1 0 * forwardWave A B u x y + B 1 1 * y := by
  have hden : (1 - A 0 1 * B 1 0) * forwardWave A B u x y =
      A 0 0 * x + A 0 1 * B 1 1 * y := by
    rw [← hu, forwardWave, Units.mul_inv_cancel_left]
  refine ⟨?_, rfl⟩
  calc
    forwardWave A B u x y =
        (1 - A 0 1 * B 1 0) * forwardWave A B u x y +
          A 0 1 * (B 1 0 * forwardWave A B u x y) := by noncomm_ring
    _ = (A 0 0 * x + A 0 1 * B 1 1 * y) +
          A 0 1 * (B 1 0 * forwardWave A B u x y) := by rw [hden]
    _ = A 0 0 * x + A 0 1 * backwardWave A B u x y := by
      unfold backwardWave
      noncomm_ring

/-- Every solution of the two feedback equations equals the constructed one. -/
theorem internal_unique (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) (x y p q : R)
    (hp : p = A 0 0 * x + A 0 1 * q)
    (hq : q = B 1 0 * p + B 1 1 * y) :
    p = forwardWave A B u x y ∧ q = backwardWave A B u x y := by
  have heq : p = A 0 0 * x + A 0 1 * (B 1 0 * p + B 1 1 * y) := by
    calc
      p = A 0 0 * x + A 0 1 * q := hp
      _ = A 0 0 * x + A 0 1 * (B 1 0 * p + B 1 1 * y) := by rw [hq]
  have hden : (u : R) * p = A 0 0 * x + A 0 1 * B 1 1 * y := by
    rw [hu]
    calc
      (1 - A 0 1 * B 1 0) * p =
          (p - (A 0 0 * x + A 0 1 * (B 1 0 * p + B 1 1 * y))) +
            (A 0 0 * x + A 0 1 * B 1 1 * y) := by noncomm_ring
      _ = A 0 0 * x + A 0 1 * B 1 1 * y := by
        rw [← heq, sub_self, zero_add]
  have hp' : p = forwardWave A B u x y := by
    unfold forwardWave
    exact (Units.eq_inv_mul_iff_mul_eq u).2 hden
  refine ⟨hp', ?_⟩
  calc
    q = B 1 0 * p + B 1 1 * y := hq
    _ = backwardWave A B u x y := by rw [hp']; rfl

/-- Existence and uniqueness of the internal feedback state. -/
theorem internal_existsUnique (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) (x y : R) :
    ∃! v : R × R,
      v.1 = A 0 0 * x + A 0 1 * v.2 ∧
      v.2 = B 1 0 * v.1 + B 1 1 * y := by
  refine ⟨(forwardWave A B u x y, backwardWave A B u x y),
    internal_solution A B u hu x y, ?_⟩
  intro v hv
  obtain ⟨hp, hq⟩ := internal_unique A B u hu x y v.1 v.2 hv.1 hv.2
  exact Prod.ext hp hq

/-- Substitution of the internal solution gives the four Redheffer
coefficients as the actual external response. -/
theorem external_outputs (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (x y : R) :
    B 0 0 * forwardWave A B u x y + B 0 1 * y =
      redheffer A B u 0 0 * x + redheffer A B u 0 1 * y ∧
    A 1 0 * x + A 1 1 * backwardWave A B u x y =
      redheffer A B u 1 0 * x + redheffer A B u 1 1 * y := by
  constructor
  · change B 0 0 * ((↑u⁻¹ : R) * (A 0 0 * x + A 0 1 * B 1 1 * y)) +
        B 0 1 * y =
      (B 0 0 * (↑u⁻¹ : R) * A 0 0) * x +
        (B 0 1 + B 0 0 * (↑u⁻¹ : R) * A 0 1 * B 1 1) * y
    noncomm_ring
  · change A 1 0 * x + A 1 1 *
        (B 1 0 * ((↑u⁻¹ : R) * (A 0 0 * x + A 0 1 * B 1 1 * y)) +
          B 1 1 * y) =
      (A 1 0 + A 1 1 * B 1 0 * (↑u⁻¹ : R) * A 0 0) * x +
        (A 1 1 * (1 + B 1 0 * (↑u⁻¹ : R) * A 0 1) * B 1 1) * y
    noncomm_ring

/-- Eliminating the connected internal ports is equivalent to the combined
scattering law. Both implications use actual solutions of all four equations. -/
theorem connected_iff (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) (x y l r : R) :
    (∃ p q : R,
      p = A 0 0 * x + A 0 1 * q ∧
      l = A 1 0 * x + A 1 1 * q ∧
      r = B 0 0 * p + B 0 1 * y ∧
      q = B 1 0 * p + B 1 1 * y) ↔
    r = redheffer A B u 0 0 * x + redheffer A B u 0 1 * y ∧
    l = redheffer A B u 1 0 * x + redheffer A B u 1 1 * y := by
  constructor
  · rintro ⟨p, q, hp, hl, hr, hq⟩
    obtain ⟨hp', hq'⟩ := internal_unique A B u hu x y p q hp hq
    have hout := external_outputs A B u x y
    constructor
    · calc
        r = B 0 0 * p + B 0 1 * y := hr
        _ = B 0 0 * forwardWave A B u x y + B 0 1 * y := by rw [hp']
        _ = redheffer A B u 0 0 * x + redheffer A B u 0 1 * y := hout.1
    · calc
        l = A 1 0 * x + A 1 1 * q := hl
        _ = A 1 0 * x + A 1 1 * backwardWave A B u x y := by rw [hq']
        _ = redheffer A B u 1 0 * x + redheffer A B u 1 1 * y := hout.2
  · rintro ⟨hr, hl⟩
    have hsol := internal_solution A B u hu x y
    have hout := external_outputs A B u x y
    exact ⟨forwardWave A B u x y, backwardWave A B u x y,
      hsol.1, hl.trans hout.2.symm, hr.trans hout.1.symm, hsol.2⟩

end InfoGeometry.OperatorAlgebra.RedhefferFeedback
