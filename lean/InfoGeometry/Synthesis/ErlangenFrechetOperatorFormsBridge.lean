/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OperatorModularForms
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Automorphy covariance of the Souriau weighted trace pairing

For the finite carrier `Mₙ(ℂ)`, the pairing below is the trace contraction
`Tr(Q X Q Y)`. Under the exact inverse-congruence transport supplied by the
noncommutative `Sp₂` action, it is invariant. This file proves that covariance
and the transformed two-sided inverse statement; it does not assert positivity
or identify this pairing with a Hilbert-space metric.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ErlangenFrechetOperatorFormsBridge

open InfoGeometry.Algebraic.OperatorModularForms

noncomputable section

variable {n : ℕ} [DecidableEq (Fin n)]

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Transport of an operator variation induced by the polarized kernel's
right and left automorphy factors. -/
def inverseCongruenceTransport (u : (Mat n)ˣ) (X : Mat n) : Mat n :=
  star (↑u⁻¹ : Mat n) * X * (↑u⁻¹ : Mat n)

/-- The Souriau-weighted trace contraction on two operator variations. -/
def souriauWeightedTracePairing (Q X Y : Mat n) : ℂ :=
  Matrix.trace (Q * X * Q * Y)

/-- The weighted trace contraction is invariant under inverse-congruence
transport of its two variations and congruence transport of its momentum. -/
theorem souriauWeightedTracePairing_congruence
    (u : (Mat n)ˣ) (Q X Y : Mat n) :
    souriauWeightedTracePairing
        ((u : Mat n) * Q * star (u : Mat n))
        (inverseCongruenceTransport u X)
        (inverseCongruenceTransport u Y) =
      souriauWeightedTracePairing Q X Y := by
  have hVUval : (↑u⁻¹ : Mat n) * (↑u : Mat n) = 1 := Units.inv_mul u
  let U : Mat n := u
  let V : Mat n := ↑u⁻¹
  have hVU : V * U = 1 := by
    dsimp [V, U]
    exact hVUval
  have hstar : star U * star V = 1 := by
    rw [← star_mul, hVU, star_one]
  have hprod :
      (U * Q * star U) * (star V * X * V) *
          (U * Q * star U) * (star V * Y * V) =
        U * (Q * X * Q * Y) * V := by
    calc
      (U * Q * star U) * (star V * X * V) *
          (U * Q * star U) * (star V * Y * V) =
          U * Q * (star U * star V) * X * (V * U) *
            Q * (star U * star V) * Y * V := by noncomm_ring
      _ = U * (Q * X * Q * Y) * V := by rw [hstar, hVU]; noncomm_ring
  have htrace (A : Mat n) :
      Matrix.trace ((↑u : Mat n) * A * (↑u⁻¹ : Mat n)) = Matrix.trace A := by
    calc
      Matrix.trace ((↑u : Mat n) * A * (↑u⁻¹ : Mat n)) =
          Matrix.trace ((↑u : Mat n) * (A * (↑u⁻¹ : Mat n))) := by
            rw [mul_assoc]
      _ = Matrix.trace ((A * (↑u⁻¹ : Mat n)) * (↑u : Mat n)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (A * ((↑u⁻¹ : Mat n) * (↑u : Mat n))) := by
            rw [mul_assoc]
      _ = Matrix.trace A := by rw [hVUval, mul_one]
  unfold souriauWeightedTracePairing inverseCongruenceTransport
  dsimp only [U, V] at hprod ⊢
  calc
    Matrix.trace ((↑u * Q * star (↑u)) *
        (star (↑u⁻¹) * X * ↑u⁻¹) *
        (↑u * Q * star (↑u)) *
        (star (↑u⁻¹) * Y * ↑u⁻¹)) =
        Matrix.trace (↑u * (Q * X * Q * Y) * ↑u⁻¹) := by
          rw [hprod]
    _ = Matrix.trace (Q * X * Q * Y) := htrace (Q * X * Q * Y)

/-- The `Sp₂` Souriau momentum law and the weighted trace covariance hold
simultaneously for the same transported momentum and variations. -/
theorem sp2_souriau_weighted_trace_automorphy
    (g : Sp2 (Mat n)) (Z Q : Mat n) (u : (Mat n)ˣ)
    (hu : Sp2.j g Z = u)
    (hQL : Q * (Z - star Z) = 1)
    (hQR : (Z - star Z) * Q = 1)
    (X Y : Mat n) :
    let W := Sp2.mobius g Z u
    let Q' := Sp2.j g Z * Q * star (Sp2.j g Z)
    ((Q' * (W - star W) = 1) ∧ ((W - star W) * Q' = 1)) ∧
      souriauWeightedTracePairing Q'
        (inverseCongruenceTransport u X)
        (inverseCongruenceTransport u Y) =
      souriauWeightedTracePairing Q X Y := by
  intro W Q'
  refine ⟨Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR, ?_⟩
  change souriauWeightedTracePairing
      ((Sp2.j g Z : Mat n) * Q * star (Sp2.j g Z : Mat n))
      (inverseCongruenceTransport u X)
      (inverseCongruenceTransport u Y) =
    souriauWeightedTracePairing Q X Y
  rw [hu]
  exact souriauWeightedTracePairing_congruence u Q X Y

#print axioms souriauWeightedTracePairing_congruence
#print axioms sp2_souriau_weighted_trace_automorphy

end

end InfoGeometry.Synthesis.ErlangenFrechetOperatorFormsBridge
