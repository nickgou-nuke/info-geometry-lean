/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
# Certified Möbius charts in actual Peirce corners

Let `P² = P` in an arbitrary associative ring and put `Q = 1-P`.
The affine coordinate is the existing corner `conePlus P Z = P Z Q`.
The homogeneous graph is `P Z Q + Q`, with numerator and denominator
`P M (P Z Q + Q)` and `Q M (P Z Q + Q)`.

A denominator inverse is supplied in the corner `Q B Q`: its support
identities and its inverse laws have identity `Q`, not the ambient `1`.
The ordered denominator cocycle, fraction composition, and reverse-chart
denominator are consequences of these certificates. No scalar, commutative,
analytic, or nonassociative specialization is used.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceMoebiusCocycle

open InfoGeometry.OperatorAlgebra.PeirceSpine

variable {B : Type*} [Ring B]

/-- The graph of an off-diagonal Peirce coordinate. -/
def graph (P Z : B) : B := conePlus P Z + (1 - P)

/-- Upper component of the transformed graph. -/
def numerator (P M Z : B) : B := P * M * graph P Z

/-- Lower component of the transformed graph, an element of `Q B Q`. -/
def denominator (P M Z : B) : B := (1 - P) * M * graph P Z

/-- Right affine fraction; inverse validity is an explicit theorem hypothesis. -/
def fraction (P M Z U : B) : B := numerator P M Z * U

section Idempotent

variable {P : B} (hP : P * P = P)
include hP

theorem complement_mul_complement : (1 - P) * (1 - P) = 1 - P := by
  calc
    (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP]; abel

theorem conePlus_mul_complement (Z : B) :
    conePlus P Z * (1 - P) = conePlus P Z := by
  rw [conePlus, mul_assoc, complement_mul_complement hP]

theorem complement_mul_conePlus (Z : B) :
    (1 - P) * conePlus P Z = 0 := by
  rw [sub_mul, one_mul, P_mul_conePlus hP, sub_self]

theorem graph_mul_complement (Z : B) : graph P Z * (1 - P) = graph P Z := by
  rw [graph, add_mul, conePlus_mul_complement hP, complement_mul_complement hP]

theorem P_mul_graph (Z : B) : P * graph P Z = conePlus P Z := by
  rw [graph, mul_add, P_mul_conePlus hP, mul_sub, mul_one, hP, sub_self,
    add_zero]

theorem complement_mul_graph (Z : B) : (1 - P) * graph P Z = 1 - P := by
  rw [graph, mul_add, complement_mul_conePlus hP, complement_mul_complement hP,
    zero_add]

theorem P_mul_numerator (M Z : B) : P * numerator P M Z = numerator P M Z := by
  simp only [numerator, ← mul_assoc, hP]

theorem numerator_mul_complement (M Z : B) :
    numerator P M Z * (1 - P) = numerator P M Z := by
  rw [numerator, mul_assoc, graph_mul_complement hP]

theorem complement_mul_denominator (M Z : B) :
    (1 - P) * denominator P M Z = denominator P M Z := by
  simp only [denominator, ← mul_assoc, complement_mul_complement hP]

theorem denominator_mul_complement (M Z : B) :
    denominator P M Z * (1 - P) = denominator P M Z := by
  rw [denominator, mul_assoc, graph_mul_complement hP]

/-- An ambient unit for the padded denominator produces the actual corner
inverse by compression. The padding is removed on both sides. -/
theorem inverse_of_padded_unit (M Z : B) (u : Bˣ)
    (hu : (u : B) = P + denominator P M Z) :
    let U := peirce00 P (↑(u⁻¹) : B)
    (1 - P) * U = U ∧ U * (1 - P) = U ∧
      U * denominator P M Z = 1 - P ∧ denominator P M Z * U = 1 - P := by
  have hQD : (1 - P) * (u : B) = denominator P M Z := by
    rw [hu, mul_add, sub_mul, one_mul, hP, sub_self, zero_add,
      complement_mul_denominator hP]
  have hDQ : (u : B) * (1 - P) = denominator P M Z := by
    rw [hu, add_mul, mul_sub, mul_one, hP, sub_self, zero_add,
      denominator_mul_complement hP]
  dsimp only [peirce00]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [← mul_assoc, complement_mul_complement hP]
  · rw [mul_assoc, complement_mul_complement hP]
  · rw [mul_assoc, complement_mul_denominator hP, ← hDQ, ← mul_assoc,
      mul_assoc (1 - P), Units.inv_mul, mul_one, complement_mul_complement hP]
  · rw [← mul_assoc, ← mul_assoc, denominator_mul_complement hP, ← hQD,
      mul_assoc (1 - P), Units.mul_inv, mul_one, complement_mul_complement hP]

/-- The graph formulas are precisely the usual Peirce block formulas. -/
theorem numerator_eq_blocks (M Z : B) :
    numerator P M Z = peirce11 P M * conePlus P Z + conePlus P M := by
  simp only [numerator, graph, peirce11, conePlus, mul_add, mul_assoc,
    P_mul_P' hP]

theorem denominator_eq_blocks (M Z : B) :
    denominator P M Z = coneMinus P M * conePlus P Z + peirce00 P M := by
  simp only [denominator, graph, coneMinus, conePlus, peirce00, mul_add,
    mul_assoc, P_mul_P' hP]

/-- Only the denominator's left inverse is needed to reconstruct the numerator. -/
theorem fraction_mul_denominator (M Z U : B)
    (hL : U * denominator P M Z = 1 - P) :
    fraction P M Z U * denominator P M Z = numerator P M Z := by
  rw [fraction, mul_assoc, hL, numerator_mul_complement hP]

/-- A right-supported inverse puts the fraction back in the upper corner. -/
theorem conePlus_fraction (M Z U : B) (hUQ : U * (1 - P) = U) :
    conePlus P (fraction P M Z U) = fraction P M Z U := by
  dsimp only [conePlus, fraction]
  rw [← mul_assoc P, P_mul_numerator hP, mul_assoc, hUQ]

/-- Reconstruction of the homogeneous graph from its normalized affine chart. -/
theorem graph_factorization (M Z U : B)
    (hUQ : U * (1 - P) = U)
    (hL : U * denominator P M Z = 1 - P) :
    graph P (fraction P M Z U) * denominator P M Z = M * graph P Z := by
  rw [graph, conePlus_fraction hP M Z U hUQ, add_mul,
    fraction_mul_denominator hP M Z U hL, complement_mul_denominator hP]
  dsimp only [numerator, denominator]
  noncomm_ring

/-- Ordered numerator factorization for the ambient product `M*N`. -/
theorem numerator_mul (M N Z U : B)
    (hUQ : U * (1 - P) = U)
    (hL : U * denominator P N Z = 1 - P) :
    numerator P (M * N) Z =
      numerator P M (fraction P N Z U) * denominator P N Z := by
  calc
    numerator P (M * N) Z = P * M * (N * graph P Z) := by
      simp only [numerator, mul_assoc]
    _ = P * M * (graph P (fraction P N Z U) * denominator P N Z) := by
      rw [graph_factorization hP N Z U hUQ hL]
    _ = numerator P M (fraction P N Z U) * denominator P N Z := by
      simp only [numerator, mul_assoc]

/-- The noncommutative cocycle has the order `J(M, N·Z) * J(N,Z)`. -/
theorem denominator_mul (M N Z U : B)
    (hUQ : U * (1 - P) = U)
    (hL : U * denominator P N Z = 1 - P) :
    denominator P (M * N) Z =
      denominator P M (fraction P N Z U) * denominator P N Z := by
  calc
    denominator P (M * N) Z = (1 - P) * M * (N * graph P Z) := by
      simp only [denominator, mul_assoc]
    _ = (1 - P) * M * (graph P (fraction P N Z U) * denominator P N Z) := by
      rw [graph_factorization hP N Z U hUQ hL]
    _ = denominator P M (fraction P N Z U) * denominator P N Z := by
      simp only [denominator, mul_assoc]

/-- Successive fractions use the reversed product `U*V` of inverse certificates. -/
theorem fraction_mul (M N Z U V : B)
    (hUQ : U * (1 - P) = U)
    (hL : U * denominator P N Z = 1 - P)
    (hR : denominator P N Z * U = 1 - P) :
    fraction P (M * N) Z (U * V) = fraction P M (fraction P N Z U) V := by
  dsimp only [fraction]
  rw [numerator_mul hP M N Z U hUQ hL]
  calc
    numerator P M (fraction P N Z U) * denominator P N Z * (U * V) =
        numerator P M (fraction P N Z U) * (denominator P N Z * U) * V := by
      simp only [mul_assoc]
    _ = numerator P M (fraction P N Z U) * V := by
      rw [hR, numerator_mul_complement hP]

/-- The inverse product certifies both sides of the composite denominator. -/
theorem composite_inverse (M N Z U V : B)
    (hUQ : U * (1 - P) = U)
    (hUL : U * denominator P N Z = 1 - P)
    (hUR : denominator P N Z * U = 1 - P)
    (hVL : V * denominator P M (fraction P N Z U) = 1 - P)
    (hVR : denominator P M (fraction P N Z U) * V = 1 - P) :
    (U * V) * denominator P (M * N) Z = 1 - P ∧
      denominator P (M * N) Z * (U * V) = 1 - P := by
  rw [denominator_mul hP M N Z U hUQ hUL]
  constructor
  · calc
      (U * V) * (denominator P M (fraction P N Z U) * denominator P N Z) =
          U * (V * denominator P M (fraction P N Z U)) * denominator P N Z := by
        simp only [mul_assoc]
      _ = 1 - P := by rw [hVL, hUQ, hUL]
  · calc
      (denominator P M (fraction P N Z U) * denominator P N Z) * (U * V) =
          denominator P M (fraction P N Z U) * (denominator P N Z * U) * V := by
        simp only [mul_assoc]
      _ = 1 - P := by rw [hUR, denominator_mul_complement hP, hVR]

theorem numerator_one (Z : B) : numerator P 1 Z = conePlus P Z := by
  rw [numerator, mul_one, P_mul_graph hP]

theorem denominator_one (Z : B) : denominator P 1 Z = 1 - P := by
  rw [denominator, mul_one, complement_mul_graph hP]

/-- The identity chart returns the original upper-corner coordinate. -/
theorem fraction_one (Z : B) : fraction P 1 Z (1 - P) = conePlus P Z := by
  rw [fraction, numerator_one hP, conePlus_mul_complement hP]

/-- Upper shear gives a concrete family of admissible charts with translation
as its affine action. The inverse of the denominator is the same corner unit. -/
theorem upper_shear_chart (T Z : B) :
    denominator P (1 + conePlus P T) Z = 1 - P ∧
      fraction P (1 + conePlus P T) Z (1 - P) = conePlus P (Z + T) := by
  have hs : conePlus P T * graph P Z = conePlus P T := by
    rw [graph, mul_add, conePlus_mul_conePlus hP, zero_add,
      conePlus_mul_complement hP]
  constructor
  · rw [denominator, mul_add, mul_one, complement_mul_conePlus hP, add_zero,
      complement_mul_graph hP]
  · rw [fraction, numerator_mul_complement hP, numerator, mul_add, mul_one,
      P_mul_conePlus hP, add_mul, P_mul_graph hP, hs, conePlus_add]

/-- For an invertible ambient operator, the denominator of its reverse chart
is the supplied corner inverse. No global inverse of the corner is postulated. -/
theorem denominator_unit_inv (g : Bˣ) (Z U : B)
    (hQU : (1 - P) * U = U) (hUQ : U * (1 - P) = U)
    (hL : U * denominator P (g : B) Z = 1 - P)
    (hR : denominator P (g : B) Z * U = 1 - P) :
    denominator P (↑(g⁻¹) : B) (fraction P (g : B) Z U) = U := by
  have hcomp := denominator_mul hP (↑(g⁻¹) : B) (g : B) Z U hUQ hL
  rw [Units.inv_mul, denominator_one hP] at hcomp
  calc
    denominator P (↑(g⁻¹) : B) (fraction P (g : B) Z U) =
        denominator P (↑(g⁻¹) : B) (fraction P (g : B) Z U) * (1 - P) :=
      (denominator_mul_complement hP _ _).symm
    _ = (denominator P (↑(g⁻¹) : B) (fraction P (g : B) Z U) *
        denominator P (g : B) Z) * U := by rw [mul_assoc, hR]
    _ = U := by rw [← hcomp, hQU]

/-- Applying the inverse ambient operator in the reverse certified chart
recovers the initial upper-corner coordinate. -/
theorem fraction_unit_inv (g : Bˣ) (Z U : B)
    (hUQ : U * (1 - P) = U)
    (hL : U * denominator P (g : B) Z = 1 - P)
    (hR : denominator P (g : B) Z * U = 1 - P) :
    fraction P (↑(g⁻¹) : B) (fraction P (g : B) Z U)
        (denominator P (g : B) Z) = conePlus P Z := by
  have hcomp := fraction_mul hP (↑(g⁻¹) : B) (g : B) Z U
    (denominator P (g : B) Z) hUQ hL hR
  rw [Units.inv_mul, hL, fraction_one hP] at hcomp
  exact hcomp.symm

/-- The denominator is the Schur expression for the upper pivot `-P`.
Only the corner idempotent is used; `Z` need not be invertible. -/
theorem denominator_eq_negative_pivot_schur (M Z : B) :
    denominator P M Z =
      peirce00 P M - coneMinus P M * (-P) * conePlus P Z := by
  rw [denominator_eq_blocks hP]
  have hCP := coneMinus_mul_P hP M
  rw [mul_neg, neg_mul, hCP, sub_neg_eq_add, add_comm]

end Idempotent

/-- Woodbury inversion, including both supports of the resulting inverse.
The middle inverse is compressed into `P B P` before use. -/
theorem denominator_woodbury {P : B} (hP : P * P = P) (M Z U V : B)
    (hQU : (1 - P) * U = U) (hUQ : U * (1 - P) = U)
    (hUD : U * peirce00 P M = 1 - P) (hDU : peirce00 P M * U = 1 - P)
    (hTS : peirce11 P V * (P + conePlus P Z * U * coneMinus P M) = P)
    (hST : (P + conePlus P Z * U * coneMinus P M) * peirce11 P V = P) :
    let W := U - U * coneMinus P M * peirce11 P V * conePlus P Z * U
    (1 - P) * W = W ∧ W * (1 - P) = W ∧
      W * denominator P M Z = 1 - P ∧ denominator P M Z * W = 1 - P := by
  let C := coneMinus P M
  let X := conePlus P Z
  let D := peirce00 P M
  let T := peirce11 P V
  have hCP : C * P = C := coneMinus_mul_P hP M
  have hQC : (1 - P) * C = C := by
    simp only [C, coneMinus, ← mul_assoc, complement_mul_complement hP]
  have hPX : P * X = X := P_mul_conePlus hP Z
  have hXQ : X * (1 - P) = X := conePlus_mul_complement hP Z
  have h₁ : X * U * (C * X + D) = (P + X * U * C) * X := by
    calc
      X * U * (C * X + D) = X * U * C * X + X * (U * D) := by noncomm_ring
      _ = X * U * C * X + X := by rw [hUD, hXQ]
      _ = (P + X * U * C) * X := by rw [add_mul, hPX, add_comm]
  have h₂ : (C * X + D) * U * C = C * (P + X * U * C) := by
    calc
      (C * X + D) * U * C = C * X * U * C + (D * U) * C := by noncomm_ring
      _ = C * X * U * C + C := by rw [hDU, hQC]
      _ = C * (P + X * U * C) := by rw [mul_add, hCP]; noncomm_ring
  have hTS' : T * (P + X * U * C) = P := hTS
  have hST' : (P + X * U * C) * T = P := hST
  dsimp only
  rw [denominator_eq_blocks hP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_sub, ← mul_assoc, hQU]
  · simp only [sub_mul, mul_assoc, hUQ]
  · calc
      (U - U * C * T * X * U) * (C * X + D) =
          U * (C * X + D) - U * C * T * (X * U * (C * X + D)) := by noncomm_ring
      _ = U * (C * X + D) - U * C * (T * (P + X * U * C)) * X := by
        rw [h₁]; simp only [mul_assoc]
      _ = U * (C * X + D) - U * C * X := by rw [hTS', mul_assoc U C P, hCP]
      _ = 1 - P := by rw [mul_add, hUD, ← mul_assoc U C X]; abel
  · calc
      (C * X + D) * (U - U * C * T * X * U) =
          (C * X + D) * U - (C * X + D) * U * C * T * X * U := by noncomm_ring
      _ = (C * X + D) * U - C * ((P + X * U * C) * T) * X * U := by
        rw [h₂]; simp only [mul_assoc]
      _ = (C * X + D) * U - C * X * U := by rw [hST', hCP]
      _ = 1 - P := by rw [add_mul, hDU]; abel

end InfoGeometry.OperatorAlgebra.PeirceMoebiusCocycle
