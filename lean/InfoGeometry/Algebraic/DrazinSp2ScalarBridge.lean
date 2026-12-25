/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.DrazinQuasiModularResolvent
import InfoGeometry.Algebraic.OperatorModularForms
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Drazin splitting under the `Sp₂` Möbius action

This module connects the endomorphism-ring Drazin splitting to the existing
`OperatorModularForms.Sp2.mobius` action.  For scalar coefficients it proves
the exact `d⁻²` radical tangent, under an explicit scalar-star condition and
two-sided core inverse.  For arbitrary coefficients of an actual `Sp₂(E)`
element it proves the noncommutative resolvent expansion with its higher-order
remainder retained; only the indicated one-sided inverses are assumed.
-/

namespace InfoGeometry.Algebraic.DrazinSp2ScalarBridge

open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.DrazinQuasiModularResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable [StarRing (Module.End ℝ V)]

local notation "E" => Module.End ℝ V
local notation "ι" => algebraMap ℝ E

/-- The scalar coefficient matrix of an `SL₂(ℝ)` element, embedded as a
two-sided `Sp₂(E)` element whenever the real scalar embedding is fixed by the
involution of `E`. -/
def scalarSp2 (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (hstar : ∀ r : ℝ, star (ι r) = ι r) : Sp2 E where
  a := ι a
  b := ι b
  c := ι c
  d := ι d
  h_ac := by
    calc
      star (ι a) * ι c = ι (a * c) := by rw [hstar, map_mul]
      _ = ι (c * a) := by rw [mul_comm a c]
      _ = star (ι c) * ι a := by rw [hstar, map_mul]
  h_bd := by
    calc
      star (ι b) * ι d = ι (b * d) := by rw [hstar, map_mul]
      _ = ι (d * b) := by rw [mul_comm b d]
      _ = star (ι d) * ι b := by rw [hstar, map_mul]
  h_ad_cb := by
    calc
      star (ι a) * ι d - star (ι c) * ι b = ι (a * d - c * b) := by
        rw [hstar, hstar, map_sub, ← map_mul, ← map_mul]
      _ = 1 := by rw [mul_comm c b, hdet, map_one]
  h_ab := by
    calc
      ι a * star (ι b) = ι (a * b) := by rw [hstar, map_mul]
      _ = ι (b * a) := by rw [mul_comm a b]
      _ = ι b * star (ι a) := by rw [hstar, map_mul]
  h_cd := by
    calc
      ι c * star (ι d) = ι (c * d) := by rw [hstar, map_mul]
      _ = ι (d * c) := by rw [mul_comm c d]
      _ = ι d * star (ι c) := by rw [hstar, map_mul]
  h_ad_bc := by
    calc
      ι a * star (ι d) - ι b * star (ι c) = ι (a * d - b * c) := by
        rw [hstar, hstar, map_sub, ← map_mul, ← map_mul]
      _ = 1 := by rw [hdet, map_one]

/-- The scalar `Sp₂` denominator unit, built from an inverse of its Drazin
core part. The Drazin radical resolvent theorem supplies both inverse laws. -/
def scalarSp2DenominatorUnit
    (D : Index2Drazin ℝ V) (c d : ℝ) (U : E)
    (hUL : U * (ι c * D.Mcore + ι d) = 1)
    (hUR : (ι c * D.Mcore + ι d) * U = 1) : Eˣ := by
  let Ufull := U - U * (ι c * D.Nrad) * U
  let denom := ι c * D.M + ι d
  refine Units.mk denom Ufull ?_ ?_
  · have h := (drazin_radical_resolvent_is_inverse D c d U hUL hUR).2
    have hdenom : denom = (ι c * D.Mcore + ι d) + ι c * D.Nrad := by
      dsimp [denom]
      rw [D.M_eq_Mcore_add_Nrad]
      noncomm_ring
    calc
      denom * Ufull =
          ((ι c * D.Mcore + ι d) + ι c * D.Nrad) * Ufull := by rw [hdenom]
      _ = 1 := h
  · have h := (drazin_radical_resolvent_is_inverse D c d U hUL hUR).1
    have hdenom : denom = (ι c * D.Mcore + ι d) + ι c * D.Nrad := by
      dsimp [denom]
      rw [D.M_eq_Mcore_add_Nrad]
      noncomm_ring
    calc
      Ufull * denom =
          Ufull * ((ι c * D.Mcore + ι d) + ι c * D.Nrad) := by rw [hdenom]
      _ = 1 := h

/-- The actual `Sp₂` fractional action of scalar coefficients on an
index-at-most-two Drazin endomorphism has the exact radical tangent already
proved for the endomorphism ring.  A unit denominator is constructed from
the supplied two-sided core inverse and the Drazin square-zero radical. -/
theorem scalar_sp2_mobius_drazin_tangent
    (D : Index2Drazin ℝ V) (a b c d : ℝ) (hd : d ≠ 0)
    (U : E)
    (hUL : U * (ι c * D.Mcore + ι d) = 1)
    (hUR : (ι c * D.Mcore + ι d) * U = 1)
    (hdet : a * d - b * c = 1)
    (hstar : ∀ r : ℝ, star (ι r) = ι r) :
    let g := scalarSp2 (V := V) a b c d hdet hstar
    let u := scalarSp2DenominatorUnit D c d U hUL hUR
    Sp2.mobius g D.M u =
      (ι a * D.Mcore + ι b) * U + ι (d⁻¹ ^ 2) * D.Nrad := by
  intro g u
  have htan := drazin_radical_mobius_tangent D a b c d hd U hUL hUR hdet
  have huinv : ((u⁻¹ : Eˣ) : E) = U - U * (ι c * D.Nrad) * U := by rfl
  calc
    Sp2.mobius g D.M u =
        (ι a * D.M + ι b) * (U - U * (ι c * D.Nrad) * U) := by
      dsimp [Sp2.mobius, g, scalarSp2]
      rw [huinv]
    _ = (ι a * D.Mcore + ι b) * U + ι (d⁻¹ ^ 2) * D.Nrad := by
      exact htan

/-- Polynomial functional calculus of the actual scalar `Sp₂` action has the
exact Drazin radical coefficient predicted by the formal derivative. This
connects the noncommutative group action to the endomorphism-ring polynomial
transport theorem; the polynomial is evaluated in `Module.End ℝ V`. -/
theorem scalar_sp2_polynomial_mobius_drazin_tangent
    (D : Index2Drazin ℝ V) (p : Polynomial ℝ) (a b c d : ℝ) (hd : d ≠ 0)
    (U : E)
    (hUL : U * (ι c * D.Mcore + ι d) = 1)
    (hUR : (ι c * D.Mcore + ι d) * U = 1)
    (hdet : a * d - b * c = 1)
    (hstar : ∀ r : ℝ, star (ι r) = ι r) :
    let g := scalarSp2 (V := V) a b c d hdet hstar
    let u := scalarSp2DenominatorUnit D c d U hUL hUR
    Polynomial.aeval (Sp2.mobius g D.M u) p =
      Polynomial.aeval ((ι a * D.Mcore + ι b) * U) p +
        Polynomial.aeval ((ι a * D.Mcore + ι b) * U) p.derivative *
          (ι (d⁻¹ ^ 2) * D.Nrad) := by
  intro g u
  have hMob := scalar_sp2_mobius_drazin_tangent
    D a b c d hd U hUL hUR hdet hstar
  change Sp2.mobius g D.M u =
    (ι a * D.Mcore + ι b) * U + ι (d⁻¹ ^ 2) * D.Nrad at hMob
  have hEnd := drazin_radical_mobius_tangent D a b c d hd U hUL hUR hdet
  have hMobExpr : Sp2.mobius g D.M u =
      (ι a * D.M + ι b) * (U - U * (ι c * D.Nrad) * U) := by
    calc
      Sp2.mobius g D.M u =
          (ι a * D.Mcore + ι b) * U + ι (d⁻¹ ^ 2) * D.Nrad := hMob
      _ = (ι a * D.M + ι b) * (U - U * (ι c * D.Nrad) * U) := hEnd.symm
  calc
    Polynomial.aeval (Sp2.mobius g D.M u) p =
        Polynomial.aeval
          ((ι a * D.M + ι b) * (U - U * (ι c * D.Nrad) * U)) p := by
            rw [hMobExpr]
    _ = Polynomial.aeval ((ι a * D.Mcore + ι b) * U) p +
          Polynomial.aeval ((ι a * D.Mcore + ι b) * U) p.derivative *
            (ι (d⁻¹ ^ 2) * D.Nrad) :=
      polynomial_aeval_drazin_mobius_tangent D p a b c d hd U hUL hUR hdet

/-- The actual `Sp₂(E)` Möbius action on a Drazin split, with its exact
noncommutative inverse remainder retained. Here `E = Module.End ℝ V`, the
coefficients of `g` need not commute with the core, radical, or core inverse,
and the full denominator is represented by the supplied unit `u`. The
quadratic and higher correction is explicit, so this theorem does not infer
first-order exactness from `Nrad ^ 2 = 0` alone. -/
theorem sp2_mobius_drazin_noncomm_remainder
    (D : Index2Drazin ℝ V) (g : Sp2 E) (U : E)
    (hcore : U * Sp2.j g D.Mcore = 1) (u : Eˣ)
    (hfull : Sp2.j g D.M * (↑(u⁻¹) : E) = 1) :
    let K := g.c * D.Nrad
    let B := g.a * D.Mcore + g.b
    let R := g.a * D.Nrad
    let Vfull := (↑(u⁻¹) : E)
    Sp2.mobius g D.M u =
      B * U + R * U - B * U * K * U - R * U * K * U +
        (B + R) * U * K * U * K * Vfull := by
  intro K B R Vfull
  have hden : Sp2.j g D.M = Sp2.j g D.Mcore + K := by
    dsimp [Sp2.j, K]
    rw [D.M_eq_Mcore_add_Nrad]
    noncomm_ring
  have hfull' : (Sp2.j g D.Mcore + K) * Vfull = 1 := by
    rw [← hden]
    exact hfull
  have hres :=
    InfoGeometry.PureMath.OperatorQuasiModularDerivations.inverse_perturbation_remainder
      hcore hfull'
  have hnum : g.a * D.M + g.b = B + R := by
    dsimp [B, R]
    rw [D.M_eq_Mcore_add_Nrad]
    noncomm_ring
  calc
    Sp2.mobius g D.M u = (B + R) * Vfull := by
      dsimp [Sp2.mobius, Vfull]
      rw [hnum]
    _ = (B + R) * (U - U * K * U + U * K * U * K * Vfull) := by
      exact congrArg (fun X : E => (B + R) * X) hres
    _ = B * U + R * U - B * U * K * U - R * U * K * U +
          (B + R) * U * K * U * K * Vfull := by noncomm_ring

#print axioms scalar_sp2_mobius_drazin_tangent
#print axioms scalar_sp2_polynomial_mobius_drazin_tangent
#print axioms sp2_mobius_drazin_noncomm_remainder

end InfoGeometry.Algebraic.DrazinSp2ScalarBridge
