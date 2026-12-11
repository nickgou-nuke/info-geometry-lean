/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.Canonical.EpistemicPoset
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Algebraic Tomita, Krein, and Cayley bridge

This owner develops the first R3 layer over the existing operator-Cayley--Dickson
owner.  It records the algebraic modular inner automorphism, its relative unit
cocycle and star law, and rational Cayley identities with explicit denominator
units.  These are algebraic ring statements; no von Neumann algebra or analytic
Tomita--Takesaki theorem is asserted here.
-/

namespace InfoGeometry.Canonical.TomitaMobiusKreinR3Bridge

variable {A : Type*} [Ring A]

/-- The inner modular automorphism implemented by a unit `Ω`. -/
def modularAut (Ω : Aˣ) : A ≃+* A where
  toFun x := (Ω : A) * x * ((Ω⁻¹ : Aˣ) : A)
  invFun x := ((Ω⁻¹ : Aˣ) : A) * x * (Ω : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

/-- Relative modular cocycle for two invertible algebraic metrics. -/
def connesCocycle (ΩB ΩA : Aˣ) : Aˣ := ΩB * ΩA⁻¹

theorem connesCocycle_chain (ΩC ΩB ΩA : Aˣ) :
    connesCocycle ΩC ΩB * connesCocycle ΩB ΩA = connesCocycle ΩC ΩA := by
  simp [connesCocycle, mul_assoc]

theorem connesCocycle_intertwine (ΩB ΩA : Aˣ) (x : A) :
    modularAut ΩB x =
      (connesCocycle ΩB ΩA : A) * modularAut ΩA x *
        (((connesCocycle ΩB ΩA)⁻¹ : Aˣ) : A) := by
  simp [connesCocycle, modularAut, mul_assoc]

section Star

variable [StarRing A]

/-- Self-adjointness of the relative cocycle is equivalent to commutation of its metrics. -/
theorem connesCocycle_selfAdjoint_iff_commute {ΩB ΩA : Aˣ}
    (hB : IsSelfAdjoint (ΩB : A)) (hA : IsSelfAdjoint (ΩA : A)) :
    IsSelfAdjoint (connesCocycle ΩB ΩA : A) ↔ Commute (ΩA : A) (ΩB : A) := by
  have hAinv : star ((ΩA⁻¹ : Aˣ) : A) = ((ΩA⁻¹ : Aˣ) : A) := by
    have hmul : star ((ΩA⁻¹ : Aˣ) : A) * (ΩA : A) = 1 := by
      calc
        star ((ΩA⁻¹ : Aˣ) : A) * (ΩA : A) =
            star ((ΩA⁻¹ : Aˣ) : A) * star (ΩA : A) := by rw [hA.star_eq]
        _ = star ((ΩA : A) * ((ΩA⁻¹ : Aˣ) : A)) := by rw [← star_mul]
        _ = 1 := by simp
    simpa [mul_assoc] using congr_arg (· * ((ΩA⁻¹ : Aˣ) : A)) hmul
  change star ((ΩB : A) * ((ΩA⁻¹ : Aˣ) : A)) = (ΩB : A) * ((ΩA⁻¹ : Aˣ) : A) ↔ _
  rw [star_mul, hB.star_eq, hAinv]
  constructor
  · intro h
    have hmul := congr_arg (fun t => (ΩA : A) * t * (ΩA : A)) h
    apply (show (ΩA : A) * (ΩB : A) = (ΩB : A) * (ΩA : A) from ?_)
    simpa [mul_assoc] using hmul.symm
  · intro h
    have hmul := congr_arg (fun t => ((ΩA⁻¹ : Aˣ) : A) * t * ((ΩA⁻¹ : Aˣ) : A)) h
    simpa [mul_assoc] using hmul.symm

/-- The relative cocycle's star is the inverse modular image of that cocycle. -/
theorem connesCocycle_star (ΩB ΩA : Aˣ)
    (hB : IsSelfAdjoint (ΩB : A)) (hA : IsSelfAdjoint (ΩA : A)) :
    star (connesCocycle ΩB ΩA : A) =
      (modularAut ΩA).symm (connesCocycle ΩB ΩA : A) := by
  have hAinv : star ((ΩA⁻¹ : Aˣ) : A) = ((ΩA⁻¹ : Aˣ) : A) := by
    have hmul : star ((ΩA⁻¹ : Aˣ) : A) * (ΩA : A) = 1 := by
      calc
        star ((ΩA⁻¹ : Aˣ) : A) * (ΩA : A) =
            star ((ΩA⁻¹ : Aˣ) : A) * star (ΩA : A) := by rw [hA.star_eq]
        _ = star ((ΩA : A) * ((ΩA⁻¹ : Aˣ) : A)) := by rw [← star_mul]
        _ = 1 := by simp
    simpa [mul_assoc] using congr_arg (· * ((ΩA⁻¹ : Aˣ) : A)) hmul
  simp [connesCocycle, modularAut, star_mul, hB.star_eq, hAinv, mul_assoc]

/-- Unitary congruence makes the relative cocycle an exact modular coboundary. -/
theorem connesCocycle_unitary_congruence {ΩB ΩA u : Aˣ}
    (hu : star (u : A) * (u : A) = 1)
    (hcong : star (u : A) * (ΩB : A) * (u : A) = (ΩA : A)) :
    (connesCocycle ΩB ΩA : A) =
      modularAut ΩB ((u⁻¹ : Aˣ) : A) * (u : A) := by
  have hstar : star (u : A) = ((u⁻¹ : Aˣ) : A) := by
    simpa [mul_assoc] using congr_arg (· * ((u⁻¹ : Aˣ) : A)) hu
  have hΩ : (ΩA : A) = ((u⁻¹ : Aˣ) : A) * (ΩB : A) * (u : A) := by
    rw [← hstar, hcong]
  have hΩinv : ((ΩA⁻¹ : Aˣ) : A) =
      ((u⁻¹ : Aˣ) : A) * ((ΩB⁻¹ : Aˣ) : A) * (u : A) := by
    have hmul : (((u⁻¹ : Aˣ) : A) * ((ΩB⁻¹ : Aˣ) : A) * (u : A)) * (ΩA : A) = 1 := by
      rw [hΩ]
      simp [mul_assoc]
    simpa [mul_assoc] using (congr_arg (· * ((ΩA⁻¹ : Aˣ) : A)) hmul).symm
  simp [connesCocycle, modularAut, hΩinv, mul_assoc]

end Star

section Cayley

/-- Rational Cayley transform, represented with a supplied unit denominator. -/
def cayleyExp (x : A) (u : Aˣ) : A := (1 - x) * ((u⁻¹ : Aˣ) : A)

/-- `1 + cayleyExp x` is `2 * u⁻¹` when `u = 1 + x`; this records the exact
denominator obstruction to applying the inverse transform. -/
theorem one_add_cayleyExp (x : A) (u : Aˣ) (hu : (u : A) = 1 + x) :
    1 + cayleyExp x u = (2 : A) * ((u⁻¹ : Aˣ) : A) := by
  calc
    1 + cayleyExp x u = (u : A) * ((u⁻¹ : Aˣ) : A) + (1 - x) * ((u⁻¹ : Aˣ) : A) := by
      simp [cayleyExp]
    _ = ((1 + x) + (1 - x)) * ((u⁻¹ : Aˣ) : A) := by rw [hu]; noncomm_ring
    _ = (2 : A) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring

theorem cayleyExp_comm_form (x : A) (u : Aˣ) (hu : (u : A) = 1 + x) :
    cayleyExp x u = ((u⁻¹ : Aˣ) : A) * (1 - x) := by
  have hcomm : (u : A) * (1 - x) = (1 - x) * (u : A) := by
    rw [hu]
    noncomm_ring
  have hmul := congr_arg (fun t => ((u⁻¹ : Aˣ) : A) * t * ((u⁻¹ : Aˣ) : A)) hcomm
  simpa [cayleyExp, mul_assoc] using hmul

theorem cayleyExp_involutive (x : A) (u two : Aˣ)
    (hu : (u : A) = 1 + x) (htwo : (two : A) = 2) :
    ((two * u⁻¹ : Aˣ) : A) = 1 + cayleyExp x u ∧
      cayleyExp (cayleyExp x u) (two * u⁻¹) = x := by
  have hden : ((two * u⁻¹ : Aˣ) : A) = 1 + cayleyExp x u := by
    rw [one_add_cayleyExp x u hu, Units.val_mul, htwo]
  have hnum : 1 - cayleyExp x u = (2 : A) * x * ((u⁻¹ : Aˣ) : A) := by
    calc
      1 - cayleyExp x u = (u : A) * ((u⁻¹ : Aˣ) : A) - (1 - x) * ((u⁻¹ : Aˣ) : A) := by
        simp [cayleyExp]
      _ = ((1 + x) - (1 - x)) * ((u⁻¹ : Aˣ) : A) := by rw [hu]; noncomm_ring
      _ = (2 : A) * x * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
  have htwo_comm : (2 : A) * x = x * (2 : A) := by noncomm_ring
  refine ⟨hden, ?_⟩
  calc cayleyExp (cayleyExp x u) (two * u⁻¹)
      = (1 - cayleyExp x u) * (((two * u⁻¹)⁻¹ : Aˣ) : A) := rfl
    _ = (2 : A) * x * ((u⁻¹ : Aˣ) : A) * ((u : A) * ((two⁻¹ : Aˣ) : A)) := by
        rw [hnum]; simp [mul_inv_rev, inv_inv, Units.val_mul]
    _ = (x * (2 : A)) * (((u⁻¹ : Aˣ) : A) * (u : A)) * ((two⁻¹ : Aˣ) : A) := by
            rw [htwo_comm]
            noncomm_ring
    _ = x * ((two : A) * ((two⁻¹ : Aˣ) : A)) := by
      rw [Units.inv_mul, mul_one, ← htwo, mul_assoc]
    _ = x := by rw [Units.mul_inv, mul_one]

end Cayley

section Block2Bridge

variable {F : Type*} [CommRing F] [Algebra F A] [StarRing A] {γ : F}

open InfoGeometry.Canonical.EpistemicPoset
open InfoGeometry.Canonical.AlbertCayleyDickson

/-- Block modular conjugation by an explicit inverse pair `(Kinv, K)`:
`M ↦ Kinv * M * K`. -/
def blockModularConj (Kinv K M : Block2 A) : Block2 A := Kinv * M * K

theorem blockModularConj_mul {Kinv K : Block2 A} (h : K * Kinv = 1) (M N : Block2 A) :
    blockModularConj Kinv K (M * N) =
      blockModularConj Kinv K M * blockModularConj Kinv K N := by
  simp only [blockModularConj, Block2.blockMul_assoc]
  rw [← Block2.blockMul_assoc K Kinv (N * K), h, Block2.blockMul_one_left]

/-- The Krein adjoint is block modular conjugation of the conjugate transpose
by the Krein metric pair: `kreinAdj u M = K_u⁻¹ * M† * K_u`. -/
theorem kreinAdj_eq_blockModularConj (u : Aˣ) (M : Block2 A) :
    kreinAdj u M = blockModularConj (kreinKInv u) (kreinK u) (Block2.blockStar M) := rfl

/-- The Krein adjoint preserves diagonal (chiral) blocks, twisting only the
lower-right entry by the metric unit. -/
theorem kreinAdj_chiralDiag (u : Aˣ) (g h : A) :
    kreinAdj u (Block2.chiralDiag g h) =
      Block2.chiralDiag (star g) (((u⁻¹ : Aˣ) : A) * star h * (u : A)) := by
  ext <;> simp [kreinAdj_components, Block2.chiralDiag]

/-- Algebraic Möbius action with a supplied unit denominator:
`(a * x + b) * u⁻¹`. -/
def ringMobius (a b : A) (x : A) (u : Aˣ) : A := (a * x + b) * ((u⁻¹ : Aˣ) : A)

/-- The Cayley transform is the Möbius action `(-1, 1, x, u)`. -/
theorem cayleyExp_eq_ringMobius (x : A) (u : Aˣ) :
    cayleyExp x u = ringMobius (-1) 1 x u := by
  simp only [cayleyExp, ringMobius]
  noncomm_ring

/-- The Krein `ℓ²` form of the embedded Cayley transform has no `Ω`
contribution: it is exactly `cayley* * cayley`. -/
theorem kreinEllSq_opEmbed_cayleyExp (Ω : A) (x : A) (u : Aˣ) :
    kreinEllSq Ω (opEmbed (cayleyExp x u) : AlbertStep F A γ) =
      star (cayleyExp x u) * cayleyExp x u := by
  simp [kreinEllSq, opEmbed]

end Block2Bridge

end InfoGeometry.Canonical.TomitaMobiusKreinR3Bridge
