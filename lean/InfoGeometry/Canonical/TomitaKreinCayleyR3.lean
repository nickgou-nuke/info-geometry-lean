/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
import InfoGeometry.Canonical.TomitaMobiusCayleyBridge
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle

set_option autoImplicit false

/-!
# Algebraic relative modular units and Krein Cayley transport

This file extends the finite Tomita/Cayley transport owner with ring-level
identities for invertible self-adjoint weights.  `relativeModularUnit` is an
algebraic relative modular implementer; no analytic Connes cocycle or modular
one-parameter group is asserted here.
-/

namespace InfoGeometry.Canonical.TomitaKreinCayleyR3

open scoped Matrix

variable {A : Type*} [Ring A] [StarRing A]

@[reducible] def Block2 (A : Type*) := Matrix (Fin 2) (Fin 2) A

private def chiralDiag {A : Type*} [Ring A] (g h : A) : Block2 A :=
  !![g, 0; 0, h]

@[simp] private theorem chiralDiag_apply {A : Type*} [Ring A] (g h : A) (i j : Fin 2) :
    chiralDiag g h i j = if i = 0 ∧ j = 0 then g else if i = 1 ∧ j = 1 then h else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Krein adjoint on associative two-by-two blocks for the metric
`diag(1, Ω)`, with `Ω` represented by a unit. -/
def blockKreinAdj (Ω : Aˣ) (M : Block2 A) : Block2 A :=
  chiralDiag 1 ((Ω⁻¹ : Aˣ) : A) * Mᴴ * chiralDiag 1 (Ω : A)

/-- The first Peirce column, identified with the operator-twisted
Cayley--Dickson carrier. -/
def leftPeirceColumn (Ω : A) (M : Block2 A) :
    InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD A Ω :=
  ⟨M 0 0, M 1 0⟩

section BlockTransport

variable {B : Type*} [Ring B] [StarRing B]

/-- Block conjugation induced by the same base equivalence and congruence unit
used by the operator Cayley--Dickson lift. -/
def blockCongruenceEquiv (φ : A ≃⋆+* B) (u : Bˣ) : Block2 A ≃+* Block2 B where
  toFun M := chiralDiag 1 (u : B) * M.map φ * chiralDiag 1 ((u⁻¹ : Bˣ) : B)
  invFun N := (chiralDiag 1 ((u⁻¹ : Bˣ) : B) * N * chiralDiag 1 (u : B)).map φ.symm
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  right_inv N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  map_mul' M N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
        mul_add, add_mul, mul_assoc]
  map_add' M N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, mul_add, add_mul]

theorem blockCongruenceEquiv_leftPeirceColumn
    {ΩA : Aˣ} {ΩB : Bˣ} (φ : A ≃⋆+* B) (u : Bˣ)
    (hcong : star (u : B) * (ΩB : B) * (u : B) = φ (ΩA : A))
    (M : Block2 A) :
    leftPeirceColumn (ΩB : B) (blockCongruenceEquiv φ u M) =
      InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD.liftEquiv
        φ u hcong (leftPeirceColumn (ΩA : A) M) := by
  ext <;> simp [leftPeirceColumn, blockCongruenceEquiv,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem blockCongruenceEquiv_kreinAdj
    {ΩA : Aˣ} {ΩB : Bˣ}
    (hA : IsSelfAdjoint (ΩA : A)) (hB : IsSelfAdjoint (ΩB : B))
    (φ : A ≃⋆+* B) (u : Bˣ)
    (hcong : star (u : B) * (ΩB : B) * (u : B) = φ (ΩA : A))
    (M : Block2 A) :
    blockCongruenceEquiv φ u (blockKreinAdj ΩA M) =
      blockKreinAdj ΩB (blockCongruenceEquiv φ u M) := by
  have h_right : star (u : B) * (ΩB : B) =
      φ (ΩA : A) * ((u⁻¹ : Bˣ) : B) := by
    simpa [mul_assoc] using congrArg (fun z : B => z * ((u⁻¹ : Bˣ) : B)) hcong
  have h_left : ((ΩB⁻¹ : Bˣ) : B) * star ((u⁻¹ : Bˣ) : B) =
      (u : B) * φ ((ΩA⁻¹ : Aˣ) : A) := by
    have hs := congrArg (fun z : B => star z) h_right
    simp only [star_mul, hB.star_eq, star_star, ← map_star, hA.star_eq] at hs
    have hmul := congrArg (fun z : B => ((ΩB⁻¹ : Bˣ) : B) * z * φ ((ΩA⁻¹ : Aˣ) : A)) hs
    have hφinv : φ (ΩA : A) * φ ((ΩA⁻¹ : Aˣ) : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hclean : ((ΩB⁻¹ : Bˣ) : B) * (star ((u⁻¹ : Bˣ) : B) * φ (ΩA : A)) *
        φ ((ΩA⁻¹ : Aˣ) : A) = ((ΩB⁻¹ : Bˣ) : B) * star ((u⁻¹ : Bˣ) : B) := by
      calc
        ((ΩB⁻¹ : Bˣ) : B) * (star ((u⁻¹ : Bˣ) : B) * φ (ΩA : A)) * φ ((ΩA⁻¹ : Aˣ) : A)
            = ((ΩB⁻¹ : Bˣ) : B) * star ((u⁻¹ : Bˣ) : B) *
                (φ (ΩA : A) * φ ((ΩA⁻¹ : Aˣ) : A)) := by noncomm_ring
        _ = ((ΩB⁻¹ : Bˣ) : B) * star ((u⁻¹ : Bˣ) : B) := by rw [hφinv, mul_one]
    rw [hclean] at hmul
    simpa [mul_assoc] using hmul.symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp [blockCongruenceEquiv, blockKreinAdj,
      Matrix.mul_apply, Fin.sum_univ_two, map_star]
  · simp [blockCongruenceEquiv, blockKreinAdj,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.conjTranspose_apply, map_mul, map_star]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← h_right]
  · simp [blockCongruenceEquiv, blockKreinAdj,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.conjTranspose_apply, map_mul, map_star, star_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc ((u : B)), ← h_left]
    noncomm_ring
  · simp [blockCongruenceEquiv, blockKreinAdj,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.conjTranspose_apply, map_mul, map_star]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc ((u : B)), ← h_left]
    simp only [mul_assoc]
    rw [← h_right]

end BlockTransport

section OperatorAutomorphy

variable {A : Type*} [Ring A] [StarRing A]

/-- Disk, right-half-space, and symplectic forms on the binary block carrier. -/
def gradeEps : Block2 A := !![(1 : A), 0; 0, -1]
def sheetSwap : Block2 A := !![(0 : A), 1; 1, 0]
def bivectorK : Block2 A := !![(0 : A), 1; -1, 0]

/-- Automorphy denominator `j(G,z) = c z + d`. -/
def automorphyJ (G : Block2 A) (z : A) : A := G 1 0 * z + G 1 1

/-- Right-ordered operator Möbius map; its denominator is supplied as a unit. -/
def operatorMobius (G : Block2 A) (z : A) (u : Aˣ) : A :=
  (G 0 0 * z + G 0 1) * ((u⁻¹ : Aˣ) : A)

/-- Universal two-point Hermitian kernel associated with a block form `J`. -/
def hermKernel (J : Block2 A) (z₁ z₂ : A) : A :=
  star z₁ * J 0 0 * z₂ + star z₁ * J 0 1 + J 1 0 * z₂ + J 1 1

theorem hermKernel_gradeEps (z₁ z₂ : A) :
    hermKernel gradeEps z₁ z₂ = star z₁ * z₂ - 1 := by
  simp [hermKernel, gradeEps, sub_eq_add_neg]

theorem hermKernel_sheetSwap (z₁ z₂ : A) :
    hermKernel sheetSwap z₁ z₂ = star z₁ + z₂ := by
  simp [hermKernel, sheetSwap]

theorem hermKernel_bivectorK (z₁ z₂ : A) :
    hermKernel bivectorK z₁ z₂ = star z₁ - z₂ := by
  simp [hermKernel, bivectorK, sub_eq_add_neg]

/-- The automorphy denominator obeys the noncommutative chain law with the
right-quotient chart `operatorMobius`. -/
theorem automorphyJ_cocycle_and_mobius_comp
    (G₁ G₂ : Block2 A) (z : A) (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = automorphyJ G₂ z)
    (hu₁ : (u₁ : A) = automorphyJ G₁ (operatorMobius G₂ z u₂)) :
    ((u₁ * u₂ : Aˣ) : A) = automorphyJ (G₁ * G₂) z ∧
      operatorMobius (G₁ * G₂) z (u₁ * u₂) =
        operatorMobius G₁ (operatorMobius G₂ z u₂) u₁ := by
  have hnum : (G₁ * G₂) 0 0 * z + (G₁ * G₂) 0 1 =
      (G₁ 0 0 * operatorMobius G₂ z u₂ + G₁ 0 1) * (u₂ : A) := by
    simp only [operatorMobius, automorphyJ, Matrix.mul_apply, Fin.sum_univ_two] at *
    calc
      (G₁ 0 0 * G₂ 0 0 + G₁ 0 1 * G₂ 1 0) * z +
          (G₁ 0 0 * G₂ 0 1 + G₁ 0 1 * G₂ 1 1)
          = G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) +
              G₁ 0 1 * (G₂ 1 0 * z + G₂ 1 1) := by noncomm_ring
      _ = G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) *
            (((u₂⁻¹ : Aˣ) : A) * (u₂ : A)) + G₁ 0 1 * (u₂ : A) := by
              rw [← hu₂, Units.inv_mul, mul_one]
      _ = (G₁ 0 0 * ((G₂ 0 0 * z + G₂ 0 1) * ((u₂⁻¹ : Aˣ) : A)) +
            G₁ 0 1) * (u₂ : A) := by noncomm_ring
  have hden : ((u₁ * u₂ : Aˣ) : A) = automorphyJ (G₁ * G₂) z := by
    simp only [Units.val_mul, hu₁, operatorMobius, automorphyJ,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (G₁ 1 0 * ((G₂ 0 0 * z + G₂ 0 1) * ((u₂⁻¹ : Aˣ) : A)) + G₁ 1 1) *
          (u₂ : A)
          = G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) *
              (((u₂⁻¹ : Aˣ) : A) * (u₂ : A)) + G₁ 1 1 * (u₂ : A) := by noncomm_ring
      _ = G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) +
            G₁ 1 1 * (G₂ 1 0 * z + G₂ 1 1) := by
              rw [Units.inv_mul, mul_one, hu₂]; rfl
      _ = (G₁ 1 0 * G₂ 0 0 + G₁ 1 1 * G₂ 1 0) * z +
            (G₁ 1 0 * G₂ 0 1 + G₁ 1 1 * G₂ 1 1) := by noncomm_ring
  refine ⟨hden, ?_⟩
  simp only [operatorMobius, hnum, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.mul_inv_cancel_left]

/-- A block symmetry preserving `J` preserves its Hermitian kernel with the
two automorphy denominators on the exterior sides. -/
theorem hermKernel_mobius_automorphy {J G : Block2 A}
    (hG : Gᴴ * J * G = J) (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G z₁)
    (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) *
        hermKernel J (operatorMobius G z₁ u₁) (operatorMobius G z₂ u₂) *
        (u₂ : A) = hermKernel J z₁ z₂ := by
  have h00 := congr_fun (congr_fun hG 0) 0
  have h01 := congr_fun (congr_fun hG 0) 1
  have h10 := congr_fun (congr_fun hG 1) 0
  have h11 := congr_fun (congr_fun hG 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00 h01 h10 h11
  set n₁ : A := G 0 0 * z₁ + G 0 1
  set n₂ : A := G 0 0 * z₂ + G 0 1
  have hl : star (u₁ : A) * star (operatorMobius G z₁ u₁) = star n₁ := by
    simp only [operatorMobius, star_mul]
    calc
      star (u₁ : A) * (star ((u₁⁻¹ : Aˣ) : A) * star n₁)
          = (star (u₁ : A) * star ((u₁⁻¹ : Aˣ) : A)) * star n₁ := by rw [mul_assoc]
      _ = star (((u₁⁻¹ : Aˣ) : A) * (u₁ : A)) * star n₁ := by rw [← star_mul]
      _ = star n₁ := by simp
  have hr : operatorMobius G z₂ u₂ * (u₂ : A) = n₂ := by
    simp [operatorMobius, mul_assoc, n₂]
  calc
    star (u₁ : A) * hermKernel J
        (operatorMobius G z₁ u₁) (operatorMobius G z₂ u₂) * (u₂ : A)
        = (star (u₁ : A) * star (operatorMobius G z₁ u₁)) * J 0 0 *
              (operatorMobius G z₂ u₂ * (u₂ : A)) +
            (star (u₁ : A) * star (operatorMobius G z₁ u₁)) * J 0 1 *
              (u₂ : A) +
            star (u₁ : A) * J 1 0 *
              (operatorMobius G z₂ u₂ * (u₂ : A)) +
            star (u₁ : A) * J 1 1 * (u₂ : A) := by
              simp only [hermKernel]
              noncomm_ring
    _ = star n₁ * J 0 0 * n₂ + star n₁ * J 0 1 * (u₂ : A) +
          star (u₁ : A) * J 1 0 * n₂ + star (u₁ : A) * J 1 1 * (u₂ : A) :=
            by rw [hl, hr]
    _ = hermKernel (Gᴴ * J * G) z₁ z₂ := by
      simp only [hermKernel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        n₁, n₂, hu₁, hu₂, automorphyJ, star_add, star_mul]
      noncomm_ring
    _ = hermKernel J z₁ z₂ := by rw [hG]

end OperatorAutomorphy

/-- Inner modular automorphism implemented by a unit. -/
def modularConjugation (u : Aˣ) : A ≃+* A where
  toFun x := (u : A) * x * ((u⁻¹ : Aˣ) : A)
  invFun x := ((u⁻¹ : Aˣ) : A) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

/-- The algebraic relative modular unit `ΩB ΩA⁻¹`. -/
def relativeModularUnit (ΩB ΩA : Aˣ) : Aˣ := ΩB * ΩA⁻¹

theorem relativeModularUnit_chain (ΩC ΩB ΩA : Aˣ) :
    relativeModularUnit ΩC ΩB * relativeModularUnit ΩB ΩA =
      relativeModularUnit ΩC ΩA := by
  simp [relativeModularUnit, mul_assoc]

/-- Conjugation by the relative modular unit transports the `ΩA` inner
automorphism to the `ΩB` inner automorphism. -/
theorem relativeModularUnit_intertwines (ΩB ΩA : Aˣ) (x : A) :
    modularConjugation ΩB x =
      (relativeModularUnit ΩB ΩA : A) * modularConjugation ΩA x *
        (((relativeModularUnit ΩB ΩA)⁻¹ : Aˣ) : A) := by
  simp [modularConjugation, relativeModularUnit, mul_assoc]

theorem star_coe_inv_of_selfAdjoint_unit {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) :
    star ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) := by
  have hsu : star u = u := by
    apply Units.ext
    simp [hu.star_eq]
  have hsi : star (u⁻¹ : Aˣ) = u⁻¹ := by rw [star_inv, hsu]
  calc
    star ((u⁻¹ : Aˣ) : A) = ((star (u⁻¹ : Aˣ) : Aˣ) : A) := by simp
    _ = ((u⁻¹ : Aˣ) : A) := by rw [hsi]

/-- The star of the relative modular unit is the inverse `ΩA`-modular
transport of that unit. -/
theorem relativeModularUnit_star {ΩB ΩA : Aˣ}
    (hB : IsSelfAdjoint (ΩB : A)) (hA : IsSelfAdjoint (ΩA : A)) :
    star (relativeModularUnit ΩB ΩA : A) =
      (modularConjugation ΩA).symm (relativeModularUnit ΩB ΩA : A) := by
  rw [eq_comm, RingEquiv.symm_apply_eq]
  simp [relativeModularUnit, modularConjugation, star_mul,
    hB.star_eq, star_coe_inv_of_selfAdjoint_unit hA, mul_assoc]

/-- Self-adjointness of the relative modular unit is equivalent to
commutation of the two weights. -/
theorem relativeModularUnit_selfAdjoint_iff {ΩB ΩA : Aˣ}
    (hB : IsSelfAdjoint (ΩB : A)) (hA : IsSelfAdjoint (ΩA : A)) :
    IsSelfAdjoint (relativeModularUnit ΩB ΩA : A) ↔
      (ΩA : A) * (ΩB : A) = (ΩB : A) * (ΩA : A) := by
  have hAinv := star_coe_inv_of_selfAdjoint_unit hA
  constructor
  · intro h
    have hs : ((ΩA⁻¹ : Aˣ) : A) * (ΩB : A) = (ΩB : A) * ((ΩA⁻¹ : Aˣ) : A) := by
      simpa [relativeModularUnit, star_mul, hB.star_eq, hAinv] using h.star_eq
    have hm := congrArg (fun z : A => (ΩA : A) * z * (ΩA : A)) hs
    have hm' : (ΩB : A) * (ΩA : A) = (ΩA : A) * (ΩB : A) := by
      simpa [mul_assoc, Units.mul_inv_cancel_left] using hm
    exact hm'.symm
  · intro h
    change star (relativeModularUnit ΩB ΩA : A) = _
    simp only [relativeModularUnit, Units.val_mul, star_mul, hB.star_eq, hAinv]
    calc
      ((ΩA⁻¹ : Aˣ) : A) * (ΩB : A)
          = ((ΩA⁻¹ : Aˣ) : A) * ((ΩB : A) * ((ΩA : A) * ((ΩA⁻¹ : Aˣ) : A))) := by simp
      _ = ((ΩA⁻¹ : Aˣ) : A) * (((ΩA : A) * (ΩB : A)) * ((ΩA⁻¹ : Aˣ) : A)) := by
            rw [← mul_assoc (ΩB : A), ← h, mul_assoc]
      _ = (ΩB : A) * ((ΩA⁻¹ : Aˣ) : A) := by
            simp only [← mul_assoc, Units.inv_mul, one_mul]

/-- Right-ordered Cayley exponential with its denominator explicitly supplied
as a unit. -/
def cayleyExp (x : A) (u : Aˣ) : A := (1 - x) * ((u⁻¹ : Aˣ) : A)

theorem cayleyExp_commute_form (x : A) (u : Aˣ)
    (hu : (u : A) = 1 + x) :
    cayleyExp x u = ((u⁻¹ : Aˣ) : A) * (1 - x) := by
  have hcomm : (u : A) * (1 - x) = (1 - x) * (u : A) := by
    rw [hu]
    noncomm_ring
  have h := congrArg (fun z : A => ((u⁻¹ : Aˣ) : A) * z * ((u⁻¹ : Aˣ) : A)) hcomm
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] at h
  calc
    cayleyExp x u = (1 - x) * ((u⁻¹ : Aˣ) : A) := rfl
    _ = ((u⁻¹ : Aˣ) : A) * (1 - x) := h

/-- Exact denominator identity: the Cayley image has `1+w = 2*u⁻¹`. -/
theorem one_add_cayleyExp (x : A) (u : Aˣ)
    (hu : (u : A) = 1 + x) :
    1 + cayleyExp x u = (2 : A) * ((u⁻¹ : Aˣ) : A) := by
  calc
    1 + cayleyExp x u = (u : A) * ((u⁻¹ : Aˣ) : A) + (1 - x) * ((u⁻¹ : Aˣ) : A) := by
      simp [cayleyExp]
    _ = ((1 + x) + (1 - x)) * ((u⁻¹ : Aˣ) : A) := by rw [hu, ← add_mul]
    _ = (2 : A) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring

/-- Algebraic Cayley exponential of a Krein-skew element preserves the
possibly degenerate self-adjoint form `Ω`; only `1+η` is required invertible. -/
theorem cayleyExp_krein_isometry {Ω η : A}
    (hη : star η * Ω + Ω * η = 0) (u : Aˣ)
    (hu : (u : A) = 1 + η) :
    star (cayleyExp η u) * Ω * cayleyExp η u = Ω := by
  have hη' : star η * Ω = -(Ω * η) := eq_neg_of_add_eq_zero_left hη
  have hplus : star (u : A) * Ω = Ω * (1 - η) := by
    rw [hu, star_add, star_one, add_mul, one_mul, hη']
    noncomm_ring
  have hminus : star (1 - η) * Ω = Ω * (u : A) := by
    rw [star_sub, star_one, sub_mul, one_mul, hη', hu]
    noncomm_ring
  conv_lhs =>
    lhs; lhs; rw [cayleyExp]
  conv_lhs =>
    rhs; rw [cayleyExp_commute_form η u hu]
  simp only [star_mul, mul_assoc]
  calc
    star ((u⁻¹ : Aˣ) : A) * (star (1 - η) * (Ω * (((u⁻¹ : Aˣ) : A) * (1 - η))))
        = star ((u⁻¹ : Aˣ) : A) * ((star (1 - η) * Ω) * (((u⁻¹ : Aˣ) : A) * (1 - η))) := by
            simp only [mul_assoc]
    _ = star ((u⁻¹ : Aˣ) : A) * ((Ω * (u : A)) * (((u⁻¹ : Aˣ) : A) * (1 - η))) := by rw [hminus]
    _ = star ((u⁻¹ : Aˣ) : A) * (Ω * (1 - η)) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
    _ = star ((u⁻¹ : Aˣ) : A) * (star (u : A) * Ω) := by rw [← hplus]
    _ = (star ((u⁻¹ : Aˣ) : A) * star (u : A)) * Ω := by rw [← mul_assoc]
    _ = Ω := by rw [← star_mul]; simp

section KreinUnitCayley

def unitStar (u : Aˣ) : Aˣ where
  val := star (u : A)
  inv := star ((u⁻¹ : Aˣ) : A)
  val_inv := by rw [← star_mul]; simp
  inv_val := by rw [← star_mul]; simp

def IsUnitaryUnit (g : Aˣ) : Prop := star (g : A) * (g : A) = 1

def IsKreinUnit (Ω : A) (h : Aˣ) : Prop :=
  star (h : A) * Ω * (h : A) = Ω

def IsSkewAdjoint (ξ : A) : Prop := star ξ = -ξ

def IsKreinSkew (Ω η : A) : Prop := star η * Ω + Ω * η = 0

private theorem star_coe_eq_inv_of_unitary {g : Aˣ}
    (hg : IsUnitaryUnit g) : star (g : A) = ((g⁻¹ : Aˣ) : A) := by
  simpa [mul_assoc] using congrArg (fun z : A => z * ((g⁻¹ : Aˣ) : A)) hg

/-- Finite chiral action on `OpCD A Ω`; the first unit acts unitarily on the
base coordinate and the second preserves the weighted lateral form. -/
def chiralCDAct {Ω : A} (g h : Aˣ) (hg : IsUnitaryUnit g)
    (hh : IsKreinUnit Ω h) :
    InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD A Ω ≃⋆+*
      InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD A Ω := by
  have hst : star (g : A) = ((g⁻¹ : Aˣ) : A) := star_coe_eq_inv_of_unitary hg
  have hsti : star ((g⁻¹ : Aˣ) : A) = (g : A) := by rw [← hst, star_star]
  refine
    { toFun := fun x => ⟨(g : A) * x.p * ((g⁻¹ : Aˣ) : A),
        (h : A) * x.q * ((g⁻¹ : Aˣ) : A)⟩
      invFun := fun x => ⟨((g⁻¹ : Aˣ) : A) * x.p * (g : A),
        ((h⁻¹ : Aˣ) : A) * x.q * (g : A)⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_
      map_star' := ?_ }
  · intro x
    ext <;> simp [mul_assoc]
  · intro x
    ext <;> simp [mul_assoc]
  · intro x y
    ext
    · simp only [InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD.mul_p, star_mul, hsti]
      calc
        (g : A) * (x.p * y.p + star y.q * Ω * x.q) * ((g⁻¹ : Aˣ) : A)
            = (g : A) * x.p * ((g⁻¹ : Aˣ) : A) *
                ((g : A) * y.p * ((g⁻¹ : Aˣ) : A)) +
              (g : A) * star y.q * (star (h : A) * Ω * (h : A)) *
                x.q * ((g⁻¹ : Aˣ) : A) := by
              rw [hh]
              simp only [mul_add, add_mul, mul_assoc, Units.inv_mul_cancel_left]
        _ = (g : A) * x.p * ((g⁻¹ : Aˣ) : A) *
              ((g : A) * y.p * ((g⁻¹ : Aˣ) : A)) +
            (g : A) * (star y.q * star (h : A)) * Ω *
              ((h : A) * x.q * ((g⁻¹ : Aˣ) : A)) := by noncomm_ring
    · simp only [InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD.mul_q, star_mul, hst, hsti]
      calc
        (h : A) * (y.q * x.p + x.q * star y.p) * ((g⁻¹ : Aˣ) : A)
            = (h : A) * y.q * (((g⁻¹ : Aˣ) : A) * (g : A)) * x.p *
                ((g⁻¹ : Aˣ) : A) +
              (h : A) * x.q * (((g⁻¹ : Aˣ) : A) * (g : A)) *
                star y.p * ((g⁻¹ : Aˣ) : A) := by
              simp only [Units.inv_mul, mul_one, mul_add, add_mul, mul_assoc]
        _ = (h : A) * y.q * ((g⁻¹ : Aˣ) : A) *
              ((g : A) * x.p * ((g⁻¹ : Aˣ) : A)) +
            (h : A) * x.q * ((g⁻¹ : Aˣ) : A) *
              ((g : A) * (star y.p * ((g⁻¹ : Aˣ) : A))) := by noncomm_ring
  · intro x y
    ext <;> simp [mul_add, add_mul]
  · intro x
    ext
    · simp [star_mul, hst, hsti, mul_assoc]
    · simp [star_mul, hst, hsti, mul_assoc]

/-- Krein-unitary obtained from a Krein-skew element when `1+η` is a unit
and the metric `Ω` is a self-adjoint unit. -/
def cayleyKreinUnit {Ω : Aˣ} {η : A} (hη : IsKreinSkew (Ω : A) η)
    (u : Aˣ) (hu : (u : A) = 1 + η) : Aˣ :=
  Ω⁻¹ * unitStar u * Ω * u⁻¹

theorem cayleyKreinUnit_val {Ω : Aˣ} {η : A}
    (hη : IsKreinSkew (Ω : A) η) (u : Aˣ)
    (hu : (u : A) = 1 + η) :
    (cayleyKreinUnit hη u hu : A) = cayleyExp η u := by
  have hη' : star η * (Ω : A) = -((Ω : A) * η) :=
    eq_neg_of_add_eq_zero_left hη
  have hplus : star (u : A) * (Ω : A) = (Ω : A) * (1 - η) := by
    rw [hu, star_add, star_one, add_mul, one_mul, hη']
    noncomm_ring
  have h1minus : ((Ω⁻¹ : Aˣ) : A) * star (u : A) * (Ω : A) = 1 - η := by
    calc
      ((Ω⁻¹ : Aˣ) : A) * star (u : A) * (Ω : A) =
          ((Ω⁻¹ : Aˣ) : A) * (star (u : A) * (Ω : A)) := by rw [mul_assoc]
      _ = ((Ω⁻¹ : Aˣ) : A) * ((Ω : A) * (1 - η)) := by rw [hplus]
      _ = 1 - η := by simp [← mul_assoc]
  simp only [cayleyKreinUnit, unitStar, cayleyExp, Units.val_mul, ← mul_assoc]
  rw [h1minus]

theorem cayleyKreinUnit_isKreinUnit {Ω : Aˣ} {η : A}
    (hη : IsKreinSkew (Ω : A) η) (u : Aˣ)
    (hu : (u : A) = 1 + η) :
    IsKreinUnit (Ω : A) (cayleyKreinUnit hη u hu) := by
  change star (cayleyKreinUnit hη u hu : A) * (Ω : A) *
      (cayleyKreinUnit hη u hu : A) = (Ω : A)
  rw [cayleyKreinUnit_val hη u hu]
  exact cayleyExp_krein_isometry hη u hu

def cayleyUnitaryUnit {ξ : A} (hξ : IsSkewAdjoint ξ)
    (u : Aˣ) (hu : (u : A) = 1 + ξ) : Aˣ :=
  cayleyKreinUnit (Ω := (1 : Aˣ)) (η := ξ) (by
    rw [IsSkewAdjoint] at hξ
    unfold IsKreinSkew
    simp [hξ]) u hu

theorem cayleyUnitaryUnit_isUnitary {ξ : A} (hξ : IsSkewAdjoint ξ)
    (u : Aˣ) (hu : (u : A) = 1 + ξ) :
    IsUnitaryUnit (cayleyUnitaryUnit hξ u hu) := by
  change star (cayleyUnitaryUnit hξ u hu : A) *
      (cayleyUnitaryUnit hξ u hu : A) = 1
  have hk := cayleyKreinUnit_isKreinUnit
    (Ω := (1 : Aˣ)) (η := ξ) (by
      rw [IsSkewAdjoint] at hξ
      unfold IsKreinSkew
      simp [hξ]) u hu
  simpa [IsUnitaryUnit, IsKreinUnit, cayleyUnitaryUnit] using hk

def cayleyChiralCDAct {Ω : Aˣ} [Fact (IsSelfAdjoint (Ω : A))]
    {ξ η : A} (hξ : IsSkewAdjoint ξ)
    (hη : IsKreinSkew (Ω : A) η) (uξ uη : Aˣ)
    (huξ : (uξ : A) = 1 + ξ) (huη : (uη : A) = 1 + η) :
    InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD A (Ω : A) ≃⋆+*
      InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD A (Ω : A) := by
  exact chiralCDAct (Ω := (Ω : A))
    (cayleyUnitaryUnit hξ uξ huξ) (cayleyKreinUnit hη uη huη)
    (cayleyUnitaryUnit_isUnitary hξ uξ huξ)
    (cayleyKreinUnit_isKreinUnit hη uη huη)

end KreinUnitCayley

end InfoGeometry.Canonical.TomitaKreinCayleyR3
