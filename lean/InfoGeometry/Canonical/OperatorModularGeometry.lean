/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Noncommutative projective automorphy and Hermitian kernels

This owner formalizes algebraic consequences of the binary projective cut over
an associative `*`-ring: the denominator automorphy cocycle, a two-point kernel
identity for form-preserving matrices, its three elementary `2 × 2` forms, and
the corresponding Cayley matrix identity.  Domains defined by positivity and
analytic modular-form interpretations are outside this algebraic result.
-/

namespace InfoGeometry.Canonical.OperatorModularGeometry

open Matrix
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle

variable {A : Type*} [Ring A]

/-- The 2 by 2 matrix ring over a nontrivial coefficient ring is genuinely noncommutative:
the two elementary off-diagonal matrix units multiply to distinct diagonal matrix units. -/
theorem block2_noncommutative [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  let e₀₁ : Matrix (Fin 2) (Fin 2) A := !![0, 1; 0, 0]
  let e₁₀ : Matrix (Fin 2) (Fin 2) A := !![0, 0; 1, 0]
  refine ⟨e₀₁, e₁₀, ?_⟩
  intro h
  have h₀₀ := congr_fun (congr_fun h 0) 0
  simp [e₀₁, e₁₀, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀

/-- Projective denominator, or automorphy factor, of a block matrix at `z`. -/
def automorphyJ (G : Matrix (Fin 2) (Fin 2) A) (z : A) : A := G 1 0 * z + G 1 1

/-- Right-quotient Möbius expression with the denominator's unit supplied explicitly. -/
def ringMobius (G : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ) : A :=
  (G 0 0 * z + G 0 1) * ((u⁻¹ : Aˣ) : A)

/-- Exact automorphy cocycle and composition law, with both denominators supplied as units. -/
theorem automorphyJ_cocycle_and_mobius_comp (G₁ G₂ : Matrix (Fin 2) (Fin 2) A) (z : A)
    (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = automorphyJ G₂ z)
    (hu₁ : (u₁ : A) = automorphyJ G₁ (ringMobius G₂ z u₂)) :
    ((u₁ * u₂ : Aˣ) : A) = automorphyJ (G₁ * G₂) z ∧
      ringMobius (G₁ * G₂) z (u₁ * u₂) =
        ringMobius G₁ (ringMobius G₂ z u₂) u₁ := by
  have hnum : (G₁ * G₂) 0 0 * z + (G₁ * G₂) 0 1 =
      (G₁ 0 0 * ringMobius G₂ z u₂ + G₁ 0 1) * (u₂ : A) := by
    simp only [ringMobius, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (G₁ 0 0 * G₂ 0 0 + G₁ 0 1 * G₂ 1 0) * z +
          (G₁ 0 0 * G₂ 0 1 + G₁ 0 1 * G₂ 1 1) =
        G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) +
          G₁ 0 1 * (G₂ 1 0 * z + G₂ 1 1) := by noncomm_ring
      _ = G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) *
          (((u₂⁻¹ : Aˣ) : A) * (u₂ : A)) + G₁ 0 1 * (u₂ : A) := by
            rw [Units.inv_mul, mul_one]; simp [hu₂, automorphyJ]
      _ = (G₁ 0 0 * ((G₂ 0 0 * z + G₂ 0 1) * ((u₂⁻¹ : Aˣ) : A)) +
          G₁ 0 1) * (u₂ : A) := by noncomm_ring
  have hden : ((u₁ * u₂ : Aˣ) : A) = automorphyJ (G₁ * G₂) z := by
    simp only [Units.val_mul, hu₁, ringMobius, automorphyJ,
      Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (G₁ 1 0 * ((G₂ 0 0 * z + G₂ 0 1) * ((u₂⁻¹ : Aˣ) : A)) + G₁ 1 1) *
          (u₂ : A) =
        G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) *
          (((u₂⁻¹ : Aˣ) : A) * (u₂ : A)) + G₁ 1 1 * (u₂ : A) := by noncomm_ring
      _ = G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) +
          G₁ 1 1 * (G₂ 1 0 * z + G₂ 1 1) := by
            rw [Units.inv_mul, mul_one, hu₂]; rfl
      _ = (G₁ 1 0 * G₂ 0 0 + G₁ 1 1 * G₂ 1 0) * z +
          (G₁ 1 0 * G₂ 0 1 + G₁ 1 1 * G₂ 1 1) := by noncomm_ring
  refine ⟨hden, ?_⟩
  rw [ringMobius, ringMobius, hnum, _root_.mul_inv_rev, Units.val_mul, mul_assoc,
    ← mul_assoc (u₂ : A), Units.mul_inv, one_mul]

/-- Universal two-point form kernel `[z₁*,1] J [z₂,1]ᵀ`. -/
def hermKernel [StarRing A] (J : Matrix (Fin 2) (Fin 2) A) (z₁ z₂ : A) : A :=
  star z₁ * J 0 0 * z₂ + star z₁ * J 0 1 + J 1 0 * z₂ + J 1 1

/-- A Hermitian form gives a self-adjoint diagonal kernel value. -/
theorem hermKernel_diag_selfAdjoint [StarRing A] {J : Matrix (Fin 2) (Fin 2) A}
    (hJ : Jᴴ = J) (z : A) : IsSelfAdjoint (hermKernel J z z) := by
  have h00 : star (J 0 0) = J 0 0 := by
    simpa using congr_fun (congr_fun hJ 0) 0
  have h01 : star (J 1 0) = J 0 1 := by
    simpa using congr_fun (congr_fun hJ 0) 1
  have h10 : star (J 0 1) = J 1 0 := by
    simpa using congr_fun (congr_fun hJ 1) 0
  have h11 : star (J 1 1) = J 1 1 := by
    simpa using congr_fun (congr_fun hJ 1) 1
  show star (hermKernel J z z) = hermKernel J z z
  simp only [hermKernel, star_add, star_mul, star_star, h00, h01, h10, h11]
  noncomm_ring

/-- Matrix-form invariance yields the exact noncommutative automorphy law for the kernel. -/
theorem hermKernel_mobius_automorphy [StarRing A]
    {J G : Matrix (Fin 2) (Fin 2) A} (hG : Gᴴ * J * G = J)
    (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G z₁)
    (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) * hermKernel J (ringMobius G z₁ u₁) (ringMobius G z₂ u₂) *
        (u₂ : A) = hermKernel J z₁ z₂ := by
  have h00 := congr_fun (congr_fun hG 0) 0
  have h01 := congr_fun (congr_fun hG 0) 1
  have h10 := congr_fun (congr_fun hG 1) 0
  have h11 := congr_fun (congr_fun hG 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at h00 h01 h10 h11
  set n₁ : A := G 0 0 * z₁ + G 0 1
  set n₂ : A := G 0 0 * z₂ + G 0 1
  have hl : star (u₁ : A) * star (ringMobius G z₁ u₁) = star n₁ := by
    simp only [ringMobius, star_mul]
    calc
      star (u₁ : A) * (star ((u₁⁻¹ : Aˣ) : A) * star n₁) =
          (star (u₁ : A) * star ((u₁⁻¹ : Aˣ) : A)) * star n₁ := by rw [mul_assoc]
      _ = star (((u₁⁻¹ : Aˣ) : A) * (u₁ : A)) * star n₁ := by rw [← star_mul]
      _ = star n₁ := by rw [Units.inv_mul, star_one, one_mul]
  have hr : ringMobius G z₂ u₂ * (u₂ : A) = n₂ := by
    rw [ringMobius, mul_assoc, Units.inv_mul, mul_one]
  calc
    star (u₁ : A) * hermKernel J (ringMobius G z₁ u₁)
        (ringMobius G z₂ u₂) * (u₂ : A) =
      (star (u₁ : A) * star (ringMobius G z₁ u₁)) * J 0 0 *
          (ringMobius G z₂ u₂ * (u₂ : A)) +
        (star (u₁ : A) * star (ringMobius G z₁ u₁)) * J 0 1 * (u₂ : A) +
        star (u₁ : A) * J 1 0 * (ringMobius G z₂ u₂ * (u₂ : A)) +
        star (u₁ : A) * J 1 1 * (u₂ : A) := by
          simp only [hermKernel]
          noncomm_ring
    _ = star n₁ * J 0 0 * n₂ + star n₁ * J 0 1 * (u₂ : A) +
        star (u₁ : A) * J 1 0 * n₂ + star (u₁ : A) * J 1 1 * (u₂ : A) := by
          rw [hl, hr]
    _ = star z₁ * ((star (G 0 0) * J 0 0 + star (G 1 0) * J 1 0) *
            G 0 0 + (star (G 0 0) * J 0 1 + star (G 1 0) * J 1 1) * G 1 0) * z₂ +
        star z₁ * ((star (G 0 0) * J 0 0 + star (G 1 0) * J 1 0) *
            G 0 1 + (star (G 0 0) * J 0 1 + star (G 1 0) * J 1 1) * G 1 1) +
        ((star (G 0 1) * J 0 0 + star (G 1 1) * J 1 0) *
            G 0 0 + (star (G 0 1) * J 0 1 + star (G 1 1) * J 1 1) * G 1 0) * z₂ +
        ((star (G 0 1) * J 0 0 + star (G 1 1) * J 1 0) *
            G 0 1 + (star (G 0 1) * J 0 1 + star (G 1 1) * J 1 1) * G 1 1) := by
          simp only [n₁, n₂, hu₁, hu₂, automorphyJ, star_add, star_mul]
          noncomm_ring
    _ = hermKernel J z₁ z₂ := by rw [h00, h01, h10, h11]; rfl

/-- Disk form `diag(1,-1)`. -/
def gradeEps : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, -1]

/-- Split form `[[0,1],[1,0]]`. -/
def sheetSwap : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; 1, 0]

/-- Alternating form `[[0,1],[-1,0]]`. -/
def bivectorK : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; -1, 0]

@[simp] theorem hermKernel_gradeEps [StarRing A] (z₁ z₂ : A) :
    hermKernel (gradeEps : Matrix (Fin 2) (Fin 2) A) z₁ z₂ = star z₁ * z₂ - 1 := by
  simp [hermKernel, gradeEps, sub_eq_add_neg]

@[simp] theorem hermKernel_sheetSwap [StarRing A] (z₁ z₂ : A) :
    hermKernel (sheetSwap : Matrix (Fin 2) (Fin 2) A) z₁ z₂ = star z₁ + z₂ := by
  simp [hermKernel, sheetSwap]

@[simp] theorem hermKernel_bivectorK [StarRing A] (z₁ z₂ : A) :
    hermKernel (bivectorK : Matrix (Fin 2) (Fin 2) A) z₁ z₂ = star z₁ - z₂ := by
  simp [hermKernel, bivectorK, sub_eq_add_neg]

theorem diskKernel_mobius_automorphy [StarRing A] {G : Matrix (Fin 2) (Fin 2) A}
    (hG : Gᴴ * gradeEps * G = gradeEps) (z₁ z₂ : A)
    (u₁ u₂ : Aˣ) (hu₁ : (u₁ : A) = automorphyJ G z₁)
    (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) *
        (star (ringMobius G z₁ u₁) * ringMobius G z₂ u₂ - 1) * (u₂ : A) =
      star z₁ * z₂ - 1 := by
  simpa only [hermKernel_gradeEps] using
    hermKernel_mobius_automorphy hG z₁ z₂ u₁ u₂ hu₁ hu₂

theorem halfSpaceKernel_mobius_automorphy [StarRing A] {G : Matrix (Fin 2) (Fin 2) A}
    (hG : Gᴴ * sheetSwap * G = sheetSwap) (z₁ z₂ : A)
    (u₁ u₂ : Aˣ) (hu₁ : (u₁ : A) = automorphyJ G z₁)
    (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) *
        (star (ringMobius G z₁ u₁) + ringMobius G z₂ u₂) * (u₂ : A) =
      star z₁ + z₂ := by
  simpa only [hermKernel_sheetSwap] using
    hermKernel_mobius_automorphy hG z₁ z₂ u₁ u₂ hu₁ hu₂

theorem symplecticKernel_mobius_automorphy [StarRing A] {G : Matrix (Fin 2) (Fin 2) A}
    (hG : Gᴴ * bivectorK * G = bivectorK) (z₁ z₂ : A)
    (u₁ u₂ : Aˣ) (hu₁ : (u₁ : A) = automorphyJ G z₁)
    (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) *
        (star (ringMobius G z₁ u₁) - ringMobius G z₂ u₂) * (u₂ : A) =
      star z₁ - z₂ := by
  simpa only [hermKernel_bivectorK] using
    hermKernel_mobius_automorphy hG z₁ z₂ u₁ u₂ hu₁ hu₂

/-- The disk form is carried to minus twice the split form by the standard Cayley matrix. -/
theorem cayleyMatrix_conj_gradeEps [StarRing A] :
    ((!![(1 : A), -1; 1, 1] : Matrix (Fin 2) (Fin 2) A)ᴴ) * gradeEps *
        (!![(1 : A), -1; 1, 1] : Matrix (Fin 2) (Fin 2) A) = !![(0 : A), -2; -2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradeEps, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

section CayleyKernel

variable [StarRing A]

/-- The Cayley squash transports the disk kernel to twice the split kernel.
The denominators are explicit units, so this is an algebraic identity and
does not assert that `z + 1` is automatically invertible. -/
theorem diskKernel_cayleySquash (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = z₁ + 1) (hu₂ : (u₂ : A) = z₂ + 1) :
    star (u₁ : A) *
        (1 - star ((z₁ - 1) * ((u₁⁻¹ : Aˣ) : A)) * ((z₂ - 1) * ((u₂⁻¹ : Aˣ) : A))) *
        (u₂ : A) = (2 : A) * (star z₁ + z₂) := by
  have hl : star (u₁ : A) * star ((z₁ - 1) * ((u₁⁻¹ : Aˣ) : A)) =
      star (z₁ - 1) := by
    rw [star_mul]
    calc
      star (u₁ : A) * (star ((u₁⁻¹ : Aˣ) : A) * star (z₁ - 1)) =
          (star (u₁ : A) * star ((u₁⁻¹ : Aˣ) : A)) * star (z₁ - 1) := by rw [mul_assoc]
      _ = star (((u₁⁻¹ : Aˣ) : A) * (u₁ : A)) * star (z₁ - 1) := by rw [← star_mul]
      _ = star (z₁ - 1) := by simp
  have hr : ((z₂ - 1) * ((u₂⁻¹ : Aˣ) : A)) * (u₂ : A) = z₂ - 1 := by
    simp [mul_assoc]
  calc
    star (u₁ : A) *
        (1 - star ((z₁ - 1) * ((u₁⁻¹ : Aˣ) : A)) * ((z₂ - 1) * ((u₂⁻¹ : Aˣ) : A))) *
        (u₂ : A) =
        star (u₁ : A) * (u₂ : A) -
          (star (u₁ : A) * star ((z₁ - 1) * ((u₁⁻¹ : Aˣ) : A))) *
            (((z₂ - 1) * ((u₂⁻¹ : Aˣ) : A)) * (u₂ : A)) := by noncomm_ring
    _ = star (z₁ + 1) * (z₂ + 1) - star (z₁ - 1) * (z₂ - 1) := by
      rw [hl, hr, hu₁, hu₂]
    _ = (2 : A) * (star z₁ + z₂) := by
      rw [star_add, star_sub, star_one]
      noncomm_ring

end CayleyKernel

/-- Each form-preserving Möbius transformation transports the associated `OpCD` fibers
by the exact congruence lift from the operator-Cayley--Dickson owner. -/
def mobiusOpCDLift [StarRing A] {J G : Matrix (Fin 2) (Fin 2) A}
    (hJ : Jᴴ = J) (hG : Gᴴ * J * G = J)
    (z : A) (u : Aˣ) (hu : (u : A) = automorphyJ G z) :
    letI : Fact (IsSelfAdjoint (hermKernel J z z)) :=
      ⟨hermKernel_diag_selfAdjoint hJ z⟩
    letI : Fact (IsSelfAdjoint
      (hermKernel J (ringMobius G z u) (ringMobius G z u))) :=
      ⟨hermKernel_diag_selfAdjoint hJ (ringMobius G z u)⟩
    OpCD A (hermKernel J z z) ≃⋆+*
      OpCD A (hermKernel J (ringMobius G z u) (ringMobius G z u)) := by
  letI : Fact (IsSelfAdjoint (hermKernel J z z)) :=
    ⟨hermKernel_diag_selfAdjoint hJ z⟩
  letI : Fact (IsSelfAdjoint
    (hermKernel J (ringMobius G z u) (ringMobius G z u))) :=
    ⟨hermKernel_diag_selfAdjoint hJ (ringMobius G z u)⟩
  apply OpCD.liftEquiv (StarRingEquiv.refl : A ≃⋆+* A) u
  exact hermKernel_mobius_automorphy hG z z u u hu hu

/-- Fiberwise composition follows the automorphy cocycle order: the base
coordinate is unchanged and the lateral coordinate is multiplied on the
left by `j(G₁, G₂ · z) * j(G₂, z)`. -/
theorem mobiusOpCDLift_comp_apply [StarRing A]
    {J G₁ G₂ : Matrix (Fin 2) (Fin 2) A} (hJ : Jᴴ = J)
    (hG₁ : G₁ᴴ * J * G₁ = J) (hG₂ : G₂ᴴ * J * G₂ = J)
    (z : A) (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = automorphyJ G₂ z)
    (hu₁ : (u₁ : A) = automorphyJ G₁ (ringMobius G₂ z u₂))
    (x : OpCD A (hermKernel J z z)) :
    (mobiusOpCDLift hJ hG₁ (ringMobius G₂ z u₂) u₁ hu₁
      (mobiusOpCDLift hJ hG₂ z u₂ hu₂ x)).p = x.p ∧
    (mobiusOpCDLift hJ hG₁ (ringMobius G₂ z u₂) u₁ hu₁
      (mobiusOpCDLift hJ hG₂ z u₂ hu₂ x)).q =
        ((u₁ * u₂ : Aˣ) : A) * x.q := by
  refine ⟨rfl, ?_⟩
  rw [Units.val_mul]
  exact (mul_assoc (u₁ : A) (u₂ : A) x.q).symm

/-- The weight-two noncommutative power defect is exactly the displayed commutator. -/
theorem noncomm_weight2_power_defect (j₁ j₂ : A) :
    (j₁ * j₂) * (j₁ * j₂) - (j₁ * j₁) * (j₂ * j₂) =
      j₁ * (j₂ * j₁ - j₁ * j₂) * j₂ := by
  noncomm_ring

end InfoGeometry.Canonical.OperatorModularGeometry
