/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Operator Siegel Modular Forms Foundation

Algebraic foundation of Noncommutative Operator Siegel Modular Theory over an arbitrary
unital noncommutative `*`-ring `B` (`[Ring B] [StarRing B]`, with zero commutativity and
zero transpose symmetry assumptions):
1. Two-sided operator symplectic group `SymplecticBlock2 B` (`U(-iΩ; B)`): closed under
   composition (`comp`), identity (`one`), and two-sided inverse (`inv`), containing the
   Cauer generators `reactanceShift` (`W ↦ W + B₀`) and `gyratorInv` (`W ↦ -W⁻¹`).
2. Universal left-right Möbius fraction cross-identity (`moebius_cross_eq`) and universal
   cotangent bracket identity (`cotangent_bracket_eq_one`).
3. Chiral pair of strictly holomorphic automorphy factors `autJ M W = C * W + D` (left
   1-cocycle) and `autJTilde M W = W * star C + star D` (contravariant right 1-cocycle).
4. Holomorphic weight-2 slash action `slashWeight2 M W F = autJ M W * F * autJTilde M W`
   obeying exact group associativity (`slashWeight2_comp`), leaving trace-paired
   1-forms invariant (`trace_differential_invariant`), alongside the exact commutator
   defect of the wrong-handed sandwich (`slashWeight2Wrong_defect`).
-/

namespace InfoGeometry.ModularForms.OperatorSiegel

section NoncommSiegelRing

variable {B : Type*} [Ring B] [StarRing B]

/--
Two-sided operator symplectic block `M = [[A, B₀], [C, D]] ∈ U(-iΩ; B)` over any
noncommutative `StarRing B` (zero commutativity and zero transpose symmetry assumed).
-/
@[ext]
structure SymplecticBlock2 (B : Type*) [Ring B] [StarRing B] where
  A  : B
  B₀ : B
  C  : B
  D  : B
  hAC : star A * C = star C * A
  hBD : star B₀ * D = star D * B₀
  hAD : star A * D - star C * B₀ = 1
  hAB : A * star B₀ = B₀ * star A
  hCD : C * star D = D * star C
  hDA : A * star D - B₀ * star C = 1

namespace SymplecticBlock2

lemma hDA_star (M : SymplecticBlock2 B) : star M.D * M.A - star M.B₀ * M.C = 1 := by
  have h := congrArg star M.hAD
  simpa [star_sub, star_mul, star_star, star_one] using h

lemma hAD_star (M : SymplecticBlock2 B) : M.D * star M.A - M.C * star M.B₀ = 1 := by
  have h := congrArg star M.hDA
  simpa [star_sub, star_mul, star_star, star_one] using h

/-- Identity element `I₂` in `U(-iΩ; B)`. -/
def one : SymplecticBlock2 B where
  A := 1; B₀ := 0; C := 0; D := 1
  hAC := by simp
  hBD := by simp
  hAD := by simp
  hAB := by simp
  hCD := by simp
  hDA := by simp

/-- Symplectic inverse `M⁻¹ = Ω⁻¹ M⋆ Ω` in `U(-iΩ; B)`. -/
def inv (M : SymplecticBlock2 B) : SymplecticBlock2 B where
  A  := star M.D
  B₀ := -star M.B₀
  C  := -star M.C
  D  := star M.A
  hAC := by simp only [star_neg, star_star, mul_neg, neg_mul, M.hCD]
  hBD := by simp only [star_neg, star_star, neg_mul, mul_neg, M.hAB]
  hAD := by simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, M.hAD_star]
  hAB := by simp only [star_neg, star_star, mul_neg, neg_mul, M.hBD]
  hCD := by simp only [star_neg, star_star, neg_mul, mul_neg, M.hAC]
  hDA := by simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, M.hDA_star]

/-- Group composition in `U(-iΩ; B)`. -/
def comp (M₁ M₂ : SymplecticBlock2 B) : SymplecticBlock2 B where
  A  := M₁.A * M₂.A + M₁.B₀ * M₂.C
  B₀ := M₁.A * M₂.B₀ + M₁.B₀ * M₂.D
  C  := M₁.C * M₂.A + M₁.D * M₂.C
  D  := M₁.C * M₂.B₀ + M₁.D * M₂.D
  hAC := by
    have hdiff : star (M₁.A * M₂.A + M₁.B₀ * M₂.C) * (M₁.C * M₂.A + M₁.D * M₂.C) -
        star (M₁.C * M₂.A + M₁.D * M₂.C) * (M₁.A * M₂.A + M₁.B₀ * M₂.C) = 0 := by
      simp only [star_add, star_mul]
      calc (star M₂.A * star M₁.A + star M₂.C * star M₁.B₀) * (M₁.C * M₂.A + M₁.D * M₂.C) -
            (star M₂.A * star M₁.C + star M₂.C * star M₁.D) * (M₁.A * M₂.A + M₁.B₀ * M₂.C)
          = star M₂.A * (star M₁.A * M₁.C - star M₁.C * M₁.A) * M₂.A +
              star M₂.C * (star M₁.B₀ * M₁.D - star M₁.D * M₁.B₀) * M₂.C +
              star M₂.A * (star M₁.A * M₁.D - star M₁.C * M₁.B₀) * M₂.C -
              star M₂.C * (star M₁.D * M₁.A - star M₁.B₀ * M₁.C) * M₂.A := by noncomm_ring
        _ = star M₂.A * 0 * M₂.A + star M₂.C * 0 * M₂.C +
              star M₂.A * 1 * M₂.C - star M₂.C * 1 * M₂.A := by
              rw [M₁.hAC, sub_self, M₁.hBD, sub_self, M₁.hAD, M₁.hDA_star]
        _ = star M₂.A * M₂.C - star M₂.C * M₂.A := by noncomm_ring
        _ = 0 := by rw [M₂.hAC, sub_self]
    calc star (M₁.A * M₂.A + M₁.B₀ * M₂.C) * (M₁.C * M₂.A + M₁.D * M₂.C)
        = (star (M₁.A * M₂.A + M₁.B₀ * M₂.C) * (M₁.C * M₂.A + M₁.D * M₂.C) -
            star (M₁.C * M₂.A + M₁.D * M₂.C) * (M₁.A * M₂.A + M₁.B₀ * M₂.C)) +
            star (M₁.C * M₂.A + M₁.D * M₂.C) * (M₁.A * M₂.A + M₁.B₀ * M₂.C) := by abel
      _ = star (M₁.C * M₂.A + M₁.D * M₂.C) * (M₁.A * M₂.A + M₁.B₀ * M₂.C) := by
            rw [hdiff, zero_add]
  hBD := by
    have hdiff : star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
        star (M₁.C * M₂.B₀ + M₁.D * M₂.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) = 0 := by
      simp only [star_add, star_mul]
      calc (star M₂.B₀ * star M₁.A + star M₂.D * star M₁.B₀) * (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
            (star M₂.B₀ * star M₁.C + star M₂.D * star M₁.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D)
          = star M₂.B₀ * (star M₁.A * M₁.C - star M₁.C * M₁.A) * M₂.B₀ +
              star M₂.D * (star M₁.B₀ * M₁.D - star M₁.D * M₁.B₀) * M₂.D +
              star M₂.B₀ * (star M₁.A * M₁.D - star M₁.C * M₁.B₀) * M₂.D -
              star M₂.D * (star M₁.D * M₁.A - star M₁.B₀ * M₁.C) * M₂.B₀ := by noncomm_ring
        _ = star M₂.B₀ * 0 * M₂.B₀ + star M₂.D * 0 * M₂.D +
              star M₂.B₀ * 1 * M₂.D - star M₂.D * 1 * M₂.B₀ := by
              rw [M₁.hAC, sub_self, M₁.hBD, sub_self, M₁.hAD, M₁.hDA_star]
        _ = star M₂.B₀ * M₂.D - star M₂.D * M₂.B₀ := by noncomm_ring
        _ = 0 := by rw [M₂.hBD, sub_self]
    calc star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * (M₁.C * M₂.B₀ + M₁.D * M₂.D)
        = (star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
            star (M₁.C * M₂.B₀ + M₁.D * M₂.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D)) +
            star (M₁.C * M₂.B₀ + M₁.D * M₂.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) := by abel
      _ = star (M₁.C * M₂.B₀ + M₁.D * M₂.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) := by
            rw [hdiff, zero_add]
  hAD := by
    simp only [star_add, star_mul]
    calc (star M₂.A * star M₁.A + star M₂.C * star M₁.B₀) * (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
          (star M₂.A * star M₁.C + star M₂.C * star M₁.D) * (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D)
        = star M₂.A * (star M₁.A * M₁.C - star M₁.C * M₁.A) * M₂.B₀ +
            star M₂.C * (star M₁.B₀ * M₁.D - star M₁.D * M₁.B₀) * M₂.D +
            star M₂.A * (star M₁.A * M₁.D - star M₁.C * M₁.B₀) * M₂.D -
            star M₂.C * (star M₁.D * M₁.A - star M₁.B₀ * M₁.C) * M₂.B₀ := by noncomm_ring
      _ = star M₂.A * 0 * M₂.B₀ + star M₂.C * 0 * M₂.D +
            star M₂.A * 1 * M₂.D - star M₂.C * 1 * M₂.B₀ := by
            rw [M₁.hAC, sub_self, M₁.hBD, sub_self, M₁.hAD, M₁.hDA_star]
      _ = star M₂.A * M₂.D - star M₂.C * M₂.B₀ := by noncomm_ring
      _ = 1 := M₂.hAD
  hAB := by
    have hdiff : (M₁.A * M₂.A + M₁.B₀ * M₂.C) * star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) -
        (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * star (M₁.A * M₂.A + M₁.B₀ * M₂.C) = 0 := by
      simp only [star_add, star_mul]
      calc (M₁.A * M₂.A + M₁.B₀ * M₂.C) * (star M₂.B₀ * star M₁.A + star M₂.D * star M₁.B₀) -
            (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * (star M₂.A * star M₁.A + star M₂.C * star M₁.B₀)
          = M₁.A * (M₂.A * star M₂.B₀ - M₂.B₀ * star M₂.A) * star M₁.A +
              M₁.B₀ * (M₂.C * star M₂.D - M₂.D * star M₂.C) * star M₁.B₀ +
              M₁.A * (M₂.A * star M₂.D - M₂.B₀ * star M₂.C) * star M₁.B₀ -
              M₁.B₀ * (M₂.D * star M₂.A - M₂.C * star M₂.B₀) * star M₁.A := by noncomm_ring
        _ = M₁.A * 0 * star M₁.A + M₁.B₀ * 0 * star M₁.B₀ +
              M₁.A * 1 * star M₁.B₀ - M₁.B₀ * 1 * star M₁.A := by
              rw [M₂.hAB, sub_self, M₂.hCD, sub_self, M₂.hDA, M₂.hAD_star]
        _ = M₁.A * star M₁.B₀ - M₁.B₀ * star M₁.A := by noncomm_ring
        _ = 0 := by rw [M₁.hAB, sub_self]
    calc (M₁.A * M₂.A + M₁.B₀ * M₂.C) * star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D)
        = ((M₁.A * M₂.A + M₁.B₀ * M₂.C) * star (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) -
            (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * star (M₁.A * M₂.A + M₁.B₀ * M₂.C)) +
            (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * star (M₁.A * M₂.A + M₁.B₀ * M₂.C) := by abel
      _ = (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * star (M₁.A * M₂.A + M₁.B₀ * M₂.C) := by
            rw [hdiff, zero_add]
  hCD := by
    have hdiff : (M₁.C * M₂.A + M₁.D * M₂.C) * star (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
        (M₁.C * M₂.B₀ + M₁.D * M₂.D) * star (M₁.C * M₂.A + M₁.D * M₂.C) = 0 := by
      simp only [star_add, star_mul]
      calc (M₁.C * M₂.A + M₁.D * M₂.C) * (star M₂.B₀ * star M₁.C + star M₂.D * star M₁.D) -
            (M₁.C * M₂.B₀ + M₁.D * M₂.D) * (star M₂.A * star M₁.C + star M₂.C * star M₁.D)
          = M₁.C * (M₂.A * star M₂.B₀ - M₂.B₀ * star M₂.A) * star M₁.C +
              M₁.D * (M₂.C * star M₂.D - M₂.D * star M₂.C) * star M₁.D +
              M₁.C * (M₂.A * star M₂.D - M₂.B₀ * star M₂.C) * star M₁.D -
              M₁.D * (M₂.D * star M₂.A - M₂.C * star M₂.B₀) * star M₁.C := by noncomm_ring
        _ = M₁.C * 0 * star M₁.C + M₁.D * 0 * star M₁.D +
              M₁.C * 1 * star M₁.D - M₁.D * 1 * star M₁.C := by
              rw [M₂.hAB, sub_self, M₂.hCD, sub_self, M₂.hDA, M₂.hAD_star]
        _ = M₁.C * star M₁.D - M₁.D * star M₁.C := by noncomm_ring
        _ = 0 := by rw [M₁.hCD, sub_self]
    calc (M₁.C * M₂.A + M₁.D * M₂.C) * star (M₁.C * M₂.B₀ + M₁.D * M₂.D)
        = ((M₁.C * M₂.A + M₁.D * M₂.C) * star (M₁.C * M₂.B₀ + M₁.D * M₂.D) -
            (M₁.C * M₂.B₀ + M₁.D * M₂.D) * star (M₁.C * M₂.A + M₁.D * M₂.C)) +
            (M₁.C * M₂.B₀ + M₁.D * M₂.D) * star (M₁.C * M₂.A + M₁.D * M₂.C) := by abel
      _ = (M₁.C * M₂.B₀ + M₁.D * M₂.D) * star (M₁.C * M₂.A + M₁.D * M₂.C) := by
            rw [hdiff, zero_add]
  hDA := by
    simp only [star_add, star_mul]
    calc (M₁.A * M₂.A + M₁.B₀ * M₂.C) * (star M₂.B₀ * star M₁.C + star M₂.D * star M₁.D) -
          (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) * (star M₂.A * star M₁.C + star M₂.C * star M₁.D)
        = M₁.A * (M₂.A * star M₂.B₀ - M₂.B₀ * star M₂.A) * star M₁.C +
            M₁.B₀ * (M₂.C * star M₂.D - M₂.D * star M₂.C) * star M₁.D +
            M₁.A * (M₂.A * star M₂.D - M₂.B₀ * star M₂.C) * star M₁.D -
            M₁.B₀ * (M₂.D * star M₂.A - M₂.C * star M₂.B₀) * star M₁.C := by noncomm_ring
      _ = M₁.A * 0 * star M₁.C + M₁.B₀ * 0 * star M₁.D +
            M₁.A * 1 * star M₁.D - M₁.B₀ * 1 * star M₁.C := by
            rw [M₂.hAB, sub_self, M₂.hCD, sub_self, M₂.hDA, M₂.hAD_star]
      _ = M₁.A * star M₁.D - M₁.B₀ * star M₁.C := by noncomm_ring
      _ = 1 := M₁.hDA

theorem comp_inv_eq_one (M : SymplecticBlock2 B) : comp M (inv M) = one := by
  ext <;> dsimp only [comp, inv, one]
  · calc M.A * star M.D + M.B₀ * (-star M.C)
        = M.A * star M.D - M.B₀ * star M.C := by noncomm_ring
      _ = 1 := M.hDA
  · calc M.A * (-star M.B₀) + M.B₀ * star M.A
        = -(M.A * star M.B₀ - M.B₀ * star M.A) := by noncomm_ring
      _ = 0 := by rw [M.hAB, sub_self, neg_zero]
  · calc M.C * star M.D + M.D * (-star M.C)
        = M.C * star M.D - M.D * star M.C := by noncomm_ring
      _ = 0 := by rw [M.hCD, sub_self]
  · calc M.C * (-star M.B₀) + M.D * star M.A
        = M.D * star M.A - M.C * star M.B₀ := by noncomm_ring
      _ = 1 := M.hAD_star

theorem inv_comp_eq_one (M : SymplecticBlock2 B) : comp (inv M) M = one := by
  ext <;> dsimp only [comp, inv, one]
  · calc star M.D * M.A + (-star M.B₀) * M.C
        = star M.D * M.A - star M.B₀ * M.C := by noncomm_ring
      _ = 1 := M.hDA_star
  · calc star M.D * M.B₀ + (-star M.B₀) * M.D
        = -(star M.B₀ * M.D - star M.D * M.B₀) := by noncomm_ring
      _ = 0 := by rw [M.hBD, sub_self, neg_zero]
  · calc (-star M.C) * M.A + star M.A * M.C
        = star M.A * M.C - star M.C * M.A := by noncomm_ring
      _ = 0 := by rw [M.hAC, sub_self]
  · calc (-star M.C) * M.B₀ + star M.A * M.D
        = star M.A * M.D - star M.C * M.B₀ := by noncomm_ring
      _ = 1 := M.hAD

theorem comp_assoc (M₁ M₂ M₃ : SymplecticBlock2 B) :
    comp (comp M₁ M₂) M₃ = comp M₁ (comp M₂ M₃) := by
  ext <;> dsimp only [comp] <;> noncomm_ring

theorem one_comp (M : SymplecticBlock2 B) : comp one M = M := by
  ext <;> dsimp only [comp, one] <;> simp

theorem comp_one (M : SymplecticBlock2 B) : comp M one = M := by
  ext <;> dsimp only [comp, one] <;> simp

/-- Full `Group` structure on `SymplecticBlock2 B` (`comp` as `*`, `one` as `1`, `inv` as `⁻¹`). -/
instance : Group (SymplecticBlock2 B) where
  mul := comp
  one := one
  inv := inv
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  inv_mul_cancel := inv_comp_eq_one

/-- Cauer modular generator 1: Self-adjoint reactance translation `W ↦ W + B₀`. -/
def reactanceShift (B₀ : B) (hB₀ : star B₀ = B₀) : SymplecticBlock2 B where
  A := 1; B₀ := B₀; C := 0; D := 1
  hAC := by simp
  hBD := by simp [hB₀]
  hAD := by simp
  hAB := by simp [hB₀]
  hCD := by simp
  hDA := by simp

/-- Cauer modular generator 2: Gyrator inversion `W ↦ -W⁻¹`. -/
def gyratorInv : SymplecticBlock2 B where
  A := 0; B₀ := -1; C := 1; D := 0
  hAC := by simp
  hBD := by simp
  hAD := by simp
  hAB := by simp
  hCD := by simp
  hDA := by simp

/-- Holomorphic left-cocycle factor `J(M, W) := C W + D`. -/
def autJ (M : SymplecticBlock2 B) (W : B) : B := M.C * W + M.D

/-- Holomorphic contravariant right-cocycle factor `J̃(M, W) := W C⋆ + D⋆` (zero `W⋆`!). -/
def autJTilde (M : SymplecticBlock2 B) (W : B) : B := W * star M.C + star M.D

/-- **1. Universal Noncommutative Left-Right Möbius Cross-Identity (holds for ALL `W : B`):** -/
theorem moebius_cross_eq (M : SymplecticBlock2 B) (W : B) :
    autJTilde M W * (M.A * W + M.B₀) = (W * star M.A + star M.B₀) * autJ M W := by
  unfold autJTilde autJ
  have hdiff : (W * star M.C + star M.D) * (M.A * W + M.B₀) -
      (W * star M.A + star M.B₀) * (M.C * W + M.D) = 0 := by
    calc (W * star M.C + star M.D) * (M.A * W + M.B₀) -
          (W * star M.A + star M.B₀) * (M.C * W + M.D)
        = W * (star M.C * M.A - star M.A * M.C) * W +
            (star M.D * M.B₀ - star M.B₀ * M.D) +
            (star M.D * M.A - star M.B₀ * M.C) * W -
            W * (star M.A * M.D - star M.C * M.B₀) := by noncomm_ring
      _ = W * 0 * W + 0 + 1 * W - W * 1 := by
            rw [← M.hAC, sub_self, ← M.hBD, sub_self, M.hDA_star, M.hAD]
      _ = 0 := by noncomm_ring
  calc (W * star M.C + star M.D) * (M.A * W + M.B₀)
      = ((W * star M.C + star M.D) * (M.A * W + M.B₀) -
          (W * star M.A + star M.B₀) * (M.C * W + M.D)) +
          (W * star M.A + star M.B₀) * (M.C * W + M.D) := by abel
    _ = (W * star M.A + star M.B₀) * (M.C * W + M.D) := by rw [hdiff, zero_add]

/-- **2. Universal Cotangent Identity (`(W C⋆ + D⋆) A - (W A⋆ + B₀⋆) C = 1`):** -/
theorem cotangent_bracket_eq_one (M : SymplecticBlock2 B) (W : B) :
    autJTilde M W * M.A - (W * star M.A + star M.B₀) * M.C = 1 := by
  unfold autJTilde
  calc (W * star M.C + star M.D) * M.A - (W * star M.A + star M.B₀) * M.C
      = W * (star M.C * M.A - star M.A * M.C) + (star M.D * M.A - star M.B₀ * M.C) := by
          noncomm_ring
    _ = W * 0 + 1 := by rw [← M.hAC, sub_self, M.hDA_star]
    _ = 1 := by noncomm_ring

/-- **3. Left 1-Cocycle Law for `J(M, W) = C W + D`:** -/
theorem autJ_comp (M₁ M₂ : SymplecticBlock2 B) {W W₂ : B}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀) :
    autJ (comp M₁ M₂) W = autJ M₁ W₂ * autJ M₂ W := by
  unfold autJ comp; dsimp only
  calc (M₁.C * M₂.A + M₁.D * M₂.C) * W + (M₁.C * M₂.B₀ + M₁.D * M₂.D)
      = M₁.C * (M₂.A * W + M₂.B₀) + M₁.D * (M₂.C * W + M₂.D) := by noncomm_ring
    _ = M₁.C * (W₂ * (M₂.C * W + M₂.D)) + M₁.D * (M₂.C * W + M₂.D) := by
          rw [← hR]; rfl
    _ = (M₁.C * W₂ + M₁.D) * (M₂.C * W + M₂.D) := by noncomm_ring

/-- **4. Contravariant Right 1-Cocycle Law for `J̃(M, W) = W C⋆ + D⋆`:** -/
theorem autJTilde_comp (M₁ M₂ : SymplecticBlock2 B) {W W₂ : B}
    (hL : autJTilde M₂ W * W₂ = W * star M₂.A + star M₂.B₀) :
    autJTilde (comp M₁ M₂) W = autJTilde M₂ W * autJTilde M₁ W₂ := by
  unfold autJTilde comp; dsimp only
  simp only [star_add, star_mul]
  calc W * (star M₂.A * star M₁.C + star M₂.C * star M₁.D) +
        (star M₂.B₀ * star M₁.C + star M₂.D * star M₁.D)
      = (W * star M₂.A + star M₂.B₀) * star M₁.C +
          (W * star M₂.C + star M₂.D) * star M₁.D := by noncomm_ring
    _ = ((W * star M₂.C + star M₂.D) * W₂) * star M₁.C +
          (W * star M₂.C + star M₂.D) * star M₁.D := by rw [← hL]; rfl
    _ = (W * star M₂.C + star M₂.D) * (W₂ * star M₁.C + star M₁.D) := by noncomm_ring

/-- **5. Chiral Holomorphic Weight-2 Operator Modular Transformation (`J(M,W) F J̃(M,W)`):** -/
def slashWeight2 (M : SymplecticBlock2 B) (W F : B) : B :=
  autJ M W * F * autJTilde M W

theorem slashWeight2_comp (M₁ M₂ : SymplecticBlock2 B) {W W₂ : B}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀)
    (hL : autJTilde M₂ W * W₂ = W * star M₂.A + star M₂.B₀) (F : B) :
    slashWeight2 M₁ W₂ (slashWeight2 M₂ W F) = slashWeight2 (comp M₁ M₂) W F := by
  unfold slashWeight2
  calc autJ M₁ W₂ * (autJ M₂ W * F * autJTilde M₂ W) * autJTilde M₁ W₂
      = (autJ M₁ W₂ * autJ M₂ W) * F * (autJTilde M₂ W * autJTilde M₁ W₂) := by noncomm_ring
    _ = autJ (comp M₁ M₂) W * F * autJTilde (comp M₁ M₂) W := by
          rw [← autJ_comp M₁ M₂ hR, ← autJTilde_comp M₁ M₂ hL]

/-- Wrong-handed sandwich `J̃(M, W) * F * J(M, W)`, violating the cocycle group law
when factors fail to commute. -/
def slashWeight2Wrong (M : SymplecticBlock2 B) (W F : B) : B :=
  autJTilde M W * F * autJ M W

/-- Exact commutator defect of the wrong-handed sandwich under composition `M₁ ∘ M₂`. -/
theorem slashWeight2Wrong_defect (M₁ M₂ : SymplecticBlock2 B) {W W₂ : B}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀)
    (hL : autJTilde M₂ W * W₂ = W * star M₂.A + star M₂.B₀) (F : B) :
    slashWeight2Wrong M₁ W₂ (slashWeight2Wrong M₂ W F) -
        slashWeight2Wrong (comp M₁ M₂) W F =
      (autJTilde M₁ W₂ * autJTilde M₂ W - autJTilde M₂ W * autJTilde M₁ W₂) * F *
          (autJ M₂ W * autJ M₁ W₂) +
        (autJTilde M₂ W * autJTilde M₁ W₂) * F *
          (autJ M₂ W * autJ M₁ W₂ - autJ M₁ W₂ * autJ M₂ W) := by
  unfold slashWeight2Wrong
  rw [autJ_comp M₁ M₂ hR, autJTilde_comp M₁ M₂ hL]
  noncomm_ring

/-- **6. Trace-Paired Differential 1-Form Invariance (`τ(F(M·W) d(M·W)) = τ(F(W) dW)`):** -/
theorem trace_differential_invariant {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B) {W Jinv JTinv F dW dW' : B}
    (hJL : Jinv * autJ M W = 1) (hJTR : autJTilde M W * JTinv = 1)
    (hdW : dW' = JTinv * dW * Jinv) :
    τ (slashWeight2 M W F * dW') = τ (F * dW) := by
  unfold slashWeight2
  rw [hdW]
  have hprod : (autJ M W * F * autJTilde M W) * (JTinv * dW * Jinv) =
      autJ M W * ((F * dW) * Jinv) := by
    calc (autJ M W * F * autJTilde M W) * (JTinv * dW * Jinv)
        = autJ M W * F * (autJTilde M W * JTinv) * dW * Jinv := by noncomm_ring
      _ = autJ M W * ((F * dW) * Jinv) := by rw [hJTR]; noncomm_ring
  rw [hprod, hcyc (autJ M W) ((F * dW) * Jinv)]
  have hcancel : ((F * dW) * Jinv) * autJ M W = F * dW := by
    calc ((F * dW) * Jinv) * autJ M W = (F * dW) * (Jinv * autJ M W) := by noncomm_ring
      _ = F * dW := by rw [hJL, mul_one]
  rw [hcancel]

/-- Automatic left Möbius equation derived from the right Möbius equation + right inverse of `J`. -/
lemma moebius_left_of_right (M : SymplecticBlock2 B) {W W₂ Jinv : B}
    (hR : W₂ * autJ M W = M.A * W + M.B₀) (hJR : autJ M W * Jinv = 1) :
    autJTilde M W * W₂ = W * star M.A + star M.B₀ := by
  calc autJTilde M W * W₂
      = autJTilde M W * W₂ * (autJ M W * Jinv) := by rw [hJR, mul_one]
    _ = autJTilde M W * (W₂ * autJ M W) * Jinv := by noncomm_ring
    _ = autJTilde M W * (M.A * W + M.B₀) * Jinv := by rw [hR]
    _ = (W * star M.A + star M.B₀) * autJ M W * Jinv := by rw [moebius_cross_eq]
    _ = (W * star M.A + star M.B₀) * (autJ M W * Jinv) := by noncomm_ring
    _ = W * star M.A + star M.B₀ := by rw [hJR, mul_one]

/-- Exact finite-difference identity `J̃(M, W₁) (W₁' - W₂') J(M, W₂) = W₁ - W₂`. -/
theorem moebius_sub_eq (M : SymplecticBlock2 B) {W₁ W₂ W₁' W₂' : B}
    (hL₁ : autJTilde M W₁ * W₁' = W₁ * star M.A + star M.B₀)
    (hR₂ : W₂' * autJ M W₂ = M.A * W₂ + M.B₀) :
    autJTilde M W₁ * (W₁' - W₂') * autJ M W₂ = W₁ - W₂ := by
  calc autJTilde M W₁ * (W₁' - W₂') * autJ M W₂
      = (autJTilde M W₁ * W₁') * autJ M W₂ - autJTilde M W₁ * (W₂' * autJ M W₂) := by noncomm_ring
    _ = (W₁ * star M.A + star M.B₀) * (M.C * W₂ + M.D) -
          (W₁ * star M.C + star M.D) * (M.A * W₂ + M.B₀) := by
          rw [hL₁, hR₂]; rfl
    _ = W₁ * (star M.A * M.C - star M.C * M.A) * W₂ +
          (star M.B₀ * M.D - star M.D * M.B₀) +
          W₁ * (star M.A * M.D - star M.C * M.B₀) -
          (star M.D * M.A - star M.B₀ * M.C) * W₂ := by noncomm_ring
    _ = W₁ * 0 * W₂ + 0 + W₁ * 1 - 1 * W₂ := by
          rw [M.hAC, sub_self, M.hBD, sub_self, M.hAD, M.hDA_star]
    _ = W₁ - W₂ := by noncomm_ring

/-- Exact imaginary-part congruence law `J(M, W)⋆ (W' - W'⋆) J(M, W) = W - W⋆`. -/
theorem moebius_im_congruence (M : SymplecticBlock2 B) {W W' : B}
    (hR : W' * autJ M W = M.A * W + M.B₀) :
    star (autJ M W) * (W' - star W') * autJ M W = W - star W := by
  have hLstar : autJTilde M (star W) * star W' = star W * star M.A + star M.B₀ := by
    have h := congrArg star hR
    simpa [autJ, autJTilde, star_mul, star_add] using h
  have hJT : autJTilde M (star W) = star (autJ M W) := by
    simp [autJTilde, autJ, star_add, star_mul]
  have h := moebius_sub_eq M hLstar hR
  rw [hJT] at h
  calc star (autJ M W) * (W' - star W') * autJ M W
      = -(star (autJ M W) * (star W' - W') * autJ M W) := by noncomm_ring
    _ = -(star W - W) := by rw [h]
    _ = W - star W := by abel

theorem slashWeight2_comp_of_right (M₁ M₂ : SymplecticBlock2 B) {W W₂ Jinv : B}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀) (hJR : autJ M₂ W * Jinv = 1) (F : B) :
    slashWeight2 M₁ W₂ (slashWeight2 M₂ W F) = slashWeight2 (comp M₁ M₂) W F :=
  slashWeight2_comp M₁ M₂ hR (moebius_left_of_right M₂ hR hJR) F

/-- **Automatic Two-Sided Inverse of `J̃(M, W)` (`JTinv := A - W₂ C = J̃(M⁻¹, W₂)`):** -/
theorem autJTilde_mul_sub_eq_one (M : SymplecticBlock2 B) {W W₂ Jinv : B}
    (hR : W₂ * autJ M W = M.A * W + M.B₀) (hJR : autJ M W * Jinv = 1) :
    autJTilde M W * (M.A - W₂ * M.C) = 1 := by
  have hL := moebius_left_of_right M hR hJR
  calc autJTilde M W * (M.A - W₂ * M.C)
      = autJTilde M W * M.A - (autJTilde M W * W₂) * M.C := by noncomm_ring
    _ = autJTilde M W * M.A - (W * star M.A + star M.B₀) * M.C := by rw [hL]
    _ = 1 := cotangent_bracket_eq_one M W

theorem sub_mul_autJTilde_eq_one (M : SymplecticBlock2 B) {W W₂ : B}
    (hR : W₂ * autJ M W = M.A * W + M.B₀) :
    (M.A - W₂ * M.C) * autJTilde M W = 1 := by
  unfold autJTilde autJ at *
  calc (M.A - W₂ * M.C) * (W * star M.C + star M.D)
      = M.A * W * star M.C + M.A * star M.D -
          W₂ * (M.C * W) * star M.C - W₂ * (M.C * star M.D) := by noncomm_ring
    _ = M.A * W * star M.C + M.A * star M.D -
          W₂ * (M.C * W) * star M.C - W₂ * (M.D * star M.C) := by rw [M.hCD]
    _ = M.A * W * star M.C + M.A * star M.D -
          (W₂ * (M.C * W + M.D)) * star M.C := by noncomm_ring
    _ = M.A * W * star M.C + M.A * star M.D -
          (M.A * W + M.B₀) * star M.C := by rw [hR]
    _ = M.A * star M.D - M.B₀ * star M.C := by noncomm_ring
    _ = 1 := M.hDA

/-- Self-adjoint scaled imaginary part `im2(I, X) := (-I)(X - X⋆)` and its central vs.
antilinear `I` transformation laws. -/
def im2 (I X : B) : B := (-I) * (X - star X)

theorem moebius_im2_central (M : SymplecticBlock2 B) {I W W' : B}
    (hI_star : star I = -I) (hIJ : I * autJ M W = autJ M W * I)
    (hR : W' * autJ M W = M.A * W + M.B₀) :
    star (autJ M W) * im2 I W' * autJ M W = im2 I W := by
  have hJstarI : star (autJ M W) * (-I) = (-I) * star (autJ M W) := by
    have h := congrArg star hIJ
    simp only [star_mul, hI_star] at h
    exact h
  unfold im2
  calc star (autJ M W) * ((-I) * (W' - star W')) * autJ M W
      = (star (autJ M W) * (-I)) * (W' - star W') * autJ M W := by noncomm_ring
    _ = (-I) * (star (autJ M W) * (W' - star W') * autJ M W) := by rw [hJstarI]; noncomm_ring
    _ = (-I) * (W - star W) := by rw [moebius_im_congruence M hR]

theorem moebius_im2_antilinear_flip (M : SymplecticBlock2 B) {I W W' : B}
    (hI_star : star I = -I) (hIJ : I * autJ M W = -(autJ M W * I))
    (hR : W' * autJ M W = M.A * W + M.B₀) :
    star (autJ M W) * im2 I W' * autJ M W = -im2 I W := by
  have hJstarI : star (autJ M W) * (-I) = I * star (autJ M W) := by
    have h := congrArg star hIJ
    simp only [star_neg, star_mul, hI_star] at h
    calc star (autJ M W) * (-I) = -((-I) * star (autJ M W)) := h
      _ = I * star (autJ M W) := by noncomm_ring
  unfold im2
  calc star (autJ M W) * ((-I) * (W' - star W')) * autJ M W
      = (star (autJ M W) * (-I)) * (W' - star W') * autJ M W := by noncomm_ring
    _ = I * (star (autJ M W) * (W' - star W') * autJ M W) := by rw [hJstarI]; noncomm_ring
    _ = -((-I) * (W - star W)) := by rw [moebius_im_congruence M hR]; noncomm_ring

end SymplecticBlock2

end NoncommSiegelRing

section ProjectiveInvariants

variable {B : Type*} [Ring B]

namespace SymplecticBlock2

/-- **Alternating-Slot Noncommutative 4-Point Cross-Ratio Intertwining:** -/
theorem crossRatio_intertwine {JT₁ J₂ JT₃ J₄ D₁₂ D₃₄ D₁₂' D₃₄' invD32 invD14 : B}
    (h12 : JT₁ * D₁₂' * J₂ = D₁₂) (h34 : JT₃ * D₃₄' * J₄ = D₃₄) :
    let invD32' := J₂ * invD32 * JT₃
    let invD14' := J₄ * invD14 * JT₁
    JT₁ * (D₁₂' * invD32' * D₃₄' * invD14') =
      (D₁₂ * invD32 * D₃₄ * invD14) * JT₁ := by
  intro invD32' invD14'
  dsimp [invD32', invD14']
  calc JT₁ * (D₁₂' * (J₂ * invD32 * JT₃) * D₃₄' * (J₄ * invD14 * JT₁))
      = ((JT₁ * D₁₂' * J₂) * invD32 * (JT₃ * D₃₄' * J₄) * invD14) * JT₁ := by noncomm_ring
    _ = (D₁₂ * invD32 * D₃₄ * invD14) * JT₁ := by rw [h12, h34]

/-- **Noncommutative Operator Schwarzian Gyrator-Inversion Law (`S_nc(-W⁻¹) = W⁻¹ S_nc(W) W`):** -/
theorem schwarzian2_gyrator_conj {W Winv dW Γ dΓ : B} (hW : W * Winv = 1) :
    let Γ'  := Winv * Γ * W - (2 : ℤ) • (Winv * dW)
    let dΓ' := Winv * dΓ * W - Winv * dW * Winv * Γ * W -
                 Winv * Γ * dW + (2 : ℤ) • ((Winv * dW) * (Winv * dW))
    (2 : ℤ) • dΓ' - Γ' * Γ' = Winv * ((2 : ℤ) • dΓ - Γ * Γ) * W := by
  intro Γ' dΓ'
  dsimp [Γ', dΓ']
  simp only [two_zsmul]
  calc (Winv * dΓ * W - Winv * dW * Winv * Γ * W - Winv * Γ * dW +
          (Winv * dW * (Winv * dW) + Winv * dW * (Winv * dW))) +
        (Winv * dΓ * W - Winv * dW * Winv * Γ * W - Winv * Γ * dW +
          (Winv * dW * (Winv * dW) + Winv * dW * (Winv * dW))) -
        (Winv * Γ * W - (Winv * dW + Winv * dW)) *
          (Winv * Γ * W - (Winv * dW + Winv * dW))
      = Winv * (dΓ + dΓ) * W - Winv * Γ * (W * Winv) * Γ * W +
          Winv * Γ * ((W * Winv) * dW - dW) +
          Winv * Γ * ((W * Winv) * dW - dW) := by noncomm_ring
    _ = Winv * (dΓ + dΓ - Γ * Γ) * W := by
          rw [hW]; noncomm_ring

end SymplecticBlock2

end ProjectiveInvariants

section ParaKahlerPotentialBridge

variable {B : Type*} [Ring B]
variable {R : Type*} [AddCommGroup R]

/-- Exact bare-ring Cayley factorization bridging the ball potential `1 - c d` and half-plane `X + Y`. -/
theorem cayley_potential_factor {X Y Xinv Yinv : B}
    (hXR : (1 + X) * Xinv = 1) (hYL : Yinv * (1 + Y) = 1) :
    let c := Xinv * (1 - X)
    let d := (1 - Y) * Yinv
    (1 + X) * (1 - c * d) * (1 + Y) = 2 * (X + Y) := by
  intro c d
  calc (1 + X) * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * (1 + Y)
      = (1 + X) * (1 + Y) - ((1 + X) * Xinv) * (1 - X) * (1 - Y) * (Yinv * (1 + Y)) := by
          noncomm_ring
    _ = (1 + X) * (1 + Y) - 1 * (1 - X) * (1 - Y) * 1 := by rw [hXR, hYL]
    _ = 2 * (X + Y) := by noncomm_ring

private lemma inv_one_add_comm_one_sub {X Xinv : B}
    (hXL : Xinv * (1 + X) = 1) (hXR : (1 + X) * Xinv = 1) :
    Xinv * (1 - X) = (1 - X) * Xinv := by
  calc Xinv * (1 - X) = Xinv * (2 - (1 + X)) := by noncomm_ring
    _ = 2 * Xinv - Xinv * (1 + X) := by noncomm_ring
    _ = 2 * Xinv - 1 := by rw [hXL]
    _ = 2 * Xinv - (1 + X) * Xinv := by rw [hXR]
    _ = (2 - (1 + X)) * Xinv := by noncomm_ring
    _ = (1 - X) * Xinv := by noncomm_ring

/-- Swapped bare-ring Cayley factorization `(1 + Y) * (1 - d * c) * (1 + X) = 2 * (X + Y)`. -/
theorem cayley_potential_factor_swap {X Y Xinv Yinv : B}
    (hXL : Xinv * (1 + X) = 1) (hXR : (1 + X) * Xinv = 1)
    (hYL : Yinv * (1 + Y) = 1) (hYR : (1 + Y) * Yinv = 1) :
    let c := Xinv * (1 - X)
    let d := (1 - Y) * Yinv
    (1 + Y) * (1 - d * c) * (1 + X) = 2 * (X + Y) := by
  intro c d
  have hc : c = (1 - X) * Xinv := inv_one_add_comm_one_sub hXL hXR
  have hd : d = Yinv * (1 - Y) := (inv_one_add_comm_one_sub hYL hYR).symm
  calc (1 + Y) * (1 - d * c) * (1 + X)
      = (1 + Y) * (1 + X) - ((1 + Y) * Yinv) * (1 - Y) * (1 - X) * (Xinv * (1 + X)) := by
          rw [hd, hc]; noncomm_ring
    _ = (1 + Y) * (1 + X) - 1 * (1 - Y) * (1 - X) * 1 := by rw [hYR, hXL]
    _ = 2 * (X + Y) := by noncomm_ring

/-- Noncommutative unit-ball Hessian `τ (A₁ * δc * A₂ * δd)`. -/
def ncBallHessian (τ : B →+ R) (A₁ A₂ δc δd : B) : R :=
  τ (A₁ * δc * A₂ * δd)

/-- Neutral split metric induced by `ncBallHessian`. -/
def ncBallMetric (τ : B →+ R) (A₁ A₂ : B) (v₁ v₂ : B × B) : R :=
  ncBallHessian τ A₁ A₂ v₁.1 v₂.2 + ncBallHessian τ A₁ A₂ v₂.1 v₁.2

/-- Para-Kähler symplectic 2-form induced by `ncBallHessian`. -/
def ncBallSymp (τ : B →+ R) (A₁ A₂ : B) (v₁ v₂ : B × B) : R :=
  ncBallHessian τ A₁ A₂ v₁.1 v₂.2 - ncBallHessian τ A₁ A₂ v₂.1 v₁.2

/-- Left Cayley differential pushforward `δc = -2 (1 + X)⁻¹ δX (1 + X)⁻¹`. -/
def cayleyLeftTangent (Xinv δX : B) : B :=
  -(2 * Xinv * δX * Xinv)

/-- Right Cayley differential pushforward `δd = -2 (1 + Y)⁻¹ δY (1 + Y)⁻¹`. -/
def cayleyRightTangent (Yinv δY : B) : B :=
  -(2 * Yinv * δY * Yinv)

/-- Exact Schur/feedback identity `1 + d (1 - c d)⁻¹ c = (1 - d c)⁻¹` powering `∂_d ∂_c Ψ_para`. -/
theorem ball_potential_feedback {c d A₁ A₂ : B}
    (hA1L : A₁ * (1 - c * d) = 1) (hA2R : (1 - d * c) * A₂ = 1) :
    1 + d * A₁ * c = A₂ := by
  have hmul : (1 + d * A₁ * c) * (1 - d * c) = 1 := by
    calc (1 + d * A₁ * c) * (1 - d * c)
        = 1 - d * c + d * (A₁ * (1 - c * d)) * c := by noncomm_ring
      _ = 1 - d * c + d * 1 * c := by rw [hA1L]
      _ = 1 := by noncomm_ring
  calc 1 + d * A₁ * c = (1 + d * A₁ * c) * ((1 - d * c) * A₂) := by rw [hA2R, mul_one]
    _ = ((1 + d * A₁ * c) * (1 - d * c)) * A₂ := by rw [← mul_assoc]
    _ = A₂ := by rw [hmul, one_mul]

/-- Mixed Hessian, neutral para-Kähler metric, and symplectic 2-form generated by `Φ_para(X, Y)`. -/
def paraHessian (τ : B →+ R) (U δX δY : B) : R := τ (U * δX * U * δY)

def paraK (v : B × B) : B × B := (v.1, -v.2)

def paraMetric (τ : B →+ R) (U : B) (v₁ v₂ : B × B) : R :=
  paraHessian τ U v₁.1 v₂.2 + paraHessian τ U v₂.1 v₁.2

def paraSymp (τ : B →+ R) (U : B) (v₁ v₂ : B × B) : R :=
  paraHessian τ U v₁.1 v₂.2 - paraHessian τ U v₂.1 v₁.2

lemma paraK_involutive (v : B × B) : paraK (paraK v) = v := by
  cases v; simp [paraK]

lemma paraMetric_symm (τ : B →+ R) (U : B) (v₁ v₂ : B × B) :
    paraMetric τ U v₁ v₂ = paraMetric τ U v₂ v₁ := by
  unfold paraMetric; abel

lemma paraMetric_anti_isometry (τ : B →+ R) (U : B) (v₁ v₂ : B × B) :
    paraMetric τ U (paraK v₁) v₂ + paraMetric τ U v₁ (paraK v₂) = 0 := by
  unfold paraMetric paraHessian paraK
  simp only [mul_neg, map_neg]
  abel

lemma paraSymp_eq_metric_K (τ : B →+ R) (U : B) (v₁ v₂ : B × B) :
    paraSymp τ U v₁ v₂ = paraMetric τ U (paraK v₁) v₂ := by
  unfold paraSymp paraMetric paraHessian paraK
  simp only [mul_neg, map_neg]
  abel

lemma paraMetric_isotropic_plus (τ : B →+ R) (U : B) (δX₁ δX₂ : B) :
    paraMetric τ U (δX₁, 0) (δX₂, 0) = 0 := by
  simp [paraMetric, paraHessian]

lemma paraMetric_isotropic_minus (τ : B →+ R) (U : B) (δY₁ δY₂ : B) :
    paraMetric τ U (0, δY₁) (0, δY₂) = 0 := by
  simp [paraMetric, paraHessian]

/-- Cleared-`2` bare-ring Cayley gauge equivalence between `ncBallHessian` and `paraHessian`. -/
theorem cayley_ball_paraHessian_equiv_cleared (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    {X Y Xinv Yinv U δX δY : B}
    (hXL : Xinv * (1 + X) = 1) (hXR : (1 + X) * Xinv = 1)
    (hYL : Yinv * (1 + Y) = 1) (hYR : (1 + Y) * Yinv = 1) :
    ncBallHessian τ ((1 + Y) * U * (1 + X)) ((1 + X) * U * (1 + Y))
      (-(Xinv * δX * Xinv)) (-(Yinv * δY * Yinv)) = paraHessian τ U δX δY := by
  unfold ncBallHessian paraHessian
  have hprod : ((1 + Y) * U * (1 + X)) * (-(Xinv * δX * Xinv)) *
        ((1 + X) * U * (1 + Y)) * (-(Yinv * δY * Yinv)) =
      ((1 + Y) * (U * δX * U * δY)) * Yinv := by
    calc ((1 + Y) * U * (1 + X)) * (-(Xinv * δX * Xinv)) *
          ((1 + X) * U * (1 + Y)) * (-(Yinv * δY * Yinv))
        = (1 + Y) * U * ((1 + X) * Xinv) * δX * (Xinv * (1 + X)) * U *
            ((1 + Y) * Yinv) * δY * Yinv := by noncomm_ring
      _ = ((1 + Y) * (U * δX * U * δY)) * Yinv := by
            rw [hXR, hXL, hYR]; noncomm_ring
  rw [hprod, hcyc ((1 + Y) * (U * δX * U * δY)) Yinv]
  have hcancel : Yinv * ((1 + Y) * (U * δX * U * δY)) = U * δX * U * δY := by
    calc Yinv * ((1 + Y) * (U * δX * U * δY))
        = (Yinv * (1 + Y)) * (U * δX * U * δY) := by rw [← mul_assoc]
      _ = U * δX * U * δY := by rw [hYL, one_mul]
  rw [hcancel]

/--
**Cayley Gauge Equivalence & Differential Pushforward (`ncBallHessian = paraHessian`):**
With `c = Xinv * (1 - X)`, `d = (1 - Y) * Yinv`, `A₁ = (1 - c * d)⁻¹`, `A₂ = (1 - d * c)⁻¹`,
`U = (X + Y)⁻¹`, and `δc = cayleyLeftTangent Xinv δX`, `δd = cayleyRightTangent Yinv δY`,
every Cayley factor `(1 + X)`, `(1 + Y)`, and scalar `2` cancels identically over any `[Ring B]`.
-/
theorem cayley_ball_paraHessian_equiv (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    {X Y Xinv Yinv A₁ A₂ U δX δY : B}
    (hXL : Xinv * (1 + X) = 1) (hXR : (1 + X) * Xinv = 1)
    (hYL : Yinv * (1 + Y) = 1) (hYR : (1 + Y) * Yinv = 1)
    (hA1L : A₁ * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) = 1)
    (hA2L : A₂ * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) = 1)
    (hUR : (X + Y) * U = 1) :
    ncBallHessian τ A₁ A₂ (cayleyLeftTangent Xinv δX) (cayleyRightTangent Yinv δY) =
      paraHessian τ U δX δY := by
  have h1cd : (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * ((1 + Y) * U * (1 + X)) = 2 := by
    have hfac := cayley_potential_factor hXR hYL
    calc (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * ((1 + Y) * U * (1 + X))
        = (Xinv * ((1 + X) * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * (1 + Y))) *
            U * (1 + X) := by
            calc (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * ((1 + Y) * U * (1 + X))
                = (Xinv * (1 + X)) * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) *
                    ((1 + Y) * U * (1 + X)) := by rw [hXL, one_mul]
              _ = (Xinv * ((1 + X) * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * (1 + Y))) *
                    U * (1 + X) := by noncomm_ring
      _ = Xinv * (2 * (X + Y)) * U * (1 + X) := by rw [hfac]
      _ = Xinv * ((X + Y) * U + (X + Y) * U) * (1 + X) := by
            rw [two_mul]; simp only [mul_add, add_mul, mul_assoc]
      _ = Xinv * (1 + 1) * (1 + X) := by rw [hUR]
      _ = (Xinv * (1 + X)) + (Xinv * (1 + X)) := by
            simp only [mul_add, add_mul, mul_one]; abel
      _ = 2 := by rw [hXL, one_add_one_eq_two]
  have h2A1 : 2 * A₁ = (1 + Y) * U * (1 + X) := by
    calc 2 * A₁ = A₁ * 2 := by simp only [two_mul, mul_two]
      _ = A₁ * ((1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) * ((1 + Y) * U * (1 + X))) := by
            rw [h1cd]
      _ = (A₁ * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv))) * ((1 + Y) * U * (1 + X)) := by
            rw [← mul_assoc]
      _ = (1 + Y) * U * (1 + X) := by rw [hA1L, one_mul]
  have h1dc : (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * ((1 + X) * U * (1 + Y)) = 2 := by
    have hfac := cayley_potential_factor_swap hXL hXR hYL hYR
    calc (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * ((1 + X) * U * (1 + Y))
        = (Yinv * ((1 + Y) * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * (1 + X))) *
            U * (1 + Y) := by
            calc (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * ((1 + X) * U * (1 + Y))
                = (Yinv * (1 + Y)) * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) *
                    ((1 + X) * U * (1 + Y)) := by rw [hYL, one_mul]
              _ = (Yinv * ((1 + Y) * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * (1 + X))) *
                    U * (1 + Y) := by noncomm_ring
      _ = Yinv * (2 * (X + Y)) * U * (1 + Y) := by rw [hfac]
      _ = Yinv * ((X + Y) * U + (X + Y) * U) * (1 + Y) := by
            rw [two_mul]; simp only [mul_add, add_mul, mul_assoc]
      _ = Yinv * (1 + 1) * (1 + Y) := by rw [hUR]
      _ = (Yinv * (1 + Y)) + (Yinv * (1 + Y)) := by
            simp only [mul_add, add_mul, mul_one]; abel
      _ = 2 := by rw [hYL, one_add_one_eq_two]
  have h2A2 : 2 * A₂ = (1 + X) * U * (1 + Y) := by
    calc 2 * A₂ = A₂ * 2 := by simp only [two_mul, mul_two]
      _ = A₂ * ((1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) * ((1 + X) * U * (1 + Y))) := by
            rw [h1dc]
      _ = (A₂ * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X)))) * ((1 + X) * U * (1 + Y)) := by
            rw [← mul_assoc]
      _ = (1 + X) * U * (1 + Y) := by rw [hA2L, one_mul]
  have hrewrite :
      A₁ * cayleyLeftTangent Xinv δX * A₂ * cayleyRightTangent Yinv δY =
        ((1 + Y) * U * (1 + X)) * (-(Xinv * δX * Xinv)) *
          ((1 + X) * U * (1 + Y)) * (-(Yinv * δY * Yinv)) := by
    unfold cayleyLeftTangent cayleyRightTangent
    have h2_comm (a b : B) : a * (2 * b) = (2 * a) * b := by
      simp only [two_mul, mul_add, add_mul]
    calc A₁ * (-(2 * Xinv * δX * Xinv)) * A₂ * (-(2 * Yinv * δY * Yinv))
        = (A₁ * (2 * (Xinv * δX * Xinv))) * (A₂ * (2 * (Yinv * δY * Yinv))) := by
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = ((2 * A₁) * (Xinv * δX * Xinv)) * ((2 * A₂) * (Yinv * δY * Yinv)) := by
            rw [h2_comm A₁ (Xinv * δX * Xinv), h2_comm A₂ (Yinv * δY * Yinv)]
      _ = ((1 + Y) * U * (1 + X)) * (-(Xinv * δX * Xinv)) *
            ((1 + X) * U * (1 + Y)) * (-(Yinv * δY * Yinv)) := by
            rw [h2A1, h2A2]
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  have hmain := cayley_ball_paraHessian_equiv_cleared τ hcyc hXL hXR hYL hYR
    (U := U) (δX := δX) (δY := δY)
  unfold ncBallHessian at hmain ⊢
  rw [hrewrite]
  exact hmain

/-- Graph restriction `v ↦ (δX, δX)` kills `ω_Φ` and doubles `g_Φ` into the positive affine metric. -/
theorem paraSymp_diag_graph (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (U δX₁ δX₂ : B) :
    paraSymp τ U (δX₁, δX₁) (δX₂, δX₂) = 0 := by
  unfold paraSymp paraHessian
  have h : τ (U * δX₁ * U * δX₂) = τ (U * δX₂ * U * δX₁) := by
    calc τ (U * δX₁ * U * δX₂) = τ ((U * δX₁) * (U * δX₂)) := by noncomm_ring
      _ = τ ((U * δX₂) * (U * δX₁)) := hcyc _ _
      _ = τ (U * δX₂ * U * δX₁) := by noncomm_ring
  rw [h, sub_self]

theorem paraMetric_diag_graph (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (U δX₁ δX₂ : B) :
    paraMetric τ U (δX₁, δX₁) (δX₂, δX₂) = paraHessian τ U δX₁ δX₂ + paraHessian τ U δX₁ δX₂ := by
  unfold paraMetric paraHessian
  have h : τ (U * δX₂ * U * δX₁) = τ (U * δX₁ * U * δX₂) := by
    calc τ (U * δX₂ * U * δX₁) = τ ((U * δX₂) * (U * δX₁)) := by noncomm_ring
      _ = τ ((U * δX₁) * (U * δX₂)) := hcyc _ _
      _ = τ (U * δX₁ * U * δX₂) := by noncomm_ring
  rw [h]

section MöbiusParaKahlerInvariance

variable [StarRing B]

/--
**Exact `U(-iΩ; B)`-Invariance of the Noncommutative Para-Kähler Mixed Hessian:**
Every left/right holomorphic cocycle `J(M, X), J̃(M, X), J(M, Y), J̃(M, Y)` cancels identically.
-/
theorem paraHessian_moebius_invariant (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B)
    {X Y X' Y' U U' JXinv JTXinv JYinv JTYinv δX δY δX' δY' : B}
    (hLX : M.autJTilde X * X' = X * star M.A + star M.B₀)
    (hRY : Y' * M.autJ Y = M.A * Y + M.B₀)
    (hLY : M.autJTilde Y * Y' = Y * star M.A + star M.B₀)
    (hRX : X' * M.autJ X = M.A * X + M.B₀)
    (hUL : U * (X - Y) = 1)
    (hU'R : (X' - Y') * U' = 1)
    (hJXL : JXinv * M.autJ X = 1) (hJTXR : M.autJTilde X * JTXinv = 1)
    (hJYL : JYinv * M.autJ Y = 1) (hJTYR : M.autJTilde Y * JTYinv = 1)
    (hJYR : M.autJ Y * JYinv = 1)
    (hJXR : M.autJ X * JXinv = 1)
    (hdX : δX' = JTXinv * δX * JXinv)
    (hdY : δY' = JTYinv * δY * JYinv) :
    paraHessian τ U' δX' δY' = paraHessian τ U δX δY := by
  have hdiff1 : M.autJTilde X * (X' - Y') * M.autJ Y = X - Y :=
    M.moebius_sub_eq hLX hRY
  have hdiff2 : M.autJTilde Y * (X' - Y') * M.autJ X = X - Y := by
    have h := M.moebius_sub_eq hLY hRX
    calc M.autJTilde Y * (X' - Y') * M.autJ X
        = -(M.autJTilde Y * (Y' - X') * M.autJ X) := by noncomm_ring
      _ = -(Y - X) := by rw [h]
      _ = X - Y := by abel
  have hU'1 : U' = M.autJ Y * U * M.autJTilde X := by
    have hL : (M.autJ Y * U * M.autJTilde X) * (X' - Y') = 1 := by
      calc (M.autJ Y * U * M.autJTilde X) * (X' - Y')
          = M.autJ Y * U * (M.autJTilde X * (X' - Y')) * 1 := by noncomm_ring
        _ = M.autJ Y * U * (M.autJTilde X * (X' - Y')) * (M.autJ Y * JYinv) := by rw [hJYR]
        _ = M.autJ Y * U * (M.autJTilde X * (X' - Y') * M.autJ Y) * JYinv := by noncomm_ring
        _ = M.autJ Y * (U * (X - Y)) * JYinv := by rw [hdiff1]; noncomm_ring
        _ = M.autJ Y * JYinv := by rw [hUL, mul_one]
        _ = 1 := hJYR
    calc U' = ((M.autJ Y * U * M.autJTilde X) * (X' - Y')) * U' := by rw [hL, one_mul]
      _ = (M.autJ Y * U * M.autJTilde X) * ((X' - Y') * U') := by rw [mul_assoc]
      _ = M.autJ Y * U * M.autJTilde X := by rw [hU'R, mul_one]
  have hU'2 : U' = M.autJ X * U * M.autJTilde Y := by
    have hL : (M.autJ X * U * M.autJTilde Y) * (X' - Y') = 1 := by
      calc (M.autJ X * U * M.autJTilde Y) * (X' - Y')
          = M.autJ X * U * (M.autJTilde Y * (X' - Y')) * 1 := by noncomm_ring
        _ = M.autJ X * U * (M.autJTilde Y * (X' - Y')) * (M.autJ X * JXinv) := by rw [hJXR]
        _ = M.autJ X * U * (M.autJTilde Y * (X' - Y') * M.autJ X) * JXinv := by noncomm_ring
        _ = M.autJ X * (U * (X - Y)) * JXinv := by rw [hdiff2]; noncomm_ring
        _ = M.autJ X * JXinv := by rw [hUL, mul_one]
        _ = 1 := hJXR
    calc U' = ((M.autJ X * U * M.autJTilde Y) * (X' - Y')) * U' := by rw [hL, one_mul]
      _ = (M.autJ X * U * M.autJTilde Y) * ((X' - Y') * U') := by rw [mul_assoc]
      _ = M.autJ X * U * M.autJTilde Y := by rw [hU'R, mul_one]
  unfold paraHessian
  have hprod : U' * δX' * U' * δY' = M.autJ Y * (U * δX * U * δY) * JYinv := by
    calc U' * δX' * U' * δY'
        = (M.autJ Y * U * M.autJTilde X) * (JTXinv * δX * JXinv) *
            (M.autJ X * U * M.autJTilde Y) * (JTYinv * δY * JYinv) := by
            conv_lhs =>
              arg 1; arg 1; arg 1; rw [hU'1]
            conv_lhs =>
              arg 1; arg 2; rw [hU'2]
            rw [hdX, hdY]
      _ = M.autJ Y * U * (M.autJTilde X * JTXinv) * δX * (JXinv * M.autJ X) * U *
            (M.autJTilde Y * JTYinv) * δY * JYinv := by noncomm_ring
      _ = M.autJ Y * (U * δX * U * δY) * JYinv := by
            rw [hJTXR, hJXL, hJTYR]; noncomm_ring
  rw [hprod, hcyc (M.autJ Y * (U * δX * U * δY)) JYinv]
  have hcancel : JYinv * (M.autJ Y * (U * δX * U * δY)) = U * δX * U * δY := by
    calc JYinv * (M.autJ Y * (U * δX * U * δY))
        = (JYinv * M.autJ Y) * (U * δX * U * δY) := by noncomm_ring
      _ = U * δX * U * δY := by rw [hJYL, one_mul]
  rw [hcancel]

theorem paraMetric_moebius_invariant (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B)
    {X Y X' Y' U U' JXinv JTXinv JYinv JTYinv δX₁ δY₁ δX₂ δY₂ δX₁' δY₁' δX₂' δY₂' : B}
    (hLX : M.autJTilde X * X' = X * star M.A + star M.B₀)
    (hRY : Y' * M.autJ Y = M.A * Y + M.B₀)
    (hLY : M.autJTilde Y * Y' = Y * star M.A + star M.B₀)
    (hRX : X' * M.autJ X = M.A * X + M.B₀)
    (hUL : U * (X - Y) = 1)
    (hU'R : (X' - Y') * U' = 1)
    (hJXL : JXinv * M.autJ X = 1) (hJTXR : M.autJTilde X * JTXinv = 1)
    (hJYL : JYinv * M.autJ Y = 1) (hJTYR : M.autJTilde Y * JTYinv = 1)
    (hJYR : M.autJ Y * JYinv = 1)
    (hJXR : M.autJ X * JXinv = 1)
    (hdX₁ : δX₁' = JTXinv * δX₁ * JXinv) (hdY₁ : δY₁' = JTYinv * δY₁ * JYinv)
    (hdX₂ : δX₂' = JTXinv * δX₂ * JXinv) (hdY₂ : δY₂' = JTYinv * δY₂ * JYinv) :
    paraMetric τ U' (δX₁', δY₁') (δX₂', δY₂') = paraMetric τ U (δX₁, δY₁) (δX₂, δY₂) := by
  unfold paraMetric
  rw [paraHessian_moebius_invariant τ hcyc M hLX hRY hLY hRX hUL hU'R hJXL hJTXR hJYL hJTYR hJYR
      hJXR hdX₁ hdY₂,
    paraHessian_moebius_invariant τ hcyc M hLX hRY hLY hRX hUL hU'R hJXL hJTXR hJYL hJTYR hJYR
      hJXR hdX₂ hdY₁]

theorem paraSymp_moebius_invariant (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B)
    {X Y X' Y' U U' JXinv JTXinv JYinv JTYinv δX₁ δY₁ δX₂ δY₂ δX₁' δY₁' δX₂' δY₂' : B}
    (hLX : M.autJTilde X * X' = X * star M.A + star M.B₀)
    (hRY : Y' * M.autJ Y = M.A * Y + M.B₀)
    (hLY : M.autJTilde Y * Y' = Y * star M.A + star M.B₀)
    (hRX : X' * M.autJ X = M.A * X + M.B₀)
    (hUL : U * (X - Y) = 1)
    (hU'R : (X' - Y') * U' = 1)
    (hJXL : JXinv * M.autJ X = 1) (hJTXR : M.autJTilde X * JTXinv = 1)
    (hJYL : JYinv * M.autJ Y = 1) (hJTYR : M.autJTilde Y * JTYinv = 1)
    (hJYR : M.autJ Y * JYinv = 1)
    (hJXR : M.autJ X * JXinv = 1)
    (hdX₁ : δX₁' = JTXinv * δX₁ * JXinv) (hdY₁ : δY₁' = JTYinv * δY₁ * JYinv)
    (hdX₂ : δX₂' = JTXinv * δX₂ * JXinv) (hdY₂ : δY₂' = JTYinv * δY₂ * JYinv) :
    paraSymp τ U' (δX₁', δY₁') (δX₂', δY₂') = paraSymp τ U (δX₁, δY₁) (δX₂, δY₂) := by
  unfold paraSymp
  rw [paraHessian_moebius_invariant τ hcyc M hLX hRY hLY hRX hUL hU'R hJXL hJTXR hJYL hJTYR hJYR
      hJXR hdX₁ hdY₂,
    paraHessian_moebius_invariant τ hcyc M hLX hRY hLY hRX hUL hU'R hJXL hJTXR hJYL hJTYR hJYR
      hJXR hdX₂ hdY₁]

/-- **Conjugate Kähler–Bergman Slice (`v = (δc, δc⋆)`):** `ω` does NOT vanish identically
(`H(u, v) - H(v, u) ≠ 0` when `τ` separates non-self-adjoint imaginary parts). -/
theorem paraSymp_conj_slice (τ : B →+ R) (U δc₁ δc₂ : B) :
    paraSymp τ U (δc₁, star δc₁) (δc₂, star δc₂) =
      τ (U * δc₁ * U * star δc₂) - τ (U * δc₂ * U * star δc₁) := rfl

/--
**Hypothesis-Minimized `U(-iΩ; B)`-Invariance of the Para-Kähler Mixed Hessian:**
Synthesizes `JTXinv := M.A - X' * M.C` and `JTYinv := M.A - Y' * M.C` automatically via
`moebius_left_of_right` and `autJTilde_mul_sub_eq_one`.
-/
theorem paraHessian_moebius_invariant_of_right (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x)) (M : SymplecticBlock2 B)
    {X Y X' Y' U U' JXinv JYinv δX δY : B}
    (hRX : X' * M.autJ X = M.A * X + M.B₀)
    (hRY : Y' * M.autJ Y = M.A * Y + M.B₀)
    (hUL : U * (X - Y) = 1) (hU'R : (X' - Y') * U' = 1)
    (hJXL : JXinv * M.autJ X = 1) (hJXR : M.autJ X * JXinv = 1)
    (hJYL : JYinv * M.autJ Y = 1) (hJYR : M.autJ Y * JYinv = 1) :
    let JTXinv := M.A - X' * M.C
    let JTYinv := M.A - Y' * M.C
    let δX' := JTXinv * δX * JXinv
    let δY' := JTYinv * δY * JYinv
    paraHessian τ U' δX' δY' = paraHessian τ U δX δY :=
  paraHessian_moebius_invariant τ hcyc M
    (M.moebius_left_of_right hRX hJXR) hRY
    (M.moebius_left_of_right hRY hJYR) hRX
    hUL hU'R hJXL (M.autJTilde_mul_sub_eq_one hRX hJXR)
    hJYL (M.autJTilde_mul_sub_eq_one hRY hJYR)
    hJYR hJXR rfl rfl

/-- **Dual Left Imaginary Congruence (`J̃(M, W) (W' - W'⋆) J̃(M, W)⋆ = W - W⋆`):** -/
theorem moebius_im_congruence_tilde (M : SymplecticBlock2 B) {W W' : B}
    (hL : M.autJTilde W * W' = W * star M.A + star M.B₀) :
    M.autJTilde W * (W' - star W') * star (M.autJTilde W) = W - star W := by
  have hRstar : star W' * M.autJ (star W) = M.A * star W + M.B₀ := by
    have h := congrArg star hL
    simpa [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_mul, star_add] using h
  have hJ : M.autJ (star W) = star (M.autJTilde W) := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_add, star_mul]
  have h := M.moebius_sub_eq hL hRstar
  rwa [hJ] at h

/--
**Determinant-Free, Inverse-Free Noncommutative Operator Petersson Pairing:**
`τ (im2 I W * F₁ * im2 I W * star F₂)`, well-defined when `dim B = ∞` without `det (Im W)`.
-/
def operatorPetersson (τ : B →+ R) (I W F₁ F₂ : B) : R :=
  τ (SymplecticBlock2.im2 I W * F₁ * SymplecticBlock2.im2 I W * star F₂)

theorem operatorPetersson_invariant (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B) {I W W' : B} (F₁ F₂ : B)
    (hI_star : star I = -I)
    (hIJ : I * M.autJ W = M.autJ W * I)
    (hIJT : I * M.autJTilde W = M.autJTilde W * I)
    (hR : W' * M.autJ W = M.A * W + M.B₀)
    (hL : M.autJTilde W * W' = W * star M.A + star M.B₀) :
    operatorPetersson τ I W' (M.slashWeight2 W F₁) (M.slashWeight2 W F₂) =
      operatorPetersson τ I W F₁ F₂ := by
  have hRight : star (M.autJ W) * SymplecticBlock2.im2 I W' * M.autJ W =
      SymplecticBlock2.im2 I W :=
    M.moebius_im2_central hI_star hIJ hR
  have hLeft : M.autJTilde W * SymplecticBlock2.im2 I W' * star (M.autJTilde W) =
      SymplecticBlock2.im2 I W := by
    unfold SymplecticBlock2.im2
    have hneg : M.autJTilde W * (-I) = (-I) * M.autJTilde W := by
      calc M.autJTilde W * (-I) = -(M.autJTilde W * I) := by noncomm_ring
        _ = -(I * M.autJTilde W) := by rw [hIJT]
        _ = (-I) * M.autJTilde W := by noncomm_ring
    calc M.autJTilde W * ((-I) * (W' - star W')) * star (M.autJTilde W)
        = (M.autJTilde W * (-I)) * (W' - star W') * star (M.autJTilde W) := by noncomm_ring
      _ = (-I) * (M.autJTilde W * (W' - star W') * star (M.autJTilde W)) := by
            rw [hneg]; noncomm_ring
      _ = (-I) * (W - star W) := by rw [moebius_im_congruence_tilde M hL]
  unfold operatorPetersson SymplecticBlock2.slashWeight2
  calc τ (SymplecticBlock2.im2 I W' * (M.autJ W * F₁ * M.autJTilde W) *
          SymplecticBlock2.im2 I W' * star (M.autJ W * F₂ * M.autJTilde W))
      = τ ((SymplecticBlock2.im2 I W' * (M.autJ W * F₁ * M.autJTilde W) *
          SymplecticBlock2.im2 I W' * (star (M.autJTilde W) * star F₂)) * star (M.autJ W)) := by
          congr 1; simp only [star_mul]; noncomm_ring
    _ = τ (star (M.autJ W) * (SymplecticBlock2.im2 I W' * (M.autJ W * F₁ * M.autJTilde W) *
          SymplecticBlock2.im2 I W' * (star (M.autJTilde W) * star F₂))) := hcyc _ _
    _ = τ ((star (M.autJ W) * SymplecticBlock2.im2 I W' * M.autJ W) * F₁ *
          (M.autJTilde W * SymplecticBlock2.im2 I W' * star (M.autJTilde W)) * star F₂) := by
          congr 1; noncomm_ring
    _ = τ (SymplecticBlock2.im2 I W * F₁ * SymplecticBlock2.im2 I W * star F₂) := by
          rw [hRight, hLeft]

/-- Direct half-space identification: `operatorPetersson` equals `paraHessian` evaluated at
`U = im2 I W` on `(F₁, star F₂)`. -/
theorem operatorPetersson_eq_paraHessian_im2 (τ : B →+ R) (I W F₁ F₂ : B) :
    operatorPetersson τ I W F₁ F₂ = paraHessian τ (SymplecticBlock2.im2 I W) F₁ (star F₂) :=
  rfl

/-- Diagonal tangent specialization of `operatorPetersson_eq_paraHessian_im2`. -/
theorem operatorPetersson_diag_eq_paraHessian (τ : B →+ R) (I W δW : B) :
    operatorPetersson τ I W δW δW = paraHessian τ (SymplecticBlock2.im2 I W) δW (star δW) :=
  rfl

/-- Resolvent bridge at `U * (W - star W) = 1`, `(W - star W) * U = 1`: under local commutation
`I * (W - star W) = (W - star W) * I` and `I * F₁ = F₁ * I` (without assuming global commutativity
of `I`), `operatorPetersson τ I W F₁ F₂` equals `-paraHessian τ U` on the pushed-forward tangents
`((W - star W) * F₁ * (W - star W))` and `star ((W - star W) * F₂ * (W - star W))`. -/
theorem paraHessian_resolvent_eq_neg_operatorPetersson (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    {I W U F₁ F₂ : B}
    (hUL : U * (W - star W) = 1) (hUR : (W - star W) * U = 1)
    (hII : I * I = -1)
    (hIW : I * (W - star W) = (W - star W) * I)
    (hIF₁ : I * F₁ = F₁ * I) :
    operatorPetersson τ I W F₁ F₂ =
      -paraHessian τ U ((W - star W) * F₁ * (W - star W))
        (star ((W - star W) * F₂ * (W - star W))) := by
  have hstar_diff : star (W - star W) = -(W - star W) := by
    simp only [star_sub, star_star]; abel
  have hstar_push : star ((W - star W) * F₂ * (W - star W)) =
      (W - star W) * star F₂ * (W - star W) := by
    simp only [star_mul, hstar_diff]
    noncomm_ring
  have hpara : paraHessian τ U ((W - star W) * F₁ * (W - star W))
        (star ((W - star W) * F₂ * (W - star W))) =
      τ ((W - star W) * F₁ * (W - star W) * star F₂) := by
    unfold paraHessian
    rw [hstar_push]
    calc τ (U * ((W - star W) * F₁ * (W - star W)) * U *
            ((W - star W) * star F₂ * (W - star W)))
        = τ ((U * (W - star W)) * F₁ * ((W - star W) * U) *
            ((W - star W) * star F₂ * (W - star W))) := by
            congr 1; noncomm_ring
      _ = τ ((F₁ * (W - star W) * star F₂) * (W - star W)) := by
            rw [hUL, hUR]; congr 1; noncomm_ring
      _ = τ ((W - star W) * (F₁ * (W - star W) * star F₂)) := hcyc _ _
      _ = τ ((W - star W) * F₁ * (W - star W) * star F₂) := by
            congr 1; noncomm_ring
  rw [hpara]
  unfold operatorPetersson SymplecticBlock2.im2
  have him : (-I) * (W - star W) * F₁ * (-I) = -((W - star W) * F₁) := by
    calc (-I) * (W - star W) * F₁ * (-I)
        = (-(I * (W - star W))) * F₁ * (-I) := by noncomm_ring
      _ = (-((W - star W) * I)) * F₁ * (-I) := by rw [hIW]
      _ = (W - star W) * (I * F₁) * I := by noncomm_ring
      _ = (W - star W) * (F₁ * I) * I := by rw [hIF₁]
      _ = (W - star W) * F₁ * (I * I) := by noncomm_ring
      _ = (W - star W) * F₁ * (-1) := by rw [hII]
      _ = -((W - star W) * F₁) := by noncomm_ring
  calc τ ((-I) * (W - star W) * F₁ * ((-I) * (W - star W)) * star F₂)
      = τ (((-I) * (W - star W) * F₁ * (-I)) * (W - star W) * star F₂) := by
          congr 1; noncomm_ring
    _ = τ (-((W - star W) * F₁ * (W - star W) * star F₂)) := by
          rw [him]; congr 1; noncomm_ring
    _ = -τ ((W - star W) * F₁ * (W - star W) * star F₂) := map_neg _ _

/-- **Cayley `(X, X⋆)` to Siegel `W = I * X` Map:**
Under `I * I = -1`, `star I = -I`, and local `I * X = X * I`, the half-space element `W = I * X`
satisfies `W - W⋆ = I * (X + X⋆)` and `im2 I W = X + X⋆`. -/
theorem siegel_of_cayley_im2 {I X : B}
    (hII : I * I = -1) (hI_star : star I = -I) (hIX : I * X = X * I) :
    let W := I * X
    W - star W = I * (X + star X) ∧ SymplecticBlock2.im2 I W = X + star X := by
  intro W
  have hIXstar : star X * I = I * star X := by
    have h := congrArg star hIX
    simp only [star_mul, hI_star] at h
    calc star X * I = -(star X * (-I)) := by noncomm_ring
      _ = -((-I) * star X) := by rw [h]
      _ = I * star X := by noncomm_ring
  have hsub : W - star W = I * (X + star X) := by
    dsimp only [W]
    rw [star_mul, hI_star]
    calc I * X - star X * (-I) = I * X + star X * I := by noncomm_ring
      _ = I * X + I * star X := by rw [hIXstar]
      _ = I * (X + star X) := by noncomm_ring
  refine ⟨hsub, ?_⟩
  unfold SymplecticBlock2.im2
  rw [hsub]
  calc (-I) * (I * (X + star X)) = (-(I * I)) * (X + star X) := by noncomm_ring
    _ = (-(-1)) * (X + star X) := by rw [hII]
    _ = X + star X := by noncomm_ring

/-- Direct bridge from `cayley_potential_factor` (`X + X⋆` slice) to `operatorPetersson τ I (I * X)`. -/
theorem operatorPetersson_cayley_slice2 (τ : B →+ R) {I X Xinv : B}
    (hII : I * I = -1) (hI_star : star I = -I) (hIX : I * X = X * I)
    (hXR : (1 + X) * Xinv = 1) (F₁ F₂ : B) :
    operatorPetersson τ I (I * X) F₁ F₂ = paraHessian τ (X + star X) F₁ (star F₂) ∧
      (let c := Xinv * (1 - X)
       (1 + X) * (1 - c * star c) * (1 + star X) = 2 * SymplecticBlock2.im2 I (I * X)) := by
  have him := (siegel_of_cayley_im2 hII hI_star hIX).2
  constructor
  · rw [operatorPetersson_eq_paraHessian_im2, him]
  · intro c
    have hYL : star Xinv * (1 + star X) = 1 := by
      have h := congrArg star hXR
      simpa [star_mul, star_add, star_one] using h
    have hfac := cayley_potential_factor (X := X) (Y := star X) (Xinv := Xinv)
      (Yinv := star Xinv) hXR hYL
    have hcd : (1 - star X) * star Xinv = star c := by
      dsimp only [c]
      simp only [star_mul, star_sub, star_one]
    dsimp only at hfac
    rw [hcd] at hfac
    rw [him]
    exact hfac

/--
**Deducing Operator Petersson Modular Invariance from `paraHessian_moebius_invariant`:**
Using only the per-morphism commutation hypotheses `hIJ : I * M.autJ W = M.autJ W * I` and
`hIJT : I * M.autJTilde W = M.autJTilde W * I` (without assuming global `∀ x, Commute I x`),
`operatorPetersson_invariant` follows directly from `paraHessian_moebius_invariant` on the
half-space conjugate pair `(X, Y) = (W, star W)`.
-/
theorem petersson_from_paraHessian_moebius_invariant (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (M : SymplecticBlock2 B) {I W W' U U' JXinv JTXinv : B} (F₁ F₂ : B)
    (hI_star : star I = -I)
    (hIJ : I * M.autJ W = M.autJ W * I)
    (hIJT : I * M.autJTilde W = M.autJTilde W * I)
    (hR : W' * M.autJ W = M.A * W + M.B₀)
    (hL : M.autJTilde W * W' = W * star M.A + star M.B₀)
    (hUL : U * (W - star W) = 1)
    (hU'L : U' * (W' - star W') = 1) (hU'R : (W' - star W') * U' = 1)
    (hJXL : JXinv * M.autJ W = 1) (hJXR : M.autJ W * JXinv = 1)
    (hJTXL : JTXinv * M.autJTilde W = 1) (hJTXR : M.autJTilde W * JTXinv = 1) :
    operatorPetersson τ I W' (M.slashWeight2 W F₁) (M.slashWeight2 W F₂) =
      operatorPetersson τ I W F₁ F₂ := by
  have hLXstar : M.autJTilde (star W) * star W' = star W * star M.A + star M.B₀ := by
    have h := congrArg star hR
    simpa [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_mul, star_add] using h
  have hRYstar : star W' * M.autJ (star W) = M.A * star W + M.B₀ := by
    have h := congrArg star hL
    simpa [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_mul, star_add] using h
  have hJ_star : M.autJ (star W) = star (M.autJTilde W) := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_add, star_mul]
  have hJT_star : M.autJTilde (star W) = star (M.autJ W) := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.autJTilde, star_add, star_mul]
  have hJYL : star JTXinv * M.autJ (star W) = 1 := by
    rw [hJ_star, ← star_mul, hJTXR, star_one]
  have hJYR : M.autJ (star W) * star JTXinv = 1 := by
    rw [hJ_star, ← star_mul, hJTXL, star_one]
  have hJTYR : M.autJTilde (star W) * star JXinv = 1 := by
    rw [hJT_star, ← star_mul, hJXL, star_one]
  have hRight : star (M.autJ W) * SymplecticBlock2.im2 I W' * M.autJ W =
      SymplecticBlock2.im2 I W :=
    M.moebius_im2_central hI_star hIJ hR
  have hLeft : M.autJTilde W * SymplecticBlock2.im2 I W' * star (M.autJTilde W) =
      SymplecticBlock2.im2 I W := by
    unfold SymplecticBlock2.im2
    have hneg : M.autJTilde W * (-I) = (-I) * M.autJTilde W := by
      calc M.autJTilde W * (-I) = -(M.autJTilde W * I) := by noncomm_ring
        _ = -(I * M.autJTilde W) := by rw [hIJT]
        _ = (-I) * M.autJTilde W := by noncomm_ring
    calc M.autJTilde W * ((-I) * (W' - star W')) * star (M.autJTilde W)
        = (M.autJTilde W * (-I)) * (W' - star W') * star (M.autJTilde W) := by noncomm_ring
      _ = (-I) * (M.autJTilde W * (W' - star W') * star (M.autJTilde W)) := by
            rw [hneg]; noncomm_ring
      _ = (-I) * (W - star W) := by rw [moebius_im_congruence_tilde M hL]
  have him_right : star (M.autJ W) * SymplecticBlock2.im2 I W' =
      SymplecticBlock2.im2 I W * JXinv := by
    calc star (M.autJ W) * SymplecticBlock2.im2 I W'
        = (star (M.autJ W) * SymplecticBlock2.im2 I W') * (M.autJ W * JXinv) := by
            rw [hJXR, mul_one]
      _ = (star (M.autJ W) * SymplecticBlock2.im2 I W' * M.autJ W) * JXinv := by noncomm_ring
      _ = SymplecticBlock2.im2 I W * JXinv := by rw [hRight]
  have him_left : SymplecticBlock2.im2 I W' * star (M.autJTilde W) =
      JTXinv * SymplecticBlock2.im2 I W := by
    calc SymplecticBlock2.im2 I W' * star (M.autJTilde W)
        = (JTXinv * M.autJTilde W) * (SymplecticBlock2.im2 I W' * star (M.autJTilde W)) := by
            rw [hJTXL, one_mul]
      _ = JTXinv * (M.autJTilde W * SymplecticBlock2.im2 I W' * star (M.autJTilde W)) := by
            noncomm_ring
      _ = JTXinv * SymplecticBlock2.im2 I W := by rw [hLeft]
  have hW'sub1 : W' - star W' = JTXinv * (W - star W) * star JTXinv := by
    calc W' - star W'
        = (JTXinv * M.autJTilde W) * (W' - star W') * (star (M.autJTilde W) * star JTXinv) := by
            rw [hJTXL, one_mul, ← star_mul, hJTXL, star_one, mul_one]
      _ = JTXinv * (M.autJTilde W * (W' - star W') * star (M.autJTilde W)) * star JTXinv := by
            noncomm_ring
      _ = JTXinv * (W - star W) * star JTXinv := by rw [moebius_im_congruence_tilde M hL]
  have hW'sub2 : W' - star W' = star JXinv * (W - star W) * JXinv := by
    calc W' - star W'
        = (star JXinv * star (M.autJ W)) * (W' - star W') * (M.autJ W * JXinv) := by
            rw [← star_mul]; simp only [hJXR, star_one, one_mul, mul_one]
      _ = star JXinv * (star (M.autJ W) * (W' - star W') * M.autJ W) * JXinv := by
            noncomm_ring
      _ = star JXinv * (W - star W) * JXinv := by rw [M.moebius_im_congruence hR]
  let δX := (W - star W) * star F₂ * SymplecticBlock2.im2 I W
  let δY := (W - star W) * F₁ * SymplecticBlock2.im2 I W
  let δX' := (W' - star W') * star (M.slashWeight2 W F₂) * SymplecticBlock2.im2 I W'
  let δY' := (W' - star W') * M.slashWeight2 W F₁ * SymplecticBlock2.im2 I W'
  have hdX : δX' = JTXinv * δX * JXinv := by
    dsimp only [δX', δX, SymplecticBlock2.slashWeight2]
    rw [star_mul, star_mul]
    calc (W' - star W') * (star (M.autJTilde W) * (star F₂ * star (M.autJ W))) *
          SymplecticBlock2.im2 I W'
        = (JTXinv * (W - star W) * star JTXinv) *
            (star (M.autJTilde W) * (star F₂ * star (M.autJ W))) *
            SymplecticBlock2.im2 I W' := by rw [hW'sub1]
      _ = JTXinv * (W - star W) * (star JTXinv * star (M.autJTilde W)) * star F₂ *
            (star (M.autJ W) * SymplecticBlock2.im2 I W') := by noncomm_ring
      _ = JTXinv * (W - star W) * 1 * star F₂ * (SymplecticBlock2.im2 I W * JXinv) := by
            rw [← star_mul, hJTXR, star_one, him_right]
      _ = JTXinv * ((W - star W) * star F₂ * SymplecticBlock2.im2 I W) * JXinv := by
            noncomm_ring
  have hdY : δY' = star JXinv * δY * star JTXinv := by
    dsimp only [δY', δY, SymplecticBlock2.slashWeight2]
    calc (W' - star W') * (M.autJ W * F₁ * M.autJTilde W) * SymplecticBlock2.im2 I W'
        = (star JXinv * (W - star W) * JXinv) * (M.autJ W * F₁ * M.autJTilde W) *
            SymplecticBlock2.im2 I W' := by rw [hW'sub2]
      _ = star JXinv * (W - star W) * (JXinv * M.autJ W) * F₁ *
            (M.autJTilde W * SymplecticBlock2.im2 I W') := by noncomm_ring
      _ = star JXinv * (W - star W) * 1 * F₁ * (SymplecticBlock2.im2 I W * star JTXinv) := by
            have him_left2 : M.autJTilde W * SymplecticBlock2.im2 I W' =
                SymplecticBlock2.im2 I W * star JTXinv := by
              calc M.autJTilde W * SymplecticBlock2.im2 I W'
                  = (M.autJTilde W * SymplecticBlock2.im2 I W') *
                      (star (M.autJTilde W) * star JTXinv) := by
                      rw [← star_mul, hJTXL, star_one, mul_one]
                _ = (M.autJTilde W * SymplecticBlock2.im2 I W' * star (M.autJTilde W)) *
                      star JTXinv := by noncomm_ring
                _ = SymplecticBlock2.im2 I W * star JTXinv := by rw [hLeft]
            rw [hJXL, him_left2]
      _ = star JXinv * ((W - star W) * F₁ * SymplecticBlock2.im2 I W) * star JTXinv := by
            noncomm_ring
  have hpara := paraHessian_moebius_invariant τ hcyc M
    (X := W) (Y := star W) (X' := W') (Y' := star W')
    (U := U) (U' := U') (JXinv := JXinv) (JTXinv := JTXinv)
    (JYinv := star JTXinv) (JTYinv := star JXinv)
    (δX := δX) (δY := δY) (δX' := δX') (δY' := δY')
    hL hRYstar hLXstar hR hUL hU'R hJXL hJTXR hJYL hJTYR hJYR hJXR hdX hdY
  have hLHS : paraHessian τ U' δX' δY' =
      operatorPetersson τ I W' (M.slashWeight2 W F₁) (M.slashWeight2 W F₂) := by
    unfold paraHessian operatorPetersson
    dsimp only [δX', δY']
    calc τ (U' * ((W' - star W') * star (M.slashWeight2 W F₂) * SymplecticBlock2.im2 I W') *
            U' * ((W' - star W') * M.slashWeight2 W F₁ * SymplecticBlock2.im2 I W'))
        = τ ((U' * (W' - star W')) * star (M.slashWeight2 W F₂) * SymplecticBlock2.im2 I W' *
            ((U' * (W' - star W')) * M.slashWeight2 W F₁ * SymplecticBlock2.im2 I W')) := by
            congr 1; noncomm_ring
      _ = τ (star (M.slashWeight2 W F₂) * (SymplecticBlock2.im2 I W' *
            M.slashWeight2 W F₁ * SymplecticBlock2.im2 I W')) := by
            rw [hU'L]; congr 1; noncomm_ring
      _ = τ ((SymplecticBlock2.im2 I W' * M.slashWeight2 W F₁ * SymplecticBlock2.im2 I W') *
            star (M.slashWeight2 W F₂)) := hcyc _ _
  have hRHS : paraHessian τ U δX δY = operatorPetersson τ I W F₁ F₂ := by
    unfold paraHessian operatorPetersson
    dsimp only [δX, δY]
    calc τ (U * ((W - star W) * star F₂ * SymplecticBlock2.im2 I W) *
            U * ((W - star W) * F₁ * SymplecticBlock2.im2 I W))
        = τ ((U * (W - star W)) * star F₂ * SymplecticBlock2.im2 I W *
            ((U * (W - star W)) * F₁ * SymplecticBlock2.im2 I W)) := by
            congr 1; noncomm_ring
      _ = τ (star F₂ * (SymplecticBlock2.im2 I W * F₁ * SymplecticBlock2.im2 I W)) := by
            rw [hUL]; congr 1; noncomm_ring
      _ = τ ((SymplecticBlock2.im2 I W * F₁ * SymplecticBlock2.im2 I W) * star F₂) :=
            hcyc _ _
  rw [← hLHS, ← hRHS]
  exact hpara

/-- **Slice 2 Noncommutative Criterion:** under cyclic `τ` and skew-adjoint `I` (`star I = -I`),
`paraSymp` on `(e, star e)` and `(I * e, star (I * e))` evaluates to `-(2 : ℤ) • τ (I * (e * star e))`. -/
theorem paraSymp_conj_slice_skew_witness (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    {I : B} (hI : star I = -I) (e : B) :
    paraSymp τ 1 (e, star e) (I * e, star (I * e)) = -((2 : ℤ) • τ (I * (e * star e))) := by
  unfold paraSymp paraHessian
  simp only [one_mul, mul_one, star_mul, hI]
  have h1 : τ (e * (star e * (-I))) = -τ (I * (e * star e)) := by
    calc τ (e * (star e * (-I))) = τ ((e * star e) * (-I)) := by congr 1; noncomm_ring
      _ = τ ((-I) * (e * star e)) := hcyc _ _
      _ = -τ (I * (e * star e)) := by
            have hneg : (-I) * (e * star e) = -(I * (e * star e)) := by noncomm_ring
            rw [hneg, map_neg]
  have h2 : τ ((I * e) * star e) = τ (I * (e * star e)) := by
    congr 1; noncomm_ring
  rw [h1, h2, two_zsmul]
  abel

/-- **Slice 3 (Quillen / Fubini–Study Sign-Flipped Denominator):**
Replacing `d = +star c` by `d = -star c` flips `(1 - c * d)` to `(1 + c * star c)`, turns the
Cayley factor `(1 + X) * (1 + c * star c) * (1 + star X)` into the elliptic Quillen potential
`2 * (1 + X * star X)`, and negates `paraMetric` and `paraSymp` on `(u, -star u)` relative to
`(u, star u)`. -/
theorem cayley_quillen_sign_flip (τ : B →+ R) (U : B) (c u v : B) :
    (1 - c * (-star c) = 1 + c * star c ∧ 1 - (-star c) * c = 1 + star c * c) ∧
      paraMetric τ U (u, -star u) (v, -star v) = -paraMetric τ U (u, star u) (v, star v) ∧
      paraSymp τ U (u, -star u) (v, -star v) = -paraSymp τ U (u, star u) (v, star v) := by
  refine ⟨⟨by noncomm_ring, by noncomm_ring⟩, ?_, ?_⟩
  · unfold paraMetric paraHessian
    simp only [mul_neg, map_neg]
    abel
  · unfold paraSymp paraHessian
    simp only [mul_neg, map_neg]
    abel

/-- Elliptic Cayley factorization for Slice 3 (`d = -star c`):
`(1 + X) * (1 + c * star c) * (1 + star X) = 2 * (1 + X * star X)`. -/
theorem cayley_quillen_potential_factor {X Xinv : B} (hXR : (1 + X) * Xinv = 1) :
    let c := Xinv * (1 - X)
    (1 + X) * (1 + c * star c) * (1 + star X) = 2 * (1 + X * star X) := by
  intro c
  have hXL : star Xinv * (1 + star X) = 1 := by
    have h := congrArg star hXR
    simpa [star_mul, star_add, star_one] using h
  calc (1 + X) * (1 + (Xinv * (1 - X)) * star (Xinv * (1 - X))) * (1 + star X)
      = (1 + X) * (1 + star X) +
          ((1 + X) * Xinv) * (1 - X) * (1 - star X) * (star Xinv * (1 + star X)) := by
          simp only [star_mul, star_sub, star_one]; noncomm_ring
    _ = (1 + X) * (1 + star X) + 1 * (1 - X) * (1 - star X) * 1 := by rw [hXR, hXL]
    _ = 2 * (1 + X * star X) := by noncomm_ring

/-- **Three-Slice Separation Theorem over `[Ring B] [StarRing B]`:**
1. Slice 1 (Real Fisher–Rao diagonal graph): `paraSymp = 0` and `paraMetric` doubles `paraHessian`.
2. Slice 2 (Hyperbolic Kähler–Bergman `d = +star c`): `paraSymp` evaluates to `-(2 : ℤ) • τ (I * (e * star e))`.
3. Slice 3 (Elliptic Quillen `d = -star c`): denominator flips to `1 + c * star c` and `paraSymp` negates. -/
theorem three_slice_separation (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (U δX₁ δX₂ c u v : B) {I : B} (hI : star I = -I) (e : B) :
    (paraSymp τ U (δX₁, δX₁) (δX₂, δX₂) = 0 ∧
      paraMetric τ U (δX₁, δX₁) (δX₂, δX₂) =
        paraHessian τ U δX₁ δX₂ + paraHessian τ U δX₁ δX₂) ∧
    (paraSymp τ 1 (e, star e) (I * e, star (I * e)) =
      -((2 : ℤ) • τ (I * (e * star e)))) ∧
    (1 - c * (-star c) = 1 + c * star c ∧
      paraSymp τ U (u, -star u) (v, -star v) = -paraSymp τ U (u, star u) (v, star v)) :=
  ⟨⟨paraSymp_diag_graph τ hcyc U δX₁ δX₂, paraMetric_diag_graph τ hcyc U δX₁ δX₂⟩,
   paraSymp_conj_slice_skew_witness τ hcyc hI e,
   (cayley_quillen_sign_flip τ U c u v).1.1,
   (cayley_quillen_sign_flip τ U c u v).2.2⟩

end MöbiusParaKahlerInvariance

end ParaKahlerPotentialBridge

end InfoGeometry.ModularForms.OperatorSiegel

end
