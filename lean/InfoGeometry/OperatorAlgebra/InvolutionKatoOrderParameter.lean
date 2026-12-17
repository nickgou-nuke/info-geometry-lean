/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unified ℤ₂ Involution Kato Order Parameter & Grade-`+1` Parabolic Closure

This module connects the operator-algebraic two-projection / Halmos–Kato spine with all five
`ℤ₂` parity and chirality involutions appearing across `InfoGeometry` and nuclear structure:

1. **General Ring-Involution Kato Order Parameter (`katoInvolutionUpsilon`)**:
   Works uniformly for *both* linear involutions `x ↦ σ * x * σ` (Clifford chirality `Γ`,
   number parities `Γ_p, Γ_n`, spatial parity `Π`) and antiunitary/conjugate-linear
   involutions (3D nuclear chirality `χ = T R_2(π)`), since both preserve ring addition and
   multiplication (`φ : A →+* A`, `φ (φ x) = x`).
   - `katoInvolutionUpsilon_eq_one_sub_sq`: `Υ_φ(R) = 1 - (R - φ R)²` on idempotents `R² = R`.
   - `katoInvolutionUpsilon_invariant`: `φ (Υ_φ(R)) = Υ_φ(R)`.
   - `katoInvolutionUpsilon_comm_left`: `R * Υ_φ(R) = Υ_φ(R) * R`.
   - `katoInvolutionUpsilon_eq_one_of_fixed` / `_eq_zero_of_complement`: unbroken symmetry (`Υ = 1`)
     vs. orthogonal horizon twin (`Υ = 0`).
2. **Linear Conjugation Specialization (`conjInvolution`)**:
   Packages `x ↦ σ * x * σ` for any `σ² = 1` as a `RingHom` involution, recovering
   `katoConjUpsilon_eq_one_of_comm` whenever `σ * R = R * σ`.
3. **Nuclear `fp + 0g_{9/2}` Even-`A` Spatial Parity = Intruder Clifford Chirality**:
   - `even_total_parity_eq_intruder_chirality`: when `n_fp + n_g92 = A` and `Even A`,
     `(-1 : ℤ) ^ n_fp = (-1 : ℤ) ^ n_g92`.
   - `odd_intruder_flips_parity`: promoting an odd number of nucleons into `0g_{9/2}` flips
     total parity `(-1 : ℤ) ^ n_fp = -1`.
4. **5-Graded `[𝔤₊₁, 𝔤₊₁] ⊆ 𝔤₊₂` Bracket Closure (`grade5_mul_one_one`)**:
   Over any 3-part Peirce partition `P : PeircePartition A (Fin 3)`, the product and
   anticommutator `{X, Y} = X * Y + Y * X` of two grade-`+1` operators lie strictly in grade `+2`,
   algebraically modeling `{Q, Q̄} ⊆ P_μ` in the Kantor–Tanaka / Super-Poincaré parabolic
   subalgebra `𝔤₀ ⊕ 𝔤₊₁ ⊕ 𝔤₊₂`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.InvolutionKatoOrderParameter

open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

section GeneralRingInvolution

variable {A : Type*} [Ring A]

/-- Kato central two-projection order parameter for any `ℤ₂` ring involution `φ : A →+* A`:
    `Υ_φ(R) = (R + φ R - 1)²`. -/
def katoInvolutionUpsilon (φ : A →+* A) (R : A) : A :=
  (R + φ R - 1) * (R + φ R - 1)

/-- For any idempotent `R² = R` and ring involution `φ`, `Υ_φ(R) = 1 - (R - φ R)²`. -/
theorem katoInvolutionUpsilon_eq_one_sub_sq (φ : A →+* A) (R : A) (hR : R * R = R) :
    katoInvolutionUpsilon φ R = 1 - (R - φ R) * (R - φ R) := by
  have hφR : φ R * φ R = φ R := by
    rw [← map_mul, hR]
  unfold katoInvolutionUpsilon
  calc
    (R + φ R - 1) * (R + φ R - 1)
        = (R * R + φ R * φ R) + R * φ R + φ R * R - 2 * R - 2 * φ R + 1 := by noncomm_ring
    _ = (R + φ R) + R * φ R + φ R * R - 2 * R - 2 * φ R + 1 := by rw [hR, hφR]
    _ = 1 - (R + φ R - R * φ R - φ R * R) := by noncomm_ring
    _ = 1 - (R * R + φ R * φ R - R * φ R - φ R * R) := by rw [hR, hφR]
    _ = 1 - (R - φ R) * (R - φ R) := by noncomm_ring

/-- `katoInvolutionUpsilon φ R` is strictly invariant under `φ` when `φ (φ x) = x`. -/
theorem katoInvolutionUpsilon_invariant (φ : A →+* A)
    (hφ : ∀ x : A, φ (φ x) = x) (R : A) :
    φ (katoInvolutionUpsilon φ R) = katoInvolutionUpsilon φ R := by
  unfold katoInvolutionUpsilon
  simp only [map_mul, map_sub, map_add, map_one, hφ]
  rw [add_comm (φ R) R]

/-- `katoInvolutionUpsilon φ R` commutes with `R` whenever `R² = R` (centrality). -/
theorem katoInvolutionUpsilon_comm_left (φ : A →+* A) (R : A) (hR : R * R = R) :
    R * katoInvolutionUpsilon φ R = katoInvolutionUpsilon φ R * R := by
  rw [katoInvolutionUpsilon_eq_one_sub_sq φ R hR]
  have hφR : φ R * φ R = φ R := by rw [← map_mul, hR]
  have hlhs : R * ((R - φ R) * (R - φ R)) = R - R * φ R * R := by
    calc
      R * ((R - φ R) * (R - φ R))
          = R * (R * R - R * φ R - φ R * R + φ R * φ R) := by noncomm_ring
      _ = R * (R - R * φ R - φ R * R + φ R) := by rw [hR, hφR]
      _ = R * R - R * R * φ R - R * φ R * R + R * φ R := by noncomm_ring
      _ = R - R * φ R - R * φ R * R + R * φ R := by rw [hR]
      _ = R - R * φ R * R := by noncomm_ring
  have hrhs : ((R - φ R) * (R - φ R)) * R = R - R * φ R * R := by
    calc
      ((R - φ R) * (R - φ R)) * R
          = (R * R - R * φ R - φ R * R + φ R * φ R) * R := by noncomm_ring
      _ = (R - R * φ R - φ R * R + φ R) * R := by rw [hR, hφR]
      _ = R * R - R * φ R * R - φ R * R * R + φ R * R := by noncomm_ring
      _ = R - R * φ R * R - φ R * R + φ R * R := by rw [mul_assoc (φ R) R R, hR]
      _ = R - R * φ R * R := by noncomm_ring
  calc
    R * (1 - (R - φ R) * (R - φ R)) = R - R * ((R - φ R) * (R - φ R)) := by noncomm_ring
    _ = R - (R - R * φ R * R) := by rw [hlhs]
    _ = R - ((R - φ R) * (R - φ R)) * R := by rw [hrhs]
    _ = (1 - (R - φ R) * (R - φ R)) * R := by noncomm_ring

/-- Unbroken `φ`-symmetry (`φ R = R`) forces `katoInvolutionUpsilon φ R = 1`. -/
theorem katoInvolutionUpsilon_eq_one_of_fixed (φ : A →+* A) (R : A)
    (hR : R * R = R) (hfix : φ R = R) :
    katoInvolutionUpsilon φ R = 1 := by
  rw [katoInvolutionUpsilon_eq_one_sub_sq φ R hR, hfix, sub_self, zero_mul, sub_zero]

/-- Orthogonal complement twin (`φ R = 1 - R`, Bruhat horizon) forces `katoInvolutionUpsilon φ R = 0`. -/
theorem katoInvolutionUpsilon_eq_zero_of_complement (φ : A →+* A) (R : A)
    (hcomp : φ R = 1 - R) :
    katoInvolutionUpsilon φ R = 0 := by
  unfold katoInvolutionUpsilon
  rw [hcomp, add_sub_cancel, sub_self, zero_mul]

end GeneralRingInvolution

section LinearConjugation

variable {A : Type*} [Ring A]

/-- Conjugation by a linear `ℤ₂` operator `σ` (`σ² = 1`) as a ring homomorphism `A →+* A`. -/
def conjInvolution (σ : A) (hσ : σ * σ = 1) : A →+* A where
  toFun x := σ * x * σ
  map_one' := by rw [mul_one, hσ]
  map_mul' x y := by
    calc
      σ * (x * y) * σ = σ * x * (σ * σ) * y * σ := by rw [hσ, mul_one]; noncomm_ring
      _ = (σ * x * σ) * (σ * y * σ) := by noncomm_ring
  map_zero' := by simp
  map_add' x y := by noncomm_ring

@[simp] theorem conjInvolution_apply (σ : A) (hσ : σ * σ = 1) (x : A) :
    conjInvolution σ hσ x = σ * x * σ := rfl

theorem conjInvolution_involutive (σ : A) (hσ : σ * σ = 1) (x : A) :
    conjInvolution σ hσ (conjInvolution σ hσ x) = x := by
  simp only [conjInvolution_apply]
  calc
    σ * (σ * x * σ) * σ = (σ * σ) * x * (σ * σ) := by noncomm_ring
    _ = x := by rw [hσ, one_mul, mul_one]

/-- Commutation with a linear `ℤ₂` symmetry `σ` implies `Υ_{conj(σ)}(R) = 1`. -/
theorem katoConjUpsilon_eq_one_of_comm (σ R : A) (hσ : σ * σ = 1)
    (hR : R * R = R) (hcomm : σ * R = R * σ) :
    katoInvolutionUpsilon (conjInvolution σ hσ) R = 1 := by
  refine katoInvolutionUpsilon_eq_one_of_fixed (conjInvolution σ hσ) R hR ?_
  calc
    conjInvolution σ hσ R = (σ * R) * σ := rfl
    _ = R * (σ * σ) := by rw [hcomm, mul_assoc]
    _ = R := by rw [hσ, mul_one]

end LinearConjugation

section IntruderParity

/-- **Nuclear `fp + 0g_{9/2}` Spatial Parity = Intruder Clifford Chirality**:
    Whenever `n_fp + n_g92 = A` and `Even A`, total `fp`-shell parity `(-1)^n_fp` equals
    intruder `0g_{9/2}` number parity `(-1)^n_g92` identically. -/
theorem even_total_parity_eq_intruder_chirality (n_fp n_g92 A : ℕ)
    (hsum : n_fp + n_g92 = A) (heven : Even A) :
    (-1 : ℤ) ^ n_fp = (-1 : ℤ) ^ n_g92 := by
  rcases heven with ⟨k, hk⟩
  have hprod : (-1 : ℤ) ^ n_fp * (-1 : ℤ) ^ n_g92 = 1 := by
    rw [← pow_add, hsum, hk, ← two_mul, pow_mul]
    norm_num
  have hsq : (-1 : ℤ) ^ n_g92 * (-1 : ℤ) ^ n_g92 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℤ) ^ n_fp = (-1 : ℤ) ^ n_fp * ((-1 : ℤ) ^ n_g92 * (-1 : ℤ) ^ n_g92) := by
          rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ n_fp * (-1 : ℤ) ^ n_g92) * (-1 : ℤ) ^ n_g92 := by rw [mul_assoc]
    _ = (-1 : ℤ) ^ n_g92 := by rw [hprod, one_mul]

/-- Promoting an odd number of nucleons into `0g_{9/2}` in an even-`A` nucleus flips
    total spatial parity to `-1`. -/
theorem odd_intruder_flips_parity (n_fp n_g92 A : ℕ)
    (hsum : n_fp + n_g92 = A) (heven : Even A) (hodd : Odd n_g92) :
    (-1 : ℤ) ^ n_fp = -1 := by
  rw [even_total_parity_eq_intruder_chirality n_fp n_g92 A hsum heven]
  rcases hodd with ⟨m, rfl⟩
  rw [pow_add, pow_mul]
  norm_num

end IntruderParity

section FiveGradedParabolicClosure

variable {A : Type*} [Ring A]

private theorem grade5_one_eq (P : PeircePartition A (Fin 3)) (X : A) :
    P.grade5 1 X = P.proj 1 * X * P.proj 0 + P.proj 2 * X * P.proj 1 := by
  unfold PeircePartition.grade5 PeircePartition.peirceBlock
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private theorem grade5_two_eq (P : PeircePartition A (Fin 3)) (X : A) :
    P.grade5 2 X = P.proj 2 * X * P.proj 0 := by
  unfold PeircePartition.grade5 PeircePartition.peirceBlock
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- Product of two grade-`+1` components (`𝔤₊₁ * 𝔤₊₁`) lands in `P.proj 2 * (·) * P.proj 0`. -/
theorem grade5_one_mul_one_eq (P : PeircePartition A (Fin 3)) (X Y : A) :
    P.grade5 1 X * P.grade5 1 Y = P.proj 2 * X * P.proj 1 * Y * P.proj 0 := by
  rw [grade5_one_eq P X, grade5_one_eq P Y]
  have h01 : P.proj 0 * P.proj 1 = 0 := P.orthog (by decide)
  have h02 : P.proj 0 * P.proj 2 = 0 := P.orthog (by decide)
  have h12 : P.proj 1 * P.proj 2 = 0 := P.orthog (by decide)
  have h1 : P.proj 1 * P.proj 1 = P.proj 1 := P.idem 1
  calc
    (P.proj 1 * X * P.proj 0 + P.proj 2 * X * P.proj 1) *
        (P.proj 1 * Y * P.proj 0 + P.proj 2 * Y * P.proj 1)
        = P.proj 1 * X * (P.proj 0 * P.proj 1) * Y * P.proj 0 +
            P.proj 1 * X * (P.proj 0 * P.proj 2) * Y * P.proj 1 +
            P.proj 2 * X * (P.proj 1 * P.proj 1) * Y * P.proj 0 +
            P.proj 2 * X * (P.proj 1 * P.proj 2) * Y * P.proj 1 := by noncomm_ring
    _ = P.proj 2 * X * P.proj 1 * Y * P.proj 0 := by
          rw [h01, h02, h12, h1]
          noncomm_ring

/-- **Parabolic `[𝔤₊₁, 𝔤₊₁] ⊆ 𝔤₊₂` Closure**: Over any 3-part Peirce partition, the product of
    two grade-`+1` operators is a pure grade-`+2` element. -/
theorem grade5_mul_one_one (P : PeircePartition A (Fin 3)) (X Y : A) :
    P.grade5 1 X * P.grade5 1 Y = P.grade5 2 (P.grade5 1 X * P.grade5 1 Y) := by
  rw [grade5_one_mul_one_eq P X Y, grade5_two_eq]
  have h2 : P.proj 2 * P.proj 2 = P.proj 2 := P.idem 2
  have h0 : P.proj 0 * P.proj 0 = P.proj 0 := P.idem 0
  calc
    P.proj 2 * X * P.proj 1 * Y * P.proj 0
        = (P.proj 2 * P.proj 2) * X * P.proj 1 * Y * (P.proj 0 * P.proj 0) := by rw [h2, h0]
    _ = P.proj 2 * (P.proj 2 * X * P.proj 1 * Y * P.proj 0) * P.proj 0 := by noncomm_ring

/-- Anticommutator closure `{𝔤₊₁, 𝔤₊₁} ⊆ 𝔤₊₂` (algebraic prototype of `{Q, Q̄} ⊆ P_μ`). -/
theorem grade5_anticomm_one_one (P : PeircePartition A (Fin 3)) (X Y : A) :
    P.grade5 1 X * P.grade5 1 Y + P.grade5 1 Y * P.grade5 1 X =
      P.grade5 2 (P.grade5 1 X * P.grade5 1 Y + P.grade5 1 Y * P.grade5 1 X) := by
  have hadd : ∀ U V : A, P.grade5 2 (U + V) = P.grade5 2 U + P.grade5 2 V := by
    intro U V
    simp only [grade5_two_eq]
    noncomm_ring
  rw [hadd]
  exact congrArg₂ (· + ·) (grade5_mul_one_one P X Y) (grade5_mul_one_one P Y X)

end FiveGradedParabolicClosure

end InfoGeometry.OperatorAlgebra.InvolutionKatoOrderParameter
