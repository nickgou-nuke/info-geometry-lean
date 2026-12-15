/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.SouriauCharacterPeirceCentralizer

/-!
# Potapov–Ginzburg & Cayley Möbius Compactification over Arbitrary Associative Rings

Constructs the noncommutative fractional linear Potapov–Ginzburg (Redheffer/Schur) Möbius
compactification `PG_P(g) = (P g + Q)(Q g + P)⁻¹` and the real Cayley transform
`C(K) = (1 - K)(1 + K)⁻¹` directly over arbitrary associative rings `[Ring A]` and
`*`-rings `[StarRing A]` relative to any idempotent `P : A` (`Q = 1 - P`,
`Z_P = cartanInvolution P = P - Q`):

1. **Ring-general Potapov–Ginzburg Involution (`[Ring A]`):**
   For any unit `u : Aˣ` representing `Q g + P`, proves `P u⁻¹ = P`, constructs the inverse
   denominator unit `pgDenomUnit` for `Q * PG_P(g) + P` with `(pgDenomUnit)⁻¹ = u` (no
   Dedekind-finiteness required), and proves exact involutivity `PG_P(PG_P(g)) = g`.
2. **Noncompact-to-Compact Isometry Equivalence (`[StarRing A]`):**
   For any star projection `P` (`hP : IsStarProjection P`), proves the exact equivalence
   `star (PG_P(g)) * PG_P(g) = 1 ↔ star g * Z_P * g = Z_P`, mapping noncompact
   `Z_P`-isometries bijectively onto compact isometries (`1 = P + Q`).
3. **Real Cayley Transform, Unitarity, Cartan Inversion & Involutivity:**
   For skew-adjoint `K` (`star K = -K`), `C(K)` lies in `unitary A`; for Peirce-odd `K`
   (`cartanAd P K = -K`), `cartanAd P (C(K)) * C(K) = 1`; and over `[Algebra ℝ A]`
   (with `2` invertible), `C(C(K)) = K`.
-/

namespace InfoGeometry.Algebraic.PeircePotapovGinzburg

open InfoGeometry.Core.PeirceDecomposition InfoGeometry.Algebraic.SouriauPeirce

/-! ### 1. Ring-General Potapov–Ginzburg Transform & Exact Involutivity -/

section PotapovGinzburgRing

variable {A : Type*} [Ring A]

/-- Noncommutative Potapov–Ginzburg Möbius transform `(P g + Q) (Q g + P)⁻¹` relative to an
idempotent `P` (`Q = 1 - P`), with denominator certificate `u : Aˣ`. -/
def pgTransform (P g : A) (u : Aˣ) : A :=
  (P * g + complementIdempotent P) * (u⁻¹ : Aˣ)

theorem idem_mul_pgDenom_inv (P g : A) (hP : P * P = P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    P * (u⁻¹ : Aˣ) = P := by
  have hPu : P * (u : A) = P := by
    calc
      P * (u : A) = P * (complementIdempotent P * g + P) := by rw [hu]
      _ = (P * complementIdempotent P) * g + P * P := by noncomm_ring
      _ = P := by rw [idempotent_mul_complement P hP, zero_mul, zero_add, hP]
  calc
    P * (u⁻¹ : Aˣ) = (P * (u : A)) * (u⁻¹ : Aˣ) := by rw [hPu]
    _ = P * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by simp only [mul_assoc]
    _ = P * 1 := by rw [Units.mul_inv]
    _ = P := mul_one P

private theorem complement_mul_pgTransform (P g : A) (hP : P * P = P) (u : Aˣ) :
    complementIdempotent P * pgTransform P g u = complementIdempotent P * (u⁻¹ : Aˣ) := by
  have hQIdem : complementIdempotent P * complementIdempotent P = complementIdempotent P :=
    complementIdempotent_sq P hP
  have hQP : complementIdempotent P * P = 0 := complement_mul_idempotent P hP
  unfold pgTransform
  calc
    complementIdempotent P * ((P * g + complementIdempotent P) * (u⁻¹ : Aˣ))
        = ((complementIdempotent P * P) * g +
            complementIdempotent P * complementIdempotent P) * (u⁻¹ : Aˣ) := by
          noncomm_ring
    _ = complementIdempotent P * (u⁻¹ : Aˣ) := by rw [hQP, zero_mul, zero_add, hQIdem]

/-- Explicit unit witness for the iterated Potapov–Ginzburg denominator
`Q * PG_P(g) + P`, with inverse literally equal to `u` (no Dedekind-finiteness needed). -/
def pgDenomUnit (P g : A) (hP : P * P = P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) : Aˣ where
  val := complementIdempotent P * pgTransform P g u + P
  inv := (u : A)
  val_inv := by
    rw [complement_mul_pgTransform P g hP u]
    calc
      (complementIdempotent P * ((u⁻¹ : Aˣ) : A) + P) * (u : A)
          = complementIdempotent P * (((u⁻¹ : Aˣ) : A) * (u : A)) + P * (u : A) := by
            noncomm_ring
      _ = complementIdempotent P + P := by
            have hPu : P * (u : A) = P := by
              rw [hu]
              calc
                P * (complementIdempotent P * g + P)
                    = (P * complementIdempotent P) * g + P * P := by noncomm_ring
                _ = P := by rw [idempotent_mul_complement P hP, zero_mul, zero_add, hP]
            rw [Units.inv_mul, mul_one, hPu]
      _ = 1 := complementIdempotent_add P
  inv_val := by
    rw [complement_mul_pgTransform P g hP u]
    have hPuInv : P * ((u⁻¹ : Aˣ) : A) = P := idem_mul_pgDenom_inv P g hP u hu
    have hQuInv : complementIdempotent P * ((u⁻¹ : Aˣ) : A) + P = ((u⁻¹ : Aˣ) : A) := by
      unfold complementIdempotent
      calc
        (1 - P) * ((u⁻¹ : Aˣ) : A) + P = ((u⁻¹ : Aˣ) : A) - P * ((u⁻¹ : Aˣ) : A) + P := by
          noncomm_ring
        _ = ((u⁻¹ : Aˣ) : A) := by rw [hPuInv, sub_add_cancel]
    rw [hQuInv, Units.mul_inv]

@[simp]
theorem pgDenomUnit_val (P g : A) (hP : P * P = P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    (pgDenomUnit P g hP u hu : A) = complementIdempotent P * pgTransform P g u + P :=
  rfl

@[simp]
theorem pgDenomUnit_inv (P g : A) (hP : P * P = P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    (pgDenomUnit P g hP u hu)⁻¹ = u :=
  Units.ext rfl

/-- Exact algebraic involutivity of the Potapov–Ginzburg Möbius transform over any `[Ring A]`. -/
theorem pgTransform_involutive (P g : A) (hP : P * P = P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    pgTransform P (pgTransform P g u) (pgDenomUnit P g hP u hu) = g := by
  have hPQ : P * complementIdempotent P = 0 := idempotent_mul_complement P hP
  unfold pgTransform
  change (P * pgTransform P g u + complementIdempotent P) * (u : A) = g
  calc
    (P * pgTransform P g u + complementIdempotent P) * (u : A)
        = ((P * P * g + P * complementIdempotent P) * ((u⁻¹ : Aˣ) : A) +
            complementIdempotent P) * (u : A) := by
          congr 1; congr 1; unfold pgTransform; noncomm_ring
    _ = ((P * g) * ((u⁻¹ : Aˣ) : A) + complementIdempotent P) * (u : A) := by
          rw [hP, hPQ, add_zero]
    _ = P * g * (((u⁻¹ : Aˣ) : A) * (u : A)) + complementIdempotent P * (u : A) := by
          noncomm_ring
    _ = P * g + complementIdempotent P * (complementIdempotent P * g + P) := by
          rw [Units.inv_mul, mul_one, hu]
    _ = P * g + (complementIdempotent P * complementIdempotent P) * g +
          complementIdempotent P * P := by noncomm_ring
    _ = P * g + complementIdempotent P * g := by
          rw [complementIdempotent_sq P hP, complement_mul_idempotent P hP, add_zero]
    _ = (P + complementIdempotent P) * g := by noncomm_ring
    _ = g := by rw [add_complementIdempotent, one_mul]

end PotapovGinzburgRing

/-! ### 2. Noncompact `Z_P`-Isometries ↔ Compact Isometries (`[StarRing A]`) -/

section PotapovGinzburgStar

variable {A : Type*} [Ring A] [StarRing A]

theorem pg_num_star_mul_self (P g : A) (hP : IsStarProjection P) :
    star (P * g + complementIdempotent P) * (P * g + complementIdempotent P) =
      star g * P * g + complementIdempotent P := by
  have hIdem : P * P = P := hP.isIdempotentElem.eq
  have hPStar : star P = P := hP.isSelfAdjoint.star_eq
  have hQ : IsStarProjection (complementIdempotent P) := by
    simpa [complementIdempotent] using hP.one_sub
  have hQIdem : complementIdempotent P * complementIdempotent P = complementIdempotent P :=
    hQ.isIdempotentElem.eq
  have hQStar : star (complementIdempotent P) = complementIdempotent P := hQ.isSelfAdjoint.star_eq
  have hPQ : P * complementIdempotent P = 0 := idempotent_mul_complement P hIdem
  have hQP : complementIdempotent P * P = 0 := complement_mul_idempotent P hIdem
  calc
    star (P * g + complementIdempotent P) * (P * g + complementIdempotent P)
        = (star g * star P + star (complementIdempotent P)) * (P * g + complementIdempotent P) := by
          simp only [star_add, star_mul]
    _ = (star g * P + complementIdempotent P) * (P * g + complementIdempotent P) := by
          rw [hPStar, hQStar]
    _ = star g * (P * P) * g + star g * (P * complementIdempotent P) +
          (complementIdempotent P * P) * g +
          complementIdempotent P * complementIdempotent P := by noncomm_ring
    _ = star g * P * g + complementIdempotent P := by
          rw [hIdem, hPQ, hQP, hQIdem]; noncomm_ring

theorem pg_denom_star_mul_self (P g : A) (hP : IsStarProjection P) :
    star (complementIdempotent P * g + P) * (complementIdempotent P * g + P) =
      star g * complementIdempotent P * g + P := by
  have hIdem : P * P = P := hP.isIdempotentElem.eq
  have hPStar : star P = P := hP.isSelfAdjoint.star_eq
  have hQ : IsStarProjection (complementIdempotent P) := by
    simpa [complementIdempotent] using hP.one_sub
  have hQIdem : complementIdempotent P * complementIdempotent P = complementIdempotent P :=
    hQ.isIdempotentElem.eq
  have hQStar : star (complementIdempotent P) = complementIdempotent P := hQ.isSelfAdjoint.star_eq
  have hPQ : P * complementIdempotent P = 0 := idempotent_mul_complement P hIdem
  have hQP : complementIdempotent P * P = 0 := complement_mul_idempotent P hIdem
  calc
    star (complementIdempotent P * g + P) * (complementIdempotent P * g + P)
        = (star g * star (complementIdempotent P) + star P) * (complementIdempotent P * g + P) := by
          simp only [star_add, star_mul]
    _ = (star g * complementIdempotent P + P) * (complementIdempotent P * g + P) := by
          rw [hPStar, hQStar]
    _ = star g * (complementIdempotent P * complementIdempotent P) * g +
          star g * (complementIdempotent P * P) + (P * complementIdempotent P) * g + P * P := by
          noncomm_ring
    _ = star g * complementIdempotent P * g + P := by
          rw [hIdem, hPQ, hQP, hQIdem]; noncomm_ring

/-- Exact noncompact-to-compact isometry equivalence under Potapov–Ginzburg Möbius
compactification over any `[StarRing A]`:
`U⋆ U = 1 ↔ g⋆ Z_P g = Z_P`. -/
theorem pgTransform_isometry_iff (P g : A) (hP : IsStarProjection P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    star (pgTransform P g u) * pgTransform P g u = 1 ↔
      star g * cartanInvolution P * g = cartanInvolution P := by
  let N : A := P * g + complementIdempotent P
  let B : A := complementIdempotent P * g + P
  have hNB : star (pgTransform P g u) * pgTransform P g u = 1 ↔ star N * N = star B * B := by
    constructor
    · intro hIso
      have hMul : pgTransform P g u * (u : A) = N := by
        change (N * ((u⁻¹ : Aˣ) : A)) * (u : A) = N
        rw [mul_assoc, Units.inv_mul, mul_one]
      calc
        star N * N = star (pgTransform P g u * (u : A)) * (pgTransform P g u * (u : A)) := by
              rw [hMul]
        _ = star (u : A) * (star (pgTransform P g u) * pgTransform P g u) * (u : A) := by
              simp only [star_mul, mul_assoc]
        _ = star (u : A) * (u : A) := by rw [hIso, mul_one]
        _ = star B * B := by rw [hu]
    · intro hEq
      have hU : pgTransform P g u = N * ((u⁻¹ : Aˣ) : A) := rfl
      have hBuInv : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := Units.mul_inv u
      have hStarBuInv : star ((u⁻¹ : Aˣ) : A) * star (u : A) = 1 := by
        rw [← star_mul, hBuInv, star_one]
      calc
        star (pgTransform P g u) * pgTransform P g u
            = star ((u⁻¹ : Aˣ) : A) * (star N * N) * ((u⁻¹ : Aˣ) : A) := by
              rw [hU, star_mul]
              simp only [mul_assoc]
        _ = star ((u⁻¹ : Aˣ) : A) * (star B * B) * ((u⁻¹ : Aˣ) : A) := by rw [hEq]
        _ = (star ((u⁻¹ : Aˣ) : A) * star (u : A)) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
              have hBu : B = (u : A) := hu.symm
              rw [hBu]
              simp only [mul_assoc]
        _ = 1 := by rw [hStarBuInv, hBuInv, mul_one]
  rw [hNB]
  change star N * N = star B * B ↔ _
  rw [show star N * N = star g * P * g + complementIdempotent P from pg_num_star_mul_self P g hP,
    show star B * B = star g * complementIdempotent P * g + P from pg_denom_star_mul_self P g hP,
    ← sub_eq_zero, ← sub_eq_zero (b := cartanInvolution P)]
  have hDiff :
      (star g * P * g + complementIdempotent P) - (star g * complementIdempotent P * g + P) =
        star g * cartanInvolution P * g - cartanInvolution P := by
    unfold cartanInvolution complementIdempotent
    noncomm_ring
  rw [hDiff]

section KreinContraction

variable [PartialOrder A] [StarOrderedRing A]

/-- Exact Krein `J`-contraction equivalence under Potapov–Ginzburg Möbius compactification
over any `[StarOrderedRing A]`:
`(PG_P(g))⋆ (PG_P(g)) ≤ 1 ↔ g⋆ Z_P g ≤ Z_P`. -/
theorem pgTransform_contraction_iff (P g : A) (hP : IsStarProjection P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    star (pgTransform P g u) * pgTransform P g u ≤ 1 ↔
      star g * cartanInvolution P * g ≤ cartanInvolution P := by
  let N : A := P * g + complementIdempotent P
  let B : A := complementIdempotent P * g + P
  have hNB : star (pgTransform P g u) * pgTransform P g u ≤ 1 ↔ star N * N ≤ star B * B := by
    constructor
    · intro hLe
      have hConj := star_left_conjugate_le_conjugate hLe (u : A)
      have hMul : pgTransform P g u * (u : A) = N := by
        change (N * ((u⁻¹ : Aˣ) : A)) * (u : A) = N
        rw [mul_assoc, Units.inv_mul, mul_one]
      have hL :
          star (u : A) * (star (pgTransform P g u) * pgTransform P g u) * (u : A) =
            star N * N := by
        rw [← hMul, star_mul]
        simp only [mul_assoc]
      have hR : star (u : A) * 1 * (u : A) = star B * B := by
        rw [mul_one, hu]
      rw [hL, hR] at hConj
      exact hConj
    · intro hLe
      have hConj := star_left_conjugate_le_conjugate hLe ((u⁻¹ : Aˣ) : A)
      have hU : pgTransform P g u = N * ((u⁻¹ : Aˣ) : A) := rfl
      have hL :
          star ((u⁻¹ : Aˣ) : A) * (star N * N) * ((u⁻¹ : Aˣ) : A) =
            star (pgTransform P g u) * pgTransform P g u := by
        rw [hU, star_mul]
        simp only [mul_assoc]
      have hBuInv : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := Units.mul_inv u
      have hStarBuInv : star ((u⁻¹ : Aˣ) : A) * star (u : A) = 1 := by
        rw [← star_mul, hBuInv, star_one]
      have hR : star ((u⁻¹ : Aˣ) : A) * (star B * B) * ((u⁻¹ : Aˣ) : A) = 1 := by
        have hBu : B = (u : A) := hu.symm
        rw [hBu]
        calc
          star ((u⁻¹ : Aˣ) : A) * (star (u : A) * (u : A)) * ((u⁻¹ : Aˣ) : A)
              = (star ((u⁻¹ : Aˣ) : A) * star (u : A)) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
                simp only [mul_assoc]
          _ = 1 := by rw [hStarBuInv, hBuInv, mul_one]
      rw [hL, hR] at hConj
      exact hConj
  rw [hNB]
  change star N * N ≤ star B * B ↔ _
  rw [show star N * N = star g * P * g + complementIdempotent P from pg_num_star_mul_self P g hP,
    show star B * B = star g * complementIdempotent P * g + P from pg_denom_star_mul_self P g hP,
    ← sub_nonneg, ← sub_nonneg (a := cartanInvolution P)]
  have hDiff :
      (star g * complementIdempotent P * g + P) - (star g * P * g + complementIdempotent P) =
        cartanInvolution P - star g * cartanInvolution P * g := by
    unfold cartanInvolution complementIdempotent
    noncomm_ring
  rw [hDiff]

end KreinContraction

end PotapovGinzburgStar

/-! ### 3. Real Cayley Transform, Skew Unitarity, Cartan Inversion & Involutivity -/

section RealCayleyTransform

section RingAndStar

variable {A : Type*} [Ring A]

/-- Real Cayley transform `C(K) = (1 - K)(1 + K)⁻¹` with denominator unit certificate `u`. -/
def cayleyTransform (K : A) (u : Aˣ) : A :=
  (1 - K) * (u⁻¹ : Aˣ)

private theorem cayley_one_sub_comm_denom (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) :
    (u : A) * (1 - K) = (1 - K) * (u : A) := by
  rw [hu]
  noncomm_ring

private theorem cayley_one_sub_comm_inv (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) :
    (1 - K) * ((u⁻¹ : Aˣ) : A) = ((u⁻¹ : Aˣ) : A) * (1 - K) := by
  have hComm : (u : A) * (1 - K) = (1 - K) * (u : A) := cayley_one_sub_comm_denom K u hu
  calc
    (1 - K) * ((u⁻¹ : Aˣ) : A)
        = ((u⁻¹ : Aˣ) : A) * ((u : A) * (1 - K)) * ((u⁻¹ : Aˣ) : A) := by
          rw [← mul_assoc ((u⁻¹ : Aˣ) : A), Units.inv_mul, one_mul]
    _ = ((u⁻¹ : Aˣ) : A) * ((1 - K) * (u : A)) * ((u⁻¹ : Aˣ) : A) := by rw [hComm]
    _ = ((u⁻¹ : Aˣ) : A) * (1 - K) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by simp only [mul_assoc]
    _ = ((u⁻¹ : Aˣ) : A) * (1 - K) := by rw [Units.mul_inv, mul_one]

/-- For a Peirce-odd element `K` (`Z_P K Z_P = -K`), Cartan conjugation inverts its Cayley
transform: `Z_P C(K) Z_P · C(K) = 1`. -/
theorem cartanAd_cayley_mul_self (P K : A) (hP : P * P = P) (hOdd : cartanAd P K = -K)
    (u : Aˣ) (hu : (u : A) = 1 + K) :
    cartanAd P (cayleyTransform K u) * cayleyTransform K u = 1 := by
  have hAd1 : cartanAd P (1 : A) = 1 := by
    unfold cartanAd
    rw [mul_one, cartanInvolution_sq P hP]
  have hAdSub : cartanAd P (1 - K) = (u : A) := by
    calc
      cartanAd P (1 - K) = cartanAd P 1 - cartanAd P K := by
            unfold cartanAd; noncomm_ring
      _ = 1 - (-K) := by rw [hAd1, hOdd]
      _ = 1 + K := by noncomm_ring
      _ = (u : A) := hu.symm
  have hAdAdd : cartanAd P (u : A) = 1 - K := by
    calc
      cartanAd P (u : A) = cartanAd P (1 + K) := by rw [hu]
      _ = cartanAd P 1 + cartanAd P K := by unfold cartanAd; noncomm_ring
      _ = 1 + (-K) := by rw [hAd1, hOdd]
      _ = 1 - K := by noncomm_ring
  calc
    cartanAd P (cayleyTransform K u) * cayleyTransform K u
        = (cartanAd P (1 - K) * cartanAd P ((u⁻¹ : Aˣ) : A)) * ((1 - K) * ((u⁻¹ : Aˣ) : A)) := by
          unfold cayleyTransform
          rw [cartanAd_mul P hP]
    _ = (u : A) * (cartanAd P ((u⁻¹ : Aˣ) : A) * cartanAd P (u : A)) * ((u⁻¹ : Aˣ) : A) := by
          rw [hAdSub, hAdAdd]
          simp only [mul_assoc]
    _ = (u : A) * cartanAd P (((u⁻¹ : Aˣ) : A) * (u : A)) * ((u⁻¹ : Aˣ) : A) := by
          rw [← cartanAd_mul P hP]
    _ = (u : A) * 1 * ((u⁻¹ : Aˣ) : A) := by rw [Units.inv_mul, hAd1]
    _ = 1 := by rw [mul_one, Units.mul_inv]

variable [StarRing A]

theorem cayleyTransform_isometry_of_skew (K : A) (hSkew : star K = -K) (u : Aˣ)
    (hu : (u : A) = 1 + K) :
    star (cayleyTransform K u) * cayleyTransform K u = 1 := by
  have hStarSub : star (1 - K) = (u : A) := by
    rw [star_sub, star_one, hSkew, sub_neg_eq_add, hu]
  have hStarU : star (u : A) = 1 - K := by
    rw [hu, star_add, star_one, hSkew, sub_eq_add_neg]
  have hCommU : (u : A) * star (u : A) = star (u : A) * (u : A) := by
    rw [hStarU]
    exact cayley_one_sub_comm_denom K u hu
  have hStarInv : star ((u⁻¹ : Aˣ) : A) * star (u : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  calc
    star (cayleyTransform K u) * cayleyTransform K u
        = star ((u⁻¹ : Aˣ) : A) * (star (1 - K) * (1 - K)) * ((u⁻¹ : Aˣ) : A) := by
          unfold cayleyTransform; rw [star_mul]; simp only [mul_assoc]
    _ = star ((u⁻¹ : Aˣ) : A) * ((u : A) * star (u : A)) * ((u⁻¹ : Aˣ) : A) := by
          rw [hStarSub, ← hStarU]
    _ = (star ((u⁻¹ : Aˣ) : A) * star (u : A)) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
          rw [hCommU]; simp only [mul_assoc]
    _ = 1 := by rw [hStarInv, Units.mul_inv, mul_one]

theorem cayleyTransform_coisometry_of_skew (K : A) (hSkew : star K = -K) (u : Aˣ)
    (hu : (u : A) = 1 + K) :
    cayleyTransform K u * star (cayleyTransform K u) = 1 := by
  have hStarSub : star (1 - K) = (u : A) := by
    rw [star_sub, star_one, hSkew, sub_neg_eq_add, hu]
  have hStarU : star (u : A) = 1 - K := by
    rw [hu, star_add, star_one, hSkew, sub_eq_add_neg]
  have hComm : cayleyTransform K u = ((u⁻¹ : Aˣ) : A) * star (u : A) := by
    unfold cayleyTransform
    rw [cayley_one_sub_comm_inv K u hu, hStarU]
  have hStarC : star (cayleyTransform K u) = star ((u⁻¹ : Aˣ) : A) * (u : A) := by
    unfold cayleyTransform
    rw [star_mul, hStarSub]
  rw [hStarC, hComm]
  calc
    (((u⁻¹ : Aˣ) : A) * star (u : A)) * (star ((u⁻¹ : Aˣ) : A) * (u : A))
        = ((u⁻¹ : Aˣ) : A) * (star (u : A) * star ((u⁻¹ : Aˣ) : A)) * (u : A) := by
          simp only [mul_assoc]
    _ = ((u⁻¹ : Aˣ) : A) * star (((u⁻¹ : Aˣ) : A) * (u : A)) * (u : A) := by
          rw [← star_mul]
    _ = ((u⁻¹ : Aˣ) : A) * 1 * (u : A) := by rw [Units.inv_mul, star_one]
    _ = 1 := by rw [mul_one, Units.inv_mul]

/-- A skew-adjoint element (`star K = -K`) maps under the real Cayley transform into `unitary A`. -/
theorem cayleyTransform_unitary_of_skew (K : A) (hSkew : star K = -K) (u : Aˣ)
    (hu : (u : A) = 1 + K) :
    cayleyTransform K u ∈ unitary A :=
  ⟨cayleyTransform_isometry_of_skew K hSkew u hu,
    cayleyTransform_coisometry_of_skew K hSkew u hu⟩

/-- If `K` is both Peirce-odd and skew-adjoint, Cartan conjugation equals star on `C(K)`. -/
theorem cartanAd_cayley_eq_star (P K : A) (hP : P * P = P) (hOdd : cartanAd P K = -K)
    (hSkew : star K = -K) (u : Aˣ) (hu : (u : A) = 1 + K) :
    cartanAd P (cayleyTransform K u) = star (cayleyTransform K u) := by
  calc
    cartanAd P (cayleyTransform K u)
        = cartanAd P (cayleyTransform K u) *
            (cayleyTransform K u * star (cayleyTransform K u)) := by
          rw [cayleyTransform_coisometry_of_skew K hSkew u hu, mul_one]
    _ = (cartanAd P (cayleyTransform K u) * cayleyTransform K u) * star (cayleyTransform K u) := by
          simp only [mul_assoc]
    _ = star (cayleyTransform K u) := by
          rw [cartanAd_cayley_mul_self P K hP hOdd u hu, one_mul]

end RingAndStar

section RealAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Unit certificate for `1 + C(K)` over any real algebra `A`, with inverse `½ (1 + K)`. -/
noncomputable def cayleyDenomUnit (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) : Aˣ where
  val := 1 + cayleyTransform K u
  inv := (2⁻¹ : ℝ) • (u : A)
  val_inv := by
    rw [mul_smul_comm]
    have hMul : (1 + cayleyTransform K u) * (u : A) = (2 : ℝ) • (1 : A) := by
      unfold cayleyTransform
      calc
        (1 + (1 - K) * ((u⁻¹ : Aˣ) : A)) * (u : A)
            = (u : A) + (1 - K) * (((u⁻¹ : Aˣ) : A) * (u : A)) := by noncomm_ring
        _ = (1 + K) + (1 - K) := by rw [Units.inv_mul, mul_one, hu]
        _ = 1 + 1 := by noncomm_ring
        _ = (2 : ℝ) • (1 : A) := by rw [two_smul]
    rw [hMul, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
  inv_val := by
    rw [smul_mul_assoc]
    have hComm : cayleyTransform K u = ((u⁻¹ : Aˣ) : A) * (1 - K) := by
      unfold cayleyTransform
      exact cayley_one_sub_comm_inv K u hu
    have hMul : (u : A) * (1 + cayleyTransform K u) = (2 : ℝ) • (1 : A) := by
      rw [hComm]
      calc
        (u : A) * (1 + ((u⁻¹ : Aˣ) : A) * (1 - K))
            = (u : A) + ((u : A) * ((u⁻¹ : Aˣ) : A)) * (1 - K) := by noncomm_ring
        _ = (1 + K) + (1 - K) := by rw [Units.mul_inv, one_mul, hu]
        _ = 1 + 1 := by noncomm_ring
        _ = (2 : ℝ) • (1 : A) := by rw [two_smul]
    rw [hMul, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

@[simp]
theorem cayleyDenomUnit_val (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) :
    (cayleyDenomUnit K u hu : A) = 1 + cayleyTransform K u :=
  rfl

/-- Exact algebraic involutivity `C(C(K)) = K` over any real associative algebra `A`. -/
theorem cayleyTransform_involutive (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) :
    cayleyTransform (cayleyTransform K u) (cayleyDenomUnit K u hu) = K := by
  unfold cayleyTransform
  change (1 - (1 - K) * ((u⁻¹ : Aˣ) : A)) * ((2⁻¹ : ℝ) • (u : A)) = K
  rw [mul_smul_comm]
  have hDiff : (1 - (1 - K) * ((u⁻¹ : Aˣ) : A)) * (u : A) = (2 : ℝ) • K := by
    calc
      (1 - (1 - K) * ((u⁻¹ : Aˣ) : A)) * (u : A)
          = (u : A) - (1 - K) * (((u⁻¹ : Aˣ) : A) * (u : A)) := by noncomm_ring
      _ = (1 + K) - (1 - K) := by rw [Units.inv_mul, mul_one, hu]
      _ = K + K := by noncomm_ring
      _ = (2 : ℝ) • K := by rw [two_smul]
  rw [hDiff, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

end RealAlgebra

end RealCayleyTransform

/-! ### 4. Concrete `Matrix (Fin 2) (Fin 2) ℝ` Hyperbolic Boost → Gudermannian Rotation Witness -/

section ConcreteBoostGudermannian

/-- Explicit noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem pg_matrix_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Diagonal rank-1 projection `E₀₀ = diag(1, 0)` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def pgE00 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

theorem pgE00_idem : pgE00 * pgE00 = pgE00 := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp [pgE00, Matrix.mul_apply, Fin.sum_univ_two]

theorem pgE00_star : star pgE00 = pgE00 := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp [pgE00]

theorem pgE00_isStarProjection : IsStarProjection pgE00 :=
  ⟨pgE00_idem, pgE00_star⟩

/-- Hyperbolic boost matrix `[[cosh φ, sinh φ], [sinh φ, cosh φ]] ∈ SO⁺(1, 1)`. -/
noncomputable def boostMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh φ, Real.sinh φ; Real.sinh φ, Real.cosh φ]

/-- Compactified Gudermannian rotation matrix `[[sech φ, tanh φ], [-tanh φ, sech φ]] ∈ SO(2)`. -/
noncomputable def rotGudermann (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.cosh φ)⁻¹, Real.tanh φ; -Real.tanh φ, (Real.cosh φ)⁻¹]

theorem boost_j_isometry (φ : ℝ) :
    star (boostMatrix φ) * cartanInvolution pgE00 * boostMatrix φ =
      cartanInvolution pgE00 := by
  have hId : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
  ext i j
  match i, j with
  | 0, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, boostMatrix, cartanInvolution,
      complementIdempotent, pgE00]
    linarith [hId]
  | 0, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, boostMatrix, cartanInvolution,
      complementIdempotent, pgE00]
    ring
  | 1, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, boostMatrix, cartanInvolution,
      complementIdempotent, pgE00]
    ring
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, boostMatrix, cartanInvolution,
      complementIdempotent, pgE00]
    linarith [hId]

/-- Invertible denominator certificate for `(1 - pgE00) * boostMatrix φ + pgE00`, equal to
`[[1, 0], [sinh φ, cosh φ]]` with explicit inverse `[[1, 0], [-tanh φ, (cosh φ)⁻¹]]`. -/
noncomputable def pgDenom_boost_unit (φ : ℝ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := complementIdempotent pgE00 * boostMatrix φ + pgE00
  inv := !![1, 0; -Real.tanh φ, (Real.cosh φ)⁻¹]
  val_inv := by
    have hCosh : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
    ext i j
    match i, j with
    | 0, 0 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [hCosh]
      ring
    | 1, 1 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two, hCosh]
  inv_val := by
    have hCosh : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
    ext i j
    match i, j with
    | 0, 0 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [hCosh]
      ring
    | 1, 1 =>
      simp [complementIdempotent, pgE00, boostMatrix, Matrix.mul_apply, Fin.sum_univ_two, hCosh]

theorem pgDenom_boost_unit_val (φ : ℝ) :
    (pgDenom_boost_unit φ : Matrix (Fin 2) (Fin 2) ℝ) =
      complementIdempotent pgE00 * boostMatrix φ + pgE00 :=
  rfl

/-- Concrete Potapov–Ginzburg compactification maps the hyperbolic boost `boostMatrix φ ∈ SO⁺(1,1)`
to the Gudermannian rotation `rotGudermann φ ∈ SO(2)`. -/
theorem pgTransform_boost_eq_rotGudermann (φ : ℝ) :
    pgTransform pgE00 (boostMatrix φ) (pgDenom_boost_unit φ) = rotGudermann φ := by
  have hCosh : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have hId : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
  unfold pgTransform rotGudermann
  change (pgE00 * boostMatrix φ + complementIdempotent pgE00) *
      !![1, 0; -Real.tanh φ, (Real.cosh φ)⁻¹] =
    !![(Real.cosh φ)⁻¹, Real.tanh φ; -Real.tanh φ, (Real.cosh φ)⁻¹]
  ext i j
  match i, j with
  | 0, 0 =>
    simp [pgE00, boostMatrix, complementIdempotent, Matrix.mul_apply, Fin.sum_univ_two,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hCosh]
    linarith [hId]
  | 0, 1 =>
    simp [pgE00, boostMatrix, complementIdempotent, Matrix.mul_apply, Fin.sum_univ_two,
      Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  | 1, 0 =>
    simp [pgE00, boostMatrix, complementIdempotent, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 =>
    simp [pgE00, boostMatrix, complementIdempotent, Matrix.mul_apply, Fin.sum_univ_two]

/-- Derived directly via `pgTransform_isometry_iff` + `boost_j_isometry`: the compactified
Gudermannian rotation satisfies `rotGudermann φᴴ * rotGudermann φ = 1`. -/
theorem rotGudermann_orthogonal (φ : ℝ) :
    star (rotGudermann φ) * rotGudermann φ = 1 := by
  rw [← pgTransform_boost_eq_rotGudermann φ]
  exact (pgTransform_isometry_iff pgE00 (boostMatrix φ) pgE00_isStarProjection
    (pgDenom_boost_unit φ) (pgDenom_boost_unit_val φ)).mpr (boost_j_isometry φ)

end ConcreteBoostGudermannian

end InfoGeometry.Algebraic.PeircePotapovGinzburg
