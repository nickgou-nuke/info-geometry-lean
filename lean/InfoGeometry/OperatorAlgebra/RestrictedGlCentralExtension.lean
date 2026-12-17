/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Restricted Lie Algebra `gl_res` and Pressley–Segal Central Extension

This module formalizes the infinite-dimensional Pressley–Segal / Japanese /
Schwinger Lie 2-cocycle and central extension directly over an abstract
two-sided ideal pair `(InHS, InTC)` (`InHS * InHS ⊆ InTC`) with an additive
cyclic functional `tr : InTC → k`, **without requiring Schatten-ideal topology
or trace-class norms** on diagonal blocks or the polarizing projection `P`.

1. **Peirce supergrading** for `P^2 = P` (`S = 2 P - 1`):
   `x = peirceEven P x + peirceOdd P x`, `S` commutes with `peirceEven P x` and
   anticommutes with `peirceOdd P x`, and `[x, y]₁ = [x₀, y₁] + [x₁, y₀]`.
2. **Restricted subalgebra `InGlRes`**:
   `{x : A | InHS (peirceOdd P x)}` is closed under `0`, `+`, `-`, `*`, and `lieBracket`.
3. **Pressley–Segal 2-cocycle & central extension**:
   `omegaPS I P x y = I.tr (cartanS P * peirceOdd P x * peirceOdd P y)` is well-defined
   strictly inside `InTC`, skew-symmetric, and satisfies the exact Lie 2-cocycle
   Jacobi identity, giving the Lie bracket `(lieBracket x y, omegaPS I P x y)` on `GlRes × k`.
4. **Finite-dimensional collapse**:
   When `tr` extends additively and cyclically to all of `A`,
   `omegaPS` collapses to the exact coboundary `tr (P * lieBracket x y)`.
-/

namespace InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension

section PeirceSupergrading

variable {A : Type*} [Ring A]

/-- Fundamental symmetry involution attached to an idempotent `P`: `S = 2 P - 1`. -/
def cartanS (P : A) : A := 2 * P - 1

/-- Peirce-even (block-diagonal) projection `P x P + (1 - P) x (1 - P)`. -/
def peirceEven (P x : A) : A := P * x * P + (1 - P) * x * (1 - P)

/-- Peirce-odd (off-diagonal) projection `P x (1 - P) + (1 - P) x P`. -/
def peirceOdd (P x : A) : A := P * x * (1 - P) + (1 - P) * x * P

/-- Ring commutator `[x, y] = x * y - y * x`. -/
def lieBracket (x y : A) : A := x * y - y * x

theorem peirceEven_add_peirceOdd (P x : A) :
    peirceEven P x + peirceOdd P x = x := by
  dsimp [peirceEven, peirceOdd]
  noncomm_ring

theorem peirceOdd_zero (P : A) : peirceOdd P 0 = 0 := by
  dsimp [peirceOdd]; noncomm_ring

theorem peirceOdd_add (P x y : A) :
    peirceOdd P (x + y) = peirceOdd P x + peirceOdd P y := by
  dsimp [peirceOdd]; noncomm_ring

theorem peirceOdd_neg (P x : A) :
    peirceOdd P (-x) = -peirceOdd P x := by
  dsimp [peirceOdd]; noncomm_ring

theorem peirceOdd_sub (P x y : A) :
    peirceOdd P (x - y) = peirceOdd P x - peirceOdd P y := by
  dsimp [peirceOdd]; noncomm_ring

theorem cartanS_sq {P : A} (hP : P * P = P) : cartanS P * cartanS P = 1 := by
  have hL : cartanS P * P = P := by
    dsimp [cartanS]
    calc (2 * P - 1) * P = (P + P - 1) * P := by rw [two_mul]
      _ = P * P + P * P - P := by noncomm_ring
      _ = P := by rw [hP]; abel
  calc
    cartanS P * cartanS P
        = cartanS P * (P + P - 1) := by dsimp [cartanS]; rw [two_mul]
    _ = cartanS P * P + cartanS P * P - cartanS P := by noncomm_ring
    _ = P + P - (2 * P - 1) := by rw [hL]; rfl
    _ = 2 * P - (2 * P - 1) := by rw [← two_mul]
    _ = 1 := by abel

private lemma proj_Q_idem {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP]; abel

private lemma proj_PQ {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    P * (1 - P) = 0 := by
  calc P * (1 - P) = P - P * P := by noncomm_ring
    _ = 0 := by rw [hP, sub_self]

private lemma proj_QP {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    (1 - P) * P = 0 := by
  calc (1 - P) * P = P - P * P := by noncomm_ring
    _ = 0 := by rw [hP, sub_self]

private lemma cartanS_mul_P {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    cartanS P * P = P := by
  dsimp [cartanS]
  calc (2 * P - 1) * P = (P + P - 1) * P := by rw [two_mul]
    _ = P * P + P * P - P := by noncomm_ring
    _ = P := by rw [hP]; abel

private lemma P_mul_cartanS {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    P * cartanS P = P := by
  dsimp [cartanS]
  calc P * (2 * P - 1) = P * (P + P - 1) := by rw [two_mul]
    _ = P * P + P * P - P := by noncomm_ring
    _ = P := by rw [hP]; abel

private lemma cartanS_mul_Q {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    cartanS P * (1 - P) = -(1 - P) := by
  dsimp [cartanS]
  calc (2 * P - 1) * (1 - P) = (P + P - 1) * (1 - P) := by rw [two_mul]
    _ = P * (1 - P) + P * (1 - P) - (1 - P) := by noncomm_ring
    _ = -(1 - P) := by rw [proj_PQ hP]; abel

private lemma Q_mul_cartanS {A : Type*} [Ring A] {P : A} (hP : P * P = P) :
    (1 - P) * cartanS P = -(1 - P) := by
  dsimp [cartanS]
  calc (1 - P) * (2 * P - 1) = (1 - P) * (P + P - 1) := by rw [two_mul]
    _ = (1 - P) * P + (1 - P) * P - (1 - P) := by noncomm_ring
    _ = -(1 - P) := by rw [proj_QP hP]; abel

theorem cartanS_comm_peirceEven {P : A} (hP : P * P = P) (x : A) :
    cartanS P * peirceEven P x = peirceEven P x * cartanS P := by
  dsimp [peirceEven]
  calc
    cartanS P * (P * x * P + (1 - P) * x * (1 - P))
        = (cartanS P * P) * (x * P) + (cartanS P * (1 - P)) * (x * (1 - P)) := by noncomm_ring
    _ = P * (x * P) + (-(1 - P)) * (x * (1 - P)) := by
          rw [cartanS_mul_P hP, cartanS_mul_Q hP]
    _ = (P * x) * (P * cartanS P) + ((1 - P) * x) * ((1 - P) * cartanS P) := by
          rw [P_mul_cartanS hP, Q_mul_cartanS hP]; noncomm_ring
    _ = (P * x * P + (1 - P) * x * (1 - P)) * cartanS P := by noncomm_ring

theorem cartanS_anticomm_peirceOdd {P : A} (hP : P * P = P) (x : A) :
    cartanS P * peirceOdd P x = -(peirceOdd P x * cartanS P) := by
  dsimp [peirceOdd]
  calc
    cartanS P * (P * x * (1 - P) + (1 - P) * x * P)
        = (cartanS P * P) * (x * (1 - P)) + (cartanS P * (1 - P)) * (x * P) := by noncomm_ring
    _ = P * (x * (1 - P)) + (-(1 - P)) * (x * P) := by
          rw [cartanS_mul_P hP, cartanS_mul_Q hP]
    _ = -((P * x) * ((1 - P) * cartanS P) + ((1 - P) * x) * (P * cartanS P)) := by
          rw [Q_mul_cartanS hP, P_mul_cartanS hP]; noncomm_ring
    _ = -((P * x * (1 - P) + (1 - P) * x * P) * cartanS P) := by noncomm_ring

theorem peirceOdd_mul {P : A} (hP : P * P = P) (x y : A) :
    peirceOdd P (x * y) = peirceEven P x * peirceOdd P y + peirceOdd P x * peirceEven P y := by
  have hPQ := proj_PQ hP
  have hQP := proj_QP hP
  have hQ := proj_Q_idem hP
  dsimp [peirceOdd, peirceEven]
  have h1 : (P * x * P + (1 - P) * x * (1 - P)) * (P * y * (1 - P) + (1 - P) * y * P) =
      P * x * P * y * (1 - P) + (1 - P) * x * (1 - P) * y * P := by
    calc (P * x * P + (1 - P) * x * (1 - P)) * (P * y * (1 - P) + (1 - P) * y * P)
        = P * x * (P * P) * y * (1 - P) + P * x * (P * (1 - P)) * y * P +
          (1 - P) * x * ((1 - P) * P) * y * (1 - P) +
          (1 - P) * x * ((1 - P) * (1 - P)) * y * P := by noncomm_ring
      _ = P * x * P * y * (1 - P) + (1 - P) * x * (1 - P) * y * P := by
          rw [hP, hPQ, hQP, hQ]; noncomm_ring
  have h2 : (P * x * (1 - P) + (1 - P) * x * P) * (P * y * P + (1 - P) * y * (1 - P)) =
      P * x * (1 - P) * y * (1 - P) + (1 - P) * x * P * y * P := by
    calc (P * x * (1 - P) + (1 - P) * x * P) * (P * y * P + (1 - P) * y * (1 - P))
        = P * x * ((1 - P) * P) * y * P + P * x * ((1 - P) * (1 - P)) * y * (1 - P) +
          (1 - P) * x * (P * P) * y * P + (1 - P) * x * (P * (1 - P)) * y * (1 - P) := by
            noncomm_ring
      _ = P * x * (1 - P) * y * (1 - P) + (1 - P) * x * P * y * P := by
          rw [hQP, hQ, hP, hPQ]; noncomm_ring
  rw [h1, h2]
  calc P * (x * y) * (1 - P) + (1 - P) * (x * y) * P
      = P * (x * (P + (1 - P)) * y) * (1 - P) +
          (1 - P) * (x * (P + (1 - P)) * y) * P := by noncomm_ring
    _ = (P * x * P * y * (1 - P) + (1 - P) * x * (1 - P) * y * P) +
          (P * x * (1 - P) * y * (1 - P) + (1 - P) * x * P * y * P) := by noncomm_ring

theorem peirceOdd_lieBracket {P : A} (hP : P * P = P) (x y : A) :
    peirceOdd P (lieBracket x y) =
      lieBracket (peirceEven P x) (peirceOdd P y) +
        lieBracket (peirceOdd P x) (peirceEven P y) := by
  dsimp [lieBracket]
  rw [peirceOdd_sub, peirceOdd_mul hP x y, peirceOdd_mul hP y x]
  noncomm_ring

theorem lieBracket_skew (x y : A) : lieBracket y x = -lieBracket x y := by
  dsimp [lieBracket]; noncomm_ring

theorem lieBracket_jacobi (x y z : A) :
    lieBracket (lieBracket x y) z + lieBracket (lieBracket y z) x +
      lieBracket (lieBracket z x) y = 0 := by
  dsimp [lieBracket]; noncomm_ring

end PeirceSupergrading

/-! ### 2. Abstract Schatten ideal pair and Pressley–Segal 2-cocycle -/

section CentralExtension

/-- Abstract pair of two-sided ideals `InHS` (Hilbert–Schmidt) and `InTC` (trace-class)
with `InHS * InHS ⊆ InTC` and an additive cyclic functional `tr : InTC → k`.
Notice `tr` is never assumed additive or cyclic outside `InTC`. -/
structure SchattenIdealPair (A : Type*) [Ring A] (k : Type*) [AddCommGroup k] where
  InHS : A → Prop
  InTC : A → Prop
  zero_HS : InHS 0
  add_HS : ∀ {x y}, InHS x → InHS y → InHS (x + y)
  neg_HS : ∀ {x}, InHS x → InHS (-x)
  mul_left_HS : ∀ (a : A) {x : A}, InHS x → InHS (a * x)
  mul_right_HS : ∀ {x : A} (a : A), InHS x → InHS (x * a)
  zero_TC : InTC 0
  add_TC : ∀ {x y}, InTC x → InTC y → InTC (x + y)
  neg_TC : ∀ {x}, InTC x → InTC (-x)
  mul_left_TC : ∀ (a : A) {t : A}, InTC t → InTC (a * t)
  mul_right_TC : ∀ {t : A} (a : A), InTC t → InTC (t * a)
  mul_HS_mem_TC : ∀ {x y}, InHS x → InHS y → InTC (x * y)
  tr : A → k
  tr_add : ∀ {x y}, InTC x → InTC y → tr (x + y) = tr x + tr y
  tr_neg : ∀ {x}, InTC x → tr (-x) = -tr x
  tr_cyclic_HS : ∀ {x y}, InHS x → InHS y → tr (x * y) = tr (y * x)
  tr_cyclic_TC : ∀ (a : A) {t : A}, InTC t → tr (a * t) = tr (t * a)

variable {A k : Type*} [Ring A] [AddCommGroup k]

theorem sub_HS (I : SchattenIdealPair A k) {x y : A} (hx : I.InHS x) (hy : I.InHS y) :
    I.InHS (x - y) := by
  rw [sub_eq_add_neg]; exact I.add_HS hx (I.neg_HS hy)

theorem sub_TC (I : SchattenIdealPair A k) {x y : A} (hx : I.InTC x) (hy : I.InTC y) :
    I.InTC (x - y) := by
  rw [sub_eq_add_neg]; exact I.add_TC hx (I.neg_TC hy)

theorem tr_sub (I : SchattenIdealPair A k) {x y : A} (hx : I.InTC x) (hy : I.InTC y) :
    I.tr (x - y) = I.tr x - I.tr y := by
  rw [sub_eq_add_neg, I.tr_add hx (I.neg_TC hy), I.tr_neg hy, sub_eq_add_neg]

/-- Restricted algebra `gl_res(A, P, I)`: operators whose Peirce-odd block is Hilbert–Schmidt. -/
def InGlRes (I : SchattenIdealPair A k) (P x : A) : Prop :=
  I.InHS (peirceOdd P x)

theorem inGlRes_zero (I : SchattenIdealPair A k) (P : A) : InGlRes I P 0 := by
  dsimp [InGlRes]; rw [peirceOdd_zero]; exact I.zero_HS

theorem inGlRes_add (I : SchattenIdealPair A k) {P x y : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) : InGlRes I P (x + y) := by
  dsimp [InGlRes]; rw [peirceOdd_add]; exact I.add_HS hx hy

theorem inGlRes_neg (I : SchattenIdealPair A k) {P x : A}
    (hx : InGlRes I P x) : InGlRes I P (-x) := by
  dsimp [InGlRes]; rw [peirceOdd_neg]; exact I.neg_HS hx

theorem inGlRes_mul (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x y : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) : InGlRes I P (x * y) := by
  dsimp [InGlRes] at hx hy ⊢
  rw [peirceOdd_mul hP x y]
  exact I.add_HS (I.mul_left_HS (peirceEven P x) hy) (I.mul_right_HS (peirceEven P y) hx)

theorem inGlRes_lieBracket (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x y : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) : InGlRes I P (lieBracket x y) := by
  dsimp [InGlRes] at hx hy ⊢
  dsimp [lieBracket]
  rw [peirceOdd_sub, peirceOdd_mul hP x y, peirceOdd_mul hP y x]
  exact sub_HS I
    (I.add_HS (I.mul_left_HS _ hy) (I.mul_right_HS _ hx))
    (I.add_HS (I.mul_left_HS _ hx) (I.mul_right_HS _ hy))

/-- Pressley–Segal / Japanese / Schwinger 2-cocycle:
`ω_PS(x, y) = tr(S * x₁ * y₁)`. -/
def omegaPS (I : SchattenIdealPair A k) (P x y : A) : k :=
  I.tr (cartanS P * peirceOdd P x * peirceOdd P y)

theorem omegaPS_mem_TC (I : SchattenIdealPair A k) {P x y : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) :
    I.InTC (cartanS P * peirceOdd P x * peirceOdd P y) := by
  rw [mul_assoc]
  exact I.mul_left_TC (cartanS P) (I.mul_HS_mem_TC hx hy)

theorem omegaPS_skew (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x y : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) :
    omegaPS I P y x = -omegaPS I P x y := by
  dsimp [omegaPS]
  have hS : I.InHS (cartanS P * peirceOdd P x) := I.mul_left_HS (cartanS P) hx
  have h1 : I.InTC (peirceOdd P x * (cartanS P * peirceOdd P y)) :=
    I.mul_HS_mem_TC hx (I.mul_left_HS (cartanS P) hy)
  calc
    I.tr (cartanS P * peirceOdd P y * peirceOdd P x)
        = I.tr ((cartanS P * peirceOdd P y) * peirceOdd P x) := rfl
    _ = I.tr (peirceOdd P x * (cartanS P * peirceOdd P y)) :=
          I.tr_cyclic_HS (I.mul_left_HS (cartanS P) hy) hx
    _ = I.tr ((peirceOdd P x * cartanS P) * peirceOdd P y) := by rw [mul_assoc]
    _ = I.tr (-(cartanS P * peirceOdd P x) * peirceOdd P y) := by
          rw [← neg_eq_iff_eq_neg.mpr (cartanS_anticomm_peirceOdd hP x)]
    _ = I.tr (-(cartanS P * peirceOdd P x * peirceOdd P y)) := by
          congr 1; noncomm_ring
    _ = -I.tr (cartanS P * peirceOdd P x * peirceOdd P y) :=
          I.tr_neg (omegaPS_mem_TC I hx hy)

theorem omegaPS_add_left (I : SchattenIdealPair A k) {P x₁ x₂ y : A}
    (hx₁ : InGlRes I P x₁) (hx₂ : InGlRes I P x₂) (hy : InGlRes I P y) :
    omegaPS I P (x₁ + x₂) y = omegaPS I P x₁ y + omegaPS I P x₂ y := by
  dsimp [omegaPS]
  rw [peirceOdd_add, mul_add, add_mul]
  exact I.tr_add (omegaPS_mem_TC I hx₁ hy) (omegaPS_mem_TC I hx₂ hy)

theorem omegaPS_add_right (I : SchattenIdealPair A k) {P x y₁ y₂ : A}
    (hx : InGlRes I P x) (hy₁ : InGlRes I P y₁) (hy₂ : InGlRes I P y₂) :
    omegaPS I P x (y₁ + y₂) = omegaPS I P x y₁ + omegaPS I P x y₂ := by
  dsimp [omegaPS]
  rw [peirceOdd_add, mul_add]
  exact I.tr_add (omegaPS_mem_TC I hx hy₁) (omegaPS_mem_TC I hx hy₂)

private theorem tr_even_cancel (I : SchattenIdealPair A k) {P x₀ y₁ z₁ : A}
    (hy₁ : I.InHS y₁) (hz₁ : I.InHS z₁)
    (hx₀_comm : cartanS P * x₀ = x₀ * cartanS P)
    (hy₁_anti : cartanS P * y₁ = -(y₁ * cartanS P)) :
    I.tr (cartanS P * lieBracket x₀ y₁ * z₁) +
      I.tr (cartanS P * lieBracket z₁ x₀ * y₁) = 0 := by
  set S := cartanS P
  have hA1 : I.InTC (S * (x₀ * y₁) * z₁) := by
    rw [mul_assoc S (x₀ * y₁) z₁]
    exact I.mul_left_TC S (I.mul_HS_mem_TC (I.mul_left_HS x₀ hy₁) hz₁)
  have hA2 : I.InTC (S * (y₁ * x₀) * z₁) := by
    rw [mul_assoc S (y₁ * x₀) z₁]
    exact I.mul_left_TC S (I.mul_HS_mem_TC (I.mul_right_HS x₀ hy₁) hz₁)
  have hB1 : I.InTC (S * (z₁ * x₀) * y₁) := by
    rw [mul_assoc S (z₁ * x₀) y₁]
    exact I.mul_left_TC S (I.mul_HS_mem_TC (I.mul_right_HS x₀ hz₁) hy₁)
  have hB2 : I.InTC (S * (x₀ * z₁) * y₁) := by
    rw [mul_assoc S (x₀ * z₁) y₁]
    exact I.mul_left_TC S (I.mul_HS_mem_TC (I.mul_left_HS x₀ hz₁) hy₁)
  have hL : cartanS P * lieBracket x₀ y₁ * z₁ =
      S * (x₀ * y₁) * z₁ - S * (y₁ * x₀) * z₁ := by
    dsimp [lieBracket, S]; noncomm_ring
  have hR : cartanS P * lieBracket z₁ x₀ * y₁ =
      S * (z₁ * x₀) * y₁ - S * (x₀ * z₁) * y₁ := by
    dsimp [lieBracket, S]; noncomm_ring
  rw [hL, hR, tr_sub I hA1 hA2, tr_sub I hB1 hB2]
  have hc1 : I.tr (S * (x₀ * y₁) * z₁) = -I.tr (S * (z₁ * x₀) * y₁) := by
    have h_inner : I.InTC (z₁ * x₀ * y₁) :=
      I.mul_HS_mem_TC (I.mul_right_HS x₀ hz₁) hy₁
    have h1 : I.tr ((S * x₀ * y₁) * z₁) = I.tr (z₁ * (S * x₀ * y₁)) :=
      I.tr_cyclic_HS (I.mul_left_HS (S * x₀) hy₁) hz₁
    have h2 : I.tr (S * (z₁ * x₀ * y₁)) = I.tr ((z₁ * x₀ * y₁) * S) :=
      I.tr_cyclic_TC S h_inner
    have hyS : y₁ * S = -(S * y₁) := by
      have := congrArg Neg.neg hy₁_anti
      simpa using this.symm
    calc
      I.tr (S * (x₀ * y₁) * z₁)
          = I.tr ((S * x₀ * y₁) * z₁) := by congr 1; noncomm_ring
      _ = I.tr (z₁ * (S * x₀ * y₁)) := h1
      _ = I.tr (z₁ * (x₀ * S * y₁)) := by rw [← hx₀_comm]
      _ = I.tr (-(z₁ * x₀ * y₁ * S)) := by
            congr 1
            calc
              z₁ * (x₀ * S * y₁) = z₁ * x₀ * (S * y₁) := by noncomm_ring
              _ = z₁ * x₀ * (-(y₁ * S)) := by rw [hy₁_anti]
              _ = -(z₁ * x₀ * y₁ * S) := by noncomm_ring
      _ = -I.tr (z₁ * x₀ * y₁ * S) := by
            exact I.tr_neg (I.mul_right_TC S h_inner)
      _ = -I.tr (S * (z₁ * x₀ * y₁)) := by rw [← h2]
      _ = -I.tr (S * (z₁ * x₀) * y₁) := by congr 2; noncomm_ring
  have hc2 : I.tr (S * (x₀ * z₁) * y₁) = -I.tr (S * (y₁ * x₀) * z₁) := by
    have hyS : y₁ * S = -(S * y₁) := by
      have := congrArg Neg.neg hy₁_anti
      simpa using this.symm
    have h1 : I.tr ((S * x₀ * z₁) * y₁) = I.tr (y₁ * (S * x₀ * z₁)) :=
      I.tr_cyclic_HS (I.mul_left_HS (S * x₀) hz₁) hy₁
    calc
      I.tr (S * (x₀ * z₁) * y₁)
          = I.tr ((S * x₀ * z₁) * y₁) := by congr 1; noncomm_ring
      _ = I.tr (y₁ * (S * x₀ * z₁)) := h1
      _ = I.tr (-((S * y₁) * (x₀ * z₁))) := by
            congr 1
            calc
              y₁ * (S * x₀ * z₁) = (y₁ * S) * (x₀ * z₁) := by noncomm_ring
              _ = (-(S * y₁)) * (x₀ * z₁) := by rw [hyS]
              _ = -((S * y₁) * (x₀ * z₁)) := by noncomm_ring
      _ = -I.tr (S * (y₁ * x₀) * z₁) := by
            have hT : I.InTC ((S * y₁) * (x₀ * z₁)) :=
              I.mul_HS_mem_TC (I.mul_left_HS S hy₁) (I.mul_left_HS x₀ hz₁)
            rw [I.tr_neg hT]
            congr 2; noncomm_ring
  rw [hc1, hc2]
  abel

/-- **Main Cocycle Theorem**: Pressley–Segal's `ω_PS` satisfies the exact Lie 2-cocycle
Jacobi identity on `gl_res(A, P, I)`. -/
theorem omegaPS_cocycle (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x y z : A}
    (hx : InGlRes I P x) (hy : InGlRes I P y) (hz : InGlRes I P z) :
    omegaPS I P (lieBracket x y) z + omegaPS I P (lieBracket y z) x +
      omegaPS I P (lieBracket z x) y = 0 := by
  dsimp [omegaPS]
  have hsplit : ∀ a b c : A, I.InHS (peirceOdd P a) → I.InHS (peirceOdd P b) →
      I.InHS (peirceOdd P c) →
      I.tr (cartanS P * peirceOdd P (lieBracket a b) * peirceOdd P c) =
        I.tr (cartanS P * lieBracket (peirceEven P a) (peirceOdd P b) * peirceOdd P c) +
          I.tr (cartanS P * lieBracket (peirceOdd P a) (peirceEven P b) * peirceOdd P c) := by
    intro a b c ha hb hc
    rw [peirceOdd_lieBracket hP a b, mul_add, add_mul]
    refine I.tr_add ?_ ?_
    · rw [mul_assoc]
      exact I.mul_left_TC (cartanS P) (I.mul_HS_mem_TC
        (sub_HS I (I.mul_left_HS _ hb) (I.mul_right_HS _ hb)) hc)
    · rw [mul_assoc]
      exact I.mul_left_TC (cartanS P) (I.mul_HS_mem_TC
        (sub_HS I (I.mul_right_HS _ ha) (I.mul_left_HS _ ha)) hc)
  rw [hsplit x y z hx hy hz, hsplit y z x hy hz hx, hsplit z x y hz hx hy]
  have hx_cancel := tr_even_cancel I hy hz
    (cartanS_comm_peirceEven hP x) (cartanS_anticomm_peirceOdd hP y)
  have hy_cancel := tr_even_cancel I hz hx
    (cartanS_comm_peirceEven hP y) (cartanS_anticomm_peirceOdd hP z)
  have hz_cancel := tr_even_cancel I hx hy
    (cartanS_comm_peirceEven hP z) (cartanS_anticomm_peirceOdd hP x)
  have hre : ∀ a b c d e f : k,
      (a + b) + (c + d) + (e + f) = (a + f) + (c + b) + (e + d) := fun a b c d e f => by
    abel
  rw [hre, hx_cancel, hy_cancel, hz_cancel, zero_add, zero_add]

/-! ### 3. Central extension Lie bracket on `GlRes × k` -/

/-- Centrally extended Lie bracket `[(x, α), (y, β)] = ([x, y], ω_PS(x, y))`. -/
def centralBracket (I : SchattenIdealPair A k) (P : A) (u v : A × k) : A × k :=
  (lieBracket u.1 v.1, omegaPS I P u.1 v.1)

theorem centralBracket_skew (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {u v : A × k} (hu : InGlRes I P u.1) (hv : InGlRes I P v.1) :
    centralBracket I P v u = -centralBracket I P u v := by
  ext
  · exact lieBracket_skew u.1 v.1
  · exact omegaPS_skew I hP hu hv

theorem centralBracket_jacobi (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {u v w : A × k} (hu : InGlRes I P u.1) (hv : InGlRes I P v.1)
    (hw : InGlRes I P w.1) :
    centralBracket I P (centralBracket I P u v) w +
      centralBracket I P (centralBracket I P v w) u +
      centralBracket I P (centralBracket I P w u) v = 0 := by
  ext
  · exact lieBracket_jacobi u.1 v.1 w.1
  · exact omegaPS_cocycle I hP hu hv hw

/-! ### 4. Finite-dimensional collapse to PR #532's exact coboundary -/

/-- When `tr : A → k` is globally additive and cyclic on all of `A` (finite dimensions),
the Pressley–Segal 2-cocycle collapses to `tr (P * [x, y])`. -/
theorem omegaPS_eq_trace_P_commutator_of_global {P : A} (hP : P * P = P)
    (tr : A → k) (htr_add : ∀ a b : A, tr (a + b) = tr a + tr b)
    (htr_neg : ∀ a : A, tr (-a) = -tr a)
    (htr_cyc : ∀ a b : A, tr (a * b) = tr (b * a)) (x y : A) :
    tr (cartanS P * peirceOdd P x * peirceOdd P y) = tr (P * lieBracket x y) := by
  have htr_sub : ∀ a b : A, tr (a - b) = tr a - tr b := fun a b => by
    rw [sub_eq_add_neg, htr_add, htr_neg, sub_eq_add_neg]
  have hQ := proj_Q_idem hP
  have hPQ := proj_PQ hP
  have hQP := proj_QP hP
  have hSleft : cartanS P * peirceOdd P x = P * x * (1 - P) - (1 - P) * x * P := by
    dsimp [peirceOdd]
    calc
      cartanS P * (P * x * (1 - P) + (1 - P) * x * P)
          = (cartanS P * P) * (x * (1 - P)) + (cartanS P * (1 - P)) * (x * P) := by noncomm_ring
      _ = P * (x * (1 - P)) + (-(1 - P)) * (x * P) := by
          rw [cartanS_mul_P hP, cartanS_mul_Q hP]
      _ = P * x * (1 - P) - (1 - P) * x * P := by noncomm_ring
  have hSxy : cartanS P * peirceOdd P x * peirceOdd P y =
      P * x * (1 - P) * y * P - (1 - P) * x * P * y * (1 - P) := by
    rw [hSleft]
    dsimp [peirceOdd]
    calc
      (P * x * (1 - P) - (1 - P) * x * P) * (P * y * (1 - P) + (1 - P) * y * P)
          = P * x * ((1 - P) * P) * y * (1 - P) + P * x * ((1 - P) * (1 - P)) * y * P -
              (1 - P) * x * (P * P) * y * (1 - P) - (1 - P) * x * (P * (1 - P)) * y * P := by
            noncomm_ring
      _ = 0 + P * x * (1 - P) * y * P - (1 - P) * x * P * y * (1 - P) - 0 := by
            rw [hQP, hQ, hP, hPQ]
            noncomm_ring
      _ = P * x * (1 - P) * y * P - (1 - P) * x * P * y * (1 - P) := by abel
  have hA : P * x * (1 - P) * y * P = P * x * y * P - P * x * P * y * P := by
    noncomm_ring
  have hB : (1 - P) * x * P * y * (1 - P) =
      x * P * y - x * P * y * P - P * x * P * y + P * x * P * y * P := by
    noncomm_ring
  have htr1 : tr (P * x * y * P) = tr (P * (x * y)) := by
    calc
      tr (P * x * y * P) = tr ((P * (x * y)) * P) := by congr 1; noncomm_ring
      _ = tr (P * (P * (x * y))) := htr_cyc _ _
      _ = tr ((P * P) * (x * y)) := by congr 1; noncomm_ring
      _ = tr (P * (x * y)) := by rw [hP]
  have htr2 : tr (P * x * P * y * P) = tr (P * x * P * y) := by
    calc
      tr (P * x * P * y * P) = tr ((P * x * P * y) * P) := rfl
      _ = tr (P * (P * x * P * y)) := htr_cyc _ _
      _ = tr ((P * P) * x * P * y) := by congr 1; noncomm_ring
      _ = tr (P * x * P * y) := by rw [hP]
  have htr3 : tr (x * P * y * P) = tr (P * x * P * y) := by
    calc
      tr (x * P * y * P) = tr ((x * P * y) * P) := rfl
      _ = tr (P * (x * P * y)) := htr_cyc _ _
      _ = tr (P * x * P * y) := by congr 1; noncomm_ring
  have htr4 : tr (x * P * y) = tr (P * (y * x)) := by
    calc
      tr (x * P * y) = tr (x * (P * y)) := by congr 1; noncomm_ring
      _ = tr ((P * y) * x) := htr_cyc _ _
      _ = tr (P * (y * x)) := by congr 1; noncomm_ring
  rw [hSxy, htr_sub, hA, hB, htr_sub, htr_add, htr_sub, htr_sub, htr1, htr2, htr3, htr4]
  dsimp [lieBracket]
  rw [mul_sub, htr_sub]
  abel

end CentralExtension

end InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
