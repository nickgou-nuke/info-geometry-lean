/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle

/-!
# Algebraic Pressley–Segal / Schwinger Lie 2-Cocycle Model

This is a ring-level model with an abstract trace-ideal pair. It does not construct concrete
Hilbert–Schmidt or trace-class ideals, topologize a restricted general linear group, or prove an
analytic Pressley–Segal theorem. Such interpretations require a separate instantiation and proof.

This module formalizes an abstract ring-level model for the **Pressley–Segal / Schwinger Lie
2-cocycle** on `gl_res(A, P, I_HS)` over any associative `[Ring A]` with idempotent `P² = P` and
Cartan involution `S = 2 * P - 1`, **without requiring concrete Schatten-ideal topology or `2`-invertibility**:

1. **Peirce Supergrading:** `X = X₀ + X₁` with `S X₀ = X₀ S`, `S X₁ = -(X₁ S)`,
   `[P, X] = S X₁`, `-(S [P, X] [P, Y]) = S X₁ Y₁`, and `(X Y)₁ = X₀ Y₁ + X₁ Y₀`.
2. **Abstract Trace-Ideal Pair (`TraceIdealPair A k`):** Two-sided ideals `I_HS, I_TC ⊆ A` with
   `I_HS · I_HS ⊆ I_TC` and an additive functional `tr : I_TC →+ k` cyclic on `I_HS × I_HS`
   and `I_TC`—with `tr` **never required on `P` or on diagonal blocks `X₀`**.
3. **Restricted Lie Algebra `gl_res` & Exact 2-Cocycle Identity:**
   `gl_res := { X : A // X₁ ∈ I_HS }` is closed under multiplication and commutators;
   `ω_PS(X, Y) := tr(S X₁ Y₁) = -tr(S [P, X] [P, Y])` is skew-symmetric, biadditive,
   and satisfies the exact Lie 2-cocycle Jacobi identity
   `ω_PS([X, Y], Z) + ω_PS([Y, Z], X) + ω_PS([Z, X], Y) = 0`.
4. **Finite-Dimensional Coboundary Collapse:** When a full cyclic trace `trFull : A →+ k`
   exists (e.g. finite matrices / `I_TC = A`), `ω_PS(X, Y) = trFull(P [X, Y])` collapses to the
   PR #532 KKS form (the coboundary of `λ(X) = trFull(P X)`). When `P ∉ I_TC`, `λ` ceases to
   exist while `ω_PS` survives intact.
-/

namespace InfoGeometry.Canonical.PressleySegalCocycleBridge

section PeirceSupergrading

variable {A : Type*} [Ring A] (P : A)

/-- Cartan involution `S = 2 * P - 1`. -/
def cartanInvolution : A := 2 * P - 1

/-- Peirce-even (diagonal) projection `X₀ = P X P + (1 - P) X (1 - P)`. -/
def peirceEven (X : A) : A := P * X * P + (1 - P) * X * (1 - P)

/-- Peirce-odd (off-diagonal) projection `X₁ = P X (1 - P) + (1 - P) X P`. -/
def peirceOdd (X : A) : A := P * X * (1 - P) + (1 - P) * X * P

/-- Associative-ring commutator `[X, Y] = X Y - Y X`. -/
def lieBracket (X Y : A) : A := X * Y - Y * X

theorem peirceEven_add_peirceOdd (X : A) : peirceEven P X + peirceOdd P X = X := by
  dsimp [peirceEven, peirceOdd]
  noncomm_ring

theorem cartanInvolution_sq (hP : P * P = P) :
    cartanInvolution P * cartanInvolution P = 1 := by
  dsimp [cartanInvolution]
  simp only [two_mul]
  calc
    (P + P - 1) * (P + P - 1) = (P * P + P * P + (P * P + P * P)) - (P + P + (P + P)) + 1 := by
        noncomm_ring
    _ = (P + P + (P + P)) - (P + P + (P + P)) + 1 := by rw [hP]
    _ = 1 := by noncomm_ring

theorem cartanInvolution_comm_even (hP : P * P = P) (X : A) :
    cartanInvolution P * peirceEven P X = peirceEven P X * cartanInvolution P := by
  dsimp [cartanInvolution, peirceEven]
  simp only [two_mul]
  calc
    (P + P - 1) * (P * X * P + (1 - P) * X * (1 - P))
      = ((P * P) * X * P + P * X * (1 - P) - (P * P) * X * (1 - P)) +
          ((P * P) * X * P + P * X * (1 - P) - (P * P) * X * (1 - P))
          - (P * X * P + (1 - P) * X * (1 - P)) := by noncomm_ring
    _ = (P * X * P + P * X * P) - (P * X * P + (1 - P) * X * (1 - P)) := by rw [hP]; noncomm_ring
    _ = (P * X * (P * P) + (1 - P) * X * P - (1 - P) * X * (P * P)) +
          (P * X * (P * P) + (1 - P) * X * P - (1 - P) * X * (P * P))
          - (P * X * P + (1 - P) * X * (1 - P)) := by rw [hP]; noncomm_ring
    _ = (P * X * P + (1 - P) * X * (1 - P)) * (P + P - 1) := by noncomm_ring

theorem cartanInvolution_anticomm_odd (hP : P * P = P) (X : A) :
    cartanInvolution P * peirceOdd P X = -(peirceOdd P X * cartanInvolution P) := by
  dsimp [cartanInvolution, peirceOdd]
  simp only [two_mul]
  calc
    (P + P - 1) * (P * X * (1 - P) + (1 - P) * X * P)
      = ((P * P) * X * (1 - P) + P * X * P - (P * P) * X * P) +
          ((P * P) * X * (1 - P) + P * X * P - (P * P) * X * P)
          - (P * X * (1 - P) + (1 - P) * X * P) := by noncomm_ring
    _ = P * X * (1 - P) - (1 - P) * X * P := by rw [hP]; noncomm_ring
    _ = -(((P * X * P - P * X * (P * P) + (1 - P) * X * (P * P)) +
          (P * X * P - P * X * (P * P) + (1 - P) * X * (P * P)))
          - (P * X * (1 - P) + (1 - P) * X * P)) := by rw [hP]; noncomm_ring
    _ = -((P * X * (1 - P) + (1 - P) * X * P) * (P + P - 1)) := by noncomm_ring

theorem lieBracket_proj_eq_cartan_mul_odd (hP : P * P = P) (X : A) :
    lieBracket P X = cartanInvolution P * peirceOdd P X := by
  dsimp [lieBracket, cartanInvolution, peirceOdd]
  simp only [two_mul]
  calc
    P * X - X * P
      = ((P * P) * X * (1 - P) + P * X * P - (P * P) * X * P) +
          ((P * P) * X * (1 - P) + P * X * P - (P * P) * X * P)
          - (P * X * (1 - P) + (1 - P) * X * P) := by rw [hP]; noncomm_ring
    _ = (P + P - 1) * (P * X * (1 - P) + (1 - P) * X * P) := by noncomm_ring

/-- Exact sign relating the Pressley–Segal pairing `S X₁ Y₁` to `-S [P, X] [P, Y]`. -/
theorem cartanInvolution_mul_comm_eq (hP : P * P = P) (X Y : A) :
    -(cartanInvolution P * lieBracket P X * lieBracket P Y) =
      cartanInvolution P * peirceOdd P X * peirceOdd P Y := by
  rw [lieBracket_proj_eq_cartan_mul_odd P hP X, lieBracket_proj_eq_cartan_mul_odd P hP Y]
  calc
    -(cartanInvolution P * (cartanInvolution P * peirceOdd P X) *
        (cartanInvolution P * peirceOdd P Y))
      = -(((cartanInvolution P * cartanInvolution P) * peirceOdd P X) *
          cartanInvolution P * peirceOdd P Y) := by noncomm_ring
    _ = -(peirceOdd P X * cartanInvolution P * peirceOdd P Y) := by
          rw [cartanInvolution_sq P hP, one_mul]
    _ = -((-(cartanInvolution P * peirceOdd P X)) * peirceOdd P Y) := by
          have hanti : peirceOdd P X * cartanInvolution P =
              -(cartanInvolution P * peirceOdd P X) := by
            have := congrArg Neg.neg (cartanInvolution_anticomm_odd P hP X)
            simpa using this.symm
          rw [hanti]
    _ = cartanInvolution P * peirceOdd P X * peirceOdd P Y := by noncomm_ring

theorem peirceOdd_zero : peirceOdd P (0 : A) = 0 := by
  simp [peirceOdd]

theorem peirceOdd_add (X Y : A) :
    peirceOdd P (X + Y) = peirceOdd P X + peirceOdd P Y := by
  dsimp [peirceOdd]; noncomm_ring

theorem peirceOdd_neg (X : A) : peirceOdd P (-X) = -peirceOdd P X := by
  dsimp [peirceOdd]; noncomm_ring

theorem peirceOdd_sub (X Y : A) :
    peirceOdd P (X - Y) = peirceOdd P X - peirceOdd P Y := by
  dsimp [peirceOdd]; noncomm_ring

/-- Product supergrading rule: `(X Y)₁ = X₀ Y₁ + X₁ Y₀`. -/
theorem peirceOdd_mul (hP : P * P = P) (X Y : A) :
    peirceOdd P (X * Y) =
      peirceEven P X * peirceOdd P Y + peirceOdd P X * peirceEven P Y := by
  dsimp [peirceOdd, peirceEven]
  have hp1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hp2 : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hp3 : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - (P + P) + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; noncomm_ring
  have hexp :
      (P * X * P + (1 - P) * X * (1 - P)) * (P * Y * (1 - P) + (1 - P) * Y * P) +
        (P * X * (1 - P) + (1 - P) * X * P) * (P * Y * P + (1 - P) * Y * (1 - P)) =
      (P * X * (P * P) * Y * (1 - P) + P * X * (P * (1 - P)) * Y * P +
       (1 - P) * X * ((1 - P) * P) * Y * (1 - P) + (1 - P) * X * ((1 - P) * (1 - P)) * Y * P) +
      (P * X * ((1 - P) * P) * Y * P + P * X * ((1 - P) * (1 - P)) * Y * (1 - P) +
       (1 - P) * X * (P * P) * Y * P + (1 - P) * X * (P * (1 - P)) * Y * (1 - P)) := by
    noncomm_ring
  rw [hexp, hP, hp1, hp2, hp3]
  noncomm_ring

/-- Commutator supergrading rule: `[X, Y]₁ = [X₀, Y₁] + [X₁, Y₀]`. -/
theorem peirceOdd_lieBracket (hP : P * P = P) (X Y : A) :
    peirceOdd P (lieBracket X Y) =
      lieBracket (peirceEven P X) (peirceOdd P Y) +
        lieBracket (peirceOdd P X) (peirceEven P Y) := by
  dsimp [lieBracket]
  rw [peirceOdd_sub, peirceOdd_mul P hP X Y, peirceOdd_mul P hP Y X]
  noncomm_ring

end PeirceSupergrading

section TraceIdealAndGlRes

/-- Abstract Schatten-like pair `(I_HS, I_TC)` inside an associative ring `A`:
two-sided ideals with `I_HS · I_HS ⊆ I_TC` and an additive trace functional defined ONLY on `I_TC`. -/
structure TraceIdealPair (A k : Type*) [Ring A] [AddCommGroup k] where
  I_HS : AddSubgroup A
  hs_mul_left : ∀ (a : A) {x : A}, x ∈ I_HS → a * x ∈ I_HS
  hs_mul_right : ∀ {x : A} (a : A), x ∈ I_HS → x * a ∈ I_HS
  I_TC : AddSubgroup A
  tc_mul_left : ∀ (a : A) {t : A}, t ∈ I_TC → a * t ∈ I_TC
  tc_mul_right : ∀ {t : A} (a : A), t ∈ I_TC → t * a ∈ I_TC
  mul_hs_mem_tc : ∀ {x y : A}, x ∈ I_HS → y ∈ I_HS → x * y ∈ I_TC
  tr : I_TC →+ k
  tr_cyclic_hs : ∀ {x y : A} (hx : x ∈ I_HS) (hy : y ∈ I_HS),
    tr ⟨x * y, mul_hs_mem_tc hx hy⟩ = tr ⟨y * x, mul_hs_mem_tc hy hx⟩
  tr_cyclic_left : ∀ (a : A) {t : A} (ht : t ∈ I_TC),
    tr ⟨a * t, tc_mul_left a ht⟩ = tr ⟨t * a, tc_mul_right a ht⟩

namespace TraceIdealPair

variable {A k : Type*} [Ring A] [AddCommGroup k] (I : TraceIdealPair A k)

abbrev memHS (x : A) : Prop := x ∈ I.I_HS

abbrev memTC (x : A) : Prop := x ∈ I.I_TC

theorem hs_zero : I.memHS 0 := I.I_HS.zero_mem

theorem hs_add {x y : A} (hx : I.memHS x) (hy : I.memHS y) : I.memHS (x + y) :=
  I.I_HS.add_mem hx hy

theorem hs_neg {x : A} (hx : I.memHS x) : I.memHS (-x) := I.I_HS.neg_mem hx

theorem hs_sub {x y : A} (hx : I.memHS x) (hy : I.memHS y) : I.memHS (x - y) :=
  I.I_HS.sub_mem hx hy

theorem tc_zero : I.memTC 0 := I.I_TC.zero_mem

theorem tc_add {x y : A} (hx : I.memTC x) (hy : I.memTC y) : I.memTC (x + y) :=
  I.I_TC.add_mem hx hy

theorem tc_neg {x : A} (hx : I.memTC x) : I.memTC (-x) := I.I_TC.neg_mem hx

theorem tc_sub {x y : A} (hx : I.memTC x) (hy : I.memTC y) : I.memTC (x - y) :=
  I.I_TC.sub_mem hx hy

theorem tr_add {x y : A} (hx : I.memTC x) (hy : I.memTC y) :
    I.tr ⟨x + y, I.tc_add hx hy⟩ = I.tr ⟨x, hx⟩ + I.tr ⟨y, hy⟩ :=
  I.tr.map_add ⟨x, hx⟩ ⟨y, hy⟩

theorem tr_neg {x : A} (hx : I.memTC x) :
    I.tr ⟨-x, I.tc_neg hx⟩ = -I.tr ⟨x, hx⟩ :=
  I.tr.map_neg ⟨x, hx⟩

theorem tr_sub {x y : A} (hx : I.memTC x) (hy : I.memTC y) :
    I.tr ⟨x - y, I.tc_sub hx hy⟩ = I.tr ⟨x, hx⟩ - I.tr ⟨y, hy⟩ := by
  have h : (⟨x - y, I.tc_sub hx hy⟩ : I.I_TC) =
      ⟨x + -y, I.tc_add hx (I.tc_neg hy)⟩ := by
    apply Subtype.ext; exact sub_eq_add_neg x y
  rw [h, I.tr_add hx (I.tc_neg hy), I.tr_neg hy, sub_eq_add_neg]

theorem tr_congr {x y : A} (hx : I.memTC x) (hy : I.memTC y) (h : x = y) :
    I.tr ⟨x, hx⟩ = I.tr ⟨y, hy⟩ := by
  subst h; rfl

end TraceIdealPair

section RestrictedLieAlgebra

variable {A k : Type*} [Ring A] [AddCommGroup k] (P : A) (I : TraceIdealPair A k)

/-- Restricted subalgebra `gl_res(A, P, I_HS) = { X ∈ A | X₁ ∈ I_HS }`. -/
def GlRes : Type _ := { X : A // I.memHS (peirceOdd P X) }

def glResZero : GlRes P I := ⟨0, by rw [peirceOdd_zero]; exact I.hs_zero⟩

def glResAdd (X Y : GlRes P I) : GlRes P I :=
  ⟨X.1 + Y.1, by rw [peirceOdd_add]; exact I.hs_add X.2 Y.2⟩

def glResNeg (X : GlRes P I) : GlRes P I :=
  ⟨-X.1, by rw [peirceOdd_neg]; exact I.hs_neg X.2⟩

def glResMul (hP : P * P = P) (X Y : GlRes P I) : GlRes P I :=
  ⟨X.1 * Y.1, by
    rw [peirceOdd_mul P hP]
    exact I.hs_add (I.hs_mul_left _ Y.2) (I.hs_mul_right _ X.2)⟩

def glResBracket (hP : P * P = P) (X Y : GlRes P I) : GlRes P I :=
  ⟨lieBracket X.1 Y.1, by
    rw [peirceOdd_lieBracket P hP]
    exact I.hs_add
      (I.hs_sub (I.hs_mul_left _ Y.2) (I.hs_mul_right _ Y.2))
      (I.hs_sub (I.hs_mul_right _ X.2) (I.hs_mul_left _ X.2))⟩

private lemma psCocycle_memTC (X Y : GlRes P I) :
    I.memTC (cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1) := by
  rw [mul_assoc]
  exact I.tc_mul_left (cartanInvolution P) (I.mul_hs_mem_tc X.2 Y.2)

/-- Pressley–Segal / Schwinger Lie 2-cocycle `ω_PS(X, Y) = τ(S X₁ Y₁)` on `gl_res`. -/
def psCocycle (X Y : GlRes P I) : k :=
  I.tr ⟨cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1, psCocycle_memTC P I X Y⟩

theorem psCocycle_eq_neg_comm (hP : P * P = P) (X Y : GlRes P I) :
    psCocycle P I X Y =
      -I.tr ⟨cartanInvolution P * lieBracket P X.1 * lieBracket P Y.1, by
        have h : cartanInvolution P * lieBracket P X.1 * lieBracket P Y.1 =
            -(cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1) := by
          have := cartanInvolution_mul_comm_eq P hP X.1 Y.1
          have := congrArg Neg.neg this
          simpa using this
        rw [h]
        exact I.tc_neg (psCocycle_memTC P I X Y)⟩ := by
  dsimp [psCocycle]
  have h : cartanInvolution P * lieBracket P X.1 * lieBracket P Y.1 =
      -(cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1) := by
    have := cartanInvolution_mul_comm_eq P hP X.1 Y.1
    have := congrArg Neg.neg this
    simpa using this
  have ht := psCocycle_memTC P I X Y
  have hneg := I.tr_neg ht
  rw [I.tr_congr _ (I.tc_neg ht) h, hneg, neg_neg]

/-- Skew-symmetry of the Pressley–Segal 2-cocycle: `ω_PS(Y, X) = -ω_PS(X, Y)`. -/
theorem psCocycle_skew (hP : P * P = P) (X Y : GlRes P I) :
    psCocycle P I Y X = -psCocycle P I X Y := by
  dsimp [psCocycle]
  have h1 : I.memHS (cartanInvolution P * peirceOdd P Y.1) := I.hs_mul_left _ Y.2
  have hcyc := I.tr_cyclic_hs h1 X.2
  have hanti : peirceOdd P X.1 * (cartanInvolution P * peirceOdd P Y.1) =
      -(cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1) := by
    have ha : peirceOdd P X.1 * cartanInvolution P = -(cartanInvolution P * peirceOdd P X.1) := by
      have := congrArg Neg.neg (cartanInvolution_anticomm_odd P hP X.1)
      simpa using this.symm
    calc
      peirceOdd P X.1 * (cartanInvolution P * peirceOdd P Y.1)
        = (peirceOdd P X.1 * cartanInvolution P) * peirceOdd P Y.1 := by rw [← mul_assoc]
      _ = (-(cartanInvolution P * peirceOdd P X.1)) * peirceOdd P Y.1 := by rw [ha]
      _ = -(cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1) := by rw [neg_mul]
  rw [hcyc, I.tr_congr _ (I.tc_neg (psCocycle_memTC P I X Y)) hanti, I.tr_neg]

theorem psCocycle_self_add_self (hP : P * P = P) (X : GlRes P I) :
    psCocycle P I X X + psCocycle P I X X = 0 := by
  have h := psCocycle_skew P I hP X X
  calc
    psCocycle P I X X + psCocycle P I X X = (-psCocycle P I X X) + psCocycle P I X X := by
        conv_lhs => arg 1; rw [h]
    _ = 0 := neg_add_cancel _

theorem psCocycle_add_left (X Y Z : GlRes P I) :
    psCocycle P I (glResAdd P I X Y) Z = psCocycle P I X Z + psCocycle P I Y Z := by
  dsimp [psCocycle, glResAdd]
  have hexp : cartanInvolution P * peirceOdd P (X.1 + Y.1) * peirceOdd P Z.1 =
      cartanInvolution P * peirceOdd P X.1 * peirceOdd P Z.1 +
        cartanInvolution P * peirceOdd P Y.1 * peirceOdd P Z.1 := by
    rw [peirceOdd_add]; noncomm_ring
  rw [I.tr_congr _ (I.tc_add (psCocycle_memTC P I X Z) (psCocycle_memTC P I Y Z)) hexp,
      I.tr_add (psCocycle_memTC P I X Z) (psCocycle_memTC P I Y Z)]

theorem psCocycle_add_right (X Y Z : GlRes P I) :
    psCocycle P I X (glResAdd P I Y Z) = psCocycle P I X Y + psCocycle P I X Z := by
  dsimp [psCocycle, glResAdd]
  have hexp : cartanInvolution P * peirceOdd P X.1 * peirceOdd P (Y.1 + Z.1) =
      cartanInvolution P * peirceOdd P X.1 * peirceOdd P Y.1 +
        cartanInvolution P * peirceOdd P X.1 * peirceOdd P Z.1 := by
    rw [peirceOdd_add]; noncomm_ring
  rw [I.tr_congr _ (I.tc_add (psCocycle_memTC P I X Y) (psCocycle_memTC P I X Z)) hexp,
      I.tr_add (psCocycle_memTC P I X Y) (psCocycle_memTC P I X Z)]

/-- Key 4-term Jacobi cancellation lemma for a diagonal element `a₀` paired with two
Hilbert–Schmidt odd elements `b₁, c₁`: all intermediate traces stay strictly inside `I_TC`. -/
private lemma jacobi_even_block_cancel (hP : P * P = P)
    (a b c : A) (hb : I.memHS (peirceOdd P b)) (hc : I.memHS (peirceOdd P c)) :
    I.tr ⟨cartanInvolution P * (lieBracket (peirceEven P a) (peirceOdd P b)) * peirceOdd P c, by
          rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc (by
            dsimp [lieBracket]; exact I.hs_sub (I.hs_mul_left _ hb) (I.hs_mul_right _ hb)) hc)⟩ +
      I.tr ⟨cartanInvolution P * (lieBracket (peirceOdd P c) (peirceEven P a)) * peirceOdd P b, by
          rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc (by
            dsimp [lieBracket]; exact I.hs_sub (I.hs_mul_right _ hc) (I.hs_mul_left _ hc)) hb)⟩ = 0 := by
  set S := cartanInvolution P
  set a0 := peirceEven P a
  set b1 := peirceOdd P b
  set c1 := peirceOdd P c
  have h1a : I.memTC (S * a0 * b1 * c1) := by
    rw [mul_assoc (S * a0) b1 c1]
    exact I.tc_mul_left (S * a0) (I.mul_hs_mem_tc hb hc)
  have h1b : I.memTC (S * b1 * a0 * c1) := by
    rw [mul_assoc S b1 a0, mul_assoc S (b1 * a0) c1]
    exact I.tc_mul_left S (I.mul_hs_mem_tc (I.hs_mul_right a0 hb) hc)
  have h2a : I.memTC (S * c1 * a0 * b1) := by
    rw [mul_assoc S c1 a0, mul_assoc S (c1 * a0) b1]
    exact I.tc_mul_left S (I.mul_hs_mem_tc (I.hs_mul_right a0 hc) hb)
  have h2b : I.memTC (S * a0 * c1 * b1) := by
    rw [mul_assoc (S * a0) c1 b1]
    exact I.tc_mul_left (S * a0) (I.mul_hs_mem_tc hc hb)
  have hexp1 : S * lieBracket a0 b1 * c1 = S * a0 * b1 * c1 - S * b1 * a0 * c1 := by
    dsimp [lieBracket]; noncomm_ring
  have hexp2 : S * lieBracket c1 a0 * b1 = S * c1 * a0 * b1 - S * a0 * c1 * b1 := by
    dsimp [lieBracket]; noncomm_ring
  have h_id1 : I.tr ⟨S * c1 * a0 * b1, h2a⟩ = -I.tr ⟨S * a0 * b1 * c1, h1a⟩ := by
    have hc_hs : I.memHS (S * c1) := I.hs_mul_left S hc
    have hab_hs : I.memHS (a0 * b1) := I.hs_mul_left a0 hb
    have hcyc := I.tr_cyclic_hs hc_hs hab_hs
    have hL : (S * c1) * (a0 * b1) = S * c1 * a0 * b1 := by noncomm_ring
    have hcomm : a0 * S = S * a0 := (cartanInvolution_comm_even P hP a).symm
    have hanti_b : b1 * S = -(S * b1) := by
      have := congrArg Neg.neg (cartanInvolution_anticomm_odd P hP b)
      simpa using this.symm
    have hR : (a0 * b1) * (S * c1) = -(S * a0 * b1 * c1) := by
      calc
        (a0 * b1) * (S * c1) = a0 * (b1 * S) * c1 := by noncomm_ring
        _ = a0 * (-(S * b1)) * c1 := by rw [hanti_b]
        _ = -((a0 * S) * b1 * c1) := by noncomm_ring
        _ = -(S * a0 * b1 * c1) := by rw [hcomm]
    rw [I.tr_congr _ (I.mul_hs_mem_tc hc_hs hab_hs) hL.symm, hcyc,
        I.tr_congr _ (I.tc_neg h1a) hR, I.tr_neg]
  have h_id2 : I.tr ⟨S * a0 * c1 * b1, h2b⟩ = -I.tr ⟨S * b1 * a0 * c1, h1b⟩ := by
    have hsac_hs : I.memHS (S * a0 * c1) := by
      rw [mul_assoc]; exact I.hs_mul_left S (I.hs_mul_left a0 hc)
    have hcyc := I.tr_cyclic_hs hsac_hs hb
    have hL : (S * a0 * c1) * b1 = S * a0 * c1 * b1 := rfl
    have hanti_b : b1 * S = -(S * b1) := by
      have := congrArg Neg.neg (cartanInvolution_anticomm_odd P hP b)
      simpa using this.symm
    have hR : b1 * (S * a0 * c1) = -(S * b1 * a0 * c1) := by
      calc
        b1 * (S * a0 * c1) = (b1 * S) * a0 * c1 := by noncomm_ring
        _ = (-(S * b1)) * a0 * c1 := by rw [hanti_b]
        _ = -(S * b1 * a0 * c1) := by noncomm_ring
    rw [I.tr_congr _ (I.mul_hs_mem_tc hsac_hs hb) hL.symm, hcyc,
        I.tr_congr _ (I.tc_neg h1b) hR, I.tr_neg]
  rw [I.tr_congr _ (I.tc_sub h1a h1b) hexp1, I.tr_sub h1a h1b,
    I.tr_congr _ (I.tc_sub h2a h2b) hexp2, I.tr_sub h2a h2b, h_id1, h_id2]
  abel

/-- **Exact Lie 2-Cocycle (Jacobi) Identity:**
`ω_PS([X, Y], Z) + ω_PS([Y, Z], X) + ω_PS([Z, X], Y) = 0` on `gl_res(A, P, I_HS)`. -/
theorem psCocycle_jacobi (hP : P * P = P) (X Y Z : GlRes P I) :
    psCocycle P I (glResBracket P I hP X Y) Z +
      psCocycle P I (glResBracket P I hP Y Z) X +
      psCocycle P I (glResBracket P I hP Z X) Y = 0 := by
  let splitBracket : ∀ U V W : GlRes P I,
      psCocycle P I (glResBracket P I hP U V) W =
        I.tr ⟨cartanInvolution P * lieBracket (peirceEven P U.1) (peirceOdd P V.1) * peirceOdd P W.1,
          by rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc
            (I.hs_sub (I.hs_mul_left _ V.2) (I.hs_mul_right _ V.2)) W.2)⟩ +
        I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P U.1) (peirceEven P V.1) * peirceOdd P W.1,
          by rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc
            (I.hs_sub (I.hs_mul_right _ U.2) (I.hs_mul_left _ U.2)) W.2)⟩ := by
    intro U V W
    dsimp [psCocycle, glResBracket]
    have hsplit : cartanInvolution P * peirceOdd P (lieBracket U.1 V.1) * peirceOdd P W.1 =
        cartanInvolution P * lieBracket (peirceEven P U.1) (peirceOdd P V.1) * peirceOdd P W.1 +
          cartanInvolution P * lieBracket (peirceOdd P U.1) (peirceEven P V.1) * peirceOdd P W.1 := by
      rw [peirceOdd_lieBracket P hP U.1 V.1]; noncomm_ring
    have hm1 : I.memTC (cartanInvolution P * lieBracket (peirceEven P U.1) (peirceOdd P V.1) * peirceOdd P W.1) := by
      rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc
        (I.hs_sub (I.hs_mul_left _ V.2) (I.hs_mul_right _ V.2)) W.2)
    have hm2 : I.memTC (cartanInvolution P * lieBracket (peirceOdd P U.1) (peirceEven P V.1) * peirceOdd P W.1) := by
      rw [mul_assoc]; exact I.tc_mul_left _ (I.mul_hs_mem_tc
        (I.hs_sub (I.hs_mul_right _ U.2) (I.hs_mul_left _ U.2)) W.2)
    rw [I.tr_congr _ (I.tc_add hm1 hm2) hsplit, I.tr_add hm1 hm2]
  rw [splitBracket X Y Z, splitBracket Y Z X, splitBracket Z X Y]
  have hA := jacobi_even_block_cancel P I hP X.1 Y.1 Z.1 Y.2 Z.2
  have hB := jacobi_even_block_cancel P I hP Y.1 Z.1 X.1 Z.2 X.2
  have hC := jacobi_even_block_cancel P I hP Z.1 X.1 Y.1 X.2 Y.2
  calc
    (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P X.1) (peirceOdd P Y.1) * peirceOdd P Z.1, _⟩ +
      I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P X.1) (peirceEven P Y.1) * peirceOdd P Z.1, _⟩) +
      (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P Y.1) (peirceOdd P Z.1) * peirceOdd P X.1, _⟩ +
        I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P Y.1) (peirceEven P Z.1) * peirceOdd P X.1, _⟩) +
      (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P Z.1) (peirceOdd P X.1) * peirceOdd P Y.1, _⟩ +
        I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P Z.1) (peirceEven P X.1) * peirceOdd P Y.1, _⟩)
      = (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P X.1) (peirceOdd P Y.1) * peirceOdd P Z.1, _⟩ +
          I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P Z.1) (peirceEven P X.1) * peirceOdd P Y.1, _⟩) +
        (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P Y.1) (peirceOdd P Z.1) * peirceOdd P X.1, _⟩ +
          I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P X.1) (peirceEven P Y.1) * peirceOdd P Z.1, _⟩) +
        (I.tr ⟨cartanInvolution P * lieBracket (peirceEven P Z.1) (peirceOdd P X.1) * peirceOdd P Y.1, _⟩ +
          I.tr ⟨cartanInvolution P * lieBracket (peirceOdd P Y.1) (peirceEven P Z.1) * peirceOdd P X.1, _⟩) := by
          abel
    _ = 0 := by rw [hA, hB, hC, add_zero, add_zero]

end RestrictedLieAlgebra

section FiniteCoboundaryCollapse

/-- **Finite-Dimensional Coboundary Collapse (`I_TC = A`):**
Whenever a full cyclic trace `trFull : A →+ k` exists on `A`,
`ω_PS(X, Y) = trFull(S X₁ Y₁) = trFull(P [X, Y])` (the coboundary of `λ(X) = trFull(P X)`). -/
theorem fullTrace_psCocycle_eq_coboundary {A k : Type*} [Ring A] [AddCommGroup k]
    (P : A) (hP : P * P = P) (trFull : A →+ k)
    (hcyc : ∀ a b : A, trFull (a * b) = trFull (b * a)) (X Y : A) :
    trFull (cartanInvolution P * peirceOdd P X * peirceOdd P Y) =
      trFull (P * lieBracket X Y) := by
  have hmat : cartanInvolution P * peirceOdd P X * peirceOdd P Y =
      P * X * (1 - P) * Y * P - (1 - P) * X * P * Y * (1 - P) := by
    have hp1 : P * (1 - P) = 0 := by
      calc P * (1 - P) = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hp2 : (1 - P) * P = 0 := by
      calc (1 - P) * P = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hq : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = 1 - (P + P) + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP]; noncomm_ring
    dsimp [cartanInvolution, peirceOdd]
    simp only [two_mul]
    have hleft : (P + P - 1) * (P * X * (1 - P) + (1 - P) * X * P) =
        P * X * (1 - P) - (1 - P) * X * P := by
      calc (P + P - 1) * (P * X * (1 - P) + (1 - P) * X * P)
          = ((P * P) * X * (1 - P) + (P * (1 - P)) * X * P) +
            ((P * P) * X * (1 - P) + (P * (1 - P)) * X * P) -
            (P * X * (1 - P) + (1 - P) * X * P) := by noncomm_ring
        _ = P * X * (1 - P) - (1 - P) * X * P := by rw [hP, hp1]; noncomm_ring
    rw [hleft]
    calc (P * X * (1 - P) - (1 - P) * X * P) * (P * Y * (1 - P) + (1 - P) * Y * P)
        = P * X * ((1 - P) * P) * Y * (1 - P) + P * X * ((1 - P) * (1 - P)) * Y * P -
          (1 - P) * X * (P * P) * Y * (1 - P) - (1 - P) * X * (P * (1 - P)) * Y * P := by
            noncomm_ring
      _ = P * X * (1 - P) * Y * P - (1 - P) * X * P * Y * (1 - P) := by
            rw [hp2, hq, hP, hp1]; noncomm_ring
  have ht1 : trFull (P * X * (1 - P) * Y * P) =
      trFull (P * X * Y) - trFull (P * X * P * Y) := by
    calc
      trFull (P * X * (1 - P) * Y * P)
        = trFull (P * (P * X * (1 - P) * Y)) := hcyc (P * X * (1 - P) * Y) P |>.symm ▸ by
            rw [← mul_assoc]
      _ = trFull (P * X * Y - P * X * P * Y) := by
            congr 1
            calc
              P * (P * X * (1 - P) * Y) = (P * P) * X * (1 - P) * Y := by noncomm_ring
              _ = P * X * Y - P * X * P * Y := by rw [hP]; noncomm_ring
      _ = trFull (P * X * Y) - trFull (P * X * P * Y) := trFull.map_sub _ _
  have ht2 : trFull ((1 - P) * X * P * Y * (1 - P)) =
      trFull (X * P * Y) - trFull (P * X * P * Y) := by
    have hq : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = 1 - (P + P) + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; noncomm_ring
    calc
      trFull ((1 - P) * X * P * Y * (1 - P))
        = trFull ((1 - P) * ((1 - P) * X * P * Y)) := hcyc _ (1 - P) |>.symm ▸ by
            rw [← mul_assoc]
      _ = trFull (X * P * Y - P * X * P * Y) := by
            congr 1
            calc
              (1 - P) * ((1 - P) * X * P * Y) = ((1 - P) * (1 - P)) * X * P * Y := by noncomm_ring
              _ = X * P * Y - P * X * P * Y := by rw [hq]; noncomm_ring
      _ = trFull (X * P * Y) - trFull (P * X * P * Y) := trFull.map_sub _ _
  have hrhs : trFull (P * lieBracket X Y) = trFull (P * X * Y) - trFull (X * P * Y) := by
    dsimp [lieBracket]
    have hsplit : P * (X * Y - Y * X) = P * X * Y - P * Y * X := by noncomm_ring
    have hxy : trFull (P * Y * X) = trFull (X * P * Y) := by
      calc
        trFull (P * Y * X) = trFull (X * (P * Y)) := hcyc (P * Y) X
        _ = trFull (X * P * Y) := by rw [mul_assoc]
    rw [hsplit, trFull.map_sub, hxy]
  rw [hmat, trFull.map_sub, ht1, ht2, hrhs]
  abel

end FiniteCoboundaryCollapse

section SchattenPeirceDataBridge

open InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle (SchattenPeirceData)

/-- Construct a `TraceIdealPair A k` directly from any `SchattenPeirceData A k` satisfying
trace cyclicity on `I₂ × I₂`. -/
def traceIdealPairOfSchattenPeirceData {A k : Type*} [Ring A] [AddCommGroup k]
    (S : SchattenPeirceData A k)
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u)) :
    TraceIdealPair A k where
  I_HS := S.I2
  hs_mul_left a {_} hx := S.I2_mul_left a hx
  hs_mul_right {_} a hx := S.I2_mul_right a hx
  I_TC := S.I1
  tc_mul_left a {_} ht := S.I1_mul_left a ht
  tc_mul_right {_} a ht := S.I1_mul_right a ht
  mul_hs_mem_tc hx hy := S.I2_mul_I2 hx hy
  tr := S.τ.comp S.I1.subtype
  tr_cyclic_hs hx hy := hτ2 hx hy
  tr_cyclic_left a {_} ht := S.τ_comm_I1 a ht

theorem inGRes_iff_peirceOdd_mem_I2 {A k : Type*} [Ring A] [AddCommGroup k]
    (S : SchattenPeirceData A k) (x : A) :
    S.inGRes x ↔ peirceOdd S.P x ∈ S.I2 := by
  have h1 : S.P * x - x * S.P = cartanInvolution S.P * peirceOdd S.P x :=
    lieBracket_proj_eq_cartan_mul_odd S.P S.idem x
  have h2 : peirceOdd S.P x = cartanInvolution S.P * (S.P * x - x * S.P) := by
    rw [h1, ← mul_assoc, cartanInvolution_sq S.P S.idem, one_mul]
  constructor
  · intro hx
    rw [h2]
    exact S.I2_mul_left (cartanInvolution S.P) hx
  · intro hx
    change S.P * x - x * S.P ∈ S.I2
    rw [h1]
    exact S.I2_mul_left (cartanInvolution S.P) hx

/-- Exact equality between `PressleySegalCocycleBridge.psCocycle` and
`AlgebraicSchattenSchwingerCocycle.schwingerCocycle` on `GlRes`. -/
theorem psCocycle_eq_schwingerCocycle {A k : Type*} [Ring A] [AddCommGroup k]
    (S : SchattenPeirceData A k)
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u))
    (X Y : GlRes S.P (traceIdealPairOfSchattenPeirceData S hτ2)) :
    psCocycle S.P (traceIdealPairOfSchattenPeirceData S hτ2) X Y =
      S.schwingerCocycle X.1 Y.1 := by
  have hx : S.inGRes X.1 := (inGRes_iff_peirceOdd_mem_I2 S X.1).mpr X.2
  have hy : S.inGRes Y.1 := (inGRes_iff_peirceOdd_mem_I2 S Y.1).mpr Y.2
  rw [S.schwingerCocycle_eq_neg_Z_comm hτ2 hx hy]
  have hsign := cartanInvolution_mul_comm_eq S.P S.idem X.1 Y.1
  dsimp [psCocycle, traceIdealPairOfSchattenPeirceData]
  congr 1
  simpa [cartanInvolution, lieBracket, mul_assoc] using hsign.symm

end SchattenPeirceDataBridge

end TraceIdealAndGlRes

end InfoGeometry.Canonical.PressleySegalCocycleBridge
