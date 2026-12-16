/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.FiniteAbelianFourierTransform
import InfoGeometry.Algebraic.BraidRademacherObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Atiyah (1987) Signature Cocycle, Dedekind Sums, Rademacher Formula, and Shimizu Form

Formalizes the algebraic and finite-Fourier core of Michael Atiyah's 1987 paper
*"The Logarithm of the Dedekind η-Function"* (*Math. Ann.* 278, 335–380):

1. **`U(1)` signature 2-cocycle (Eq. 2.2–2.6) & Proposition (2.15):**
   the sawtooth function `((x))`, the 2-cocycle `u1Cocycle x y ∈ {-1, 0, 1}`, its
   cocycle and antisymmetry identities, and the 5-line dihedral cancellation proof
   `atiyah_prop_2_15` (`β = 0` on hyperbolic `U(1, 1)` elements).
2. **Dedekind sums & Rademacher's cotangent formula (Eq. 1.2, 1.5):**
   exact evaluation of the discrete Fourier transform of `k ↦ ((k / c))` over `ZMod c`
   as `(I / 2) * cot (π m / c)` and deduction of Rademacher's cotangent identity via
   `InfoGeometry.Algebraic.FiniteAbelianFourier.plancherel_inner`.
3. **Meyer's `φ(A)` & Rademacher's `ψ(A) = -3 φ(A)` (Eq. 1.4, 1.6, 6.14, 6.17):**
   explicit values on `1`, `T`, `S`, `-I`, the order-3 elliptic `E₃ = !![-1, -1; 1, 0]`,
   and the witness pair `witnessA`, `witnessB`, yielding the unconditional mod-5
   non-descent theorem `rademacherPsi_no_mod5_descent`.
4. **Shimizu indefinite quadratic form `N_A(Y, X)` (Eq. 5.34, 5.48):**
   exact `SL(2, ℤ)`-invariance and discriminant `(a + d)^2 - 4`.
-/

noncomputable section

namespace InfoGeometry.Algebraic.AtiyahDedekind

open scoped BigOperators
open InfoGeometry.Algebraic.FiniteAbelianFourier
open InfoGeometry.Algebraic.BraidRademacherObstruction

section SawtoothAndU1Cocycle

/-- Atiyah's normalized sawtooth function `((x))`: `0` on integers and `fract x - 1/2`
otherwise (Eq. 1.2, 2.6). -/
def sawtooth (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

theorem sawtooth_intCast (k : ℤ) : sawtooth (k : ℝ) = 0 := by
  simp only [sawtooth, Int.fract_intCast, ↓reduceIte]

theorem sawtooth_zero : sawtooth 0 = 0 := by
  simpa using sawtooth_intCast 0

theorem sawtooth_add_intCast (x : ℝ) (k : ℤ) : sawtooth (x + k) = sawtooth x := by
  simp only [sawtooth, Int.fract_add_intCast]

theorem sawtooth_intCast_add (k : ℤ) (x : ℝ) : sawtooth ((k : ℝ) + x) = sawtooth x := by
  rw [add_comm, sawtooth_add_intCast]

private theorem fract_neg_of_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    Int.fract (-x) = 1 - Int.fract x := by
  have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) hx.symm
  have hlt : Int.fract x < 1 := Int.fract_lt_one x
  have hdecomp : -x = (1 - Int.fract x) + ((-⌊x⌋ - 1 : ℤ) : ℝ) := by
    have hf := Int.fract_add_floor x
    push_cast
    linarith
  rw [hdecomp, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

theorem sawtooth_neg (x : ℝ) : sawtooth (-x) = -sawtooth x := by
  by_cases hx : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := Int.fract_neg_eq_zero.mpr hx
    simp only [sawtooth, hx, hneg, ↓reduceIte, neg_zero]
  · have hneg_val := fract_neg_of_ne_zero hx
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have hneg_ne' : 1 - Int.fract x ≠ 0 := by linarith
    simp only [sawtooth, hneg_val]
    split_ifs <;> first | contradiction | ring

theorem sawtooth_div_nat {k c : ℕ} (hk0 : 0 < k) (hkc : k < c) :
    sawtooth ((k : ℝ) / c) = (k : ℝ) / c - 1 / 2 := by
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (lt_trans hk0 hkc)
  have hpos : 0 < (k : ℝ) / c := div_pos (Nat.cast_pos.mpr hk0) hc0
  have hlt : (k : ℝ) / c < 1 := (div_lt_one hc0).mpr (by exact_mod_cast hkc)
  have hfr : Int.fract ((k : ℝ) / c) = (k : ℝ) / c := Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
  have hne : Int.fract ((k : ℝ) / c) ≠ 0 := by linarith
  rw [sawtooth]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [hfr]

/-- Signature 2-cocycle `τ(x, y) = 2 * (((x + y)) - ((x)) - ((y)))` lifted from `U(1) = ℝ / ℤ`
(Atiyah Eq. 2.6). -/
def u1Cocycle (x y : ℝ) : ℝ :=
  2 * (sawtooth (x + y) - sawtooth x - sawtooth y)

theorem u1Cocycle_comm (x y : ℝ) : u1Cocycle x y = u1Cocycle y x := by
  dsimp only [u1Cocycle]
  rw [add_comm x y]
  ring

theorem u1Cocycle_zero_left (y : ℝ) : u1Cocycle 0 y = 0 := by
  simp only [u1Cocycle, zero_add, sawtooth_zero]
  ring

theorem u1Cocycle_neg_self (x : ℝ) : u1Cocycle x (-x) = 0 := by
  simp only [u1Cocycle, add_neg_cancel, sawtooth_zero, sawtooth_neg]
  ring

theorem u1Cocycle_neg_neg (x y : ℝ) : u1Cocycle (-x) (-y) = -u1Cocycle x y := by
  dsimp only [u1Cocycle]
  rw [show -x + -y = -(x + y) by ring, sawtooth_neg, sawtooth_neg, sawtooth_neg]
  ring

theorem u1Cocycle_cocycle (x y z : ℝ) :
    u1Cocycle x y + u1Cocycle (x + y) z = u1Cocycle x (y + z) + u1Cocycle y z := by
  dsimp only [u1Cocycle]
  rw [add_assoc x y z]
  ring

theorem u1Cocycle_mem_ternary (x y : ℝ) : u1Cocycle x y ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp only [u1Cocycle]
  have hx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hy1 : Int.fract y < 1 := Int.fract_lt_one y
  have hxy : Int.fract (x + y) = Int.fract (Int.fract x + Int.fract y) := by
    have h1 : x + y = (Int.fract x + Int.fract y) + ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) := by
      have fx := Int.fract_add_floor x
      have fy := Int.fract_add_floor y
      push_cast
      linarith
    rw [h1, Int.fract_add_intCast]
  by_cases hx : Int.fract x = 0
  · have : sawtooth (x + y) = sawtooth y := by
      simp only [sawtooth, hxy, hx, zero_add, Int.fract_fract]
    simp only [sawtooth, hx, ↓reduceIte] at this ⊢
    rw [this]
    right; left; ring
  · by_cases hy : Int.fract y = 0
    · have : sawtooth (x + y) = sawtooth x := by
        simp only [sawtooth, hxy, hy, add_zero, Int.fract_fract]
      simp only [sawtooth, hy, ↓reduceIte] at this ⊢
      rw [this]
      right; left; ring
    · have hx_pos : 0 < Int.fract x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hy_pos : 0 < Int.fract y := lt_of_le_of_ne hy0 (Ne.symm hy)
      have s1 : sawtooth x = Int.fract x - 1 / 2 := by
        rw [sawtooth]; split_ifs; rfl
      have s2 : sawtooth y = Int.fract y - 1 / 2 := by
        rw [sawtooth]; split_ifs; rfl
      rw [s1, s2]
      rcases lt_trichotomy (Int.fract x + Int.fract y) 1 with hlt | heq | hgt
      · have hfr : Int.fract (x + y) = Int.fract x + Int.fract y := by
          rw [hxy]
          exact Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
        have hne : Int.fract (x + y) ≠ 0 := by linarith
        have s12 : sawtooth (x + y) = Int.fract x + Int.fract y - 1 / 2 := by
          rw [sawtooth, hfr]
          split_ifs <;> linarith
        rw [s12]
        right; right
        rw [Set.mem_singleton_iff]
        ring
      · have hfr : Int.fract (x + y) = 0 := by
          rw [hxy, heq, Int.fract_one]
        have s12 : sawtooth (x + y) = 0 := by
          simp only [sawtooth, hfr, ↓reduceIte]
        rw [s12]
        right; left
        linarith
      · have hsub : Int.fract (x + y) = Int.fract x + Int.fract y - 1 := by
          rw [hxy, ← Int.fract_sub_one]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hne : Int.fract (x + y) ≠ 0 := by linarith
        have s12 : sawtooth (x + y) = Int.fract x + Int.fract y - 1 - 1 / 2 := by
          rw [sawtooth, hsub]
          split_ifs <;> linarith
        rw [s12]
        left; ring

/-- **Atiyah Proposition (2.15)** (p. 348): any `ℤ`-valued function `β(u, v)` arising from
`σ - σ₀` on hyperbolic `U(1, 1)` elements—where `(u, v)` is conjugate to `(-u, -v)` and
`(u, -v)` is conjugate to `(u, v)`, and `β` is independent of `u` at `p = q = 1`—vanishes
identically. -/
theorem atiyah_prop_2_15 (β : ℝ × ℝ → ℤ)
    (hneg : ∀ u v, β (-u, -v) = -β (u, v))
    (hconj : ∀ u v, β (u, -v) = β (u, v))
    (hindep : ∀ u v, β (u, v) = β (0, v)) :
    ∀ u v, β (u, v) = 0 := by
  intro u v
  have h1 : β (0, v) = β (0, -v) := (hconj 0 v).symm
  have h2 : β (0, -v) = -β (0, v) := by
    have := hneg 0 v
    simpa only [neg_zero] using this
  have h0 : β (0, v) = 0 := by omega
  exact (hindep u v).trans h0

end SawtoothAndU1Cocycle

section DedekindSumsAndRademacher

/-- Normalized Dedekind sum `s(a, c) = ∑_{k=0}^{c-1} ((k / c)) ((a k / c))` (Eq. 1.2). -/
def dedekindSum (a : ℤ) (c : ℕ) : ℝ :=
  ∑ k ∈ Finset.range c, sawtooth ((k : ℝ) / c) * sawtooth (((a * k : ℤ) : ℝ) / c)

theorem dedekindSum_zero (a : ℤ) : dedekindSum a 0 = 0 := by
  simp only [dedekindSum, Finset.range_zero, Finset.sum_empty]

theorem dedekindSum_one (a : ℤ) : dedekindSum a 1 = 0 := by
  simp only [dedekindSum, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_div,
    sawtooth_zero, zero_mul]

theorem dedekindSum_neg (a : ℤ) (c : ℕ) : dedekindSum (-a) c = -dedekindSum a c := by
  rw [dedekindSum, dedekindSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (((-a : ℤ) * (k : ℤ) : ℤ) : ℝ) / c = -(((a * k : ℤ) : ℝ) / c) := by
    push_cast
    ring
  rw [h, sawtooth_neg]
  ring

theorem dedekindSum_add_mul (a m : ℤ) (c : ℕ) :
    dedekindSum (a + m * c) c = dedekindSum a c := by
  by_cases hc : c = 0
  · subst hc; simp only [dedekindSum_zero]
  · simp only [dedekindSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv : ((((a + m * c) * k : ℤ) : ℝ) / c) =
        (((a * k : ℤ) : ℝ) / c) + ((m * k : ℤ) : ℝ) := by
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      push_cast
      field_simp [hc0]
    rw [hdiv, sawtooth_add_intCast]

section RademacherCotangent

/-- Complex-valued sawtooth array on `ZMod c`. -/
def fSaw (c : ℕ) (x : ZMod c) : ℂ :=
  (sawtooth ((x.val : ℝ) / c) : ℂ)

/-- Scaled complex sawtooth array `x ↦ ((a x / c))` on `ZMod c`. -/
def fSawMul (a : ℤ) (c : ℕ) (x : ZMod c) : ℂ :=
  (sawtooth (((a * (x.val : ℤ) : ℤ) : ℝ) / c) : ℂ)

private theorem cast_zmod_val_sub_div {c : ℕ} [NeZero c] (z : ℤ) :
    ∃ q : ℤ, (((z : ZMod c).val : ℝ) / c) = ((z : ℝ) / c) + (q : ℝ) := by
  have hdvd : (c : ℤ) ∣ (((z : ZMod c).val : ℤ) - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hqR : ((z : ZMod c).val : ℝ) = (z : ℝ) + (c : ℝ) * (q : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hq
    push_cast at this
    linarith
  rw [hqR]
  field_simp [hc0]

theorem fSawMul_eq_fSaw_mul (a : ℤ) (c : ℕ) [NeZero c] (x : ZMod c) :
    fSawMul a c x = fSaw c ((a : ZMod c) * x) := by
  dsimp only [fSawMul, fSaw]
  congr 1
  have hmod : ((a : ZMod c) * x) = (((a * (x.val : ℤ) : ℤ) : ZMod c)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hmod]
  obtain ⟨q, hq⟩ := cast_zmod_val_sub_div (c := c) (a * (x.val : ℤ))
  rw [hq, sawtooth_add_intCast]

private theorem zmodAddEquiv_apply_val {c : ℕ} [NeZero c] (m x : ZMod c) :
    (AddChar.zmodAddEquiv m x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (((m.val : ℤ) * (x.val : ℤ) : ℤ) : ℝ) / c) := by
  have hm : m = ((m.val : ℤ) : ZMod c) := by simp
  have hx : x = ((x.val : ℤ) : ZMod c) := by simp
  conv_lhs => rw [hm, hx, AddChar.zmodAddEquiv_apply]
  change (AddChar.zmod c (m.val : ℤ) (x.val : ℤ) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

private theorem star_zmodAddEquiv_pow {c : ℕ} [NeZero c] (m : ZMod c) (k : ℕ) :
    star ((AddChar.zmodAddEquiv m (k : ZMod c) : ℂ)) =
      (star ((AddChar.zmodAddEquiv m (1 : ZMod c) : ℂ))) ^ k := by
  have hk : (k : ZMod c) = k • (1 : ZMod c) := by simp
  rw [hk, AddChar.map_nsmul_eq_pow, star_pow]

private theorem geom_weighted_sum (ω : ℂ) :
    ∀ n : ℕ, (1 - ω) * ∑ k ∈ Finset.range (n + 1), (k : ℂ) * ω ^ k =
      (∑ k ∈ Finset.range (n + 1), ω ^ k) - 1 - (n : ℂ) * ω ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ _ (n + 1), mul_add, geom_weighted_sum ω n]
    conv_rhs => rw [Finset.sum_range_succ _ (n + 1)]
    push_cast
    ring

private theorem zmod_sum_univ {c : ℕ} [NeZero c] {β : Type*} [AddCommMonoid β]
    (f : ZMod c → β) :
    ∑ x : ZMod c, f x = ∑ k ∈ Finset.range c, f (k : ZMod c) := by
  cases c with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    calc
      ∑ x : ZMod (n + 1), f x
          = ∑ x : Fin (n + 1), f (x.val : ZMod (n + 1)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              congr 1
              exact (ZMod.natCast_zmod_val x).symm
      _ = ∑ k ∈ Finset.range (n + 1), f (k : ZMod (n + 1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => f (k : ZMod (n + 1)))]

private theorem fSaw_fourier_zero (c : ℕ) [NeZero c] :
    fourierTransform (fSaw c) (AddChar.zmodAddEquiv (0 : ZMod c)) = 0 := by
  simp only [fourierTransform, map_zero, AddChar.zero_apply, star_one, mul_one, fSaw]
  rw [zmod_sum_univ]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · exact absurd rfl (NeZero.ne 0)
  have hval : ∀ k ∈ Finset.range c,
      (sawtooth ((((k : ZMod c).val : ℕ) : ℝ) / c) : ℂ) = (sawtooth ((k : ℝ) / c) : ℂ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ZMod.val_natCast_of_lt hk]
  rw [Finset.sum_congr rfl hval]
  have hre : (∑ k ∈ Finset.range c, sawtooth ((k : ℝ) / c)) = 0 := by
    rw [Finset.sum_range_eq_add_Ico _ hcpos, Nat.cast_zero, zero_div, sawtooth_zero, zero_add]
    have hsplit : ∀ k ∈ Finset.Ico 1 c, sawtooth ((k : ℝ) / c) = (k : ℝ) / c - 1 / 2 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact sawtooth_div_nat hk.1 hk.2
    rw [Finset.sum_congr rfl hsplit]
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
    have hid : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_sub_one]
          ring
    have hidR : ∑ k ∈ Finset.Ico 1 c, (k : ℝ) = (c : ℝ) * ((c - 1 : ℕ) : ℝ) / 2 := by
      have hs : ∑ k ∈ Finset.range c, k = ∑ k ∈ Finset.Ico 1 c, k := by
        rw [Finset.sum_range_eq_add_Ico _ hcpos, zero_add]
      have hidR2 : 2 * ∑ k ∈ Finset.Ico 1 c, (k : ℝ) = (c : ℝ) * ((c - 1 : ℕ) : ℝ) := by
        have hid' : (↑(2 * ∑ k ∈ Finset.Ico 1 c, k) : ℝ) = ↑(c * (c - 1)) :=
          congrArg (Nat.cast : ℕ → ℝ) (hs ▸ hid c)
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hid'
      linarith
    calc
      ∑ k ∈ Finset.Ico 1 c, ((k : ℝ) / c - 1 / 2)
          = (∑ k ∈ Finset.Ico 1 c, (k : ℝ)) / c -
              ∑ _k ∈ Finset.Ico 1 c, (1 / 2 : ℝ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_div]
      _ = ((c : ℝ) * ((c - 1 : ℕ) : ℝ) / 2) / c - ((c - 1 : ℕ) : ℝ) * (1 / 2) := by
            rw [hidR, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = 0 := by field_simp [hc0]; ring
  exact_mod_cast hre

private theorem fSaw_fourier_ne_zero {c : ℕ} [NeZero c] {m : ZMod c} (hm : m ≠ 0) :
    fourierTransform (fSaw c) (AddChar.zmodAddEquiv m) =
      (Complex.I / 2) *
        (Real.cos (Real.pi * m.val / c) / Real.sin (Real.pi * m.val / c)) := by
  have hcpos : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm ((ZMod.val_eq_zero m).mp h))
  have hm_lt : m.val < c := ZMod.val_lt m
  let ψ : AddChar (ZMod c) ℂ := AddChar.zmodAddEquiv m
  let ω : ℂ := star (ψ (1 : ZMod c))
  have hω_eq : ω = Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) := by
    dsimp only [ω, ψ]
    have h1 : ((1 : ZMod c).val : ℤ) = 1 := by
      have hc1 : 1 < c ∨ c = 1 := by omega
      rcases hc1 with hc1 | rfl
      · have : Fact (1 < c) := ⟨hc1⟩
        simp only [ZMod.val_one, Nat.cast_one]
      · exact absurd (Subsingleton.elim m 0) hm
    have hv := zmodAddEquiv_apply_val m (1 : ZMod c)
    rw [hv, h1, mul_one, Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, map_ofNat]
    congr 1
    push_cast
    ring
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    have hψ1 : ψ (1 : ZMod c) = 1 := by
      have : star ω = star (1 : ℂ) := congrArg star h1
      simpa only [ω, star_star, star_one] using this
    have hψ_triv : ψ = 0 := by
      ext x
      have hx : x = x.val • (1 : ZMod c) := by simp
      rw [hx, AddChar.map_nsmul_eq_pow, hψ1, one_pow, AddChar.zero_apply]
    have : AddChar.zmodAddEquiv m = AddChar.zmodAddEquiv 0 := by
      simpa only [ψ, map_zero] using hψ_triv
    exact hm (AddChar.zmodAddEquiv.injective this)
  have hω_pow_c : ω ^ c = 1 := by
    dsimp only [ω, ψ]
    rw [← star_pow, ← AddChar.map_nsmul_eq_pow]
    have hcZ : c • (1 : ZMod c) = 0 := by simp
    rw [hcZ, AddChar.map_zero_eq_one, star_one]
  have hsum_ω : ∑ k ∈ Finset.range c, ω ^ k = 0 := by
    rw [geom_sum_eq hω_ne_one, hω_pow_c, sub_self, zero_div]
  have hsum_ω_Ico : ∑ k ∈ Finset.Ico 1 c, ω ^ k = -1 := by
    have hs := Finset.sum_range_eq_add_Ico (fun k => ω ^ k) hcpos
    rw [hsum_ω, pow_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs.symm
  have hweighted : (1 - ω) * ∑ k ∈ Finset.Ico 1 c, ((k : ℂ) / c) * ω ^ k = -1 := by
    have hc_nz : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
    have hsplit : ∑ k ∈ Finset.Ico 1 c, ((k : ℂ) / c) * ω ^ k =
        (c : ℂ)⁻¹ * ∑ k ∈ Finset.range c, (k : ℂ) * ω ^ k := by
      rw [Finset.sum_range_eq_add_Ico _ hcpos, Nat.cast_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit]
    have hc1 : c = (c - 1) + 1 := (Nat.sub_add_cancel hcpos).symm
    have hgw := geom_weighted_sum ω (c - 1)
    rw [← hc1, hsum_ω, hω_pow_c, mul_one, zero_sub] at hgw
    calc
      (1 - ω) * ((c : ℂ)⁻¹ * ∑ k ∈ Finset.range c, (k : ℂ) * ω ^ k)
          = (c : ℂ)⁻¹ * ((1 - ω) * ∑ k ∈ Finset.range c, (k : ℂ) * ω ^ k) := by ring
      _ = (c : ℂ)⁻¹ * (-1 - ((c - 1 : ℕ) : ℂ)) := by rw [hgw]
      _ = (c : ℂ)⁻¹ * (-(c : ℂ)) := by
            have : ((c - 1 : ℕ) : ℂ) = (c : ℂ) - 1 := by
              rw [Nat.cast_sub hcpos, Nat.cast_one]
            rw [this]; ring
      _ = -1 := by field_simp [hc_nz]
  have hFT : fourierTransform (fSaw c) ψ = (1 + ω) / (2 * (ω - 1)) := by
    dsimp only [fourierTransform]
    rw [zmod_sum_univ]
    have hterm : ∀ k ∈ Finset.range c,
        fSaw c (k : ZMod c) * star (ψ (k : ZMod c)) =
          (sawtooth ((k : ℝ) / c) : ℂ) * ω ^ k := fun k hk => by
      rw [Finset.mem_range] at hk
      dsimp only [ω, ψ]
      rw [star_zmodAddEquiv_pow m k]
      simp only [fSaw, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_eq_add_Ico _ hcpos, Nat.cast_zero,
      zero_div, sawtooth_zero, Complex.ofReal_zero, zero_mul, zero_add]
    have hsaw : ∀ k ∈ Finset.Ico 1 c,
        (sawtooth ((k : ℝ) / c) : ℂ) * ω ^ k =
          ((k : ℂ) / c) * ω ^ k - (1 / 2 : ℂ) * ω ^ k := fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [sawtooth_div_nat hk.1 hk.2]
      push_cast
      ring
    rw [Finset.sum_congr rfl hsaw, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ω_Ico]
    have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne_one.symm
    have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne_one
    have hk_val : ∑ k ∈ Finset.Ico 1 c, ((k : ℂ) / c) * ω ^ k = -1 / (1 - ω) :=
      eq_div_of_mul_eq h1ω (by rw [mul_comm]; exact hweighted)
    rw [hk_val]
    field_simp [h1ω, hω1]
    ring
  rw [hFT, hω_eq]
  set α : ℝ := Real.pi * m.val / c
  have hα0 : 0 < α := by
    have : (0 : ℝ) < m.val := by positivity
    have : (0 : ℝ) < c := by positivity
    positivity
  have hαπ : α < Real.pi := by
    dsimp only [α]
    rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one (by positivity)]
    exact_mod_cast hm_lt
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hexp_ne : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have he1 : Complex.exp ((α : ℂ) * Complex.I) *
      Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) =
      Complex.exp (-((α : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [α]
    push_cast
    ring
  have hcos : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I)) =
      2 * (Real.cos α : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hsin : Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin α : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hden : 2 * (Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1) ≠ 0 := by
    intro h0
    apply hω_ne_one
    rw [hω_eq]
    have : Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1 = 0 := by
      simpa using mul_eq_zero.mp h0 |>.resolve_left (by norm_num)
    exact sub_eq_zero.mp this
  rw [div_eq_iff hden]
  apply mul_left_cancel₀ hexp_ne
  calc
    Complex.exp ((α : ℂ) * Complex.I) *
        (1 + Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c))
        = Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I)) := by
            rw [mul_add, mul_one, he1]
    _ = 2 * (Real.cos α : ℂ) := hcos
    _ = Complex.exp ((α : ℂ) * Complex.I) *
          ((Complex.I / 2 * ((Real.cos α : ℂ) / (Real.sin α : ℂ))) *
            (2 * (Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1))) := by
          have hmul : Complex.exp ((α : ℂ) * Complex.I) *
              (2 * (Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1)) =
              -4 * Complex.I * (Real.sin α : ℂ) := by
            calc
              Complex.exp ((α : ℂ) * Complex.I) *
                  (2 * (Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1))
                  = 2 * (Complex.exp ((α : ℂ) * Complex.I) *
                      Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) -
                      Complex.exp ((α : ℂ) * Complex.I)) := by ring
              _ = 2 * (Complex.exp (-((α : ℂ) * Complex.I)) -
                      Complex.exp ((α : ℂ) * Complex.I)) := by rw [he1]
              _ = 2 * (-2 * Complex.I * (Real.sin α : ℂ)) := by rw [hsin]
              _ = -4 * Complex.I * (Real.sin α : ℂ) := by ring
          calc
            2 * (Real.cos α : ℂ)
                = (Complex.I / 2 * ((Real.cos α : ℂ) / (Real.sin α : ℂ))) *
                    (-4 * Complex.I * (Real.sin α : ℂ)) := by
                      have hs : (Real.sin α : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
                      field_simp [hs]
                      rw [Complex.I_sq]
                      ring
            _ = (Complex.I / 2 * ((Real.cos α : ℂ) / (Real.sin α : ℂ))) *
                  (Complex.exp ((α : ℂ) * Complex.I) *
                    (2 * (Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / c) - 1))) := by
                  rw [hmul]
            _ = _ := by ring

private theorem zmodAddEquiv_mul_left {c : ℕ} [NeZero c] (a m x : ZMod c) :
    AddChar.zmodAddEquiv (a * m) x = AddChar.zmodAddEquiv m (a * x) := by
  rw [zmodAddEquiv_apply_val, zmodAddEquiv_apply_val]
  have ham : a * m = (((a.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod c) := by simp
  have hax : a * x = (((a.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod c) := by simp
  rw [ham, hax]
  obtain ⟨q1, hq1⟩ := cast_zmod_val_sub_div (c := c) ((a.val : ℤ) * (m.val : ℤ))
  obtain ⟨q2, hq2⟩ := cast_zmod_val_sub_div (c := c) ((a.val : ℤ) * (x.val : ℤ))
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have e1 : 2 * Real.pi * Complex.I *
      ((((((a.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod c).val : ℤ) * (x.val : ℤ) : ℤ) : ℝ) / c =
      2 * Real.pi * Complex.I *
        ((((a.val : ℤ) * (m.val : ℤ) * (x.val : ℤ) : ℤ) : ℝ) / c) +
      ((q1 * (x.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hq1C : (((((a.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod c).val : ℂ) / c) =
        (((a.val : ℤ) * (m.val : ℤ) : ℤ) : ℂ) / c + (q1 : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_intCast,
        Complex.ofReal_natCast] using congrArg (fun r : ℝ => (r : ℂ)) hq1
    calc
      2 * Real.pi * Complex.I *
          ((((((a.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod c).val : ℤ) * (x.val : ℤ) : ℤ) : ℝ) / c
          = 2 * Real.pi * Complex.I *
              (((((a.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod c).val : ℂ) / c) * (x.val : ℂ) := by
                push_cast; ring
      _ = 2 * Real.pi * Complex.I *
            ((((a.val : ℤ) * (m.val : ℤ) : ℤ) : ℂ) / c + (q1 : ℂ)) * (x.val : ℂ) := by
              rw [hq1C]
      _ = _ := by push_cast; ring
  have e2 : 2 * Real.pi * Complex.I *
      (((m.val : ℤ) * ((((a.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod c).val : ℤ) : ℤ) : ℝ) / c =
      2 * Real.pi * Complex.I *
        ((((a.val : ℤ) * (m.val : ℤ) * (x.val : ℤ) : ℤ) : ℝ) / c) +
      (((m.val : ℤ) * q2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hq2C : (((((a.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod c).val : ℂ) / c) =
        (((a.val : ℤ) * (x.val : ℤ) : ℤ) : ℂ) / c + (q2 : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_intCast,
        Complex.ofReal_natCast] using congrArg (fun r : ℝ => (r : ℂ)) hq2
    calc
      2 * Real.pi * Complex.I *
          (((m.val : ℤ) * ((((a.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod c).val : ℤ) : ℤ) : ℝ) / c
          = 2 * Real.pi * Complex.I * (m.val : ℂ) *
              (((((a.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod c).val : ℂ) / c) := by
                push_cast; ring
      _ = 2 * Real.pi * Complex.I * (m.val : ℂ) *
            ((((a.val : ℤ) * (x.val : ℤ) : ℤ) : ℂ) / c + (q2 : ℂ)) := by
              rw [hq2C]
      _ = _ := by push_cast; ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem cot_zmod_val_mul_eq {c : ℕ} [NeZero c] (a : ℤ) (k : ZMod c) :
    Real.cos (Real.pi * (((a : ZMod c) * k).val : ℝ) / c) /
        Real.sin (Real.pi * (((a : ZMod c) * k).val : ℝ) / c) =
      Real.cos (Real.pi * (a * (k.val : ℤ) : ℤ) / c) /
        Real.sin (Real.pi * (a * (k.val : ℤ) : ℤ) / c) := by
  have hmod : ((a : ZMod c) * k) = (((a * (k.val : ℤ) : ℤ) : ZMod c)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hmod]
  obtain ⟨q, hq⟩ := cast_zmod_val_sub_div (c := c) (a * (k.val : ℤ))
  have harg : Real.pi * ((((a * (k.val : ℤ) : ℤ) : ZMod c).val : ℝ)) / c =
      Real.pi * (a * (k.val : ℤ) : ℤ) / c + q * Real.pi := by
    rw [mul_div_assoc, hq, mul_add, ← mul_div_assoc, mul_comm Real.pi (q : ℝ)]
  rw [harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hneg_pow : ((-1 : ℝ) ^ q) ≠ 0 := zpow_ne_zero q (by norm_num)
  exact mul_div_mul_left _ _ hneg_pow

/-- **Rademacher's cotangent identity (Atiyah Eq. 1.5)** deduced directly via
`FiniteAbelianFourier.plancherel_inner` over `ZMod c`:
for any `c ≥ 1` and `gcd(|a|, c) = 1`,
`4 c s(a, c) = ∑_{k=1}^{c-1} cot(π k / c) cot(π a k / c)`. -/
theorem rademacher_cotangent_formula (a : ℤ) {c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a.natAbs c) :
    4 * (c : ℝ) * dedekindSum a c =
      ∑ k ∈ Finset.Ico 1 c,
        (Real.cos (Real.pi * k / c) / Real.sin (Real.pi * k / c)) *
          (Real.cos (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c) /
            Real.sin (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c)) := by
  have : NeZero c := ⟨hc.ne'⟩
  have ha_unit : IsUnit (a : ZMod c) := by
    have hnat : IsUnit (a.natAbs : ZMod c) := (ZMod.isUnit_iff_coprime a.natAbs c).mpr hcop
    rcases Int.natAbs_eq a with hpos | hneg
    · rw [hpos, Int.cast_natCast]; exact hnat
    · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hnat.neg
  obtain ⟨u, hu⟩ := ha_unit
  have hpl := plancherel_inner (fSaw c) (fSawMul a c)
  have hrhs_l2 : (c : ℂ) * l2Inner (fSaw c) (fSawMul a c) =
      ((c : ℝ) * dedekindSum a c : ℂ) := by
    dsimp only [l2Inner, dedekindSum]
    rw [zmod_sum_univ, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    dsimp only [fSaw, fSawMul]
    rw [ZMod.val_natCast_of_lt hk, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hlhs_zmod : ∑ ψ : AddChar (ZMod c) ℂ,
        star (fourierTransform (fSaw c) ψ) * fourierTransform (fSawMul a c) ψ =
      ∑ k : ZMod c,
        star (fourierTransform (fSaw c) (AddChar.zmodAddEquiv ((a : ZMod c) * k))) *
          fourierTransform (fSaw c) (AddChar.zmodAddEquiv k) := by
    let mu : ZMod c ≃ ZMod c :=
      { toFun := fun k => (u : ZMod c) * k
        invFun := fun k => ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * k
        left_inv := fun k => by simp [← mul_assoc]
        right_inv := fun k => by simp [← mul_assoc] }
    rw [← Equiv.sum_comp AddChar.zmodAddEquiv.toEquiv]
    change ∑ k : ZMod c,
        star (fourierTransform (fSaw c) (AddChar.zmodAddEquiv k)) *
          fourierTransform (fSawMul a c) (AddChar.zmodAddEquiv k) = _
    rw [← Equiv.sum_comp mu]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [mu, Equiv.coe_fn_mk]
    rw [hu]
    refine congrArg (star (fourierTransform (fSaw c) (AddChar.zmodAddEquiv ((a : ZMod c) * k))) * ·) ?_
    dsimp only [fourierTransform]
    calc ∑ x : ZMod c, fSawMul a c x * star ((AddChar.zmodAddEquiv ((a : ZMod c) * k)) x)
        = ∑ x : ZMod c, fSaw c (mu x) * star ((AddChar.zmodAddEquiv k) (mu x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [mu, Equiv.coe_fn_mk]
            rw [hu, fSawMul_eq_fSaw_mul, zmodAddEquiv_mul_left]
      _ = ∑ x : ZMod c, fSaw c x * star ((AddChar.zmodAddEquiv k) x) :=
            Equiv.sum_comp mu (fun y => fSaw c y * star ((AddChar.zmodAddEquiv k) y))
  have hlhs_cot : ∑ k : ZMod c,
        star (fourierTransform (fSaw c) (AddChar.zmodAddEquiv ((a : ZMod c) * k))) *
          fourierTransform (fSaw c) (AddChar.zmodAddEquiv k) =
      ((1 / 4 : ℝ) * ∑ k ∈ Finset.Ico 1 c,
        (Real.cos (Real.pi * k / c) / Real.sin (Real.pi * k / c)) *
          (Real.cos (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c) /
            Real.sin (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c)) : ℂ) := by
    rw [zmod_sum_univ, Finset.sum_range_eq_add_Ico _ hc, Nat.cast_zero,
      fSaw_fourier_zero, mul_zero, zero_add]
    have h14 : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
    rw [h14, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk_ne : (k : ZMod c) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff k c).mp hz
      exact absurd (Nat.le_of_dvd hk.1 hd) (not_le_of_gt hk.2)
    have hak_ne : (a : ZMod c) * (k : ZMod c) ≠ 0 := by
      rw [← hu]
      exact (Units.mul_right_eq_zero u).not.mpr hk_ne
    have hft1 := fSaw_fourier_ne_zero hak_ne
    have hft2 := fSaw_fourier_ne_zero hk_ne
    rw [hft1, hft2]
    have hval_k : (k : ZMod c).val = k := ZMod.val_natCast_of_lt hk.2
    have hcot_ak :
        (Real.cos (Real.pi * (((a : ZMod c) * (k : ZMod c)).val : ℝ) / c) : ℂ) /
            (Real.sin (Real.pi * (((a : ZMod c) * (k : ZMod c)).val : ℝ) / c) : ℂ) =
          (Real.cos (Real.pi * (a * ((k : ZMod c).val : ℤ) : ℤ) / c) : ℂ) /
            (Real.sin (Real.pi * (a * ((k : ZMod c).val : ℤ) : ℤ) / c) : ℂ) := by
      simpa only [Complex.ofReal_div] using
        congrArg (fun r : ℝ => (r : ℂ)) (cot_zmod_val_mul_eq (c := c) a (k : ZMod c))
    rw [hval_k] at hcot_ak ⊢
    rw [hcot_ak]
    simp only [star_mul, Complex.star_def, map_div₀, Complex.conj_I, map_ofNat,
      Complex.conj_ofReal]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div]
    calc
      ((Real.cos (Real.pi * (a * (k : ℤ) : ℤ) / c) : ℂ) /
            (Real.sin (Real.pi * (a * (k : ℤ) : ℤ) / c) : ℂ) * (-Complex.I / 2)) *
          ((Complex.I / 2) * ((Real.cos (Real.pi * k / c) : ℂ) /
            (Real.sin (Real.pi * k / c) : ℂ)))
          = (-(Complex.I * Complex.I) / 4) *
              (((Real.cos (Real.pi * k / c) : ℂ) / (Real.sin (Real.pi * k / c) : ℂ)) *
                ((Real.cos (Real.pi * (a * (k : ℤ) : ℤ) / c) : ℂ) /
                  (Real.sin (Real.pi * (a * (k : ℤ) : ℤ) / c) : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * _ := by rw [Complex.I_mul_I]; ring
  rw [hlhs_zmod, hlhs_cot, ZMod.card c, hrhs_l2] at hpl
  have hreal : (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico 1 c,
      (Real.cos (Real.pi * k / c) / Real.sin (Real.pi * k / c)) *
        (Real.cos (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c) /
          Real.sin (Real.pi * ((a * (k : ℤ) : ℤ) : ℝ) / c)) =
      (c : ℝ) * dedekindSum a c := by
    exact_mod_cast hpl
  linarith

end RademacherCotangent

end DedekindSumsAndRademacher

section MeyerPhiAndRademacherPsi

/-- Real sign function `sgn : ℤ → {-1, 0, 1}`. -/
def realSign (x : ℤ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_neg (x : ℤ) : realSign (-x) = -realSign x := by
  dsimp only [realSign]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- **Meyer's signature invariant `φ(A)`** on `SL(2, ℤ)` (Atiyah Eq. 6.14, 6.17):
- `c ≠ 0`: `-(a + d) / (3 c) + 4 * sgn(c) * s(a, |c|) + sgn(c * (a + d))`
- `c = 0`: `-(a * b) / 3` (since `a = d ∈ {-1, 1}` gives `b / d = a * b`). -/
def meyerPhi (A : SL2Z) : ℝ :=
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  if c = 0 then
    -((a * b : ℤ) : ℝ) / 3
  else
    -((a + d : ℤ) : ℝ) / (3 * (c : ℝ)) +
      4 * realSign c * dedekindSum a c.natAbs +
      realSign (c * (a + d))

/-- **Rademacher's integer-valued class function `ψ(A) = -3 φ(A)`** on `SL(2, ℤ)`
(Atiyah Eq. 1.4, 1.6). -/
def rademacherPsi (A : SL2Z) : ℝ :=
  -3 * meyerPhi A

theorem meyerPhi_neg (A : SL2Z) : meyerPhi (-A) = meyerPhi A := by
  dsimp only [meyerPhi]
  have ha : (-A).1 0 0 = -(A.1 0 0) := rfl
  have hb : (-A).1 0 1 = -(A.1 0 1) := rfl
  have hc : (-A).1 1 0 = -(A.1 1 0) := rfl
  have hd : (-A).1 1 1 = -(A.1 1 1) := rfl
  rw [ha, hb, hc, hd]
  by_cases h0 : A.1 1 0 = 0
  · simp only [h0, neg_zero, ↓reduceIte, neg_mul_neg]
  · have hn0 : -(A.1 1 0) ≠ 0 := neg_ne_zero.mpr h0
    simp only [h0, hn0, ↓reduceIte, Int.natAbs_neg]
    rw [show -(A.1 1 0) * (-A.1 0 0 + -A.1 1 1) = A.1 1 0 * (A.1 0 0 + A.1 1 1) by ring]
    rw [realSign_neg, dedekindSum_neg]
    have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    push_cast
    field_simp [hcR]
    ring

theorem rademacherPsi_neg (A : SL2Z) : rademacherPsi (-A) = rademacherPsi A := by
  simp only [rademacherPsi, meyerPhi_neg]

theorem meyerPhi_one : meyerPhi 1 = 0 := by
  simp only [meyerPhi, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    ↓reduceIte, mul_zero, Int.cast_zero, neg_zero, zero_div]

theorem rademacherPsi_one : rademacherPsi 1 = 0 := by
  simp only [rademacherPsi, meyerPhi_one, mul_zero]

theorem meyerPhi_T : meyerPhi T = -1 / 3 := by
  simp only [meyerPhi, T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, mul_one, Int.cast_one]

theorem rademacherPsi_T : rademacherPsi T = 1 := by
  rw [rademacherPsi, meyerPhi_T]
  norm_num

/-- Elliptic order-4 generator `S = !![0, -1; 1, 0] ∈ SL(2, ℤ)`. -/
def S : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![0, -1; 1, 0] (by rw [Matrix.det_fin_two]; norm_num)

theorem meyerPhi_S : meyerPhi S = 0 := by
  simp only [meyerPhi, S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [dedekindSum_one, realSign]

theorem rademacherPsi_S : rademacherPsi S = 0 := by
  simp only [rademacherPsi, meyerPhi_S, mul_zero]

/-- Elliptic order-3 matrix `E₃ = !![-1, -1; 1, 0] ∈ SL(2, ℤ)` (correcting Atiyah p. 372
faded scan entry; note `E₃ ^ 3 = 1` and `φ(E₃) = -2/3`). -/
def E3 : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![-1, -1; 1, 0] (by rw [Matrix.det_fin_two]; norm_num)

theorem E3_cube : E3 ^ 3 = 1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_mk, E3]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two]

theorem meyerPhi_E3 : meyerPhi E3 = -2 / 3 := by
  simp only [meyerPhi, E3, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [dedekindSum_one, realSign]

theorem rademacherPsi_E3 : rademacherPsi E3 = 2 := by
  rw [rademacherPsi, meyerPhi_E3]
  norm_num

theorem dedekindSum_three_two : dedekindSum 3 2 = 0 := by
  simp only [dedekindSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : sawtooth ((0 : ℕ) / (2 : ℕ)) = 0 := by simp [sawtooth_zero]
  have hdiv : ((1 : ℕ) : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  have hs1 : sawtooth (((1 : ℕ) : ℝ) / (2 : ℕ)) = 0 := by
    rw [sawtooth_div_nat (by norm_num) (by norm_num)]
    norm_num
  simp only [Nat.cast_zero, zero_div, sawtooth_zero, zero_mul, hs1]
  ring

theorem meyerPhi_witnessA : meyerPhi witnessA = -1 / 3 := by
  have ha : witnessA.1 0 0 = 3 := rfl
  have hc : witnessA.1 1 0 = 2 := rfl
  have hd : witnessA.1 1 1 = 5 := rfl
  dsimp only [meyerPhi]
  rw [ha, hc, hd]
  norm_num [dedekindSum_three_two, realSign]

theorem rademacherPsi_witnessA : rademacherPsi witnessA = 1 := by
  rw [rademacherPsi, meyerPhi_witnessA]
  norm_num

theorem dedekindSum_three_seven : dedekindSum 3 7 = -1 / 14 := by
  have hterms : ∀ k ∈ Finset.Ico (1 : ℕ) 7,
      sawtooth ((k : ℝ) / (7 : ℕ)) * sawtooth (((3 * (k : ℤ) : ℤ) : ℝ) / (7 : ℕ)) =
        ((k : ℝ) / 7 - 1 / 2) *
          ((((3 * k) % 7 : ℕ) : ℝ) / 7 - 1 / 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [sawtooth_div_nat hk.1 hk.2]
    congr 1
    have hq : (((3 * (k : ℤ) : ℤ) : ℝ) / (7 : ℕ)) =
        (((3 * k) % 7 : ℕ) : ℝ) / (7 : ℕ) + (((3 * k) / 7 : ℕ) : ℤ) := by
      have hdiv := Nat.div_add_mod (3 * k) 7
      have hR : (7 : ℝ) * ((3 * k / 7 : ℕ) : ℝ) + ((3 * k % 7 : ℕ) : ℝ) = (3 : ℝ) * (k : ℝ) := by
        exact_mod_cast hdiv
      rw [div_eq_iff (by norm_num : ((7 : ℕ) : ℝ) ≠ 0), add_mul,
        div_mul_cancel₀ _ (by norm_num : ((7 : ℕ) : ℝ) ≠ 0),
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast, Nat.cast_ofNat]
      linarith [hR]
    rw [hq, sawtooth_add_intCast]
    rcases hk with ⟨hk1, hk2⟩
    have hm_pos : 0 < (3 * k) % 7 := by interval_cases k <;> decide
    have hm_lt : (3 * k) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    exact sawtooth_div_nat hm_pos hm_lt
  rw [dedekindSum, Finset.sum_range_eq_add_Ico _ (by norm_num), Nat.cast_zero, zero_div,
    sawtooth_zero, zero_mul, zero_add, Finset.sum_congr rfl hterms]
  norm_num [Finset.sum_Ico_succ_top]

theorem meyerPhi_witnessB : meyerPhi witnessB = 1 / 3 := by
  have ha : witnessB.1 0 0 = 3 := rfl
  have hc : witnessB.1 1 0 = 7 := rfl
  have hd : witnessB.1 1 1 = 5 := rfl
  dsimp only [meyerPhi]
  rw [ha, hc, hd]
  norm_num [dedekindSum_three_seven, realSign]

theorem rademacherPsi_witnessB : rademacherPsi witnessB = -1 := by
  rw [rademacherPsi, meyerPhi_witnessB]
  norm_num

/-- **Unconditional Rademacher mod-5 non-descent theorem**:
evaluating `rademacherPsi` concretely on `witnessA` (`+1`) and `witnessB` (`-1`) while
`witnessA ≡ witnessB (mod 5)` proves that Rademacher's invariant does not factor through
reduction modulo `5`. -/
theorem rademacherPsi_no_mod5_descent :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 5) → ℝ,
      ∀ M : SL2Z, rademacherPsi M = g (M.1.map (Int.castRingHom (ZMod 5))) := by
  rintro ⟨g, hg⟩
  have h1 := hg witnessA
  have h2 := hg witnessB
  rw [witnessA_mod5_eq_witnessB_mod5, rademacherPsi_witnessA] at h1
  rw [rademacherPsi_witnessB] at h2
  linarith

end MeyerPhiAndRademacherPsi

section ShimizuQuadraticForm

/-- **Shimizu indefinite binary quadratic form** associated with `A ∈ SL(2, ℤ)`
(Atiyah Eq. 5.34, 5.48): `N_A(Y, X) = c Y^2 + (d - a) X Y - b X^2`. -/
def shimizuForm (A : SL2Z) (Y X : ℤ) : ℤ :=
  A.1 1 0 * Y ^ 2 + (A.1 1 1 - A.1 0 0) * X * Y - A.1 0 1 * X ^ 2

theorem shimizuForm_invariant (A : SL2Z) (Y X : ℤ) :
    shimizuForm A (A.1 0 0 * Y + A.1 0 1 * X) (A.1 1 0 * Y + A.1 1 1 * X) =
      shimizuForm A Y X := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact h
  dsimp only [shimizuForm]
  calc
    A.1 1 0 * (A.1 0 0 * Y + A.1 0 1 * X) ^ 2 +
          (A.1 1 1 - A.1 0 0) * (A.1 1 0 * Y + A.1 1 1 * X) *
            (A.1 0 0 * Y + A.1 0 1 * X) -
          A.1 0 1 * (A.1 1 0 * Y + A.1 1 1 * X) ^ 2
        = (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) *
            (A.1 1 0 * Y ^ 2 + (A.1 1 1 - A.1 0 0) * X * Y - A.1 0 1 * X ^ 2) := by ring
    _ = _ := by rw [hdet, one_mul]

/-- Discriminant of `N_A(Y, X)` equals `(Tr A)^2 - 4`, separating elliptic/parabolic/hyperbolic
elements (Atiyah p. 365). -/
theorem shimizuForm_discriminant (A : SL2Z) :
    (A.1 1 1 - A.1 0 0) ^ 2 + 4 * A.1 1 0 * A.1 0 1 =
      (A.1 0 0 + A.1 1 1) ^ 2 - 4 := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact h
  calc
    (A.1 1 1 - A.1 0 0) ^ 2 + 4 * A.1 1 0 * A.1 0 1
        = (A.1 0 0 + A.1 1 1) ^ 2 - 4 * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by ring
    _ = (A.1 0 0 + A.1 1 1) ^ 2 - 4 := by rw [hdet, mul_one]

end ShimizuQuadraticForm

end InfoGeometry.Algebraic.AtiyahDedekind
