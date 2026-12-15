/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Perfection
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
# Projective Frobenius Perfection, Nilpotent Contrast & Binary Golay Cyclotomic Orbit

Separates Mathlib's inverse-limit perfection (`Perfection R p`, i.e., Fontaine's projective
tilt `lim_{← φ} R`) from reduced/direct-limit behavior and connects finite-field Frobenius
symmetries to the binary `[23, 12, 7]` / extended `[24, 12, 8]` Golay cyclotomic factor:

1. **Projective `Perfection R p` Equivalence:**
   For any `[CommRing R] [Fact p.Prime] [CharP R p]`, proves inverse laws for
   `Perfection.pthRoot R p` and constructs `perfectionEquivOfPerfect : Perfection R p ≃+* R`
   (and specialization `perfectionEquivFiniteField` for any finite field `F`).
2. **Contrast with Nilpotents (`DualNumber (ZMod p)`):**
   Proves `frobenius (DualNumber (ZMod p)) p DualNumber.eps = 0`, shows every element of
   `Perfection (DualNumber (ZMod p)) p` has zero nilpotent (`snd`) component at every stage `n`,
   and constructs the explicit isomorphism
   `perfectionDualNumberEquivZMod : Perfection (DualNumber (ZMod p)) p ≃+* ZMod p`.
3. **Binary Golay Cyclotomic Frobenius Certificate:**
   Proves `golayPoly ∣ (X ^ 23 - 1)` in `(ZMod 2)[X]` via its exact complementary factor
   `golayCofactor`, together with `(2 : ZMod 23) ^ 11 = 1` and exact Frobenius orbit order `11`.
-/

namespace InfoGeometry.Algebraic.FrobeniusGolayPerfection

/-! ### 1. Projective `Perfection R p` & Perfect / Finite-Field Collapse -/

section ProjectivePerfection

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem perfection_pthRoot_comp_frobenius :
    (Perfection.pthRoot R p).comp (frobenius (Perfection R p) p) = RingHom.id _ :=
  Perfection.pthRoot_frobenius

theorem perfection_frobenius_comp_pthRoot :
    (frobenius (Perfection R p) p).comp (Perfection.pthRoot R p) = RingHom.id _ :=
  Perfection.frobenius_pthRoot

/-- Canonical ring isomorphism `Perfection R p ≃+* R` whenever `R` is already perfect
(sending `f ↦ coeff R p 0 f` and `r ↦ (r^{1/p^n})_n`). -/
noncomputable def perfectionEquivOfPerfect [PerfectRing R p] : Perfection R p ≃+* R where
  toFun := Perfection.coeff R p 0
  map_mul' := (Perfection.coeff R p 0).map_mul
  map_add' := (Perfection.coeff R p 0).map_add
  invFun := Perfection.lift p R R (RingHom.id R)
  left_inv f := by
    apply Perfection.ext
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        Perfection.coeff R p (n + 1)
            (Perfection.lift p R R (RingHom.id R) (Perfection.coeff R p 0 f))
            = (frobeniusEquiv R p).symm
                (Perfection.coeff R p n
                  (Perfection.lift p R R (RingHom.id R) (Perfection.coeff R p 0 f))) := by
              change (frobeniusEquiv R p).symm^[n + 1] (Perfection.coeff R p 0 f) =
                (frobeniusEquiv R p).symm
                  ((frobeniusEquiv R p).symm^[n] (Perfection.coeff R p 0 f))
              exact Function.iterate_succ_apply' _ _ _
        _ = (frobeniusEquiv R p).symm (Perfection.coeff R p n f) := by rw [ih]
        _ = Perfection.coeff R p (n + 1) f := by
              apply (frobeniusEquiv R p).injective
              simp only [RingEquiv.apply_symm_apply]
              exact (Perfection.coeff_pow_p' f n).symm
  right_inv r := by
    rfl

/-- For any finite field `F` of characteristic `p`, `Perfection F p ≃+* F`. -/
noncomputable def perfectionEquivFiniteField (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] : Perfection F p ≃+* F :=
  perfectionEquivOfPerfect F p

end ProjectivePerfection

/-! ### 2. Nilpotent Contrast on `DualNumber (ZMod p)` -/

section DualNumberNilpotentContrast

open DualNumber

instance instCharPDualNumberZMod (p : ℕ) [Fact p.Prime] : CharP (DualNumber (ZMod p)) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hFst := congrArg TrivSqZeroExt.fst hn
    have hCast : (n : DualNumber (ZMod p)).fst = (n : ZMod p) := by simp
    rw [hCast, TrivSqZeroExt.fst_zero] at hFst
    exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp hFst
  · intro hDvd
    have hMod : (n : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hDvd
    have hInl : (n : DualNumber (ZMod p)) = TrivSqZeroExt.inl (n : ZMod p) := by simp
    rw [hInl, hMod]
    ext <;> simp

theorem dualNumber_inr_pow_eq_zero (p : ℕ) [hp : Fact p.Prime] (b : ZMod p) :
    (TrivSqZeroExt.inr b : DualNumber (ZMod p)) ^ p = 0 := by
  have hp2 : 2 ≤ p := hp.1.two_le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp2
  rw [pow_add, sq, TrivSqZeroExt.inr_mul_inr, mul_zero]

theorem dualNumber_frobenius_eps (p : ℕ) [Fact p.Prime] :
    frobenius (DualNumber (ZMod p)) p DualNumber.eps = 0 := by
  change (TrivSqZeroExt.inr (1 : ZMod p) : DualNumber (ZMod p)) ^ p = 0
  exact dualNumber_inr_pow_eq_zero p 1

theorem dualNumber_frobenius_apply (p : ℕ) [Fact p.Prime] (x : DualNumber (ZMod p)) :
    frobenius (DualNumber (ZMod p)) p x = TrivSqZeroExt.inl x.fst := by
  have hInlPow : ∀ m : ℕ,
      (TrivSqZeroExt.inl x.fst : DualNumber (ZMod p)) ^ m = TrivSqZeroExt.inl (x.fst ^ m) := by
    intro m
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      ext <;> simp
  have hDecomp : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
    ext <;> simp
  change x ^ p = TrivSqZeroExt.inl x.fst
  conv_lhs => rw [hDecomp]
  rw [add_pow_char, dualNumber_inr_pow_eq_zero p x.snd, add_zero, hInlPow p, ZMod.pow_card]

theorem dualNumber_snd_eq_zero_of_eq_pow_p (p : ℕ) [Fact p.Prime]
    {x y : DualNumber (ZMod p)} (hxy : y ^ p = x) : x.snd = 0 := by
  have hFrob : frobenius (DualNumber (ZMod p)) p y = x := hxy
  rw [dualNumber_frobenius_apply] at hFrob
  rw [← hFrob]
  simp

theorem perfection_dualNumber_snd_eq_zero (p : ℕ) [Fact p.Prime]
    (f : Perfection (DualNumber (ZMod p)) p) (n : ℕ) :
    (Perfection.coeff (DualNumber (ZMod p)) p n f).snd = 0 :=
  dualNumber_snd_eq_zero_of_eq_pow_p p (Perfection.coeff_pow_p' f n)

/-- On the non-reduced ring `DualNumber (ZMod p)`, `Perfection` kills every nilpotent
component `ε` (`ε^p = 0`) and collapses canonically onto `ZMod p`. -/
def perfectionDualNumberEquivZMod (p : ℕ) [Fact p.Prime] :
    Perfection (DualNumber (ZMod p)) p ≃+* ZMod p where
  toFun f := (Perfection.coeff (DualNumber (ZMod p)) p 0 f).fst
  invFun a :=
    ⟨fun _ => TrivSqZeroExt.inl a, fun _ => by
      change frobenius (DualNumber (ZMod p)) p (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl a
      rw [dualNumber_frobenius_apply]
      simp⟩
  left_inv f := by
    apply Perfection.ext
    intro n
    have hFst : (Perfection.coeff (DualNumber (ZMod p)) p n f).fst =
        (Perfection.coeff (DualNumber (ZMod p)) p 0 f).fst := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hPow : (Perfection.coeff (DualNumber (ZMod p)) p (n + 1) f) ^ p =
            Perfection.coeff (DualNumber (ZMod p)) p n f := Perfection.coeff_pow_p' f n
        have hFrob : frobenius (DualNumber (ZMod p)) p
            (Perfection.coeff (DualNumber (ZMod p)) p (n + 1) f) =
              Perfection.coeff (DualNumber (ZMod p)) p n f := hPow
        rw [dualNumber_frobenius_apply] at hFrob
        have hFstStep := congrArg TrivSqZeroExt.fst hFrob
        simp only [TrivSqZeroExt.fst_inl] at hFstStep
        exact hFstStep.trans ih
    have hSnd : (Perfection.coeff (DualNumber (ZMod p)) p n f).snd = 0 :=
      perfection_dualNumber_snd_eq_zero p f n
    change TrivSqZeroExt.inl (Perfection.coeff (DualNumber (ZMod p)) p 0 f).fst =
      Perfection.coeff (DualNumber (ZMod p)) p n f
    ext
    · simp [hFst]
    · simp [hSnd]
  right_inv a := by simp
  map_mul' f g := by simp
  map_add' f g := by simp

end DualNumberNilpotentContrast

/-! ### 3. Binary Golay Cyclotomic Factorization & Frobenius Orbit over `ZMod 2` -/

section GolayCyclotomicFrobenius

open Polynomial

/-- Generator polynomial `g(X) = X¹¹ + X¹⁰ + X⁶ + X⁵ + X⁴ + X² + 1` of the binary `[23, 12, 7]`
Golay code over `GF(2)`. -/
noncomputable def golayPoly : Polynomial (ZMod 2) :=
  X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1

/-- Exact cofactor of `golayPoly` dividing `X²³ - 1` over `GF(2)`. -/
noncomputable def golayCofactor : Polynomial (ZMod 2) :=
  X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 2 + 1

theorem golayPoly_mul_golayCofactor :
    golayPoly * golayCofactor = (X ^ 23 - 1 : Polynomial (ZMod 2)) := by
  unfold golayPoly golayCofactor
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
    rw [show (4 : Polynomial (ZMod 2)) = (2 : Polynomial (ZMod 2)) * 2 by norm_num, h2, zero_mul]
  have h1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    rw [← map_one C, ← map_neg C, show (-1 : ZMod 2) = 1 by decide]
  calc
    (X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1) *
        (X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 2 + 1)
        = 1 + X ^ 23 + (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 +
            X ^ 17 + X ^ 18 + X ^ 19 + X ^ 20 + X ^ 21 + X ^ 22) * (2 : Polynomial (ZMod 2)) +
            (X ^ 10 + X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + X ^ 15 + X ^ 16) *
            (4 : Polynomial (ZMod 2)) := by ring
    _ = X ^ 23 + 1 := by simp only [h2, h4, mul_zero, add_zero]; ring
    _ = X ^ 23 - 1 := by rw [sub_eq_add_neg, h1]

theorem golayPoly_dvd_X_pow_23_sub_one :
    golayPoly ∣ (X ^ 23 - 1 : Polynomial (ZMod 2)) :=
  ⟨golayCofactor, golayPoly_mul_golayCofactor.symm⟩

theorem frobenius_two_pow_11_mod_23 : (2 : ZMod 23) ^ 11 = 1 := by
  decide

theorem frobenius_two_order_11_mod_23 :
    ∀ k : Fin 11, k.val ≠ 0 → (2 : ZMod 23) ^ k.val ≠ 1 := by
  decide

end GolayCyclotomicFrobenius

end InfoGeometry.Algebraic.FrobeniusGolayPerfection
