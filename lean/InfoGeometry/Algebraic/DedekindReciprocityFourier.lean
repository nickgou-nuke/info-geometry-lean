/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Dedekind Reciprocity and Rademacher Cotangent Identity via Finite Abelian Fourier Analysis

This pure `module` formalizes:
1. **Sawtooth and Dedekind sums (`sawtooth`, `dedekindSum`, `dedekindSumZ`):**
   - `dedekindSum (a : ℤ) (c : ℕ)` and signed `dedekindSumZ (a c : ℤ) := dedekindSum a c.natAbs`,
     satisfying `dedekindSumZ_neg_right : dedekindSumZ a (-c) = dedekindSumZ a c`,
     `dedekindSumZ_neg_left`, and `dedekindSumZ_add_mul`.
2. **Finite abelian Fourier inversion & Plancherel on `ZMod c`:**
   - `fourierTransform`, `invFourierTransform`, `char_orthogonality`, `dual_orthogonality`,
     `fourier_inversion`, `plancherel_inner`, explicit DFT of the sawtooth (`dft_sawtooth_zero`,
     `dft_sawtooth_eq_cot`), and the signed Rademacher cotangent identity
     `rademacher_cotangent_signed`.
3. **Dedekind Reciprocity Law:**
   - Elementary lattice-sum / double-counting proof of `dedekind_reciprocity_nat`
     (`12 * s(a, c) + 12 * s(c, a) = a/c + c/a + 1/(a*c) - 3` for `0 < a, 0 < c, Coprime a c`),
     together with `dedekind_reciprocity_int` and the general signed version
     `dedekind_reciprocity_signed` for all nonzero coprime integers `a, c : ℤ`.
-/

namespace InfoGeometry.Algebraic.DedekindReciprocityFourier

open scoped BigOperators

section SawtoothAndDedekindSum

/-- Normalized sawtooth function `((x))`: `0` on integers and `fract x - 1 / 2` otherwise. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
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
    have hneg_ne : 1 - Int.fract x ≠ 0 := by linarith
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

/-- Real sign function `sgn : ℤ → {-1, 0, 1}`. -/
noncomputable def realSign (x : ℤ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_neg (x : ℤ) : realSign (-x) = -realSign x := by
  dsimp only [realSign]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

theorem realSign_pos {x : ℤ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

theorem realSign_of_neg {x : ℤ} (hx : x < 0) : realSign x = -1 := by
  have hn : ¬ (0 < x) := by omega
  simp [realSign, hx, hn]

theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_mul (x y : ℤ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    rw [realSign_pos hxy, realSign_of_neg hx, realSign_of_neg hy]; ring
  · simp [realSign_zero]
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    rw [realSign_of_neg hxy, realSign_of_neg hx, realSign_pos hy]; ring
  · simp [realSign_zero]
  · simp [realSign_zero]
  · simp [realSign_zero]
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    rw [realSign_of_neg hxy, realSign_pos hx, realSign_of_neg hy]; ring
  · simp [realSign_zero]
  · have hxy : 0 < x * y := mul_pos hx hy
    rw [realSign_pos hxy, realSign_pos hx, realSign_pos hy]; ring

/-- Normalized Dedekind sum `s(a, c) = ∑_{k=0}^{c-1} ((k / c)) ((a k / c))`. -/
noncomputable def dedekindSum (a : ℤ) (c : ℕ) : ℝ :=
  ∑ k ∈ Finset.range c, sawtooth ((k : ℝ) / c) * sawtooth (((a * k : ℤ) : ℝ) / c)

theorem dedekindSum_zero (a : ℤ) : dedekindSum a 0 = 0 := by
  simp only [dedekindSum, Finset.range_zero, Finset.sum_empty]

theorem dedekindSum_one (a : ℤ) : dedekindSum a 1 = 0 := by
  simp only [dedekindSum, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_div,
    sawtooth_zero, zero_mul]

theorem dedekindSum_zero_left (c : ℕ) : dedekindSum 0 c = 0 := by
  simp only [dedekindSum, zero_mul, Int.cast_zero, zero_div, sawtooth_zero, mul_zero,
    Finset.sum_const_zero]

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
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hdiv : ((((a + m * c) * k : ℤ) : ℝ) / c) =
        (((a * k : ℤ) : ℝ) / c) + ((m * k : ℤ) : ℝ) := by
      push_cast
      field_simp [hc0]
    rw [hdiv, sawtooth_add_intCast]

/-- Signed `ℤ`-denominator Dedekind sum `s(a, c) := s(a, |c|)`, even in `c`. -/
noncomputable def dedekindSumZ (a c : ℤ) : ℝ :=
  dedekindSum a c.natAbs

theorem dedekindSumZ_neg_right (a c : ℤ) : dedekindSumZ a (-c) = dedekindSumZ a c := by
  simp only [dedekindSumZ, Int.natAbs_neg]

theorem dedekindSumZ_neg_left (a c : ℤ) : dedekindSumZ (-a) c = -dedekindSumZ a c :=
  dedekindSum_neg a c.natAbs

theorem dedekindSumZ_zero_right (a : ℤ) : dedekindSumZ a 0 = 0 :=
  dedekindSum_zero a

theorem dedekindSumZ_one_right (a : ℤ) : dedekindSumZ a 1 = 0 :=
  dedekindSum_one a

theorem dedekindSumZ_neg_one_right (a : ℤ) : dedekindSumZ a (-1) = 0 := by
  rw [dedekindSumZ_neg_right, dedekindSumZ_one_right]

theorem dedekindSumZ_zero_left (c : ℤ) : dedekindSumZ 0 c = 0 :=
  dedekindSum_zero_left c.natAbs

theorem dedekindSumZ_add_mul (a m c : ℤ) : dedekindSumZ (a + m * c) c = dedekindSumZ a c := by
  dsimp only [dedekindSumZ]
  rcases Int.natAbs_eq c with hc | hc
  · conv_lhs => rw [hc]
    exact dedekindSum_add_mul a m c.natAbs
  · have hm : a + m * c = a + (-m) * (c.natAbs : ℤ) := by
      calc a + m * c = a + m * (-(c.natAbs : ℤ)) := by conv_lhs => rw [hc]
        _ = a + (-m) * (c.natAbs : ℤ) := by ring
    rw [hm]
    exact dedekindSum_add_mul a (-m) c.natAbs

private theorem nat_coprime_of_isCoprime {a c : ℤ} (hcop : IsCoprime a c) :
    Nat.Coprime a.natAbs c.natAbs := by
  rcases hcop with ⟨x, y, hxy⟩
  let d : ℕ := a.natAbs.gcd c.natAbs
  have hda : (d : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdc : (d : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd1 : (d : ℤ) ∣ 1 := by
    rw [← hxy]
    exact dvd_add (dvd_mul_of_dvd_right hda x) (dvd_mul_of_dvd_right hdc y)
  have hd_le : d ≤ 1 := by
    have := Int.le_of_dvd zero_lt_one hd1
    omega
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    have ha0 : a.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hdz
    have hc0 : c.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hdz
    have haz : a = 0 := Int.natAbs_eq_zero.mp ha0
    have hcz : c = 0 := Int.natAbs_eq_zero.mp hc0
    rw [haz, hcz] at hxy
    omega
  exact show d = 1 by omega

theorem dedekindSum_inv_mod {a d : ℤ} {c : ℕ} (hc : 0 < c) (had : (a * d : ZMod c) = 1) :
    dedekindSum d c = dedekindSum a c := by
  have : NeZero c := ⟨hc.ne'⟩
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let u : (ZMod c)ˣ :=
    { val := (a : ZMod c)
      inv := (d : ZMod c)
      val_inv := had
      inv_val := by rw [mul_comm]; exact had }
  have hcast_eq : ∀ z : ℤ,
      sawtooth (((z : ℤ) : ℝ) / c) = sawtooth (((z : ZMod c).val : ℝ) / c) := by
    intro z
    have hdvd : (c : ℤ) ∣ (((z : ZMod c).val : ℤ) - z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hqR : (((z : ZMod c).val : ℝ) / c) = (z : ℝ) / c + (q : ℝ) := by
      have hq' : ((z : ZMod c).val : ℝ) = (z : ℝ) + (c : ℝ) * (q : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hq
        push_cast at this
        linarith
      rw [hq']
      field_simp [hc0]
    rw [hqR, sawtooth_add_intCast]
  have hzmod : ∀ e : ℤ, dedekindSum e c =
      ∑ x : ZMod c, sawtooth ((x.val : ℝ) / c) * sawtooth ((((e : ZMod c) * x).val : ℝ) / c) := by
    intro e
    unfold dedekindSum
    refine Finset.sum_nbij' (fun k : ℕ => (k : ZMod c)) (fun x : ZMod c => x.val)
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)) ?_ ?_ ?_
    · intro k hk
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro k hk
      have hkv : ((k : ZMod c).val : ℝ) = (k : ℝ) := by
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]
      rw [hkv]
      congr 1
      have h1 : (((e * (k : ℤ) : ℤ) : ZMod c)) = (e : ZMod c) * (k : ZMod c) := by push_cast; rfl
      rw [hcast_eq (e * (k : ℤ)), h1]
  rw [hzmod a, hzmod d]
  symm
  refine Fintype.sum_bijective (fun x : ZMod c => (u : ZMod c) * x)
    (Units.mulLeft_bijective u) _ _ fun x => ?_
  have h1 : (d : ZMod c) * ((u : ZMod c) * x) = x := by
    dsimp only [u]
    rw [← mul_assoc, mul_comm (d : ZMod c) (a : ZMod c), had, one_mul]
  have h2 : (u : ZMod c) * x = (a : ZMod c) * x := rfl
  rw [h1, h2, mul_comm]

end SawtoothAndDedekindSum

section FiniteAbelianFourierAndRademacher

section GeneralFiniteAbelian

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Discrete Fourier transform on a finite abelian group `G`:
`ℱ(f)(ψ) = ∑ g : G, f g * star (ψ g)`. -/
noncomputable def fourierTransform (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ g : G, f g * star (ψ g)

/-- Inverse Fourier transform recovering `f : G → ℂ` from `F : AddChar G ℂ → ℂ`. -/
noncomputable def invFourierTransform (F : AddChar G ℂ → ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, F ψ * ψ g

/-- Unnormalized `ℓ²(G)` sesquilinear inner product `∑ g, star (f g) * h g`. -/
noncomputable def l2Inner (f h : G → ℂ) : ℂ :=
  ∑ g : G, star (f g) * h g

/-- Direct character orthogonality on `G`. -/
theorem char_orthogonality (ψ₁ ψ₂ : AddChar G ℂ) [Decidable (ψ₁ = ψ₂)] :
    ∑ g : G, star (ψ₁ g) * ψ₂ g = if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 := by
  classical
  have hTerm : ∀ g : G, star (ψ₁ g) * ψ₂ g = (ψ₂ - ψ₁) g := fun g => by
    have hConj : ψ₁ (-g) = star (ψ₁ g) := by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      rfl
    rw [AddChar.sub_apply, hConj, mul_comm]
  simp_rw [hTerm]
  rw [AddChar.sum_eq_ite (ψ₂ - ψ₁)]
  by_cases h : ψ₁ = ψ₂
  · subst h
    simp
  · have hSub : ψ₂ - ψ₁ ≠ 0 := mt sub_eq_zero.mp (fun heq => h heq.symm)
    simp [hSub, h]

/-- Dual character orthogonality on `G` via Pontryagin duality. -/
theorem dual_orthogonality [DecidableEq G] (g h : G) :
    ∑ ψ : AddChar G ℂ, star (ψ g) * ψ h = if g = h then (Fintype.card G : ℂ) else 0 := by
  have hTerm : ∀ ψ : AddChar G ℂ, star (ψ g) * ψ h = ψ (h - g) := fun ψ => by
    have hConj : ψ (-g) = star (ψ g) := by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      rfl
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hConj, mul_comm]
  simp_rw [hTerm]
  rw [AddChar.sum_apply_eq_ite (h - g)]
  by_cases hgh : g = h
  · subst hgh
    simp
  · have hSub : h - g ≠ 0 := mt sub_eq_zero.mp (fun heq => hgh heq.symm)
    simp [hSub, hgh]

/-- Exact finite abelian Fourier inversion theorem. -/
theorem fourier_inversion [DecidableEq G] [Nonempty G] (f : G → ℂ) (g : G) :
    invFourierTransform (fourierTransform f) g = f g := by
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold invFourierTransform fourierTransform
  calc
    (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, (∑ x : G, f x * star (ψ x)) * ψ g
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ ψ : AddChar G ℂ, ∑ x : G, f x * (star (ψ x) * ψ g) := by
          congr 1
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, f x * ∑ ψ : AddChar G ℂ, star (ψ x) * ψ g := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, (if x = g then f x * (Fintype.card G : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dual_orthogonality x g]
          split_ifs <;> simp
    _ = (Fintype.card G : ℂ)⁻¹ * (f g * (Fintype.card G : ℂ)) := by simp
    _ = f g := by
          rw [mul_comm (f g) (Fintype.card G : ℂ), ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]

/-- Exact Plancherel inner-product identity on `G`. -/
theorem plancherel_inner [DecidableEq G] (f h : G → ℂ) :
    ∑ ψ : AddChar G ℂ, star (fourierTransform f ψ) * fourierTransform h ψ =
      (Fintype.card G : ℂ) * l2Inner f h := by
  unfold fourierTransform l2Inner
  have hExpand : ∀ ψ : AddChar G ℂ,
      star (∑ x : G, f x * star (ψ x)) * ∑ y : G, h y * star (ψ y) =
        ∑ x : G, ∑ y : G, star (f x) * h y * (star (ψ y) * ψ x) := by
    intro ψ
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul, star_star]
    ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  have hSwap :
      ∑ x : G, ∑ ψ : AddChar G ℂ, ∑ y : G, star (f x) * h y * (star (ψ y) * ψ x) =
        ∑ x : G, ∑ y : G, star (f x) * h y * ∑ ψ : AddChar G ℂ, star (ψ y) * ψ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hSwap]
  calc
    ∑ x : G, ∑ y : G, star (f x) * h y * ∑ ψ : AddChar G ℂ, star (ψ y) * ψ x
        = ∑ x : G, ∑ y : G,
            (if y = x then star (f x) * h y * (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [dual_orthogonality y x]
          split_ifs <;> simp
    _ = ∑ x : G, star (f x) * h x * (Fintype.card G : ℂ) := by simp
    _ = (Fintype.card G : ℂ) * ∑ x : G, star (f x) * h x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

end GeneralFiniteAbelian

/-- Fourier inversion specialized to `ZMod c`. -/
theorem fourier_inversion_zmod (c : ℕ) [NeZero c] (f : ZMod c → ℂ) (x : ZMod c) :
    invFourierTransform (fourierTransform f) x = f x :=
  fourier_inversion f x

/-- Complex-valued sawtooth array `x ↦ ((x.val / c))` on `ZMod c`. -/
noncomputable def fSaw (c : ℕ) (x : ZMod c) : ℂ :=
  (sawtooth ((x.val : ℝ) / c) : ℂ)

/-- Scaled complex sawtooth array `x ↦ ((a * x.val / c))` on `ZMod c`. -/
noncomputable def fSawMul (a : ℤ) (c : ℕ) (x : ZMod c) : ℂ :=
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

theorem dft_sawtooth_zero (c : ℕ) [NeZero c] :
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

theorem dft_sawtooth_ne_zero {c : ℕ} [NeZero c] {m : ZMod c} (hm : m ≠ 0) :
    fourierTransform (fSaw c) (AddChar.zmodAddEquiv m) =
      (Complex.I / 2) * (Real.cot (Real.pi * m.val / c) : ℂ) := by
  rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]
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
      simpa using (mul_eq_zero.mp h0).resolve_left (by norm_num)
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
    Real.cot (Real.pi * (((a : ZMod c) * k).val : ℝ) / c) =
      Real.cot (Real.pi * ((a * (k.val : ℤ) : ℤ) : ℝ) / c) := by
  have hmod : ((a : ZMod c) * k) = (((a * (k.val : ℤ) : ℤ) : ZMod c)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hmod, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  obtain ⟨q, hq⟩ := cast_zmod_val_sub_div (c := c) (a * (k.val : ℤ))
  have harg : Real.pi * ((((a * (k.val : ℤ) : ℤ) : ZMod c).val : ℝ)) / c =
      Real.pi * (a * (k.val : ℤ) : ℤ) / c + q * Real.pi := by
    rw [mul_div_assoc, hq, mul_add, ← mul_div_assoc, mul_comm Real.pi (q : ℝ)]
  rw [harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hneg_pow : ((-1 : ℝ) ^ q) ≠ 0 := zpow_ne_zero q (by norm_num)
  exact mul_div_mul_left _ _ hneg_pow

/-- **Rademacher Cotangent Identity (`ℕ` denominator)** via `plancherel_inner` on `ZMod c`:
for `0 < c` and `Nat.Coprime a.natAbs c`,
`4 * c * s(a, c) = ∑_{k=1}^{c-1} cot(π k / c) cot(π a k / c)`. -/
theorem rademacher_cotangent_nat (a : ℤ) {c : ℕ} (hc : 0 < c)
    (hcop : Nat.Coprime a.natAbs c) :
    4 * (c : ℝ) * dedekindSum a c =
      ∑ k ∈ Finset.Ico 1 c,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) := by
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
    refine congrArg
      (star (fourierTransform (fSaw c) (AddChar.zmodAddEquiv ((a : ZMod c) * k))) * ·) ?_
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
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) : ℂ) := by
    rw [zmod_sum_univ, Finset.sum_range_eq_add_Ico _ hc, Nat.cast_zero,
      dft_sawtooth_zero, mul_zero, zero_add]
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
    have hft1 := dft_sawtooth_ne_zero hak_ne
    have hft2 := dft_sawtooth_ne_zero hk_ne
    rw [hft1, hft2]
    have hval_k : (k : ZMod c).val = k := ZMod.val_natCast_of_lt hk.2
    have hcot_ak :
        (Real.cot (Real.pi * (((a : ZMod c) * (k : ZMod c)).val : ℝ) / c) : ℂ) =
          (Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / c) : ℂ) := by
      have hc1 := cot_zmod_val_mul_eq (c := c) a (k : ZMod c)
      rw [hval_k] at hc1
      push_cast at hc1
      exact congrArg (fun r : ℝ => (r : ℂ)) hc1
    rw [hcot_ak, hval_k]
    simp only [star_mul, Complex.star_def, map_div₀, Complex.conj_I, map_ofNat,
      Complex.conj_ofReal]
    rw [Complex.ofReal_mul]
    calc
      ((Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / c) : ℂ) * (-Complex.I / 2)) *
          ((Complex.I / 2) * (Real.cot (Real.pi * (k : ℝ) / c) : ℂ))
          = (-(Complex.I * Complex.I) / 4) *
              ((Real.cot (Real.pi * (k : ℝ) / c) : ℂ) *
                (Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / c) : ℂ)) := by
              ring_nf
      _ = (1 / 4 : ℂ) *
              ((Real.cot (Real.pi * (k : ℝ) / c) : ℂ) *
                (Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / c) : ℂ)) := by
              rw [Complex.I_mul_I]; ring
  rw [hlhs_zmod, hlhs_cot, ZMod.card c, hrhs_l2] at hpl
  have hreal : (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico 1 c,
      Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
        Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) =
      (c : ℝ) * dedekindSum a c := by
    exact_mod_cast hpl
  linarith

/-- **Signed Rademacher Cotangent Sum Identity:**
for any `a c : ℤ` with `c ≠ 0` and `IsCoprime a c`,
`4 * |c| * dedekindSumZ a c = ∑_{k=1}^{|c|-1} cot(π k / c) cot(π a k / c)`. -/
theorem rademacher_cotangent_signed (a c : ℤ) (hc : c ≠ 0) (hcop : IsCoprime a c) :
    4 * |(c : ℝ)| * dedekindSumZ a c =
      ∑ k ∈ Finset.Ico 1 c.natAbs,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) := by
  have hc_nat : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hcop_nat : Nat.Coprime a.natAbs c.natAbs := nat_coprime_of_isCoprime hcop
  have hnat := rademacher_cotangent_nat a hc_nat hcop_nat
  have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [dedekindSumZ, habs, hnat]
  rcases Int.natAbs_eq c with hpos | hneg
  · have hcR : (c : ℝ) = (c.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hpos
    rw [hcR]
  · have hcR : (c : ℝ) = -(c.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hneg
    rw [hcR]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcot_neg : ∀ θ : ℝ, Real.cot (-θ) = -Real.cot θ := fun θ => by
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
    rw [div_neg, hcot_neg, div_neg, hcot_neg, neg_mul_neg]

end FiniteAbelianFourierAndRademacher

section DedekindReciprocity

private theorem sum_range_id_mul_two_cast (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_Ico_id_cast {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hs : ∑ k ∈ Finset.range n, (k : ℝ) = ∑ k ∈ Finset.Ico 1 n, (k : ℝ) := by
    rw [Finset.sum_range_eq_add_Ico _ hn, Nat.cast_zero, zero_add]
  rw [← hs, sum_range_id_mul_two_cast]

private theorem sum_range_sq_cast (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_Ico_sq_cast {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  have hs : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2 := by
    rw [Finset.sum_range_eq_add_Ico _ hn, Nat.cast_zero, zero_pow two_ne_zero, zero_add]
  rw [← hs, sum_range_sq_cast]

private theorem sum_Ico_div_add_symm {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    2 * ∑ k ∈ Finset.Ico 1 c, (a * k) / c = (a - 1) * (c - 1) := by
  by_cases ha : a = 0
  · subst ha
    simp
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hndvd : ∀ k ∈ Finset.Ico 1 c, ¬ (c ∣ a * k) := by
    intro k hk hd
    rw [Finset.mem_Ico] at hk
    have hdk : c ∣ k := hcop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.le_of_dvd hk.1 hdk) (not_le_of_gt hk.2)
  have hpair : ∀ k ∈ Finset.Ico 1 c,
      (a * k) / c + (a * (c - k)) / c = a - 1 := by
    intro k hk
    have hlt_c : k < c := (Finset.mem_Ico.mp hk).2
    have hk_le : k ≤ c := hlt_c.le
    have hmod_pos : 0 < (a * k) % c := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hndvd k hk (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : (a * k) % c < c := Nat.mod_lt _ hc
    have hdiv_ak : a * k = c * ((a * k) / c) + (a * k) % c := (Nat.div_add_mod (a * k) c).symm
    have hq_lt : (a * k) / c < a :=
      (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mul_lt_mul_of_pos_left hlt_c ha0)
    have hsplit : a * (c - k) = c * (a - 1 - (a * k) / c) + (c - (a * k) % c) := by
      have hdiv_akZ : (a : ℤ) * (k : ℤ) =
          (c : ℤ) * (((a * k) / c : ℕ) : ℤ) + (((a * k) % c : ℕ) : ℤ) := by
        exact_mod_cast hdiv_ak
      have ha1 : 1 ≤ a := ha0
      have hq_le : (a * k) / c ≤ a - 1 := Nat.le_pred_of_lt hq_lt
      zify [hk_le, ha1, hq_le, hmod_lt.le]
      linarith [hdiv_akZ]
    have hr_lt : c - (a * k) % c < c := Nat.sub_lt hc hmod_pos
    have hq_symm : (a * (c - k)) / c = a - 1 - (a * k) / c := by
      rw [hsplit, Nat.mul_add_div hc, Nat.div_eq_of_lt hr_lt, add_zero]
    rw [hq_symm]
    omega
  have hswap : ∑ k ∈ Finset.Ico 1 c, (a * (c - k)) / c =
      ∑ k ∈ Finset.Ico 1 c, (a * k) / c := by
    refine Finset.sum_nbij (fun k => c - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨c - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro k _
      rfl
  calc
    2 * ∑ k ∈ Finset.Ico 1 c, (a * k) / c
        = ∑ k ∈ Finset.Ico 1 c, (a * k) / c + ∑ k ∈ Finset.Ico 1 c, (a * (c - k)) / c := by
            rw [hswap, two_mul]
    _ = ∑ k ∈ Finset.Ico 1 c, ((a * k) / c + (a * (c - k)) / c) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ _k ∈ Finset.Ico 1 c, (a - 1) := Finset.sum_congr rfl hpair
    _ = (a - 1) * (c - 1) := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]

private theorem sum_Ico_div_cast {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) = ((a : ℝ) - 1) * ((c : ℝ) - 1) / 2 := by
  have hqN := sum_Ico_div_add_symm hc hcop
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hqN
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ha1, hc1] at hcast
  linarith

private theorem sum_Ico_div_double_count {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, ((a * k) / c) * ((a * k) / c + 1) =
      (a - 1) * a * (c - 1) - 2 * ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) := by
  have hndvd : ∀ k ∈ Finset.Ico 1 c, ¬ (c ∣ a * k) := by
    intro k hk hd
    rw [Finset.mem_Ico] at hk
    have hdk : c ∣ k := hcop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.le_of_dvd hk.1 hdk) (not_le_of_gt hk.2)
  have hne : ∀ k ∈ Finset.Ico 1 c, ∀ j ∈ Finset.Ico 1 a, c * j ≠ a * k := by
    intro k hk j _ heq
    exact hndvd k hk ⟨j, heq.symm⟩
  have htri : ∀ m : ℕ, 2 * ∑ j ∈ Finset.Ico 1 (m + 1), j = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), Nat.mul_add, ih]
      ring
  have hinner_k : ∀ k ∈ Finset.Ico 1 c,
      ((a * k) / c) * ((a * k) / c + 1) =
        2 * ∑ j ∈ Finset.Ico 1 a, (if c * j < a * k then j else 0) := by
    intro k hk
    rw [← htri ((a * k) / c)]
    congr 1
    have hlt_c : k < c := (Finset.mem_Ico.mp hk).2
    have hq_lt : (a * k) / c < a :=
      (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mul_lt_mul_of_pos_left hlt_c ha)
    have hsum_filter :
        ∑ j ∈ Finset.Ico 1 a, (if c * j < a * k then j else 0) =
          ∑ j ∈ (Finset.Ico 1 a).filter (fun j => c * j < a * k), j := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    congr 1
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter]
    constructor
    · intro hj
      have hj_a : j < a := Nat.lt_of_lt_of_le hj.2 hq_lt
      refine ⟨⟨hj.1, hj_a⟩, ?_⟩
      have hle : c * j ≤ a * k := by
        rw [mul_comm c j]
        exact (Nat.le_div_iff_mul_le hc).mp (Nat.lt_succ_iff.mp hj.2)
      exact lt_of_le_of_ne hle (hne k hk j (Finset.mem_Ico.mpr ⟨hj.1, hj_a⟩))
    · rintro ⟨⟨hj1, hja⟩, hlt⟩
      refine ⟨hj1, Nat.lt_succ_iff.mpr ?_⟩
      rw [Nat.le_div_iff_mul_le hc, mul_comm j c]
      exact hlt.le
  have hinner_j : ∀ j ∈ Finset.Ico 1 a,
      ∑ k ∈ Finset.Ico 1 c, (if c * j < a * k then j else 0) =
        j * (c - 1 - (c * j) / a) := by
    intro j hj
    have hj_lt : j < a := (Finset.mem_Ico.mp hj).2
    have hp_lt : (c * j) / a < c :=
      (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_lt_mul_of_pos_left hj_lt hc)
    have hsum_filter :
        ∑ k ∈ Finset.Ico 1 c, (if c * j < a * k then j else 0) =
          ∑ _k ∈ (Finset.Ico 1 c).filter (fun k => c * j < a * k), j := by
      rw [Finset.sum_filter]
    rw [hsum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hset : (Finset.Ico 1 c).filter (fun k => c * j < a * k) =
        Finset.Ico ((c * j) / a + 1) c := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, hkc⟩, hlt⟩
        refine ⟨?_, hkc⟩
        rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul ha, mul_comm k a]
        exact hlt
      · rintro ⟨hk1, hkc⟩
        have hk_pos : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk1
        refine ⟨⟨hk_pos, hkc⟩, ?_⟩
        have hlt' : (c * j) / a < k := Nat.lt_of_succ_le hk1
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm k a] at hlt'
        exact hlt'
    rw [hset, Nat.card_Ico]
    omega
  have hle_j : ∀ j ∈ Finset.Ico 1 a, (c * j) / a ≤ c - 1 := by
    intro j hj
    have hj_lt : j < a := (Finset.mem_Ico.mp hj).2
    have hp_lt : (c * j) / a < c :=
      (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_lt_mul_of_pos_left hj_lt hc)
    omega
  have htotal : ∑ j ∈ Finset.Ico 1 a, j * (c - 1) =
      (a - 1) * a * (c - 1) / 2 := by
    rw [← Finset.sum_mul]
    have h2 : 2 * ∑ j ∈ Finset.Ico 1 a, j = (a - 1) * a := by
      have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      conv_lhs => rw [ha1]
      rw [htri (a - 1), ← ha1]
    have h2' : 2 * ((∑ j ∈ Finset.Ico 1 a, j) * (c - 1)) = (a - 1) * a * (c - 1) := by
      calc 2 * ((∑ j ∈ Finset.Ico 1 a, j) * (c - 1))
          = (2 * ∑ j ∈ Finset.Ico 1 a, j) * (c - 1) := by ring
        _ = (a - 1) * a * (c - 1) := by rw [h2]
    omega
  have hsum_split : 2 * ∑ j ∈ Finset.Ico 1 a, j * (c - 1 - (c * j) / a) =
      (a - 1) * a * (c - 1) - 2 * ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) := by
    have hsub : ∀ j ∈ Finset.Ico 1 a,
        j * (c - 1 - (c * j) / a) + j * ((c * j) / a) = j * (c - 1) := by
      intro j hj
      have hle := hle_j j hj
      zify [hle, hc]
      ring
    have hadd : ∑ j ∈ Finset.Ico 1 a, j * (c - 1 - (c * j) / a) +
        ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) =
        ∑ j ∈ Finset.Ico 1 a, j * (c - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsub
    have h2a : 2 * ∑ j ∈ Finset.Ico 1 a, j * (c - 1) = (a - 1) * a * (c - 1) := by
      rw [← Finset.sum_mul]
      have h2 : 2 * ∑ j ∈ Finset.Ico 1 a, j = (a - 1) * a := by
        have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
        conv_lhs => rw [ha1]
        rw [htri (a - 1), ← ha1]
      calc
        2 * ((∑ j ∈ Finset.Ico 1 a, j) * (c - 1))
            = (2 * ∑ j ∈ Finset.Ico 1 a, j) * (c - 1) := by ring
        _ = (a - 1) * a * (c - 1) := by rw [h2]
    omega
  calc
    ∑ k ∈ Finset.Ico 1 c, ((a * k) / c) * ((a * k) / c + 1)
        = ∑ k ∈ Finset.Ico 1 c,
            (2 * ∑ j ∈ Finset.Ico 1 a, (if c * j < a * k then j else 0)) :=
          Finset.sum_congr rfl hinner_k
    _ = 2 * ∑ k ∈ Finset.Ico 1 c, ∑ j ∈ Finset.Ico 1 a, (if c * j < a * k then j else 0) := by
          rw [Finset.mul_sum]
    _ = 2 * ∑ j ∈ Finset.Ico 1 a, ∑ k ∈ Finset.Ico 1 c, (if c * j < a * k then j else 0) := by
          rw [Finset.sum_comm]
    _ = 2 * ∑ j ∈ Finset.Ico 1 a, j * (c - 1 - (c * j) / a) := by
          congr 1
          exact Finset.sum_congr rfl hinner_j
    _ = (a - 1) * a * (c - 1) - 2 * ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) := hsum_split

private theorem sum_Ico_mod_sq_eq {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, (((a * k) % c : ℕ) : ℝ) ^ 2 =
      ∑ k ∈ Finset.Ico 1 c, (k : ℝ) ^ 2 := by
  have : NeZero c := ⟨hc.ne'⟩
  have hunit : IsUnit (a : ZMod c) := (ZMod.isUnit_iff_coprime a c).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  have hndvd : ∀ k ∈ Finset.Ico 1 c, ¬ (c ∣ a * k) := by
    intro k hk hd
    rw [Finset.mem_Ico] at hk
    have hdk : c ∣ k := hcop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.le_of_dvd hk.1 hdk) (not_le_of_gt hk.2)
  refine Finset.sum_nbij (fun k => (a * k) % c) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico]
    have hpos : 0 < (a * k) % c := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hndvd k hk (Nat.dvd_of_mod_eq_zero h0)
    exact ⟨hpos, Nat.mod_lt _ hc⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
    dsimp only at heq
    have hz : (u : ZMod c) * (k₁ : ZMod c) = (u : ZMod c) * (k₂ : ZMod c) := by
      rw [hu]
      have h1 : ((a * k₁ : ℕ) : ZMod c) = (((a * k₁) % c : ℕ) : ZMod c) := by
        rw [ZMod.natCast_mod]
      have h2 : ((a * k₂ : ℕ) : ZMod c) = (((a * k₂) % c : ℕ) : ZMod c) := by
        rw [ZMod.natCast_mod]
      push_cast at h1 h2 ⊢
      rw [h1, h2, heq]
    have hk_zmod : (k₁ : ZMod c) = (k₂ : ZMod c) := by
      have hmul := congrArg (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * ·) hz
      simpa [← mul_assoc] using hmul
    have hv := congrArg ZMod.val hk_zmod
    rw [ZMod.val_natCast_of_lt hk₁.2, ZMod.val_natCast_of_lt hk₂.2] at hv
    exact hv
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_Ico] at hr
    let k : ℕ := (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (r : ZMod c)).val
    have hk_lt : k < c := ZMod.val_lt _
    have hk_pos : 0 < k := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have hk0 : (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (r : ZMod c)) = 0 := by
        rw [← ZMod.natCast_zmod_val (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (r : ZMod c))]
        change (k : ZMod c) = 0
        rw [h0, Nat.cast_zero]
      have hr0 : (r : ZMod c) = 0 := by
        have := congrArg ((u : ZMod c) * ·) hk0
        simpa [← mul_assoc] using this
      have hd := (ZMod.natCast_eq_zero_iff r c).mp hr0
      exact absurd (Nat.le_of_dvd hr.1 hd) (not_le_of_gt hr.2)
    refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩), ?_⟩
    have hmod_z : ((a * k : ℕ) : ZMod c) = (r : ZMod c) := by
      have hk_z : (k : ZMod c) = ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (r : ZMod c) :=
        ZMod.natCast_zmod_val _
      push_cast
      rw [hk_z, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    have hv := congrArg ZMod.val hmod_z
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.2] at hv
    exact hv
  · intro _ _
    rfl

private theorem twelve_dedekindSum_formula {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    12 * dedekindSum (a : ℤ) c =
      2 * (a : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / (c : ℝ) -
        3 * ((c : ℝ) - 1) -
        12 / (c : ℝ) * ∑ k ∈ Finset.Ico 1 c, (k : ℝ) * (((a * k) / c : ℕ) : ℝ) := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hndvd : ∀ k ∈ Finset.Ico 1 c, ¬ (c ∣ a * k) := by
    intro k hk hd
    rw [Finset.mem_Ico] at hk
    have hdk : c ∣ k := hcop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.le_of_dvd hk.1 hdk) (not_le_of_gt hk.2)
  have hterm : ∀ k ∈ Finset.Ico 1 c,
      sawtooth ((k : ℝ) / c) * sawtooth ((((a : ℤ) * (k : ℤ) : ℤ) : ℝ) / c) =
        ((k : ℝ) / c - 1 / 2) *
          ((a : ℝ) * (k : ℝ) / c - (((a * k) / c : ℕ) : ℝ) - 1 / 2) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [sawtooth_div_nat hk'.1 hk'.2]
    congr 1
    have hdiv : ((((a : ℤ) * (k : ℤ) : ℤ) : ℝ) / c) =
        (((a * k) % c : ℕ) : ℝ) / c + (((a * k) / c : ℕ) : ℤ) := by
      have hm := Nat.div_add_mod (a * k) c
      have hmR : (c : ℝ) * (((a * k) / c : ℕ) : ℝ) + (((a * k) % c : ℕ) : ℝ) =
          (a : ℝ) * (k : ℝ) := by
        exact_mod_cast hm
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
      rw [div_eq_iff hcR, add_mul, div_mul_cancel₀ _ hcR]
      linarith
    have hmod_pos : 0 < (a * k) % c := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hndvd k hk (Nat.dvd_of_mod_eq_zero h0)
    rw [hdiv, sawtooth_add_intCast, sawtooth_div_nat hmod_pos (Nat.mod_lt _ hc)]
    have hm := Nat.div_add_mod (a * k) c
    have hmR : (((a * k) % c : ℕ) : ℝ) =
        (a : ℝ) * (k : ℝ) - (c : ℝ) * (((a * k) / c : ℕ) : ℝ) := by
      have h' : (c : ℝ) * (((a * k) / c : ℕ) : ℝ) + (((a * k) % c : ℕ) : ℝ) =
          (a : ℝ) * (k : ℝ) := by exact_mod_cast hm
      linarith
    rw [hmR]
    field_simp [hcR]
  have hsum_ded : dedekindSum (a : ℤ) c =
      ∑ k ∈ Finset.Ico 1 c, ((k : ℝ) / c - 1 / 2) *
        ((a : ℝ) * (k : ℝ) / c - (((a * k) / c : ℕ) : ℝ) - 1 / 2) := by
    rw [dedekindSum, Finset.sum_range_eq_add_Ico _ hc, Nat.cast_zero, zero_div,
      sawtooth_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl hterm
  have hexpand : ∑ k ∈ Finset.Ico 1 c, ((k : ℝ) / c - 1 / 2) *
        ((a : ℝ) * (k : ℝ) / c - (((a * k) / c : ℕ) : ℝ) - 1 / 2) =
      ((a : ℝ) / (c : ℝ) ^ 2) * (∑ k ∈ Finset.Ico 1 c, (k : ℝ) ^ 2) -
        (1 / (c : ℝ)) * (∑ k ∈ Finset.Ico 1 c, (k : ℝ) * (((a * k) / c : ℕ) : ℝ)) -
        ((1 + (a : ℝ)) / (2 * (c : ℝ))) * (∑ k ∈ Finset.Ico 1 c, (k : ℝ)) +
        (1 / 2) * (∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ)) +
        (1 / 4) * (∑ _k ∈ Finset.Ico 1 c, (1 : ℝ)) := by
    simp_rw [Finset.mul_sum]
    have h4 : ∑ k ∈ Finset.Ico 1 c, ((k : ℝ) / c - 1 / 2) *
        ((a : ℝ) * (k : ℝ) / c - (((a * k) / c : ℕ) : ℝ) - 1 / 2) =
      ∑ k ∈ Finset.Ico 1 c, ((a : ℝ) / (c : ℝ) ^ 2 * (k : ℝ) ^ 2 -
        1 / (c : ℝ) * ((k : ℝ) * (((a * k) / c : ℕ) : ℝ)) -
        (1 + (a : ℝ)) / (2 * (c : ℝ)) * (k : ℝ) +
        1 / 2 * (((a * k) / c : ℕ) : ℝ) + 1 / 4 * 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h4, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  have hsum_q : ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) =
      ((a : ℝ) - 1) * ((c : ℝ) - 1) / 2 :=
    sum_Ico_div_cast ha hc hcop
  have hsum_one : ∑ _k ∈ Finset.Ico 1 c, (1 : ℝ) = (c : ℝ) - 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hc, Nat.cast_one]
  rw [hsum_ded, hexpand, sum_Ico_sq_cast hc, sum_Ico_id_cast hc, hsum_q, hsum_one]
  field_simp [hcR]
  ring

/-- **Dedekind Reciprocity Law (`ℕ` form):**
for `0 < a`, `0 < c`, `Nat.Coprime a c`,
`12 s(a, c) + 12 s(c, a) = a / c + c / a + 1 / (a * c) - 3`. -/
theorem dedekind_reciprocity_nat {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    12 * dedekindSum (a : ℤ) c + 12 * dedekindSum (c : ℤ) a =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let S1_ac : ℝ := ∑ k ∈ Finset.Ico 1 c, (k : ℝ) * (((a * k) / c : ℕ) : ℝ)
  let S1_ca : ℝ := ∑ j ∈ Finset.Ico 1 a, (j : ℝ) * (((c * j) / a : ℕ) : ℝ)
  let Sq_q : ℝ := ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) ^ 2
  have hq_sum : ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) =
      ((a : ℝ) - 1) * ((c : ℝ) - 1) / 2 :=
    sum_Ico_div_cast ha hc hcop
  have h_double : Sq_q + ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) =
      ((a : ℝ) - 1) * (a : ℝ) * ((c : ℝ) - 1) - 2 * S1_ca := by
    have hdc := sum_Ico_div_double_count ha hc hcop
    have hle : 2 * ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) ≤ (a - 1) * a * (c - 1) := by
      have h1 : ∀ j ∈ Finset.Ico 1 a, j * ((c * j) / a) ≤ j * (c - 1) := by
        intro j hj
        have hj_lt : j < a := (Finset.mem_Ico.mp hj).2
        have hp_lt : (c * j) / a < c :=
          (Nat.div_lt_iff_lt_mul ha).mpr (Nat.mul_lt_mul_of_pos_left hj_lt hc)
        exact Nat.mul_le_mul_left j (by omega)
      have h2 : ∑ j ∈ Finset.Ico 1 a, j * ((c * j) / a) ≤ ∑ j ∈ Finset.Ico 1 a, j * (c - 1) :=
        Finset.sum_le_sum h1
      have h3 : 2 * ∑ j ∈ Finset.Ico 1 a, j * (c - 1) = (a - 1) * a * (c - 1) := by
        rw [← Finset.sum_mul]
        have hsum_j : 2 * ∑ j ∈ Finset.Ico 1 a, j = a * (a - 1) := by
          have hs : ∑ j ∈ Finset.Ico 1 a, j = ∑ j ∈ Finset.range a, j := by
            rw [Finset.sum_range_eq_add_Ico _ ha, zero_add]
          rw [hs, mul_comm 2 _, Finset.sum_range_id_mul_two a]
        calc
          2 * ((∑ j ∈ Finset.Ico 1 a, j) * (c - 1))
              = (2 * ∑ j ∈ Finset.Ico 1 a, j) * (c - 1) := by ring
          _ = (a * (a - 1)) * (c - 1) := by rw [hsum_j]
          _ = (a - 1) * a * (c - 1) := by ring
      omega
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hdc
    have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
    have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sum, Nat.cast_sum, ha1, hc1] at hcast
    have hleft :
        ∑ k ∈ Finset.Ico 1 c, ((((a * k) / c) * ((a * k) / c + 1) : ℕ) : ℝ) =
          Sq_q + ∑ k ∈ Finset.Ico 1 c, (((a * k) / c : ℕ) : ℝ) := by
      dsimp only [Sq_q]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hright :
        ∑ j ∈ Finset.Ico 1 a, ((j * ((c * j) / a) : ℕ) : ℝ) = S1_ca := by
      dsimp only [S1_ca]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rfl
    rw [hleft, hright] at hcast
    exact hcast
  have h_sq_mod :
      ∑ k ∈ Finset.Ico 1 c, (k : ℝ) ^ 2 =
        (a : ℝ) ^ 2 * (∑ k ∈ Finset.Ico 1 c, (k : ℝ) ^ 2) -
          2 * (a : ℝ) * (c : ℝ) * S1_ac + (c : ℝ) ^ 2 * Sq_q := by
    have hmod := sum_Ico_mod_sq_eq hc hcop
    have hrew : ∀ k ∈ Finset.Ico 1 c,
        (((a * k) % c : ℕ) : ℝ) ^ 2 =
          (a : ℝ) ^ 2 * (k : ℝ) ^ 2 -
            2 * (a : ℝ) * (c : ℝ) * ((k : ℝ) * (((a * k) / c : ℕ) : ℝ)) +
            (c : ℝ) ^ 2 * (((a * k) / c : ℕ) : ℝ) ^ 2 := by
      intro k _
      have hm : (((a * k) % c : ℕ) : ℝ) =
          (a : ℝ) * (k : ℝ) - (c : ℝ) * (((a * k) / c : ℕ) : ℝ) := by
        have h' : (c : ℝ) * (((a * k) / c : ℕ) : ℝ) + (((a * k) % c : ℕ) : ℝ) =
            (a : ℝ) * (k : ℝ) := by exact_mod_cast Nat.div_add_mod (a * k) c
        linarith
      rw [hm]
      ring
    conv_lhs => rw [← hmod]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_Ico_sq_cast hc] at h_sq_mod
  have h_S1 :
      12 / (c : ℝ) * S1_ac + 12 / (a : ℝ) * S1_ca =
        6 * ((a : ℝ) - 1) * ((c : ℝ) - 1) * (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) +
          ((a : ℝ) ^ 2 - 1) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / ((a : ℝ) * (c : ℝ)) := by
    have hSq1 : Sq_q =
        ((a : ℝ) - 1) * (a : ℝ) * ((c : ℝ) - 1) -
          ((a : ℝ) - 1) * ((c : ℝ) - 1) / 2 - 2 * S1_ca := by
      linarith [h_double, hq_sum]
    rw [hSq1] at h_sq_mod
    field_simp [haR, hcR] at h_sq_mod ⊢
    linarith [h_sq_mod]
  have hf1 := twelve_dedekindSum_formula ha hc hcop
  have hf2 := twelve_dedekindSum_formula hc ha hcop.symm
  change 12 * dedekindSum (a : ℤ) c =
    2 * (a : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / (c : ℝ) -
      3 * ((c : ℝ) - 1) - 12 / (c : ℝ) * S1_ac at hf1
  change 12 * dedekindSum (c : ℤ) a =
    2 * (c : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / (a : ℝ) -
      3 * ((a : ℝ) - 1) - 12 / (a : ℝ) * S1_ca at hf2
  rw [hf1, hf2]
  have hsum12 :
      (2 * (a : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / (c : ℝ) -
          3 * ((c : ℝ) - 1) - 12 / (c : ℝ) * S1_ac) +
        (2 * (c : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / (a : ℝ) -
          3 * ((a : ℝ) - 1) - 12 / (a : ℝ) * S1_ca) =
      2 * (a : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / (c : ℝ) -
        3 * ((c : ℝ) - 1) +
        2 * (c : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / (a : ℝ) -
        3 * ((a : ℝ) - 1) - (12 / (c : ℝ) * S1_ac + 12 / (a : ℝ) * S1_ca) := by
    ring
  rw [hsum12, h_S1]
  field_simp [haR, hcR]
  ring

/-- **Dedekind Reciprocity Law (`ℤ` positive coprime form):**
for `0 < a`, `0 < c`, `IsCoprime a c`,
`12 s(a, c) + 12 s(c, a) = a / c + c / a + 1 / (a * c) - 3`. -/
theorem dedekind_reciprocity_int {a c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hcop : IsCoprime a c) :
    12 * dedekindSumZ a c + 12 * dedekindSumZ c a =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 := by
  have ha_nat : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
  have hc_nat : 0 < c.natAbs := Int.natAbs_pos.mpr hc.ne'
  have hcop_nat : Nat.Coprime a.natAbs c.natAbs := nat_coprime_of_isCoprime hcop
  have ha_eq : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha.le).symm
  have hc_eq : c = (c.natAbs : ℤ) := (Int.natAbs_of_nonneg hc.le).symm
  have hrec := dedekind_reciprocity_nat ha_nat hc_nat hcop_nat
  dsimp only [dedekindSumZ]
  conv_lhs => rw [ha_eq, hc_eq]
  rw [show ((a.natAbs : ℤ).natAbs) = a.natAbs from rfl,
    show ((c.natAbs : ℤ).natAbs) = c.natAbs from rfl] at *
  have haR : (a : ℝ) = (a.natAbs : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) ha_eq
  have hcR : (c : ℝ) = (c.natAbs : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hc_eq
  rw [haR, hcR]
  exact hrec

/-- **General Signed Dedekind Reciprocity Law (`a ≠ 0, c ≠ 0, IsCoprime a c`):**
`12 sgn(c) s(a, |c|) + 12 sgn(a) s(c, |a|) = a/c + c/a + 1/(a*c) - 3 sgn(a*c)`. -/
theorem dedekind_reciprocity_signed {a c : ℤ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hcop : IsCoprime a c) :
    12 * realSign c * dedekindSumZ a c + 12 * realSign a * dedekindSumZ c a =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 * realSign (a * c) := by
  have hcop_nat : Nat.Coprime a.natAbs c.natAbs := nat_coprime_of_isCoprime hcop
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hrec := dedekind_reciprocity_nat ha_pos hc_pos hcop_nat
  rcases Int.natAbs_eq a with ha_eq | ha_eq <;>
    rcases Int.natAbs_eq c with hc_eq | hc_eq
  · have ha' : 0 < a := by omega
    have hc' : 0 < c := by omega
    rw [realSign_pos hc', realSign_pos ha', realSign_pos (mul_pos ha' hc')]
    have h1 := dedekind_reciprocity_int ha' hc' hcop
    linarith [h1]
  · have ha' : 0 < a := by omega
    have hc' : c < 0 := by omega
    have hc_neg : c = -(c.natAbs : ℤ) := hc_eq
    have ha_pos' : a = (a.natAbs : ℤ) := ha_eq
    rw [realSign_of_neg hc', realSign_pos ha', realSign_of_neg (mul_neg_of_pos_of_neg ha' hc')]
    have hs1 : dedekindSumZ a c = dedekindSum (a.natAbs : ℤ) c.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [ha_pos']
    have hs2 : dedekindSumZ c a = -dedekindSum (c.natAbs : ℤ) a.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [hc_neg, dedekindSum_neg]
    rw [hs1, hs2]
    have haR : (a : ℝ) = (a.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) ha_pos'
    have hcR : (c : ℝ) = -(c.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hc_neg
    rw [haR, hcR]
    linarith [hrec, show (a.natAbs : ℝ) / -(c.natAbs : ℝ) + -(c.natAbs : ℝ) / (a.natAbs : ℝ) +
      1 / ((a.natAbs : ℝ) * -(c.natAbs : ℝ)) - 3 * -1 =
      -((a.natAbs : ℝ) / (c.natAbs : ℝ) + (c.natAbs : ℝ) / (a.natAbs : ℝ) +
        1 / ((a.natAbs : ℝ) * (c.natAbs : ℝ)) - 3) by ring]
  · have ha' : a < 0 := by omega
    have hc' : 0 < c := by omega
    have ha_neg : a = -(a.natAbs : ℤ) := ha_eq
    have hc_pos' : c = (c.natAbs : ℤ) := hc_eq
    rw [realSign_pos hc', realSign_of_neg ha', realSign_of_neg (mul_neg_of_neg_of_pos ha' hc')]
    have hs1 : dedekindSumZ a c = -dedekindSum (a.natAbs : ℤ) c.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [ha_neg, dedekindSum_neg]
    have hs2 : dedekindSumZ c a = dedekindSum (c.natAbs : ℤ) a.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [hc_pos']
    rw [hs1, hs2]
    have haR : (a : ℝ) = -(a.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) ha_neg
    have hcR : (c : ℝ) = (c.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hc_pos'
    rw [haR, hcR]
    linarith [hrec, show -(a.natAbs : ℝ) / (c.natAbs : ℝ) + (c.natAbs : ℝ) / -(a.natAbs : ℝ) +
      1 / (-(a.natAbs : ℝ) * (c.natAbs : ℝ)) - 3 * -1 =
      -((a.natAbs : ℝ) / (c.natAbs : ℝ) + (c.natAbs : ℝ) / (a.natAbs : ℝ) +
        1 / ((a.natAbs : ℝ) * (c.natAbs : ℝ)) - 3) by ring]
  · have ha' : a < 0 := by omega
    have hc' : c < 0 := by omega
    have ha_neg : a = -(a.natAbs : ℤ) := ha_eq
    have hc_neg : c = -(c.natAbs : ℤ) := hc_eq
    rw [realSign_of_neg hc', realSign_of_neg ha',
      realSign_pos (mul_pos_of_neg_of_neg ha' hc')]
    have hs1 : dedekindSumZ a c = -dedekindSum (a.natAbs : ℤ) c.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [ha_neg, dedekindSum_neg]
    have hs2 : dedekindSumZ c a = -dedekindSum (c.natAbs : ℤ) a.natAbs := by
      dsimp only [dedekindSumZ]; conv_lhs => rw [hc_neg, dedekindSum_neg]
    rw [hs1, hs2]
    have haR : (a : ℝ) = -(a.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) ha_neg
    have hcR : (c : ℝ) = -(c.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hc_neg
    rw [haR, hcR]
    linarith [hrec, show -(a.natAbs : ℝ) / -(c.natAbs : ℝ) + -(c.natAbs : ℝ) / -(a.natAbs : ℝ) +
      1 / (-(a.natAbs : ℝ) * -(c.natAbs : ℝ)) - 3 * 1 =
      (a.natAbs : ℝ) / (c.natAbs : ℝ) + (c.natAbs : ℝ) / (a.natAbs : ℝ) +
        1 / ((a.natAbs : ℝ) * (c.natAbs : ℝ)) - 3 by ring]

end DedekindReciprocity

end InfoGeometry.Algebraic.DedekindReciprocityFourier

end
