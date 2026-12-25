/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keystone 3: Atiyah `U(1)` Signature 2-Cocycle & Rademacher–Dedekind Fourier Identity

This module formalizes the bridge between Layer 2 (Atiyah 1987 `U(1)` / `SU(1, 1)` signature
2-cocycle) and Layer 4 (`ZMod c` finite abelian Fourier analysis & Dedekind sums):

1. **Atiyah Eq. (2.6) `SU(1,1)` / `U(1)` Signature 2-Cocycle & Prop. (2.15) Hyperbolic Vanishing:**
   * Group structure on `SU11 := {(a, b) ∈ ℂ² | ‖a‖² - ‖b‖² = 1}` with `‖a‖ ≥ 1` and `a ≠ 0`.
   * Normalized `U(1)` phase `phaseU1 g := g.a / ‖g.a‖` (`‖phaseU1 g‖ = 1`) and Atiyah 2-cocycle
     `atiyahU1Cocycle g₁ g₂ := phaseU1 (g₁ * g₂) / (phaseU1 g₁ * phaseU1 g₂)`.
   * Exact group 2-cocycle identity `c(g₁, g₂) * c(g₁ * g₂, g₃) = c(g₂, g₃) * c(g₁, g₂ * g₃)`,
     unit modulus `‖c(g₁, g₂)‖ = 1`, and open-right-half-plane positivity
     `0 < (1 + (g₁.b * conj g₂.b) / (g₁.a * g₂.a)).re` (ensuring a canonical principal phase in
     `(-π/2, π/2)`).
   * Hyperbolic subgroup vanishing (Atiyah Prop. 2.15): for `hyperbolicBoost η := (cosh η, sinh η)`,
     `phaseU1 = 1` and `atiyahU1Cocycle (hyperbolicBoost η₁) (hyperbolicBoost η₂) = 1`.
2. **Rademacher Cotangent Identity for Dedekind Sums via Discrete Fourier (`ZMod c`) Plancherel:**
   * Sawtooth `sawtooth c x` and Dedekind sum `dedekindSum a c` over `ZMod c`.
   * Character orthogonality `dft_orthogonality`, discrete Plancherel identity `dft_plancherel`,
     explicit transform `dft_sawtooth_eq_cot` (`k ≠ 0`), and Rademacher's cotangent identity
     `4 * c * dedekindSum a c = ∑ k ∈ Ico 1 c, cot (π k / c) * cot (π a k / c)` for `Coprime a c`.
-/

namespace InfoGeometry.Canonical.AtiyahDedekindFourierCocycle

section AtiyahU1Cocycle

/-- Group `SU(1, 1)` parameterized by `(a, b) ∈ ℂ × ℂ` with `‖a‖² - ‖b‖² = 1`. -/
@[ext]
structure SU11 where
  a : ℂ
  b : ℂ
  det_eq_one : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1

namespace SU11

lemma normSq_sub_normSq (g : SU11) : Complex.normSq g.a - Complex.normSq g.b = 1 := by
  simpa [Complex.normSq_eq_norm_sq] using g.det_eq_one

theorem norm_a_ge_one (g : SU11) : 1 ≤ ‖g.a‖ := by
  have hsq : 1 ≤ ‖g.a‖ ^ 2 := by linarith [g.det_eq_one, sq_nonneg ‖g.b‖]
  nlinarith [norm_nonneg g.a]

theorem a_ne_zero (g : SU11) : g.a ≠ 0 := by
  intro ha
  have h1 := norm_a_ge_one g
  rw [ha, norm_zero] at h1
  linarith

theorem norm_b_lt_norm_a (g : SU11) : ‖g.b‖ < ‖g.a‖ := by
  have hsq : ‖g.b‖ ^ 2 < ‖g.a‖ ^ 2 := by linarith [g.det_eq_one]
  nlinarith [norm_nonneg g.a, norm_nonneg g.b]

instance instOne : One SU11 where
  one := ⟨1, 0, by norm_num⟩

instance instMul : Mul SU11 where
  mul g₁ g₂ :=
    ⟨g₁.a * g₂.a + g₁.b * starRingEnd ℂ g₂.b,
     g₁.a * g₂.b + g₁.b * starRingEnd ℂ g₂.a, by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
        Complex.normSq_conj]
      have hre : (g₁.a * g₂.b * starRingEnd ℂ (g₁.b * starRingEnd ℂ g₂.a)).re =
          (g₁.a * g₂.a * starRingEnd ℂ (g₁.b * starRingEnd ℂ g₂.b)).re := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        congr 1
        ring
      have h1 := g₁.normSq_sub_normSq
      have h2 := g₂.normSq_sub_normSq
      rw [hre]
      nlinarith⟩

@[simp] lemma one_a : (1 : SU11).a = 1 := rfl
@[simp] lemma one_b : (1 : SU11).b = 0 := rfl
@[simp] lemma mul_a (g₁ g₂ : SU11) : (g₁ * g₂).a = g₁.a * g₂.a + g₁.b * starRingEnd ℂ g₂.b := rfl
@[simp] lemma mul_b (g₁ g₂ : SU11) : (g₁ * g₂).b = g₁.a * g₂.b + g₁.b * starRingEnd ℂ g₂.a := rfl

theorem mul_assoc_su11 (g₁ g₂ g₃ : SU11) : (g₁ * g₂) * g₃ = g₁ * (g₂ * g₃) := by
  ext <;> simp only [mul_a, mul_b, map_add, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply] <;> ring

end SU11

/-- Normalized `U(1)` phase `phaseU1 g := g.a / ‖g.a‖`. -/
noncomputable def phaseU1 (g : SU11) : ℂ := g.a / (‖g.a‖ : ℂ)

theorem phaseU1_norm (g : SU11) : ‖phaseU1 g‖ = 1 := by
  have ha : ‖g.a‖ ≠ 0 := norm_ne_zero_iff.mpr (SU11.a_ne_zero g)
  rw [phaseU1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g.a),
      div_self ha]

theorem phaseU1_ne_zero (g : SU11) : phaseU1 g ≠ 0 := by
  rw [← norm_ne_zero_iff, phaseU1_norm]
  exact one_ne_zero

/-- Atiyah's `U(1)` signature 2-cocycle `c(g₁, g₂) = phaseU1 (g₁ * g₂) / (phaseU1 g₁ * phaseU1 g₂)`. -/
noncomputable def atiyahU1Cocycle (g₁ g₂ : SU11) : ℂ :=
  phaseU1 (g₁ * g₂) / (phaseU1 g₁ * phaseU1 g₂)

theorem atiyahU1Cocycle_norm_one (g₁ g₂ : SU11) : ‖atiyahU1Cocycle g₁ g₂‖ = 1 := by
  rw [atiyahU1Cocycle, norm_div, norm_mul, phaseU1_norm, phaseU1_norm, phaseU1_norm]
  norm_num

/-- **Group 2-Cocycle Identity (Atiyah Eq. 2.6):**
`c(g₁, g₂) * c(g₁ * g₂, g₃) = c(g₂, g₃) * c(g₁, g₂ * g₃)`. -/
theorem atiyahU1Cocycle_cocycle_identity (g₁ g₂ g₃ : SU11) :
    atiyahU1Cocycle g₁ g₂ * atiyahU1Cocycle (g₁ * g₂) g₃ =
      atiyahU1Cocycle g₂ g₃ * atiyahU1Cocycle g₁ (g₂ * g₃) := by
  have h1 := phaseU1_ne_zero g₁
  have h2 := phaseU1_ne_zero g₂
  have h3 := phaseU1_ne_zero g₃
  have h12 := phaseU1_ne_zero (g₁ * g₂)
  have h23 := phaseU1_ne_zero (g₂ * g₃)
  unfold atiyahU1Cocycle
  rw [SU11.mul_assoc_su11 g₁ g₂ g₃]
  field_simp [h1, h2, h3, h12, h23]

/-- **Open Right-Half-Plane Positivity:**
`1 + (b₁ * conj b₂) / (a₁ * a₂)` has strictly positive real part, pinning the principal branch
phase strictly in `(-π/2, π/2)`. -/
theorem atiyah_ratio_re_pos (g₁ g₂ : SU11) :
    0 < (1 + (g₁.b * starRingEnd ℂ g₂.b) / (g₁.a * g₂.a)).re := by
  have ha1 : 0 < ‖g₁.a‖ := lt_of_lt_of_le zero_lt_one (SU11.norm_a_ge_one g₁)
  have ha2 : 0 < ‖g₂.a‖ := lt_of_lt_of_le zero_lt_one (SU11.norm_a_ge_one g₂)
  have hlt1 : ‖g₁.b‖ < ‖g₁.a‖ := SU11.norm_b_lt_norm_a g₁
  have hlt2 : ‖g₂.b‖ < ‖g₂.a‖ := SU11.norm_b_lt_norm_a g₂
  set z : ℂ := (g₁.b * starRingEnd ℂ g₂.b) / (g₁.a * g₂.a)
  have hz_lt : ‖z‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_conj]
    have hnum : ‖g₁.b‖ * ‖g₂.b‖ < ‖g₁.a‖ * ‖g₂.a‖ := by
      have hb1 : 0 ≤ ‖g₁.b‖ := norm_nonneg _
      have hb2 : 0 ≤ ‖g₂.b‖ := norm_nonneg _
      calc ‖g₁.b‖ * ‖g₂.b‖ ≤ ‖g₁.a‖ * ‖g₂.b‖ := mul_le_mul_of_nonneg_right (le_of_lt hlt1) hb2
        _ < ‖g₁.a‖ * ‖g₂.a‖ := mul_lt_mul_of_pos_left hlt2 ha1
    exact (div_lt_one (mul_pos ha1 ha2)).mpr hnum
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hre_gt : -1 < z.re := (abs_lt.mp (lt_of_le_of_lt hre hz_lt)).1
  simpa [Complex.add_re, Complex.one_re] using by linarith

/-- Hyperbolic boost element `(cosh η, sinh η) ∈ SU(1, 1)`. -/
noncomputable def hyperbolicBoost (η : ℝ) : SU11 where
  a := Real.cosh η
  b := Real.sinh η
  det_eq_one := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cosh_sq_sub_sinh_sq η

theorem hyperbolicBoost_mul (η₁ η₂ : ℝ) :
    hyperbolicBoost η₁ * hyperbolicBoost η₂ = hyperbolicBoost (η₁ + η₂) := by
  ext <;> simp only [hyperbolicBoost, SU11.mul_a, SU11.mul_b, Complex.conj_ofReal] <;>
    norm_cast
  · rw [Real.cosh_add]
  · rw [Real.sinh_add, add_comm]

theorem phaseU1_hyperbolicBoost (η : ℝ) : phaseU1 (hyperbolicBoost η) = 1 := by
  have hpos : 0 < Real.cosh η := Real.cosh_pos η
  have hne : (Real.cosh η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  rw [phaseU1, hyperbolicBoost]
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), div_self hne]

/-- **Atiyah Proposition 2.15 (Hyperbolic Subgroup Vanishing):**
`atiyahU1Cocycle` vanishes identically (`= 1`) along the hyperbolic subgroup. -/
theorem atiyahU1Cocycle_hyperbolicBoost (η₁ η₂ : ℝ) :
    atiyahU1Cocycle (hyperbolicBoost η₁) (hyperbolicBoost η₂) = 1 := by
  rw [atiyahU1Cocycle, hyperbolicBoost_mul, phaseU1_hyperbolicBoost,
      phaseU1_hyperbolicBoost, phaseU1_hyperbolicBoost]
  norm_num

end AtiyahU1Cocycle

section RademacherDedekindFourier

/-- Periodic sawtooth function `((x/c))` on `ZMod c`: `0` at `0`, `x.val / c - 1/2` otherwise. -/
noncomputable def sawtooth (c : ℕ) (x : ZMod c) : ℝ :=
  if x = 0 then 0 else (x.val : ℝ) / (c : ℝ) - 1 / 2

/-- Dedekind sum `s(a, c) = ∑ x : ZMod c, sawtooth c x * sawtooth c (a * x)`. -/
noncomputable def dedekindSum (a : ℤ) (c : ℕ) [NeZero c] : ℝ :=
  ∑ x : ZMod c, sawtooth c x * sawtooth c ((a : ZMod c) * x)

/-- Discrete Fourier character on `ZMod c`. -/
noncomputable def dftChar (c : ℕ) (k x : ZMod c) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (c : ℂ))

/-- Discrete Fourier transform on `ZMod c`. -/
noncomputable def dft (c : ℕ) [NeZero c] (f : ZMod c → ℂ) (k : ZMod c) : ℂ :=
  ∑ x : ZMod c, f x * dftChar c k x

private lemma exp_zmod_val_eq {c : ℕ} (hc : 0 < c) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((n % c : ℕ) : ℂ) / (c : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (c : ℂ)) := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have hdiv : n = n % c + c * (n / c) := (Nat.mod_add_div n c).symm
  have hcast : (n : ℂ) = ((n % c : ℕ) : ℂ) + (c : ℂ) * ((n / c : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (c : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((n % c : ℕ) : ℂ) / (c : ℂ) +
        ((n / c : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hc_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma dftChar_eq_mul_val {c : ℕ} [NeZero c] (hc : 0 < c) (k x : ZMod c) :
    dftChar c k x =
      Complex.exp (2 * Real.pi * Complex.I * (((k * x).val : ℕ) : ℂ) / (c : ℂ)) := by
  unfold dftChar
  rw [ZMod.val_mul]
  have hcast : ((k.val : ℂ) * (x.val : ℂ)) = ((k.val * x.val : ℕ) : ℂ) := by
    push_cast; ring
  rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I) (k.val : ℂ) (x.val : ℂ),
      hcast, exp_zmod_val_eq hc (k.val * x.val)]

lemma dftChar_mul_arg {c : ℕ} [NeZero c] (hc : 0 < c) (k a x : ZMod c) :
    dftChar c k (a * x) = dftChar c (k * a) x := by
  rw [dftChar_eq_mul_val hc k (a * x), dftChar_eq_mul_val hc (k * a) x, ← mul_assoc k a x]

lemma dftChar_add_left {c : ℕ} [NeZero c] (hc : 0 < c) (k₁ k₂ x : ZMod c) :
    dftChar c (k₁ + k₂) x = dftChar c k₁ x * dftChar c k₂ x := by
  unfold dftChar
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have h1 : (k₁ + k₂).val = (k₁.val + k₂.val) % c := ZMod.val_add k₁ k₂
  have hdiv : (k₁.val + k₂.val) = (k₁.val + k₂.val) % c + c * ((k₁.val + k₂.val) / c) :=
    (Nat.mod_add_div (k₁.val + k₂.val) c).symm
  have hdiv_mul : (k₁.val + k₂.val) * x.val =
      (k₁ + k₂).val * x.val + c * (((k₁.val + k₂.val) / c) * x.val) := by
    rw [h1]; nlinarith
  have hcast : (((k₁.val + k₂.val) * x.val : ℕ) : ℂ) =
      ((k₁ + k₂).val : ℂ) * (x.val : ℂ) +
        (c : ℂ) * ((((k₁.val + k₂.val) / c) * x.val : ℕ) : ℂ) := by
    exact_mod_cast hdiv_mul
  have hsum : 2 * (Real.pi : ℂ) * Complex.I * (k₁.val : ℂ) * (x.val : ℂ) / (c : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (k₂.val : ℂ) * (x.val : ℂ) / (c : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((k₁ + k₂).val : ℂ) * (x.val : ℂ) / (c : ℂ) +
        ((((k₁.val + k₂.val) / c) * x.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (k₁.val : ℂ) * (x.val : ℂ) / (c : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (k₂.val : ℂ) * (x.val : ℂ) / (c : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((k₁.val + k₂.val) * x.val : ℕ) : ℂ) / (c : ℂ) := by
      push_cast; field_simp [hc_ne]
    rw [hmul, hcast]
    field_simp [hc_ne]
  rw [← Complex.exp_add, hsum, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma dftChar_zero_left {c : ℕ} (x : ZMod c) : dftChar c 0 x = 1 := by
  simp [dftChar]

lemma dftChar_zero_right {c : ℕ} (k : ZMod c) : dftChar c k 0 = 1 := by
  simp [dftChar]

lemma conj_dftChar {c : ℕ} [NeZero c] (hc : 0 < c) (k x : ZMod c) :
    starRingEnd ℂ (dftChar c k x) = dftChar c (-k) x := by
  have hmul : dftChar c (-k) x * dftChar c k x = 1 := by
    rw [← dftChar_add_left hc (-k) k x, neg_add_cancel, dftChar_zero_left]
  have hconj : starRingEnd ℂ (dftChar c k x) * dftChar c k x = 1 := by
    unfold dftChar
    rw [← Complex.exp_conj]
    have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (c : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (x.val : ℂ) / (c : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [harg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : dftChar c k x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hconj.trans hmul.symm)

lemma dftChar_sub_right {c : ℕ} [NeZero c] (hc : 0 < c) (k x y : ZMod c) :
    dftChar c k x * starRingEnd ℂ (dftChar c k y) = dftChar c k (x - y) := by
  rw [conj_dftChar hc k y]
  have heq : (-k) * y = k * (-y) := by ring
  have h1 : dftChar c (-k) y = dftChar c k (-y) := by
    rw [dftChar_eq_mul_val hc (-k) y, dftChar_eq_mul_val hc k (-y), heq]
  have h2 : dftChar c k x * dftChar c k (-y) = dftChar c k (x + (-y)) := by
    have hcomm : ∀ a b : ZMod c, dftChar c a b = dftChar c b a := by
      intro a b; unfold dftChar; ring_nf
    rw [hcomm k x, hcomm k (-y), hcomm k (x + (-y)), ← dftChar_add_left hc x (-y) k]
  rw [h1, h2, ← sub_eq_add_neg]

private lemma dftChar_one_ne_one {c : ℕ} [NeZero c] (hc : 0 < c) {d : ZMod c} (hd : d ≠ 0) :
    dftChar c 1 d ≠ 1 := by
  intro heq
  unfold dftChar at heq
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd (by
    rw [← ZMod.natCast_zmod_val d, h]; simp))
  have hd_lt : d.val < c := ZMod.val_lt d
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have hone : (1 : ZMod c).val = 1 % c := by simpa using ZMod.val_natCast c 1
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq_re : (1 % c : ℕ) * d.val = (c : ℤ) * n := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((1 : ZMod c).val : ℂ) * (d.val : ℂ) / (c : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (((1 : ZMod c).val : ℂ) * (d.val : ℂ) / (c : ℂ))
          = 2 * Real.pi * Complex.I * ((1 : ZMod c).val : ℂ) * (d.val : ℂ) / (c : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    have hdiv := mul_left_cancel₀ h2piI hmul
    have hc_mul : ((1 : ZMod c).val : ℂ) * (d.val : ℂ) = (c : ℂ) * (n : ℂ) := by
      calc ((1 : ZMod c).val : ℂ) * (d.val : ℂ)
          = (((1 : ZMod c).val : ℂ) * (d.val : ℂ) / (c : ℂ)) * (c : ℂ) := by
            field_simp [hc_ne]
        _ = (n : ℂ) * (c : ℂ) := by rw [hdiv]
        _ = (c : ℂ) * (n : ℂ) := by ring
    have hc_int : (((((1 : ZMod c).val * d.val : ℕ) : ℤ) : ℂ)) = (((c : ℤ) * n : ℤ) : ℂ) := by
      push_cast; exact hc_mul
    have hint := Int.cast_injective (α := ℂ) hc_int
    rw [hone] at hint
    exact_mod_cast hint
  have hc_gt_one : 1 < c := by omega
  have h1mod : 1 % c = 1 := Nat.mod_eq_of_lt hc_gt_one
  rw [h1mod, Nat.cast_one, one_mul] at heq_re
  have hn_pos : 0 < n := by nlinarith
  have hn_ge : 1 ≤ n := hn_pos
  have hcontra : (c : ℤ) ≤ (d.val : ℤ) := by nlinarith
  omega

/-- **Character Orthogonality on `ZMod c`:** -/
theorem dft_orthogonality {c : ℕ} [NeZero c] (hc : 0 < c) (x y : ZMod c) :
    ∑ k : ZMod c, dftChar c k x * starRingEnd ℂ (dftChar c k y) =
      if x = y then (c : ℂ) else 0 := by
  simp_rw [dftChar_sub_right hc]
  by_cases hxy : x = y
  · subst hxy
    simp [sub_self, dftChar_zero_right]
  · simp only [hxy, ↓reduceIte]
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let ζ : ℂ := dftChar c 1 (x - y)
    have hζ_ne : ζ ≠ 1 := dftChar_one_ne_one hc hd
    have hc1 : c ≠ 1 := by
      intro h1
      subst h1
      exact hxy (Subsingleton.elim x y)
    have h1val : (1 : ZMod c).val = 1 := ZMod.val_one'' hc1
    have hpow : ∀ k : ZMod c, dftChar c k (x - y) = ζ ^ k.val := by
      intro k
      change dftChar c k (x - y) = (dftChar c 1 (x - y)) ^ k.val
      unfold dftChar
      rw [← Complex.exp_nat_mul, h1val]
      congr 1
      push_cast
      ring
    have hpowc : ζ ^ c = 1 := by
      have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
      change (dftChar c 1 (x - y)) ^ c = 1
      unfold dftChar
      rw [← Complex.exp_nat_mul, h1val]
      have harg : (c : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((x - y).val : ℂ) / (c : ℂ)) =
          (((x - y).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hc_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    calc ∑ k : ZMod c, dftChar c k (x - y)
        = ∑ k : ZMod c, ζ ^ k.val := Finset.sum_congr rfl fun k _ => hpow k
      _ = ∑ k ∈ Finset.range c, ζ ^ k := by
          refine Finset.sum_nbij (fun k : ZMod c => k.val) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
          · intro a _ b _ h; exact ZMod.val_injective c h
          · intro n hn
            refine ⟨(n : ZMod c), Finset.mem_univ _, ?_⟩
            simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
          · intro _ _; rfl
      _ = (ζ ^ c - 1) / (ζ - 1) := geom_sum_eq hζ_ne c
      _ = 0 := by rw [hpowc, sub_self, zero_div]

/-- **Discrete Plancherel Identity on `ZMod c`:** -/
theorem dft_plancherel {c : ℕ} [NeZero c] (hc : 0 < c) (f g : ZMod c → ℂ) :
    (c : ℂ) * ∑ x : ZMod c, f x * starRingEnd ℂ (g x) =
      ∑ k : ZMod c, dft c f k * starRingEnd ℂ (dft c g k) := by
  unfold dft
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  symm
  calc ∑ k : ZMod c, ∑ x : ZMod c, ∑ y : ZMod c,
        f x * dftChar c k x * (starRingEnd ℂ (g y) * starRingEnd ℂ (dftChar c k y))
      = ∑ x : ZMod c, ∑ y : ZMod c, ∑ k : ZMod c,
          (f x * starRingEnd ℂ (g y)) * (dftChar c k x * starRingEnd ℂ (dftChar c k y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ x : ZMod c, ∑ y : ZMod c,
          (f x * starRingEnd ℂ (g y)) * (if x = y then (c : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, dft_orthogonality hc x y]
    _ = ∑ x : ZMod c, (c : ℂ) * (f x * starRingEnd ℂ (g x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hyx
            simp [Ne.symm hyx]
          · intro hx
            exact absurd (Finset.mem_univ x) hx

private lemma weighted_geom_sum_eq (ζ : ℂ) (n : ℕ) :
    (ζ - 1) * ∑ x ∈ Finset.range n, (x : ℂ) * ζ ^ x =
      (n : ℂ) * ζ ^ n - ∑ x ∈ Finset.range n, ζ ^ (x + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma dft_sawtooth_zero {c : ℕ} [NeZero c] (hc : 0 < c) :
    dft c (fun x => (sawtooth c x : ℂ)) 0 = 0 := by
  unfold dft
  simp_rw [dftChar_zero_left, mul_one]
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  calc ∑ x : ZMod c, (sawtooth c x : ℂ)
      = ∑ x ∈ Finset.range c, (if x = 0 then (0 : ℂ) else (x : ℂ) / (c : ℂ) - 1 / 2) := by
        refine Finset.sum_nbij (fun x : ZMod c => x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
        · intro a _ b _ h; exact ZMod.val_injective c h
        · intro n hn
          refine ⟨(n : ZMod c), Finset.mem_univ _, ?_⟩
          simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
        · intro x _
          by_cases hx : x = 0
          · subst hx; simp [sawtooth]
          · have hxval : x.val ≠ 0 := fun hv => hx (by rw [← ZMod.natCast_zmod_val x, hv]; simp)
            unfold sawtooth
            simp only [hx, hxval, ↓reduceIte]
            push_cast
            rfl
    _ = ∑ x ∈ Finset.Ico 1 c, ((x : ℂ) / (c : ℂ) - 1 / 2) := by
        have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
        simp [hn0]
    _ = (∑ x ∈ Finset.Ico 1 c, (x : ℂ)) / (c : ℂ) - ((c - 1 : ℕ) : ℂ) / 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul]
        ring
    _ = 0 := by
        have hsum_nat : 2 * ∑ x ∈ Finset.Ico 1 c, x = c * (c - 1) := by
          have h1 : ∑ x ∈ Finset.Ico 1 c, x = ∑ x ∈ Finset.range c, x := by
            have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
              ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_insert (by simp), zero_add]
          rw [h1, mul_comm 2 _, Finset.sum_range_id_mul_two c]
        have hsum_C : (∑ x ∈ Finset.Ico 1 c, (x : ℂ)) = (c : ℂ) * ((c - 1 : ℕ) : ℂ) / 2 := by
          have hcast : ((2 * ∑ x ∈ Finset.Ico 1 c, x : ℕ) : ℂ) = ((c * (c - 1) : ℕ) : ℂ) := by
            exact_mod_cast hsum_nat
          push_cast at hcast ⊢
          linear_combination hcast / 2
        rw [hsum_C]
        field_simp [hc_ne]
        ring

/-- **Explicit Fourier Transform of Sawtooth:**
For `k ≠ 0` in `ZMod c`, `dft c sawtooth k = -(I / 2) * cot(π * k.val / c)`. -/
theorem dft_sawtooth_eq_cot {c : ℕ} [NeZero c] (hc : 0 < c) {k : ZMod c} (hk : k ≠ 0) :
    dft c (fun x => (sawtooth c x : ℂ)) k =
      -(Complex.I / 2) * (Real.cot (Real.pi * (k.val : ℝ) / (c : ℝ)) : ℂ) := by
  have hc1 : c ≠ 1 := fun h1 => by subst h1; exact hk (Subsingleton.elim k 0)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  have h1val : (1 : ZMod c).val = 1 := ZMod.val_one'' hc1
  let ζ : ℂ := dftChar c k 1
  have hζ_def : ζ = Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) / (c : ℂ))) := by
    change Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((1 : ZMod c).val : ℂ) / (c : ℂ)) = _
    rw [h1val]; push_cast; ring_nf
  have hζ_ne : ζ ≠ 1 := by
    have hcomm : dftChar c k 1 = dftChar c 1 k := by
      unfold dftChar; ring_nf
    change dftChar c k 1 ≠ 1
    rw [hcomm]
    exact dftChar_one_ne_one hc hk
  have hζ_pow : ∀ x : ZMod c, dftChar c k x = ζ ^ x.val := by
    intro x
    rw [hζ_def, ← Complex.exp_nat_mul]
    unfold dftChar
    congr 1; ring
  have hζ_c : ζ ^ c = 1 := by
    rw [hζ_def, ← Complex.exp_nat_mul]
    have harg : (c : ℂ) * (2 * Real.pi * Complex.I * ((k.val : ℂ) / (c : ℂ))) =
        (k.val : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hc_ne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hgeom0 : ∑ x ∈ Finset.range c, ζ ^ x = 0 := by
    rw [geom_sum_eq hζ_ne c, hζ_c, sub_self, zero_div]
  have hweighted : (ζ - 1) * ∑ x ∈ Finset.range c, (x : ℂ) * ζ ^ x = (c : ℂ) := by
    rw [weighted_geom_sum_eq ζ c, hζ_c, mul_one]
    have hshift : ∑ x ∈ Finset.range c, ζ ^ (x + 1) = ζ * ∑ x ∈ Finset.range c, ζ ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hshift, hgeom0, mul_zero, sub_zero]
  have hsum_weighted : ∑ x ∈ Finset.Ico 1 c, (x : ℂ) * ζ ^ x = (c : ℂ) / (ζ - 1) := by
    have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0 : ∑ x ∈ Finset.Ico 1 c, (x : ℂ) * ζ ^ x = ∑ x ∈ Finset.range c, (x : ℂ) * ζ ^ x := by
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [h0]
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hζ_ne) (by rw [mul_comm]; exact hweighted)
  have hsum_const : ∑ x ∈ Finset.Ico 1 c, ζ ^ x = -1 := by
    have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hgeom0
    exact eq_neg_of_add_eq_zero_right hgeom0
  have hdft_val : dft c (fun x => (sawtooth c x : ℂ)) k =
      ((∑ x ∈ Finset.Ico 1 c, (x : ℂ) * ζ ^ x) / (c : ℂ)) - (1 / 2 : ℂ) * ∑ x ∈ Finset.Ico 1 c, ζ ^ x := by
    unfold dft
    calc ∑ x : ZMod c, (sawtooth c x : ℂ) * dftChar c k x
        = ∑ x ∈ Finset.range c,
            (if x = 0 then (0 : ℂ) else ((x : ℂ) / (c : ℂ) - 1 / 2) * ζ ^ x) := by
          refine Finset.sum_nbij (fun x : ZMod c => x.val) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
          · intro a _ b _ h; exact ZMod.val_injective c h
          · intro n hn
            refine ⟨(n : ZMod c), Finset.mem_univ _, ?_⟩
            simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
          · intro x _
            rw [hζ_pow x]
            by_cases hx : x = 0
            · subst hx; simp [sawtooth]
            · have hxval : x.val ≠ 0 := fun hv => hx (by rw [← ZMod.natCast_zmod_val x, hv]; simp)
              unfold sawtooth
              simp only [hx, hxval, ↓reduceIte]
              push_cast
              rfl
      _ = ∑ x ∈ Finset.Ico 1 c, ((x : ℂ) * ζ ^ x / (c : ℂ) - (1 / 2 : ℂ) * ζ ^ x) := by
          have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
            ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
          simp only [hn0, ↓reduceIte]
          ring
      _ = ((∑ x ∈ Finset.Ico 1 c, (x : ℂ) * ζ ^ x) / (c : ℂ)) -
            (1 / 2 : ℂ) * ∑ x ∈ Finset.Ico 1 c, ζ ^ x := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hdft_val, hsum_weighted, hsum_const]
  have hcot_C : (Real.cot (Real.pi * (k.val : ℝ) / (c : ℝ)) : ℂ) =
      (ζ + 1) / (Complex.I * (1 - ζ)) := by
    have hcot : (Real.cot (Real.pi * (k.val : ℝ) / (c : ℝ)) : ℂ) =
        Complex.cot (Real.pi * ((k.val : ℂ) / (c : ℂ))) := by
      rw [Real.cot_eq_cos_div_sin, Complex.cot]
      push_cast
      rw [mul_div_assoc]
    rw [hcot, Complex.cot_pi_eq_exp_ratio, ← hζ_def]
  rw [hcot_C]
  have h1mζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ_ne)
  have hζm1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne
  field_simp [hc_ne, h1mζ, hζm1, Complex.I_ne_zero]
  ring

private lemma real_cot_add_int_mul_pi (x : ℝ) (n : ℤ) : Real.cot (x + n * Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hpow : ((-1 : ℝ) ^ n) ≠ 0 := zpow_ne_zero n (by norm_num)
  field_simp [hpow]

/-- **Rademacher Cotangent Identity for Dedekind Sums:**
For `0 < c` and `a` coprime to `c` modulo `c` (`IsUnit (a : ZMod c)`),
`4 * c * s(a, c) = ∑ k ∈ Ico 1 c, cot(π k / c) * cot(π a k / c)`. -/
theorem rademacher_cotangent_identity {c : ℕ} [NeZero c] (hc : 0 < c) {a : ℤ}
    (ha : IsUnit (a : ZMod c)) :
    4 * (c : ℝ) * dedekindSum a c =
      ∑ k ∈ Finset.Ico 1 c,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) := by
  rcases ha with ⟨u, hu⟩
  let f : ZMod c → ℂ := fun x => (sawtooth c x : ℂ)
  let g : ZMod c → ℂ := fun x => (sawtooth c ((a : ZMod c) * x) : ℂ)
  have hf_sum : ∑ x : ZMod c, f x * starRingEnd ℂ (g x) = (dedekindSum a c : ℂ) := by
    unfold dedekindSum
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [f, g, Complex.conj_ofReal]
  have hg_dft : ∀ k : ZMod c, dft c g k = dft c f (k * (u⁻¹ : (ZMod c)ˣ)) := by
    intro k
    unfold dft
    refine Fintype.sum_bijective (fun x : ZMod c => (u : ZMod c) * x)
      (Units.mulLeft_bijective u) _ _ fun x => ?_
    have hux : (a : ZMod c) * x = (u : ZMod c) * x := by rw [hu]
    change f ((a : ZMod c) * x) * dftChar c k x =
      f ((u : ZMod c) * x) * dftChar c (k * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) ((u : ZMod c) * x)
    rw [hux, dftChar_mul_arg hc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hg0 : dft c g 0 = 0 := by
    rw [hg_dft 0, zero_mul]
    exact dft_sawtooth_zero hc
  have hf0 : dft c f 0 = 0 := dft_sawtooth_zero hc
  have hpl := dft_plancherel hc f g
  rw [hf_sum] at hpl
  have hrhs : ∑ k : ZMod c, dft c f k * starRingEnd ℂ (dft c g k) =
      ∑ m : ZMod c, dft c f (m * (u : (ZMod c)ˣ)) * starRingEnd ℂ (dft c f m) := by
    refine Fintype.sum_bijective (fun k : ZMod c => k * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
      (Units.mulRight_bijective u⁻¹) _ _ fun k => ?_
    rw [hg_dft k, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hnonzero : ∑ m : ZMod c, dft c f (m * (u : (ZMod c)ˣ)) * starRingEnd ℂ (dft c f m) =
      ∑ m ∈ (Finset.univ : Finset (ZMod c)).erase 0,
        ((1 / 4 : ℂ) *
          (Real.cot (Real.pi * ((m * (u : (ZMod c)ˣ)).val : ℝ) / (c : ℝ)) : ℂ) *
          (Real.cot (Real.pi * (m.val : ℝ) / (c : ℝ)) : ℂ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod c))]
    rw [zero_mul, hf0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmu0 : m * (u : (ZMod c)ˣ) ≠ 0 := by
      intro h0
      have := congrArg (· * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) h0
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at this
      exact hm0 this
    rw [dft_sawtooth_eq_cot hc hm0, dft_sawtooth_eq_cot hc hmu0]
    simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(Real.cot (Real.pi * ((m * (u : (ZMod c)ˣ)).val : ℝ) / (c : ℝ)) : ℂ) *
      (Real.cot (Real.pi * (m.val : ℝ) / (c : ℝ)) : ℂ) / 4) * hII
  have hcot_shift : ∀ m : ZMod c,
      Real.cot (Real.pi * ((m * (u : (ZMod c)ˣ)).val : ℝ) / (c : ℝ)) =
        Real.cot (Real.pi * ((a : ℝ) * (m.val : ℝ)) / (c : ℝ)) := by
    intro m
    have heq_zmod : m * (u : (ZMod c)ˣ) = (a : ZMod c) * m := by
      rw [← hu, mul_comm]
    rw [heq_zmod]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    have hdvd : (c : ℤ) ∣ (((((a : ZMod c) * m).val : ℤ)) - a * (m.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rcases hdvd with ⟨q, hq⟩
    have harg : Real.pi * ((((a : ZMod c) * m).val : ℕ) : ℝ) / (c : ℝ) =
        Real.pi * ((a : ℝ) * (m.val : ℝ)) / (c : ℝ) + (q : ℝ) * Real.pi := by
      have hqr : ((((a : ZMod c) * m).val : ℕ) : ℝ) = (a : ℝ) * (m.val : ℝ) + (c : ℝ) * (q : ℝ) := by
        exact_mod_cast (show (((((a : ZMod c) * m).val : ℤ)) = a * (m.val : ℤ) + (c : ℤ) * q) by linarith)
      rw [hqr]
      field_simp [hc_ne]
    rw [harg]
    exact real_cot_add_int_mul_pi _ q
  have hsum_Ico : ∑ m ∈ (Finset.univ : Finset (ZMod c)).erase 0,
      ((1 / 4 : ℂ) *
        (Real.cot (Real.pi * ((m * (u : (ZMod c)ˣ)).val : ℝ) / (c : ℝ)) : ℂ) *
        (Real.cot (Real.pi * (m.val : ℝ) / (c : ℝ)) : ℂ)) =
      (1 / 4 : ℂ) * ∑ k ∈ Finset.Ico 1 c,
        (Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) : ℂ) *
          (Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) : ℂ) := by
    simp_rw [mul_assoc (1 / 4 : ℂ)]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun m => m.val) ?_ ?_ ?_ ?_
    · intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun hv => hm0 (by
        rw [← ZMod.natCast_zmod_val m, hv]; simp))
      exact Finset.mem_Ico.mpr ⟨hm_pos, ZMod.val_lt m⟩
    · intro m₁ _ m₂ _ h
      exact ZMod.val_injective c h
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkc : k < c := (Finset.mem_Ico.mp hk).2
      refine ⟨(k : ZMod c), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h0
        have hval : ((k : ZMod c)).val = 0 := by rw [h0]; simp
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkc] at hval
        omega
      · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkc]
    · intro m _
      rw [hcot_shift m, mul_comm]
  rw [hrhs, hnonzero, hsum_Ico] at hpl
  have hC : 4 * ((c : ℂ) * (dedekindSum a c : ℂ)) =
      ∑ k ∈ Finset.Ico 1 c,
        (Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) : ℂ) *
          (Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) : ℂ) := by
    rw [hpl]
    ring
  have hC' : ((4 * (c : ℝ) * dedekindSum a c : ℝ) : ℂ) =
      ((∑ k ∈ Finset.Ico 1 c,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) : ℝ) : ℂ) := by
    push_cast
    simpa [mul_assoc] using hC
  exact Complex.ofReal_injective hC'

end RademacherDedekindFourier

end InfoGeometry.Canonical.AtiyahDedekindFourierCocycle
