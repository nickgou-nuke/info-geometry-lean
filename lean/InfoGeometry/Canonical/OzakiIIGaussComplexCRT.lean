/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiIICRTExactness
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Ozaki Scheme II Complex Gauss 3-GEMM & 16-Modulus CRT Exactness

This module formalizes the exact modular arithmetic behind the single-pass
modular Gauss 3-GEMM complex Ozaki II CRT kernel and the 16-modulus DRAM-aligned
table (`gb10Moduli16`):

* `gb10Moduli16`: verification that `[256, 255, 253, 251, 247, 241, 239, 233,
  229, 227, 223, 211, 199, 197, 193, 191]` is strictly positive, pairwise coprime,
  exceeds `2^124`, and exactly recovers every integer satisfying `|C| ≤ 2^123`.
* `int32_dot_product_lt_two_pow_31_of_le_65536`: guarantees zero `INT32` accumulator
  overflow for signed `INT8` tensor-core dot products up to inner dimension `K ≤ 65536`
  (covering `2048` and unfolded `4096`-dimensional contractions).
* `complex_mantissa53_real_part_abs_le_two_pow_123` &
  `complex_mantissa53_imag_part_abs_le_two_pow_123`: dynamic-range bounds showing both
  real and imaginary 53-bit integer dot products lie inside `[-2^123, 2^123]` for all
  `K ≤ 65536`.
* `gauss_three_mul_real_modEq`, `gauss_three_mul_imag_modEq`, and
  `gb10Moduli16_exact_complex_gauss_recovery`: proof that computing only 3 modular
  products `(P1, P2, P3)` per modulus recovers both `C_re` and `C_im` identically
  over `ℤ` via `garnerReconstruct` and `symmetricCenter`.
* `harmonic_surface_volume_ratio`: links the volume-to-surface ratio
  `2MNK / (S(MK + KN + MN))` to the harmonic-mean dispatch gate
  `3MNK ≥ N_crit (MN + NK + KM)`.
-/

namespace InfoGeometry.Canonical.OzakiIIGaussComplexCRT

open scoped BigOperators
open InfoGeometry.Canonical.OzakiIICRTExactness

section GB10Moduli16

/-- The 16-modulus pairwise-coprime CRT table used for 16-byte DRAM-aligned
`Ozaki II CRT` runs (`S = 16`). -/
def gb10Moduli16 : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191]

theorem gb10Moduli16_pos : ∀ m ∈ gb10Moduli16, 0 < m := by
  decide

theorem gb10Moduli16_pairwise_coprime : gb10Moduli16.Pairwise Nat.Coprime := by
  decide

theorem gb10Moduli16_prod_gt_two_pow_124 : (2 ^ 124 : ℤ) < (gb10Moduli16.prod : ℤ) := by
  norm_num [gb10Moduli16]

/-- Exact dynamic-range envelope for `gb10Moduli16`:
`2^125 < ∏ m_r < 2^128` (guarantees both 124-bit signed exactness and `__uint128_t` non-overflow). -/
theorem gb10Moduli16_prod_bounds :
    (2 ^ 125 : ℤ) < (gb10Moduli16.prod : ℤ) ∧ (gb10Moduli16.prod : ℤ) < (2 ^ 128 : ℤ) := by
  norm_num [gb10Moduli16]

/-- Exact Garner CRT recovery for `gb10Moduli16` for every integer `C` with
`|C| ≤ 2^123`. -/
theorem gb10Moduli16_exact_recovery (C : ℤ) (hC : |C| ≤ 2 ^ 123) :
    symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16
          (gb10Moduli16.map fun m : ℕ => C % (m : ℤ))) = C := by
  apply ozaki_ii_garner_exact_recovery gb10Moduli16 gb10Moduli16_pos
    gb10Moduli16_pairwise_coprime
  have h2 : 2 * |C| ≤ (2 ^ 124 : ℤ) := by
    have hpow : (2 : ℤ) * 2 ^ 123 = 2 ^ 124 := by norm_num
    linarith [hC, hpow]
  exact lt_of_le_of_lt h2 gb10Moduli16_prod_gt_two_pow_124

end GB10Moduli16

section ComplexGaussBounds

/-- Zero signed `INT32` accumulator overflow for inner dimension `K ≤ 65536`
(`65536 * 128^2 = 2^30 < 2^31`). -/
theorem int32_dot_product_lt_two_pow_31_of_le_65536
    (K : ℕ) (hK : K ≤ 65536) (a b : Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| < 2 ^ 31 := by
  have hle : |∑ i : Fin K, a i * b i| ≤ 65536 * 128 ^ 2 := by
    calc
      |∑ i : Fin K, a i * b i|
          ≤ ∑ i : Fin K, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin K, |a i| * |b i| := by simp [abs_mul]
      _ ≤ ∑ _i : Fin K, (128 : ℤ) * 128 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (ha i) (hb i) (abs_nonneg _) (by norm_num)
      _ = (K : ℤ) * 128 ^ 2 := by simp [sq]
      _ ≤ 65536 * 128 ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by norm_num)
  linarith

/-- Real part of a complex 53-bit integer mantissa dot product of length `K ≤ 65536`
is bounded in magnitude by `2^123`. -/
theorem complex_mantissa53_real_part_abs_le_two_pow_123
    {K : ℕ} (hK : K ≤ 65536) (aR aI bR bI : Fin K → ℤ)
    (haR : ∀ i, |aR i| ≤ 2 ^ 53) (haI : ∀ i, |aI i| ≤ 2 ^ 53)
    (hbR : ∀ i, |bR i| ≤ 2 ^ 53) (hbI : ∀ i, |bI i| ≤ 2 ^ 53) :
    |∑ i : Fin K, (aR i * bR i - aI i * bI i)| ≤ 2 ^ 123 := by
  calc
    |∑ i : Fin K, (aR i * bR i - aI i * bI i)|
        ≤ ∑ i : Fin K, |aR i * bR i - aI i * bI i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, (2 : ℤ) ^ 107 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          |aR i * bR i - aI i * bI i|
              ≤ |aR i * bR i| + |aI i * bI i| := abs_sub _ _
          _ = |aR i| * |bR i| + |aI i| * |bI i| := by simp [abs_mul]
          _ ≤ (2 : ℤ) ^ 53 * 2 ^ 53 + 2 ^ 53 * 2 ^ 53 := by
              exact add_le_add
                (mul_le_mul (haR i) (hbR i) (abs_nonneg _) (by norm_num))
                (mul_le_mul (haI i) (hbI i) (abs_nonneg _) (by norm_num))
          _ = 2 ^ 107 := by norm_num
    _ = (K : ℤ) * (2 ^ 107 : ℤ) := by simp
    _ ≤ 65536 * (2 ^ 107 : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    _ = 2 ^ 123 := by norm_num

/-- Imaginary part of a complex 53-bit integer mantissa dot product of length
`K ≤ 65536` is bounded in magnitude by `2^123`. -/
theorem complex_mantissa53_imag_part_abs_le_two_pow_123
    {K : ℕ} (hK : K ≤ 65536) (aR aI bR bI : Fin K → ℤ)
    (haR : ∀ i, |aR i| ≤ 2 ^ 53) (haI : ∀ i, |aI i| ≤ 2 ^ 53)
    (hbR : ∀ i, |bR i| ≤ 2 ^ 53) (hbI : ∀ i, |bI i| ≤ 2 ^ 53) :
    |∑ i : Fin K, (aR i * bI i + aI i * bR i)| ≤ 2 ^ 123 := by
  calc
    |∑ i : Fin K, (aR i * bI i + aI i * bR i)|
        ≤ ∑ i : Fin K, |aR i * bI i + aI i * bR i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, (2 : ℤ) ^ 107 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          |aR i * bI i + aI i * bR i|
              ≤ |aR i * bI i| + |aI i * bR i| := abs_add_le _ _
          _ = |aR i| * |bI i| + |aI i| * |bR i| := by simp [abs_mul]
          _ ≤ (2 : ℤ) ^ 53 * 2 ^ 53 + 2 ^ 53 * 2 ^ 53 := by
              exact add_le_add
                (mul_le_mul (haR i) (hbI i) (abs_nonneg _) (by norm_num))
                (mul_le_mul (haI i) (hbR i) (abs_nonneg _) (by norm_num))
          _ = 2 ^ 107 := by norm_num
    _ = (K : ℤ) * (2 ^ 107 : ℤ) := by simp
    _ ≤ 65536 * (2 ^ 107 : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    _ = 2 ^ 123 := by norm_num

end ComplexGaussBounds

section ModularGaussIdentity

/-- Exact modular congruence `P1 - P2 ≡ ∑ i, (aR i * bR i - aI i * bI i) [ZMOD m]`
for any choice of modular residue representatives of `aR, aI, bR, bI`. -/
theorem gauss_three_mul_real_modEq
    {K : ℕ} (m : ℤ)
    (aR aI bR bI aR' aI' bR' bI' : Fin K → ℤ)
    (haR : ∀ i, aR' i ≡ aR i [ZMOD m])
    (haI : ∀ i, aI' i ≡ aI i [ZMOD m])
    (hbR : ∀ i, bR' i ≡ bR i [ZMOD m])
    (hbI : ∀ i, bI' i ≡ bI i [ZMOD m]) :
    (∑ i : Fin K, aR' i * bR' i) - (∑ i : Fin K, aI' i * bI' i) ≡
      ∑ i : Fin K, (aR i * bR i - aI i * bI i) [ZMOD m] := by
  have h1 :
      (∑ i : Fin K, aR' i * bR' i) ≡ (∑ i : Fin K, aR i * bR i) [ZMOD m] :=
    int8_dot_product_residue_congruent m aR bR aR' bR' haR hbR
  have h2 :
      (∑ i : Fin K, aI' i * bI' i) ≡ (∑ i : Fin K, aI i * bI i) [ZMOD m] :=
    int8_dot_product_residue_congruent m aI bI aI' bI' haI hbI
  simpa [Finset.sum_sub_distrib] using h1.sub h2

/-- Exact modular Gauss 3-multiply congruence
`P3 - P1 - P2 ≡ ∑ i, (aR i * bI i + aI i * bR i) [ZMOD m]`
using `P3 = ∑ i, aS' i * bS' i` with `aS' i ≡ aR i + aI i` and
`bS' i ≡ bR i + bI i [ZMOD m]`. -/
theorem gauss_three_mul_imag_modEq
    {K : ℕ} (m : ℤ)
    (aR aI bR bI aR' aI' aS' bR' bI' bS' : Fin K → ℤ)
    (haR : ∀ i, aR' i ≡ aR i [ZMOD m])
    (haI : ∀ i, aI' i ≡ aI i [ZMOD m])
    (haS : ∀ i, aS' i ≡ aR i + aI i [ZMOD m])
    (hbR : ∀ i, bR' i ≡ bR i [ZMOD m])
    (hbI : ∀ i, bI' i ≡ bI i [ZMOD m])
    (hbS : ∀ i, bS' i ≡ bR i + bI i [ZMOD m]) :
    (∑ i : Fin K, aS' i * bS' i) -
        (∑ i : Fin K, aR' i * bR' i) -
        (∑ i : Fin K, aI' i * bI' i) ≡
      ∑ i : Fin K, (aR i * bI i + aI i * bR i) [ZMOD m] := by
  have h1 :
      (∑ i : Fin K, aR' i * bR' i) ≡ (∑ i : Fin K, aR i * bR i) [ZMOD m] :=
    int8_dot_product_residue_congruent m aR bR aR' bR' haR hbR
  have h2 :
      (∑ i : Fin K, aI' i * bI' i) ≡ (∑ i : Fin K, aI i * bI i) [ZMOD m] :=
    int8_dot_product_residue_congruent m aI bI aI' bI' haI hbI
  have h3 :
      (∑ i : Fin K, aS' i * bS' i) ≡
        (∑ i : Fin K, (aR i + aI i) * (bR i + bI i)) [ZMOD m] :=
    int8_dot_product_residue_congruent m
      (fun i => aR i + aI i) (fun i => bR i + bI i) aS' bS' haS hbS
  have hid :
      (∑ i : Fin K, (aR i + aI i) * (bR i + bI i)) -
          (∑ i : Fin K, aR i * bR i) -
          (∑ i : Fin K, aI i * bI i) =
        ∑ i : Fin K, (aR i * bI i + aI i * bR i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hid]
  exact (h3.sub h1).sub h2

/-- **Conditional exact complex Gauss/Garner CRT recovery (`gb10Moduli16`)**:
for any inner dimension `K ≤ 65536` and signed 53-bit integer mantissas
`aR, aI, bR, bI`, residue representatives satisfying the displayed congruence
hypotheses suffice for Garner reconstruction with symmetric centering to recover
both `C_re` and `C_im` over `ℤ`. This theorem does not construct the residue
representatives, prove signed-INT8 quantization or packed-dot-product semantics,
or establish CUDA execution. -/
theorem gb10Moduli16_exact_complex_gauss_recovery
    {K : ℕ} (hK : K ≤ 65536) (aR aI bR bI : Fin K → ℤ)
    (aRRes aIRes aSRes bRRes bIRes bSRes : ℕ → Fin K → ℤ)
    (haR : ∀ i, |aR i| ≤ 2 ^ 53) (haI : ∀ i, |aI i| ≤ 2 ^ 53)
    (hbR : ∀ i, |bR i| ≤ 2 ^ 53) (hbI : ∀ i, |bI i| ≤ 2 ^ 53)
    (haRRes : ∀ m ∈ gb10Moduli16, ∀ i, aRRes m i ≡ aR i [ZMOD (m : ℤ)])
    (haIRes : ∀ m ∈ gb10Moduli16, ∀ i, aIRes m i ≡ aI i [ZMOD (m : ℤ)])
    (haSRes : ∀ m ∈ gb10Moduli16, ∀ i, aSRes m i ≡ aR i + aI i [ZMOD (m : ℤ)])
    (hbRRes : ∀ m ∈ gb10Moduli16, ∀ i, bRRes m i ≡ bR i [ZMOD (m : ℤ)])
    (hbIRes : ∀ m ∈ gb10Moduli16, ∀ i, bIRes m i ≡ bI i [ZMOD (m : ℤ)])
    (hbSRes : ∀ m ∈ gb10Moduli16, ∀ i, bSRes m i ≡ bR i + bI i [ZMOD (m : ℤ)]) :
    let p1 := fun m : ℕ => ∑ i : Fin K, aRRes m i * bRRes m i
    let p2 := fun m : ℕ => ∑ i : Fin K, aIRes m i * bIRes m i
    let p3 := fun m : ℕ => ∑ i : Fin K, aSRes m i * bSRes m i
    symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16
          (gb10Moduli16.map fun m => (p1 m - p2 m) % (m : ℤ))) =
      ∑ i : Fin K, (aR i * bR i - aI i * bI i) ∧
    symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16
          (gb10Moduli16.map fun m => (p3 m - p1 m - p2 m) % (m : ℤ))) =
      ∑ i : Fin K, (aR i * bI i + aI i * bR i) := by
  intro p1 p2 p3
  have h2pow : (2 : ℤ) * 2 ^ 123 = 2 ^ 124 := by norm_num
  constructor
  · have hC : |∑ i : Fin K, (aR i * bR i - aI i * bI i)| ≤ 2 ^ 123 :=
      complex_mantissa53_real_part_abs_le_two_pow_123 hK aR aI bR bI haR haI hbR hbI
    have hBound : 2 * |∑ i : Fin K, (aR i * bR i - aI i * bI i)| < (gb10Moduli16.prod : ℤ) :=
      lt_of_le_of_lt (by nlinarith) gb10Moduli16_prod_gt_two_pow_124
    have hRes : ∀ m ∈ gb10Moduli16,
        (p1 m - p2 m) ≡ ∑ i : Fin K, (aR i * bR i - aI i * bI i) [ZMOD (m : ℤ)] := by
      intro m hm
      exact gauss_three_mul_real_modEq (m : ℤ) aR aI bR bI
        (aRRes m) (aIRes m) (bRRes m) (bIRes m)
        (haRRes m hm) (haIRes m hm) (hbRRes m hm) (hbIRes m hm)
    exact ozaki_ii_garner_exact_recovery_of_residue_congruence
      gb10Moduli16 gb10Moduli16_pos gb10Moduli16_pairwise_coprime
      (∑ i : Fin K, (aR i * bR i - aI i * bI i)) hBound
      (fun m => p1 m - p2 m) hRes
  · have hC : |∑ i : Fin K, (aR i * bI i + aI i * bR i)| ≤ 2 ^ 123 :=
      complex_mantissa53_imag_part_abs_le_two_pow_123 hK aR aI bR bI haR haI hbR hbI
    have hBound : 2 * |∑ i : Fin K, (aR i * bI i + aI i * bR i)| < (gb10Moduli16.prod : ℤ) :=
      lt_of_le_of_lt (by nlinarith) gb10Moduli16_prod_gt_two_pow_124
    have hRes : ∀ m ∈ gb10Moduli16,
        (p3 m - p1 m - p2 m) ≡ ∑ i : Fin K, (aR i * bI i + aI i * bR i) [ZMOD (m : ℤ)] := by
      intro m hm
      exact gauss_three_mul_imag_modEq (m : ℤ) aR aI bR bI
        (aRRes m) (aIRes m) (aSRes m) (bRRes m) (bIRes m) (bSRes m)
        (haRRes m hm) (haIRes m hm) (haSRes m hm)
        (hbRRes m hm) (hbIRes m hm) (hbSRes m hm)
    exact ozaki_ii_garner_exact_recovery_of_residue_congruence
      gb10Moduli16 gb10Moduli16_pos gb10Moduli16_pairwise_coprime
      (∑ i : Fin K, (aR i * bI i + aI i * bR i)) hBound
      (fun m => p3 m - p1 m - p2 m) hRes

end ModularGaussIdentity

section SurfaceToVolumeThreshold

/-- Exact algebraic equivalence between the GEMM compute-to-conversion FLOP/element
ratio `2MNK / (S(MK + KN + MN))` and the harmonic mean `H = 3MNK / (MK + KN + MN)`
used by the scale-gated `N_crit` preload router. -/
theorem harmonic_surface_volume_ratio
    (M N K S : ℝ) (hS : 0 < S) :
    2 * M * N * K / (S * (M * K + K * N + M * N)) =
      (2 / (3 * S)) * (3 * M * N * K / (M * K + K * N + M * N)) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  field_simp [hS0]

/-- Polynomial form of the `N_crit` harmonic-mean dispatch guard
`H * (MN + NK + KM) ≤ 3MNK` used without division in `ozaki2_preload.cu`. -/
theorem harmonic_surface_volume_ge_of_min_dim
    {M N K H : ℝ} (hDenom : 0 < M * N + N * K + K * M)
    (hGuard : H * (M * N + N * K + K * M) ≤ 3 * M * N * K) :
    H ≤ 3 * M * N * K / (M * N + N * K + K * M) :=
  (le_div_iff₀ hDenom).mpr hGuard

end SurfaceToVolumeThreshold

section ScalarGaussAndCRTIdempotents

/-- Scalar real-part modular Gauss congruence: `P1 - P2 ≡ ar * br - ai * bi [ZMOD m]`. -/
theorem modular_gauss_real_congruent (m ar ai br bi P1 P2 : ℤ)
    (h1 : P1 ≡ ar * br [ZMOD m])
    (h2 : P2 ≡ ai * bi [ZMOD m]) :
    P1 - P2 ≡ ar * br - ai * bi [ZMOD m] :=
  h1.sub h2

/-- Scalar imaginary-part modular Gauss congruence:
`(P3 - P1 - P2) ≡ ar * bi + ai * br [ZMOD m]` whenever
`P1 ≡ ar * br`, `P2 ≡ ai * bi`, and `P3 ≡ (ar + ai) * (br + bi) [ZMOD m]`. -/
theorem modular_gauss_imag_congruent (m ar ai br bi P1 P2 P3 : ℤ)
    (h1 : P1 ≡ ar * br [ZMOD m])
    (h2 : P2 ≡ ai * bi [ZMOD m])
    (h3 : P3 ≡ (ar + ai) * (br + bi) [ZMOD m]) :
    P3 - P1 - P2 ≡ ar * bi + ai * br [ZMOD m] := by
  have hsub : P3 - P1 - P2 ≡ (ar + ai) * (br + bi) - ar * br - ai * bi [ZMOD m] :=
    (h3.sub h1).sub h2
  have halg : (ar + ai) * (br + bi) - ar * br - ai * bi = ar * bi + ai * br := by
    simp only [add_mul, mul_add]
    abel
  rwa [halg] at hsub

/-- Idempotency of orthogonal CRT sector elements inside `Π i, ZMod (m i)`:
`e s * e s = e s`. -/
theorem crt_idempotent_sq {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (e : ι → ∀ i, ZMod (m i))
    (he : ∀ s i, e s i = if s = i then 1 else 0)
    (s : ι) :
    e s * e s = e s := by
  ext i
  simp only [Pi.mul_apply, he]
  split_ifs <;> simp

/-- Off-diagonal cross-sector vanishing in the CRT product ring `Π i, ZMod (m i)`:
orthogonal CRT idempotents `e s` satisfy `e s * e t = 0` for `s ≠ t`. -/
theorem crt_cross_sector_vanishing {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (e : ι → ∀ i, ZMod (m i))
    (he : ∀ s i, e s i = if s = i then 1 else 0)
    {s t : ι} (hst : s ≠ t) :
    e s * e t = 0 := by
  ext i
  simp only [Pi.mul_apply, Pi.zero_apply, he]
  by_cases hsi : s = i
  · subst hsi
    simp [hst.symm]
  · simp [hsi]

/-- Completeness of orthogonal CRT idempotents in `Π i, ZMod (m i)`:
`∑ s, e s = 1`. -/
theorem crt_idempotent_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (e : ι → ∀ i, ZMod (m i))
    (he : ∀ s i, e s i = if s = i then 1 else 0) :
    (∑ s : ι, e s) = 1 := by
  ext i
  simp [Finset.sum_apply, he]

end ScalarGaussAndCRTIdempotents

end InfoGeometry.Canonical.OzakiIIGaussComplexCRT
