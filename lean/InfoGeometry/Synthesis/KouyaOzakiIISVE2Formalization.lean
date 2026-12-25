/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import MathArchetypes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization of Kouya (arXiv:2609.27831v1): Ozaki Scheme II on Arm SVE2-i8mm

Formalizes in native Mathlib v4.36.0 all core mathematical results extracted
from Tomonori Kouya, *"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision
Matrix Multiplication on Intel AMX-INT8 and Arm SVE2-i8mm"* (`arXiv:2609.27831v1`):

1. **Shared-Exponent Integerized Product & Unique CRT Bound (Sec. 4.2--4.3, Eq. 1--4):**
   - `int_prod_bound`: if `|a k| ≤ B` and `|b k| ≤ B` for `k < K`, then
     `|∑ k, a k * b k| ≤ K * B * B`.
   - `int_prod_crt_recovery`: whenever `2 * K * B * B < P`, balanced `smod`
     recovers `∑ k, a k * b k` uniquely from any `Y ≡ ∑ k, a k * b k [ZMOD P]`.
2. **Tighter Centered-INT8 No-Overflow Bound (`m ≤ 255`, Sec. 4.3a):**
   - `int8_centered_127_no_int32_overflow`: for `|a k|, |b k| ≤ 127` and
     `K ≤ 133144` (`⌊(2^31 - 1) / 127^2⌋ = 133144`; note Kouya Sec. 4.3a
     overstates this by 2 as `133146`), `|∑ k, a k * b k| < 2^31` (exact INT32 accumulation).
3. **Two-Limb Balanced Base-128 Karatsuba Split (Sec. 4.3a, Eq. 5--6):**
   - `karatsuba_sum_fit_int8`: `|a₀| ≤ 64 ∧ |a₁| ≤ 63 → |a₀ + a₁| ≤ 127`.
   - `karatsuba_base128_dotProduct`: exact algebraic identity
     `∑ k, (a₀ k + 128 * a₁ k) * (b₀ k + 128 * b₁ k) = P₀ + 128 * (P_s - P₀ - P₂) + 16384 * P₂`.
4. **Arm `i8mm` `SMMLA` `2×8 × 8×2` Tile Algebra (Sec. 8.1--8.2):**
   - `smmlaTile` and `smmlaTile_kSplit`: block-`k` summation over `KB8` tiles
     of width `8` equals the full `8 * KB8` inner product.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.KouyaOzakiIISVE2Formalization

open MathArchetypes.OzakiIIModularGEMM

section SharedExponentAndCRT

/-- Shared-exponent integerized inner-product bound (Kouya Sec. 4.2--4.3, Eq. 1--4):
if `|a k| ≤ B` and `|b k| ≤ B` for all `k : Fin K`, then `|∑ k, a k * b k| ≤ K * B * B`. -/
theorem int_prod_bound {K : ℕ} {B : ℤ} (hB : 0 ≤ B) (a b : Fin K → ℤ)
    (ha : ∀ k, |a k| ≤ B) (hb : ∀ k, |b k| ≤ B) :
    |∑ k : Fin K, a k * b k| ≤ (K : ℤ) * B * B := by
  have hterm : ∀ k : Fin K, |a k * b k| ≤ B * B := by
    intro k
    rw [abs_mul]
    exact mul_le_mul (ha k) (hb k) (abs_nonneg (b k)) hB
  calc |∑ k : Fin K, a k * b k|
      ≤ ∑ k : Fin K, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, B * B := Finset.sum_le_sum fun k _ => hterm k
    _ = (K : ℤ) * B * B := by simp [mul_assoc]

/-- Unique balanced CRT recovery under Kouya Eq. (4) (`2 * K * B² < P`):
if `Y ≡ ∑ k, a k * b k [ZMOD P]`, then `smod Y P = ∑ k, a k * b k`. -/
theorem int_prod_crt_recovery {K P : ℕ} {B : ℤ} (hB : 0 ≤ B)
    (hP : 2 * (K : ℤ) * B * B < (P : ℤ))
    (a b : Fin K → ℤ) (ha : ∀ k, |a k| ≤ B) (hb : ∀ k, |b k| ≤ B)
    {Y : ℤ} (hY : Y ≡ ∑ k : Fin K, a k * b k [ZMOD (P : ℤ)]) :
    smod Y P = ∑ k : Fin K, a k * b k := by
  have hbound := int_prod_bound hB a b ha hb
  have hPpos : 0 < P := by
    have hKBB : 0 ≤ (K : ℤ) * B * B := mul_nonneg (mul_nonneg (Int.natCast_nonneg K) hB) hB
    have : (0 : ℤ) < (P : ℤ) := by linarith [hP]
    exact Int.ofNat_lt.mp this
  have hlo : -(P : ℤ) < 2 * ∑ k : Fin K, a k * b k := by
    have h1 := (abs_le.mp hbound).1
    linarith [hP]
  have hhi : 2 * ∑ k : Fin K, a k * b k ≤ (P : ℤ) := by
    have h2 := (abs_le.mp hbound).2
    linarith [hP]
  exact smod_eq_of_modEq (∑ k : Fin K, a k * b k) hPpos ⟨hlo, hhi⟩ Y hY

/-- Tighter centered-INT8 (`m ≤ 255`, `|r| ≤ 127`) no-overflow bound (Kouya Sec. 4.3a,
corrected from `133146` to exact `⌊(2^31 - 1) / 127^2⌋ = 133144`):
exact INT32 accumulation holds up to `K ≤ 133144` (`133144 * 127^2 = 2147479636 < 2^31`). -/
theorem int8_centered_127_no_int32_overflow {K : ℕ} (hK : K ≤ 133144)
    (a b : Fin K → ℤ) (ha : ∀ k, |a k| ≤ 127) (hb : ∀ k, |b k| ≤ 127) :
    |∑ k : Fin K, a k * b k| < 2 ^ 31 := by
  have hbound := int_prod_bound (by norm_num : (0 : ℤ) ≤ 127) a b ha hb
  have hK' : (K : ℤ) ≤ 133144 := Int.ofNat_le.mpr hK
  calc |∑ k : Fin K, a k * b k|
      ≤ (K : ℤ) * 127 * 127 := hbound
    _ ≤ 133144 * 127 * 127 := by omega
    _ < 2 ^ 31 := by norm_num

end SharedExponentAndCRT

section TwoLimbKaratsuba

/-- Balanced base-128 limb sum fits in signed INT8 `[-127, 127]` (Kouya Sec. 4.3a). -/
theorem karatsuba_sum_fit_int8 {a₀ a₁ : ℤ}
    (h0 : |a₀| ≤ 64) (h1 : |a₁| ≤ 63) :
    |a₀ + a₁| ≤ 127 := by
  have h := abs_add_le a₀ a₁
  linarith [h0, h1]

/-- Two-limb balanced base-128 Karatsuba dot-product identity (Kouya Eq. 5--6):
`∑ k, (a₀ k + 128 * a₁ k) * (b₀ k + 128 * b₁ k) = P₀ + 128 * (P_s - P₀ - P₂) + 16384 * P₂`. -/
theorem karatsuba_base128_dotProduct {K : ℕ} (a₀ a₁ b₀ b₁ : Fin K → ℤ) :
    let P₀ : ℤ := ∑ k : Fin K, a₀ k * b₀ k
    let P_s : ℤ := ∑ k : Fin K, (a₀ k + a₁ k) * (b₀ k + b₁ k)
    let P₂ : ℤ := ∑ k : Fin K, a₁ k * b₁ k
    (∑ k : Fin K, (a₀ k + 128 * a₁ k) * (b₀ k + 128 * b₁ k)) =
      P₀ + 128 * (P_s - P₀ - P₂) + 16384 * P₂ := by
  intro P₀ P_s P₂
  have hterm : ∀ k : Fin K,
      (a₀ k + 128 * a₁ k) * (b₀ k + 128 * b₁ k) =
        a₀ k * b₀ k + 128 * ((a₀ k + a₁ k) * (b₀ k + b₁ k) - a₀ k * b₀ k - a₁ k * b₁ k) +
          16384 * (a₁ k * b₁ k) := by
    intro k
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rfl

end TwoLimbKaratsuba

section SMMLATileAlgebra

/-- Single Arm `i8mm` `SMMLA` `2×8 × 8×2 → 2×2` tile product:
`C[i, j] += ∑_{k=0}^7 A[i, k] * B[j, k]` (Kouya Sec. 8.1). -/
def smmlaTile (A B : Fin 2 → Fin 8 → ℤ) (i j : Fin 2) : ℤ :=
  ∑ k : Fin 8, A i k * B j k

/-- Block-`k` accumulation of `KB8` consecutive `SMMLA` tiles equals the full
`8 * KB8` inner product (Kouya Sec. 8.2 micro-kernel). -/
theorem smmlaTile_kSplit (KB8 : ℕ) (A B : Fin 2 → Fin (8 * KB8) → ℤ) (i j : Fin 2) :
    (∑ kb : Fin KB8,
      smmlaTile
        (fun r kk => A r ⟨8 * kb.1 + kk.1, by omega⟩)
        (fun c kk => B c ⟨8 * kb.1 + kk.1, by omega⟩)
        i j) =
      ∑ k : Fin (8 * KB8), A i k * B j k := by
  unfold smmlaTile
  have hprod : (∑ kb : Fin KB8, ∑ kk : Fin 8,
      A i ⟨8 * kb.1 + kk.1, by omega⟩ * B j ⟨8 * kb.1 + kk.1, by omega⟩) =
      ∑ p : Fin KB8 × Fin 8,
        A i ⟨8 * p.1.1 + p.2.1, by omega⟩ * B j ⟨8 * p.1.1 + p.2.1, by omega⟩ :=
    (Fintype.sum_prod_type (fun p : Fin KB8 × Fin 8 =>
      A i ⟨8 * p.1.1 + p.2.1, by omega⟩ * B j ⟨8 * p.1.1 + p.2.1, by omega⟩)).symm
  rw [hprod]
  refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm KB8 8))) _ _ ?_
  intro p
  simp only [Equiv.trans_apply, finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.cast_mk]
  congr 2 <;> ext <;> simp [Nat.mul_comm, Nat.add_comm]

end SMMLATileAlgebra

end InfoGeometry.Synthesis.KouyaOzakiIISVE2Formalization
